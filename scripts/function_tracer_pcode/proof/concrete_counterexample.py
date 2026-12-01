# -*- coding: utf-8 -*-
"""Concrete replay of the symbolic analysis' witnesses as conditional evidence (#18, C2).

When the unconditional decision of a pair is UNKNOWN although the solver found
witnesses (satisfying assignments of "the two return values differ"), this
module runs both binaries on each witness's inputs (``concrete.replay``) and
returns a **proof artifact**: the facts of every replay and, when one replay
established a difference, the conditional proof kind
``CONDITIONAL_CONCRETE_COUNTEREXAMPLE`` with the premises it rests on.  Issuing
a receipt and the conditional verdict is the authority layer's job
(``authority.decision.conditional_lane``); this module imports no authority.

What the evidence is.  A difference established by two runs does not depend on
the symbolic analysis: the witness is only a choice of input, and the runs, not
the formula, show the difference.  It depends instead on:

* ``CONCRETE_CALLING_CONVENTION`` (one per side): the function is called as the
  ABI model says, its recovered parameter storage are its inputs and its
  recovered return location is its result;
* ``CONCRETE_PCODE_SEMANTICS``: the P-code of the processor specification is
  what the machine computes for the instructions the runs executed (the
  executor and the specification are named in the premise).

Everything else a run could depend on is refused by the concrete layer (an
undefined read, writable program data, an address's placement, a hazard of the
integer-UB or floating-point monitors, a pointer-typed return).  A witness
whose replay establishes nothing is evidence of nothing, and in particular not
of equivalence.

Sources.  Witnesses are the canonical SAT witnesses on the pair's solver rows
(``smt.witness``); a formula variable is named ``<parameter><suffix>`` with the
suffix of its side (``proof.formula.params``) and is found in a witness by that
name, its storage by the analysis' parameter record.  Nothing else of the
formula is read.

Input validity (Issue #331, F0; Issue #336, E3).  Every run is checked by the
input-validity rules (``concrete.ub_monitor``); a run they refuse is no
evidence, like any other hazard.  A confirmed difference carries the pair's M1
record (``input_monitor``) and its input-validity level (``V0`` / ``V1``,
``concrete.input_validity``: never ``V2``), with the residual premise
``INPUT_SOURCE_VALIDITY`` below V2.  The rules that *allowed* something on the
confirmed runs read program and ABI facts; those facts (``MonitorPermitFacts``)
enter the evidence's ``relies_on``.  Refusals add nothing to it.

The evidence record (Issue #336).  A confirmed difference is re-run once (the
whole result of both runs must be the same) and recorded as a
``proof.concrete_evidence.ConcreteDisequivalenceEvidence``: deterministic
content bound by its digests, the pair occurrence it was produced for, and
nothing that varies from run to run.  The replays tried before the
confirmation and the timings are diagnostics of the artifact, never bound.
Whether the record may back a conditional verdict is the authority's decision
(``authority.domains.concrete_evidence.check_concrete_issuance``).

Facts, not analyses (Issue #325).  This module never receives an analysis
object.  What it reads of each side's analysis -- the parameter records, the
return storage descriptor and whether the return is a pointer -- arrives as
typed fact handles (``ConcreteSideFacts``, ``core.fact_reliance.FactHandle``)
built by one adapter (``checker.concrete_replay.concrete_side_facts``), so the
facts the evidence relies on are exactly the closure of the handles its
acceptance rests on (`subject_reliance`): the execution basis of each side
(Issue #336), the input surface and observed location, and the evidence that
decided an element or allowed a run.  Facts read only to annotate are recorded
apart (`subject_annotations`) and never relied on.
"""

from __future__ import annotations

import hashlib
import json
import time
from dataclasses import dataclass, field, replace
from typing import Any, Callable, Iterable, List, Mapping, Optional, Sequence, Tuple

from scripts.function_tracer_pcode.concrete.observation import ReturnStorage, compared_extent
from scripts.function_tracer_pcode.concrete.observation_claim import (
    EvidenceStatus,
    Method,
    ObservationClassification,
    classify_pair,
    classify_side,
    relied_methods,
)
from scripts.function_tracer_pcode.concrete.input_validity import (
    INPUT_VALIDITY_VERSION,
    InputValidity,
    ValidityLevel,
    assess_input_validity,
    input_source_validity_payload,
)
from scripts.function_tracer_pcode.concrete.observation_claim import OBSERVATION_CLAIM_VERSION
from scripts.function_tracer_pcode.concrete.recording import request_to_json, result_to_json
from scripts.function_tracer_pcode.concrete.input_candidate import (
    INPUT_CANDIDATE_TYPES,
    INPUT_CANDIDATE_VERSION,
    smt_witness_candidates,
)
from scripts.function_tracer_pcode.concrete.replay import (
    PlanRefusal,
    ReplayPlan,
    ReplaySide,
    WitnessReplay,
    WitnessStatus,
    plan_replay,
    replay_inputs,
)
from scripts.function_tracer_pcode.concrete.storage import StorageLocation
from scripts.function_tracer_pcode.concrete.ub_monitor import (
    UB_MONITOR_TABLE_VERSION,
    pair_monitor_json,
    permit_fact_kinds,
)
from scripts.function_tracer_pcode.concrete.witness import FormulaInput
from scripts.function_tracer_pcode.core.fact_reliance import (
    FactHandle,
    FactKind,
    ReliesOn,
)
from scripts.function_tracer_pcode.core.parameter_domain import parameter_descriptor_bits
from scripts.function_tracer_pcode.proof.concrete_evidence import (
    CONCRETE_EVIDENCE_SCHEMA,
    ConcreteDisequivalenceEvidence,
    verify_evidence_record,
)
from scripts.function_tracer_pcode.smt.interface import SolverStatus
from scripts.function_tracer_pcode.proof.assumptions import (
    AssumptionKind,
    AssumptionPremise,
    normalize_assumption_premises,
)

CONCRETE_PROOF_ADAPTER_VERSION = "concrete-counterexample-proof-v5"

#: authority 側 ``ConditionalDecisiveProofKind`` と同じ名前（import はしない）。
CONDITIONAL_CONCRETE_COUNTEREXAMPLE = "CONDITIONAL_CONCRETE_COUNTEREXAMPLE"

#: suffix of each side's formula variables (``proof.formula.params.collect_param_info``)
SIDE_SUFFIXES = ("_1", "_2")

# Why the replay was not decisive (diagnostics; never a verdict).
CONCRETE_NO_WITNESS = "concrete_replay_no_witness"
CONCRETE_EXECUTOR_UNAVAILABLE = "concrete_replay_executor_unavailable"
CONCRETE_SIDE_UNAVAILABLE = "concrete_replay_side_unavailable"
CONCRETE_PLAN_REFUSED = "concrete_replay_plan_refused"
CONCRETE_NOT_CONFIRMED = "concrete_replay_not_confirmed"
CONCRETE_BUDGET_EXHAUSTED = "concrete_replay_budget_exhausted"
#: the pair has no analysis deadline: the replay runs only inside one
CONCRETE_NO_DEADLINE = "concrete_replay_no_analysis_deadline"
#: Issue #327: binary evidence positively contradicts the compared return observation
#: (an element in CONFLICT): the difference is not a difference of the return values
CONCRETE_OBSERVATION_CONFLICT = "concrete_replay_observation_conflict"
#: Issue #336: re-running the confirmed request gave another result (the record is no evidence)
CONCRETE_NONDETERMINISTIC = "concrete_replay_nondeterministic"
#: Issue #336: the budget ran out before the confirmed request could be re-run
CONCRETE_DETERMINISM_UNCHECKED = "concrete_replay_determinism_unchecked"

#: Distinct witnesses replayed per pair at most.
MAX_WITNESSES = 16


def _digest(payload: Any) -> str:
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":"), default=repr).encode("utf-8")
    ).hexdigest()


# ----------------------------------------------------------------- inputs

def solver_witnesses(result: Any) -> Tuple[Mapping[str, object], ...]:
    """The SAT witnesses on the result's solver rows, distinct, in row order."""
    rows = getattr(getattr(result, "solver_results", None), "results", None) or ()
    witnesses: List[Mapping[str, object]] = []
    for row in rows:
        model = getattr(row, "model", None)
        if getattr(row, "status", None) is not SolverStatus.SAT or not isinstance(model, Mapping) or not model:
            continue
        if any(dict(model) == dict(seen) for seen in witnesses):
            continue
        witnesses.append(dict(model))
    return tuple(witnesses)


@dataclass(frozen=True)
class ConcreteSideFacts:
    """What the concrete proof reads of one side's analysis, as fact handles (Issue #325).

    * ``parameters``: ``PARAMETER_STORAGE`` -- the parameter records (name,
      storage, size, ...) in the analysis' order;
    * ``return_location``: ``RETURN_LOCATION`` -- the return storage descriptor
      (``None`` when the analysis has none);
    * ``return_value_class``: ``RETURN_VALUE_CLASS`` -- ``{"is_pointer": bool}``.
    """

    parameters: FactHandle
    return_location: FactHandle
    return_value_class: FactHandle

    def __post_init__(self) -> None:
        for name, kind in (
            ("parameters", FactKind.PARAMETER_STORAGE),
            ("return_location", FactKind.RETURN_LOCATION),
            ("return_value_class", FactKind.RETURN_VALUE_CLASS),
        ):
            handle = getattr(self, name)
            if type(handle) is not FactHandle or handle.ref.kind is not kind:
                raise TypeError(f"concrete side facts carry a {kind.value} FactHandle as {name}")

    def handles(self) -> Tuple[FactHandle, ...]:
        return (self.parameters, self.return_location, self.return_value_class)


@dataclass(frozen=True)
class ReturnObservationFacts:
    """The evidence about one side's return observation, as fact handles (Issue #327).

    * ``caller_demand``: ``RETURN_CALLER_DEMAND`` -- how the callers in the same
      binary use the return registers (``ghidra.return_use_evidence``), or
      ``None`` when it was not read;
    * ``smt_parity``: ``RETURN_PAYLOAD_WIDTH`` -- whether the symbolic path's
      static return-width proof completed for this side (``{"complete": bool,
      "payload_bits": int|None}``), or ``None``;
    * ``*_status``: whether each was consulted (``EvidenceStatus``).

    Built by the checker's adapter only (``checker.concrete_replay``).
    """

    caller_demand: Optional[FactHandle]
    caller_demand_status: EvidenceStatus
    smt_parity: Optional[FactHandle]
    smt_parity_status: EvidenceStatus

    def __post_init__(self) -> None:
        for name, kind in (("caller_demand", FactKind.RETURN_CALLER_DEMAND), ("smt_parity", FactKind.RETURN_PAYLOAD_WIDTH)):
            handle = getattr(self, name)
            if handle is not None and (type(handle) is not FactHandle or handle.ref.kind is not kind):
                raise TypeError(f"return observation facts carry a {kind.value} FactHandle as {name}")
        for name in ("caller_demand_status", "smt_parity_status"):
            if type(getattr(self, name)) is not EvidenceStatus:
                raise TypeError(f"{name} is an EvidenceStatus")

    def handles(self) -> Tuple[FactHandle, ...]:
        """The handles the classification reads (only consulted ones)."""
        out = []
        if self.caller_demand is not None and self.caller_demand_status is EvidenceStatus.CONSULTED:
            out.append(self.caller_demand)
        if self.smt_parity is not None and self.smt_parity_status is EvidenceStatus.CONSULTED:
            out.append(self.smt_parity)
        return tuple(out)

    def method_handle(self, method: Method) -> Optional[FactHandle]:
        """The consulted handle of a verifying method's evidence (``SMT_PARITY``
        is an evidence level, never a method, so it has none)."""
        if method is Method.CALLER_DEMAND and self.caller_demand_status is EvidenceStatus.CONSULTED:
            return self.caller_demand
        return None


class LazyObservationFacts:
    """Reads one side's return-observation evidence once, and only when asked.

    The proof asks only after a witness confirmed a difference, so reading the
    callers never runs before or during the replay and never changes which
    witness is replayed or confirmed.  A builder that raises, or returns
    something other than ``ReturnObservationFacts``, leaves the side with no
    consulted evidence (fail closed: every element stays assumed).
    """

    def __init__(self, build: Callable[[], "ReturnObservationFacts"]):
        self._build = build
        self._facts: Optional[ReturnObservationFacts] = None
        self._failure: Optional[str] = None
        self._asked = False
        self._relied: Tuple[FactHandle, ...] = ()

    def get(self) -> Optional[ReturnObservationFacts]:
        if not self._asked:
            self._asked = True
            try:
                facts = self._build()
            except (ArithmeticError, AttributeError, LookupError, RuntimeError, TypeError, ValueError) as exc:
                # fail closed: the evidence is just not used (every element stays assumed)
                self._failure = f"{type(exc).__name__}: {exc}"[:200]
                facts = None
            if facts is not None and type(facts) is not ReturnObservationFacts:
                self._failure = f"unexpected evidence type {type(facts).__name__}"
                facts = None
            self._facts = facts
        return self._facts

    @property
    def failure(self) -> Optional[str]:
        return self._failure

    def rely_on(self, methods: Iterable[Method]) -> None:
        """Record the evidence the classification decided an element with
        (``observation_claim.relied_methods``): only those handles enter the
        evidence's ``relies_on``.  Evidence read only to annotate an assumed
        element (its level, a diagnostic) is in the record's digest, not relied on."""
        if self._facts is None:
            return
        handles = [self._facts.method_handle(method) for method in sorted(set(methods), key=lambda m: m.value)]
        self._relied = tuple(handle for handle in handles if handle is not None)

    def relied_handles(self) -> Tuple[FactHandle, ...]:
        return self._relied


class MonitorPermitFacts:
    """The program and ABI facts of one side that the input-validity rules read
    when they allowed a run (Issue #331), as fact handles by kind.

    Only the kinds the confirmed runs' permitting rules actually read
    (``concrete.ub_monitor.permit_fact_kinds``) are relied on, and only once a
    difference was confirmed: a refusal relies on nothing.
    """

    def __init__(self, handles: Mapping[FactKind, FactHandle]):
        for kind, handle in handles.items():
            if type(handle) is not FactHandle or handle.ref.kind is not kind:
                raise TypeError(f"monitor permit facts carry a {kind.value} FactHandle under {kind.value}")
        self._handles = dict(handles)
        self._relied: Tuple[FactHandle, ...] = ()

    def rely_on(self, kinds: Iterable[FactKind]) -> None:
        relied = []
        for kind in sorted(set(kinds), key=lambda k: k.value):
            handle = self._handles.get(kind)
            if handle is None:
                raise ValueError(f"no {kind.value} fact for a permitting rule (fail closed)")
            relied.append(handle)
        self._relied = tuple(relied)

    def relied_handles(self) -> Tuple[FactHandle, ...]:
        return self._relied


class ExecutionBasisFacts:
    """The facts every concrete run of one side rests on (Issue #336), as handles.

    * ``PROGRAM_IMAGE`` -- the bytes the run executed and read;
    * ``PROGRAM_CODE_MODEL`` -- the function entry the run started at (Ghidra's
      function boundaries);
    * ``ABI_MODEL`` -- the entry state (argument registers, stack pointer,
      return address) and the register the result is read from.

    A confirmed difference relies on all three of both sides: they are not
    read to annotate, the difference does not exist without them.  (Before
    #336 they were missing from ``relies_on`` -- an indirect dependence that
    leaked unless a rule's permit fact happened to name the same kind.)
    """

    KINDS = (FactKind.PROGRAM_IMAGE, FactKind.PROGRAM_CODE_MODEL, FactKind.ABI_MODEL)

    def __init__(self, handles: Mapping[FactKind, FactHandle]):
        if set(handles) != set(self.KINDS):
            raise ValueError("execution basis facts carry exactly the image, code model and ABI model handles")
        for kind, handle in handles.items():
            if type(handle) is not FactHandle or handle.ref.kind is not kind:
                raise TypeError(f"execution basis facts carry a {kind.value} FactHandle under {kind.value}")
        self._handles = dict(handles)

    def handle(self, kind: FactKind) -> FactHandle:
        return self._handles[kind]

    def handles(self) -> Tuple[FactHandle, ...]:
        return tuple(self._handles[kind] for kind in self.KINDS)


def formula_inputs(
    parameters: FactHandle,
    suffix: str,
    locate: Callable[[str, int, int], Optional[StorageLocation]],
) -> Tuple[FormulaInput, ...]:
    """The formula's input variables of one side, with the storage of their parameters.

    A parameter's storage is located from its exact varnode (address space,
    offset, size) by ``locate`` -- the executor's language -- never from the
    position of a named register that contains it; the width the recovered
    type gives the value is kept as the location's size (a reading).
    """
    if type(parameters) is not FactHandle or parameters.ref.kind is not FactKind.PARAMETER_STORAGE:
        raise TypeError("formula inputs are read from a PARAMETER_STORAGE FactHandle")
    inputs = []
    for parameter in parameters.value or ():
        name = parameter.get("name")
        storage = parameter.get("storage")
        size = int(parameter.get("size") or 0)
        location = None
        if name and isinstance(storage, Mapping) and storage.get("is_register"):
            piece = int(storage.get("size") or 0)
            if storage.get("register_name") and storage.get("register_name") == storage.get("base_register_name"):
                # The record names the base register itself: a type hypothesis
                # narrowed the type, not the storage, so the value is the whole
                # register (``concrete.storage.StorageLocation.names_whole_base_register``).
                piece = int(storage.get("base_register_size") or 0)
            try:
                location = locate(str(storage.get("space_name")), int(storage.get("offset")), piece)
            except (TypeError, ValueError):
                location = None
        if location is None:
            location = StorageLocation(False, None, None, 0, 0, size)
        elif size:
            location = replace(location, size_bytes=size)
        inputs.append(FormulaInput(f"{name}{suffix}", int(parameter_descriptor_bits(parameter)), location))
    return tuple(inputs)


def return_storage(
    return_location: FactHandle,
    return_value_class: FactHandle,
    locate: Callable[[str, int, int], Optional[StorageLocation]],
) -> Optional[ReturnStorage]:
    """The recovered return location of one side, or ``None`` when it is not known.

    ``locate(space, offset, size)`` names the register piece of a storage
    member (the executor's language does).
    """
    if type(return_location) is not FactHandle or return_location.ref.kind is not FactKind.RETURN_LOCATION:
        raise TypeError("the return storage is read from a RETURN_LOCATION FactHandle")
    if (
        type(return_value_class) is not FactHandle
        or return_value_class.ref.kind is not FactKind.RETURN_VALUE_CLASS
    ):
        raise TypeError("the return class is read from a RETURN_VALUE_CLASS FactHandle")
    descriptor = return_location.value or {}
    if descriptor.get("status") != "PRESENT" or not descriptor.get("value"):
        return None
    _schema, members = descriptor["value"]
    locations = []
    for member in members:
        _tag, space, offset, size = member
        location = locate(str(space), int(offset), int(size))
        if location is None:
            location = StorageLocation(False, None, None, 0, 0, int(size))
        locations.append(location)
    is_pointer = bool((return_value_class.value or {}).get("is_pointer"))
    return ReturnStorage(False, tuple(locations), is_pointer)


def subject_reliance(subjects: Optional[Sequence[Any]]) -> ReliesOn:
    """The facts a confirmed difference of ``subjects`` relies on (Issue #325, #336).

    Only the facts the evidence's acceptance rests on (its *basis*), each with
    its upstream closure:

    * the execution basis of each side (``ExecutionBasisFacts``);
    * the input surface and the observed location (``ConcreteSideFacts``);
    * the observation evidence that decided an element (Issue #327:
      ``LazyObservationFacts.relied_handles``);
    * the facts of the rules that allowed the confirmed runs (Issue #331:
      ``MonitorPermitFacts.relied_handles``).

    Facts read only to annotate (an assumed element's evidence level, caller
    demand that decided nothing, the monitor record) are not relied on
    (``subject_annotations``).  A side that was refused, that supplies no
    execution basis, or no subjects at all: every fact (fail closed).
    """
    handles: List[FactHandle] = []
    missing: List[str] = []
    for subject in subjects or ():
        if not isinstance(subject, ConcreteSubject):
            return ReliesOn.unknown_provenance(reason="a concrete side supplied no fact handles")
        if subject.execution_facts is None:
            # the run rests on facts this side did not name: every fact (fail closed),
            # keeping what is known of the rest
            missing.append("proof.concrete_counterexample.subject_reliance:a concrete side supplied no execution basis facts")
        else:
            handles.extend(subject.execution_facts.handles())
        handles.extend(subject.side_facts.handles())
        # Issue #327: the observation evidence an element's state was decided with
        if subject.observation_facts is not None:
            handles.extend(subject.observation_facts.relied_handles())
        # Issue #331: the facts of the rules that allowed the confirmed runs
        if subject.permit_facts is not None:
            handles.extend(subject.permit_facts.relied_handles())
    return ReliesOn.closure_of(handles, unrecorded=missing)


def subject_annotations(subjects: Optional[Sequence[Any]]) -> List[List[str]]:
    """The facts a confirmed difference read without relying on them (Issue #336):
    the consulted observation evidence that decided no element.  Recorded so an
    over-dependence (an annotation entering ``relies_on``) can be audited."""
    out = set()
    for subject in subjects or ():
        lazy = getattr(subject, "observation_facts", None)
        facts = lazy.get() if isinstance(lazy, LazyObservationFacts) and lazy._asked else None
        if facts is None:
            continue
        relied = {id(handle) for handle in lazy.relied_handles()}
        for handle in facts.handles():
            if id(handle) not in relied:
                out.add(tuple(handle.ref.to_json()))
    return [list(ref) for ref in sorted(out)]


# ---------------------------------------------------------------- premises

def concrete_premises(
    plan: ReplayPlan,
    programs: Sequence[Mapping[str, Any]],
    observation: Optional[ObservationClassification] = None,
    validity: Optional[InputValidity] = None,
) -> Tuple[AssumptionPremise, ...]:
    """The premises of a concrete difference: the calling convention of each
    side, the processor semantics, (Issue #327) every return-observation
    element no accepted evidence verified and (Issue #336) the input's validity
    for the sources whenever it is below V2.  Without ``observation`` every
    observation element is assumed; without ``validity`` the level is V0."""
    premises = []
    for side, (item, location, facts) in enumerate(zip(plan.sides, plan.observation.locations, programs)):
        premises.append(AssumptionPremise(
            kind=AssumptionKind.CONCRETE_CALLING_CONVENTION,
            subject=f"function{side + 1}",
            payload={
                "abi_id": item.abi.abi_id.value,
                "entry_address": item.entry_address,
                "program_sha256": str(facts.get("sha256", "")),
                "argument_registers": [
                    item.abi.argument_register(argument.slots[side]) or ""
                    for argument in plan.correspondence.arguments
                ],
            },
        ))
        side_claim = None if observation is None else observation.sides[side]
        if side_claim is None or side_claim.assumed:
            premises.append(AssumptionPremise(
                kind=AssumptionKind.CONCRETE_RETURN_OBSERVATION,
                subject=f"function{side + 1}",
                payload={
                    "register": location.register,
                    "value_class": location.arg_class.value,
                    "elements": (
                        [claim.premise_record() for claim in side_claim.elements]
                        if side_claim is not None else [(("assumed", location.width_bytes * 8), ("element", "ALL"),
                                                         ("state", "ASSUMED"))]
                    ),
                    "verified_bits": 0 if observation is None else observation.verified_bits,
                    "compared_bits": None if observation is None else observation.compared_bits,
                    "evidence_digest": "" if observation is None else observation.evidence_digest,
                },
            ))
    premises.append(AssumptionPremise(
        kind=AssumptionKind.CONCRETE_PCODE_SEMANTICS,
        subject="executor",
        payload={
            "executor": str(programs[0].get("executor", "")),
            "ghidra": str(programs[0].get("ghidra", "")),
            "languages": [str(facts.get("language_id", "")) for facts in programs],
            "compiler_specs": [str(facts.get("compiler_spec_id", "")) for facts in programs],
        },
    ))
    if validity is None or validity.level is not ValidityLevel.V2:
        payload = (
            input_source_validity_payload(validity) if validity is not None else {
                "level": ValidityLevel.V0.value, "basis": "none", "condition_a": False, "condition_b": False,
                "open_rows": {}, "trace_rows": [], "table": UB_MONITOR_TABLE_VERSION,
                "version": INPUT_VALIDITY_VERSION,
            }
        )
        premises.append(AssumptionPremise(
            kind=AssumptionKind.INPUT_SOURCE_VALIDITY, subject="pair", payload=payload,
        ))
    return normalize_assumption_premises(premises)


def _premise_json(premise: AssumptionPremise) -> Mapping[str, Any]:
    return {"kind": premise.kind.value, "subject": premise.subject, "payload": _plain({k: v for k, v in premise.payload})}


# ---------------------------------------------------------------- artifact

_CONCRETE_ARTIFACT_FACTORY_TOKEN = object()


@dataclass(frozen=True, init=False)
class ConcreteCounterexampleArtifact:
    """The concrete replay of one pair's witnesses (a proof artifact, not authority).

    ``artifact_digest`` binds what the authority layer reads: the proof kind,
    the premises, the plan, the programs, the refusal reasons and, when a
    difference was confirmed, the evidence record's ``record_digest``
    (``proof.concrete_evidence``: its core is deterministic).  The replays tried
    (``replays``, ``confirmed``), the timings and the classification of a
    refused difference are **diagnostics**: they may vary from run to run
    (a witness may end by a time limit) and are never bound (Issue #336).
    """

    proof_kind: Optional[str]
    assumption_set: Tuple[AssumptionPremise, ...]
    plan: str
    witness_count: int
    programs: Tuple[Mapping[str, Any], ...]
    non_decisive_reasons: Tuple[str, ...]
    evidence: Optional[ConcreteDisequivalenceEvidence]
    artifact_digest: str
    #: the input candidates' provenance, in order (Issue #336 stage 2: origin, identity,
    #: the supplier's verified source); bound by the artifact digest, never relied on
    inputs: Tuple[Mapping[str, Any], ...] = ()
    # -- diagnostics (not bound)
    replays: Tuple[Mapping[str, Any], ...] = ()
    confirmed: Optional[int] = None
    diagnostics: Mapping[str, Any] = field(default_factory=dict, compare=False, repr=False)
    #: the classification of a confirmed difference's return observation (also in the
    #: evidence core when there is a record; here too for a refused, conflicting one)
    observation: Optional[Mapping[str, Any]] = None
    #: the confirmed replay's M1 record (also in the evidence core)
    input_monitor: Optional[Mapping[str, Any]] = None

    def __init__(self, *, _factory_token: object = None, diagnostics: Optional[Mapping[str, Any]] = None,
                 **fields: Any) -> None:
        if _factory_token is not _CONCRETE_ARTIFACT_FACTORY_TOKEN:
            raise ValueError("concrete proof artifacts are issued only by run_concrete_counterexample_proof")
        for name in ("proof_kind", "plan", "witness_count", "confirmed", "artifact_digest", "evidence",
                     "observation", "input_monitor"):
            object.__setattr__(self, name, fields.get(name))
        object.__setattr__(self, "assumption_set", tuple(fields["assumption_set"]))
        object.__setattr__(self, "replays", tuple(fields["replays"]))
        object.__setattr__(self, "programs", tuple(fields["programs"]))
        object.__setattr__(self, "non_decisive_reasons", tuple(fields["non_decisive_reasons"]))
        object.__setattr__(self, "inputs", tuple(fields.get("inputs") or ()))
        object.__setattr__(self, "diagnostics", dict(diagnostics or {}))

    @property
    def decisive(self) -> bool:
        return self.proof_kind is not None

    @property
    def reliance(self) -> ReliesOn:
        """What the artifact's evidence relies on (every fact without a record)."""
        if self.evidence is None:
            return ReliesOn.unknown_provenance(reason="no concrete evidence record")
        return self.evidence.reliance

    def confirmed_replay(self) -> Optional[Mapping[str, Any]]:
        return None if self.confirmed is None else self.replays[self.confirmed]

    def artifact_payload(self) -> Mapping[str, Any]:
        return {
            "adapter": CONCRETE_PROOF_ADAPTER_VERSION,
            "proof_kind": self.proof_kind,
            "assumption_set": [premise.premise_key() for premise in self.assumption_set],
            "plan": self.plan,
            "witness_count": self.witness_count,
            "inputs": [dict(item) for item in self.inputs],
            "programs": list(self.programs),
            "non_decisive_reasons": list(self.non_decisive_reasons),
            "evidence_record_digest": None if self.evidence is None else self.evidence.record_digest,
        }

    def validate(self) -> None:
        if self.proof_kind not in (None, CONDITIONAL_CONCRETE_COUNTEREXAMPLE):
            raise ValueError(f"unknown concrete proof kind: {self.proof_kind}")
        for premise in self.assumption_set:
            if type(premise) is not AssumptionPremise:
                raise TypeError("concrete proof artifacts carry AssumptionPremise only")
        if self.evidence is not None:
            if type(self.evidence) is not ConcreteDisequivalenceEvidence:
                raise TypeError("a concrete proof artifact carries a ConcreteDisequivalenceEvidence")
            self.evidence.validate()
        if _digest(self.artifact_payload()) != self.artifact_digest:
            raise ValueError("concrete proof artifact digest mismatch")
        if self.decisive:
            if not self.assumption_set or self.non_decisive_reasons:
                raise ValueError("a decisive concrete proof carries its premises and no refusal")
            if self.evidence is None:
                raise ValueError("a decisive concrete proof carries its evidence record")
            core = self.evidence.core
            if core["premises"] != [_premise_json(p) for p in self.assumption_set]:
                raise ValueError("a decisive concrete proof's premises are its record's premises")
            if not isinstance(core.get("observation"), Mapping) or core["observation"].get("conflict") is not False:
                raise ValueError("a decisive concrete proof carries a conflict-free observation classification")
            if not isinstance(core.get("input_monitor"), Mapping) or not isinstance(core["input_monitor"].get("m1_closed"), bool):
                raise ValueError("a decisive concrete proof carries its M1 record")
            if (core.get("determinism") or {}).get("matched") is not True:
                raise ValueError("a decisive concrete proof's confirmed runs re-ran to the same results")
            if self.confirmed is None or not 0 <= self.confirmed < len(self.replays):
                raise ValueError("a decisive concrete proof names its confirmed replay")
            if self.replays[self.confirmed].get("status") != WitnessStatus.CONFIRMED.value:
                raise ValueError("the confirmed replay of a concrete proof is not a confirmation")
        elif self.confirmed is not None:
            raise ValueError("a non-decisive concrete proof names no confirmed replay")

    def validates(self) -> bool:
        try:
            self.validate()
        except (TypeError, ValueError):
            return False
        return True

    def to_json(self) -> Mapping[str, Any]:
        """The record written to the result.

        ``artifact_payload`` and its digest are bound (the conditional receipt
        binds the digest); ``evidence`` is the evidence record (its own digests,
        named by the payload); ``attempts`` are the replays tried (diagnostics,
        not bound); ``premises`` repeat the bound premises in readable form.
        """
        return {
            "artifact_payload": json.loads(json.dumps(self.artifact_payload(), default=repr)),
            "artifact_digest": self.artifact_digest,
            "evidence": None if self.evidence is None else self.evidence.to_json(),
            "premises": [
                {"kind": p.kind.value, "subject": p.subject, "payload": {k: v for k, v in p.payload}}
                for p in self.assumption_set
            ],
            "attempts": {
                "replays": json.loads(json.dumps(list(self.replays), default=repr)),
                "confirmed": self.confirmed,
                "observation": self.observation if self.evidence is None else None,
                "input_monitor": self.input_monitor if self.evidence is None else None,
            },
        }

    @classmethod
    def _create(cls, *, diagnostics: Optional[Mapping[str, Any]] = None, **fields: Any) -> "ConcreteCounterexampleArtifact":
        fields.setdefault("proof_kind", None)
        fields.setdefault("assumption_set", ())
        fields.setdefault("plan", "")
        fields.setdefault("witness_count", 0)
        fields.setdefault("replays", ())
        fields.setdefault("confirmed", None)
        fields.setdefault("programs", ())
        fields.setdefault("non_decisive_reasons", ())
        fields.setdefault("evidence", None)
        fields.setdefault("observation", None)
        fields.setdefault("input_monitor", None)
        fields.setdefault("inputs", ())
        draft = cls(_factory_token=_CONCRETE_ARTIFACT_FACTORY_TOKEN, artifact_digest="", **fields)
        artifact = cls(
            _factory_token=_CONCRETE_ARTIFACT_FACTORY_TOKEN,
            artifact_digest=_digest(draft.artifact_payload()),
            diagnostics=diagnostics,
            **fields,
        )
        artifact.validate()
        return artifact


def verify_concrete_record(record: Mapping[str, Any], evidence: Optional[Mapping[str, Any]] = None) -> bool:
    """A written record's digests are those of its payload and evidence (no authority needed).

    An issued record names its evidence by reference (``{"column", "record_digest"}``:
    the evidence is in the result's column); pass that column's record as
    ``evidence`` to verify it.
    """
    payload = record.get("artifact_payload")
    if not isinstance(payload, Mapping) or _digest(payload) != record.get("artifact_digest"):
        return False
    named = payload.get("evidence_record_digest")
    written = record.get("evidence")
    if named is None:
        return written is None and evidence is None
    if isinstance(written, Mapping) and "column" in written:
        if written.get("record_digest") != named:
            return False
        written = evidence
    elif evidence is not None and evidence != written:
        return False
    return isinstance(written, Mapping) and verify_evidence_record(written) and written.get("record_digest") == named


# ----------------------------------------------------------------- running

@dataclass(frozen=True)
class ConcreteSubject:
    """What the proof needs of one side's binary, opened by the caller.

    ``executor`` runs functions of the side's program (``ConcreteExecutor``);
    ``abi`` and ``entry_address`` are the executor's ABI model for the
    function and its entry; ``locate`` names a register storage piece;
    ``facts`` identify the program and the executor (sha256, language,
    compiler specification, executor and Ghidra versions).
    """

    executor: Any
    abi: Any
    entry_address: int
    locate: Callable[[str, int, int], Optional[StorageLocation]]
    facts: Mapping[str, Any]
    #: what the proof reads of this side's analysis, as fact handles (Issue #325)
    side_facts: ConcreteSideFacts
    #: the side's return-observation evidence, read only after a confirmation (Issue #327)
    observation_facts: Optional[LazyObservationFacts] = None
    #: the facts the input-validity rules read when they allowed a run (Issue #331)
    permit_facts: Optional[MonitorPermitFacts] = None
    #: the facts every run of this side rests on (Issue #336); without them the
    #: evidence relies on every fact
    execution_facts: Optional[ExecutionBasisFacts] = None

    def __post_init__(self) -> None:
        if type(self.side_facts) is not ConcreteSideFacts:
            raise TypeError("a concrete subject carries its ConcreteSideFacts")
        if self.observation_facts is not None and type(self.observation_facts) is not LazyObservationFacts:
            raise TypeError("a concrete subject's observation evidence is a LazyObservationFacts")
        if self.permit_facts is not None and type(self.permit_facts) is not MonitorPermitFacts:
            raise TypeError("a concrete subject's permit facts are a MonitorPermitFacts")
        if self.execution_facts is not None and type(self.execution_facts) is not ExecutionBasisFacts:
            raise TypeError("a concrete subject's execution basis is an ExecutionBasisFacts")


def _request_core(request: Any) -> Mapping[str, Any]:
    """A request as evidence: everything but the time limit the run was handed
    (it depends on the budget left; a run it stopped is never a confirmation)."""
    record = dict(request_to_json(request))
    record.pop("time_limit_seconds", None)
    return record


def _side_core(subject: "ConcreteSubject") -> Mapping[str, Any]:
    facts = subject.facts
    return {
        "program_sha256": str(facts.get("sha256", "")),
        "language_id": str(facts.get("language_id", "")),
        "compiler_spec_id": str(facts.get("compiler_spec_id", "")),
        "abi_id": getattr(getattr(subject.abi, "abi_id", None), "value", None),
        "entry_address": int(subject.entry_address),
        # the executor opened only after the ABI model matched the program's
        # compiler specification (``ghidra.concrete_executor.open_executor``)
        "abi_conformance": "checked",
    }


def run_concrete_counterexample_proof(
    witnesses: Iterable[Mapping[str, object]],
    subjects: Optional[Tuple[Any, Any]],
    **options: Any,
) -> ConcreteCounterexampleArtifact:
    """``produce_concrete_evidence`` on SMT witnesses (their origin is ``SMT_WITNESS``)."""
    return produce_concrete_evidence(smt_witness_candidates(tuple(witnesses)), subjects, **options)


def produce_concrete_evidence(
    candidates: Iterable[Any],
    subjects: Optional[Tuple[Any, Any]],
    *,
    budget_seconds: float,
    step_limit: int,
    clock: Callable[[], float] = time.monotonic,
    result_occurrence_id: Optional[str] = None,
) -> ConcreteCounterexampleArtifact:
    """Run both sides on the input candidates within ``budget_seconds`` (no
    candidate starts after it, and every run's time limit is what is left of it).

    The producer's entry (Issue #336, E3 stage 2): a sequence of argument vectors
    with their origin (``concrete.input_candidate``), whatever supplies them.
    ``subjects`` holds, per side, a ``ConcreteSubject`` or the reason the side
    was refused (a string, recorded in the artifact's ``plan``).  A confirmed
    difference is re-run once (Issue #336) and recorded as a
    ``ConcreteDisequivalenceEvidence`` bound to ``result_occurrence_id``."""
    candidates = tuple(candidates)[:MAX_WITNESSES]
    if any(not isinstance(candidate, INPUT_CANDIDATE_TYPES) for candidate in candidates):
        raise TypeError("the concrete producer takes input candidates (concrete.input_candidate)")
    inputs = tuple(candidate.provenance() for candidate in candidates)
    witnesses = candidates
    if not witnesses:
        return ConcreteCounterexampleArtifact._create(non_decisive_reasons=(CONCRETE_NO_WITNESS,))
    if subjects is None:
        return ConcreteCounterexampleArtifact._create(
            witness_count=len(witnesses), inputs=inputs, non_decisive_reasons=(CONCRETE_EXECUTOR_UNAVAILABLE,)
        )
    refused = [
        f"side{side}:{subject if isinstance(subject, str) else 'UNAVAILABLE'}"
        for side, subject in enumerate(subjects) if not isinstance(subject, ConcreteSubject)
    ]
    if refused:
        return ConcreteCounterexampleArtifact._create(
            plan="SIDE_REFUSED:" + ";".join(refused),
            witness_count=len(witnesses), inputs=inputs, non_decisive_reasons=(CONCRETE_SIDE_UNAVAILABLE,)
        )
    programs = tuple(dict(subject.facts) for subject in subjects)
    sides = []
    for subject, suffix in zip(subjects, SIDE_SUFFIXES):
        facts = subject.side_facts
        storage = return_storage(facts.return_location, facts.return_value_class, subject.locate)
        if storage is None:
            storage = ReturnStorage(False, ())
        sides.append(ReplaySide(
            subject.abi, subject.entry_address,
            formula_inputs(facts.parameters, suffix, subject.locate), storage,
        ))
    plan = plan_replay(sides[0], sides[1], step_limit)
    if isinstance(plan, PlanRefusal):
        return ConcreteCounterexampleArtifact._create(
            plan=plan.describe(), witness_count=len(witnesses), inputs=inputs, programs=programs,
            non_decisive_reasons=(CONCRETE_PLAN_REFUSED,),
        )
    started = clock()
    spent = {"exhausted": False}

    def may_continue() -> bool:
        if clock() - started >= budget_seconds:
            spent["exhausted"] = True
            return False
        return True

    def time_left() -> float:
        return budget_seconds - (clock() - started)

    replays: Tuple[WitnessReplay, ...] = replay_inputs(
        plan, witnesses, (subjects[0].executor, subjects[1].executor),
        may_continue=may_continue, clock=clock,
        # every run gets what is left: the replay never outlasts its budget
        time_left=time_left,
    )
    records = tuple(replay.to_json() for replay in replays)
    confirmed = next(
        (index for index, replay in enumerate(replays) if replay.status is WitnessStatus.CONFIRMED), None
    )
    diagnostics: dict = {"seconds": round(clock() - started, 4), "replayed": len(replays),
                         "budget_seconds": round(float(budget_seconds), 4)}
    common = dict(plan="OK", witness_count=len(witnesses), inputs=inputs, replays=records, programs=programs)
    if confirmed is None:
        reasons = [CONCRETE_NOT_CONFIRMED]
        if spent["exhausted"]:
            reasons.append(CONCRETE_BUDGET_EXHAUSTED)
        return ConcreteCounterexampleArtifact._create(
            non_decisive_reasons=tuple(reasons), diagnostics=diagnostics, **common,
        )
    replay = replays[confirmed]
    observation, evidence = classify_observation(plan, subjects, replay)
    record = observation.to_json()
    diagnostics["observation_evidence"] = evidence
    confirmed_results = replay.results
    # Issue #331: the pair's M1 record
    input_monitor = pair_monitor_json(confirmed_results[0], confirmed_results[1])
    if observation.conflict:
        # Issue #327: evidence contradicts the compared observation; refuse the difference
        # (the replay records stay; a conflict is about the pair, so no later witness is tried)
        return ConcreteCounterexampleArtifact._create(
            non_decisive_reasons=(CONCRETE_OBSERVATION_CONFLICT,), diagnostics=diagnostics,
            observation=record, input_monitor=input_monitor, **common,
        )
    # Issue #336: re-run the confirmed request; the whole result must be the same
    left = time_left()
    if left <= 0:
        diagnostics["seconds"] = round(clock() - started, 4)
        return ConcreteCounterexampleArtifact._create(
            non_decisive_reasons=(CONCRETE_DETERMINISM_UNCHECKED, CONCRETE_BUDGET_EXHAUSTED),
            diagnostics=diagnostics, observation=record, input_monitor=input_monitor, **common,
        )
    rerun_started = clock()
    rerun = tuple(
        subject.executor.execute(replace(request, time_limit_seconds=max(0.0, float(time_left()))))
        for subject, request in zip(subjects, replay.requests)
    )
    diagnostics["rerun_seconds"] = round(clock() - rerun_started, 4)
    first = [result_to_json(result) for result in confirmed_results]
    again = [result_to_json(result) for result in rerun]
    matched = first == again
    for subject, result in zip(subjects, confirmed_results):
        if subject.permit_facts is not None:
            subject.permit_facts.rely_on(permit_fact_kinds(result))
    validity = assess_input_validity(confirmed_results[0], confirmed_results[1])
    premises = concrete_premises(plan, programs, observation, validity)
    reliance = subject_reliance(subjects)
    core = {
        "schema": CONCRETE_EVIDENCE_SCHEMA,
        "versions": {
            "adapter": CONCRETE_PROOF_ADAPTER_VERSION,
            "executor": str(programs[0].get("executor", "")),
            "ghidra": str(programs[0].get("ghidra", "")),
            "ub_monitor_table": UB_MONITOR_TABLE_VERSION,
            "observation_claim": OBSERVATION_CLAIM_VERSION,
            "input_validity": INPUT_VALIDITY_VERSION,
            "input_candidate": INPUT_CANDIDATE_VERSION,
        },
        "sides": [_side_core(subject) for subject in subjects],
        "difference": {
            "input": {
                "origin": replay.origin.value,
                "witness_digest": replay.witness_digest,
                "values": list(replay.values),
                "images": [[[r, v] for r, v in side] for side in replay.images],
            },
            "step_limit": int(plan.step_limit),
            "requests": [_request_core(request) for request in replay.requests],
            "results": first,
            "observed_values": list(replay.observed_values),
            "value_class": plan.observation.arg_class.value,
            "compared": {"compared_bits": observation.compared_bits,
                         "first_difference_bit": record.get("first_difference_bit")},
        },
        "determinism": {"rerun": True, "matched": matched, "rerun_results_digest": _digest(again)},
        "observation": record,
        "input_monitor": input_monitor,
        "input_validity": validity.to_json(),
        "premises": [_premise_json(premise) for premise in premises],
        "reliance": {**reliance.to_json(), "digest": reliance.digest, "annotations": subject_annotations(subjects)},
    }
    evidence_record = ConcreteDisequivalenceEvidence.create(
        core, reliance=reliance, result_occurrence_id=result_occurrence_id,
    )
    diagnostics["seconds"] = round(clock() - started, 4)
    if not matched:
        return ConcreteCounterexampleArtifact._create(
            non_decisive_reasons=(CONCRETE_NONDETERMINISTIC,), diagnostics=diagnostics,
            evidence=evidence_record, observation=record, input_monitor=input_monitor, **common,
        )
    return ConcreteCounterexampleArtifact._create(
        proof_kind=CONDITIONAL_CONCRETE_COUNTEREXAMPLE,
        assumption_set=premises, confirmed=confirmed, diagnostics=diagnostics,
        evidence=evidence_record, observation=record, input_monitor=input_monitor, **common,
    )


def classify_observation(
    plan: ReplayPlan, subjects: Sequence[Any], replay: WitnessReplay
) -> Tuple[ObservationClassification, Mapping[str, Any]]:
    """Classify the return observation of a confirmed difference (Issue #327).

    Runs only after the replay confirmed ``replay``: it reads each side's
    observation evidence (``LazyObservationFacts``) and never changes the
    comparison range R_C, which is what the comparison read
    (``concrete.observation.compared_extent``).
    """
    observed = tuple(result.observed(location.register) for result, location in zip(replay.results, plan.observation.locations))
    extent = compared_extent(plan.observation, observed[0], observed[1])
    if extent is None:  # pragma: no cover - a confirmed replay always has a difference
        raise ValueError("a confirmed replay has no compared difference")
    sides = []
    evidence = {}
    for index, (subject, location, value) in enumerate(zip(subjects, plan.observation.locations, observed)):
        lazy = getattr(subject, "observation_facts", None)
        facts = lazy.get() if lazy is not None else None
        demand_status = facts.caller_demand_status if facts is not None else (
            EvidenceStatus.FAILED if lazy is not None else EvidenceStatus.NOT_CONSULTED)
        parity_status = facts.smt_parity_status if facts is not None else demand_status
        demand = facts.caller_demand.value if facts is not None and facts.caller_demand is not None else None
        parity = facts.smt_parity.value if facts is not None and facts.smt_parity is not None else None
        evidence[f"side{index}"] = {
            "caller_demand": _plain(demand) if demand_status is EvidenceStatus.CONSULTED else None,
            "smt_parity": _plain(parity) if parity_status is EvidenceStatus.CONSULTED else None,
            "failure": None if lazy is None else lazy.failure,
        }
        side = classify_side(
            index,
            value_class=location.arg_class.value,
            register=location.register,
            prototype_width_bits=8 * location.width_bytes,
            caller_demand=demand, caller_demand_status=demand_status,
            smt_parity=parity, parity_status=parity_status,
            executed_format=(value.value_format.value if value is not None and value.value_format is not None
                             and location.arg_class.value == "FP" else None),
            single_class_return=getattr(getattr(subject, "abi", None), "single_class_return", False) is True,
        )
        if lazy is not None:
            lazy.rely_on(relied_methods(side))
        sides.append(side)
    return classify_pair(sides[0], sides[1], compared_bits=extent.compared_bits,
                         first_difference_bit=extent.first_difference_bit, evidence=evidence), evidence


def _plain(value: Any) -> Any:
    """A read-only handle value as plain JSON data (MappingProxy / tuple -> dict / list)."""
    if isinstance(value, Mapping):
        return {str(k): _plain(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_plain(v) for v in value]
    return value
