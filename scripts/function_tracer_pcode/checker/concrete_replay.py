# -*- coding: utf-8 -*-
"""Opening the concrete executors of a pair in the checker's process (#18, C2).

The checker already holds both programs, imported and analysed, in the
worker's JVM.  The concrete replay of the solver's witnesses
(``proof.concrete_counterexample``) runs on those same ``Program`` objects:
no second JVM, no second import or analysis of a binary.  This module opens
one executor per side (``ghidra.concrete_executor.open_executor``, which
checks the ABI model against the program's compiler specification) and
describes the function each side runs.

It is configured by the CLI (``ConcreteReplayOptions``); a checker built
without options -- library callers, the recorded-fixture replay, whose
programs are recordings -- never opens an executor.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from typing import Any, Dict, Mapping, Optional, Tuple, Union

from scripts.function_tracer_pcode.core.fact_reliance import (
    FactHandle,
    FactKind,
    FactProvenance,
    FactSide,
    FactSlot,
    FactTarget,
)
from scripts.function_tracer_pcode.concrete.observation_claim import EvidenceStatus
from scripts.function_tracer_pcode.core.signature import is_pointer_data_type
from scripts.function_tracer_pcode.proof.concrete_counterexample import (
    ConcreteSideFacts,
    ConcreteSubject,
    ExecutionBasisFacts,
    LazyObservationFacts,
    MonitorPermitFacts,
    ReturnObservationFacts,
)

#: The stages of concrete execution a run can enable (Issue #323, C4).  The
#: registry and its order are owned by the stage plan (``concrete.stage_plan``,
#: Issue #348); the runner's setting, the analysis config identity and the
#: per-pair record all name stages from it.  A new stage (C5: fixed-input search)
#: is one more entry there plus its CLI flags.
from scripts.function_tracer_pcode.concrete.stage_plan import (
    CONCRETE_STAGES,
    DEFAULT_RUN_TIME_LIMIT_SECONDS,
    DEFAULT_STEP_LIMIT,
    MODE_PRODUCTION,
    STAGE_WITNESS_REPLAY,
    ConcreteStagePlan,
    effective_stage_plan,
)

#: Schema of the per-pair record of the concrete-execution setting
#: (``diagnostics.concrete_execution_setting``).
CONCRETE_SETTING_SCHEMA = "concrete-execution-setting-v1"
#: Why the requested stages cannot run in this pair (``inactive_reason``).
INACTIVE_NOT_REQUESTED = "not_requested"
INACTIVE_NO_ANALYSIS_DEADLINE = "no_analysis_deadline"


@dataclass(frozen=True)
class ConcreteReplayOptions:
    """Budgets of the concrete replay of one pair.

    ``budget_seconds`` bounds the replay of all witnesses (and never extends
    the pair's analysis deadline: the lane takes the smaller of the two);
    ``run_time_limit_seconds`` and ``step_limit`` bound one run.
    """

    budget_seconds: float = 60.0
    run_time_limit_seconds: float = float(DEFAULT_RUN_TIME_LIMIT_SECONDS)
    step_limit: int = DEFAULT_STEP_LIMIT
    #: Issue #344 (E5 PR-B): whether a concrete counterexample may be promoted to the
    #: main verdict (``off`` by default; the runners refuse ``on`` before any pair runs)
    main_promotion: str = "off"

    def __post_init__(self) -> None:
        if self.main_promotion not in ("off", "on"):
            raise ValueError("concrete main promotion is 'off' or 'on'")


def concrete_stage_plan(
    options: Optional[ConcreteReplayOptions],
    analysis_deadline_seconds: Optional[float],
) -> ConcreteStagePlan:
    """The stage plan these options actually run (Issue #348): the effective one.

    No options (replay disabled) is the plan without stages; options without an
    analysis deadline are too (concrete execution runs only inside the deadline).
    The runner records the same effective plan, so the two can be compared.
    """

    deadline = (
        isinstance(analysis_deadline_seconds, (int, float))
        and not isinstance(analysis_deadline_seconds, bool)
    )
    if options is None:
        return effective_stage_plan(
            requested_stages=(), budget_seconds=0, deadline_active=deadline,
        )
    return effective_stage_plan(
        requested_stages=(STAGE_WITNESS_REPLAY,),
        budget_seconds=options.budget_seconds,
        deadline_active=deadline,
        mode=MODE_PRODUCTION,
        run_time_limit_seconds=options.run_time_limit_seconds,
        step_limit=options.step_limit,
    )


def concrete_execution_setting(
    options: Optional[ConcreteReplayOptions],
    analysis_deadline_seconds: Optional[float],
) -> Dict[str, Any]:
    """The concrete-execution setting one pair ran under (Issue #323, C4).

    A diagnostic, never a verdict input: it lets an evaluation check, pair by
    pair, that the setting its run manifest declares is the one each pair
    actually had.  ``stages`` are the requested ones; ``effective_stages`` are
    those that can run, which needs an analysis deadline (the replay runs only
    inside it: ``authority.decision.concrete_producer.producer_budget``).
    Whether a stage then did run for this pair (only an unconditional UNKNOWN
    pair with witnesses reaches it) is recorded by the stage itself.
    """

    stages = [STAGE_WITNESS_REPLAY] if options is not None else []
    deadline = (
        float(analysis_deadline_seconds)
        if isinstance(analysis_deadline_seconds, (int, float))
        and not isinstance(analysis_deadline_seconds, bool)
        else None
    )
    if not stages:
        inactive = INACTIVE_NOT_REQUESTED
    elif deadline is None:
        inactive = INACTIVE_NO_ANALYSIS_DEADLINE
    else:
        inactive = None
    return {
        "schema": CONCRETE_SETTING_SCHEMA,
        "stages": stages,
        "effective_stages": [] if inactive is not None else list(stages),
        "inactive_reason": inactive,
        "budget_seconds": None if options is None else float(options.budget_seconds),
        "run_time_limit_seconds": None if options is None else float(options.run_time_limit_seconds),
        "step_limit": None if options is None else int(options.step_limit),
        "analysis_deadline_seconds": deadline,
        # Issue #344: recorded only when on (an off record is the one it always was)
        **({"main_promotion": "on"} if options is not None and options.main_promotion == "on" else {}),
    }


def _entry(analysis: Any) -> Optional[int]:
    """The function's entry offset, from the analysis' typed function reference."""
    offset = getattr(getattr(analysis, "function_ref", None), "entry_offset", None)
    return offset if type(offset) is int else None


#: The producer site of the side facts (the one module that reads an analysis for
#: the concrete proof; Issue #325).
SIDE_FACTS_PRODUCER_SITE = "checker.concrete_replay.concrete_side_facts"
#: Why the side facts' provenance is unrecorded: no execution basis was given, or
#: the analysis does not say which type hypotheses it carries (Issue #336).
SIDE_FACTS_UNRECORDED_REASON = "analysis_phase_and_type_hypothesis_not_recorded"
#: The rule the side facts are derived with: the return analysis of Ghidra's
#: decompilation of the entry (its parameter records, return storage and type).
SIDE_FACTS_RULE = "return_analysis_signature_v1"
#: The producer site of the execution basis facts (Issue #336).
EXECUTION_FACTS_PRODUCER_SITE = "checker.concrete_replay.execution_basis_facts"


def type_hypothesis_handle(analysis: Any, side: FactSide) -> Optional[FactHandle]:
    """The ``TYPE_HYPOTHESIS`` leaf of an analysis that carries signature
    hypotheses (a retry phase re-analysed it under them), or ``None`` when it
    carries none.  Raises ``LookupError`` when the analysis does not say."""
    hypotheses = getattr(analysis, "signature_hypotheses", None)
    if not isinstance(hypotheses, (list, tuple)):
        raise LookupError("the analysis does not record its signature hypotheses")
    if not hypotheses:
        return None
    encoded = json.dumps(list(hypotheses), sort_keys=True, separators=(",", ":"), default=str)
    digest = hashlib.sha256(encoded.encode("utf-8")).hexdigest()
    return FactHandle(
        FactKind.TYPE_HYPOTHESIS, FactTarget(side, FactSlot.FUNCTION),
        provenance=FactProvenance.leaf(
            producer_site=SIDE_FACTS_PRODUCER_SITE, origin=f"signature_hypotheses:{len(hypotheses)}:{digest}",
        ),
        value=len(hypotheses),
    )


def analysis_provenance(analysis: Any, side: FactSide, execution: Optional[Mapping[FactKind, FactHandle]]) -> FactProvenance:
    """Where an analysis' facts come from (Issue #336).

    The return analysis reads Ghidra's decompilation of the entry, which reads
    the program image, Ghidra's code model and the compiler specification (the
    ABI model): those leaves are its upstream.  A retry phase that re-analysed
    the function under signature hypotheses adds their ``TYPE_HYPOTHESIS`` leaf
    (the hypotheses may come from a symbolic result, e.g. the SAT return-type
    fix).  Without an execution basis, or when the analysis does not record its
    hypotheses, the provenance is unrecorded (every fact, fail closed).
    """
    if execution is None:
        return FactProvenance.unrecorded(producer_site=SIDE_FACTS_PRODUCER_SITE, reason=SIDE_FACTS_UNRECORDED_REASON)
    try:
        hypothesis = type_hypothesis_handle(analysis, side)
    except LookupError:
        return FactProvenance.unrecorded(producer_site=SIDE_FACTS_PRODUCER_SITE, reason=SIDE_FACTS_UNRECORDED_REASON)
    upstream = [execution[FactKind.PROGRAM_IMAGE], execution[FactKind.PROGRAM_CODE_MODEL], execution[FactKind.ABI_MODEL]]
    if hypothesis is not None:
        upstream.append(hypothesis)
    return FactProvenance.derived(producer_site=SIDE_FACTS_PRODUCER_SITE, rule=SIDE_FACTS_RULE, upstream=upstream)


def concrete_side_facts(
    analysis: Any, side: FactSide, execution: Optional[Mapping[FactKind, FactHandle]] = None,
) -> ConcreteSideFacts:
    """The facts the concrete proof reads of one side's analysis, as fact handles.

    This is the only place the concrete proof's inputs touch an analysis
    object.  The values are what ``proof.concrete_counterexample`` used to read
    directly (the parameter records, the return storage descriptor and the
    return's pointer class).  Their provenance (Issue #336) is derived from the
    side's execution basis and, when the analysis carries signature
    hypotheses, their ``TYPE_HYPOTHESIS`` leaf; without ``execution`` it is
    unrecorded (every fact, fail closed).
    """

    provenance = analysis_provenance(analysis, side, execution)
    facts = getattr(analysis, "return_abi_facts", None) or {}
    descriptor = facts.get("return_storage_descriptor") or None
    is_pointer = bool(is_pointer_data_type(
        getattr(analysis, "return_type_obj", None), getattr(analysis, "return_type", None)
    ))
    return ConcreteSideFacts(
        parameters=FactHandle(
            FactKind.PARAMETER_STORAGE, FactTarget(side, FactSlot.PARAMETERS),
            provenance=provenance, value=getattr(analysis, "parameters", None) or (),
        ),
        return_location=FactHandle(
            FactKind.RETURN_LOCATION, FactTarget(side, FactSlot.RETURN),
            provenance=provenance, value=descriptor,
        ),
        return_value_class=FactHandle(
            FactKind.RETURN_VALUE_CLASS, FactTarget(side, FactSlot.RETURN),
            provenance=provenance, value={"is_pointer": is_pointer},
        ),
    )


#: The producer site of the return-observation facts (Issue #327).
OBSERVATION_FACTS_PRODUCER_SITE = "checker.concrete_replay.return_observation_facts"
#: Why the SMT_PARITY fact's provenance is unrecorded: the return-width proof ran on an analysis
#: that may come from a type-hypothesis phase (recorded in E3).
SMT_PARITY_UNRECORDED_REASON = "return_width_proof_analysis_phase_not_recorded"


def smt_parity_of_side(observation_inputs: Optional[Mapping[str, Any]], side: FactSide, analysis: Any) -> Optional[Dict[str, Any]]:
    """The SMT_PARITY level of one side (Issue #327), from the lane's inputs.

    ``complete`` holds only when the pair's final projection has no active cause
    of the return-width / ABI-width domain **and every return member** of this
    side's final analysis (each index of ``analysis.returns``) is covered by an
    applicable completed unary return-width proof of this side's function (same
    side, same entry).  A member never proved, a proof of another phase's
    analysis, a function whose returns are unknown: not complete.
    ``payload_bits`` is the smallest payload width among the covering proofs.
    ``None`` when the lane gave no inputs.  This is an evidence level of an
    *assumed* element, never verification.
    """
    if not isinstance(observation_inputs, Mapping):
        return None
    side_key = "function1" if side is FactSide.LEFT else "function2"
    entry = _entry(analysis)
    returns = getattr(analysis, "returns", None)
    member_count = len(returns) if isinstance(returns, (list, tuple)) else 0
    covered = set()
    widths = []
    for record in observation_inputs.get("completed") or ():
        if (not isinstance(record, Mapping) or record.get("side") != side_key or record.get("applicable") is not True
                or entry is None or record.get("entry") != entry):
            continue
        covered.update(i for i in record.get("members") or () if type(i) is int)
        widths.append(record.get("payload_bits"))
    complete = (
        observation_inputs.get("return_width_domain_active") is False
        and member_count > 0
        and covered >= set(range(member_count))
    )
    known = [w for w in widths if type(w) is int and w > 0]
    return {
        "complete": complete,
        "payload_bits": min(known) if complete and known else None,
        "members": member_count,
        "covered": len(covered & set(range(member_count))),
    }


def program_fact_handles(program_facts: Any, abi: Any, side: FactSide, producer_site: str) -> Dict[FactKind, FactHandle]:
    """The leaf facts of one side's program and ABI model, as handles.

    ``PROGRAM_IMAGE``: the loaded image (its blocks, their ranges and
    attributes), named by the program's sha256.  ``PROGRAM_CODE_MODEL``: what
    Ghidra's auto-analysis built from it (instructions, function boundaries,
    call references, symbols), an analysis stage of its own named by the
    Ghidra version.  ``ABI_MODEL``: the concrete layer's ABI model.
    """
    facts = program_facts if isinstance(program_facts, Mapping) else {}
    sha = str(facts.get("sha256") or getattr(program_facts, "sha256", "") or "")
    abi_id = getattr(getattr(abi, "abi_id", None), "value", None) or str(getattr(abi, "abi_id", ""))
    ghidra = str(facts.get("ghidra") or "")
    return {
        FactKind.PROGRAM_IMAGE: FactHandle(
            FactKind.PROGRAM_IMAGE, FactTarget(side, FactSlot.PROGRAM),
            provenance=FactProvenance.leaf(producer_site=producer_site, origin=f"program_sha256:{sha or 'unknown'}"),
            value=sha,
        ),
        FactKind.PROGRAM_CODE_MODEL: FactHandle(
            FactKind.PROGRAM_CODE_MODEL, FactTarget(side, FactSlot.PROGRAM),
            provenance=FactProvenance.leaf(
                producer_site=producer_site,
                origin=f"ghidra_auto_analysis:{ghidra or 'unknown'}:program_sha256:{sha or 'unknown'}",
            ),
            value={"ghidra": ghidra, "program_sha256": sha},
        ),
        FactKind.ABI_MODEL: FactHandle(
            FactKind.ABI_MODEL, FactTarget(side, FactSlot.FUNCTION),
            provenance=FactProvenance.leaf(producer_site=producer_site, origin=f"abi_model:{abi_id or 'unknown'}"),
            value=abi_id,
        ),
    }


#: The producer site of the input-validity rules' permit facts (Issue #331).
MONITOR_PERMIT_FACTS_PRODUCER_SITE = "checker.concrete_replay.monitor_permit_facts"


def monitor_permit_facts(program_facts: Any, abi: Any, side: FactSide) -> MonitorPermitFacts:
    """The facts the input-validity rules of one side read when they allow a run
    (Issue #331): the program image, Ghidra's function entries and the ABI model."""
    return MonitorPermitFacts(program_fact_handles(program_facts, abi, side, MONITOR_PERMIT_FACTS_PRODUCER_SITE))


def return_observation_facts(
    program: Any,
    entry: int,
    abi: Any,
    program_facts: Any,
    side: FactSide,
    smt_parity: Optional[Mapping[str, Any]],
    parity_provenance: Optional[FactProvenance] = None,
) -> ReturnObservationFacts:
    """The evidence about one side's return observation (Issue #327), as fact handles.

    Called lazily by the proof, only after a witness confirmed a difference.  It
    reads nothing once the pair's analysis deadline has passed, and stops the
    callers' scan when it passes (the scan is then not evidence).
    """
    from scripts.function_tracer_pcode.core.deadline import active_deadline
    from scripts.function_tracer_pcode.ghidra.return_use_evidence import (
        RETURN_USE_EVIDENCE_VERSION,
        scan_return_use_or_failure,
    )

    deadline = active_deadline()

    def expired() -> bool:
        return deadline is not None and deadline.remaining_seconds() <= 0

    if expired():
        return ReturnObservationFacts(None, EvidenceStatus.DEADLINE, None, EvidenceStatus.DEADLINE)
    target = FactTarget(side, FactSlot.RETURN)
    if smt_parity is None:
        parity_handle, parity_status = None, EvidenceStatus.NOT_CONSULTED
    else:
        parity_handle = FactHandle(
            FactKind.RETURN_PAYLOAD_WIDTH, target,
            # an annotation of an assumed element (never relied on): its provenance is the
            # analysis the return-width proof ran on (Issue #336), else unrecorded
            provenance=parity_provenance or FactProvenance.unrecorded(
                producer_site=OBSERVATION_FACTS_PRODUCER_SITE, reason=SMT_PARITY_UNRECORDED_REASON,
            ),
            value=dict(smt_parity),
        )
        parity_status = EvidenceStatus.CONSULTED
    evidence = scan_return_use_or_failure(
        program, entry, {"INT": abi.int_return_register, "FP": abi.fp_return_register}, should_stop=expired,
    )
    status = {
        "SCANNED": EvidenceStatus.CONSULTED, "STOPPED": EvidenceStatus.DEADLINE,
    }.get(evidence.status, EvidenceStatus.FAILED)
    handles = program_fact_handles(program_facts, abi, side, OBSERVATION_FACTS_PRODUCER_SITE)
    image, code_model, model = (
        handles[FactKind.PROGRAM_IMAGE], handles[FactKind.PROGRAM_CODE_MODEL], handles[FactKind.ABI_MODEL],
    )
    demand = FactHandle(
        FactKind.RETURN_CALLER_DEMAND, target,
        provenance=FactProvenance.derived(
            producer_site=OBSERVATION_FACTS_PRODUCER_SITE, rule=RETURN_USE_EVIDENCE_VERSION,
            upstream=(image, code_model, model),
        ),
        value=evidence.to_json(),
    )
    return ReturnObservationFacts(demand, status, parity_handle, parity_status)


def open_concrete_subjects(
    programs: Tuple[Any, Any],
    analyses: Tuple[Any, Any],
    options: ConcreteReplayOptions,
    observation_inputs: Optional[Mapping[str, Any]] = None,
) -> Tuple[Union[ConcreteSubject, str], Union[ConcreteSubject, str]]:
    """One ``ConcreteSubject`` per side, or the reason the concrete layer
    refuses that side (an unmodelled program, a calling convention other than
    the ABI model's, no function at the entry)."""
    from scripts.function_tracer_pcode.ghidra.concrete_executor import (
        ExecutorRefusal,
        open_executor,
    )

    subjects = []
    for program, analysis, side in zip(programs, analyses, (FactSide.LEFT, FactSide.RIGHT)):
        entry = _entry(analysis)
        executor = open_executor(program, time_limit_seconds=options.run_time_limit_seconds)
        if entry is None:
            subjects.append("ENTRY_UNKNOWN")
            continue
        if isinstance(executor, ExecutorRefusal):
            subjects.append(f"{executor.reason.value}:{executor.detail}"[:200])
            continue
        abi = executor.function_abi(entry)
        if isinstance(abi, ExecutorRefusal):
            subjects.append(f"{abi.reason.value}:{abi.detail}"[:200])
            continue
        parity = smt_parity_of_side(observation_inputs, side, analysis)
        # Issue #336: the facts every run of this side rests on; the analysis'
        # facts derive from them
        execution = program_fact_handles(executor.program_facts, abi, side, EXECUTION_FACTS_PRODUCER_SITE)
        side_facts = concrete_side_facts(analysis, side, execution)
        parity_provenance = side_facts.parameters.provenance
        subjects.append(ConcreteSubject(
            executor, abi, entry, executor.register_location, executor.program_facts,
            side_facts,
            LazyObservationFacts(
                lambda program=program, entry=entry, abi=abi, facts=executor.program_facts, side=side, parity=parity,
                parity_provenance=parity_provenance:
                return_observation_facts(program, entry, abi, facts, side, parity, parity_provenance)
            ),
            monitor_permit_facts(executor.program_facts, abi, side),
            ExecutionBasisFacts(execution),
        ))
    return subjects[0], subjects[1]


def _impl_concrete_replay_subjects(self, analysis1: Any, analysis2: Any, observation_inputs: Optional[Mapping[str, Any]] = None):
    """The checker's concrete subjects for the pair it is checking, or ``None``
    when the replay is off or the checker holds no programs.  ``observation_inputs``
    are the lane's SMT_PARITY inputs (Issue #327)."""
    options = getattr(self, "concrete_replay", None)
    programs = getattr(self, "_active_programs", None)
    if options is None or programs is None:
        return None
    return open_concrete_subjects(programs, (analysis1, analysis2), options, observation_inputs)
