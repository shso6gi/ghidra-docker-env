"""One NOT_EQ proof contract for SMT and concrete evidence (Issue #344, E5 PR-A).

Plan v2.3 §1.1 (D14): every NOT_EQ -- main or conditional, SMT or concrete --
records how far its claim is shown, under one contract common to the proof
methods; the existing SMT main verdict does not change; a condition that is
not shown is never treated as proved.  This module owns that contract:

* ``NotEqContractCondition`` -- the closed list of conditions of contract
  ``not-eq-contract-v1``;
* ``ConditionState`` -- each condition is ``ESTABLISHED`` (checked and shown),
  ``UNESTABLISHED`` (checked, not shown), ``UNCHECKED`` (no check exists or
  none ran) or ``NOT_APPLICABLE`` (not part of the method's contract), always
  with a closed ``ConditionBasis`` and the references it rests on;
* ``assess_conditions`` -- the **one** pure function from a record's recorded
  inputs to its condition states.  The authority builds a record with it and a
  report re-checks a serialized record with it (the same function);
* the record / column types, their digest and the strict reader.

What it does **not** do: decide anything.  The record is written after the
decision and is never a decision input.  Promotion of a concrete counterexample
to the main verdict is a separate, default-off judgment (PR-B), and the
classification of an EQ / NOT_EQ disagreement is another one; neither lives
here.  ``PROMOTION_REQUIRED_CONDITIONS`` only names, per contract version, the
conditions such a judgment would require (v1: every condition of the concrete
family, V2 included -- plan v2 §4.4); D16 decides the final set as a new
version.

User decisions this follows (2026-12-05):
* an SMT counterexample's M2 record is bound to the counterexample's formula
  and never yields V1 (``proof.ub.binding``): every SMT NOT_EQ is V0;
* ``SMT_PARITY`` is not an observation check: an SMT NOT_EQ's observation is
  ``UNCHECKED``, and an observation element assumed at ``SMT_PARITY`` level
  never establishes ``OBSERVATION_VERIFIED_RANGE``;
* E4's guard declarations are admitted for the conditional lane only: a concrete
  NOT_EQ spared by any of them does not establish
  ``DECLARATIONS_ADMITTED_FOR_MAIN``.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Tuple

from scripts.function_tracer_pcode.authority.contracts import authority_digest

NOT_EQ_CONTRACT_VERSION = "not-eq-contract-v1"
NOT_EQ_CONTRACT_SCHEMA = "not-eq-contract-column-v1"
NOT_EQ_CONTRACT_RECORD_SCHEMA = "not-eq-contract-record-v1"

#: The encoded size a column may take (it is never truncated: a larger column is
#: not attached, and the report counts the pair).  The output bound reads this.
NOT_EQ_CONTRACT_MAX_BYTES = 16384

#: At most one record per NOT_EQ proof family of one lane (SMT and concrete).
MAX_NOT_EQ_CONTRACT_RECORDS = 2


def encoded_size(payload: Mapping[str, Any]) -> int:
    """The size under the widest encoding the result uses (ASCII escapes, spaced
    separators): an upper bound of the column's size in the result (#110)."""

    return len(json.dumps(payload, sort_keys=True, ensure_ascii=True, separators=(", ", ": ")).encode("utf-8"))


class ConditionState(str, Enum):
    ESTABLISHED = "ESTABLISHED"
    UNESTABLISHED = "UNESTABLISHED"
    UNCHECKED = "UNCHECKED"
    NOT_APPLICABLE = "NOT_APPLICABLE"


class NotEqContractCondition(str, Enum):
    """The conditions of ``not-eq-contract-v1`` (plan v2 §4.1)."""

    #: the two binaries were run on the input and returned different values
    BINARY_EXECUTION_CONFIRMED = "BINARY_EXECUTION_CONFIRMED"
    #: the analysis the formula was built from is safe (SAT-safety rows resolved)
    ANALYSIS_SAFETY = "ANALYSIS_SAFETY"
    #: every research U_RUN UB kind is closed for the input (the V1 level)
    INPUT_U_RUN_CLOSED = "INPUT_U_RUN_CLOSED"
    #: the input is a valid input of both sources (U_CT and U_SRC closed: V2)
    INPUT_SOURCE_VALID = "INPUT_SOURCE_VALID"
    #: the difference lies in return bits every observation element verifies (R_V)
    OBSERVATION_VERIFIED_RANGE = "OBSERVATION_VERIFIED_RANGE"
    #: argument storage and widths are shown by an input surface independent of the analysis
    INPUT_SURFACE_VERIFIED = "INPUT_SURFACE_VERIFIED"
    #: the evidence's reliance is a recorded closure with no hypothesis leaf
    RELIANCE_CLOSED = "RELIANCE_CLOSED"
    #: every guard declaration that spared the evidence is admitted for the main verdict
    DECLARATIONS_ADMITTED_FOR_MAIN = "DECLARATIONS_ADMITTED_FOR_MAIN"
    #: the four verification layers of the reliance (plan v2.1 §3.3) are in place
    RELIANCE_FOUR_LAYERS = "RELIANCE_FOUR_LAYERS"
    #: the returned value class is one the contract version covers (v1: INT)
    VALUE_CLASS_ADMITTED = "VALUE_CLASS_ADMITTED"
    #: no open soundness issue of the hazard table applies to the runs
    NO_OPEN_HAZARD = "NO_OPEN_HAZARD"
    #: no EQ-side proof of the pair (decisive or conditional) stands next to the NOT_EQ
    NO_EQ_SIDE_EVIDENCE = "NO_EQ_SIDE_EVIDENCE"
    #: the record's premises are the research premise manifest's: every component
    #: was read, and (concrete) every evidence version and ABI id is the manifest's
    PREMISE_MANIFEST_CONSISTENT = "PREMISE_MANIFEST_CONSISTENT"
    #: the manifest is bound into the execution identity (E6); recording it is not binding it
    PREMISE_MANIFEST_IN_IDENTITY = "PREMISE_MANIFEST_IN_IDENTITY"


class ConditionBasis(str, Enum):
    """Why a condition has its state (closed: no free text in a record)."""

    E3_ISSUANCE = "E3_ISSUANCE"
    NO_RUN_IN_PRODUCTION = "NO_RUN_IN_PRODUCTION"
    SAT_SAFETY_RESOLVED = "SAT_SAFETY_RESOLVED"
    CONDITIONAL_SAFETY_REASONS_EMPTY = "CONDITIONAL_SAFETY_REASONS_EMPTY"
    FAMILY_CONTRACT_EXCLUDES = "FAMILY_CONTRACT_EXCLUDES"
    M1_CONDITION_A = "M1_CONDITION_A"
    M1_NOT_CLOSED = "M1_NOT_CLOSED"
    M2_INCOMPLETE = "M2_INCOMPLETE"
    M2_UNBOUND = "M2_UNBOUND"
    NO_PRODUCTION_MEANS = "NO_PRODUCTION_MEANS"
    DIFFERENCE_IN_VERIFIED_RANGE = "DIFFERENCE_IN_VERIFIED_RANGE"
    DIFFERENCE_IN_ASSUMED_RANGE = "DIFFERENCE_IN_ASSUMED_RANGE"
    SMT_PARITY_IS_NOT_VERIFICATION = "SMT_PARITY_IS_NOT_VERIFICATION"
    F1_NOT_IMPLEMENTED = "F1_NOT_IMPLEMENTED"
    RELIANCE_CLOSURE = "RELIANCE_CLOSURE"
    RELIANCE_TYPE_HYPOTHESIS = "RELIANCE_TYPE_HYPOTHESIS"
    RELIANCE_NOT_CLOSURE = "RELIANCE_NOT_CLOSURE"
    RELIES_ON_ALL_FACTS = "RELIES_ON_ALL_FACTS"
    NO_SPARING_DECLARATION = "NO_SPARING_DECLARATION"
    DECLARATION_NOT_ADMITTED = "DECLARATION_NOT_ADMITTED"
    DECLARATIONS_ADMITTED = "DECLARATIONS_ADMITTED"
    LAYER4_NOT_IMPLEMENTED = "LAYER4_NOT_IMPLEMENTED"
    VALUE_CLASS_INT = "VALUE_CLASS_INT"
    VALUE_CLASS_NOT_COVERED = "VALUE_CLASS_NOT_COVERED"
    VALUE_CLASS_UNRECORDED = "VALUE_CLASS_UNRECORDED"
    HAZARD_APPLIES = "HAZARD_APPLIES"
    HAZARD_MAY_APPLY = "HAZARD_MAY_APPLY"
    HAZARDS_CLEAR = "HAZARDS_CLEAR"
    NO_EQ_RECEIPT = "NO_EQ_RECEIPT"
    EQ_RECEIPT_PRESENT = "EQ_RECEIPT_PRESENT"
    MANIFEST_CONSISTENT = "MANIFEST_CONSISTENT"
    MANIFEST_COMPONENT_UNAVAILABLE = "MANIFEST_COMPONENT_UNAVAILABLE"
    MANIFEST_EVIDENCE_MISMATCH = "MANIFEST_EVIDENCE_MISMATCH"
    E6_IDENTITY_NOT_IMPLEMENTED = "E6_IDENTITY_NOT_IMPLEMENTED"
    #: Issue #348 PR-B: PREMISE_MANIFEST_IN_IDENTITY from the record's binding fact
    NO_EXECUTION_BINDING = "NO_EXECUTION_BINDING"
    EXECUTION_BINDING_NOT_BOUND = "EXECUTION_BINDING_NOT_BOUND"
    GHIDRA_RUNTIME_NOT_MATCHED = "GHIDRA_RUNTIME_NOT_MATCHED"
    MANIFEST_NOT_THE_BOUND_ONE = "MANIFEST_NOT_THE_BOUND_ONE"
    MANIFEST_BOUND_IN_IDENTITY = "MANIFEST_BOUND_IN_IDENTITY"


class ContractFamily(str, Enum):
    SMT_COUNTEREXAMPLE = "SMT_COUNTEREXAMPLE"
    CONCRETE_COUNTEREXAMPLE = "CONCRETE_COUNTEREXAMPLE"


class ContractLane(str, Enum):
    UNCONDITIONAL = "UNCONDITIONAL"
    CONDITIONAL = "CONDITIONAL"


class ValidityLevelName(str, Enum):
    V0 = "V0"
    V1 = "V1"
    V2 = "V2"


class MeansState(str, Enum):
    """What one validity means (plan v2.2 §3) says for one NOT_EQ."""

    #: M1: both runs close every U_RUN row and no row holds a trace (condition A)
    CLOSED_NO_TRACE = "CLOSED_NO_TRACE"
    #: M1: both runs close U_RUN, but a row holds a trace (condition B only)
    CLOSED_WITH_TRACE = "CLOSED_WITH_TRACE"
    #: M1: some U_RUN row is open on a run
    OPEN = "OPEN"
    #: M2: constraints of some forms were bound to the formula; no row closed
    PARTIAL_FORMS = "PARTIAL_FORMS"
    #: M2: no constraint record is bound to the formula
    UNBOUND = "UNBOUND"
    NOT_PERFORMED = "NOT_PERFORMED"
    EVALUATION_ONLY = "EVALUATION_ONLY"
    NOT_ESTABLISHED = "NOT_ESTABLISHED"


class HazardState(str, Enum):
    APPLIES = "APPLIES"
    MAY_APPLY = "MAY_APPLY"
    CLEAR = "CLEAR"


class OpenHazard(str, Enum):
    """The open soundness issues a concrete run can hit (plan v2 §4.4).

    Remove a member (and bump the contract version) when its issue is closed.
    """

    #: #330: MIPS n64 return placement is not modelled, so a class conflict cannot refuse a run
    MIPS_RETURN_PLACEMENT_UNMODELLED = "MIPS_RETURN_PLACEMENT_UNMODELLED"
    #: #333: MIPS PIE local GOT entries are not relocated by Ghidra
    MIPS_PIE_LOCAL_GOT = "MIPS_PIE_LOCAL_GOT"
    #: #335: AArch64 fcvtzu is modelled by the signed TRUNC
    AARCH64_UNSIGNED_FP_CONVERSION = "AARCH64_UNSIGNED_FP_CONVERSION"


HAZARD_ISSUES: Mapping[OpenHazard, int] = {
    OpenHazard.MIPS_RETURN_PLACEMENT_UNMODELLED: 330,
    OpenHazard.MIPS_PIE_LOCAL_GOT: 333,
    OpenHazard.AARCH64_UNSIGNED_FP_CONVERSION: 335,
}

#: The conditions a promotion of a concrete counterexample to the main verdict
#: would require, per contract version (plan v2 §4.4; D16 decides the final set
#: as a new version).  v1: every condition of the concrete family.
PROMOTION_REQUIRED_CONDITIONS: Mapping[str, FrozenSet[NotEqContractCondition]] = {
    NOT_EQ_CONTRACT_VERSION: frozenset(
        condition for condition in NotEqContractCondition
        if condition is not NotEqContractCondition.ANALYSIS_SAFETY
    ),
}

#: Which required conditions cover each residual assumption kind of a concrete
#: record (plan v2 §4.4, v2 §3.3).  This keeps two things apart:
#: ``CONCRETE_PCODE_SEMANTICS`` is moved to the **common premises** (the research
#: premise manifest: covered by the manifest's consistency and its binding into
#: the identity), while the others are **individual guarantees** that must be
#: shown for the pair (input surface / reliance, observation, source validity).
#: A residual assumption not listed here is covered by nothing, and a record that
#: carries one is never promoted.  Every covering condition is required.
RESIDUAL_ASSUMPTION_COVERAGE: Mapping[str, FrozenSet[NotEqContractCondition]] = {
    "CONCRETE_PCODE_SEMANTICS": frozenset({
        NotEqContractCondition.PREMISE_MANIFEST_CONSISTENT,
        NotEqContractCondition.PREMISE_MANIFEST_IN_IDENTITY,
    }),
    "CONCRETE_CALLING_CONVENTION": frozenset({
        NotEqContractCondition.INPUT_SURFACE_VERIFIED,
        NotEqContractCondition.RELIANCE_CLOSED,
        NotEqContractCondition.RELIANCE_FOUR_LAYERS,
    }),
    "CONCRETE_RETURN_OBSERVATION": frozenset({NotEqContractCondition.OBSERVATION_VERIFIED_RANGE}),
    "INPUT_SOURCE_VALIDITY": frozenset({NotEqContractCondition.INPUT_SOURCE_VALID}),
}

#: The coverage table of each contract version (Issue #344 PR-B).  A version has its
#: own table next to its requirement set, so a change of the requirement set (D16, a
#: new version) is judged against the coverage that version declares: a residual
#: assumption whose covering conditions are not all required by the version is
#: uncovered (``residual_coverage``), never silently dropped.
RESIDUAL_ASSUMPTION_COVERAGE_BY_VERSION: Mapping[str, Mapping[str, FrozenSet[NotEqContractCondition]]] = {
    NOT_EQ_CONTRACT_VERSION: RESIDUAL_ASSUMPTION_COVERAGE,
}


def residual_coverage(
    version: Any, residual_assumptions: Any, states: Mapping[NotEqContractCondition, "ConditionState"],
) -> Tuple[Tuple[str, ...], Tuple[str, ...]]:
    """``(uncovered, unestablished)`` of a record's residual assumptions under ``version``.

    ``uncovered`` -- a kind the version's table does not list, lists with no covering
    condition, or covers with a condition the version does not require (also every
    kind, as ``*``, when the version has no table or no requirement set);
    ``unestablished`` -- ``kind:CONDITION`` for each covering condition not
    ``ESTABLISHED``.  Both empty is the only state in which the residual assumptions
    are covered; anything else refuses promotion.
    """

    table = RESIDUAL_ASSUMPTION_COVERAGE_BY_VERSION.get(version)
    required = PROMOTION_REQUIRED_CONDITIONS.get(version)
    kinds = sorted({str(kind) for kind in residual_assumptions})
    if table is None or required is None:
        return tuple(kinds) or ("*",), ()
    uncovered, unestablished = [], []
    for kind in kinds:
        covering = table.get(kind)
        if not covering or not covering <= required:
            uncovered.append(kind)
            continue
        unestablished += [
            f"{kind}:{condition.value}" for condition in sorted(covering, key=lambda c: c.value)
            if states.get(condition) is not ConditionState.ESTABLISHED
        ]
    return tuple(uncovered), tuple(unestablished)

#: The value classes a contract version covers (v1: INT; FP waits on #317).
ADMITTED_VALUE_CLASSES: FrozenSet[str] = frozenset({"INT"})

#: The M1 means of the concrete family read these fields of the E3 validity record.
_VALIDITY_KEYS = ("level", "condition_a", "condition_b", "m1_closed")


# ---------------------------------------------------------------- hazards


def _language_arch(language_id: Any) -> Optional[str]:
    if type(language_id) is not str or not language_id:
        return None
    return language_id.split(":", 1)[0].upper()


def assess_hazards(sides: Sequence[Mapping[str, Any]]) -> Dict[str, str]:
    """The state of each open hazard for one concrete evidence's two runs.

    ``sides`` holds, per side, the facts the predicates read: ``language_id``,
    ``fp_to_integer`` (the run's FP_TO_INTEGER monitor state) and ``trunc`` (how
    many P-code TRUNC the run executed; ``None`` when not recorded).  A missing
    fact means the hazard **may** apply (fail closed).
    """

    states: Dict[str, str] = {}
    arches = [_language_arch(side.get("language_id")) for side in sides]
    if any(arch is None for arch in arches) or len(sides) != 2:
        mips = HazardState.MAY_APPLY
    elif any(arch.startswith("MIPS") for arch in arches):
        mips = HazardState.APPLIES
    else:
        mips = HazardState.CLEAR
    states[OpenHazard.MIPS_RETURN_PLACEMENT_UNMODELLED.value] = mips.value
    # the ELF type that would exclude a PIE is not part of the evidence: a MIPS side may hit it
    states[OpenHazard.MIPS_PIE_LOCAL_GOT.value] = (
        HazardState.CLEAR if mips is HazardState.CLEAR else HazardState.MAY_APPLY
    ).value
    fcvt = HazardState.CLEAR
    for arch, side in zip(arches, sides):
        if arch is None:
            fcvt = HazardState.MAY_APPLY
            continue
        if not arch.startswith("AARCH64"):
            continue
        trunc = side.get("trunc")
        if side.get("fp_to_integer") == "NOT_EXERCISED" and trunc == 0:
            continue
        # a TRUNC ran (fcvtzs and fcvtzu share it) or the facts are missing
        fcvt = HazardState.MAY_APPLY
    states[OpenHazard.AARCH64_UNSIGNED_FP_CONVERSION.value] = fcvt.value
    return states


# ---------------------------------------------------------------- the one assessment


def _condition(condition, state, basis, refs=()) -> Dict[str, Any]:
    return {
        "condition": condition.value,
        "state": state.value,
        "basis": basis.value,
        "refs": sorted({str(ref) for ref in refs if ref}),
    }


def validity_of(inputs: Mapping[str, Any]) -> Dict[str, Any]:
    """The level V and the state of the means M1..M4 (pure, from a record's inputs)."""

    family = ContractFamily(inputs["family"])
    means = {"M3": MeansState.EVALUATION_ONLY.value, "M4": MeansState.NOT_ESTABLISHED.value}
    if family is ContractFamily.SMT_COUNTEREXAMPLE:
        m2 = inputs.get("m2")
        means["M1"] = MeansState.NOT_PERFORMED.value
        means["M2"] = (
            MeansState.PARTIAL_FORMS.value
            if isinstance(m2, Mapping) and m2.get("state") == "BOUND" else MeansState.UNBOUND.value
        )
        # plan v2 §4.1.1: M2 never closes a row here, so an SMT NOT_EQ is V0
        return {"level": ValidityLevelName.V0.value, "means": dict(sorted(means.items()))}
    validity = inputs["validity"]
    level = ValidityLevelName(validity["level"])
    if level is ValidityLevelName.V2:
        raise ValueError("contract v1 has no production means for V2")
    if validity["condition_a"]:
        m1 = MeansState.CLOSED_NO_TRACE
    elif validity["condition_b"]:
        m1 = MeansState.CLOSED_WITH_TRACE
    else:
        m1 = MeansState.OPEN
    if (level is ValidityLevelName.V1) != bool(validity["condition_a"]):
        raise ValueError("an E3 validity record whose level contradicts its condition A")
    means["M1"] = m1.value
    means["M2"] = MeansState.NOT_PERFORMED.value
    return {"level": level.value, "means": dict(sorted(means.items()))}


def assess_conditions(inputs: Mapping[str, Any], *, manifest: Mapping[str, Any]) -> List[Dict[str, Any]]:
    """Every condition's state, basis and references (the one rule; pure).

    ``inputs`` is a record's ``inputs`` member (see ``smt_inputs`` /
    ``concrete_inputs``); ``manifest`` is the column's serialized research
    premise manifest (read strictly here).  Raises ``ValueError`` / ``KeyError``
    / ``TypeError`` on an input it cannot read (the caller does not attach such a
    record).
    """

    from scripts.function_tracer_pcode.authority.decision.research_premises import (
        manifest_consistency,
        validate_manifest_payload,
    )

    components = validate_manifest_payload(manifest)
    manifest_digest = manifest["digest"]

    C, S, B = NotEqContractCondition, ConditionState, ConditionBasis
    family = ContractFamily(inputs["family"])
    out: List[Dict[str, Any]] = []
    eq_side = bool(inputs["eq_side_present"])
    if family is ContractFamily.SMT_COUNTEREXAMPLE:
        m2 = inputs.get("m2")
        bound = isinstance(m2, Mapping) and m2.get("state") == "BOUND"
        formula = m2.get("formula_digest") if isinstance(m2, Mapping) else None
        safety = B(inputs["safety_basis"])
        if safety not in (B.SAT_SAFETY_RESOLVED, B.CONDITIONAL_SAFETY_REASONS_EMPTY):
            raise ValueError(f"not an SMT safety basis: {safety.value}")
        out += [
            _condition(C.BINARY_EXECUTION_CONFIRMED, S.UNCHECKED, B.NO_RUN_IN_PRODUCTION),
            _condition(C.ANALYSIS_SAFETY, S.ESTABLISHED, safety, (inputs.get("proof_artifact_digest"),)),
            _condition(
                C.INPUT_U_RUN_CLOSED,
                S.UNESTABLISHED if bound else S.UNCHECKED,
                B.M2_INCOMPLETE if bound else B.M2_UNBOUND,
                (formula,) if bound else (),
            ),
            _condition(C.INPUT_SOURCE_VALID, S.UNCHECKED, B.NO_PRODUCTION_MEANS),
            _condition(C.OBSERVATION_VERIFIED_RANGE, S.UNCHECKED, B.SMT_PARITY_IS_NOT_VERIFICATION),
            _condition(C.INPUT_SURFACE_VERIFIED, S.UNCHECKED, B.F1_NOT_IMPLEMENTED),
            _condition(C.RELIANCE_CLOSED, S.NOT_APPLICABLE, B.RELIES_ON_ALL_FACTS),
            _condition(C.DECLARATIONS_ADMITTED_FOR_MAIN, S.NOT_APPLICABLE, B.RELIES_ON_ALL_FACTS),
            _condition(C.RELIANCE_FOUR_LAYERS, S.NOT_APPLICABLE, B.RELIES_ON_ALL_FACTS),
            _condition(C.VALUE_CLASS_ADMITTED, S.UNCHECKED, B.VALUE_CLASS_UNRECORDED),
            _condition(C.NO_OPEN_HAZARD, S.NOT_APPLICABLE, B.FAMILY_CONTRACT_EXCLUDES),
        ]
    else:
        validity = validity_of(inputs)
        observation = inputs["observation"]
        reliance = inputs["reliance"]
        sparing = [tuple(item) for item in inputs["sparing_declarations"]]
        value_class = inputs.get("value_class")
        hazards = assess_hazards(inputs["hazard_facts"])
        record_digest = inputs.get("evidence_record_digest")
        out += [
            _condition(C.BINARY_EXECUTION_CONFIRMED, S.ESTABLISHED, B.E3_ISSUANCE, (record_digest,)),
            _condition(C.ANALYSIS_SAFETY, S.NOT_APPLICABLE, B.FAMILY_CONTRACT_EXCLUDES),
            _condition(
                C.INPUT_U_RUN_CLOSED,
                S.ESTABLISHED if validity["level"] == "V1" else S.UNESTABLISHED,
                B.M1_CONDITION_A if validity["level"] == "V1" else B.M1_NOT_CLOSED,
                (record_digest,),
            ),
            _condition(C.INPUT_SOURCE_VALID, S.UNCHECKED, B.NO_PRODUCTION_MEANS),
        ]
        verified = observation["difference_range"] == "VERIFIED_RANGE"
        if observation["difference_range"] not in ("VERIFIED_RANGE", "ASSUMED_RANGE_ONLY"):
            raise ValueError("unknown difference range")
        out.append(_condition(
            C.OBSERVATION_VERIFIED_RANGE,
            S.ESTABLISHED if verified else S.UNESTABLISHED,
            B.DIFFERENCE_IN_VERIFIED_RANGE if verified else B.DIFFERENCE_IN_ASSUMED_RANGE,
            (observation.get("claim_digest"),),
        ))
        out.append(_condition(C.INPUT_SURFACE_VERIFIED, S.UNCHECKED, B.F1_NOT_IMPLEMENTED))
        if reliance["basis"] != "CLOSURE":
            out.append(_condition(C.RELIANCE_CLOSED, S.UNESTABLISHED, B.RELIANCE_NOT_CLOSURE, (reliance.get("digest"),)))
        elif reliance["type_hypothesis"]:
            out.append(_condition(C.RELIANCE_CLOSED, S.UNESTABLISHED, B.RELIANCE_TYPE_HYPOTHESIS, (reliance.get("digest"),)))
        else:
            out.append(_condition(C.RELIANCE_CLOSED, S.ESTABLISHED, B.RELIANCE_CLOSURE, (reliance.get("digest"),)))
        if not sparing:
            out.append(_condition(C.DECLARATIONS_ADMITTED_FOR_MAIN, S.ESTABLISHED, B.NO_SPARING_DECLARATION))
        else:
            missing = [reason for reason, lanes in sparing if ContractLane.UNCONDITIONAL.value not in lanes]
            out.append(_condition(
                C.DECLARATIONS_ADMITTED_FOR_MAIN,
                S.UNESTABLISHED if missing else S.ESTABLISHED,
                B.DECLARATION_NOT_ADMITTED if missing else B.DECLARATIONS_ADMITTED,
                missing or [reason for reason, _lanes in sparing],
            ))
        out.append(_condition(C.RELIANCE_FOUR_LAYERS, S.UNCHECKED, B.LAYER4_NOT_IMPLEMENTED))
        if value_class in ADMITTED_VALUE_CLASSES:
            out.append(_condition(C.VALUE_CLASS_ADMITTED, S.ESTABLISHED, B.VALUE_CLASS_INT))
        elif type(value_class) is str and value_class:
            out.append(_condition(C.VALUE_CLASS_ADMITTED, S.UNESTABLISHED, B.VALUE_CLASS_NOT_COVERED))
        else:
            out.append(_condition(C.VALUE_CLASS_ADMITTED, S.UNCHECKED, B.VALUE_CLASS_UNRECORDED))
        applies = sorted(name for name, state in hazards.items() if state == HazardState.APPLIES.value)
        may = sorted(name for name, state in hazards.items() if state == HazardState.MAY_APPLY.value)
        if applies:
            out.append(_condition(C.NO_OPEN_HAZARD, S.UNESTABLISHED, B.HAZARD_APPLIES, applies))
        elif may:
            out.append(_condition(C.NO_OPEN_HAZARD, S.UNCHECKED, B.HAZARD_MAY_APPLY, may))
        else:
            out.append(_condition(C.NO_OPEN_HAZARD, S.ESTABLISHED, B.HAZARDS_CLEAR))
    out.append(_condition(
        C.NO_EQ_SIDE_EVIDENCE,
        S.UNESTABLISHED if eq_side else S.ESTABLISHED,
        B.EQ_RECEIPT_PRESENT if eq_side else B.NO_EQ_RECEIPT,
    ))
    if family is ContractFamily.CONCRETE_COUNTEREXAMPLE:
        consistency, refs = manifest_consistency(
            components,
            evidence_versions=inputs["versions"],
            abi_ids=[side.get("abi_id") for side in inputs["run_sides"]],
        )
    else:
        consistency, refs = manifest_consistency(components)
    if consistency == "consistent":
        out.append(_condition(C.PREMISE_MANIFEST_CONSISTENT, S.ESTABLISHED, B.MANIFEST_CONSISTENT, (manifest_digest,)))
    else:
        out.append(_condition(
            C.PREMISE_MANIFEST_CONSISTENT,
            S.UNESTABLISHED,
            B.MANIFEST_COMPONENT_UNAVAILABLE if consistency == "unavailable" else B.MANIFEST_EVIDENCE_MISMATCH,
            (manifest_digest, *refs),
        ))
    out.append(_identity_condition(inputs, manifest_digest))
    if [item["condition"] for item in out] != [item.value for item in NotEqContractCondition]:
        raise AssertionError("assess_conditions lists every condition once, in order")
    return out


def _assess_contract_binding_v2(fact: Mapping[str, Any], manifest_digest: str) -> Tuple[str, str]:
    """The ``contract-binding-v2`` rule (Issue #348 PR-B), frozen with its literal values.

    ESTABLISHED only when the fact is ``BOUND``, its running Ghidra matched the
    installed one (``MATCH``) and the premise manifest its binding names is the one
    the column carries; otherwise UNESTABLISHED with the first unmet one.
    """

    if fact["state"] != "BOUND":
        return "UNESTABLISHED", "EXECUTION_BINDING_NOT_BOUND"
    if fact["ghidra_runtime_check"] != "MATCH":
        return "UNESTABLISHED", "GHIDRA_RUNTIME_NOT_MATCHED"
    if fact["premise_manifest_digest"] != manifest_digest:
        return "UNESTABLISHED", "MANIFEST_NOT_THE_BOUND_ONE"
    return "ESTABLISHED", "MANIFEST_BOUND_IN_IDENTITY"


#: How a record's binding fact is assessed, per identity binding protocol (the
#: protocol the fact names, never the protocol of the code reading it).
#:
#: Compatibility policy (Issue #348 PR-B): this table is **append-only**.  A rule is
#: never edited once records were written under it: a change of what establishes
#: ``PREMISE_MANIFEST_IN_IDENTITY`` is a new protocol with a new rule (and a new
#: ``decision_contract.IDENTITY_BINDING_PROTOCOL``).  So an old record re-assesses
#: to what it was written with under any later code, and is never re-interpreted by
#: a later rule.  Whether such a result may be **reused** is a separate question,
#: answered by the descriptor and the pair target (a new protocol changes both, so
#: it is never reused); a fact of a protocol this code does not know is refused by
#: the strict reader, not assessed.
IDENTITY_ASSESSMENT_RULES = {
    "contract-binding-v2": _assess_contract_binding_v2,
}


def _identity_condition(inputs: Mapping[str, Any], manifest_digest: str) -> Dict[str, Any]:
    """``PREMISE_MANIFEST_IN_IDENTITY`` from the record's binding fact (Issue #348 PR-B).

    * no ``identity_binding`` input -- a record written before PR-B: ``UNCHECKED``
      (``E6_IDENTITY_NOT_IMPLEMENTED``), exactly as it was written;
    * ``None`` -- the result ran with no execution binding, so no check could run:
      ``UNCHECKED`` (``NO_EXECUTION_BINDING``);
    * a fact -- the rule of the fact's own protocol (``IDENTITY_ASSESSMENT_RULES``):
      ``ESTABLISHED`` or ``UNESTABLISHED`` with a named basis.

    The fact comes from the result's binding column, and the classifier signs the
    result only when every record's fact is that column's, which it has joined to
    the signed target (``execution_binding.verify_contract_identity_bindings``): a
    CLI value or the record alone never establishes the condition.
    """

    from scripts.function_tracer_pcode.authority.decision.execution_binding import (
        BindingRefused,
        validate_identity_binding_fact,
    )

    C, S, B = NotEqContractCondition, ConditionState, ConditionBasis
    if "identity_binding" not in inputs:
        return _condition(C.PREMISE_MANIFEST_IN_IDENTITY, S.UNCHECKED, B.E6_IDENTITY_NOT_IMPLEMENTED)
    try:
        fact = validate_identity_binding_fact(inputs["identity_binding"])
    except BindingRefused as exc:
        raise ValueError(f"NOT_EQ contract identity binding: {exc}") from exc
    if fact is None:
        return _condition(C.PREMISE_MANIFEST_IN_IDENTITY, S.UNCHECKED, B.NO_EXECUTION_BINDING)
    rule = IDENTITY_ASSESSMENT_RULES.get(fact["protocol"])
    if rule is None:
        raise ValueError(f"NOT_EQ contract identity binding of an unknown protocol: {fact['protocol']!r}")
    state, basis = rule(fact, manifest_digest)
    return _condition(
        C.PREMISE_MANIFEST_IN_IDENTITY, S(state), B(basis),
        (fact["binding_digest"], fact["premise_manifest_digest"]),
    )


# ---------------------------------------------------------------- inputs


def smt_inputs(
    *,
    proof_kind: str,
    proof_artifact_digest: str,
    safety_basis: ConditionBasis,
    m2: Optional[Mapping[str, Any]],
    residual_assumptions: Iterable[str],
    eq_side_present: bool,
    identity_binding: Optional[Mapping[str, Any]],
) -> Dict[str, Any]:
    """The recorded inputs of an SMT counterexample's record.

    ``identity_binding`` is the result's binding fact
    (``execution_binding.identity_binding_fact``; ``None`` when it ran with none)."""

    return {
        "family": ContractFamily.SMT_COUNTEREXAMPLE.value,
        "proof_kind": str(proof_kind),
        "proof_artifact_digest": str(proof_artifact_digest),
        "safety_basis": ConditionBasis(safety_basis).value,
        "m2": None if m2 is None else dict(m2),
        "observation": {"basis": "SMT_STATIC_PROVENANCE"},
        "residual_assumptions": sorted(set(residual_assumptions)),
        "eq_side_present": bool(eq_side_present),
        "identity_binding": _fact(identity_binding),
    }


def concrete_inputs(
    *,
    proof_kind: str,
    evidence_payload: Mapping[str, Any],
    sparing_declarations: Iterable[Tuple[str, Iterable[str]]],
    eq_side_present: bool,
    identity_binding: Optional[Mapping[str, Any]],
) -> Dict[str, Any]:
    """The recorded inputs of a concrete counterexample's record (from its E3 record).

    ``identity_binding`` as in ``smt_inputs``."""

    core = evidence_payload["core"]
    validity = core["input_validity"]
    observation = core["observation"]
    reliance = core["reliance"]
    difference = core["difference"]
    sides = []
    for position, side in enumerate(core["sides"]):
        results = difference.get("results") or ()
        run = results[position] if position < len(results) and isinstance(results[position], Mapping) else {}
        monitor = run.get("ub_monitor") if isinstance(run.get("ub_monitor"), Mapping) else {}
        states = monitor.get("states") if isinstance(monitor.get("states"), Mapping) else {}
        counts = run.get("operation_counts")
        trunc = None
        if isinstance(counts, list):
            trunc = sum(int(count) for name, count in counts if name == "TRUNC")
        sides.append({
            "language_id": side.get("language_id"),
            "fp_to_integer": states.get("FP_TO_INTEGER"),
            "trunc": trunc,
        })
    # the per-side facts of the runs (not premises of the manifest: plan v2 §4.2)
    run_sides = [
        {
            "language_id": side.get("language_id"),
            "compiler_spec_id": side.get("compiler_spec_id"),
            "abi_id": side.get("abi_id"),
            "program_sha256": side.get("program_sha256"),
        }
        for side in core["sides"]
    ]
    observation_sides = []
    for side in observation.get("sides") or ():
        observation_sides.append({
            "register": side.get("register"),
            "value_class": side.get("value_class"),
            "elements": {
                element.get("element"): [element.get("state"), element.get("basis")]
                for element in side.get("elements") or ()
                if isinstance(element, Mapping)
            },
        })
    return {
        "family": ContractFamily.CONCRETE_COUNTEREXAMPLE.value,
        "proof_kind": str(proof_kind),
        "evidence_record_digest": evidence_payload.get("record_digest"),
        "validity": {key: validity[key] for key in _VALIDITY_KEYS},
        "observation": {
            "difference_range": observation["difference_range"],
            "compared_bits": observation.get("compared_bits"),
            "verified_bits": observation.get("verified_bits"),
            "claim_digest": observation.get("evidence_digest"),
            "sides": observation_sides,
        },
        "value_class": difference.get("value_class"),
        "reliance": {
            "basis": reliance["basis"],
            "digest": reliance.get("digest"),
            "type_hypothesis": any(
                isinstance(ref, list) and ref and ref[0] == "TYPE_HYPOTHESIS" for ref in reliance.get("refs") or ()
            ),
        },
        "sparing_declarations": sorted(
            [str(reason), sorted(str(lane) for lane in lanes)] for reason, lanes in sparing_declarations
        ),
        "hazard_facts": sides,
        "run_sides": run_sides,
        "versions": {str(key): value for key, value in sorted(dict(core["versions"]).items())},
        "residual_assumptions": sorted({
            str(premise.get("kind")) for premise in core.get("premises") or () if isinstance(premise, Mapping)
        }),
        "eq_side_present": bool(eq_side_present),
        "identity_binding": _fact(identity_binding),
    }


def _fact(identity_binding: Optional[Mapping[str, Any]]) -> Optional[Dict[str, Any]]:
    from scripts.function_tracer_pcode.authority.decision.execution_binding import (
        validate_identity_binding_fact,
    )

    fact = validate_identity_binding_fact(identity_binding)
    return None if fact is None else {key: fact[key] for key in sorted(fact)}


# ---------------------------------------------------------------- record and column


def build_record(
    *,
    lane: ContractLane,
    inputs: Mapping[str, Any],
    binding: Mapping[str, Any],
    manifest: Mapping[str, Any],
    promotion: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    """One NOT_EQ's contract record (plain data, with its digest).

    ``manifest`` is the serialized research premise manifest the column carries.
    """

    body = {
        "schema": NOT_EQ_CONTRACT_RECORD_SCHEMA,
        "version": NOT_EQ_CONTRACT_VERSION,
        "lane": ContractLane(lane).value,
        "binding": {key: binding.get(key) for key in sorted(binding)},
        "inputs": dict(inputs),
        "validity": validity_of(inputs),
        "conditions": assess_conditions(inputs, manifest=manifest),
        "promotion": dict(promotion) if promotion is not None else dict(_PROMOTION_OFF),
    }
    if ContractFamily(inputs["family"]) is ContractFamily.CONCRETE_COUNTEREXAMPLE:
        body["hazards"] = assess_hazards(inputs["hazard_facts"])
    return {**body, "record_digest": authority_digest(body)}


@dataclass(frozen=True)
class NotEqContractColumn:
    """The result column: the manifest and one record per NOT_EQ evidence."""

    payload: Mapping[str, Any]

    def to_json(self) -> Mapping[str, Any]:
        return self.payload


def build_column(
    *,
    result_occurrence_id: str,
    manifest: Mapping[str, Any],
    records: Sequence[Mapping[str, Any]],
) -> NotEqContractColumn:
    if not records or len(records) > MAX_NOT_EQ_CONTRACT_RECORDS:
        raise ValueError("a NOT_EQ contract column holds one or two records")
    body = {
        "schema": NOT_EQ_CONTRACT_SCHEMA,
        "version": NOT_EQ_CONTRACT_VERSION,
        "result_occurrence_id": result_occurrence_id,
        "manifest": dict(manifest),
        "records": [dict(record) for record in records],
    }
    payload = {**body, "column_digest": authority_digest(body)}
    validate_column(payload)
    return NotEqContractColumn(payload)


def not_eq_contract_payload(column: Any, *, receipt: Any) -> Mapping[str, Any]:
    """The serialized column, joined to the pair's unconditional ``DecisionReceipt``."""

    if type(column) is not NotEqContractColumn:
        raise TypeError("the NOT_EQ contract column requires an exact NotEqContractColumn")
    payload = column.to_json()
    if payload.get("result_occurrence_id") != getattr(receipt, "result_occurrence_id", None):
        raise ValueError("a NOT_EQ contract column bound to another pair occurrence")
    return payload


#: The binding of every record (``None`` where the family / lane has no such object).
BINDING_KEYS = frozenset({
    "result_occurrence_id", "decision_receipt_digest", "conditional_receipt_digest",
    "evidence_receipt_digest", "proof_artifact_digest", "formula_digest", "model_digest",
    "evidence_record_digest",
})

_M2_KEYS = frozenset({
    "version", "state", "formula_digest", "path", "constraint_set_digest", "builder_version",
    "requested", "kinds", "kind_counts", "rows", "detail",
})


def _validate_binding(record: Mapping[str, Any], family: "ContractFamily") -> None:
    """The record's own joins: its binding, its inputs and its M2 name the same objects."""

    from scripts.function_tracer_pcode.proof.ub.binding import (
        UB_CONSTRAINT_BINDING_VERSION,
        BindingState,
        SmtQueryPath,
    )

    binding = record["binding"]
    inputs = record["inputs"]
    lane = ContractLane(record["lane"])
    if not isinstance(binding, Mapping) or set(binding) != BINDING_KEYS:
        raise ValueError("NOT_EQ contract binding keys")
    for key in ("result_occurrence_id", "decision_receipt_digest", "evidence_receipt_digest"):
        if type(binding[key]) is not str or not binding[key]:
            raise ValueError(f"NOT_EQ contract binding without {key}")
    if (lane is ContractLane.CONDITIONAL) != (type(binding["conditional_receipt_digest"]) is str):
        raise ValueError("NOT_EQ contract binding: a conditional receipt exactly on the conditional lane")
    if family is ContractFamily.CONCRETE_COUNTEREXAMPLE:
        promoted = (record.get("promotion") or {}).get("judgment") == "PROMOTED"
        # a promoted record may still be blocked in the main lane (an adoption candidate
        # the scope did not admit): it is then the conditional lane's record
        if lane is ContractLane.UNCONDITIONAL and not promoted:
            raise ValueError("a concrete NOT_EQ contract record is on the main lane only when promoted")
        if not binding["evidence_record_digest"] or binding["evidence_record_digest"] != inputs["evidence_record_digest"]:
            raise ValueError("NOT_EQ contract binding: evidence record digest")
        if any(binding[key] is not None for key in ("proof_artifact_digest", "formula_digest", "model_digest")):
            raise ValueError("NOT_EQ contract binding: a concrete record names no SMT object")
        return
    if binding["evidence_record_digest"] is not None:
        raise ValueError("NOT_EQ contract binding: an SMT record names no evidence record")
    if not binding["proof_artifact_digest"] or binding["proof_artifact_digest"] != inputs["proof_artifact_digest"]:
        raise ValueError("NOT_EQ contract binding: proof artifact digest")
    m2 = inputs["m2"]
    if not isinstance(m2, Mapping) or set(m2) != _M2_KEYS or m2["version"] != UB_CONSTRAINT_BINDING_VERSION:
        raise ValueError("NOT_EQ contract M2 record")
    state = BindingState(m2["state"])
    if m2["path"] is not None:
        SmtQueryPath(m2["path"])
    if state is BindingState.BOUND:
        # a bound M2 names the formula of the committed counterexample, whose model is bound too
        if m2["path"] is None or not binding["formula_digest"] or not binding["model_digest"]:
            raise ValueError("NOT_EQ contract binding: a bound M2 without its counterexample")
        if m2["formula_digest"] != binding["formula_digest"]:
            raise ValueError("NOT_EQ contract binding: the M2 record is of another formula")


_PROMOTION_OFF = {"setting": "off", "judgment": "NOT_EVALUATED"}
_PROMOTION_ON_KEYS = frozenset({"setting", "judgment", "refusal", "missing", "authority_digest"})


def _validate_promotion(record: Mapping[str, Any], family: "ContractFamily") -> None:
    """The record's ``promotion`` member (Issue #344 PR-B): off is NOT_EVALUATED; on
    names the judgment of the promotion authority, and a PROMOTED record's own
    conditions establish every required one (re-judged here, not taken as given)."""

    promotion = record["promotion"]
    if promotion == _PROMOTION_OFF:
        return
    if not isinstance(promotion, Mapping):
        raise ValueError("NOT_EQ contract promotion")
    if promotion.get("setting") == "on" and promotion.get("judgment") == "NOT_EVALUATED" and set(promotion) == {
        "setting", "judgment",
    }:
        # on, but nothing was judged (no decisive R record in the stream)
        return
    if set(promotion) != _PROMOTION_ON_KEYS or promotion["setting"] != "on":
        raise ValueError("NOT_EQ contract promotion keys")
    judgment = promotion["judgment"]
    if judgment not in ("PROMOTED", "REFUSED"):
        raise ValueError("NOT_EQ contract promotion judgment")
    if type(promotion["authority_digest"]) is not str or not promotion["authority_digest"]:
        raise ValueError("NOT_EQ contract promotion names its authority")
    if family is not ContractFamily.CONCRETE_COUNTEREXAMPLE:
        raise ValueError("only a concrete NOT_EQ contract record carries a promotion judgment")
    if (judgment == "REFUSED") != (promotion["refusal"] is not None):
        raise ValueError("NOT_EQ contract promotion refusal")
    if judgment == "PROMOTED":
        required = PROMOTION_REQUIRED_CONDITIONS.get(record["version"]) or frozenset()
        states = {item["condition"]: item["state"] for item in record["conditions"]}
        if not required or promotion["missing"] or any(
            states.get(condition.value) != ConditionState.ESTABLISHED.value for condition in required
        ):
            raise ValueError("a PROMOTED NOT_EQ contract record establishes every required condition")
        typed = {NotEqContractCondition(name): ConditionState(state) for name, state in states.items()}
        uncovered, unestablished = residual_coverage(
            record["version"], record["inputs"].get("residual_assumptions") or (), typed,
        )
        if uncovered or unestablished:
            raise ValueError("a PROMOTED NOT_EQ contract record covers every residual assumption")


_RECORD_KEYS = frozenset({
    "schema", "version", "lane", "binding", "inputs", "validity", "conditions", "promotion", "record_digest",
})


def validate_column(payload: Any) -> None:
    """The strict reader: exact keys, known values, digests, and the conditions re-assessed.

    Raises ``ValueError`` on anything it cannot accept.
    """

    if not isinstance(payload, Mapping):
        raise ValueError("a NOT_EQ contract column is an object")
    if set(payload) != {"schema", "version", "result_occurrence_id", "manifest", "records", "column_digest"}:
        raise ValueError("NOT_EQ contract column keys")
    if payload["schema"] != NOT_EQ_CONTRACT_SCHEMA or payload["version"] != NOT_EQ_CONTRACT_VERSION:
        raise ValueError("unknown NOT_EQ contract schema or version")
    body = {key: payload[key] for key in payload if key != "column_digest"}
    if authority_digest(body) != payload["column_digest"]:
        raise ValueError("NOT_EQ contract column digest")
    from scripts.function_tracer_pcode.authority.decision.research_premises import validate_manifest_payload

    manifest = payload["manifest"]
    components = validate_manifest_payload(manifest)
    if components.get("contract.not_eq") != payload["version"]:
        raise ValueError("NOT_EQ contract manifest names another contract version")
    records = payload["records"]
    if not isinstance(records, list) or not 1 <= len(records) <= MAX_NOT_EQ_CONTRACT_RECORDS:
        raise ValueError("NOT_EQ contract records")
    families = set()
    if len({record.get("lane") for record in records if isinstance(record, Mapping)}) != 1:
        raise ValueError("the records of one NOT_EQ contract column share one lane")
    for record in records:
        if not isinstance(record, Mapping):
            raise ValueError("NOT_EQ contract record")
        keys = set(record)
        if keys - {"hazards"} != _RECORD_KEYS:
            raise ValueError("NOT_EQ contract record keys")
        if record["schema"] != NOT_EQ_CONTRACT_RECORD_SCHEMA or record["version"] != NOT_EQ_CONTRACT_VERSION:
            raise ValueError("unknown NOT_EQ contract record schema or version")
        recorded = {key: record[key] for key in record if key != "record_digest"}
        if authority_digest(recorded) != record["record_digest"]:
            raise ValueError("NOT_EQ contract record digest")
        ContractLane(record["lane"])
        inputs = record["inputs"]
        family = ContractFamily(inputs["family"])
        if family in families:
            raise ValueError("two NOT_EQ contract records of one family")
        families.add(family)
        if record["validity"] != validity_of(inputs):
            raise ValueError("NOT_EQ contract validity does not follow its inputs")
        if record["conditions"] != assess_conditions(inputs, manifest=manifest):
            raise ValueError("NOT_EQ contract conditions do not follow their inputs")
        if ("hazards" in record) != (family is ContractFamily.CONCRETE_COUNTEREXAMPLE):
            raise ValueError("NOT_EQ contract hazards")
        if "hazards" in record and record["hazards"] != assess_hazards(inputs["hazard_facts"]):
            raise ValueError("NOT_EQ contract hazards do not follow their facts")
        for item in record["conditions"]:
            NotEqContractCondition(item["condition"])
            ConditionState(item["state"])
            ConditionBasis(item["basis"])
        _validate_promotion(record, family)
        _validate_binding(record, family)
        if record["binding"].get("result_occurrence_id") != payload["result_occurrence_id"]:
            raise ValueError("NOT_EQ contract record does not join its pair occurrence")


__all__ = [
    "ADMITTED_VALUE_CLASSES",
    "IDENTITY_ASSESSMENT_RULES",
    "RESIDUAL_ASSUMPTION_COVERAGE",
    "RESIDUAL_ASSUMPTION_COVERAGE_BY_VERSION",
    "residual_coverage",
    "BINDING_KEYS",
    "ConditionBasis",
    "ConditionState",
    "ContractFamily",
    "ContractLane",
    "HAZARD_ISSUES",
    "HazardState",
    "MAX_NOT_EQ_CONTRACT_RECORDS",
    "MeansState",
    "NOT_EQ_CONTRACT_MAX_BYTES",
    "NOT_EQ_CONTRACT_RECORD_SCHEMA",
    "NOT_EQ_CONTRACT_SCHEMA",
    "NOT_EQ_CONTRACT_VERSION",
    "NotEqContractColumn",
    "NotEqContractCondition",
    "OpenHazard",
    "not_eq_contract_payload",
    "PROMOTION_REQUIRED_CONDITIONS",
    "ValidityLevelName",
    "assess_conditions",
    "assess_hazards",
    "build_column",
    "build_record",
    "concrete_inputs",
    "encoded_size",
    "smt_inputs",
    "validate_column",
    "validity_of",
]
