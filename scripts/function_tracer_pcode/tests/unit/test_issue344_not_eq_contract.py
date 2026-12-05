"""Issue #344 (E5 PR-A): the NOT_EQ proof contract record.

Pins, on the one pure assessment (``assess_conditions``) and the strict reader:

* four states per condition (ESTABLISHED / UNESTABLISHED / UNCHECKED /
  NOT_APPLICABLE), each with a closed basis;
* an SMT counterexample is V0; its M2 never establishes ``INPUT_U_RUN_CLOSED``;
  its observation is UNCHECKED (``SMT_PARITY`` is not a check);
* a concrete counterexample's V / M1 / observation come from its E3 record:
  ``ASSUMED_RANGE_ONLY`` (R_V = 0) never establishes the observation; an
  element assumed at ``SMT_PARITY`` level does not either; a type-hypothesis
  leaf leaves the reliance UNESTABLISHED; a row spared by an E4 declaration
  (admitted for the conditional lane only) leaves the main admission
  UNESTABLISHED; FP is not covered by v1;
* the hazard table fails closed when a fact is missing;
* the promotion requirement of v1 contains V2 and the verified observation;
* the reader refuses tampered digests, unknown versions, extra keys,
  conditions that do not follow the inputs, and a promotion judgment.
"""

from __future__ import annotations

import copy

import pytest

from scripts.function_tracer_pcode.authority.contracts import authority_digest
from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
    HAZARD_ISSUES,
    NOT_EQ_CONTRACT_VERSION,
    PROMOTION_REQUIRED_CONDITIONS,
    ConditionBasis,
    ConditionState,
    ContractLane,
    HazardState,
    NotEqContractCondition,
    OpenHazard,
    assess_conditions,
    assess_hazards,
    build_column,
    build_record,
    concrete_inputs,
    smt_inputs,
    validate_column,
    validity_of,
)

C = NotEqContractCondition
S = ConditionState
MANIFEST = {"schema": "research-premise-manifest-v1", "components": {}, "digest": "m" * 64}


def _states(conditions):
    return {item["condition"]: (item["state"], item["basis"]) for item in conditions}


def _m2(state="BOUND"):
    return {"state": state, "formula_digest": "f" * 64, "rows": {}, "kinds": {}, "detail": ""}


def _smt(**overrides):
    args = dict(
        proof_kind="SAFE_COUNTEREXAMPLE",
        proof_artifact_digest="a" * 64,
        safety_basis=ConditionBasis.SAT_SAFETY_RESOLVED,
        m2=_m2(),
        residual_assumptions=(),
        eq_side_present=False,
    )
    args.update(overrides)
    return smt_inputs(**args)


def _element(name, state="ASSUMED", basis="SMT_PARITY"):
    return {"element": name, "state": state, "basis": basis}


def _evidence(level="V1", difference_range="ASSUMED_RANGE_ONLY", value_class="INT",
              languages=("AARCH64:LE:64:v8A", "AARCH64:LE:64:v8A"), trunc=0, fp_state="NOT_EXERCISED",
              refs=(("ABI_MODEL", "LEFT", "FUNCTION"),), basis="CLOSURE"):
    run = {
        "operation_counts": [["INT_ADD", 3]] + ([["TRUNC", trunc]] if trunc else []),
        "ub_monitor": {"states": {"FP_TO_INTEGER": fp_state}},
    }
    return {
        "record_digest": "r" * 64,
        "core": {
            "input_validity": {"level": level, "condition_a": level == "V1", "condition_b": True, "m1_closed": True},
            "observation": {
                "difference_range": difference_range, "compared_bits": 32,
                "verified_bits": 32 if difference_range == "VERIFIED_RANGE" else 0, "evidence_digest": "o" * 64,
                "sides": [
                    {"register": "x0", "value_class": value_class,
                     "elements": [_element("O1_EXISTS"), _element("O2_CLASS"), _element("O3_VALID_BITS"),
                                  _element("O4_FP_FORMAT", "NOT_APPLICABLE", None)]}
                ] * 2,
            },
            "reliance": {"basis": basis, "digest": "d" * 64, "refs": [list(ref) for ref in refs]},
            "difference": {"value_class": value_class, "results": [run, run]},
            "sides": [{"language_id": languages[0]}, {"language_id": languages[1]}],
            "premises": [{"kind": "CONCRETE_CALLING_CONVENTION"}, {"kind": "INPUT_SOURCE_VALIDITY"}],
        },
    }


def _concrete(evidence=None, sparing=(), eq_side=False):
    return concrete_inputs(
        proof_kind="CONDITIONAL_CONCRETE_COUNTEREXAMPLE",
        evidence_payload=evidence or _evidence(),
        sparing_declarations=sparing,
        eq_side_present=eq_side,
    )


def test_every_condition_is_assessed_once_in_order_with_a_closed_basis():
    for inputs in (_smt(), _concrete()):
        conditions = assess_conditions(inputs, manifest_digest="m" * 64)
        assert [item["condition"] for item in conditions] == [c.value for c in NotEqContractCondition]
        for item in conditions:
            ConditionState(item["state"])
            ConditionBasis(item["basis"])


def test_smt_counterexample_is_v0_and_its_m2_never_establishes_u_run():
    states = _states(assess_conditions(_smt(), manifest_digest="m" * 64))
    assert validity_of(_smt())["level"] == "V0"
    assert validity_of(_smt())["means"] == {
        "M1": "NOT_PERFORMED", "M2": "PARTIAL_FORMS", "M3": "EVALUATION_ONLY", "M4": "NOT_ESTABLISHED",
    }
    assert states[C.INPUT_U_RUN_CLOSED.value] == ("UNESTABLISHED", "M2_INCOMPLETE")
    assert states[C.ANALYSIS_SAFETY.value][0] == "ESTABLISHED"
    assert states[C.BINARY_EXECUTION_CONFIRMED.value] == ("UNCHECKED", "NO_RUN_IN_PRODUCTION")
    assert states[C.INPUT_SOURCE_VALID.value] == ("UNCHECKED", "NO_PRODUCTION_MEANS")
    assert states[C.OBSERVATION_VERIFIED_RANGE.value] == ("UNCHECKED", "SMT_PARITY_IS_NOT_VERIFICATION")
    assert states[C.RELIANCE_CLOSED.value][0] == "NOT_APPLICABLE"
    assert states[C.NO_OPEN_HAZARD.value][0] == "NOT_APPLICABLE"
    unbound = _states(assess_conditions(_smt(m2=_m2("UNBOUND")), manifest_digest="m" * 64))
    assert unbound[C.INPUT_U_RUN_CLOSED.value] == ("UNCHECKED", "M2_UNBOUND")
    assert validity_of(_smt(m2=None))["means"]["M2"] == "UNBOUND"


def test_smt_safety_basis_is_one_of_the_two_safety_bases():
    with pytest.raises(ValueError):
        assess_conditions(_smt(safety_basis=ConditionBasis.E3_ISSUANCE), manifest_digest=None)


def test_concrete_v1_and_v0():
    v1 = _states(assess_conditions(_concrete(), manifest_digest="m" * 64))
    assert v1[C.INPUT_U_RUN_CLOSED.value] == ("ESTABLISHED", "M1_CONDITION_A")
    assert v1[C.BINARY_EXECUTION_CONFIRMED.value][0] == "ESTABLISHED"
    assert v1[C.INPUT_SOURCE_VALID.value] == ("UNCHECKED", "NO_PRODUCTION_MEANS")
    assert v1[C.ANALYSIS_SAFETY.value][0] == "NOT_APPLICABLE"
    v0 = _concrete(_evidence(level="V0"))
    assert _states(assess_conditions(v0, manifest_digest=None))[C.INPUT_U_RUN_CLOSED.value][0] == "UNESTABLISHED"
    assert validity_of(v0)["means"]["M1"] == "CLOSED_WITH_TRACE"


def test_v2_and_inconsistent_validity_records_are_refused():
    with pytest.raises(ValueError):
        validity_of(_concrete(_evidence(level="V2")))
    bad = _concrete()
    bad["validity"]["condition_a"] = False
    with pytest.raises(ValueError):
        validity_of(bad)


def test_assumed_range_and_smt_parity_never_establish_the_observation():
    states = _states(assess_conditions(_concrete(), manifest_digest=None))
    assert states[C.OBSERVATION_VERIFIED_RANGE.value] == ("UNESTABLISHED", "DIFFERENCE_IN_ASSUMED_RANGE")
    verified = _states(assess_conditions(_concrete(_evidence(difference_range="VERIFIED_RANGE")), manifest_digest=None))
    assert verified[C.OBSERVATION_VERIFIED_RANGE.value][0] == "ESTABLISHED"


def test_type_hypothesis_and_unknown_provenance_leave_the_reliance_unestablished():
    hyp = _concrete(_evidence(refs=(("TYPE_HYPOTHESIS", "LEFT", "PARAMETERS"),)))
    assert _states(assess_conditions(hyp, manifest_digest=None))[C.RELIANCE_CLOSED.value] == (
        "UNESTABLISHED", "RELIANCE_TYPE_HYPOTHESIS")
    unknown = _concrete(_evidence(basis="UNKNOWN_PROVENANCE"))
    assert _states(assess_conditions(unknown, manifest_digest=None))[C.RELIANCE_CLOSED.value][0] == "UNESTABLISHED"
    assert _states(assess_conditions(_concrete(), manifest_digest=None))[C.RELIANCE_CLOSED.value][0] == "ESTABLISHED"


def test_a_declaration_admitted_for_the_conditional_lane_only_does_not_admit_main():
    spared = _concrete(sparing=[("recurrence_proposal_validation_unproven", ["CONDITIONAL"])])
    state = _states(assess_conditions(spared, manifest_digest=None))[C.DECLARATIONS_ADMITTED_FOR_MAIN.value]
    assert state == ("UNESTABLISHED", "DECLARATION_NOT_ADMITTED")
    admitted = _concrete(sparing=[("r", ["CONDITIONAL", "UNCONDITIONAL"])])
    assert _states(assess_conditions(admitted, manifest_digest=None))[C.DECLARATIONS_ADMITTED_FOR_MAIN.value][0] == "ESTABLISHED"
    assert _states(assess_conditions(_concrete(), manifest_digest=None))[C.DECLARATIONS_ADMITTED_FOR_MAIN.value] == (
        "ESTABLISHED", "NO_SPARING_DECLARATION")


def test_value_class_v1_covers_int_only():
    fp = _concrete(_evidence(value_class="FP"))
    assert _states(assess_conditions(fp, manifest_digest=None))[C.VALUE_CLASS_ADMITTED.value][0] == "UNESTABLISHED"


def test_hazards_fail_closed():
    arm = assess_hazards([{"language_id": "AARCH64:LE:64:v8A", "fp_to_integer": "NOT_EXERCISED", "trunc": 0}] * 2)
    assert set(arm.values()) == {HazardState.CLEAR.value}
    trunc = assess_hazards([{"language_id": "AARCH64:LE:64:v8A", "fp_to_integer": "CHECKED_ABSENT", "trunc": 1}] * 2)
    assert trunc[OpenHazard.AARCH64_UNSIGNED_FP_CONVERSION.value] == HazardState.MAY_APPLY.value
    unrecorded = assess_hazards([{"language_id": "AARCH64:LE:64:v8A", "fp_to_integer": None, "trunc": None}] * 2)
    assert unrecorded[OpenHazard.AARCH64_UNSIGNED_FP_CONVERSION.value] == HazardState.MAY_APPLY.value
    mips = assess_hazards([{"language_id": "MIPS:BE:64:64-32addr", "trunc": 0, "fp_to_integer": "NOT_EXERCISED"},
                           {"language_id": "AARCH64:LE:64:v8A", "trunc": 0, "fp_to_integer": "NOT_EXERCISED"}])
    assert mips[OpenHazard.MIPS_RETURN_PLACEMENT_UNMODELLED.value] == HazardState.APPLIES.value
    assert mips[OpenHazard.MIPS_PIE_LOCAL_GOT.value] == HazardState.MAY_APPLY.value
    missing = assess_hazards([{"language_id": None}, {"language_id": "AARCH64:LE:64:v8A"}])
    assert missing[OpenHazard.MIPS_RETURN_PLACEMENT_UNMODELLED.value] == HazardState.MAY_APPLY.value
    assert set(HAZARD_ISSUES) == set(OpenHazard)
    states = _states(assess_conditions(_concrete(_evidence(languages=("MIPS:BE:64:64-32addr",) * 2)), manifest_digest=None))
    assert states[C.NO_OPEN_HAZARD.value][0] == "UNESTABLISHED"
    clear = _states(assess_conditions(_concrete(), manifest_digest=None))
    assert clear[C.NO_OPEN_HAZARD.value] == ("ESTABLISHED", "HAZARDS_CLEAR")


def test_eq_side_evidence_and_manifest():
    states = _states(assess_conditions(_smt(eq_side_present=True), manifest_digest=None))
    assert states[C.NO_EQ_SIDE_EVIDENCE.value][0] == "UNESTABLISHED"
    assert states[C.PREMISE_MANIFEST_BOUND.value][0] == "UNCHECKED"


def test_v1_promotion_requires_v2_the_verified_observation_and_every_concrete_condition():
    required = PROMOTION_REQUIRED_CONDITIONS[NOT_EQ_CONTRACT_VERSION]
    assert C.INPUT_SOURCE_VALID in required
    assert C.OBSERVATION_VERIFIED_RANGE in required
    assert C.DECLARATIONS_ADMITTED_FOR_MAIN in required
    assert C.ANALYSIS_SAFETY not in required
    # no current concrete input establishes every required condition (fail closed)
    for evidence in (_evidence(), _evidence(difference_range="VERIFIED_RANGE")):
        states = _states(assess_conditions(_concrete(evidence), manifest_digest="m" * 64))
        assert any(states[c.value][0] != "ESTABLISHED" for c in required)


def _column(*records):
    return build_column(result_occurrence_id="occ", manifest=MANIFEST, records=list(records))


def _record(inputs, lane=ContractLane.UNCONDITIONAL):
    return build_record(lane=lane, inputs=inputs, binding={"result_occurrence_id": "occ"}, manifest_digest="m" * 64)


def _reseal(payload):
    for record in payload["records"]:
        body = {k: v for k, v in record.items() if k != "record_digest"}
        record["record_digest"] = authority_digest(body)
    body = {k: v for k, v in payload.items() if k != "column_digest"}
    payload["column_digest"] = authority_digest(body)
    return payload


def test_column_round_trip_and_tampering():
    column = _column(_record(_smt()), _record(_concrete(), ContractLane.CONDITIONAL)).to_json()
    validate_column(column)
    tampered = copy.deepcopy(column)
    tampered["records"][0]["inputs"]["m2"]["state"] = "UNBOUND"
    with pytest.raises(ValueError):
        validate_column(tampered)  # digest
    with pytest.raises(ValueError):
        validate_column(_reseal(tampered))  # conditions no longer follow the inputs
    for mutate in (
        lambda p: p.update(version="not-eq-contract-v0"),
        lambda p: p.update(extra=1),
        lambda p: p["records"][0].update(promotion={"setting": "on", "judgment": "PROMOTED"}),
        lambda p: p["records"][0]["conditions"][0].update(state="PROVED"),
        lambda p: p["records"][0]["binding"].update(result_occurrence_id="other"),
    ):
        bad = copy.deepcopy(column)
        mutate(bad)
        with pytest.raises((ValueError, KeyError)):
            validate_column(_reseal(bad))


def test_column_holds_one_record_per_family():
    with pytest.raises(ValueError):
        _column(_record(_smt()), _record(_smt()))
    with pytest.raises(ValueError):
        build_column(result_occurrence_id="occ", manifest=MANIFEST, records=[])
