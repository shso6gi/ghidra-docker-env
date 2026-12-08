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
* the promotion requirement of v1 contains V2, the verified observation and
  the manifest's binding into the identity (E6, not yet: always UNCHECKED);
* the manifest is consistent only when every component was read and, for a
  concrete record, every evidence version and ABI id is the manifest's;
* the reader refuses tampered digests, unknown versions, extra keys,
  conditions that do not follow the inputs, a promotion judgment, a manifest
  whose digest is not its components', and a binding that does not join the
  record's own inputs (positive controls).
"""

from __future__ import annotations

import copy

import pytest

from scripts.function_tracer_pcode.authority.contracts import authority_digest
from scripts.function_tracer_pcode.authority.decision.research_premises import (
    EVIDENCE_VERSION_COMPONENTS,
    build_research_premise_manifest,
    manifest_digest,
)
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
MANIFEST = build_research_premise_manifest(ghidra_version="12.0.1").to_json()
UNREAD = build_research_premise_manifest(ghidra_version="unavailable").to_json()


def _states(conditions):
    return {item["condition"]: (item["state"], item["basis"]) for item in conditions}


def _m2(state="BOUND", path="PAIRWISE_QUERY"):
    return {
        "version": "smt-ub-constraint-binding-v1", "state": state, "formula_digest": "f" * 64, "path": path,
        "constraint_set_digest": None, "builder_version": "ub-constraint-builder-v1", "requested": [],
        "kinds": {}, "kind_counts": {}, "rows": {}, "detail": "",
    }


def _smt(**overrides):
    args = dict(
        proof_kind="SAFE_COUNTEREXAMPLE",
        proof_artifact_digest="a" * 64,
        safety_basis=ConditionBasis.SAT_SAFETY_RESOLVED,
        m2=_m2(),
        residual_assumptions=(),
        eq_side_present=False,
        identity_binding=None,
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
            "sides": [
                {"language_id": language, "compiler_spec_id": "default",
                 "abi_id": "MIPS_N64" if language.startswith("MIPS") else "AARCH64_AAPCS64", "program_sha256": "p" * 64}
                for language in languages
            ],
            "versions": {key: MANIFEST["components"][component]
                         for key, component in EVIDENCE_VERSION_COMPONENTS.items()},
            "premises": [{"kind": "CONCRETE_CALLING_CONVENTION"}, {"kind": "INPUT_SOURCE_VALIDITY"}],
        },
    }


def _concrete(evidence=None, sparing=(), eq_side=False):
    return concrete_inputs(
        proof_kind="CONDITIONAL_CONCRETE_COUNTEREXAMPLE",
        evidence_payload=evidence or _evidence(),
        sparing_declarations=sparing,
        eq_side_present=eq_side,
        identity_binding=None,
    )


def test_every_condition_is_assessed_once_in_order_with_a_closed_basis():
    for inputs in (_smt(), _concrete()):
        conditions = assess_conditions(inputs, manifest=MANIFEST)
        assert [item["condition"] for item in conditions] == [c.value for c in NotEqContractCondition]
        for item in conditions:
            ConditionState(item["state"])
            ConditionBasis(item["basis"])


def test_smt_counterexample_is_v0_and_its_m2_never_establishes_u_run():
    states = _states(assess_conditions(_smt(), manifest=MANIFEST))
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
    unbound = _states(assess_conditions(_smt(m2=_m2("UNBOUND")), manifest=MANIFEST))
    assert unbound[C.INPUT_U_RUN_CLOSED.value] == ("UNCHECKED", "M2_UNBOUND")
    assert validity_of(_smt(m2=None))["means"]["M2"] == "UNBOUND"


def test_smt_safety_basis_is_one_of_the_two_safety_bases():
    with pytest.raises(ValueError):
        assess_conditions(_smt(safety_basis=ConditionBasis.E3_ISSUANCE), manifest=MANIFEST)


def test_concrete_v1_and_v0():
    v1 = _states(assess_conditions(_concrete(), manifest=MANIFEST))
    assert v1[C.INPUT_U_RUN_CLOSED.value] == ("ESTABLISHED", "M1_CONDITION_A")
    assert v1[C.BINARY_EXECUTION_CONFIRMED.value][0] == "ESTABLISHED"
    assert v1[C.INPUT_SOURCE_VALID.value] == ("UNCHECKED", "NO_PRODUCTION_MEANS")
    assert v1[C.ANALYSIS_SAFETY.value][0] == "NOT_APPLICABLE"
    v0 = _concrete(_evidence(level="V0"))
    assert _states(assess_conditions(v0, manifest=MANIFEST))[C.INPUT_U_RUN_CLOSED.value][0] == "UNESTABLISHED"
    assert validity_of(v0)["means"]["M1"] == "CLOSED_WITH_TRACE"


def test_v2_and_inconsistent_validity_records_are_refused():
    with pytest.raises(ValueError):
        validity_of(_concrete(_evidence(level="V2")))
    bad = _concrete()
    bad["validity"]["condition_a"] = False
    with pytest.raises(ValueError):
        validity_of(bad)


def test_assumed_range_and_smt_parity_never_establish_the_observation():
    states = _states(assess_conditions(_concrete(), manifest=MANIFEST))
    assert states[C.OBSERVATION_VERIFIED_RANGE.value] == ("UNESTABLISHED", "DIFFERENCE_IN_ASSUMED_RANGE")
    verified = _states(assess_conditions(_concrete(_evidence(difference_range="VERIFIED_RANGE")), manifest=MANIFEST))
    assert verified[C.OBSERVATION_VERIFIED_RANGE.value][0] == "ESTABLISHED"


def test_type_hypothesis_and_unknown_provenance_leave_the_reliance_unestablished():
    hyp = _concrete(_evidence(refs=(("TYPE_HYPOTHESIS", "LEFT", "PARAMETERS"),)))
    assert _states(assess_conditions(hyp, manifest=MANIFEST))[C.RELIANCE_CLOSED.value] == (
        "UNESTABLISHED", "RELIANCE_TYPE_HYPOTHESIS")
    unknown = _concrete(_evidence(basis="UNKNOWN_PROVENANCE"))
    assert _states(assess_conditions(unknown, manifest=MANIFEST))[C.RELIANCE_CLOSED.value][0] == "UNESTABLISHED"
    assert _states(assess_conditions(_concrete(), manifest=MANIFEST))[C.RELIANCE_CLOSED.value][0] == "ESTABLISHED"


def test_a_declaration_admitted_for_the_conditional_lane_only_does_not_admit_main():
    spared = _concrete(sparing=[("recurrence_proposal_validation_unproven", ["CONDITIONAL"])])
    state = _states(assess_conditions(spared, manifest=MANIFEST))[C.DECLARATIONS_ADMITTED_FOR_MAIN.value]
    assert state == ("UNESTABLISHED", "DECLARATION_NOT_ADMITTED")
    admitted = _concrete(sparing=[("r", ["CONDITIONAL", "UNCONDITIONAL"])])
    assert _states(assess_conditions(admitted, manifest=MANIFEST))[C.DECLARATIONS_ADMITTED_FOR_MAIN.value][0] == "ESTABLISHED"
    assert _states(assess_conditions(_concrete(), manifest=MANIFEST))[C.DECLARATIONS_ADMITTED_FOR_MAIN.value] == (
        "ESTABLISHED", "NO_SPARING_DECLARATION")


def test_value_class_v1_covers_int_only():
    fp = _concrete(_evidence(value_class="FP"))
    assert _states(assess_conditions(fp, manifest=MANIFEST))[C.VALUE_CLASS_ADMITTED.value][0] == "UNESTABLISHED"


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
    states = _states(assess_conditions(_concrete(_evidence(languages=("MIPS:BE:64:64-32addr",) * 2)), manifest=MANIFEST))
    assert states[C.NO_OPEN_HAZARD.value][0] == "UNESTABLISHED"
    clear = _states(assess_conditions(_concrete(), manifest=MANIFEST))
    assert clear[C.NO_OPEN_HAZARD.value] == ("ESTABLISHED", "HAZARDS_CLEAR")


def test_eq_side_evidence_and_manifest():
    states = _states(assess_conditions(_smt(eq_side_present=True), manifest=MANIFEST))
    assert states[C.NO_EQ_SIDE_EVIDENCE.value][0] == "UNESTABLISHED"
    assert states[C.PREMISE_MANIFEST_CONSISTENT.value] == ("ESTABLISHED", "MANIFEST_CONSISTENT")
    # recording the manifest is not binding it into the identity: a record of a result that
    # ran with no execution binding leaves it unchecked (Issue #348 PR-B) ...
    assert states[C.PREMISE_MANIFEST_IN_IDENTITY.value] == ("UNCHECKED", "NO_EXECUTION_BINDING")
    # ... and a record written before PR-B (no binding fact) re-assesses to what it said
    legacy = {key: value for key, value in _smt().items() if key != "identity_binding"}
    assert _states(assess_conditions(legacy, manifest=MANIFEST))[C.PREMISE_MANIFEST_IN_IDENTITY.value] == (
        "UNCHECKED", "E6_IDENTITY_NOT_IMPLEMENTED",
    )


def test_a_component_not_read_leaves_the_manifest_unestablished():
    for inputs in (_smt(), _concrete()):
        state = _states(assess_conditions(inputs, manifest=UNREAD))[C.PREMISE_MANIFEST_CONSISTENT.value]
        assert state == ("UNESTABLISHED", "MANIFEST_COMPONENT_UNAVAILABLE")


def test_evidence_versions_and_abi_ids_must_be_the_manifests():
    """Per-side facts are the evidence's; the manifest names the common premises they must match."""

    assert _states(assess_conditions(_concrete(), manifest=MANIFEST))[C.PREMISE_MANIFEST_CONSISTENT.value][0] == (
        "ESTABLISHED")
    other_executor = _evidence()
    other_executor["core"]["versions"]["executor"] = "pcode-emulator-executor-v0"
    other_abi = _evidence()
    other_abi["core"]["sides"][0]["abi_id"] = "NO_SUCH_ABI"
    for evidence, ref in ((other_executor, "pcode.executor"), (other_abi, "abi_id:NO_SUCH_ABI")):
        item = [c for c in assess_conditions(_concrete(evidence), manifest=MANIFEST)
                if c["condition"] == C.PREMISE_MANIFEST_CONSISTENT.value][0]
        assert (item["state"], item["basis"]) == ("UNESTABLISHED", "MANIFEST_EVIDENCE_MISMATCH")
        assert ref in item["refs"]
    inputs = _concrete()
    assert [side["abi_id"] for side in inputs["run_sides"]] == ["AARCH64_AAPCS64", "AARCH64_AAPCS64"]
    assert inputs["versions"]["ghidra"] == "12.0.1"


def test_a_manifest_whose_digest_is_not_its_components_is_refused():
    bad = copy.deepcopy(MANIFEST)
    bad["components"]["pcode.ghidra"] = "11.0"
    with pytest.raises(ValueError):
        assess_conditions(_smt(), manifest=bad)
    bad["digest"] = manifest_digest(tuple(bad["components"].items()))
    assess_conditions(_smt(), manifest=bad)  # resealed: a different, consistent manifest
    missing = copy.deepcopy(MANIFEST)
    del missing["components"]["abi.model_ids"]
    missing["digest"] = manifest_digest(tuple(missing["components"].items()))
    with pytest.raises(ValueError):
        assess_conditions(_smt(), manifest=missing)


def test_v1_promotion_requires_v2_the_verified_observation_and_every_concrete_condition():
    required = PROMOTION_REQUIRED_CONDITIONS[NOT_EQ_CONTRACT_VERSION]
    assert C.INPUT_SOURCE_VALID in required
    assert C.OBSERVATION_VERIFIED_RANGE in required
    assert C.DECLARATIONS_ADMITTED_FOR_MAIN in required
    assert C.ANALYSIS_SAFETY not in required
    assert C.PREMISE_MANIFEST_IN_IDENTITY in required
    # no current concrete input establishes every required condition (fail closed)
    for evidence in (_evidence(), _evidence(difference_range="VERIFIED_RANGE")):
        states = _states(assess_conditions(_concrete(evidence), manifest=MANIFEST))
        assert any(states[c.value][0] != "ESTABLISHED" for c in required)


def _column(*records):
    return build_column(result_occurrence_id="occ", manifest=MANIFEST, records=list(records))


def _binding(inputs, lane):
    smt = inputs["family"] == "SMT_COUNTEREXAMPLE"
    bound = smt and (inputs.get("m2") or {}).get("state") == "BOUND"
    return {
        "result_occurrence_id": "occ", "decision_receipt_digest": "D" * 64,
        "conditional_receipt_digest": "C" * 64 if lane is ContractLane.CONDITIONAL else None,
        "evidence_receipt_digest": "E" * 64,
        "proof_artifact_digest": inputs.get("proof_artifact_digest") if smt else None,
        "formula_digest": "f" * 64 if bound else None, "model_digest": "M" * 64 if bound else None,
        "evidence_record_digest": None if smt else inputs["evidence_record_digest"],
    }


def _record(inputs, lane=ContractLane.UNCONDITIONAL, binding=None):
    return build_record(lane=lane, inputs=inputs, binding=binding or _binding(inputs, lane), manifest=MANIFEST)


def _reseal(payload):
    for record in payload["records"]:
        body = {k: v for k, v in record.items() if k != "record_digest"}
        record["record_digest"] = authority_digest(body)
    body = {k: v for k, v in payload.items() if k != "column_digest"}
    payload["column_digest"] = authority_digest(body)
    return payload


def test_column_round_trip_and_tampering():
    column = _column(_record(_smt())).to_json()
    validate_column(column)
    validate_column(_column(_record(_concrete(), ContractLane.CONDITIONAL)).to_json())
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
        lambda p: p["manifest"]["components"].update({"pcode.ghidra": "11.0"}),
        lambda p: p["manifest"].update(digest="0" * 64),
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
    # one lane per column
    with pytest.raises(ValueError):
        _column(_record(_smt()), _record(_concrete(), ContractLane.CONDITIONAL))


def test_the_reader_refuses_a_binding_that_does_not_join_its_own_inputs():
    """Positive controls on the record's own joins (the report joins it to the pair's objects)."""

    smt = _smt()
    concrete = _concrete()
    U, K = ContractLane.UNCONDITIONAL, ContractLane.CONDITIONAL
    cases = [
        (concrete, U, {}),  # a concrete record on the main lane (promotion is PR-B)
        (concrete, K, {"conditional_receipt_digest": None}),  # without its conditional receipt
        (concrete, K, {"evidence_record_digest": "x" * 64}),  # another evidence record
        (smt, U, {"conditional_receipt_digest": "C" * 64}),  # a main record naming a conditional receipt
        (smt, U, {"proof_artifact_digest": "x" * 64}),  # another artifact than its inputs'
        (smt, U, {"formula_digest": "x" * 64}),  # a bound M2 of another formula
        (smt, U, {"model_digest": None}),  # a bound M2 without the counterexample's model
        (smt, U, {"decision_receipt_digest": None}),  # no decision receipt
        (smt, U, {"extra": 1}),  # an unknown binding key
    ]
    for inputs, lane, change in cases:
        base = _binding(inputs, K if inputs is concrete else U)
        with pytest.raises(ValueError):
            _column(_record(inputs, lane, {**base, **change}))
    for m2 in ({**_m2(), "path": "CONDITIONAL"}, {**_m2(), "extra": 1}, {**_m2(), "version": "v0"}):
        with pytest.raises(ValueError):
            _column(_record(_smt(m2=m2)))
    # an unbound M2 needs no counterexample
    _column(_record(_smt(m2=_m2("UNBOUND", path=None))))
