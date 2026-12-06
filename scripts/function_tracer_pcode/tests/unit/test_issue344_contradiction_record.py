"""Issue #344 (E5 PR-B, review): what the contradiction checks may call compatible, and the
classification column that traces a decision without an active cause.

* the checks are positive or not evaluable, and none takes an EQ-side fact from the
  concrete record: SEMANTICS needs the EQ proof's own manifest **and programs** equal to
  the record's (and the record's versions consistent with that manifest); OBSERVATION
  needs the first differing bit **inside** both the bits the EQ proof compares and the
  verified bits, at the same return location, in a bitwise value class (an EQ width
  under the verified width is not enough: the difference may lie above the EQ width);
  ASSUMPTIONS needs no premise of either side the other does not share;
  INPUT_CORRESPONDENCE has no evaluator in contract v1 (the record keeps the input
  values, not the relation the EQ proof used);
* a check is a bounded record (closed tokens, at most ``MAX_VIOLATED_PREMISES``);
* the ``contradiction_records`` column: one record per lane, joined to that lane's
  receipt, its class re-derived from its checks when read back, its outcome the one
  the class allows; a B2 / C UNKNOWN is traced by it through the result payload, the
  pair-status projection and the evaluation report.
"""

from __future__ import annotations

import copy
import json
from types import SimpleNamespace

import pytest

from scripts.function_tracer_pcode.authority.contracts import Outcome
from scripts.function_tracer_pcode.authority.decision.contradiction import (
    CONTRADICTION_RECORDS_MAX_BYTES,
    MAX_TOKEN_CHARS,
    MAX_VIOLATED_PREMISES,
    CheckResult,
    CheckVerdict,
    ContradictionCheck,
    ContradictionClass,
    ContradictionClassification,
    ContradictionLane,
    ContradictionRecord,
    EqSideFacts,
    classification_from_json,
    classify_contradiction,
    classify_contradiction_safely,
    contradiction_record,
    contradiction_record_from_json,
    ContradictionColumn,
    contradiction_column_payload,
    evaluate_checks,
    validate_contradiction_join,
)
from scripts.function_tracer_pcode.authority.decision.decision import DecisiveProofKind
from scripts.function_tracer_pcode.tests.unit.test_issue325_obligation_scope import (
    _projection,
    _row,
    _unconditional_unknown,
)
from scripts.function_tracer_pcode.tests.unit.test_issue344_contradiction_finalizers import (
    EQ_CONCRETE,
    _classified,
    _conditional,
    _finalize,
)
from scripts.function_tracer_pcode.tests.unit.test_issue344_not_eq_contract import MANIFEST, _evidence

PROGRAMS = ("p" * 64, "p" * 64)
EQ = EqSideFacts(
    manifest=MANIFEST, program_digests=PROGRAMS, observation_registers=("x0", "x0"),
    value_class="INT", compared_bits=32,
)


def _verified(*, first=3, verified=32, registers=("x0", "x0"), value_class="INT",
              premises=("CONCRETE_PCODE_SEMANTICS",), difference_range="VERIFIED_RANGE"):
    evidence = copy.deepcopy(_evidence(difference_range=difference_range, value_class=value_class))
    observation = evidence["core"]["observation"]
    observation["first_difference_bit"] = first
    observation["verified_bits"] = verified
    observation["sides"] = [{**copy.deepcopy(side), "register": register}
                            for side, register in zip(observation["sides"], registers)]
    evidence["core"]["premises"] = [{"kind": kind} for kind in premises]
    return evidence


def _verdicts(eq=EQ, evidence=None, manifest=MANIFEST):
    checks = evaluate_checks(eq, concrete_evidence=evidence or _verified(), concrete_manifest=manifest)
    return {result.check: result for result in checks}


# ------------------------------------------------------------------ the checks


def test_positive_controls_are_compatible_and_the_unevaluated_inputs_keep_it_c():
    verdicts = _verdicts()
    for check in (ContradictionCheck.SEMANTICS, ContradictionCheck.OBSERVATION, ContradictionCheck.ASSUMPTIONS):
        assert verdicts[check].verdict is CheckVerdict.COMPATIBLE, check
    # contract v1 evaluates neither the input relation nor the EQ premises at the input
    assert verdicts[ContradictionCheck.INPUT_CORRESPONDENCE].basis == "no_relation_evaluator"
    assert verdicts[ContradictionCheck.INPUT_DOMAIN].basis == "no_premise_evaluator"
    assert classify_contradiction(verdicts.values()).klass is ContradictionClass.C


def _other_manifest():
    other = copy.deepcopy(MANIFEST)
    other["digest"] = "f" * 64
    return other


@pytest.mark.parametrize("eq, evidence, basis", [
    (EqSideFacts(manifest=MANIFEST), None, "programs_not_comparable"),
    (EqSideFacts(manifest=MANIFEST, program_digests=("q" * 64, "p" * 64)), None, "programs_not_comparable"),
    (EqSideFacts(manifest=None, program_digests=PROGRAMS), None, "manifest_missing_or_differs"),
    (EqSideFacts(manifest=_other_manifest(), program_digests=PROGRAMS), None, "manifest_missing_or_differs"),
], ids=["no-eq-programs", "other-programs", "no-eq-manifest", "other-manifest"])
def test_semantics_needs_the_eq_proofs_own_manifest_and_programs(eq, evidence, basis):
    result = _verdicts(eq, evidence)[ContradictionCheck.SEMANTICS]
    assert result.verdict is CheckVerdict.NOT_EVALUABLE and result.basis == basis


def test_semantics_needs_the_record_versions_to_be_the_manifests():
    evidence = _verified()
    evidence["core"]["versions"] = {**evidence["core"]["versions"], "executor": "another-executor"}
    result = _verdicts(evidence=evidence)[ContradictionCheck.SEMANTICS]
    assert result.verdict is CheckVerdict.NOT_EVALUABLE and result.basis == "evidence_versions_not_manifest"


@pytest.mark.parametrize("eq_changes, evidence_kw, basis", [
    # the EQ width (8) is under the verified width (32), and the difference (bit 16) is above it
    ({"compared_bits": 8}, {"first": 16}, "difference_position_not_inside_eq_range"),
    ({}, {"first": 20, "verified": 16}, "difference_position_not_inside_eq_range"),
    ({}, {"first": None}, "difference_position_not_inside_eq_range"),
    ({"compared_bits": None}, {}, "difference_position_not_inside_eq_range"),
    ({}, {"registers": ("x0", "x1")}, "location_not_comparable"),
    ({"observation_registers": None}, {}, "location_not_comparable"),
    ({"value_class": "FP"}, {"value_class": "FP"}, "bit_difference_not_value_difference"),
    ({"value_class": None}, {}, "value_class_not_comparable"),
    ({}, {"difference_range": "ASSUMED_RANGE_ONLY"}, "difference_not_in_verified_range"),
], ids=["above-eq-width", "above-verified", "no-position", "no-eq-width", "other-register",
        "no-eq-location", "fp", "no-eq-class", "assumed-range"])
def test_observation_needs_the_difference_inside_what_the_eq_proof_shows(eq_changes, evidence_kw, basis):
    eq = EqSideFacts(**{**EQ.__dict__, **eq_changes})
    result = _verdicts(eq, _verified(**evidence_kw))[ContradictionCheck.OBSERVATION]
    assert result.verdict is CheckVerdict.NOT_EVALUABLE and result.basis == basis


@pytest.mark.parametrize("eq_kinds, premises, basis", [
    (("EXTERNAL_CALLEE_SPEC",), ("CONCRETE_PCODE_SEMANTICS",), "no_assumption_rule"),
    ((), ("CONCRETE_PCODE_SEMANTICS", "CONCRETE_CALLING_CONVENTION"), "concrete_assumption_not_shared"),
    ((), ("INPUT_SOURCE_VALIDITY",), "concrete_assumption_not_shared"),
])
def test_assumptions_need_no_premise_the_other_side_does_not_share(eq_kinds, premises, basis):
    eq = EqSideFacts(**{**EQ.__dict__, "assumption_kinds": eq_kinds})
    result = _verdicts(eq, _verified(premises=premises))[ContradictionCheck.ASSUMPTIONS]
    assert result.verdict is CheckVerdict.NOT_EVALUABLE and result.basis == basis


def test_a_check_is_bounded_and_an_unbounded_one_classifies_c():
    with pytest.raises(ValueError):
        CheckResult(ContradictionCheck.INPUT_DOMAIN, CheckVerdict.PREMISE_VIOLATED,
                    violated_premises=tuple(f"P{i}" for i in range(MAX_VIOLATED_PREMISES + 1)))
    for basis in ("x" * (MAX_TOKEN_CHARS + 1), "with space", "非ASCII"):
        with pytest.raises(ValueError):
            CheckResult(ContradictionCheck.SEMANTICS, CheckVerdict.COMPATIBLE, basis=basis)

    def unbounded():
        return [CheckResult(ContradictionCheck.SEMANTICS, CheckVerdict.COMPATIBLE, basis="x" * 999)]

    classification = classify_contradiction_safely(unbounded)
    assert classification.klass is ContradictionClass.C and classification.detail == "classification_failed:ValueError"
    untyped = classify_contradiction([object()])
    assert untyped.klass is ContradictionClass.C and untyped.detail.startswith("classification_failed:")
    # both failure forms read back (a failed classification is C with no checks)
    for item in (classification, untyped):
        assert classification_from_json(item.to_json()) == item


# ------------------------------------------------------------------ the column


def _conditional_c(apply=True, klass=ContradictionClass.C):
    projection = _projection([_row(0)])
    return projection, _conditional(projection, *EQ_CONCRETE, apply=apply, classification=_classified(klass))


@pytest.mark.parametrize("klass", list(ContradictionClass))
def test_a_record_reads_back_strictly_and_its_class_follows_from_its_checks(klass):
    _projection_, finalization = _conditional_c(klass=klass)
    record = contradiction_record(
        lane="CONDITIONAL", applied=True, receipt=finalization.receipt, classification=finalization.contradiction,
    )
    payload = json.loads(json.dumps(record.to_json()))
    assert contradiction_record_from_json(payload) == record
    tampered = copy.deepcopy(payload)
    other = ContradictionClass.A if klass is not ContradictionClass.A else ContradictionClass.C
    tampered["classification"]["class"] = other.value
    with pytest.raises(ValueError):
        contradiction_record_from_json(tampered)
    tampered = copy.deepcopy(payload)
    tampered["classification"]["digest"] = "0" * 64
    with pytest.raises(ValueError):
        contradiction_record_from_json(tampered)
    tampered = copy.deepcopy(payload)
    tampered["classification"]["checks"][0]["verdict"] = "NOT_EVALUABLE"
    if klass is not ContradictionClass.C:
        with pytest.raises(ValueError):
            contradiction_record_from_json(tampered)


def test_a_record_explains_only_its_receipt_and_an_outcome_its_class_allows():
    projection, finalization = _conditional_c()
    receipt = finalization.receipt
    classification = finalization.contradiction
    assert receipt.conditional_outcome is Outcome.UNKNOWN
    contradiction_record(lane="CONDITIONAL", applied=True, receipt=receipt, classification=classification)
    # off: the class is recorded and the pair is ERROR
    off = _conditional(projection, *EQ_CONCRETE, classification=_classified(ContradictionClass.C))
    assert off.receipt.conditional_outcome is Outcome.ERROR and off.contradiction_applied is False
    contradiction_record(lane="CONDITIONAL", applied=False, receipt=off.receipt, classification=off.contradiction)
    with pytest.raises(ValueError, match="unapplied_or_a_not_error"):
        contradiction_record(lane="CONDITIONAL", applied=False, receipt=receipt, classification=classification)
    record = contradiction_record(lane="CONDITIONAL", applied=True, receipt=receipt, classification=classification)
    with pytest.raises(ValueError, match="receipt_not_joined"):
        validate_contradiction_join(record, receipt=off.receipt)
    with pytest.raises(TypeError):
        contradiction_record(lane="UNCONDITIONAL", applied=True, receipt=receipt, classification=classification)
    # a NOT_EQ is never explained by an EQ / concrete classification
    not_eq = _finalize(_projection(), DecisiveProofKind.CONCRETE_COUNTEREXAMPLE).receipt
    assert not_eq.outcome is Outcome.NOT_EQ
    with pytest.raises(ValueError, match="pair_decided_not_eq"):
        contradiction_record(lane="UNCONDITIONAL", applied=True, receipt=not_eq, classification=classification)


@pytest.mark.parametrize("klass, outcome", [
    (ContradictionClass.A, Outcome.ERROR), (ContradictionClass.B1, Outcome.EQUIVALENT),
    (ContradictionClass.B2, Outcome.UNKNOWN), (ContradictionClass.C, Outcome.UNKNOWN),
])
def test_the_main_finalization_carries_the_class_it_applied(klass, outcome):
    projection = _projection()
    finalization = _finalize(
        projection, DecisiveProofKind.EQ_CLOSURE, DecisiveProofKind.CONCRETE_COUNTEREXAMPLE,
        contradiction=_classified(klass),
    )
    assert finalization.receipt.outcome is outcome and finalization.contradiction == _classified(klass)
    contradiction_record(lane="UNCONDITIONAL", applied=True, receipt=finalization.receipt,
                         classification=finalization.contradiction)
    # without an EQ / concrete pair there is nothing to carry
    plain = _finalize(projection, DecisiveProofKind.CONCRETE_COUNTEREXAMPLE)
    assert plain.contradiction is None


def test_the_widest_column_is_under_its_bound():
    wide = "W" * MAX_TOKEN_CHARS
    checks = [
        CheckResult(check, CheckVerdict.PREMISE_VIOLATED,
                    violated_premises=tuple(f"{i:02d}{wide}"[:MAX_TOKEN_CHARS] for i in range(MAX_VIOLATED_PREMISES)),
                    basis=wide)
        if check is ContradictionCheck.INPUT_DOMAIN else CheckResult(check, CheckVerdict.COMPATIBLE, basis=wide)
        for check in ContradictionCheck
    ]
    classification = classify_contradiction(checks)
    from scripts.function_tracer_pcode.checker.output_schema import ID_MAX_CHARS

    worst_id = "\x01" * ID_MAX_CHARS  # every character escaped
    records = [
        ContradictionRecord(lane, True, worst_id, "d" * 64, classification) for lane in ContradictionLane
    ]
    size = len(json.dumps([record.to_json() for record in records], ensure_ascii=True))
    assert size < CONTRADICTION_RECORDS_MAX_BYTES


def test_one_record_per_lane():
    _projection_, finalization = _conditional_c()
    record = contradiction_record(lane="CONDITIONAL", applied=True, receipt=finalization.receipt,
                                  classification=finalization.contradiction)
    decision = _unconditional_unknown(_projection_)
    column = ContradictionColumn((record,))
    assert contradiction_column_payload(
        column, decision_receipt=decision, conditional_receipt=finalization.receipt,
    ) == [record.to_json()]
    with pytest.raises(ValueError):
        column.with_record(record)
    with pytest.raises(ValueError):
        ContradictionColumn(())
    with pytest.raises(TypeError):
        contradiction_column_payload([record], decision_receipt=decision, conditional_receipt=finalization.receipt)
    # a conditional record without its conditional receipt does not serialize
    with pytest.raises(TypeError):
        contradiction_column_payload(column, decision_receipt=decision)


# ------------------------------------------------- a B2 / C UNKNOWN through the result


def _result_with_conditional(klass):
    from scripts.function_tracer_pcode.authority.decision.production_cutover import (
        attach_canonical_decision,
        attach_conditional_decision,
        attach_contradiction_record,
    )
    from scripts.function_tracer_pcode.checker.result import EquivalenceResult

    projection = _projection([_row(0)])
    finalization = _conditional(projection, *EQ_CONCRETE, apply=True, classification=_classified(klass))
    result = EquivalenceResult(
        is_equivalent=None, function1_name="f", function2_name="f",
        binary1_name="a", binary2_name="b", solver_results=None,
    )
    attach_canonical_decision(result, _unconditional_unknown(projection))
    attach_conditional_decision(result, finalization.receipt)
    attach_contradiction_record(result, lane="CONDITIONAL", applied=True, classification=finalization.contradiction)
    return result, finalization


@pytest.mark.parametrize("klass", [ContradictionClass.B2, ContradictionClass.C])
def test_a_b2_c_unknown_is_traced_through_the_payload_pair_status_and_report(klass):
    from scripts.function_tracer_pcode.authority.decision.canonical_result import conditional_pair_status_projection
    from scripts.function_tracer_pcode.authority.decision.conditional import conditional_decision_receipt_from_payload
    from scripts.function_tracer_pcode.reporting import concrete_evaluation as ce

    result, finalization = _result_with_conditional(klass)
    payload = json.loads(json.dumps(result.to_dict(), default=str))
    assert payload["final_outcome"] == "UNKNOWN" and payload["conditional_outcome"] == "UNKNOWN"
    # the codec reads the receipt back; the pair status joins it to the unconditional decision
    receipt = conditional_decision_receipt_from_payload(payload["conditional_decision_receipt"])
    assert receipt == finalization.receipt
    status = conditional_pair_status_projection(
        payload, result_occurrence_id=receipt.result_occurrence_id,
        unconditional_outcome=Outcome.UNKNOWN,
        decision_receipt_digest=payload["decision_receipt"]["receipt_digest"],
    )
    assert status["conditional_outcome"] == "UNKNOWN"
    # the column names why (the receipt's input commits to the classification digest)
    (column,) = payload["contradiction_records"]
    record = contradiction_record_from_json(column)
    assert record.classification.klass is klass and record.classification.reason in (
        "evidence_domain_mismatch", "contradiction_compatibility_unverified",
    )
    assert record.receipt_digest == receipt.receipt_digest
    # the report re-reads and joins it
    facts = SimpleNamespace(contradiction_records=payload["contradiction_records"], contract_refs=ce._contract_refs(payload))
    tree = SimpleNamespace(facts={("s", "f", "l", "r"): facts})
    summary = ce.contradiction(tree)
    assert summary["ok"] and summary["classes"] == {f"CONDITIONAL/{klass.value}/applied": 1}
    # a record moved to another receipt is a problem the report names
    moved = copy.deepcopy(payload)
    moved["contradiction_records"][0]["receipt_digest"] = "0" * 64
    facts.contradiction_records = moved["contradiction_records"]
    assert ce.contradiction(tree)["problems"] == {"receipt_not_joined": 1}
    facts.contradiction_records = [{"schema": "x"}]
    assert ce.contradiction(tree)["problems"] == {"unreadable": 1}


def test_a_pair_without_a_classification_has_no_column():
    from scripts.function_tracer_pcode.checker.result import EquivalenceResult

    result = EquivalenceResult(
        is_equivalent=None, function1_name="f", function2_name="f",
        binary1_name="a", binary2_name="b", solver_results=None,
    )
    assert "contradiction_records" not in result.to_dict() or result.to_dict()["contradiction_records"] is None
