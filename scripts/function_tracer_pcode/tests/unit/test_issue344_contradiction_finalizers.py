"""Issue #344 (E5 PR-B): the concrete decisive kind in the finalizers and the contradiction classes.

* AC 16 / 17 -- the main finalizer with a ``CONCRETE_COUNTEREXAMPLE`` receipt: its
  evidence's closure decides which rows block it, a row spared only by a declaration
  admitted for the conditional lane blocks it (an adoption candidate, not decisive),
  an SMT and a concrete NOT_EQ are no conflict, an EQ / concrete pair is decided by
  its classification, an SMT EQ / NOT_EQ pair stays ERROR, a malformed input is
  ERROR, and without concrete evidence the receipt is the one it always was;
* AC 18 -- the classifier: A / B1 / B2 / C, every check not evaluable and every
  unregistered premise is C, a failure is C (AC 19); the conditional lane records a class
  off (ERROR kept) and applies it on; a conditional SMT EQ / NOT_EQ pair stays ERROR.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from scripts.function_tracer_pcode.authority.contracts import Outcome
from scripts.function_tracer_pcode.authority.decision.conditional import (
    ConditionalDecisiveProofKind,
    ConditionalDecisiveProofReceipt,
    ConditionalFinalizationAuthority,
    finalize_conditional_decision_with_scope,
)
from scripts.function_tracer_pcode.authority.decision.contradiction import (
    CheckResult,
    CheckVerdict,
    ContradictionCheck,
    ContradictionClass,
    EqSideFacts,
    classify_contradiction,
    classify_contradiction_safely,
    evaluate_checks,
)
from scripts.function_tracer_pcode.authority.decision.decision import (
    DecisiveProofKind,
    DecisiveProofReceipt,
    FinalizationAuthority,
    finalize_decision_with_scope,
)
from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
    NOT_EQ_CONTRACT_VERSION,
    PROMOTION_REQUIRED_CONDITIONS,
)
from scripts.function_tracer_pcode.authority.decision.obligation_scope import ScopeBasis
from scripts.function_tracer_pcode.core.fact_reliance import FactKind, FactSide, FactSlot, FactTarget, ReliesOn
from scripts.function_tracer_pcode.proof.assumptions import AssumptionKind, AssumptionPremise
from scripts.function_tracer_pcode.tests.unit.test_issue325_obligation_scope import (
    RESULT_ID,
    _leaf,
    _narrow,
    _projection,
    _row,
)
from scripts.function_tracer_pcode.tests.unit.test_issue344_not_eq_contract import MANIFEST, _evidence

PACKAGE_ROOT = Path(__file__).resolve().parents[2]
REQUIRED = sorted(PROMOTION_REQUIRED_CONDITIONS[NOT_EQ_CONTRACT_VERSION], key=lambda c: c.value)
LEFT_PARAMS = FactTarget(FactSide.LEFT, FactSlot.PARAMETERS)
#: a production declaration admitted for the conditional lane only (E4)
CONDITIONAL_ONLY_REASON = "pure_call_semantics_unproven"


# ------------------------------------------------------------------ AC 16 / 17: the main finalizer


def _receipt(kind, digest, projection):
    return DecisiveProofReceipt.create(
        result_occurrence_id=RESULT_ID, lifecycle_projection_digest=projection.lifecycle_projection_digest,
        proof_kind=kind, proof_artifact_digest=digest,
    )


def _reliance():
    return _narrow(_leaf(FactKind.PARAMETER_STORAGE, LEFT_PARAMS))


def _finalize(projection, *kinds, reliance="default", contradiction=None):
    receipts = tuple(_receipt(kind, f"{kind.value.lower()}-artifact", projection) for kind in kinds)
    if reliance == "default":
        reliance = _reliance() if DecisiveProofKind.CONCRETE_COUNTEREXAMPLE in kinds else None
    return finalize_decision_with_scope(FinalizationAuthority(
        RESULT_ID, projection, decisive_proof_receipts=receipts, concrete_reliance=reliance,
        contradiction=contradiction,
    ))


def _classified(klass):
    return {
        ContradictionClass.A: classify_contradiction(_checks()),
        ContradictionClass.B1: classify_contradiction(_checks(domain=("DECLARED_TYPE_DOMAIN",))),
        ContradictionClass.B2: classify_contradiction(_checks(domain=("TYPE_HYPOTHESIS",))),
        ContradictionClass.C: classify_contradiction(_checks(not_evaluable=ContradictionCheck.OBSERVATION)),
    }[klass]


def test_a_promoted_concrete_receipt_decides_not_eq_when_no_row_blocks_it():
    finalization = _finalize(_projection(), DecisiveProofKind.CONCRETE_COUNTEREXAMPLE)
    assert finalization.receipt.outcome is Outcome.NOT_EQ
    (item,) = finalization.obligation_scope.to_json()["evidence"]
    assert item["proof_kind"] == "CONCRETE_COUNTEREXAMPLE" and item["relies_on_basis"] == "CLOSURE"


def test_a_row_spared_only_for_the_conditional_lane_blocks_the_main_lane():
    """AC 17: E4's declarations are not admitted for the main lane (adoption candidate, not decisive)."""
    projection = _projection([_row(0, "blocks_decision", CONDITIONAL_ONLY_REASON)])
    finalization = _finalize(projection, DecisiveProofKind.CONCRETE_COUNTEREXAMPLE)
    assert finalization.receipt.outcome is Outcome.UNKNOWN
    (cause,) = finalization.obligation_scope.to_json()["causes"]
    assert cause["bases"] == [ScopeBasis.DECLARATION_NOT_ADMITTED_FOR_LANE.value]


def test_a_row_the_closure_meets_blocks_and_one_it_misses_does_not():
    blocked = _finalize(_projection([_row(0, "blocks_decision", "reason_a")]), DecisiveProofKind.CONCRETE_COUNTEREXAMPLE)
    assert blocked.receipt.outcome is Outcome.UNKNOWN  # undeclared guards: blocks


def test_smt_and_concrete_not_eq_are_no_conflict_and_smt_eq_not_eq_stays_error():
    projection = _projection()
    both = _finalize(projection, DecisiveProofKind.SAFE_COUNTEREXAMPLE, DecisiveProofKind.CONCRETE_COUNTEREXAMPLE)
    assert both.receipt.outcome is Outcome.NOT_EQ
    smt = _finalize(projection, DecisiveProofKind.EQ_CLOSURE, DecisiveProofKind.SAFE_COUNTEREXAMPLE)
    assert smt.receipt.outcome is Outcome.ERROR
    three = _finalize(projection, DecisiveProofKind.EQ_CLOSURE, DecisiveProofKind.SAFE_COUNTEREXAMPLE,
                      DecisiveProofKind.CONCRETE_COUNTEREXAMPLE, contradiction=_classified(ContradictionClass.A))
    assert three.receipt.outcome is Outcome.ERROR


@pytest.mark.parametrize("klass, outcome", [
    (ContradictionClass.A, Outcome.ERROR),
    (ContradictionClass.B1, Outcome.EQUIVALENT),
    (ContradictionClass.B2, Outcome.UNKNOWN),
    (ContradictionClass.C, Outcome.UNKNOWN),
])
def test_an_eq_concrete_pair_is_decided_by_its_classification(klass, outcome):
    finalization = _finalize(
        _projection(), DecisiveProofKind.EQ_CLOSURE, DecisiveProofKind.CONCRETE_COUNTEREXAMPLE,
        contradiction=_classified(klass),
    )
    assert finalization.receipt.outcome is outcome
    # the receipt commits to the classification it applied
    other = _finalize(
        _projection(), DecisiveProofKind.EQ_CLOSURE, DecisiveProofKind.CONCRETE_COUNTEREXAMPLE,
        contradiction=_classified(ContradictionClass.C if klass is not ContradictionClass.C else ContradictionClass.B2),
    )
    assert other.receipt.authority_input_digest != finalization.receipt.authority_input_digest


def test_an_eq_concrete_pair_without_a_classification_is_c():
    finalization = _finalize(_projection(), DecisiveProofKind.EQ_CLOSURE, DecisiveProofKind.CONCRETE_COUNTEREXAMPLE)
    assert finalization.receipt.outcome is Outcome.UNKNOWN


def test_malformed_concrete_inputs_are_error():
    projection = _projection()
    # a concrete receipt without its evidence's closure
    assert _finalize(projection, DecisiveProofKind.CONCRETE_COUNTEREXAMPLE, reliance=None).receipt.outcome is Outcome.ERROR
    # a closure without a concrete receipt
    assert _finalize(projection, DecisiveProofKind.SAFE_COUNTEREXAMPLE, reliance=_reliance()).receipt.outcome is Outcome.ERROR
    # a classification without an EQ / concrete pair
    assert _finalize(projection, DecisiveProofKind.SAFE_COUNTEREXAMPLE,
                     contradiction=_classified(ContradictionClass.A)).receipt.outcome is Outcome.ERROR
    # two concrete receipts (a repeated kind)
    receipt = _receipt(DecisiveProofKind.CONCRETE_COUNTEREXAMPLE, "x", projection)
    twice = finalize_decision_with_scope(FinalizationAuthority(
        RESULT_ID, projection, decisive_proof_receipts=(receipt, receipt), concrete_reliance=_reliance(),
    ))
    assert twice.receipt.outcome is Outcome.ERROR


def test_without_concrete_evidence_the_receipt_is_the_one_it_always_was():
    """No concrete receipt and no classification: the authority input carries no new member."""
    projection = _projection([_row(0)])
    plain = _finalize(projection, DecisiveProofKind.SAFE_COUNTEREXAMPLE)
    from scripts.function_tracer_pcode.authority.contracts import authority_digest

    expected = authority_digest({
        "result_occurrence_id": RESULT_ID,
        "lifecycle_projection_digest": projection.lifecycle_projection_digest,
        "decisive_receipt_digests": (
            _receipt(DecisiveProofKind.SAFE_COUNTEREXAMPLE, "safe_counterexample-artifact", projection).receipt_digest,
        ),
        "terminal_timeout_receipt_digests": (),
        "error_receipt_digests": (),
        "malformed_authority": False,
    })
    assert plain.receipt.authority_input_digest == expected


def test_the_concrete_receipt_round_trips_the_strict_codec():
    import json

    from scripts.function_tracer_pcode.authority.decision.canonical_result import _codec, _encoded

    receipt = _receipt(DecisiveProofKind.CONCRETE_COUNTEREXAMPLE, "record", _projection())
    codec = _codec()
    assert codec.loads(json.dumps(_encoded(codec, receipt))) == receipt


# ------------------------------------------------------------------ AC 18: the classifier


def _checks(*, domain=(), not_evaluable=None):
    results = []
    for check in ContradictionCheck:
        if check is not_evaluable:
            results.append(CheckResult(check, CheckVerdict.NOT_EVALUABLE, basis="test"))
        elif check is ContradictionCheck.INPUT_DOMAIN and domain:
            results.append(CheckResult(check, CheckVerdict.PREMISE_VIOLATED, violated_premises=domain))
        else:
            results.append(CheckResult(check, CheckVerdict.COMPATIBLE))
    return results


def test_the_classes():
    assert classify_contradiction(_checks()).klass is ContradictionClass.A
    assert classify_contradiction(_checks(domain=("DECLARED_TYPE_DOMAIN",))).klass is ContradictionClass.B1
    assert classify_contradiction(_checks(domain=("TYPE_HYPOTHESIS", "WIDTH_HYPOTHESIS"))).klass is ContradictionClass.B2
    # a research-domain premise violated with a method one is B1 (the NOT_EQ is outside the domain)
    assert classify_contradiction(_checks(domain=("TYPE_HYPOTHESIS", "DECLARED_TYPE_DOMAIN"))).klass is ContradictionClass.B1
    assert classify_contradiction(_checks()).reason == "cross_method_contradiction"


@pytest.mark.parametrize("check", list(ContradictionCheck), ids=lambda c: c.value)
def test_every_check_not_evaluable_is_c(check):
    classification = classify_contradiction(_checks(not_evaluable=check))
    assert classification.klass is ContradictionClass.C
    assert classification.reason == "contradiction_compatibility_unverified"


def test_an_unregistered_premise_a_missing_or_repeated_check_is_c():
    assert classify_contradiction(_checks(domain=("SOME_PREMISE",))).detail == "premise_role_unregistered"
    assert classify_contradiction(_checks()[:-1]).klass is ContradictionClass.C
    assert classify_contradiction(_checks() + _checks()[:1]).klass is ContradictionClass.C
    with pytest.raises(ValueError):
        CheckResult(ContradictionCheck.OBSERVATION, CheckVerdict.PREMISE_VIOLATED)  # names no premise


def test_a_failure_to_classify_is_c():
    def broken():
        raise KeyError("missing fact")

    classification = classify_contradiction_safely(broken)
    assert classification.klass is ContradictionClass.C and classification.detail.startswith("classification_failed")


def test_production_facts_classify_c_in_contract_v1():
    """The input-domain check has no evaluator and R_V = 0: every production pair is C."""
    # what the conditional lane knows of its EQ side: the manifest and the assumption kinds
    checks = evaluate_checks(
        EqSideFacts(manifest=MANIFEST, assumption_kinds=("EXTERNAL_CALLEE_SPEC",)),
        concrete_evidence=_evidence(), concrete_manifest=MANIFEST,
    )
    verdicts = {result.check: result.verdict for result in checks}
    # no program identity of the EQ side: the semantics are not shown the same
    assert verdicts[ContradictionCheck.SEMANTICS] is CheckVerdict.NOT_EVALUABLE
    assert verdicts[ContradictionCheck.INPUT_CORRESPONDENCE] is CheckVerdict.NOT_EVALUABLE
    assert verdicts[ContradictionCheck.INPUT_DOMAIN] is CheckVerdict.NOT_EVALUABLE
    assert verdicts[ContradictionCheck.OBSERVATION] is CheckVerdict.NOT_EVALUABLE
    assert verdicts[ContradictionCheck.ASSUMPTIONS] is CheckVerdict.NOT_EVALUABLE
    assert classify_contradiction(checks).klass is ContradictionClass.C


def _conditional(projection, *kinds, apply=False, classification=None):
    premises = (AssumptionPremise(AssumptionKind.EXTERNAL_CALLEE_SPEC, "test", (("callee", "log"),)),)
    receipts = tuple(
        ConditionalDecisiveProofReceipt.create(
            result_occurrence_id=RESULT_ID, lifecycle_projection_digest=projection.lifecycle_projection_digest,
            proof_kind=kind, proof_artifact_digest=f"{kind.value.lower()}-artifact", assumption_dependencies=premises,
        )
        for kind in kinds
    )
    from scripts.function_tracer_pcode.tests.unit.test_issue325_obligation_scope import _unconditional_unknown

    return finalize_conditional_decision_with_scope(ConditionalFinalizationAuthority(
        RESULT_ID, _unconditional_unknown(projection), projection, premises,
        conditional_decisive_proof_receipts=receipts,
        concrete_reliance=_reliance() if ConditionalDecisiveProofKind.CONDITIONAL_CONCRETE_COUNTEREXAMPLE in kinds else None,
        contradiction=classification, apply_contradiction=apply,
    ))


EQ_CONCRETE = (ConditionalDecisiveProofKind.CONDITIONAL_EQ_CLOSURE, ConditionalDecisiveProofKind.CONDITIONAL_CONCRETE_COUNTEREXAMPLE)


@pytest.mark.parametrize("klass", list(ContradictionClass))
def test_off_the_conditional_lane_records_the_class_and_keeps_error(klass):
    finalization = _conditional(_projection([_row(0)]), *EQ_CONCRETE, classification=_classified(klass))
    assert finalization.receipt.conditional_outcome is Outcome.ERROR
    assert finalization.contradiction.klass is klass and finalization.contradiction_applied is False


@pytest.mark.parametrize("klass, outcome", [
    (ContradictionClass.A, Outcome.ERROR),
    (ContradictionClass.B1, Outcome.EQUIVALENT),
    (ContradictionClass.B2, Outcome.UNKNOWN),
    (ContradictionClass.C, Outcome.UNKNOWN),
])
def test_on_the_conditional_lane_applies_the_class(klass, outcome):
    projection = _projection([_row(0)])
    finalization = _conditional(projection, *EQ_CONCRETE, apply=True, classification=_classified(klass))
    assert finalization.receipt.conditional_outcome is outcome and finalization.contradiction_applied
    off = _conditional(projection, *EQ_CONCRETE, classification=_classified(klass))
    assert off.receipt.authority_input_digest != finalization.receipt.authority_input_digest


def test_a_conditional_smt_eq_not_eq_pair_stays_error_on():
    kinds = (ConditionalDecisiveProofKind.CONDITIONAL_EQ_CLOSURE, ConditionalDecisiveProofKind.CONDITIONAL_SAFE_COUNTEREXAMPLE)
    finalization = _conditional(_projection([_row(0)]), *kinds, apply=True)
    assert finalization.receipt.conditional_outcome is Outcome.ERROR and finalization.contradiction is None




def test_a_fact_reliance_record_reads_back_strictly():
    from scripts.function_tracer_pcode.core.fact_reliance import RelianceBasis

    reliance = _reliance()
    assert ReliesOn.from_json(reliance.to_json()) == reliance
    assert ReliesOn.from_json(reliance.to_json()).digest == reliance.digest
    universal = ReliesOn.unknown_provenance(reason="test")
    assert ReliesOn.from_json(universal.to_json()).basis is RelianceBasis.UNKNOWN_PROVENANCE
    payload = reliance.to_json()
    for bad in (
        {**payload, "extra": 1},
        {**payload, "schema": "fact-reliance-v0"},
        {**payload, "basis": "SOME"},
        {**payload, "refs": [["NO_KIND", "LEFT", "PARAMETERS"]]},
        {**payload, "refs": payload["refs"] + [["ABI_MODEL", "LEFT", "FUNCTION"]]},  # not in written (sorted) order
        {**payload, "unrecorded_sites": ["site"]},  # a closure records none
    ):
        with pytest.raises(ValueError):
            ReliesOn.from_json(bad)
