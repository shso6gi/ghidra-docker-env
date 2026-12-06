"""Issue #344 (E5 PR-B, review): what a promotion guarantees before and after the decision.

The decision-essential grounds of a promoted NOT_EQ are the promotion authority (derived
after the seal, before the decision; replayed from the bundle) and what it must be able
to carry.  The NOT_EQ contract record is written after the decision as a report, but it
is the same function of the same inputs, so the authority builds it **before** the
decision with fixed-width stand-ins for the digests that do not exist yet
(``contract_record_preflight``): a record that cannot be built or does not fit refuses
the promotion.  After the decision, a promoted NOT_EQ whose record still is not attached
(an internal failure, a binding mismatch) is superseded by a durable ERROR.  Neither
direction makes a digest depend on its own record (receipt -> authority, record ->
receipt + authority; never the reverse).

The residual assumptions are judged against the coverage table of the contract version
itself (``residual_coverage``): a requirement set that drops a covering condition (D16,
a new version) leaves the assumption uncovered, and an unknown version covers nothing.

Every test here drives the artificial success path (a test substitution of the pure
condition assessment and of the registry; production has neither) and injects one
failure; ON is never evaluated on real data.
"""

from __future__ import annotations

import json
from unittest.mock import patch

import pytest

from scripts.function_tracer_pcode.authority.contracts import Outcome
from scripts.function_tracer_pcode.authority.decision import not_eq_contract as contract_module
from scripts.function_tracer_pcode.authority.decision import not_eq_contract_producer as producer_module
from scripts.function_tracer_pcode.authority.decision import obligation_scope as scope_module
from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
    NOT_EQ_CONTRACT_VERSION,
    PROMOTION_REQUIRED_CONDITIONS,
    RESIDUAL_ASSUMPTION_COVERAGE,
    RESIDUAL_ASSUMPTION_COVERAGE_BY_VERSION,
    NotEqContractCondition as C,
    ConditionState,
    residual_coverage,
)
from scripts.function_tracer_pcode.authority.decision.not_eq_promotion import (
    PromotionRefusal,
    PromotionSetting,
    PromotionState,
    judge_main_promotion,
    promotion_authority_from_json,
)
from scripts.function_tracer_pcode.authority.lifecycle.production_boundary import PROMOTED_CONTRACT_UNATTACHED
from scripts.function_tracer_pcode.tests.unit.test_issue344_promotion_flow import (
    ON,
    _admitting_registry,
    _bundle,
    _established_patches,
    _validate,
)
from scripts.function_tracer_pcode.tests.unit.test_issue336_stage2_producer import _pair_flow

pytestmark = pytest.mark.wall_clock

KINDS = sorted(RESIDUAL_ASSUMPTION_COVERAGE)


def _conditions(state="ESTABLISHED", **overrides):
    return [{"condition": c.value, "state": overrides.get(c.value, state)} for c in C]


def _judge(version=NOT_EQ_CONTRACT_VERSION, conditions=None, residual=KINDS):
    return judge_main_promotion(
        setting=PromotionSetting.ON, contract_version=version, family="CONCRETE_COUNTEREXAMPLE",
        conditions=_conditions() if conditions is None else conditions, residual_assumptions=residual,
    )


# ------------------------------------------------------------------ coverage per version


def test_every_version_with_a_requirement_set_has_a_coverage_table_inside_it():
    assert set(RESIDUAL_ASSUMPTION_COVERAGE_BY_VERSION) == set(PROMOTION_REQUIRED_CONDITIONS)
    for version, table in RESIDUAL_ASSUMPTION_COVERAGE_BY_VERSION.items():
        for kind, covering in table.items():
            assert covering and covering <= PROMOTION_REQUIRED_CONDITIONS[version], (version, kind)


def test_all_established_and_covered_is_promoted():
    assert _judge().state is PromotionState.PROMOTED


def test_a_requirement_set_that_drops_a_covering_condition_leaves_the_assumption_uncovered():
    """D16 may change the requirement set; the coverage must not be lost silently."""
    reduced = PROMOTION_REQUIRED_CONDITIONS[NOT_EQ_CONTRACT_VERSION] - {C.INPUT_SOURCE_VALID}
    with patch.dict(contract_module.PROMOTION_REQUIRED_CONDITIONS, {NOT_EQ_CONTRACT_VERSION: reduced}):
        judgment = _judge()
    assert judgment.state is PromotionState.REFUSED
    assert judgment.refusal is PromotionRefusal.UNCOVERED_RESIDUAL_ASSUMPTION
    assert judgment.missing == ("INPUT_SOURCE_VALIDITY",)


def test_a_version_without_a_coverage_table_covers_nothing():
    future = "not-eq-contract-v2"
    with patch.dict(contract_module.PROMOTION_REQUIRED_CONDITIONS,
                    {future: PROMOTION_REQUIRED_CONDITIONS[NOT_EQ_CONTRACT_VERSION]}):
        judgment = _judge(version=future)
        assert judgment.refusal is PromotionRefusal.UNCOVERED_RESIDUAL_ASSUMPTION
        assert judgment.missing == tuple(KINDS)
        # no residual assumption at all still names the missing table
        assert residual_coverage(future, (), {}) == (("*",), ())
    assert _judge(version=future).refusal is PromotionRefusal.UNKNOWN_CONTRACT_VERSION


def test_an_unlisted_kind_and_an_unestablished_covering_condition_refuse():
    judgment = _judge(residual=(*KINDS, "EXTERNAL_CALLEE_SPEC"))
    assert judgment.refusal is PromotionRefusal.UNCOVERED_RESIDUAL_ASSUMPTION
    assert judgment.missing == ("EXTERNAL_CALLEE_SPEC",)
    states = {c: ConditionState.ESTABLISHED for c in C}
    states[C.OBSERVATION_VERIFIED_RANGE] = ConditionState.UNCHECKED
    assert residual_coverage(NOT_EQ_CONTRACT_VERSION, KINDS, states) == (
        (), ("CONCRETE_RETURN_OBSERVATION:OBSERVATION_VERIFIED_RANGE",),
    )
    judgment = _judge(conditions=_conditions(OBSERVATION_VERIFIED_RANGE="UNCHECKED"))
    assert judgment.refusal is PromotionRefusal.CONDITIONS_UNESTABLISHED


# ---------------------------------------- before the decision: the record must be buildable


def _success_patches(*extra):
    registry = _admitting_registry()
    return (*_established_patches(), patch.object(scope_module, "production_guard_registry", lambda: registry), *extra)


def _run(*extra):
    stack = _success_patches(*extra)
    for item in stack:
        item.start()
    try:
        result, payload, _events, _, _ = _pair_flow(concrete=True, options=ON)
        bundle = _bundle(result)
        validated = _validate(bundle, result)
    finally:
        for item in reversed(stack):
            item.stop()
    return result, payload, bundle, validated


def test_the_success_path_attaches_the_record_the_preflight_built():
    result, payload, bundle, validated = _run()
    assert validated["outcome"] == "NOT_EQ"
    authority = promotion_authority_from_json(bundle["concrete_promotion_authority"])
    assert authority.judgment.state is PromotionState.PROMOTED
    assert payload["diagnostics"]["not_eq_contract"]["state"] == "attached"


@pytest.mark.parametrize("injection, refusal", [
    # one bound for the preflight, the builder and the output schema (all read the same constant)
    (lambda: _patched_bound(2_000), "CONTRACT_RECORD_OVER_BOUND"),
    (lambda: patch.object(contract_module, "build_record", _raise_value_error), "CONTRACT_RECORD_UNBUILDABLE"),
], ids=["over-bound", "unbuildable"])
def test_a_record_that_cannot_be_carried_refuses_the_promotion_before_the_decision(injection, refusal):
    result, payload, bundle, validated = _run(injection())
    authority = promotion_authority_from_json(bundle["concrete_promotion_authority"])
    assert authority.judgment.state is PromotionState.REFUSED and authority.judgment.refusal.value == refusal
    # no NOT_EQ: the main decision is the stream's alone (UNKNOWN), and the replay agrees
    assert result.decision_receipt.outcome is Outcome.UNKNOWN and validated["outcome"] == "UNKNOWN"
    assert [item["payload"]["proof_kind"] for item in bundle["decisive_proof_receipts"]] == []


class _patched_bound:
    def __init__(self, value):
        self.patches = (patch.object(contract_module, "NOT_EQ_CONTRACT_MAX_BYTES", value),
                        patch.object(producer_module, "NOT_EQ_CONTRACT_MAX_BYTES", value))

    def start(self):
        for item in self.patches:
            item.start()

    def stop(self):
        for item in reversed(self.patches):
            item.stop()


def _raise_value_error(**_kw):
    raise ValueError("injected")


# --------------------------------- after the decision: an unattached record is a durable ERROR


def _unpaired(*_a, **_k):
    return producer_module._ReceiptArtifacts(())


@pytest.mark.parametrize("injection, state", [
    (lambda: patch.object(producer_module, "_receipt_artifacts", _unpaired), "failed"),
    (lambda: patch.object(producer_module, "NOT_EQ_CONTRACT_MAX_BYTES", 2_000), "over_bound"),
    (lambda: patch.object(producer_module, "build_not_eq_contract",
                          lambda *a, **k: (None, {"state": "failed", "error": "injected"})), "failed"),
], ids=["binding-mismatch", "over-bound-after", "builder-failed"])
def test_a_promoted_not_eq_without_its_record_is_a_durable_error(injection, state):
    result, payload, bundle, validated = _run(injection())
    assert payload["diagnostics"]["not_eq_contract"]["state"] == state
    assert result.decision_receipt.outcome is Outcome.ERROR and validated["outcome"] == "ERROR"
    assert payload["final_outcome"] == "ERROR" and payload["error_message"] == PROMOTED_CONTRACT_UNATTACHED
    assert payload.get("not_eq_contract") is None
    # the superseded decision was the promoted NOT_EQ (its promotion stays in the diagnostics)
    assert payload["diagnostics"]["concrete_promotion"]["judgment"]["state"] == "PROMOTED"


# ------------------------------------------------- the bundle with the authority, on

def test_the_on_bundle_fits_the_envelope_and_a_bundle_over_it_is_an_output_violation():
    from scripts.function_tracer_pcode.checker.output_preparation import (
        AuthoritySeal,
        OutputEnvelopeInvariantViolation,
        build_final_result_envelope,
        envelope_seal_work,
    )

    stack = _success_patches()
    for item in stack:
        item.start()
    try:
        result, _payload, _events, _, _ = _pair_flow(concrete=True, options=ON)
        evidence, session = result._canonical_finalization_context
        envelope = build_final_result_envelope(
            result, seal=AuthoritySeal(evidence=evidence, session=session), work=envelope_seal_work(),
        )
        bundle = envelope.payload["canonical_result_finalization_bundle"]
        bundle_bytes = len(json.dumps(bundle, ensure_ascii=True))
        authority_bytes = len(json.dumps(bundle["concrete_promotion_authority"], ensure_ascii=True))
        assert envelope.payload["final_outcome"] == "NOT_EQ"
        assert authority_bytes < bundle_bytes <= envelope.plan.limit()
        # the same result under a limit the bundle cannot fit: the output contract is violated
        # (the CLI turns it into a durable ERROR that supersedes the receipt, Issue #22 PR-22-D)
        prepared = result.prepared_semantic_payload
        result.prepared_semantic_payload = prepared.__class__(**{
            **prepared.__dict__,
            "plan": prepared.plan.__class__(**{**prepared.plan.__dict__, "max_bytes": bundle_bytes}),
        })
        with pytest.raises(OutputEnvelopeInvariantViolation):
            build_final_result_envelope(
                result, seal=AuthoritySeal(evidence=evidence, session=session), work=envelope_seal_work(),
            )
    finally:
        for item in reversed(stack):
            item.stop()
    print(f"on bundle bytes {bundle_bytes}; promotion authority bytes {authority_bytes}")
