"""Issue #344 (E5 PR-B): the promotion through the production path (connector, R, finish, bundle).

One pair through ``check_from_binaries`` with the production connector (the E3 stage-2
harness ``_pair_flow``: a SAT-safety blocker and a SAT witness, an unconditional
UNKNOWN, R confirming a concrete difference):

* on, with the production conditions -- REFUSED (the missing conditions recorded);
  the decision, the exit code, the blockers and the sealed stream are the off ones,
  the canonical bundle carries the authority and its replay derives it again;
* on, with every condition established (a test substitution of the pure condition
  assessment; production has no such path) -- PROMOTED: the receipt is an adoption
  candidate; the main lane's scope still decides whether it is decisive (the
  SAT-safety row is spared only for the conditional lane, so the main decision stays
  UNKNOWN), and with a registry admitting it for the main lane the decision is
  NOT_EQ with a ``CONCRETE_COUNTEREXAMPLE`` receipt that the bundle replay accepts;
* failures of the judgment are contained (REFUSED / nothing judged; the off decision);
* a tampered authority makes the replay fail (the bundle is malformed);
* off, nothing of this runs (the E3 tests pin the off path unchanged).
"""

from __future__ import annotations

import copy
import json
from types import SimpleNamespace
from unittest.mock import patch

import pytest

from scripts.function_tracer_pcode.authority.contracts import Outcome
from scripts.function_tracer_pcode.authority.decision import not_eq_contract as contract_module
from scripts.function_tracer_pcode.authority.decision import not_eq_promotion as promotion_module
from scripts.function_tracer_pcode.authority.decision import obligation_scope as scope_module
from scripts.function_tracer_pcode.authority.decision.not_eq_contract import validate_column
from scripts.function_tracer_pcode.authority.decision.not_eq_promotion import (
    PromotionState,
    promotion_authority_from_json,
)
from scripts.function_tracer_pcode.tests.unit.test_issue336_stage2_producer import (
    _decision_surface,
    _pair_flow,
    _records,
)

pytestmark = pytest.mark.wall_clock

ON = SimpleNamespace(budget_seconds=30.0, step_limit=1000, main_promotion="on")


def _bundle(result):
    from scripts.function_tracer_pcode.authority.decision.canonical_result import (
        build_canonical_result_finalization_bundle,
    )
    from scripts.function_tracer_pcode.authority.seal_work import SealWorkBudget

    evidence, session = result._canonical_finalization_context
    return build_canonical_result_finalization_bundle(
        result_payload_preimage=result.to_dict(), evidence=evidence, session=session, work=SealWorkBudget.for_result(),
    )


def _validate(bundle, result):
    from scripts.function_tracer_pcode.authority.decision.canonical_result import (
        validate_canonical_result_finalization_bundle,
    )
    from scripts.function_tracer_pcode.authority.seal_work import SealWorkBudget

    return validate_canonical_result_finalization_bundle(
        bundle, result_payload_preimage=result.to_dict(), work=SealWorkBudget.for_result(),
    )


def _all_established(inputs, *, manifest):
    real = contract_module._REAL_ASSESS(inputs, manifest=manifest)
    return [{**item, "state": "ESTABLISHED"} for item in real]


contract_module._REAL_ASSESS = contract_module.assess_conditions


def _established_patches():
    """The test substitution: every condition ESTABLISHED (no production path does this)."""
    return (
        patch.object(promotion_module, "assess_conditions", _all_established),
        patch.object(contract_module, "assess_conditions", _all_established),
    )


def _event_kinds(events):
    return [event.header.event_type.value for event in events]


def test_on_with_production_conditions_is_refused_and_keeps_the_off_decision():
    off, off_payload, off_events, _, _ = _pair_flow(concrete=True)
    on, on_payload, on_events, _, _ = _pair_flow(concrete=True, options=ON)
    assert _decision_surface(on, on_payload) == _decision_surface(off, off_payload)
    assert on.conditional_outcome == off.conditional_outcome == "NOT_EQ"
    # the stream is the off one: no event, no decision_effect added (E3's R record unchanged)
    assert _event_kinds(on_events) == _event_kinds(off_events)
    assert [e.authority_payload for e in _records(on_events)][0].producer_version
    promotion = on_payload["diagnostics"]["concrete_promotion"]
    assert promotion["setting"] == "on" and promotion["judgment"]["state"] == "REFUSED"
    assert promotion["judgment"]["refusal"] == "CONDITIONS_UNESTABLISHED"
    assert {"INPUT_SOURCE_VALID", "OBSERVATION_VERIFIED_RANGE", "PREMISE_MANIFEST_IN_IDENTITY",
            "DECLARATIONS_ADMITTED_FOR_MAIN"} <= set(promotion["judgment"]["missing"])
    assert "concrete_promotion" not in off_payload["diagnostics"]
    # the bundle carries the authority only on; the replay derives it again
    on_bundle, off_bundle = _bundle(on), _bundle(off)
    assert "concrete_promotion_authority" in on_bundle and "concrete_promotion_authority" not in off_bundle
    _validate(on_bundle, on)
    authority = promotion_authority_from_json(on_bundle["concrete_promotion_authority"])
    assert authority.judgment.state is PromotionState.REFUSED
    # the conditional record names the judgment and its authority
    column = on_payload["not_eq_contract"]
    validate_column(column)
    (record,) = column["records"]
    assert record["lane"] == "CONDITIONAL"
    assert record["promotion"]["judgment"] == "REFUSED" and record["promotion"]["authority_digest"] == authority.digest
    assert off_payload["not_eq_contract"]["records"][0]["promotion"] == {"setting": "off", "judgment": "NOT_EVALUATED"}


def test_promoted_but_blocked_in_the_main_lane_is_an_adoption_candidate_only():
    stack = _established_patches()
    for item in stack:
        item.start()
    try:
        on, payload, _events, _, _ = _pair_flow(concrete=True, options=ON)
        bundle = _bundle(on)
        _validate(bundle, on)
    finally:
        for item in reversed(stack):
            item.stop()
    assert payload["diagnostics"]["concrete_promotion"]["judgment"]["state"] == "PROMOTED"
    # the SAT-safety row is spared only for the conditional lane: the main decision stays UNKNOWN
    assert on.decision_receipt.outcome is Outcome.UNKNOWN
    kinds = [item["payload"]["proof_kind"] for item in bundle["decisive_proof_receipts"]]
    assert kinds == ["CONCRETE_COUNTEREXAMPLE"]
    (cause,) = [c for c in payload["obligation_scope"]["causes"]]
    assert cause["bases"] == ["DECLARATION_NOT_ADMITTED_FOR_LANE"]
    # the conditional lane still issues from R's record, and its record names the judgment
    assert on.conditional_outcome == "NOT_EQ"
    assert payload["not_eq_contract"]["records"][0]["promotion"]["judgment"] == "PROMOTED"


def _admitting_registry():
    """A registry that admits every production declaration for the main lane too (test only)."""
    from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
        PRODUCTION_GUARD_DECLARATIONS,
        GuardDeclaration,
        Lane,
        SealedGuardRegistry,
    )

    return SealedGuardRegistry.build(
        GuardDeclaration(
            item.reason_id, item.guards, basis=item.basis, target_scope=item.target_scope,
            admitted_lanes=frozenset({Lane.CONDITIONAL, Lane.UNCONDITIONAL}),
        )
        for item in PRODUCTION_GUARD_DECLARATIONS
    )


def test_promoted_and_admitted_is_a_decisive_concrete_not_eq_the_replay_accepts():
    registry = _admitting_registry()
    stack = (*_established_patches(), patch.object(scope_module, "production_guard_registry", lambda: registry))
    for item in stack:
        item.start()
    try:
        on, payload, _events, _, _ = _pair_flow(concrete=True, options=ON)
        bundle = _bundle(on)
        validated = _validate(bundle, on)
        column = payload["not_eq_contract"]
        validate_column(column)
    finally:
        for item in reversed(stack):
            item.stop()
    assert on.decision_receipt.outcome is Outcome.NOT_EQ and validated["outcome"] == "NOT_EQ"
    (receipt,) = bundle["decisive_proof_receipts"]
    authority = promotion_authority_from_json(bundle["concrete_promotion_authority"])
    assert receipt["payload"]["proof_kind"] == "CONCRETE_COUNTEREXAMPLE"
    assert receipt["payload"]["proof_artifact_digest"] == authority.payload["evidence"]["record_digest"]
    # the conditional lane does not run after a decided pair
    assert on.conditional_outcome is None
    (record,) = column["records"]
    assert record["lane"] == "UNCONDITIONAL" and record["inputs"]["family"] == "CONCRETE_COUNTEREXAMPLE"
    assert record["promotion"]["judgment"] == "PROMOTED"
    assert record["binding"]["evidence_record_digest"] == receipt["payload"]["proof_artifact_digest"]


def _report_join(result, payload, bundle):
    """The evaluation report's joins of the pair's contract column (Issue #344 PR-A, extended in PR-B)."""
    from scripts.function_tracer_pcode.reporting import concrete_evaluation as ce

    full = {**json.loads(json.dumps(payload, default=str)), "canonical_result_finalization_bundle": bundle}
    rows = tuple(
        (row["occurrence_id"], row["cause_id"], row["reason_id"], row["decision_effect"])
        for row in full.get("c_active_base") or ()
    )
    facts = ce.PairFacts(
        key=("s", "f", "l", "r"), label="Neq", neq_core=True, outcome=full["final_outcome"],
        conditional=full.get("conditional_outcome"), left_sha256=None, right_sha256=None, payload_read=True,
        payload_final_outcome=full["final_outcome"], payload_conditional=full.get("conditional_outcome"),
        result_occurrence_id=full["decision_receipt"]["result_occurrence_id"],
        concrete_evidence_column=full.get("conditional_concrete_evidence"),
        not_eq_contract=full["not_eq_contract"], decision_receipt_digest=full["decision_receipt"]["receipt_digest"],
        contract_refs=ce._contract_refs(full), active_rows=rows,
        scope_record=full.get("conditional_obligation_scope"),
    )
    return ce.contract_join_problems(facts, full["not_eq_contract"], ce.production_guard_registry())


def test_the_report_joins_the_refused_record_to_its_authority():
    on, payload, _events, _, _ = _pair_flow(concrete=True, options=ON)
    assert _report_join(on, payload, _bundle(on)) == []


def test_the_promoted_main_record_joins_and_its_envelope_persists_for_the_pair_status(tmp_path, monkeypatch):
    """The envelope the supervisor reads for the pair status (``canonical_envelope``) carries the
    promoted decision, and its bundle validates again from the persisted bytes."""
    from scripts.function_tracer_pcode.authority.decision.canonical_result import persist_canonical_result_envelope
    from scripts.function_tracer_pcode.authority.process.canonical_envelope import read_canonical_envelope
    from scripts.function_tracer_pcode.authority.seal_work import SealWorkBudget

    monkeypatch.setenv("UNKNOWN_TAXONOMY_V2_SUPERVISOR_ROOT", str(tmp_path))
    monkeypatch.setenv("UNKNOWN_TAXONOMY_V2_EXECUTION_NONCE", "issue344")

    registry = _admitting_registry()
    stack = (*_established_patches(), patch.object(scope_module, "production_guard_registry", lambda: registry))
    for item in stack:
        item.start()
    try:
        on, payload, _events, _, _ = _pair_flow(concrete=True, options=ON)
        bundle = _bundle(on)
        problems = _report_join(on, payload, bundle)
        path = persist_canonical_result_envelope(
            {**on.to_dict(), "canonical_result_finalization_bundle": bundle}, work=SealWorkBudget.for_result(),
        )
        raw = read_canonical_envelope(path).require_within_contract()
        persisted = json.loads(raw.decode("utf-8"))["canonical_result_payload"]
        stored = persisted["canonical_result_finalization_bundle"]
        preimage = {k: v for k, v in persisted.items() if k != "canonical_result_finalization_bundle"}
        from scripts.function_tracer_pcode.authority.decision.canonical_result import (
            validate_canonical_result_finalization_bundle,
        )

        validated = validate_canonical_result_finalization_bundle(
            stored, result_payload_preimage=preimage, work=SealWorkBudget.for_result(),
        )
    finally:
        for item in reversed(stack):
            item.stop()
    assert problems == []
    assert validated["outcome"] == "NOT_EQ" and persisted["final_outcome"] == "NOT_EQ"
    assert "concrete_promotion_authority" in stored


def test_a_tampered_authority_does_not_replay():
    from scripts.function_tracer_pcode.authority.contracts import authority_digest
    from scripts.function_tracer_pcode.authority.lifecycle.pilot import run_dual_write_pilot

    on, _payload, _events, _, session = _pair_flow(concrete=True, options=ON)
    evidence = on._canonical_finalization_context[0]
    pilot = evidence.pilot_result
    for mutate in (
        lambda p: p["judgment"].update(state="PROMOTED", refusal=None, missing=[]),
        lambda p: p.update(eq_side_present=True),
        lambda p: p["manifest"]["components"].update({"pcode.executor": "other"}),
        lambda p: p.update(artifact_digest="0" * 64),
    ):
        payload = copy.deepcopy(dict(pilot.concrete_promotion_authority.to_json()))
        mutate(payload)
        payload["authority_digest"] = authority_digest({k: v for k, v in payload.items() if k != "authority_digest"})
        with pytest.raises((ValueError, KeyError)):
            run_dual_write_pilot(
                legacy_outcome=Outcome.UNKNOWN, reducer=session.reducer, stream=pilot.sealed_event_stream,
                terminalizations=tuple(session.terminalizations),
                concrete_promotion=promotion_authority_from_json(payload),
            )


def test_failures_of_the_judgment_are_contained():
    off, off_payload, _, _, _ = _pair_flow(concrete=True)

    def broken(**_kw):
        raise ValueError("inputs")

    with patch.object(promotion_module, "concrete_inputs", broken):
        on, payload, _, _, _ = _pair_flow(concrete=True, options=ON)
        # the derivation is pure: the replay under the same code derives the same refusal
        _validate(_bundle(on), on)
    judgment = payload["diagnostics"]["concrete_promotion"]["judgment"]
    assert judgment == {"state": "REFUSED", "refusal": "promotion_judgment_failed", "missing": []}
    assert _decision_surface(on, payload) == _decision_surface(off, off_payload)

    def raising(**_kw):
        raise TypeError("no record")

    with patch.object(promotion_module, "build_promotion_authority", raising):
        on, payload, _, _, _ = _pair_flow(concrete=True, options=ON)
    promotion = payload["diagnostics"]["concrete_promotion"]
    assert promotion["judgment"] is None and promotion["failure"].startswith("TypeError")
    assert _decision_surface(on, payload) == _decision_surface(off, off_payload)
    assert "concrete_promotion_authority" not in _bundle(on)
