"""Issue #344 (E5 PR-A): the research premise manifest, the contract producer, the output bound.

* the research premise manifest's digest moves with any component version;
* the producer builds a column only for a NOT_EQ, binds an SMT record to the
  committed counterexample and the session's M2 record, lists the declarations
  that spared a concrete record, and contains its own failures (no column, a
  diagnostic) instead of raising;
* the output schema bounds the column and the headroom still fits the default.
"""

from __future__ import annotations

from types import SimpleNamespace

import pytest


def test_manifest_digest_moves_with_a_component_version(monkeypatch):
    from scripts.function_tracer_pcode.authority.decision import research_premises
    from scripts.function_tracer_pcode.proof.ub import constraints

    first = research_premises.build_research_premise_manifest(ghidra_version="12.0.1")
    assert first == research_premises.build_research_premise_manifest(ghidra_version="12.0.1")
    assert first.digest != research_premises.build_research_premise_manifest(ghidra_version="12.0.2").digest
    monkeypatch.setattr(constraints, "UB_CONSTRAINT_BUILDER_VERSION", "ub-constraint-builder-test")
    assert first.digest != research_premises.build_research_premise_manifest(ghidra_version="12.0.1").digest
    with pytest.raises(TypeError):
        research_premises.build_research_premise_manifest(ghidra_version="")
    names = research_premises.manifest_component_names()
    for name in ("pcode.ghidra", "pcode.executor", "abi.models", "abi.model_ids", "concrete.input_candidate", "observation.fp_comparison",
                 "ub.monitor_table", "ub.input_validity", "observation.claim", "ub.smt_constraint_builder",
                 "domain.allowed_differences", "domain.input", "contract.not_eq"):
        assert name in names


# ------------------------------------------------------------------ producer


def _registry_digest():
    from scripts.function_tracer_pcode.authority.decision.obligation_scope import production_guard_registry

    return production_guard_registry().digest


class _Scope:
    def __init__(self, evidence, causes=(), registry_digest=None):
        self._payload = {
            "evidence": list(evidence), "causes": list(causes),
            "guard_registry_digest": registry_digest or _registry_digest(),
        }

    def to_json(self):
        return self._payload


def _outcome(value):
    return SimpleNamespace(value=value)


def _main_result(outcome="NOT_EQ"):
    return SimpleNamespace(
        decision_receipt=SimpleNamespace(outcome=_outcome(outcome), result_occurrence_id="occ", receipt_digest="D" * 64),
        conditional_decision_receipt=None,
    )


def _candidate(receipt="R" * 64, artifact="A" * 64, scope_kind="SAFE_COUNTEREXAMPLE"):
    return SimpleNamespace(
        decisive_proof_receipt_digests=(receipt,),
        decisive_proof_artifact_digests=(artifact,),
        obligation_scope=_Scope([{"side": "DISEQUIVALENCE", "unblocked": True, "proof_kind": scope_kind, "evidence_id": receipt}]),
    )


QUERY = "(check-sat)"


def _formula():
    from scripts.function_tracer_pcode.proof.ub.binding import query_text_digest

    return query_text_digest(QUERY)


def _session_with_commit(artifact="A" * 64, formula=None, record=True):
    from scripts.function_tracer_pcode.authority.lifecycle import production_signals as signals
    from scripts.function_tracer_pcode.proof.ub.binding import SmtQueryPath, UbConstraintSet
    from scripts.function_tracer_pcode.proof.ub.constraints import UB_CONSTRAINT_KINDS

    formula = formula or _formula()
    session = SimpleNamespace(domain_signal_state={})
    binding = signals.SatCounterexampleEvidenceBinding(formula, "M" * 64, "P" * 64, (0, 0))
    session.domain_signal_state[signals.SAFE_COUNTEREXAMPLE_COMMITTED_KEY] = signals.CommittedSafeCounterexample(artifact, binding)
    if record:
        signals.record_smt_ub_constraint_binding(
            UbConstraintSet.build(requested=UB_CONSTRAINT_KINDS, left=(), right=()),
            formula_text=QUERY, formula_digest=formula, path=SmtQueryPath.PAIRWISE_QUERY, session=session,
        )
    return session


def _build(result, candidate, session):
    from scripts.function_tracer_pcode.authority.decision.not_eq_contract_producer import build_not_eq_contract
    from scripts.function_tracer_pcode.authority.decision.research_premises import build_research_premise_manifest

    return build_not_eq_contract(
        result, candidate=candidate, projection=SimpleNamespace(c_active_base=()), session=session,
        manifest=build_research_premise_manifest(ghidra_version="12.0.1"),
    )


def test_producer_binds_the_main_smt_record_to_the_committed_counterexample_and_its_m2():
    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import validate_column

    column, state = _build(_main_result(), _candidate(), _session_with_commit())
    assert state["state"] == "attached"
    payload = column.to_json()
    validate_column(payload)
    (record,) = payload["records"]
    assert record["lane"] == "UNCONDITIONAL"
    assert record["binding"]["formula_digest"] == _formula()
    assert record["binding"]["model_digest"] == "M" * 64
    assert record["binding"]["proof_artifact_digest"] == "A" * 64
    assert record["binding"]["decision_receipt_digest"] == "D" * 64
    assert record["inputs"]["m2"]["state"] == "BOUND"
    assert record["inputs"]["m2"]["path"] == "PAIRWISE_QUERY"
    assert record["validity"]["level"] == "V0"
    states = {item["condition"]: (item["state"], item["basis"]) for item in record["conditions"]}
    assert states["PREMISE_MANIFEST_CONSISTENT"] == ("ESTABLISHED", "MANIFEST_CONSISTENT")


def test_producer_fails_closed_on_a_scope_judged_under_another_registry():
    """Positive control: the declarations are read from the registry the scope was judged under."""

    candidate = _candidate()
    candidate.obligation_scope = _Scope(candidate.obligation_scope.to_json()["evidence"], registry_digest="0" * 64)
    column, state = _build(_main_result(), candidate, _session_with_commit())
    assert column is None and state["state"] == "failed"
    assert "another guard registry" in state["error"]


def test_producer_records_unbound_m2_when_the_commit_is_another_artifact_or_unrecorded():
    column, _ = _build(_main_result(), _candidate(), _session_with_commit(artifact="X" * 64))
    record = column.to_json()["records"][0]
    assert record["inputs"]["m2"]["state"] == "UNBOUND"
    assert record["inputs"]["m2"]["detail"] == "committed_counterexample_is_another_artifact"
    column, _ = _build(_main_result(), _candidate(), _session_with_commit(record=False))
    assert column.to_json()["records"][0]["inputs"]["m2"]["detail"] == "no_record_for_formula"
    column, _ = _build(_main_result(), _candidate(), SimpleNamespace(domain_signal_state={}))
    assert column.to_json()["records"][0]["inputs"]["m2"]["detail"] == "no_committed_counterexample"


def test_producer_builds_nothing_without_a_not_eq_and_contains_its_failures():
    column, state = _build(_main_result("UNKNOWN"), _candidate(), _session_with_commit())
    assert column is None and state == {"state": "not_not_eq"}
    column, state = _build(_main_result(), _candidate(scope_kind="EQ_CLOSURE"), _session_with_commit())
    assert column is None and state["state"] == "failed"
    broken = _candidate()
    broken.decisive_proof_artifact_digests = ()
    column, state = _build(_main_result(), broken, _session_with_commit())
    assert column is None and state["state"] == "failed"


def test_producer_does_not_attach_a_column_above_its_bound(monkeypatch):
    from scripts.function_tracer_pcode.authority.decision import not_eq_contract_producer as producer

    monkeypatch.setattr(producer, "NOT_EQ_CONTRACT_MAX_BYTES", 100)
    column, state = _build(_main_result(), _candidate(), _session_with_commit())
    assert column is None and state["state"] == "over_bound"


def test_output_schema_bounds_the_column_and_the_headroom_fits_the_default():
    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import NOT_EQ_CONTRACT_MAX_BYTES
    from scripts.function_tracer_pcode.checker.output_preparation import RESULT_FIELDS
    from scripts.function_tracer_pcode.checker.output_schema import authority_field_bounds, required_headroom_bytes

    assert "not_eq_contract" in {field.key for field in RESULT_FIELDS}
    assert authority_field_bounds()["not_eq_contract"].max_bytes == NOT_EQ_CONTRACT_MAX_BYTES
    assert required_headroom_bytes() < 33_554_432


def _conditional_result(kind, column=None, artifact=None, causes=()):
    scope = _Scope(
        [{"side": "DISEQUIVALENCE", "unblocked": True, "proof_kind": kind, "evidence_id": "E" * 64}],
        causes,
    )
    result = SimpleNamespace(
        decision_receipt=SimpleNamespace(outcome=_outcome("UNKNOWN"), result_occurrence_id="occ", receipt_digest="D" * 64),
        conditional_decision_receipt=SimpleNamespace(
            conditional_outcome=_outcome("NOT_EQ"), result_occurrence_id="occ", receipt_digest="Q" * 64,
        ),
        conditional_obligation_scope=scope,
        conditional_concrete_evidence=column,
    )
    if artifact is not None:
        result._conditional_external_artifact = artifact
    return result


def _build_conditional(result, rows=()):
    from scripts.function_tracer_pcode.authority.decision.not_eq_contract_producer import build_not_eq_contract
    from scripts.function_tracer_pcode.authority.decision.research_premises import build_research_premise_manifest

    return build_not_eq_contract(
        result, candidate=SimpleNamespace(obligation_scope=_Scope([])), projection=SimpleNamespace(c_active_base=rows),
        session=SimpleNamespace(domain_signal_state={}),
        manifest=build_research_premise_manifest(ghidra_version="12.0.1"),
    )


def test_producer_lists_the_declarations_that_spared_a_concrete_record():
    from scripts.function_tracer_pcode.tests.unit.test_issue344_not_eq_contract import _evidence

    payload = _evidence()
    column = SimpleNamespace(payload=lambda: payload)
    rows = (SimpleNamespace(cause_id="c1", reason_id="recurrence_proposal_validation_unproven"),
            SimpleNamespace(cause_id="c2", reason_id="return_width_provenance_unavailable"))
    causes = [{"cause_id": "c1", "bases": ["DISJOINT"]}, {"cause_id": "c2", "bases": ["EFFECT_NOT_APPLICABLE"]}]
    built, state = _build_conditional(_conditional_result("CONDITIONAL_CONCRETE_COUNTEREXAMPLE", column=column, causes=causes), rows)
    assert state["state"] == "attached"
    (record,) = built.to_json()["records"]
    assert record["lane"] == "CONDITIONAL"
    assert record["inputs"]["sparing_declarations"] == [["recurrence_proposal_validation_unproven", ["CONDITIONAL"]]]
    assert record["binding"]["evidence_record_digest"] == payload["record_digest"]
    assert record["binding"]["conditional_receipt_digest"] == "Q" * 64
    states = {item["condition"]: item["state"] for item in record["conditions"]}
    assert states["DECLARATIONS_ADMITTED_FOR_MAIN"] == "UNESTABLISHED"
    # a spared row of an undeclared reason is an inconsistency: contained
    causes = [{"cause_id": "c2", "bases": ["DISJOINT"]}]
    built, state = _build_conditional(_conditional_result("CONDITIONAL_CONCRETE_COUNTEREXAMPLE", column=column, causes=causes), rows)
    assert built is None and state["state"] == "failed"
    # a concrete NOT_EQ without its evidence column: contained
    built, state = _build_conditional(_conditional_result("CONDITIONAL_CONCRETE_COUNTEREXAMPLE"), rows)
    assert built is None and state["state"] == "failed"


def test_producer_records_a_conditional_smt_counterexample_with_its_assumptions():
    artifact = SimpleNamespace(
        proof_kind="CONDITIONAL_SAFE_COUNTEREXAMPLE", artifact_digest="A" * 64, formula_digest="F" * 64,
        assumption_set=(SimpleNamespace(kind=SimpleNamespace(value="EXTERNAL_CALLEE_SPEC")),),
    )
    built, state = _build_conditional(_conditional_result("CONDITIONAL_SAFE_COUNTEREXAMPLE", artifact=artifact))
    assert state["state"] == "attached"
    (record,) = built.to_json()["records"]
    assert record["inputs"]["residual_assumptions"] == ["EXTERNAL_CALLEE_SPEC"]
    assert record["inputs"]["safety_basis"] == "CONDITIONAL_SAFETY_REASONS_EMPTY"
    assert record["validity"]["level"] == "V0"
    # the lane keeps no model of its counterexample: M2 cannot be bound to it
    assert record["inputs"]["m2"]["state"] == "UNBOUND"
    assert record["inputs"]["m2"]["detail"] == "conditional_lane_keeps_no_counterexample_model"
    assert record["binding"]["model_digest"] is None
    assert record["validity"]["means"]["M2"] == "UNBOUND"
    built, state = _build_conditional(_conditional_result("CONDITIONAL_SAFE_COUNTEREXAMPLE"))
    assert built is None and state["state"] == "failed"
