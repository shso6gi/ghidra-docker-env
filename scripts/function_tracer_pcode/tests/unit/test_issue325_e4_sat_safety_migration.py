# -*- coding: utf-8 -*-
"""Issue #325 (E4, C2 / AC11): the SAT-safety discharge list becomes three guard declarations.

Before E4 the conditional lane removed the pair's SAT-safety rows from the lane's
projection whenever a concrete difference was decisive (C2's
``CONCRETE_DISCHARGED_REASON_IDS``), and the same projection was used for the
external-callee lane's SMT evidence.  Now nothing is removed: the three
SAT-safety reasons declare ``SMT_MODEL_REALIZABILITY`` as their guards
(``PAIR_WIDE``), and the scope rule judges each row against each evidence.

The old lane is rebuilt here as the oracle (projection without the SAT-safety
rows, no declaration) and compared with the production lane on every subset of
a pool of rows (SAT-safety of each type, a call row an external-callee
assumption discharges and one it does not, recurrence, an EQ-only row, a
diagnostic row) times every evidence combination (external lane: none /
EQ closure / safe counterexample; concrete difference: none / recorded closure /
unknown provenance):

* the conditional outcome is the same, except -- by design -- a concrete
  difference whose reliance is not a recorded closure: the old lane removed the
  SAT-safety rows for it anyway, the scope rule lets every row block it
  (fail-closed, E1).  No issued production evidence is of that kind (every
  record of the E3 final runs is a closure);
* the assumption set (residual assumptions) and the join to the unconditional
  receipt are the same; an EQ / NOT_EQ conflict is ERROR in both; the lane's
  projection differs exactly when the old lane removed SAT-safety rows;
* the record now says which evidence decided: a SAT-safety row is ``DISJOINT``
  for a recorded concrete closure and still blocks the external lane's SMT
  counterexample (which relies on every fact), where the old lane had removed
  it for both -- the outcome does not change, because the concrete difference
  is unblocked whenever the SMT one was.
"""

from __future__ import annotations

import ast
import itertools
from pathlib import Path

import pytest

from scripts.function_tracer_pcode.authority.contracts import (
    BlockerEligibilityBaseRow,
    CActiveBaseRow,
    Outcome,
    QOpenBaseRow,
    VerifiedLifecycleProjection,
)
from scripts.function_tracer_pcode.authority.decision import obligation_scope as scope_module
from scripts.function_tracer_pcode.authority.decision.conditional import (
    ConditionalDecisiveProofKind,
    ConditionalDecisiveProofReceipt,
    ConditionalFinalizationAuthority,
    canonical_assumption_dependencies,
    finalize_conditional_decision_with_scope,
)
from scripts.function_tracer_pcode.authority.decision.conditional_lane import (
    conditional_discharged_causes,
    conditional_lane_projection,
    issue_conditional_decision_with_scope,
)
from scripts.function_tracer_pcode.authority.decision.decision import (
    DecisiveProofKind,
    DecisiveProofReceipt,
    FinalizationAuthority,
    finalize_decision,
    finalize_decision_with_scope,
)
from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
    PRODUCTION_GUARD_DECLARATIONS,
    GuardTargetScope,
    ScopeBasis,
    SealedGuardRegistry,
    production_guard_registry,
    production_reason_ids,
)
from scripts.function_tracer_pcode.authority.domains.sat_safety import SAT_SAFETY_REASON_REGISTRY
from scripts.function_tracer_pcode.core.fact_reliance import FactKind, RelianceBasis
from scripts.function_tracer_pcode.proof import conditional_lane as proof_lane
from scripts.function_tracer_pcode.proof.sat_safety_resolution import SAT_SAFETY_TYPED_REASON_IDS
from scripts.function_tracer_pcode.tests.unit import test_concrete_counterexample_lane as concrete_fixtures
from scripts.function_tracer_pcode.tests.unit import test_issue20_prb3_conditional_lane as lane_fixtures

PACKAGE_ROOT = Path(__file__).resolve().parents[2]
RESULT_ID = lane_fixtures.RESULT_ID
SAT_IDS = sorted(SAT_SAFETY_TYPED_REASON_IDS)
CONCRETE = ConditionalDecisiveProofKind.CONDITIONAL_CONCRETE_COUNTEREXAMPLE

#: (name, reason, decision_effect, bound to the external lane's modelled callsite)
POOL = (
    ("sat_analysis", "counterexample_analysis_safety_unproven", "blocks_disequivalence", False),
    ("sat_replay", "counterexample_replay_unproven", "blocks_disequivalence", False),
    ("sat_partition", "counterexample_partition_replay_ambiguous", "blocks_disequivalence", False),
    ("call_bound", "pure_call_semantics_unproven", "blocks_decision", True),
    ("call_free", "pure_call_semantics_unproven", "blocks_decision", None),
    ("recurrence", "recurrence_proposal_validation_unproven", "blocks_decision", False),
    ("eq_only", "outcome_path_region_completeness_unproven", "blocks_equivalence", False),
    ("diagnostic", "outcome_path_region_completeness_unproven", "diagnostic_only", False),
)


# ------------------------------------------------------------- declarations


def sat_only_registry():
    """The registry AC11 is about: the production SAT-safety declarations alone (E4 C3 / C4
    add other domains; ``test_issue325_e4_loop_call_declarations`` compares against this)."""
    return SealedGuardRegistry.build(
        [item for item in PRODUCTION_GUARD_DECLARATIONS if item.reason_id in SAT_SAFETY_TYPED_REASON_IDS],
        known_reason_ids=production_reason_ids(),
    )


def test_the_sat_safety_domain_declares_smt_model_realizability_pair_wide():
    domain = {definition.reason_id for definition in SAT_SAFETY_REASON_REGISTRY.snapshot()}
    declared = {item.reason_id: item for item in PRODUCTION_GUARD_DECLARATIONS if item.reason_id in domain}
    assert set(declared) == domain == set(SAT_SAFETY_TYPED_REASON_IDS)
    for item in declared.values():
        assert item.guards == frozenset({FactKind.SMT_MODEL_REALIZABILITY})
        assert item.target_scope is GuardTargetScope.PAIR_WIDE
        assert "AC11" in item.basis and "loopmult10_foo_N_B10_O_B10" in item.basis
    registry = production_guard_registry()
    assert domain <= set(registry.declared_reason_ids())
    assert set(declared) <= production_reason_ids()
    for reason_id in domain:
        assert registry.guards_for(reason_id) == frozenset({FactKind.SMT_MODEL_REALIZABILITY})
    for definition in SAT_SAFETY_REASON_REGISTRY.snapshot():
        # SAT-safety rows block the disequivalence side only: no EQ evidence is ever affected
        assert definition.decision_effect == "blocks_disequivalence"


def test_no_production_code_keeps_a_concrete_discharge_list():
    for path in sorted(PACKAGE_ROOT.rglob("*.py")):
        relative = path.relative_to(PACKAGE_ROOT)
        if relative.parts[0] == "tests":
            continue
        tree = ast.parse(path.read_text(encoding="utf-8"))
        names = {
            node.id if isinstance(node, ast.Name) else node.attr if isinstance(node, ast.Attribute)
            else node.name if isinstance(node, (ast.FunctionDef, ast.ClassDef)) else None
            for node in ast.walk(tree)
        }
        for name in names:
            assert not (name and "concrete_discharged" in name.lower()), (relative, name)


# ------------------------------------------------------------- the old lane, rebuilt


def _projection(specs):
    rows = tuple(
        CActiveBaseRow(RESULT_ID, spec["occurrence_id"], spec["cause_id"], spec["reason_id"],
                       "domain", spec["effect"], spec["target_kind"])
        for spec in specs
    )
    return VerifiedLifecycleProjection.seal(
        result_occurrence_id=RESULT_ID,
        snapshot_digest="snapshot",
        c_active_base=rows,
        q_open_base=tuple(
            QOpenBaseRow(RESULT_ID, row.occurrence_id, row.cause_id, f"req-{i}", "kind", "target")
            for i, row in enumerate(rows)
        ),
        blocker_eligibility_base=tuple(
            BlockerEligibilityBaseRow(RESULT_ID, row.occurrence_id, row.cause_id) for row in rows
        ),
        satisfaction_projection={
            "occurrences": tuple(
                {"occurrence_id": row.occurrence_id, "cause_id": row.cause_id,
                 "live_requirement_ids": (f"req-{i}",), "active": True}
                for i, row in enumerate(rows)
            ),
            "execution_event_digests": (),
        },
    )


def _specs(names):
    specs = []
    for index, name in enumerate(names):
        _name, reason, effect, bound = next(item for item in POOL if item[0] == name)
        if bound is None:
            left, right = (f"fact-left-{index}", lane_fixtures.UNRELATED_LEFT_SITE), (
                f"fact-right-{index}", lane_fixtures.UNRELATED_RIGHT_SITE)
        elif bound:
            left, right = (f"fact-left-{index}", lane_fixtures.LEFT_SITE), (
                f"fact-right-{index}", lane_fixtures.RIGHT_SITE)
        else:
            left = right = None
        spec = lane_fixtures._cause(reason, index=index, left=left, right=right,
                                    prerequisite=bound is not False)
        spec["effect"] = effect
        specs.append(spec)
    return specs


@pytest.fixture(scope="module")
def artifacts():
    """The decisive artifacts (built once): the external lane's and the concrete ones."""
    monkey = pytest.MonkeyPatch()
    try:
        eq = lane_fixtures._artifact_for(disposition=True)
        monkey.setattr(proof_lane, "conditional_counterexample_safety_reasons", lambda *a, **k: ())
        safe = lane_fixtures.run_conditional_proof(
            *lane_fixtures._both_analyses(), observation_policy=lane_fixtures.NO_OBSERVATION,
            solver_runner=lane_fixtures._Solver(False),
        )
    finally:
        monkey.undo()
    assert eq.proof_kind == "CONDITIONAL_EQ_CLOSURE" and safe.proof_kind == "CONDITIONAL_SAFE_COUNTEREXAMPLE"
    concrete = {}
    for name, basis in (("closure", True), ("unknown", False)):
        concrete[name] = concrete_fixtures.run_concrete_counterexample_proof(
            (concrete_fixtures.WITNESS,),
            concrete_fixtures._subjects(
                concrete_fixtures.Fixed(concrete_fixtures._clean(13)),
                concrete_fixtures.Fixed(concrete_fixtures._clean(14)), execution_basis=basis,
            ),
            budget_seconds=30.0, step_limit=1000, result_occurrence_id=RESULT_ID,
        )
    assert concrete["closure"].reliance.basis is RelianceBasis.CLOSURE
    assert concrete["unknown"].reliance.basis is RelianceBasis.UNKNOWN_PROVENANCE
    return {"external": {None: None, "eq": eq, "safe": safe}, "concrete": {None: None, **concrete}}


def _old_lane(decision, projection, result, external, concrete, monkeypatch):
    """The pre-E4 lane: the SAT-safety rows leave the projection when a concrete
    difference is decisive, and no reason declares guards."""
    decisive = []
    removed = set()
    if external is not None:
        decisive.append((ConditionalDecisiveProofKind(external.proof_kind), external.artifact_digest,
                         tuple(external.assumption_set)))
        removed |= conditional_discharged_causes(projection, result=result, artifact=external)
    if concrete is not None:
        decisive.append((CONCRETE, concrete.artifact_digest, tuple(concrete.assumption_set)))
        removed |= {(row.occurrence_id, row.cause_id) for row in projection.c_active_base
                    if row.reason_id in SAT_SAFETY_TYPED_REASON_IDS}
    assumption_set = canonical_assumption_dependencies(p for _k, _d, premises in decisive for p in premises)
    lane = conditional_lane_projection(projection, discharged_causes=removed)
    receipts = tuple(
        ConditionalDecisiveProofReceipt.create(
            result_occurrence_id=RESULT_ID, lifecycle_projection_digest=lane.lifecycle_projection_digest,
            proof_kind=kind, proof_artifact_digest=digest, assumption_dependencies=assumption_set,
        )
        for kind, digest, _premises in decisive
    )
    empty = SealedGuardRegistry.build(())
    monkeypatch.setattr(scope_module, "production_guard_registry", lambda: empty)
    try:
        return finalize_conditional_decision_with_scope(ConditionalFinalizationAuthority(
            RESULT_ID, decision, lane, assumption_set, conditional_decisive_proof_receipts=receipts,
            concrete_reliance=None if concrete is None else concrete.reliance,
        )), lane, removed
    finally:
        monkeypatch.undo()


#: Every non-empty subset of these (an empty projection is not an unconditional UNKNOWN) ...
MAIN_POOL = ("sat_analysis", "sat_replay", "call_bound", "call_free", "recurrence", "eq_only")
#: ... and these: the third SAT-safety type, a diagnostic row, every SAT-safety type at once.
EXTRA_SUBSETS = (
    ("sat_partition",),
    ("sat_partition", "diagnostic"),
    ("sat_analysis", "sat_replay", "sat_partition", "recurrence", "diagnostic"),
    ("sat_analysis", "sat_replay", "sat_partition", "call_bound", "eq_only", "diagnostic"),
)


def _subsets():
    for count in range(1, len(MAIN_POOL) + 1):
        yield from itertools.combinations(MAIN_POOL, count)
    yield from EXTRA_SUBSETS


def test_the_lane_decides_what_the_c2_lane_decided(artifacts, monkeypatch):
    """Pinned with the SAT-safety declarations alone (the C2 contract AC11 reproduces); the
    loop / call-effect declarations of E4 C3 / C4 are compared with this lane in
    ``test_issue325_e4_loop_call_declarations``."""
    sat_only = sat_only_registry()
    combos = 0
    differences = []
    for subset in _subsets():
        specs = _specs(subset)
        projection = _projection(specs)
        decision = finalize_decision(FinalizationAuthority(RESULT_ID, projection))
        assert decision.outcome is Outcome.UNKNOWN
        result = lane_fixtures._Result(decision, causes=specs)
        for external_name, concrete_name in itertools.product(artifacts["external"], artifacts["concrete"]):
            external = artifacts["external"][external_name]
            concrete = artifacts["concrete"][concrete_name]
            if external is None and concrete is None:
                continue
            combos += 1
            with pytest.MonkeyPatch.context() as patch:
                patch.setattr(scope_module, "production_guard_registry", lambda: sat_only)
                new = issue_conditional_decision_with_scope(
                    unconditional_decision=decision, projection=projection,
                    artifact=external, result=result, concrete_artifact=concrete,
                )
            old, _old_projection, removed = _old_lane(decision, projection, result, external, concrete, monkeypatch)
            where = (subset, external_name, concrete_name)
            # the residual assumptions and the join are the old lane's
            assert new.receipt.assumption_set == old.receipt.assumption_set, where
            assert new.receipt.unconditional_receipt_digest == old.receipt.unconditional_receipt_digest
            # nothing but the external lane's assumption discharge leaves the projection
            sat_removed = {key for key in removed if key[1] in {
                s["cause_id"] for s in specs if s["reason_id"] in SAT_SAFETY_TYPED_REASON_IDS}}
            assert (new.receipt.lifecycle_projection_digest == old.receipt.lifecycle_projection_digest) \
                is (not sat_removed), where
            record = new.obligation_scope
            if new.receipt.conditional_outcome is not old.receipt.conditional_outcome:
                differences.append(where)
                # by design: a concrete difference without a recorded closure is blocked by every row
                assert concrete_name == "unknown", where
                assert old.receipt.conditional_outcome is Outcome.NOT_EQ, where
                assert new.receipt.conditional_outcome is Outcome.UNKNOWN, where
                assert sat_removed, where
            # the SAT-safety rows: DISJOINT for a recorded concrete closure, blocking for SMT evidence
            kinds = [item.proof_kind for item in record.evidence]
            for cause in record.causes:
                reason = next(s["reason_id"] for s in specs if s["cause_id"] == cause.cause_id)
                if reason not in SAT_SAFETY_TYPED_REASON_IDS:
                    continue
                for kind, basis in zip(kinds, cause.bases):
                    if kind == CONCRETE.value:
                        assert basis is (ScopeBasis.DISJOINT if concrete_name == "closure"
                                         else ScopeBasis.RELIES_ON_UNKNOWN_PROVENANCE), where
                    elif kind == "CONDITIONAL_SAFE_COUNTEREXAMPLE":
                        assert basis is ScopeBasis.RELIES_ON_ALL_FACTS, where
                    else:
                        assert basis is ScopeBasis.EFFECT_NOT_APPLICABLE, where
            # an EQ / NOT_EQ conflict is ERROR in both
            if external_name == "eq" and concrete is not None:
                assert new.receipt.conditional_outcome is Outcome.ERROR, where
    assert combos == (2 ** len(MAIN_POOL) - 1 + len(EXTRA_SUBSETS)) * 8
    # every difference is the documented one, and it occurs
    assert differences and all(where[2] == "unknown" for where in differences)


def test_the_external_lanes_smt_evidence_no_longer_borrows_the_concrete_removal(artifacts):
    """The old lane removed the SAT-safety rows for both evidences; the external lane's SMT
    counterexample relies on every fact, so a SAT-safety row now blocks it while the concrete
    difference is not blocked: the outcome is the same, the record says which evidence decided."""
    specs = _specs(("sat_analysis",))
    projection = _projection(specs)
    decision = finalize_decision(FinalizationAuthority(RESULT_ID, projection))
    result = lane_fixtures._Result(decision, causes=specs)
    finalization = issue_conditional_decision_with_scope(
        unconditional_decision=decision, projection=projection, artifact=artifacts["external"]["safe"],
        result=result, concrete_artifact=artifacts["concrete"]["closure"],
    )
    assert finalization.receipt.conditional_outcome is Outcome.NOT_EQ
    record = finalization.obligation_scope
    unblocked = {item.proof_kind: record.evidence_unblocked(i) for i, item in enumerate(record.evidence)}
    assert unblocked == {"CONDITIONAL_SAFE_COUNTEREXAMPLE": False, CONCRETE.value: True}
    assert record.lifecycle_projection_digest == projection.lifecycle_projection_digest
    assert record.bound_to_receipt


# ------------------------------------------------------------- the main verdict


@pytest.mark.parametrize("kinds", [(DecisiveProofKind.EQ_CLOSURE,), (DecisiveProofKind.SAFE_COUNTEREXAMPLE,),
                                   (DecisiveProofKind.EQ_CLOSURE, DecisiveProofKind.SAFE_COUNTEREXAMPLE)])
def test_the_declarations_never_reach_the_main_verdict(kinds, monkeypatch):
    """The unconditional evidence relies on every fact: every receipt is the one the empty
    registry gives, digest for digest."""
    empty = SealedGuardRegistry.build(())
    for subset in ((), *_subsets()):
        projection = _projection(_specs(subset))
        receipts = tuple(
            DecisiveProofReceipt.create(
                result_occurrence_id=RESULT_ID,
                lifecycle_projection_digest=projection.lifecycle_projection_digest,
                proof_kind=kind, proof_artifact_digest=f"artifact-{kind.value}",
            )
            for kind in kinds
        )
        declared = finalize_decision_with_scope(
            FinalizationAuthority(RESULT_ID, projection, decisive_proof_receipts=receipts)
        )
        monkeypatch.setattr(scope_module, "production_guard_registry", lambda: empty)
        undeclared = finalize_decision_with_scope(
            FinalizationAuthority(RESULT_ID, projection, decisive_proof_receipts=receipts)
        )
        monkeypatch.undo()
        assert declared.receipt == undeclared.receipt, subset
        assert not declared.obligation_scope.bound_to_receipt
