# -*- coding: utf-8 -*-
"""Issue #325 (E4 PR-B, C3 / C4): the loop and call-effect guard declarations.

C2 (AC11) declared the three SAT-safety reasons.  C3 declares two loop reasons
(``LOOP_SUMMARY_VALIDITY``) and C4 one call-effect reason (``CALL_EFFECT_SUMMARY``),
each ``PAIR_WIDE``.  A reason is declared only when its independence argument
is complete (the plan v1 §4.1 and the v1.1 addendum §3): the fact it
guarantees, the concrete producers create no handle of it (the boundary test
in ``test_issue325_e4_scope_mechanism``), a natural representative pair whose
SMT witness ran to equal registers while the row was the only non-SAT-safety
one, and a metamorphic replay (``test_issue325_e4_loop_call_metamorphic``).

What these tests pin:

* the declaration table, and the reasons of the same domains left undeclared
  (each with why);
* the lane against the SAT-safety-only registry (the C2 contract AC11 pins):
  on every subset of a pool of rows times every evidence combination, the only
  difference is UNKNOWN -> NOT_EQ, exactly when a concrete difference with a
  recorded closure is blocked by nothing but declared rows; the residual
  assumptions, the join and the lane's projection never change; a declared row
  is ``DISJOINT`` for the recorded closure, blocks an unknown provenance and
  the SMT evidence (which relies on every fact), and an undeclared row blocks
  everything.
"""

from __future__ import annotations

import itertools

import pytest

from scripts.function_tracer_pcode.authority.contracts import Outcome
from scripts.function_tracer_pcode.authority.decision import obligation_scope as scope_module
from scripts.function_tracer_pcode.authority.decision.conditional_lane import (
    issue_conditional_decision_with_scope,
)
from scripts.function_tracer_pcode.authority.decision.decision import FinalizationAuthority, finalize_decision
from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
    PRODUCTION_GUARD_DECLARATIONS,
    GuardTargetScope,
    ScopeBasis,
    production_guard_registry,
    production_reason_ids,
)
from scripts.function_tracer_pcode.authority.domains.call_effect import CALL_EFFECT_REASON_REGISTRY
from scripts.function_tracer_pcode.authority.domains.loop_recurrence import LOOP_REASON_REGISTRY
from scripts.function_tracer_pcode.core.fact_reliance import FactKind
from scripts.function_tracer_pcode.proof.sat_safety_resolution import SAT_SAFETY_TYPED_REASON_IDS
from scripts.function_tracer_pcode.tests.unit import test_issue20_prb3_conditional_lane as lane_fixtures
from scripts.function_tracer_pcode.tests.unit import test_issue325_e4_sat_safety_migration as migration
from scripts.function_tracer_pcode.tests.unit.test_issue325_e4_sat_safety_migration import artifacts  # noqa: F401  (fixture)

#: The loop / call-effect declarations (reason -> guarded kind), one domain per commit.
DECLARED = {
    "recurrence_proposal_validation_unproven": FactKind.LOOP_SUMMARY_VALIDITY,
    "loop_exact_summary_relation_unproven": FactKind.LOOP_SUMMARY_VALIDITY,
    "pure_call_semantics_unproven": FactKind.CALL_EFFECT_SUMMARY,
}

#: Reasons of the same domains with a row in the verification runs that stay
#: undeclared (guard every fact), and why.
UNDECLARED = {
    "loop_summary_structure_correspondence_unproven": (
        "no value-match: none of its SMT witnesses ran to equal registers (8 confirmed pairs, REVE loop5)"
    ),
    "summary_return_partition_totality_unproven": (
        "no value-match on a pair where it is the only non-SAT-safety row (always with recurrence rows)"
    ),
    "callsite_correspondence_unproven": (
        "no value-match: no SMT witness of a pair carrying it ran to equal registers"
    ),
}

#: (name, reason, decision_effect): the rows the matrix draws from.
POOL = (
    ("sat", "counterexample_analysis_safety_unproven", "blocks_disequivalence"),
    ("recurrence", "recurrence_proposal_validation_unproven", "blocks_decision"),
    ("loop_exact", "loop_exact_summary_relation_unproven", "blocks_decision"),
    ("loop_structure", "loop_summary_structure_correspondence_unproven", "blocks_decision"),
    ("pure_call", "pure_call_semantics_unproven", "blocks_decision"),
    ("callsite", "callsite_correspondence_unproven", "blocks_decision"),
    ("eq_only", "outcome_path_region_completeness_unproven", "blocks_equivalence"),
)
BLOCKING = ("blocks_disequivalence", "blocks_decision")


# ------------------------------------------------------------- the table


def test_the_declaration_table():
    by_reason = {item.reason_id: item for item in PRODUCTION_GUARD_DECLARATIONS}
    non_sat = {reason: item for reason, item in by_reason.items() if reason not in SAT_SAFETY_TYPED_REASON_IDS}
    assert {reason: next(iter(item.guards)) for reason, item in non_sat.items()} == DECLARED
    for item in non_sat.values():
        assert len(item.guards) == 1
        assert item.target_scope is GuardTargetScope.PAIR_WIDE
        assert "Metamorphic" in item.basis and "Representative pair" in item.basis
    registry = production_guard_registry()
    for reason, kind in DECLARED.items():
        assert registry.guards_for(reason) == frozenset({kind})
    assert set(DECLARED) <= production_reason_ids()


def test_the_call_effect_declaration_names_its_evidence():
    basis = {item.reason_id: item for item in PRODUCTION_GUARD_DECLARATIONS}["pure_call_semantics_unproven"].basis
    assert "factorial_factorial_N_B11_O_B9" in basis and "test_issue325_e4_loop_call_metamorphic" in basis
    assert "LEFT_PROGRAM_CODE" in basis and "PARAMETER_STORAGE" in basis


def test_the_loop_declarations_name_their_evidence():
    by_reason = {item.reason_id: item for item in PRODUCTION_GUARD_DECLARATIONS}
    for reason in ("recurrence_proposal_validation_unproven", "loop_exact_summary_relation_unproven"):
        basis = by_reason[reason].basis
        assert "loopmult10_foo_N_B1_O_B1" in basis and "loop5_f_N_B1_O_B1" in basis
        assert "test_issue325_e4_loop_call_metamorphic" in basis


@pytest.mark.parametrize("reason", sorted(UNDECLARED))
def test_a_reason_without_a_complete_argument_stays_undeclared(reason):
    registry = production_guard_registry()
    assert registry.guards_for(reason) is None, UNDECLARED[reason]
    assert reason in production_reason_ids()


def test_the_declared_reasons_belong_to_their_domains():
    loop = {definition.reason_id for definition in LOOP_REASON_REGISTRY.snapshot()}
    call = {definition.reason_id for definition in CALL_EFFECT_REASON_REGISTRY.snapshot()}
    for reason, kind in DECLARED.items():
        assert reason in (loop if kind is FactKind.LOOP_SUMMARY_VALIDITY else call), reason
    effects = {
        definition.reason_id: definition.decision_effect
        for registry in (LOOP_REASON_REGISTRY, CALL_EFFECT_REASON_REGISTRY)
        for definition in registry.snapshot()
    }
    for reason in DECLARED:
        # these rows also block EQ: the EQ evidence relies on every fact, so they still do
        assert effects[reason] == "blocks_decision", reason


# ------------------------------------------------------------- the lane


def _specs(names):
    specs = []
    for index, name in enumerate(names):
        _name, reason, effect = next(item for item in POOL if item[0] == name)
        spec = lane_fixtures._cause(reason, index=index, left=None, right=None, prerequisite=False)
        spec["effect"] = effect
        specs.append(spec)
    return specs


def _subsets():
    for count in range(1, len(POOL) + 1):
        yield from itertools.combinations([name for name, _r, _e in POOL], count)


def _lane(registry, decision, projection, result, external, concrete):
    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(scope_module, "production_guard_registry", lambda: registry)
        return issue_conditional_decision_with_scope(
            unconditional_decision=decision, projection=projection,
            artifact=external, result=result, concrete_artifact=concrete,
        )


def test_the_declarations_only_unblock_a_recorded_concrete_closure(artifacts):  # noqa: F811
    sat_only = migration.sat_only_registry()
    production = production_guard_registry()
    declared = set(production.declared_reason_ids())
    combos = transitions = 0
    for subset in _subsets():
        specs = _specs(subset)
        projection = migration._projection(specs)
        decision = finalize_decision(FinalizationAuthority(RESULT_ID, projection))
        if decision.outcome is not Outcome.UNKNOWN:
            continue
        result = lane_fixtures._Result(decision, causes=specs)
        blocking = {spec["reason_id"] for spec in specs if spec["effect"] in BLOCKING}
        for external_name, concrete_name in itertools.product(artifacts["external"], artifacts["concrete"]):
            external = artifacts["external"][external_name]
            concrete = artifacts["concrete"][concrete_name]
            if external is None and concrete is None:
                continue
            combos += 1
            where = (subset, external_name, concrete_name)
            new = _lane(production, decision, projection, result, external, concrete)
            old = _lane(sat_only, decision, projection, result, external, concrete)
            assert new.receipt.assumption_set == old.receipt.assumption_set, where
            assert new.receipt.unconditional_receipt_digest == old.receipt.unconditional_receipt_digest, where
            assert new.receipt.lifecycle_projection_digest == old.receipt.lifecycle_projection_digest, where
            unblocked_now = concrete_name == "closure" and blocking <= declared
            unblocked_before = concrete_name == "closure" and blocking <= set(SAT_SAFETY_TYPED_REASON_IDS)
            if new.receipt.conditional_outcome is not old.receipt.conditional_outcome:
                transitions += 1
                assert unblocked_now and not unblocked_before, where
                assert old.receipt.conditional_outcome is Outcome.UNKNOWN, where
                assert new.receipt.conditional_outcome is Outcome.NOT_EQ, where
            elif unblocked_now and not unblocked_before and external_name != "eq":
                pytest.fail(f"a concrete closure blocked only by declared rows stayed blocked: {where}")
            record = new.obligation_scope
            kinds = [item.proof_kind for item in record.evidence]
            for cause in record.causes:
                reason = next(spec["reason_id"] for spec in specs if spec["cause_id"] == cause.cause_id)
                effect = next(spec["effect"] for spec in specs if spec["cause_id"] == cause.cause_id)
                for kind, basis in zip(kinds, cause.bases):
                    if kind == migration.CONCRETE.value:
                        side_applies = effect in BLOCKING
                        if not side_applies:
                            assert basis is ScopeBasis.EFFECT_NOT_APPLICABLE, where
                        elif concrete_name == "unknown":
                            assert basis is ScopeBasis.RELIES_ON_UNKNOWN_PROVENANCE, where
                        elif reason in declared:
                            assert basis is ScopeBasis.DISJOINT, where
                        else:
                            assert basis is ScopeBasis.GUARDS_UNDECLARED, where
                    elif kind == "CONDITIONAL_SAFE_COUNTEREXAMPLE" and effect in BLOCKING:
                        assert basis is ScopeBasis.RELIES_ON_ALL_FACTS, where
    assert combos and transitions


RESULT_ID = lane_fixtures.RESULT_ID
