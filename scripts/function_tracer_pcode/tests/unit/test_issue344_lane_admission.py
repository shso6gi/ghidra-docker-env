"""Issue #344 (E5 PR-A): lane admission of E4's guard declarations.

* every production declaration is admitted for the conditional lane only (main 0);
  the conditional lane's scope judgment is E4's, the main lane's blocks;
* the corrected ``basis`` text states what the runs actually refuse.
"""

from __future__ import annotations

import pytest

from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
    PRODUCTION_GUARD_DECLARATIONS,
    DecisionSide,
    GuardDeclaration,
    GuardTargetScope,
    Lane,
    ScopeBasis,
    SealedGuardRegistry,
    judge_scope_basis,
    judge_scope_basis_for_lane,
    production_guard_registry,
)
from scripts.function_tracer_pcode.core.fact_reliance import FactKind, FactRef, FactSide, FactSlot, FactTarget, RelianceBasis


def test_production_declarations_are_admitted_for_the_conditional_lane_only():
    assert PRODUCTION_GUARD_DECLARATIONS
    for declaration in PRODUCTION_GUARD_DECLARATIONS:
        assert declaration.admitted_lanes == frozenset({Lane.CONDITIONAL})
        assert not declaration.admits(Lane.UNCONDITIONAL)
        assert declaration.to_json()["admitted_lanes"] == ["CONDITIONAL"]


def test_basis_text_states_the_runs_refuse_only_a_dropped_argument_register():
    for declaration in PRODUCTION_GUARD_DECLARATIONS:
        assert "re-check" not in declaration.basis
    texts = {declaration.basis for declaration in PRODUCTION_GUARD_DECLARATIONS}
    loop_call = [text for text in texts if "SMT_MODEL_REALIZABILITY" not in text and "SAT-safety" not in text]
    for text in loop_call:
        assert "refuse only an argument register left out" in text
        assert "not detected" in text


def test_admitted_lanes_must_be_exact_lanes():
    with pytest.raises(TypeError):
        GuardDeclaration("r", frozenset({FactKind.ABI_MODEL}), basis="b", admitted_lanes=frozenset({"CONDITIONAL"}))
    with pytest.raises(TypeError):
        GuardDeclaration("r", frozenset({FactKind.ABI_MODEL}), basis="b", admitted_lanes=frozenset())


def _judge(lane, registry, effect="blocks_decision", basis=RelianceBasis.CLOSURE):
    target = FactTarget(FactSide.LEFT, FactSlot.FUNCTION)
    return judge_scope_basis_for_lane(
        lane=lane, decision_effect=effect, reason_id="r", side=DecisionSide.DISEQUIVALENCE,
        reliance_basis=basis, refs=(FactRef(FactKind.ABI_MODEL, target),), registry=registry,
    )


def test_lane_judgment_blocks_main_and_keeps_the_conditional_rule():
    registry = SealedGuardRegistry.build((GuardDeclaration(
        "r", frozenset({FactKind.LOOP_SUMMARY_VALIDITY}), basis="b", target_scope=GuardTargetScope.PAIR_WIDE,
    ),))
    assert _judge(Lane.CONDITIONAL, registry) is ScopeBasis.DISJOINT
    assert _judge(Lane.UNCONDITIONAL, registry) is ScopeBasis.DECLARATION_NOT_ADMITTED_FOR_LANE
    # bases that do not depend on a declaration are the lane-free rule's
    assert _judge(Lane.UNCONDITIONAL, registry, effect="blocks_equivalence") is ScopeBasis.EFFECT_NOT_APPLICABLE
    assert _judge(Lane.UNCONDITIONAL, registry, basis=RelianceBasis.ALL_FACTS) is ScopeBasis.RELIES_ON_ALL_FACTS
    admitted = SealedGuardRegistry.build((GuardDeclaration(
        "r", frozenset({FactKind.LOOP_SUMMARY_VALIDITY}), basis="b", target_scope=GuardTargetScope.PAIR_WIDE,
        admitted_lanes=frozenset({Lane.CONDITIONAL, Lane.UNCONDITIONAL}),
    ),))
    assert _judge(Lane.UNCONDITIONAL, admitted) is ScopeBasis.DISJOINT
    with pytest.raises(TypeError):
        _judge("CONDITIONAL", registry)
    # the lane-free rule (E1/E4) is unchanged
    target = FactTarget(FactSide.LEFT, FactSlot.FUNCTION)
    assert judge_scope_basis(
        decision_effect="blocks_decision", reason_id="r", side=DecisionSide.DISEQUIVALENCE,
        reliance_basis=RelianceBasis.CLOSURE, refs=(FactRef(FactKind.ABI_MODEL, target),), registry=registry,
    ) is ScopeBasis.DISJOINT


def test_production_registry_digest_names_the_lanes():
    registry = production_guard_registry()
    payload = registry.to_json()
    assert all(item["admitted_lanes"] == ["CONDITIONAL"] for item in payload["declarations"])


