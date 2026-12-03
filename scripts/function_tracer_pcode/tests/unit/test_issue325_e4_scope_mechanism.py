# -*- coding: utf-8 -*-
"""Issue #325 (E4, C1): the mechanism a guard declaration needs, with no declaration yet.

* the one blocking rule is a pure function of plain values (`judge_scope_basis`),
  equal to the E1 rule on every combination, so a reader of a serialized result
  rebuilds a verdict with the authority's own code;
* a declaration's target mapping (`GuardTargetScope`): none maps no row
  (``TARGET_UNMAPPED``, blocks); ``PAIR_WIDE`` maps every row of the reason onto
  every fact target of the pair (the most conservative mapping);
* the boundary of the concrete producers: which fact kinds any production code
  creates a handle of, pinned, and the kinds only the SMT proofs rely on are
  created nowhere (a declaration of those kinds stays disjoint from every
  concrete closure until a producer starts creating them, and then this test
  fails and the declaration is reviewed again).
"""

from __future__ import annotations

import ast
import itertools
import json
import random
from pathlib import Path

import pytest

from scripts.function_tracer_pcode.authority.contracts import CActiveBaseRow
from scripts.function_tracer_pcode.authority.decision import obligation_scope as scope_module
from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
    BLOCKING_EFFECTS,
    PAIR_FACT_TARGETS,
    PRODUCTION_GUARD_DECLARATIONS,
    DecisionSide,
    GuardDeclaration,
    GuardTargetScope,
    Lane,
    ScopeBasis,
    SealedGuardRegistry,
    declaration_fact_targets,
    evaluate_obligation_scope,
    judge_scope_basis,
    scope_basis_blocks,
    scoped_evidence,
)
from scripts.function_tracer_pcode.core.fact_reliance import (
    CONCRETE_FACT_KINDS,
    FactHandle,
    FactKind,
    FactProvenance,
    FactRef,
    FactSide,
    FactSlot,
    FactTarget,
    RelianceBasis,
    ReliesOn,
)

PACKAGE_ROOT = Path(__file__).resolve().parents[2]
EFFECTS = ("blocks_equivalence", "blocks_disequivalence", "blocks_decision", "diagnostic_only")
LEFT_RETURN = FactTarget(FactSide.LEFT, FactSlot.RETURN)
PAIR_PROGRAM = FactTarget(FactSide.PAIR, FactSlot.PROGRAM)

#: The fact kinds only the SMT proofs rely on: no production code creates a handle of them.
SMT_ONLY_KINDS = frozenset({
    FactKind.SMT_MODEL_REALIZABILITY,
    FactKind.LOOP_SUMMARY_VALIDITY,
    FactKind.CALL_EFFECT_SUMMARY,
})

#: The fact kinds production code creates handles of (the concrete producers'
#: inventory).  A new kind here is a change to review against every declaration.
PRODUCED_KINDS = frozenset({
    FactKind.ABI_MODEL,
    FactKind.PARAMETER_STORAGE,
    FactKind.PROGRAM_CODE_MODEL,
    FactKind.PROGRAM_IMAGE,
    FactKind.RETURN_CALLER_DEMAND,
    FactKind.RETURN_LOCATION,
    FactKind.RETURN_PAYLOAD_WIDTH,
    FactKind.RETURN_VALUE_CLASS,
    FactKind.TYPE_HYPOTHESIS,
})


def _leaf(kind, target):
    return FactHandle(kind, target, provenance=FactProvenance.leaf(producer_site="test", origin="leaf"))


def _e1_rule(effect, side, basis, refs, guards, targets):
    """The E1 rule as it was spelled out before C1 (the oracle)."""
    if effect not in BLOCKING_EFFECTS[side]:
        return ScopeBasis.EFFECT_NOT_APPLICABLE
    if basis is RelianceBasis.ALL_FACTS:
        return ScopeBasis.RELIES_ON_ALL_FACTS
    if basis is RelianceBasis.UNKNOWN_PROVENANCE:
        return ScopeBasis.RELIES_ON_UNKNOWN_PROVENANCE
    if guards is None:
        return ScopeBasis.GUARDS_UNDECLARED
    if targets is None:
        return ScopeBasis.TARGET_UNMAPPED
    if any(ref.kind in guards and ref.target in targets for ref in refs):
        return ScopeBasis.INTERSECTS
    return ScopeBasis.DISJOINT


# ------------------------------------------------------------- the pure rule


def test_judge_scope_basis_is_the_e1_rule_on_every_combination():
    ref_sets = (
        (),
        (FactRef(FactKind.RETURN_LOCATION, LEFT_RETURN),),
        (FactRef(FactKind.SMT_MODEL_REALIZABILITY, PAIR_PROGRAM),),
        (FactRef(FactKind.RETURN_LOCATION, LEFT_RETURN), FactRef(FactKind.LOOP_SUMMARY_VALIDITY, LEFT_RETURN)),
    )
    guard_sets = (frozenset({FactKind.SMT_MODEL_REALIZABILITY}), frozenset({FactKind.RETURN_LOCATION}))
    declarations = [("undeclared", None, None)]
    for guards in guard_sets:
        declarations.append(("unmapped", guards, None))
        declarations.append(("pair_wide", guards, GuardTargetScope.PAIR_WIDE))
    checked = 0
    for effect, side, basis, refs, (name, guards, scope) in itertools.product(
        EFFECTS, DecisionSide, RelianceBasis, ref_sets, declarations,
    ):
        registry = SealedGuardRegistry.build(
            () if guards is None else (GuardDeclaration("reason_a", guards, basis="test", target_scope=scope),)
        )
        targets = None if scope is None else PAIR_FACT_TARGETS
        expected = _e1_rule(effect, side, basis, refs, guards, targets)
        actual = judge_scope_basis(
            decision_effect=effect, reason_id="reason_a", side=side,
            reliance_basis=basis, refs=refs, registry=registry,
        )
        assert actual is expected, (effect, side, basis, refs, name)
        assert scope_basis_blocks(actual) is (actual not in (ScopeBasis.EFFECT_NOT_APPLICABLE, ScopeBasis.DISJOINT))
        checked += 1
    assert checked == len(EFFECTS) * 2 * 3 * len(ref_sets) * len(declarations)


def test_pair_wide_maps_every_fact_target_of_the_pair():
    assert PAIR_FACT_TARGETS == frozenset(FactTarget(side, slot) for side in FactSide for slot in FactSlot)
    assert len(PAIR_FACT_TARGETS) == len(FactSide) * len(FactSlot) == 12
    declared = GuardDeclaration("r", frozenset({FactKind.ABI_MODEL}), basis="t", target_scope=GuardTargetScope.PAIR_WIDE)
    assert declaration_fact_targets(declared) == PAIR_FACT_TARGETS
    unmapped = GuardDeclaration("r", frozenset({FactKind.ABI_MODEL}), basis="t")
    assert declaration_fact_targets(unmapped) is None


@pytest.mark.parametrize("target", sorted(PAIR_FACT_TARGETS))
def test_a_pair_wide_declaration_intersects_its_kind_on_any_target(target):
    registry = SealedGuardRegistry.build((GuardDeclaration(
        "reason_a", frozenset({FactKind.TYPE_HYPOTHESIS}), basis="t", target_scope=GuardTargetScope.PAIR_WIDE,
    ),))
    kwargs = dict(decision_effect="blocks_disequivalence", reason_id="reason_a",
                  side=DecisionSide.DISEQUIVALENCE, reliance_basis=RelianceBasis.CLOSURE, registry=registry)
    assert judge_scope_basis(refs=(FactRef(FactKind.TYPE_HYPOTHESIS, target),), **kwargs) is ScopeBasis.INTERSECTS
    assert judge_scope_basis(refs=(FactRef(FactKind.ABI_MODEL, target),), **kwargs) is ScopeBasis.DISJOINT


def test_a_pair_wide_declaration_never_spares_an_evidence_that_relies_on_every_fact():
    registry = SealedGuardRegistry.build((GuardDeclaration(
        "reason_a", frozenset({FactKind.SMT_MODEL_REALIZABILITY}), basis="t", target_scope=GuardTargetScope.PAIR_WIDE,
    ),))
    rows = [CActiveBaseRow("r", "occ", "cause", "reason_a", "d", "blocks_disequivalence", "t")]
    for evidence in (
        scoped_evidence("SAFE_COUNTEREXAMPLE", "smt"),
        scoped_evidence("CONDITIONAL_SAFE_COUNTEREXAMPLE", "smt"),
        scoped_evidence("CONDITIONAL_CONCRETE_COUNTEREXAMPLE", "concrete"),   # no reliance supplied
        scoped_evidence("CONDITIONAL_CONCRETE_COUNTEREXAMPLE", "concrete", relies_on=ReliesOn.closure_of([
            FactHandle(FactKind.RETURN_LOCATION, LEFT_RETURN,
                       provenance=FactProvenance.unrecorded(producer_site="t", reason="phase not recorded")),
        ])),
    ):
        record = evaluate_obligation_scope(
            lane=Lane.CONDITIONAL, result_occurrence_id="r", lifecycle_projection_digest="p",
            rows=rows, evidence=[evidence], registry=registry,
        )
        assert record.causes[0].bases[0] in (ScopeBasis.RELIES_ON_ALL_FACTS, ScopeBasis.RELIES_ON_UNKNOWN_PROVENANCE)
        assert not record.side_decisive(DecisionSide.DISEQUIVALENCE)


def test_a_declaration_names_an_exact_target_scope_and_the_registry_digest_binds_it():
    with pytest.raises(TypeError):
        GuardDeclaration("r", frozenset({FactKind.ABI_MODEL}), basis="t", target_scope="PAIR_WIDE")
    with pytest.raises(ValueError):
        GuardDeclaration("r", frozenset({FactKind.UNKNOWN_PROVENANCE}), basis="t", target_scope=GuardTargetScope.PAIR_WIDE)
    unmapped = SealedGuardRegistry.build((GuardDeclaration("r", frozenset({FactKind.ABI_MODEL}), basis="t"),))
    wide = SealedGuardRegistry.build((GuardDeclaration(
        "r", frozenset({FactKind.ABI_MODEL}), basis="t", target_scope=GuardTargetScope.PAIR_WIDE,
    ),))
    assert unmapped.digest != wide.digest
    assert wide.to_json()["declarations"][0]["target_scope"] == "PAIR_WIDE"
    assert unmapped.to_json()["declarations"][0]["target_scope"] is None
    assert wide.declaration_for("r").target_scope is GuardTargetScope.PAIR_WIDE
    assert wide.declaration_for("other") is None


def test_the_empty_registry_keeps_its_e1_digest():
    # C1 adds the mechanism only: with no declaration every record keeps its digest
    from scripts.function_tracer_pcode.authority.contracts import authority_digest
    from scripts.function_tracer_pcode.authority.decision.obligation_scope import OBLIGATION_SCOPE_SCHEMA

    assert SealedGuardRegistry.build(()).digest == authority_digest(
        {"schema": OBLIGATION_SCOPE_SCHEMA, "declarations": []}
    )


def test_a_serialized_record_rebuilds_with_the_same_rule():
    """What ``reporting.concrete_evaluation`` does: the record's bases, rebuilt from the
    serialized rows and reliance with `judge_scope_basis`, are the authority's."""
    rng = random.Random(325)
    kinds = sorted(CONCRETE_FACT_KINDS, key=lambda kind: kind.value)
    targets = sorted(PAIR_FACT_TARGETS)
    for trial in range(200):
        declarations = []
        for index in range(3):
            if rng.random() < 0.7:
                declarations.append(GuardDeclaration(
                    f"reason_{index}", frozenset(rng.sample(kinds, rng.randint(1, 3))), basis="t",
                    target_scope=rng.choice((None, GuardTargetScope.PAIR_WIDE)),
                ))
        registry = SealedGuardRegistry.build(declarations)
        rows = [
            CActiveBaseRow("r", f"occ-{i}", f"cause-{i}", f"reason_{rng.randint(0, 4)}", "d", rng.choice(EFFECTS), "t")
            for i in range(rng.randint(0, 6))
        ]
        handles = [_leaf(rng.choice(kinds), rng.choice(targets)) for _ in range(rng.randint(1, 5))]
        reliance = ReliesOn.closure_of(handles)
        record = evaluate_obligation_scope(
            lane=Lane.CONDITIONAL, result_occurrence_id="r", lifecycle_projection_digest="p",
            rows=rows, evidence=[scoped_evidence("CONDITIONAL_CONCRETE_COUNTEREXAMPLE", "e", relies_on=reliance)],
            registry=registry,
        )
        payload = json.loads(json.dumps(record.to_json()))
        reliance_json = json.loads(json.dumps(reliance.to_json()))
        refs = [
            FactRef(FactKind(kind), FactTarget(FactSide(side), FactSlot(slot)))
            for kind, side, slot in reliance_json["refs"]
        ]
        by_cause = {row.cause_id: row for row in rows}
        for cause in payload["causes"]:
            row = by_cause[cause["cause_id"]]
            rebuilt = judge_scope_basis(
                decision_effect=row.decision_effect, reason_id=row.reason_id, side=DecisionSide.DISEQUIVALENCE,
                reliance_basis=RelianceBasis(reliance_json["basis"]), refs=refs, registry=registry,
            )
            assert rebuilt.value == cause["bases"][0], trial


# ------------------------------------------------------------- the boundary


def _production_sources():
    for path in sorted(PACKAGE_ROOT.rglob("*.py")):
        relative = path.relative_to(PACKAGE_ROOT)
        if relative.parts[0] == "tests":
            continue
        yield relative.as_posix(), path.read_text(encoding="utf-8")


def _calls_of(tree, name):
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            func = node.func
            called = func.id if isinstance(func, ast.Name) else func.attr if isinstance(func, ast.Attribute) else None
            if called == name:
                yield node


def test_every_fact_handle_names_a_literal_kind_and_the_inventory_is_pinned():
    produced = {}
    for relative, source in _production_sources():
        for call in _calls_of(ast.parse(source), "FactHandle"):
            assert call.args, f"{relative}:{call.lineno}: FactHandle without a positional kind"
            kind = call.args[0]
            assert (
                isinstance(kind, ast.Attribute) and isinstance(kind.value, ast.Name) and kind.value.id == "FactKind"
            ), f"{relative}:{call.lineno}: a FactHandle's kind must be a literal FactKind member"
            produced.setdefault(FactKind[kind.attr], []).append(f"{relative}:{call.lineno}")
    assert frozenset(produced) == PRODUCED_KINDS, produced
    # the concrete producers' facts are made in one module (the analysis boundary)
    assert {site.split(":")[0] for sites in produced.values() for site in sites} == {"checker/concrete_replay.py"}


def test_no_production_code_creates_a_fact_only_the_smt_proofs_rely_on():
    assert not (PRODUCED_KINDS & SMT_ONLY_KINDS)
    # nor a raw reference to one (a closure holds only references its handles made)
    for relative, source in _production_sources():
        if relative in ("core/fact_reliance.py",):
            continue
        for call in _calls_of(ast.parse(source), "FactRef"):
            assert relative == "reporting/concrete_evaluation.py", (
                f"{relative}:{call.lineno}: only the fact handle (and the report reading a record) builds a FactRef"
            )


def test_every_production_declaration_is_disjoint_from_what_the_concrete_producers_create():
    for declaration in PRODUCTION_GUARD_DECLARATIONS:
        assert declaration.guards <= SMT_ONLY_KINDS, declaration.reason_id
        assert not (declaration.guards & PRODUCED_KINDS), declaration.reason_id
        assert declaration.target_scope is GuardTargetScope.PAIR_WIDE, declaration.reason_id
