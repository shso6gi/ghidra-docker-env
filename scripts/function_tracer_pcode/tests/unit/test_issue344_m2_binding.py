"""Issue #344 (E5 PR-A): the M2 record of an SMT counterexample.

* the builder's typed entries render exactly the lines it always emitted;
* a constraint set binds to one executed query only when every emitted
  assertion line is a line of that query (else ``UNBOUND``, claims nothing);
* per research U_RUN row, M2 says at most "some forms constrained": no row is
  ever closed, so no SMT counterexample reaches V1 (user decision 2026-12-05);
* the formula builder carries the set it emitted into the base context and the
  builder result, and the SAT-query ledger of the session keeps one record per
  formula digest.
"""

from __future__ import annotations

from types import SimpleNamespace

import pytest

from scripts.function_tracer_pcode.concrete.ub_monitor import UbClass, UbKind, row
from scripts.function_tracer_pcode.proof.ub.binding import (
    BUILDER_KIND_ROWS,
    BindingState,
    KindState,
    RowState,
    U_RUN_ROWS,
    UbConstraintSet,
    bind_ub_constraint_set,
)
from scripts.function_tracer_pcode.proof.ub.constraints import (
    UB_CONSTRAINT_KINDS,
    UbConstraintBuilder,
    UbConstraintEntry,
)


def _entry(kind: str, operand: str = "p_1") -> UbConstraintEntry:
    return UbConstraintEntry(kind, f"; Exclude UB: {kind} {operand}", f"(assert (not (= {operand} (_ bv2147483648 32))))")


def _formula(*lines: str) -> str:
    return "\n".join(["(set-logic QF_BV)", *lines, "(check-sat)"])


def test_u_run_rows_are_the_monitor_tables_u_run_rows():
    assert U_RUN_ROWS == tuple(kind for kind in UbKind if row(kind).ub_class is UbClass.U_RUN)
    assert set(BUILDER_KIND_ROWS) == set(UB_CONSTRAINT_KINDS)
    for rows in BUILDER_KIND_ROWS.values():
        assert set(rows) <= set(U_RUN_ROWS)


def test_unknown_constraint_kind_is_refused():
    with pytest.raises(ValueError):
        UbConstraintEntry("signed_add_overflow", "; x", "(assert true)")
    with pytest.raises(ValueError):
        UbConstraintSet.build(requested={"signed_add_overflow"}, left=(), right=())


def test_entry_of_unrequested_kind_is_refused():
    with pytest.raises(ValueError):
        UbConstraintSet.build(requested={"shift_count"}, left=(_entry("negate_min"),), right=())


def test_bound_record_counts_kinds_per_side_and_never_closes_a_row():
    left = (_entry("negate_min", "a"), _entry("negate_min", "b"))
    right = (_entry("shift_count", "c"),)
    constraint_set = UbConstraintSet.build(requested=UB_CONSTRAINT_KINDS, left=left, right=right)
    text = _formula(*(e.comment for e in left + right), *(e.assertion for e in left + right))
    binding = bind_ub_constraint_set(constraint_set, formula_text=text, formula_digest="f" * 64)
    assert binding.state is BindingState.BOUND
    assert binding.kind_counts["LEFT"]["negate_min"] == 2
    assert binding.kinds["LEFT"]["shift_count"] == KindState.RECOGNIZED_NONE.value
    assert binding.kinds["RIGHT"]["shift_count"] == KindState.CONSTRAINED_RECOGNIZED_FORMS.value
    assert binding.rows[UbKind.SIGNED_OVERFLOW.value] == RowState.FORMS_CONSTRAINED.value
    assert binding.rows[UbKind.SHIFT_COUNT.value] == RowState.FORMS_CONSTRAINED.value
    assert binding.rows[UbKind.INTEGER_DIVISION.value] == RowState.NOT_SUPPORTED.value
    # no state of the vocabulary says "closed": M2 never closes a row here
    assert set(RowState) == {RowState.NOT_SUPPORTED, RowState.FORMS_NOT_RECOGNIZED, RowState.FORMS_CONSTRAINED}
    assert binding.to_json()["formula_digest"] == "f" * 64


def test_no_recognized_form_is_not_absence():
    constraint_set = UbConstraintSet.build(requested=UB_CONSTRAINT_KINDS, left=(), right=())
    binding = bind_ub_constraint_set(constraint_set, formula_text=_formula(), formula_digest="d" * 64)
    assert binding.state is BindingState.BOUND
    assert binding.rows[UbKind.SIGNED_OVERFLOW.value] == RowState.FORMS_NOT_RECOGNIZED.value
    assert binding.rows[UbKind.INTEGER_DIVISION.value] == RowState.NOT_SUPPORTED.value


def test_not_requested_set_supports_nothing():
    binding = bind_ub_constraint_set(UbConstraintSet.not_requested(), formula_text=_formula(), formula_digest="d" * 64)
    assert binding.state is BindingState.BOUND
    assert set(binding.rows.values()) == {RowState.NOT_SUPPORTED.value}
    assert set(binding.kinds["LEFT"].values()) == {KindState.NOT_REQUESTED.value}


def test_set_not_in_the_query_is_unbound():
    entry = _entry("negate_min")
    constraint_set = UbConstraintSet.build(requested=UB_CONSTRAINT_KINDS, left=(entry,), right=())
    binding = bind_ub_constraint_set(constraint_set, formula_text=_formula(entry.comment), formula_digest="e" * 64)
    assert binding.state is BindingState.UNBOUND
    assert binding.detail.startswith("constraint_lines_not_in_query")
    assert binding.kinds == {}
    assert set(binding.rows.values()) == {RowState.NOT_SUPPORTED.value}


def test_missing_set_or_text_is_unbound():
    assert bind_ub_constraint_set(None, formula_text=_formula(), formula_digest="e" * 64).state is BindingState.UNBOUND
    empty = UbConstraintSet.not_requested()
    assert bind_ub_constraint_set(empty, formula_text="", formula_digest="e" * 64).state is BindingState.UNBOUND
    with pytest.raises(TypeError):
        bind_ub_constraint_set(empty, formula_text=_formula(), formula_digest="")


def test_builder_lines_are_the_entries_lines(monkeypatch):
    builder = UbConstraintBuilder()
    entries = {
        "negate_min": ["; n", "(assert (not (= a (_ bv2147483648 32))))"],
        "shift_count": ["; s", "(assert (bvult b (_ bv32 32)))"],
        "signed_left_shift_overflow": [],
    }
    monkeypatch.setattr(builder, "_build_negate_min_constraints", lambda *a, **k: entries["negate_min"])
    monkeypatch.setattr(builder, "_build_shift_count_constraints", lambda *a, **k: entries["shift_count"])
    monkeypatch.setattr(builder, "_build_signed_left_shift_constraints", lambda *a, **k: entries["signed_left_shift_overflow"])
    typed = builder.build_constraint_entries(None, [])
    assert [e.kind for e in typed] == ["negate_min", "shift_count"]
    assert builder.build_constraints(None, []) == entries["negate_min"] + entries["shift_count"]
    assert builder.build_constraints(None, [], {"shift_count"}) == entries["shift_count"]


def test_builder_refuses_an_unpaired_line(monkeypatch):
    builder = UbConstraintBuilder()
    monkeypatch.setattr(builder, "_build_negate_min_constraints", lambda *a, **k: ["; only a comment"])
    with pytest.raises(ValueError):
        builder.build_constraint_entries(None, [], {"negate_min"})


def test_session_ledger_keeps_one_record_per_formula_and_respects_the_cap(monkeypatch):
    from scripts.function_tracer_pcode.authority.lifecycle import production_signals as signals

    session = SimpleNamespace(domain_signal_state={})
    entry = _entry("negate_min")
    constraint_set = UbConstraintSet.build(requested=UB_CONSTRAINT_KINDS, left=(entry,), right=())
    text = _formula(entry.comment, entry.assertion)
    signals.record_smt_ub_constraint_binding(constraint_set, formula_text=text, formula_digest="a" * 64, session=session)
    first = signals.smt_ub_constraint_binding("a" * 64, session)
    assert first.state is BindingState.BOUND
    # the same digest again keeps the first record
    signals.record_smt_ub_constraint_binding(None, formula_text=text, formula_digest="a" * 64, session=session)
    assert signals.smt_ub_constraint_binding("a" * 64, session) is first
    # a failure to bind is recorded as UNBOUND, never raised into the proof path
    signals.record_smt_ub_constraint_binding("not a set", formula_text=text, formula_digest="b" * 64, session=session)
    assert signals.smt_ub_constraint_binding("b" * 64, session).state is BindingState.UNBOUND
    monkeypatch.setattr(signals, "MAX_SMT_UB_CONSTRAINT_BINDINGS", 2)
    signals.record_smt_ub_constraint_binding(constraint_set, formula_text=text, formula_digest="c" * 64, session=session)
    assert signals.smt_ub_constraint_binding("c" * 64, session) is None
    # no active session: nothing is recorded, nothing raised
    signals.record_smt_ub_constraint_binding(constraint_set, formula_text=text, formula_digest="d" * 64)
    assert signals.smt_ub_constraint_binding("d" * 64, session) is None


def test_conditional_artifact_keeps_the_m2_record_outside_its_digest():
    from scripts.function_tracer_pcode.proof.conditional_lane import ConditionalProofArtifact

    payload_keys = set(ConditionalProofArtifact.artifact_payload.__code__.co_names)
    assert "ub_constraint_binding" not in payload_keys


def _builder_analysis(name, value, *conditions):
    from scripts.function_tracer_pcode.core import Condition, ReturnInfo
    from scripts.function_tracer_pcode.tests.conftest import create_mock_analysis

    return create_mock_analysis(
        name,
        return_type="int",
        parameters=[{"name": "param_1", "index": 0, "size": 4, "data_type": "int", "is_signed": True}],
        returns=[ReturnInfo(address="0x1000", conditions=[Condition(c, False) for c in conditions], value=value)],
    )


def test_formula_builder_carries_the_set_it_put_into_the_header():
    from scripts.function_tracer_pcode.core import Expression, ExpressionType
    from scripts.function_tracer_pcode.proof.formula.builder import FormulaBuilder
    from scripts.function_tracer_pcode.proof.formula.input_correspondence import build_input_correspondence_set

    param = Expression(ExpressionType.PARAMETER, name="param_1", value=0, size=4)
    negated = Expression(ExpressionType.UNARY_OP, operator="INT_2COMP", operands=[param], size=4)
    zero = Expression(ExpressionType.CONSTANT, value=0, size=4)
    guard = Expression(ExpressionType.BINARY_OP, operator="INT_SLESS", operands=[negated, zero], size=1)
    left = _builder_analysis("f", zero, guard)
    right = _builder_analysis("g", zero)
    relation = build_input_correspondence_set(left, right)
    ctx = FormulaBuilder(debug=False).build_base_context(left, right, input_correspondence=relation)
    constraint_set = ctx["ub_constraint_set"]
    assert type(constraint_set) is UbConstraintSet
    assert constraint_set.requested == frozenset(UB_CONSTRAINT_KINDS)
    header = set(ctx["header_lines"])
    assert all(entry.assertion in header for _side, entry in constraint_set.entries)
    binding = bind_ub_constraint_set(constraint_set, formula_text="\n".join(ctx["header_lines"]), formula_digest="0" * 64)
    assert binding.state is BindingState.BOUND
    off = FormulaBuilder(debug=False, exclude_ub=False).build_base_context(left, right, input_correspondence=relation)
    assert off["ub_constraint_set"] == UbConstraintSet.not_requested()
    assert not any("Exclude UB" in line for line in off["header_lines"])
