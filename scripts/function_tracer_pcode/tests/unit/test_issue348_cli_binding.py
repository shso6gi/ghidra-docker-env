# -*- coding: utf-8 -*-
"""Issue #348 (E6 PR-A): the pair child's own check of its execution binding, and the
binding column every result carries (ERROR results included, never truncated)."""

from __future__ import annotations

import json
from types import SimpleNamespace

import pytest

from scripts.function_tracer_pcode.authority.decision import decision_contract as dc
from scripts.function_tracer_pcode.authority.decision import execution_binding as eb
from scripts.function_tracer_pcode.cli.args import build_parser
from scripts.function_tracer_pcode.cli.commands import equivalence as cli
from scripts.function_tracer_pcode.concrete import stage_plan as sp

VERSION = "12.0.1-cli"


@pytest.fixture(autouse=True)
def installed(monkeypatch, tmp_path):
    """A fake Ghidra installation (only its properties), so the contract can be built."""
    install = tmp_path / "ghidra"
    (install / "Ghidra").mkdir(parents=True)
    (install / "Ghidra" / "application.properties").write_text(
        f"application.version={VERSION}\n", encoding="utf-8",
    )
    monkeypatch.setenv("GHIDRA_INSTALL_DIR", str(install))
    return install


def _expected(stages=(sp.STAGE_WITNESS_REPLAY,), budget=60, promotion="off"):
    return eb.build_execution_binding(
        plan=sp.build_stage_plan(stages=stages, budget_seconds=budget),
        main_promotion=promotion,
        contract=dc.build_decision_contract(ghidra_version=VERSION),
    ).digest


def _args(*extra):
    return build_parser().parse_args([
        "--equiv", "left", "right", "-f", "f", "--analysis-timeout", "410", *extra,
    ])


def test_a_child_given_its_own_binding_is_bound():
    args = _args("--concrete-execution-binding", _expected())
    cli._establish_execution_binding(args)
    state = args._concrete_execution_binding_state
    assert state["state"] == eb.STATE_BOUND
    assert state["binding"].digest == _expected()


@pytest.mark.parametrize("extra", [
    ("--concrete-replay-budget", "30"),           # another budget than the runner bound
    ("--no-concrete-replay",),                    # no stage
    ("--concrete-main-promotion", "on"),          # another promotion setting
])
def test_a_child_running_another_setting_refuses_without_a_result(extra, capsys):
    args = _args("--concrete-execution-binding", _expected(), *extra)
    with pytest.raises(SystemExit) as exit_info:
        cli._establish_execution_binding(args)
    assert exit_info.value.code == eb.BINDING_REFUSED_EXIT
    assert "CONCRETE_EXECUTION_BINDING_REFUSED: MISMATCH" in capsys.readouterr().err


def test_a_child_whose_installation_cannot_be_read_refuses(monkeypatch, tmp_path, capsys):
    monkeypatch.setenv("GHIDRA_INSTALL_DIR", str(tmp_path / "nowhere"))
    args = _args("--concrete-execution-binding", _expected())
    with pytest.raises(SystemExit) as exit_info:
        cli._establish_execution_binding(args)
    assert exit_info.value.code == eb.BINDING_REFUSED_EXIT
    assert "UNAVAILABLE" in capsys.readouterr().err


def test_a_child_run_by_hand_records_that_it_was_not_bound():
    args = _args()
    cli._establish_execution_binding(args)
    assert args._concrete_execution_binding_state["state"] == eb.STATE_NOT_SUPPLIED
    holder = SimpleNamespace(concrete_execution_binding=None)
    cli._attach_execution_binding(holder, args)
    assert holder.concrete_execution_binding["state"] == eb.STATE_NOT_SUPPLIED
    assert holder.concrete_execution_binding["expected_binding_digest"] is None


@pytest.mark.parametrize("running,refused", [(VERSION, False), ("12.0.2", True), ("unavailable", True)])
def test_a_bound_child_refuses_a_jvm_that_is_not_the_installed_ghidra(monkeypatch, running, refused):
    from scripts.function_tracer_pcode.authority.decision import research_premises

    args = _args("--concrete-execution-binding", _expected())
    cli._establish_execution_binding(args)
    monkeypatch.setattr(research_premises, "jvm_ghidra_version", lambda: running)
    if refused:
        with pytest.raises(SystemExit) as exit_info:
            cli._check_running_ghidra(args)
        assert exit_info.value.code == eb.BINDING_REFUSED_EXIT
    else:
        cli._check_running_ghidra(args)
        assert args._concrete_execution_binding_state["ghidra_runtime_check"] == "MATCH"


def test_an_unbound_child_records_the_jvm_check(monkeypatch):
    from scripts.function_tracer_pcode.authority.decision import research_premises

    args = _args()
    cli._establish_execution_binding(args)
    monkeypatch.setattr(research_premises, "jvm_ghidra_version", lambda: "12.0.2")
    cli._check_running_ghidra(args)
    assert args._concrete_execution_binding_state["ghidra_runtime_check"] == "MISMATCH"


def _emitted_payload(output: str):
    text = output.split("=== EQUIVALENCE_RESULT_JSON_BEGIN ===", 1)[1]
    text = text.split("=== EQUIVALENCE_RESULT_JSON_END ===", 1)[0]
    return json.loads(text)


def test_an_import_error_result_carries_the_binding_and_the_setting(capsys):
    args = _args("--concrete-execution-binding", _expected())
    args.output, args.quiet, args.verbose, args.debug = None, False, False, False
    cli._establish_execution_binding(args)
    with pytest.raises(SystemExit) as exit_info:
        cli._emit_import_error_result(
            args, binary1_path="/tmp/left", binary2_path="/tmp/right",
            func_name1="f", func_name2="f", error_message="import failed", start_time=0.0,
        )
    assert exit_info.value.code == 4
    payload = _emitted_payload(capsys.readouterr().out)
    record = eb.validate_binding_record(payload["concrete_execution_binding"])
    assert record["state"] == eb.STATE_BOUND and record["binding_digest"] == _expected()
    setting = payload["diagnostics"]["concrete_execution_setting"]
    assert setting["effective_stages"] == [sp.STAGE_WITNESS_REPLAY]


def test_the_binding_column_is_an_untruncatable_bounded_field():
    from scripts.function_tracer_pcode.checker.output_preparation import RESULT_FIELDS, Overflow
    from scripts.function_tracer_pcode.checker.output_schema import (
        metadata_field_bounds,
        required_headroom_bytes,
    )

    field = next(item for item in RESULT_FIELDS if item.key == "concrete_execution_binding")
    assert field.overflow is Overflow.INVARIANT
    bound = metadata_field_bounds()["concrete_execution_binding"]
    assert bound.max_bytes == eb.EXECUTION_BINDING_RECORD_MAX_BYTES
    # the headroom the checker validates at start covers the column
    assert required_headroom_bytes() > eb.EXECUTION_BINDING_RECORD_MAX_BYTES
