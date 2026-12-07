# -*- coding: utf-8 -*-
"""Issue #348 (E6 PR-A): a pair result is signed only under the binding its target names.

The runner's ``run_pair`` runs under the real supervisor, classifier and pair-status
seal (the Issue #165 T18 harness); only the Ghidra CLI is replaced by
``tests.fixtures.issue165.runner_child``, which performs the production CLI's first
step (``cli.commands.equivalence._establish_execution_binding``) before its worker.

Fixed here:

* a child whose actual setting is not the binding the runner launched it with ends
  without a result (``BINDING_REFUSED_EXIT``): no signed status, the pair is
  INCOMPLETE (``run_pair`` 3) and a resume schedules it again;
* a resolved result whose binding is not the one its target names, that carries
  no binding column, whose column was changed after it was built, or whose JVM was
  never checked against the installed Ghidra (an analysis outcome), is not signed
  (classification fails: INCOMPLETE, rescheduled);
* a bound result under its own target is signed and is the one a resume reuses.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from scripts.function_tracer_pcode.tests.unit.test_issue165_runner_terminal import (
    _pair,
    _status_line,
    run_runner_harness,
)

PAIRS = (
    "unknownpair", "refusepair", "foreigntargetpair", "nobindingpair",
    "tamperedbindingpair", "notcheckedpair",
)


@pytest.fixture(scope="module")
def harness(tmp_path_factory):
    return run_runner_harness(tmp_path_factory.mktemp("issue348"), PAIRS)


def _skip_decision(tmp: Path, function: str) -> str:
    from scripts.function_tracer_pcode.authority.decision.pair_status_authority import (
        pair_status_file_skip_decision,
    )

    directory = tmp / "out" / function
    return pair_status_file_skip_decision(
        directory / f"{function}_B1_B2.pair-status.json",
        log_path=directory / f"{function}_B1_B2.log",
        public_key_path=tmp / "keys" / "pair-status-verification-key.json",
        expected_pair_target_path=tmp / "targets" / f"{function}.json",
        mode="NORMAL_RESUME",
    )


def test_a_bound_result_is_signed_under_its_target_and_reused(harness):
    tmp, completed = harness
    status, rc, _log = _pair(tmp, "unknownpair")
    target = json.loads((tmp / "targets" / "unknownpair.json").read_text(encoding="utf-8"))
    assert rc == 0, completed.stdout + completed.stderr
    assert status["classification_valid"] is True
    assert status["canonical_outcome"] == "UNKNOWN"
    assert status["pair_execution_target"] == target
    assert target["schema"] == "eqbench-pair-execution-target-v2"
    assert _skip_decision(tmp, "unknownpair") == "SKIP"


def test_a_child_running_another_setting_ends_without_a_result(harness):
    tmp, completed = harness
    status, rc, log = _pair(tmp, "refusepair")
    assert rc == 3
    assert status["classification_valid"] is False
    assert status["error_kind"] == "PAIR_STATUS_AUTHORITY_INVALID"
    assert "CONCRETE_EXECUTION_BINDING_REFUSED: MISMATCH" in log
    # no envelope: the supervisor's projection is not terminal (INVALID), not a result
    assert "supervisor_exit=2" in _status_line(completed, "refusepair")
    assert _skip_decision(tmp, "refusepair") == "SCHEDULE"


def test_a_result_bound_to_another_binding_than_its_target_is_not_signed(harness):
    tmp, completed = harness
    status, rc, _log = _pair(tmp, "foreigntargetpair")
    assert rc == 3
    assert status["classification_valid"] is False
    assert "another execution binding than its target" in status["detail"]
    # the child resolved: the refusal is the classifier's, before it signs
    assert "supervisor_exit=0" in _status_line(completed, "foreigntargetpair")
    assert _skip_decision(tmp, "foreigntargetpair") == "SCHEDULE"


def test_a_result_without_the_binding_column_is_not_signed(harness):
    tmp, _completed = harness
    status, rc, _log = _pair(tmp, "nobindingpair")
    assert rc == 3
    assert status["classification_valid"] is False
    assert "carries no execution binding record" in status["detail"]
    assert _skip_decision(tmp, "nobindingpair") == "SCHEDULE"


def test_a_result_whose_column_was_changed_is_not_signed(harness):
    tmp, _completed = harness
    status, rc, _log = _pair(tmp, "tamperedbindingpair")
    assert rc == 3
    assert status["classification_valid"] is False
    assert "BindingRefused" in status["detail"]
    assert _skip_decision(tmp, "tamperedbindingpair") == "SCHEDULE"


def test_an_analysis_result_whose_jvm_was_never_checked_is_not_signed(harness):
    tmp, _completed = harness
    status, rc, log = _pair(tmp, "notcheckedpair")
    assert rc == 3
    assert status["classification_valid"] is False
    assert "never checked" in status["detail"]
    assert _skip_decision(tmp, "notcheckedpair") == "SCHEDULE"


def test_only_the_refused_pairs_fail_the_run(harness):
    _tmp, completed = harness
    assert "RUN_PAIR_FAILURES=5" in completed.stdout, completed.stdout + completed.stderr
