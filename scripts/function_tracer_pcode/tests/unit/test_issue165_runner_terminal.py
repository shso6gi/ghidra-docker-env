# -*- coding: utf-8 -*-
"""Issue #165 T18: runner の pair 実行（``run_pair``）で ERROR / TIMEOUT / INVALID が混ざる。

runner（``eqbench_run_all_32jobs.sh``）の ``run_pair`` と、そこから呼ぶ
``supervisor_projection_is_terminal`` を（結果の確定は共通 helper の
``validation_resolve_pair_execution``）
そのまま取り出し、共有の pair scheduler（``scripts/eqbench/pair_scheduler.sh``）
で 4 pair を並べて走らせる。supervisor・分類器・pair-status の封と検証は
production の module。Ghidra の CLI だけを ``runner_child``（harness の worker）へ
差し替える（``PYTHON_BIN`` の wrapper）。

固定する runner の契約（pair job の結論は ``validation_conclude_pair_job`` が Eq / Neq の
唯一の owner。Issue #276、評価計画 v2 PR-B）:

* TIMEOUT pair: supervisor exit 124、pair-status TIMEOUT（``classification_valid``
  true）、``run_pair`` は 0（run を落とさない）。
* canonical ERROR pair: supervisor は RESOLVED（exit 0）、pair-status ERROR
  valid。確定した ERROR は一次結果で pair job の失敗ではないので ``run_pair`` は 0
  （PR-B より前の Eq runner は分類器の exit 1 を返していた。Neq runner と ledger の記述は
  以前から 0）。
* envelope の無い終了（runner mode）: supervisor INVALID（exit 2）。runner は
  非終端の projection を 1 回だけ再実行し、それも同じ INVALID。分類は失敗し
  pair-status は ``PAIR_STATUS_AUTHORITY_INVALID``（``classification_valid``
  false）、未完了なので ``run_pair`` は 3。
* scheduler の失敗数は ``run_pair`` が 0 以外だった pair の数（未完了だけ）。
* pair の解析の前に、実行の連鎖の issue 記録（production の writer）が書かれる。

Issue #226: どの pair が deadline に当たるかを host の速さで決めない。supervisor は runner の
引数のまま ``runner_supervisor`` から起こし、deadline は worker が ``stop`` した瞬間に来る
（supervisor 単体の harness の ``Deadline.AT_CHILD_STOP`` と同じ）。止まる worker は
``timeoutpair`` だけで、ほかの pair は deadline に当たらずに終わる。runner の timer は hang の
上限で、どの pair も timer に当たらなかったことを確かめる。
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess

import pytest

from scripts.function_tracer_pcode.authority.contracts import authority_digest
from scripts.function_tracer_pcode.authority.decision.pair_status_authority import (
    generate_pair_status_keypair,
)

REPO_ROOT = Path(__file__).resolve().parents[4]
RUNNER = REPO_ROOT / "eqbench_run_all_32jobs.sh"
PAIRS = ("timeoutpair", "invalidpair", "errorpair", "unknownpair")

_WRAPPER = """#!/bin/sh
# Issue #165 T18: Ghidra の CLI の呼び出しだけを harness の worker へ差し替える。
# 起動する module（``-m`` の直後）が CLI のときだけ。supervisor の argv も
# child の command を含むので、argv のどこかに現れるかでは判定しない。
if [ "${1:-}" = "-m" ] && [ "${2:-}" = "scripts.function_tracer_pcode.cli.main" ]; then
  exec python3 -B -m scripts.function_tracer_pcode.tests.fixtures.issue165.runner_child "$@"
fi
# Issue #226: supervisor は deadline を worker の stop に結ぶ入口から起こす（引数は runner のまま）
if [ "${1:-}" = "-m" ] && [ "${2:-}" = "scripts.function_tracer_pcode.authority.process.supervisor_command" ]; then
  shift 2
  exec python3 -B -m scripts.function_tracer_pcode.tests.fixtures.issue165.runner_supervisor "$@"
fi
exec python3 -B "$@"
"""

_SCRIPT = """
set -u
source "__REPO__/scripts/eqbench/pair_scheduler.sh"
SCRIPT_DIR="__REPO__"
PYTHON_BIN="__TMP__/python-wrapper"
EQBENCH_RUN_TMPDIR="__TMP__/runtmp"
EQBENCH_TMPDIR="__TMP__/runtmp"
EQUIV_TIMEOUT=10; DECOMPILE_TIMEOUT=60; PAIRWISE_TIMEOUT=5; PAIRWISE_TIMEOUT_HARD=30
# timer は hang の上限（deadline は worker の stop で来る）。supervisor 単体の harness の既定と同じ
PAIR_PROCESS_TIMEOUT_SECONDS=60; PAIR_PROCESS_KILL_AFTER_SECONDS=5
PAIR_PROCESS_TIMEOUT=60s; PAIR_PROCESS_KILL_AFTER=5s
PAIR_STACK_DUMP_LEAD_SECONDS=1
PAIR_PROCESS_DEADLINE_POLICY_DIGEST=issue165-t18-policy
PROCESS_SUPERVISOR_KEY_ID=t18-supervisor; PROCESS_SUPERVISOR_KEY_FILE="__TMP__/keys/supervisor.key"
PROCESS_WORKER_KEY_ID=t18-worker; PROCESS_WORKER_KEY_FILE="__TMP__/keys/worker.key"
PAIR_STATUS_SIGNING_PRIVATE_KEY_FILE="__TMP__/keys/pair-status.key"
PAIR_STATUS_VERIFICATION_KEY_FILE="__TMP__/keys/pair-status-verification-key.json"
EQBENCH_DEBUG=0; EQBENCH_PROGRESS_INTERVAL_SECONDS=1; EQBENCH_IDENTICAL_FAST_PATH=1
# Issue #160: run_pair passes these to the runtime receipt writer, and times every
# supervisor invocation with the common GNU time prefix (the runner sources the common file).
EQBENCH_CPU_TOKENS=16; EQBENCH_PAIR_CPU_TOKENS=8; PARALLEL_JOBS=2; PARALLEL_JOBS_REQUESTED=2
RUNTIME_RUN_ID=00000000000000000000000000000165
OUTPUT_BASE_DIR="__TMP__/out"
source "__COMMON__"
printf 'runtime_run_id=%s\n' "$RUNTIME_RUN_ID" > "__TMP__/start-manifest.txt"
validation_execution_chain "$PYTHON_BIN" start --root "$OUTPUT_BASE_DIR" \
    --run-id "$RUNTIME_RUN_ID" --manifest "__TMP__/start-manifest.txt" || exit 9
FT_EXPANDER_DEDUP_CASE_LIMIT=0; FT_CALLEE_UNBOUND_REUSE=0; FT_CALLEE_UNBOUND_REUSE_SHADOW=0
# Issue #348: the runner gives every child the binding it launches it with
CONCRETE_CLI_ARGS=(__CONCRETE_ARGS__)
STACK_DUMP_ARTIFACT_STATE_FILE="__TMP__/stack-dump-state.tsv"
export ISSUE165_HARNESS_RECORDS="__TMP__/harness"

validation_write_pair_runtime_receipt() { :; }
validation_record_stack_dump_state() { :; }
cleanup_pair_process_authority_with_run_health() { return 0; }

__FUNCTIONS__

RUN_PAIR_FAILURES=0
group_done() { :; }
pair_scheduler_init 4 group_done RUN_PAIR_FAILURES
pair_scheduler_open_group sample
for function in __PAIRS__; do
    mkdir -p "__TMP__/out/$function"
    (
        run_pair sample "$function" B1 B2 "__TMP__/left.bin" "__TMP__/right.bin" \\
            "__TMP__/out/$function" 1 1 "__TMP__/targets/$function.json"
        rc=$?
        printf '%s\\n' "$rc" > "__TMP__/out/$function/run_pair.rc"
        exit "$rc"
    ) &
    pair_scheduler_start_job sample "$!"
done
pair_scheduler_close_group sample
pair_scheduler_finalize
printf 'RUN_PAIR_FAILURES=%s\\n' "$RUN_PAIR_FAILURES"
""".replace(
    "__COMMON__", str(REPO_ROOT / "scripts" / "validation_matrix_common.sh")
)


def _extract(source: str, name: str) -> str:
    lines = source.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith(f"{name}() {{"))
    end = next(i for i in range(start + 1, len(lines)) if lines[i] == "}")
    return "\n".join(lines[start:end + 1])


#: Issue #348: the installed Ghidra version of the harness (a fake installation:
#: ``application.properties`` only, so the decision contract can be built without Ghidra)
HARNESS_GHIDRA_VERSION = "12.0.1-harness"
#: the binding a ``foreigntargetpair`` target names instead of the run's
FOREIGN_BINDING = "f" * 64


def harness_binding() -> str:
    """The binding the harness runner launches every child with: no concrete stage (no
    analysis deadline), promotion off, the decision contract of the fake installation."""
    from scripts.function_tracer_pcode.authority.decision.decision_contract import (
        build_decision_contract,
    )
    from scripts.function_tracer_pcode.authority.decision.execution_binding import (
        build_execution_binding,
    )
    from scripts.function_tracer_pcode.concrete.stage_plan import build_stage_plan

    return build_execution_binding(
        plan=build_stage_plan(stages=(), budget_seconds=0),
        main_promotion="off",
        contract=build_decision_contract(ghidra_version=HARNESS_GHIDRA_VERSION),
    ).digest


def _target(function: str, binding: str) -> dict:
    body = {
        "schema": "eqbench-pair-execution-target-v2",
        "authority_kind": "PairExecutionTargetReceipt",
        **{name: f"t18-{name}" for name in (
            "sample_identity", "output_sample_relative_path", "left_binary_id",
            "right_binary_id", "source_path", "source_sha256", "left_binary_path",
            "left_binary_sha256", "right_binary_path", "right_binary_sha256",
            "analysis_source_digest", "analysis_config_digest",
        )},
        "function_name": function,
        "concrete_execution_binding_digest": (
            FOREIGN_BINDING if function == "foreigntargetpair" else binding
        ),
        "execution_environment_digest": "e" * 64,
    }
    return {**body, "target_digest": authority_digest(body)}


@pytest.fixture(scope="module")
def runner_result(tmp_path_factory):
    return run_runner_harness(tmp_path_factory.mktemp("t18"), PAIRS)


def run_runner_harness(tmp: Path, pairs) -> tuple:
    """Run ``run_pair`` of the real runner for ``pairs`` (functions of ``runner_child``)
    under the real supervisor, classifier and pair-status seal."""
    binding = harness_binding()
    ghidra = tmp / "ghidra" / "Ghidra"
    ghidra.mkdir(parents=True)
    (ghidra / "application.properties").write_text(
        f"application.name=Ghidra\napplication.version={HARNESS_GHIDRA_VERSION}\n", encoding="utf-8",
    )
    (tmp / "runtmp").mkdir()
    (tmp / "harness").mkdir()
    keys = tmp / "keys"
    keys.mkdir()
    for name, byte in (("supervisor", b"s"), ("worker", b"w")):
        (keys / f"{name}.key").write_bytes(byte * 32)
    generate_pair_status_keypair(
        keys / "pair-status.key", keys / "pair-status-verification-key.json",
    )
    (tmp / "left.bin").write_bytes(b"left")
    (tmp / "right.bin").write_bytes(b"right")
    (tmp / "targets").mkdir()
    for function in pairs:
        (tmp / "targets" / f"{function}.json").write_text(
            json.dumps(_target(function, binding), sort_keys=True), encoding="utf-8",
        )
    wrapper = tmp / "python-wrapper"
    wrapper.write_text(_WRAPPER, encoding="utf-8")
    wrapper.chmod(0o755)
    source = RUNNER.read_text(encoding="utf-8")
    functions = "\n\n".join(_extract(source, name) for name in (
        "run_pair", "supervisor_projection_is_terminal",
    ))
    script = (
        _SCRIPT.replace("__FUNCTIONS__", functions)
        .replace("__REPO__", str(REPO_ROOT)).replace("__TMP__", str(tmp))
        .replace("__PAIRS__", " ".join(pairs))
        .replace("__CONCRETE_ARGS__", " ".join((
            "--no-concrete-replay", "--concrete-main-promotion", "off",
            "--concrete-execution-binding", binding,
        )))
    )
    completed = subprocess.run(
        ["bash", "-c", script], cwd=REPO_ROOT, capture_output=True, text=True,
        timeout=600, env={
            **os.environ, "PYTHONPATH": str(REPO_ROOT),
            "GHIDRA_INSTALL_DIR": str(tmp / "ghidra"),
        },
    )
    return tmp, completed


def _pair(tmp: Path, function: str):
    directory = tmp / "out" / function
    status = json.loads(
        (directory / f"{function}_B1_B2.pair-status.json").read_text(encoding="utf-8")
    )
    rc = int((directory / "run_pair.rc").read_text(encoding="utf-8"))
    log = (directory / f"{function}_B1_B2.log").read_text(encoding="utf-8")
    return status, rc, log


def _status_line(completed, function: str) -> str:
    return next(
        line for line in completed.stdout.splitlines()
        if f"[{function} " in line
    )


def test_t18_runner_counts_only_incomplete_pairs_as_failures(runner_result):
    tmp, completed = runner_result
    logs = "\n".join(
        path.read_text(encoding="utf-8")[-3000:] for path in sorted((tmp / "out").glob("*/*.log"))
    )
    # invalidpair（未完了）だけ。確定した ERROR / TIMEOUT / UNKNOWN は失敗に数えない（#276）。
    assert "RUN_PAIR_FAILURES=1" in completed.stdout, completed.stdout + completed.stderr + logs


def test_t18_every_pair_is_issued_by_the_execution_before_its_analysis(runner_result):
    from scripts.function_tracer_pcode.reporting import execution_chain

    tmp, _completed = runner_result
    by_nonce, problems = execution_chain.issued_records(tmp / "out")
    assert problems == []
    issued = {row["pair_status_path"] for rows in by_nonce.values() for row in rows}
    assert issued == {f"{function}/{function}_B1_B2.pair-status.json" for function in PAIRS}
    for function in ("timeoutpair", "errorpair", "unknownpair"):
        status, _rc, _log = _pair(tmp, function)
        assert by_nonce[status["execution_nonce"]][0]["runtime_run_id"] == (
            "00000000000000000000000000000165")


def test_t18_timeout_pair_is_a_valid_timeout_that_does_not_fail_the_run(runner_result):
    tmp, completed = runner_result
    status, rc, _log = _pair(tmp, "timeoutpair")
    assert rc == 0
    assert status["classification_valid"] is True
    assert status["canonical_outcome"] == "TIMEOUT"
    assert status["supervisor_status"] == "TIMEOUT"
    assert status["child_exit_disposition"] == "SIGTERM_AFTER_DEADLINE"
    assert status["child_returncode"] == -15
    assert "supervisor_exit=124" in _status_line(completed, "timeoutpair")


def test_t18_canonical_error_pair_is_valid_and_does_not_fail_the_run(runner_result):
    tmp, completed = runner_result
    status, rc, _log = _pair(tmp, "errorpair")
    assert rc == 0
    assert status["classification_valid"] is True
    assert status["canonical_outcome"] == "ERROR"
    assert status["supervisor_status"] == "RESOLVED"
    assert "supervisor_exit=0" in _status_line(completed, "errorpair")


def test_t18_only_the_stopped_worker_reaches_the_deadline_and_none_reaches_the_timer(runner_result):
    """Issue #226: deadline に当たるのは worker が止まる ``timeoutpair`` だけで、どの pair も
    runner の timer には当たらない（pair の結末を host の速さで決めていない）。"""

    from scripts.function_tracer_pcode.tests.fixtures.issue165.runner_supervisor import (
        DEADLINE_CONTROL_RECORD,
    )

    tmp, _completed = runner_result
    lines = (tmp / "harness" / DEADLINE_CONTROL_RECORD).read_text(encoding="utf-8").splitlines()
    paths = {}
    for line in lines:
        entry = json.loads(line)
        paths.setdefault(entry["function"], []).append(entry["deadline"])
    # invalidpair は runner が非終端の projection を 1 回だけ再実行する（resume は worker を起こさない）
    assert paths == {
        "timeoutpair": ["worker-stop"],
        "invalidpair": ["worker-exit"],
        "errorpair": ["worker-exit"],
        "unknownpair": ["worker-exit"],
    }


def test_t18_unknown_pair_is_valid(runner_result):
    tmp, _completed = runner_result
    status, rc, _log = _pair(tmp, "unknownpair")
    assert rc == 0
    assert status["classification_valid"] is True
    assert status["canonical_outcome"] == "UNKNOWN"


def test_t18_exit_without_a_result_is_invalid_after_one_resume(runner_result):
    tmp, completed = runner_result
    status, rc, log = _pair(tmp, "invalidpair")
    assert rc == 3
    assert status["classification_valid"] is False
    assert status["error_kind"] == "PAIR_STATUS_AUTHORITY_INVALID"
    assert "not a terminal authority" in status["detail"]
    assert log.count("Supervisor recovery: resuming non-terminal projection") == 1
    assert "supervisor_exit=2" in _status_line(completed, "invalidpair")
