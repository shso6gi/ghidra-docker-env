# -*- coding: utf-8 -*-
"""記録済み fixture を production path で再生する 1 つの入口（Issue #109）。

再生の経路定義はここにしか無い。往復 test（PR-A）と recorded-pair test
（PR-B）が同じ関数を呼ぶので、「production connector 付きの
``check_from_binaries`` を記録済み object の上で走らせる」という宣言が
test ごとに分かれて drift することがない。記録器（``tests/tools/
record_pcode_fixture.py``）も同じ collaborator（``recorded_analyzer_factory``
と同型の factory + ``build_default_cutover_connector`` + worker authority）で
実 Ghidra を回しており、record と replay で経路が違わない。

ここは **judgement を持たない**: outcome を書き換えない、欠落を既定値へ
丸めない、例外を UNKNOWN へ変換しない。呼び出し側が
:attr:`ReplayOutcome.failure` と ``missing_accesses`` を見て判定する。
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Mapping, Optional

from scripts.function_tracer_pcode.tests.fixtures.pcode.recorded_program import (
    RecordedProgram,
    recorded_analyzer_factory,
    recorded_program_from_payload,
)
from scripts.function_tracer_pcode.tests.fixtures.pcode.snapshot import (
    AnalysisSnapshotCollector,
)
from scripts.function_tracer_pcode.authority.seal_work import SealWorkBudget


#: 再生中に import させない runtime。``ImportError`` を出すのは Ghidra の
#: 無い環境と**同じ**振る舞いにするため（production には
#: ``from ghidra... import X`` を ``try/except`` で包んだ型判定 probe が
#: 複数あり、別の例外を出すとその経路だけ記録と食い違う）。
BLOCKED_RUNTIME_PREFIXES = ("ghidra", "pyghidra", "jpype")

#: 再生が「実 decompiler を組み立てる遅延生成」に入っていないことの見張り。
DECOMPILER_MODULE = "ghidra.app.decompiler"

#: 記録された object の kind のうち、decompile 結果（HighFunction / P-code /
#: varnode / DecompileResults）が属する Java package。fast path ON の再生が
#: これらを 1 つも読まないことを呼び出し側が assert できるようにする。
DECOMPILED_IR_PACKAGES = (
    "ghidra.program.model.pcode.",
    "ghidra.app.decompiler.",
)


class BlockedImportFinder:
    """再生中に Ghidra / PyGhidra / JPype を使わせない meta path finder。"""

    def __init__(self, *prefixes: str) -> None:
        self._prefixes = prefixes or BLOCKED_RUNTIME_PREFIXES
        self.blocked: List[str] = []

    def find_module(self, fullname, path=None):  # pragma: no cover - 互換 API
        return self.find_spec(fullname, path)

    def find_spec(self, fullname, path=None, target=None):
        for prefix in self._prefixes:
            if fullname == prefix or fullname.startswith(prefix + "."):
                self.blocked.append(fullname)
                raise ImportError(
                    "replay must not use a real Ghidra runtime: " + fullname
                )
        return None


@dataclass
class ReplayOutcome:
    """1 回の再生で観測できたものすべて。判定はしない。"""

    left: RecordedProgram
    right: RecordedProgram
    payload: Optional[Dict[str, Any]]
    collector: AnalysisSnapshotCollector
    result: Any
    failure: Optional[BaseException]
    checker: Any
    blocker: BlockedImportFinder
    identical_fast_path: bool
    analyzer_factory_calls: List[str] = field(default_factory=list)

    def accessed_object_kinds(self) -> Dict[str, set]:
        """side → 実際に member を引かれた object の kind 集合。"""

        kinds = {}
        for side, program in (("left", self.left), ("right", self.right)):
            payload = program._rec_context.payload
            kinds[side] = {
                payload["objects"][object_id]["kind"]
                for object_id, _member in program.access_log
            }
        return kinds

    def decompiler_access_log(self) -> Dict[str, List[str]]:
        """side → ``RecordedDecompiler`` から引かれた member key の列。"""

        log = {}
        for side, program in (("left", self.left), ("right", self.right)):
            root = program._rec_context.roots["decompiler"]
            log[side] = [
                member for object_id, member in program.access_log
                if object_id == root
            ]
        return log

    def decompiled_ir_access_count(self) -> Dict[str, int]:
        """side → decompile 結果（HighFunction / P-code）を読んだ回数。"""

        counts = {}
        for side, program in (("left", self.left), ("right", self.right)):
            objects = program._rec_context.payload["objects"]
            counts[side] = sum(
                1 for object_id, _member in program.access_log
                if objects[object_id]["kind"].startswith(DECOMPILED_IR_PACKAGES)
            )
        return counts


def replay_recorded_pair(
    left_payload: Mapping[str, Any],
    right_payload: Mapping[str, Any],
    *,
    case_id: str,
    monkeypatch,
    identical_fast_path: Optional[bool] = None,
    configure_checker: Optional[Callable[[Any], None]] = None,
    analysis_deadline: Any = None,
    concrete_recording: Optional[Mapping[str, Any]] = None,
    main_promotion: str = "off",
    execution_binding: str = "none",
) -> ReplayOutcome:
    """記録と同じ production path を、記録済み object の上で 1 回走らせる。

    ``identical_fast_path`` を省略すると **記録時の mode** を使う。呼び出し側が
    別の mode を指定できるのは、同一 fixture を ON / OFF の 2 variant で
    再生するため（Issue #15 の identical case）。
    """

    from scripts.function_tracer_pcode.authority.decision.canonical_result import (
        build_canonical_result_finalization_bundle,
        validate_canonical_result_finalization_bundle,
    )
    from scripts.function_tracer_pcode.authority.decision.production_cutover import (
        build_default_cutover_connector,
    )
    from scripts.function_tracer_pcode.authority.lifecycle.execution_authority import (
        activate_process_worker_execution_authority_deployment,
    )
    from scripts.function_tracer_pcode.checker import EquivalenceChecker

    left = recorded_program_from_payload(left_payload)
    right = recorded_program_from_payload(right_payload)
    left_header = left.fixture_header
    right_header = right.fixture_header
    if identical_fast_path is None:
        identical_fast_path = bool(
            left_header["recording_mode"]["identical_fast_path"]
        )

    activate_process_worker_execution_authority_deployment(
        key_id="issue109-replay-" + case_id,
        key=(case_id.encode() * 32)[:32],
        key_source_id="/tmp/issue109-replay-" + case_id,
    )
    blocker = BlockedImportFinder()
    monkeypatch.setattr(sys, "meta_path", [blocker, *sys.meta_path])

    collector = AnalysisSnapshotCollector()
    analyzer_factory_calls: List[str] = []

    def _analyzer_factory(program, **kwargs):
        analyzer_factory_calls.append(getattr(program, "_rec_object_id", "?"))
        return recorded_analyzer_factory(program, **kwargs)

    checker = EquivalenceChecker(
        debug=False,
        identical_fast_path=identical_fast_path,
        analyzer_factory=collector.wrap(_analyzer_factory),
    )
    checker.v2_dual_write_pilot_connector = build_default_cutover_connector()
    if concrete_recording is not None:
        # Issue #336 (E3 stage 2, AC 23): concrete execution on, the executors answered
        # from the recording (``concrete.json``); everything else is production
        from scripts.function_tracer_pcode.checker.concrete_replay import ConcreteReplayOptions
        from scripts.function_tracer_pcode.core.deadline import DeadlinePolicy
        from scripts.function_tracer_pcode.ghidra import concrete_executor
        from scripts.function_tracer_pcode.ghidra import return_use_evidence
        from scripts.function_tracer_pcode.tests.fixtures.pcode.concrete_recording import (
            recorded_open_executor,
            recorded_return_use_scan,
        )

        # Issue #344 (E5 PR-B, AC 15): the promotion setting of the replay (off as recorded,
        # or on to replay the production path with the promotion judgment)
        checker.concrete_replay = ConcreteReplayOptions(
            **{**concrete_recording["options"], "main_promotion": main_promotion},
        )
        if analysis_deadline is None:
            analysis_deadline = DeadlinePolicy(float(concrete_recording["analysis_deadline_seconds"]))
        sides = {id(left): "left", id(right): "right"}
        monkeypatch.setattr(concrete_executor, "open_executor", recorded_open_executor(concrete_recording, sides))
        monkeypatch.setattr(
            return_use_evidence, "scan_return_use_or_failure", recorded_return_use_scan(concrete_recording, sides),
        )
    if execution_binding == "runner":
        # Issue #348 PR-B: the binding a runner would launch this pair with, checked the
        # way the pair child checks it (see ``runner_child_binding_record``)
        checker.execution_binding = runner_child_binding_record(
            checker.concrete_replay, analysis_deadline, main_promotion,
            recorded_ghidra_versions=(left_header.get("ghidra_version"), right_header.get("ghidra_version")),
        )
    elif execution_binding != "none":
        raise ValueError(f"unknown execution binding mode: {execution_binding!r}")
    if configure_checker is not None:
        configure_checker(checker)

    payload: Optional[Dict[str, Any]] = None
    failure: Optional[BaseException] = None
    result: Any = None
    try:
        result = checker.check_from_binaries(
            left, right,
            left_header["target"]["function_name"],
            right_header["target"]["function_name"],
            binary1_id=left_header["binary"]["binary_id"],
            binary2_id=right_header["binary"]["binary_id"],
            binary1_content_identity=("sha256", left_header["binary"]["sha256"]),
            binary2_content_identity=("sha256", right_header["binary"]["sha256"]),
            analysis_deadline=analysis_deadline,
            # a concrete recording names the recording run's check options (the CLI's retries)
            retry_with_type_fix=bool(((concrete_recording or {}).get("check") or {}).get("retry_with_type_fix", False)),
        )
        payload = result.to_dict()
        finalization = getattr(result, "_canonical_finalization_context", None)
        if finalization is not None:
            evidence, session = finalization
            bundle = build_canonical_result_finalization_bundle(
                result_payload_preimage=payload,
                evidence=evidence, session=session, work=SealWorkBudget.for_result()
            )
            validate_canonical_result_finalization_bundle(
                bundle, result_payload_preimage=payload, work=SealWorkBudget.for_result()
            )
            payload["canonical_result_finalization_bundle"] = bundle
    except Exception as exc:  # 欠落注入では production 側が途中で落ちることもある
        failure = exc
        result = None
    return ReplayOutcome(
        left=left, right=right, payload=payload, collector=collector,
        result=result, failure=failure, checker=checker, blocker=blocker,
        identical_fast_path=bool(identical_fast_path),
        analyzer_factory_calls=analyzer_factory_calls,
    )


def runner_child_binding_record(
    options: Any, analysis_deadline: Any, main_promotion: str, *, recorded_ghidra_versions: Any,
) -> Mapping[str, Any]:
    """The execution binding column of a replayed pair (Issue #348 PR-B).

    The expected digest comes from the runner's own derivation
    (``runner_concrete_policy``: the stages and budget the recording ran with, the
    promotion setting, this process's decision contract); the pair's binding is
    built the way the pair child builds it (the stage plan of the options it runs,
    the contract it builds itself) and compared with it.  The running Ghidra of a
    replay is the one that recorded the fixture (both headers name it): it is
    compared with the installed one, as the child compares its JVM.  Anything but
    a bound, matching binding raises -- the child would end without a result.
    """

    from scripts.function_tracer_pcode.authority.decision.decision_contract import (
        GHIDRA_RUNTIME_MATCH,
        ghidra_runtime_check,
        production_decision_contract,
    )
    from scripts.function_tracer_pcode.authority.decision.execution_binding import (
        STATE_BOUND,
        binding_record,
        build_execution_binding,
        expected_state,
    )
    from scripts.function_tracer_pcode.checker.concrete_replay import concrete_stage_plan
    from scripts.function_tracer_pcode.concrete.stage_plan import seconds_text
    from scripts.function_tracer_pcode.reporting.runner_concrete_policy import (
        resolve_runner_concrete_identity,
        resolve_runner_concrete_policy,
    )

    deadline_seconds = getattr(analysis_deadline, "budget_seconds", None)
    policy, _warning = resolve_runner_concrete_policy(
        stages="witness_replay" if options is not None else "none",
        budget=seconds_text(options.budget_seconds) if options is not None else "",
        analysis_timeout_enabled=deadline_seconds is not None,
    )
    expected = resolve_runner_concrete_identity(policy, main_promotion).binding_digest
    contract = production_decision_contract()
    binding = build_execution_binding(
        plan=concrete_stage_plan(options, deadline_seconds),
        main_promotion=main_promotion,
        contract=contract,
    )
    state = expected_state(binding, contract_available=contract.available, expected=expected)
    if state != STATE_BOUND:
        raise AssertionError(f"the replayed pair's binding is {state}: the runner launched {expected}, it runs {binding.digest}")
    versions = {version for version in recorded_ghidra_versions if version}
    running = versions.pop() if len(versions) == 1 else None
    installed = contract.component("pcode.ghidra_installed")
    check = ghidra_runtime_check(installed, running)
    if check != GHIDRA_RUNTIME_MATCH:
        raise AssertionError(f"the recording's Ghidra ({running}) is not the installed one ({installed}): {check}")
    return binding_record(
        binding, state=state, expected=expected, ghidra_installed=installed, ghidra_runtime_check=check,
    )


def assert_no_real_decompiler_was_built(outcome: ReplayOutcome) -> None:
    """実 ``DecompInterface`` の遅延生成に入っていないこと。

    型判定 probe の import 失敗は Ghidra 無し環境と同じなので許すが、
    ``lifecycle.get_decompiler`` が decompiler module を import しようと
    したなら、それは再生が記録の外へ出たということ。
    """

    assert DECOMPILER_MODULE not in sys.modules
    assert DECOMPILER_MODULE not in outcome.blocker.blocked


class SimplePatcher:
    """``monkeypatch.setattr`` だけを持つ最小の差し替え器。

    子 process で 1 回再生して終了する worker 用（pytest に依存しない）。
    """

    def setattr(self, target: Any, name: str, value: Any) -> None:
        setattr(target, name, value)


REPLAY_REPORT_SCHEMA = "recorded-pair-replay-report-v1"


def replay_report(
    outcome: ReplayOutcome, *, case_id: str, variant: str, seconds: float,
    solver_forbidden: bool,
) -> Dict[str, Any]:
    """1 回の再生で観測できたものを JSON にする（判定はしない）。

    判定は親 process が行う。ここで「合格/不合格」に畳むと、子が自分の
    結果を採点することになって test の意味が薄くなる。
    """

    return {
        "schema": REPLAY_REPORT_SCHEMA,
        "case_id": case_id,
        "variant": variant,
        "identical_fast_path": outcome.identical_fast_path,
        "solver_forbidden": bool(solver_forbidden),
        "seconds": seconds,
        "failure": None if outcome.failure is None else {
            "type": type(outcome.failure).__name__,
            "message": str(outcome.failure),
        },
        "payload": outcome.payload,
        "missing_accesses": {
            side: [list(access.as_tuple()) for access in program.missing_accesses]
            for side, program in (("left", outcome.left), ("right", outcome.right))
        },
        "analyzer_factory_calls": list(outcome.analyzer_factory_calls),
        "decompiler_access": outcome.decompiler_access_log(),
        "decompiled_ir_access": outcome.decompiled_ir_access_count(),
        "decompiler_module_imported": DECOMPILER_MODULE in sys.modules,
        "decompiler_module_blocked": DECOMPILER_MODULE in outcome.blocker.blocked,
        "blocked_imports": sorted(set(outcome.blocker.blocked)),
    }


__all__ = [
    "BLOCKED_RUNTIME_PREFIXES",
    "BlockedImportFinder",
    "DECOMPILED_IR_PACKAGES",
    "DECOMPILER_MODULE",
    "REPLAY_REPORT_SCHEMA",
    "ReplayOutcome",
    "SimplePatcher",
    "assert_no_real_decompiler_was_built",
    "replay_recorded_pair",
    "replay_report",
]
