"""Production boundary for the Phase 8 canonical five-value decision path."""

from __future__ import annotations

import time
from contextlib import ExitStack
from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, Mapping

from scripts.function_tracer_pcode.checker.workflow import (
    run_check_from_binaries as _run_legacy_check_from_binaries,
)
# Issue #106 PR-106-0: pair の実行制御。boundary は lifecycle（scope の開閉）と
# 呼び出し順序だけを所有し、結果の組み立ては `checker.pair_execution` に置く。
from scripts.function_tracer_pcode.checker.pair_execution import (
    apply_pair_failure_gate,
    binary_display_name,
    pair_failure_result_for_exception,
    pair_stop_state,
    semantic_analysis_stop_reason,
)
from scripts.function_tracer_pcode.core.errors import (
    AnalysisFailureError,
    pair_failure_scope,
)
# Issue #106 PR-106-A: 解析の期限。boundary が持つのは「どこで解析が終わり、どこからが
# 確定処理か」の順序だけで、期限の規則は `core.deadline` にある。
from scripts.function_tracer_pcode.core.deadline import (
    ANALYSIS_COMPLETE_STAGE,
    checkpoint as deadline_checkpoint,
    finalization as deadline_finalization,
)
# Issue #22 PR-22-D: 式サイズ予算の scope（台帳と同じ寿命）と、authority 確定前の
# 出力準備（G4-b）。boundary は順序だけを持ち、予算の値・大きさの勘定・payload の
# 変換は `core.budget_policy` / `checker.output_preparation` が持つ。
from scripts.function_tracer_pcode.core.budget_policy import budget_policy_scope
from scripts.function_tracer_pcode.analysis.condition.condition_cache import (
    condition_cache_scope,
)
from scripts.function_tracer_pcode.core.condition_metrics import (
    condition_metrics_scope,
)
from scripts.function_tracer_pcode.checker.output_preparation import (
    prepare_pair_output,
)
from scripts.function_tracer_pcode.authority.lifecycle.production_signals import (
    production_signal_scope,
)
from scripts.function_tracer_pcode.authority.contracts import authority_digest
from scripts.function_tracer_pcode.authority.decision.production_cutover import (
    attach_canonical_decision,
    attach_canonical_relations,
    attach_obligation_scope,
    issue_infrastructure_error_decision,
)
# Issue #124 PR-124-B: finalize / conditional lane の区間を journal にも残す。
# 秒数は `boundary_seconds` と同じ 1 回の計測から書く（別定義にしない）。
from scripts.function_tracer_pcode.core.stage_journal import (
    journal_stage_end,
    journal_stage_start,
)


class LegacyBoundaryErrorKind(str, Enum):
    FUNCTION_LOOKUP_MISS = "function_lookup_miss"
    STRATEGY_EXCEPTION = "strategy_exception"
    UNEXPECTED_PAIRWISE_STATE = "unexpected_pairwise_state"
    COMPATIBILITY_ERROR = "legacy_compatibility_error"
    RETURN_ABI_AUTHORITY_INVALID = "return_abi_authority_invalid"
    # Issue #125: typed analysis failures。既存 5 member の値は変えない（追加のみ）。
    INTERNAL_EXCEPTION = "internal_exception"
    UNREGISTERED_REASON = "unregistered_reason"
    LIMITATION_UNATTRIBUTED = "limitation_unattributed"


@dataclass(frozen=True)
class LegacyBoundaryErrorArtifact:
    """Typed authority issued where a legacy ERROR crosses the v2 boundary."""

    error_kind: LegacyBoundaryErrorKind
    result_occurrence_id: str
    source_snapshot_fingerprint: str
    legacy_failure_status: str | None
    diagnostic_digest: str
    artifact_digest: str

    def validate(self) -> None:
        payload = {
            "authority_kind": "LegacyBoundaryErrorArtifact",
            "error_kind": self.error_kind.value,
            "result_occurrence_id": self.result_occurrence_id,
            "source_snapshot_fingerprint": self.source_snapshot_fingerprint,
            "diagnostic_digest": self.diagnostic_digest,
            "issuer_contract_id": "production-boundary-legacy-error-v1",
        }
        if (
            type(self.error_kind) is not LegacyBoundaryErrorKind
            or not self.result_occurrence_id
            or not self.source_snapshot_fingerprint
            or authority_digest(payload) != self.artifact_digest
        ):
            raise ValueError("legacy boundary error artifact is invalid")


def _issue_legacy_boundary_error(
    session: Any, result: Any,
) -> LegacyBoundaryErrorArtifact:
    raw_status = getattr(result, "failure_status", None)
    sealed = {
        "function_lookup_miss": LegacyBoundaryErrorKind.FUNCTION_LOOKUP_MISS,
        "strategy_exception": LegacyBoundaryErrorKind.STRATEGY_EXCEPTION,
        "unexpected_pairwise_state": (
            LegacyBoundaryErrorKind.UNEXPECTED_PAIRWISE_STATE
        ),
        "return_abi_authority_invalid": (
            LegacyBoundaryErrorKind.RETURN_ABI_AUTHORITY_INVALID
        ),
        "internal_exception": LegacyBoundaryErrorKind.INTERNAL_EXCEPTION,
        "unregistered_reason": LegacyBoundaryErrorKind.UNREGISTERED_REASON,
        "limitation_unattributed": (
            LegacyBoundaryErrorKind.LIMITATION_UNATTRIBUTED
        ),
    }.get(raw_status, LegacyBoundaryErrorKind.COMPATIBILITY_ERROR)
    diagnostic_digest = authority_digest({
        "legacy_failure_status": raw_status,
        "error_message": getattr(result, "error_message", None),
        "failure_message": getattr(result, "failure_message", None),
    })
    payload = {
        "authority_kind": "LegacyBoundaryErrorArtifact",
        "error_kind": sealed.value,
        "result_occurrence_id": session.identity.result_occurrence_id,
        "source_snapshot_fingerprint": (
            session.identity.source_snapshot_fingerprint
        ),
        "diagnostic_digest": diagnostic_digest,
        "issuer_contract_id": "production-boundary-legacy-error-v1",
    }
    artifact = LegacyBoundaryErrorArtifact(
        sealed,
        session.identity.result_occurrence_id,
        session.identity.source_snapshot_fingerprint,
        raw_status if type(raw_status) is str else None,
        diagnostic_digest,
        authority_digest(payload),
    )
    artifact.validate()
    return artifact


def _reconcile_legacy_and_canonical_candidate(
    *, session: Any, legacy_outcome: Any, candidate_receipt: Any
) -> tuple[Any, str | None]:
    """Apply the exhaustive Phase-10 non-legacy-ERROR reconciliation table."""

    from scripts.function_tracer_pcode.authority.contracts import Outcome
    from scripts.function_tracer_pcode.authority.decision.decision import DecisionReceipt

    if type(candidate_receipt) is not DecisionReceipt:
        raise TypeError("canonical candidate is not an exact DecisionReceipt")
    candidate_receipt.validate()
    legacy = Outcome(legacy_outcome)
    candidate = candidate_receipt.outcome
    decisive = {Outcome.EQUIVALENT, Outcome.NOT_EQ}
    if legacy in decisive and candidate in decisive and legacy is not candidate:
        error_kind = "DECISIVE_OUTCOME_DISAGREEMENT"
        return issue_infrastructure_error_decision(
            result_occurrence_id=session.identity.result_occurrence_id,
            error_kind=error_kind,
            error_artifact_digest=authority_digest({
                "legacy_outcome": legacy.value,
                "candidate_outcome": candidate.value,
                "candidate_receipt_digest": candidate_receipt.receipt_digest,
            }),
        ), error_kind
    return candidate_receipt, None


def _operational_binary_content_identity(value: Any) -> str:
    """Project the CLI content tuple into the operational authority contract."""

    if type(value) is str and value:
        return value
    if (
        type(value) is tuple
        and len(value) == 2
        and value[0] == "sha256"
        and type(value[1]) is str
        and len(value[1]) == 64
        and all(character in "0123456789abcdef" for character in value[1])
    ):
        return f"sha256:{value[1]}"
    raise ValueError("binary content identity is not canonical")


def _profiled_finish(
    connector: Any, session: Any, result: Any, pre_seal: Any = None, concrete_promotion: Any = None,
) -> Any:
    """``connector.finish`` を呼ぶ。環境変数
    ``UNKNOWN_TAXONOMY_V2_PROFILE_FINISH_DIR`` が設定されていれば cProfile の
    統計をそのディレクトリへ書く（診断専用、判定には影響しない）。"""
    import os

    extra = {} if pre_seal is None else {"pre_seal": pre_seal}
    if concrete_promotion is not None:
        extra["concrete_promotion"] = concrete_promotion
    profile_dir = os.environ.get("UNKNOWN_TAXONOMY_V2_PROFILE_FINISH_DIR")
    if not profile_dir:
        return connector.finish(
            session, result, case_id=session.identity.result_occurrence_id, **extra
        )
    import cProfile

    profiler = cProfile.Profile()
    profiler.enable()
    try:
        return connector.finish(
            session, result, case_id=session.identity.result_occurrence_id, **extra
        )
    finally:
        profiler.disable()
        try:
            os.makedirs(profile_dir, exist_ok=True)
            profiler.dump_stats(
                os.path.join(
                    profile_dir,
                    f"finish-{session.identity.result_occurrence_id}.pstats",
                )
            )
        except Exception:
            pass


def _attach_boundary_seconds(result: Any, seconds: Dict[str, float]) -> None:
    """authority 境界（session begin / 判定本体 / finish）の所要秒を診断ブロックへ
    残す（Issue #14、署名対象外・fail-open）。"""
    try:
        diagnostics = dict(getattr(result, "diagnostics", None) or {})
        diagnostics["boundary_seconds"] = {
            key: round(float(value), 6) for key, value in seconds.items()
        }
        from scripts.function_tracer_pcode.authority.contracts import VALIDATED_ONCE

        # 0 なら validate-once キャッシュが一度も効いていない（深く不変でない
        # オブジェクトしか無かった）ことを意味する。
        diagnostics["validated_once_entries"] = len(VALIDATED_ONCE)
        result.diagnostics = diagnostics
    except Exception:
        return


def _concrete_pre_seal(checker: Any, result: Any, holder: Dict[str, Any]) -> Any:
    """The concrete evidence producer R as ``finish``'s pre-seal hook (Issue #336, E3 stage 2).

    ``None`` when the checker has no concrete execution configured (the stage does
    not exist: no record, no event).  The producer's record is left in ``holder``
    for the conditional lane after the decision.
    """

    if getattr(checker, "concrete_replay", None) is None:
        return None
    from scripts.function_tracer_pcode.authority.decision.concrete_producer import (
        run_concrete_producer,
    )
    from scripts.function_tracer_pcode.authority.decision.conditional_lane import (
        return_width_parity_inputs,
    )

    def hook(context: Any) -> None:
        started = time.monotonic()
        journal_stage_start("concrete_producer", {"kind": "boundary"})
        try:
            holder["record"] = run_concrete_producer(
                context,
                result=result,
                options=getattr(checker, "concrete_replay", None),
                subjects_factory=getattr(checker, "concrete_replay_subjects", None),
                analyses=getattr(result, "_conditional_lane_analyses", None),
                pair_terminal=not pair_stop_state().allows_semantic_analysis(),
                observation_inputs=return_width_parity_inputs,
            )
        finally:
            holder["seconds"] = time.monotonic() - started
            journal_stage_end("concrete_producer", holder["seconds"], {"kind": "boundary"})

    return hook


def concrete_promotion_setting(checker: Any) -> str:
    """The checker's concrete main promotion setting (Issue #344; ``off`` without R)."""

    options = getattr(checker, "concrete_replay", None)
    setting = getattr(options, "main_promotion", "off") if options is not None else "off"
    return setting if setting in ("off", "on") else "off"


def execution_identity_binding(checker: Any) -> Any:
    """The binding fact of the checker's execution binding column (Issue #348 PR-B).

    ``None`` when the checker was given no column (a run with no binding: the CLI
    by hand, a test).  A column that does not read gives no fact either; the
    classifier then refuses the result, since its records' fact is not its column's.
    """

    from scripts.function_tracer_pcode.authority.decision.execution_binding import (
        BindingRefused,
        identity_binding_fact,
    )

    column = getattr(checker, "execution_binding", None)
    if column is None:
        return None
    try:
        return identity_binding_fact(column)
    except BindingRefused:
        return None


def _concrete_promotion_factory(checker: Any, holder: Dict[str, Any]) -> Any:
    """The promotion authority of R's record, after the seal (Issue #344, E5 PR-B).

    ``None`` with the setting off: the decision is then the stream's alone and
    nothing of this runs.  The derivation contains its own failures as a refused
    judgment (``not_eq_promotion._derive``); a failure before it (no record to read)
    is recorded and judges nothing (the decision is the off one).
    """

    if concrete_promotion_setting(checker) != "on":
        return None
    from scripts.function_tracer_pcode.authority.decision.not_eq_promotion import (
        build_promotion_authority,
    )

    identity_binding = execution_identity_binding(checker)

    def factory(stream: Any, projection: Any) -> Any:
        record = holder.get("record")
        try:
            authority = build_promotion_authority(
                setting="on", stream=stream, projection=projection,
                artifact=getattr(record, "artifact", None),
                identity_binding=identity_binding,
            )
        except (TypeError, ValueError, KeyError, AttributeError) as exc:
            holder["promotion_failure"] = f"{type(exc).__name__}: {exc}"[:300]
            return None
        holder["promotion"] = authority
        return authority

    return factory


def _attach_concrete_promotion(result: Any, checker: Any, holder: Mapping[str, Any], evidence: Any) -> None:
    """The promotion judgment as a diagnostic, and the authority for the contract record."""

    setting = concrete_promotion_setting(checker)
    authority = getattr(getattr(evidence, "pilot_result", None), "concrete_promotion_authority", None)
    result._concrete_promotion = (setting, authority)
    if setting != "on":
        return
    current = dict(getattr(result, "diagnostics", None) or {})
    judgment = authority.judgment.to_json() if authority is not None else None
    current["concrete_promotion"] = {
        "setting": setting,
        "judgment": judgment,
        "authority_digest": authority.digest if authority is not None else None,
        "failure": holder.get("promotion_failure"),
    }
    result.diagnostics = current


def _attach_concrete_producer(result: Any, holder: Mapping[str, Any]) -> None:
    """R's record as a diagnostic of the result (never a verdict input)."""

    record = holder.get("record")
    if record is None:
        return
    current = dict(getattr(result, "diagnostics", None) or {})
    current["concrete_producer"] = dict(record.to_json())
    result.diagnostics = current


def _attach_not_eq_contract(
    result: Any, *, candidate: Any, projection: Any, session: Any, identity_binding: Any = None,
) -> None:
    """Issue #344 (E5): build and attach the NOT_EQ contract column (a record only).

    The builder contains its own failures (typed); the decision, the conditional
    column, the causes and the receipts are already final and are not touched.
    The builder's state is a diagnostic.
    """

    from scripts.function_tracer_pcode.authority.decision.not_eq_contract_producer import (
        build_not_eq_contract,
    )

    column, state = build_not_eq_contract(
        result, candidate=candidate, projection=projection, session=session,
        identity_binding=identity_binding,
    )
    if column is not None:
        result.not_eq_contract = column
    if state.get("state") != "not_not_eq":
        current = dict(getattr(result, "diagnostics", None) or {})
        current["not_eq_contract"] = dict(state)
        result.diagnostics = current
    return state


#: The durable ERROR of a promoted concrete NOT_EQ whose contract record could not be
#: attached (Issue #344 PR-B).  The promotion authority checked the record before the
#: decision (``not_eq_promotion.contract_record_preflight``), so this is an internal
#: failure; the NOT_EQ is not issued without it (fail closed).
PROMOTED_CONTRACT_UNATTACHED = "PROMOTED_CONCRETE_CONTRACT_UNATTACHED"


def _adopted_concrete_not_eq(result: Any, pilot_result: Any) -> bool:
    """A main NOT_EQ that adopted a promoted concrete receipt (Issue #344 PR-B)."""

    from scripts.function_tracer_pcode.authority.decision.decision import DecisiveProofKind

    outcome = getattr(getattr(result, "decision_receipt", None), "outcome", None)
    if getattr(outcome, "value", None) != "NOT_EQ":
        return False
    return any(
        getattr(receipt, "proof_kind", None) is DecisiveProofKind.CONCRETE_COUNTEREXAMPLE
        for receipt in getattr(pilot_result, "decisive_proof_receipts", ()) or ()
    )


def _timed_not_eq_contract(result: Any, boundary_seconds: Dict[str, Any], **kwargs: Any) -> Mapping[str, Any]:
    started = time.monotonic()
    journal_stage_start("not_eq_contract", {"kind": "boundary"})
    state = _attach_not_eq_contract(result, **kwargs)
    boundary_seconds["not_eq_contract"] = time.monotonic() - started
    journal_stage_end("not_eq_contract", boundary_seconds["not_eq_contract"], {"kind": "boundary"})
    return state


def _run_conditional_lane(
    checker: Any, result: Any, *, projection: Any, session: Any = None,
    concrete_record: Any = None, sealed_stream: Any = None,
) -> None:
    """conditional lane を起動し、診断だけ結果へ残す（判定は変えない）。

    lane 自身が fail closed（例外を投げず、条件を満たさなければ列を作らない）
    なので、ここでは呼び出し口を用意して診断を書くだけにする。

    Issue #106 PR-106-0（G4-c）: pair が terminal なら lane を **起動しない**。
    lane は追加の solver query を出す新しい意味解析なので、限界 / deadline で
    打ち切った pair では始めてはいけない。確定処理（`connector.finish`・receipt・
    finalization context）はこれとは別で、stop state に関わらず実行する。
    """

    from scripts.function_tracer_pcode.authority.decision.conditional_lane import (
        run_production_conditional_lane,
    )

    from scripts.function_tracer_pcode.authority.lifecycle.production_signals import (
        COUNTEREXAMPLE_COMMITTED_STOP,
    )

    # lane は signal scope の外（確定処理の後）で走るので、commit の記録は pair の session から読む。
    stop_reason = semantic_analysis_stop_reason(session)
    # Issue #336 (E3 stage 2, D3): a committed pair issues from the concrete evidence R
    # produced before the decision; the external-callee lane (new semantic analysis) stays stopped
    committed = stop_reason == COUNTEREXAMPLE_COMMITTED_STOP
    # Issue #336 (E3 stage 2): only a checker with concrete execution passes R's record
    concrete_kwargs = {} if concrete_record is None and not committed else {
        "concrete_record": concrete_record, "sealed_stream": sealed_stream, "external_lane": not committed,
    }
    if concrete_promotion_setting(checker) == "on":
        # Issue #344 (E5 PR-B): the contradiction classification decides the column only on
        concrete_kwargs["main_promotion"] = "on"
    if stop_reason is None or (committed and concrete_record is not None):
        diagnostics = run_production_conditional_lane(
            result,
            projection=projection,
            analyses=getattr(result, "_conditional_lane_analyses", None),
            input_correspondence_factory=getattr(
                result, "_conditional_lane_input_correspondence_factory", None
            ),
            observation_policy=getattr(checker, "external_call_effect_policy", None),
            solver_runner=getattr(checker, "solver_runner", None),
            timeout=getattr(checker, "timeout", None),
            debug=bool(getattr(checker, "debug", False)),
            **concrete_kwargs,
        )
        if committed and isinstance(diagnostics, Mapping):
            diagnostics = {**diagnostics, "skipped_external_lane": stop_reason}
        elif committed:
            # R left nothing the lane could issue from: the lane did not run (as before E3 stage 2)
            diagnostics = {"skipped": stop_reason, "pair_stop_state": pair_stop_state().value}
    else:
        # pair が terminal（G4-c）か、安全な counterexample を commit 済み（#130 S3 / A-5）。
        diagnostics = {
            "skipped": stop_reason,
            "pair_stop_state": pair_stop_state().value,
        }
    if diagnostics is None:
        return
    try:
        current = dict(getattr(result, "diagnostics", None) or {})
        current["conditional_lane"] = diagnostics
        result.diagnostics = current
    except Exception:
        return


def _pair_identity(
    checker: Any,
    function_name1: str,
    function_name2: str,
    kwargs: Dict[str, Any],
) -> tuple:
    """pair 1 件を指す identity（台帳の共有条件の片方）。

    `execution_payload` が pilot session を作るときに使う入力と同じものを並べる
    （F-24）。session identity ともう片方の条件になるので、別 binary / 別関数の
    入れ子実行（preflight 経由など）は別の台帳になる。
    """
    content = getattr(checker, "_active_binary_content_identities", (None, None))
    return (
        kwargs.get("binary1_id"),
        kwargs.get("binary2_id"),
        content[0],
        content[1],
        function_name1,
        function_name2,
    )


def _session_identity(session: Any) -> Any:
    if session is None:
        return None
    return getattr(getattr(session, "identity", None), "result_occurrence_id", None)


def _run_legacy_with_pair_gate(
    checker: Any,
    program1: Any,
    program2: Any,
    function_name1: str,
    function_name2: str,
    kwargs: Dict[str, Any],
) -> Any:
    """legacy workflow を呼び、限界 / 内部バグを pair 単位で結果化する（G4-a / G5）。

    G3（`checker.workflow`）が受け損ねた例外 — workflow の外で投げられたもの —
    をここで受け、同じ規則で結果にする。正常に返った結果についても、台帳に未解消
    の失敗があるのに EQ / NOT_EQ になっていないかを確かめる。

    最後に G4-b（出力の準備）を通す。`connector.finish` より前なので、出力が
    予算に収まらない pair は receipt を発行する前に reason 付き UNKNOWN になる。
    """
    started = time.time()
    names = dict(
        function_name1=function_name1,
        function_name2=function_name2,
        binary1_name=binary_display_name(program1, "binary1"),
        binary2_name=binary_display_name(program2, "binary2"),
    )
    try:
        result = _run_legacy_check_from_binaries(
            checker,
            program1,
            program2,
            function_name1,
            function_name2,
            **kwargs,
        )
        # Issue #106 PR-106-A: 解析の完了点。ここで期限を過ぎていれば、得られた結果
        # （EQ / NOT_EQ を含む）を採らず G5 で deadline の限界として結果化する。
        deadline_checkpoint(ANALYSIS_COMPLETE_STAGE)
    except AnalysisFailureError as exc:  # G5
        failure_result = pair_failure_result_for_exception(
            checker, exc, start_time=started, **names,
        )
        if failure_result is None:  # 台帳にも型にも根拠が無い: 従来どおり上へ
            raise
        result = failure_result
    else:
        result = apply_pair_failure_gate(  # G4-a
            checker,
            result,
            function_name1=function_name1,
            function_name2=function_name2,
            start_time=started,
        )
    # 出力の準備は確定処理（期限で止めない。failure の結果化は `checker.pair_execution` が
    # 自分で確定処理の区間を張る）
    with deadline_finalization():
        result = prepare_pair_output(  # G4-b
            checker,
            result,
            function_name1=function_name1,
            function_name2=function_name2,
            start_time=started,
            save_formula=bool(kwargs.get("save_formula", False)),
        )
    return result


def run_check_from_binaries_with_v2_pilot(
    checker: Any,
    program1: Any,
    program2: Any,
    function_name1: str,
    function_name2: str,
    **kwargs: Any,
) -> Any:
    connector = getattr(checker, "v2_dual_write_pilot_connector", None)
    pair_identity = _pair_identity(checker, function_name1, function_name2, kwargs)
    if connector is None:
        # pilot 無しの legacy 経路。台帳の scope は同じように張る（限界は帰属
        # できないので `limitation_unattributed` の ERROR になる = fail-closed）。
        with pair_failure_scope(pair_identity, None), budget_policy_scope(
            getattr(checker, "budget_policy", None)
        ), condition_cache_scope(), condition_metrics_scope():
            return _run_legacy_with_pair_gate(
                checker, program1, program2,
                function_name1, function_name2, kwargs,
            )
    execution_payload = {
        "binary1_id": kwargs.get("binary1_id"),
        "binary2_id": kwargs.get("binary2_id"),
        "binary1_content_identity": getattr(
            checker, "_active_binary_content_identities", (None, None)
        )[0],
        "binary2_content_identity": getattr(
            checker, "_active_binary_content_identities", (None, None)
        )[1],
        "function_name1": function_name1,
        "function_name2": function_name2,
        "observation_contract_id": checker.observation_contract.contract_id,
    }
    boundary_seconds: Dict[str, float] = {}
    begin_started = time.monotonic()
    try:
        session = connector.begin(execution_payload)
    except Exception as exc:
        from scripts.function_tracer_pcode.smt import ParallelResult
        from scripts.function_tracer_pcode.checker.result import EquivalenceResult

        result_occurrence_id = "startup-error-" + authority_digest(
            execution_payload
        )[:32]
        result = EquivalenceResult(
            is_equivalent=None,
            function1_name=function_name1,
            function2_name=function_name2,
            binary1_name=(
                program1.getName() if hasattr(program1, "getName") else "binary1"
            ),
            binary2_name=(
                program2.getName() if hasattr(program2, "getName") else "binary2"
            ),
            solver_results=ParallelResult(results=[]),
            error_message="V2_EXECUTION_AUTHORITY_STARTUP_INVALID",
            failure_status="strategy_exception",
            failure_message=str(exc),
        )
        attach_canonical_decision(
            result,
            issue_infrastructure_error_decision(
                result_occurrence_id=result_occurrence_id,
                error_kind="V2_EXECUTION_AUTHORITY_STARTUP_INVALID",
                error_artifact_digest=authority_digest({
                    "result_occurrence_id": result_occurrence_id,
                    "exception_type": type(exc).__name__,
                    "message": str(exc),
                }),
            ),
        )
        from scripts.function_tracer_pcode.authority.decision.canonical_result import (
            attach_durable_error_finalization,
        )
        attach_durable_error_finalization(
            result,
            execution_payload=execution_payload,
            error_kind="V2_EXECUTION_AUTHORITY_STARTUP_INVALID",
            error_artifact_digest=authority_digest({
                "result_occurrence_id": result_occurrence_id,
                "exception_type": type(exc).__name__,
                "message": str(exc),
            }),
        )
        return result
    operational_factory_resolver = getattr(
        session.domain_signal_encoder,
        "operational_authority_factory_for_session",
        None,
    )
    if callable(operational_factory_resolver):
        operational_factory = operational_factory_resolver(session)
        if operational_factory is not None:
            content_identities = getattr(
                checker, "_active_binary_content_identities", (None, None)
            )
            session.domain_signal_state[
                "operational_program_binary_identities"
            ] = {
                id(program1): _operational_binary_content_identity(
                    content_identities[0]
                ),
                id(program2): _operational_binary_content_identity(
                    content_identities[1]
                ),
            }
    previous_session = getattr(checker, "_active_v2_dual_write_pilot_session", None)
    previous_emit = getattr(checker, "emit_v2_dual_write_pilot_event", None)
    previous_terminalize = getattr(
        checker, "terminalize_v2_dual_write_pilot_timeout", None
    )
    checker._active_v2_dual_write_pilot_session = session
    checker.emit_v2_dual_write_pilot_event = session.emit
    checker.terminalize_v2_dual_write_pilot_timeout = session.terminalize
    boundary_seconds["session_begin"] = time.monotonic() - begin_started
    # Issue #106 PR-106-0: pair の実行制御 scope。`connector.begin` が成功して
    # から `return result` までを覆う（初回解析・phase・再帰 check・finish・
    # reconciliation・conditional lane・finalization context）。既存の `finally`
    # が session を戻すのと同じ場所で閉じたいので、`with` を 1 つ増やして本体
    # 全体を字下げし直すのではなく `ExitStack` で lifetime を合わせる。
    pair_scope = ExitStack()
    try:
        pair_scope.enter_context(
            pair_failure_scope(pair_identity, _session_identity(session))
        )
        pair_scope.enter_context(
            budget_policy_scope(getattr(checker, "budget_policy", None))
        )
        # Issue #105 PR-105-A: 条件簡約・条件 oracle の cache と計測の寿命も pair 単位
        # （次の pair へ意味の状態も数も持ち越さない）。
        pair_scope.enter_context(condition_cache_scope())
        pair_scope.enter_context(condition_metrics_scope())
        check_started = time.monotonic()
        with production_signal_scope(session):
            result = _run_legacy_with_pair_gate(
                checker, program1, program2,
                function_name1, function_name2, kwargs,
            )
        boundary_seconds["check_body"] = time.monotonic() - check_started
        _attach_boundary_seconds(result, boundary_seconds)
        if getattr(result, "error_message", None):
            session.closed = True
            with deadline_finalization():
                error_artifact = _issue_legacy_boundary_error(session, result)
            error_kind = error_artifact.error_kind.value
            error_artifact_digest = error_artifact.artifact_digest
            result.v2_legacy_error_authority = error_artifact
            attach_canonical_decision(
                result,
                issue_infrastructure_error_decision(
                    result_occurrence_id=session.identity.result_occurrence_id,
                    error_kind=error_kind,
                    error_artifact_digest=error_artifact_digest,
                ),
            )
            from scripts.function_tracer_pcode.authority.decision.canonical_result import (
                attach_durable_error_finalization,
            )
            attach_durable_error_finalization(
                result,
                execution_payload=execution_payload,
                error_kind=error_kind,
                error_artifact_digest=error_artifact_digest,
            )
            result.v2_dual_write_pilot = {
                "status": "CANONICAL_ERROR",
                "non_authoritative_shadow": False,
            }
            return result
        # Issue #124: `finish` は authority finalize だけではない。内訳を分けて
        # 残し、`finish` 全体を authority 固有コストと読めないようにする。
        # 既存 key `finish` は後方互換のためそのまま全区間を保持する。
        finish_started = time.monotonic()
        boundary_seconds["authority_finalize"] = 0.0
        boundary_seconds["conditional_lane"] = 0.0
        authority_finalize_started = time.monotonic()
        journal_stage_start("authority_finalize", {"kind": "boundary"})
        concrete_holder: Dict[str, Any] = {}
        # Issue #336 (E3 stage 2): R runs inside finish, before the decision (only when the
        # checker has concrete execution configured; otherwise finish is called as before)
        concrete_hook = _concrete_pre_seal(checker, result, concrete_holder)
        finish_extra = {} if concrete_hook is None else {"pre_seal": concrete_hook}
        # Issue #344 (E5 PR-B): the promotion of R's record (``None`` with the setting off)
        promotion_factory = (
            _concrete_promotion_factory(checker, concrete_holder) if concrete_hook is not None else None
        )
        if promotion_factory is not None:
            finish_extra["concrete_promotion"] = promotion_factory
        try:
            # Issue #106 PR-106-A: authority の確定は期限で止めない（確定した判定を捨てない）
            with deadline_finalization():
                evidence = _profiled_finish(connector, session, result, **finish_extra)
        except Exception as exc:
            boundary_seconds["authority_finalize"] = (
                time.monotonic() - authority_finalize_started
            )
            journal_stage_end(
                "authority_finalize",
                boundary_seconds["authority_finalize"],
                {"kind": "boundary", "raised": True},
            )
            # 判定は ERROR へ落ちるが、原因はログ（stderr）に残す。
            import sys
            import traceback

            print(
                "[ProductionBoundary] connector.finish raised "
                f"{type(exc).__name__}: {exc}",
                file=sys.stderr,
            )
            traceback.print_exc(file=sys.stderr)
            if session.phase7_runtime is not None:
                result.legacy_unknown_reasons = list(
                    getattr(result, "unknown_reasons", ()) or ()
                )
                result.unknown_reasons = []
                result.unknown_recovery_actions = []
                result.error_message = "V2_PROJECTION_AUTHORITY_INVALID"
                result.failure_status = "canonical_projection_exception"
                result.failure_message = f"{type(exc).__name__}: {exc}"
            result_occurrence_id = session.identity.result_occurrence_id
            error_artifact_digest = authority_digest({
                "result_occurrence_id": result_occurrence_id,
                "error_kind": type(exc).__name__,
                "error_message": str(exc),
            })
            attach_canonical_decision(
                result,
                issue_infrastructure_error_decision(
                    result_occurrence_id=result_occurrence_id,
                    error_kind="V2_PROJECTION_AUTHORITY_INVALID",
                    error_artifact_digest=error_artifact_digest,
                ),
            )
            from scripts.function_tracer_pcode.authority.decision.canonical_result import (
                attach_durable_error_finalization,
            )
            attach_durable_error_finalization(
                result,
                execution_payload=execution_payload,
                error_kind="V2_PROJECTION_AUTHORITY_INVALID",
                error_artifact_digest=error_artifact_digest,
            )
            result.v2_dual_write_pilot = {
                "non_authoritative_shadow": True,
                "status": "SHADOW_EVIDENCE_INCOMPLETE",
                "error_kind": type(exc).__name__,
            }
        else:
            boundary_seconds["authority_finalize"] = (
                time.monotonic() - authority_finalize_started
            )
            journal_stage_end(
                "authority_finalize",
                boundary_seconds["authority_finalize"],
                {"kind": "boundary", "raised": False},
            )
            result._v2_dual_write_evidence = evidence
            result.v2_dual_write_pilot = dict(evidence.to_dict())
            _attach_concrete_promotion(result, checker, concrete_holder, evidence)
            candidate_receipt, reconciliation_error = (
                _reconcile_legacy_and_canonical_candidate(
                    session=session,
                    legacy_outcome=(
                        evidence.pilot_result.legacy_outcome_after
                    ),
                    candidate_receipt=(
                        evidence.pilot_result.candidate.decision_receipt
                    ),
                )
            )
            if reconciliation_error is not None:
                result.error_message = reconciliation_error
                result.failure_status = "canonical_decisive_disagreement"
            attach_canonical_decision(result, candidate_receipt)
            result.v2_dual_write_pilot["non_authoritative_shadow"] = False
            result.v2_dual_write_pilot["status"] = "CANONICAL_AUTHORITY"
            contract_kwargs = dict(
                candidate=evidence.pilot_result.candidate,
                projection=evidence.pilot_result.reduction.projection,
                session=session,
                identity_binding=execution_identity_binding(checker),
            )
            promoted_contract = None
            if reconciliation_error is None and _adopted_concrete_not_eq(result, evidence.pilot_result):
                # Issue #344 PR-B: a promoted concrete NOT_EQ is issued only with its contract
                # record.  The authority built it before the decision (``contract_record_preflight``);
                # it is built here before anything else of the decided pair is attached, and a
                # failure (internal, binding mismatch, over bound) supersedes the receipt with a
                # durable ERROR, as a reconciliation error does.  The record binds the receipt and
                # the authority; neither binds the record (no circular digest).
                promoted_contract = _timed_not_eq_contract(result, boundary_seconds, **contract_kwargs)
            if reconciliation_error is not None:
                from scripts.function_tracer_pcode.authority.decision.canonical_result import (
                    attach_durable_error_finalization,
                )
                attach_durable_error_finalization(
                    result,
                    execution_payload=execution_payload,
                    error_kind="canonical_decisive_disagreement",
                    error_artifact_digest=authority_digest({
                        "result_occurrence_id": session.identity.result_occurrence_id,
                        "reconciliation_error": reconciliation_error,
                    }),
                )
            elif promoted_contract is not None and (
                promoted_contract.get("state") != "attached" or getattr(result, "not_eq_contract", None) is None
            ):
                from scripts.function_tracer_pcode.authority.decision.canonical_result import (
                    attach_durable_error_finalization,
                )

                result.not_eq_contract = None
                result.error_message = PROMOTED_CONTRACT_UNATTACHED
                result.failure_status = "promoted_concrete_contract_unattached"
                attach_durable_error_finalization(
                    result,
                    execution_payload=execution_payload,
                    error_kind=PROMOTED_CONTRACT_UNATTACHED,
                    error_artifact_digest=authority_digest({
                        "result_occurrence_id": session.identity.result_occurrence_id,
                        "decision_receipt_digest": evidence.pilot_result.candidate.decision_receipt.receipt_digest,
                        "not_eq_contract": dict(promoted_contract),
                    }),
                )
            else:
                attach_canonical_relations(
                    result, evidence.pilot_result.reduction.projection
                )
                # Issue #325: the row-by-row obligation scope the decision used.
                scope_record = getattr(
                    evidence.pilot_result.candidate, "obligation_scope", None
                )
                if scope_record is not None:
                    attach_obligation_scope(result, scope_record)
                # Issue #344 (E5 PR-B): the classification the main decision applied
                # (an EQ_CLOSURE / concrete pair; unreachable while promotion requires
                # NO_EQ_SIDE_EVIDENCE, recorded whenever it is applied)
                main_contradiction = getattr(evidence.pilot_result.candidate, "contradiction", None)
                if main_contradiction is not None:
                    from scripts.function_tracer_pcode.authority.decision.production_cutover import (
                        attach_contradiction_record,
                    )

                    attach_contradiction_record(
                        result, lane="UNCONDITIONAL", applied=True, classification=main_contradiction,
                    )
                # Issue #20 PR-20-B3: 無条件 DecisionReceipt が確定したあと、
                # UNKNOWN のときだけ conditional lane を回す。conditional 列は
                # 別列で、is_equivalent / final_outcome / exit code は動かない。
                conditional_lane_started = time.monotonic()
                journal_stage_start("conditional_lane", {"kind": "boundary"})
                _run_conditional_lane(
                    checker,
                    result,
                    projection=evidence.pilot_result.reduction.projection,
                    session=session,
                    # Issue #336 (E3 stage 2): R's record and the stream it must be in
                    **({} if concrete_hook is None else {
                        "concrete_record": concrete_holder.get("record"),
                        "sealed_stream": getattr(evidence.pilot_result, "sealed_event_stream", None),
                    }),
                )
                boundary_seconds["conditional_lane"] = (
                    time.monotonic() - conditional_lane_started
                )
                journal_stage_end(
                    "conditional_lane",
                    boundary_seconds["conditional_lane"],
                    {"kind": "boundary"},
                )
                # Issue #344 (E5): the NOT_EQ contract record of every NOT_EQ (main or
                # conditional).  Written after both columns are final; never a decision input
                # (a promoted main NOT_EQ's record was built above, before the attachments).
                if promoted_contract is None:
                    _timed_not_eq_contract(result, boundary_seconds, **contract_kwargs)
                # The CLI owns the final serialized payload (including binary
                # content identities and timing).  Preserve exact issuer-owned
                # objects here and seal the bundle only after that payload is
                # complete; sealing this earlier produced durable null
                # identities that no later digest rebound could repair.
                result._canonical_finalization_context = (evidence, session)
        # Issue #336 (E3 stage 2): R's record (it ran inside ``authority_finalize``)
        _attach_concrete_producer(result, concrete_holder)
        if "seconds" in concrete_holder:
            boundary_seconds["concrete_producer"] = concrete_holder["seconds"]
        boundary_seconds["finish"] = time.monotonic() - finish_started
        # 残差 = finalization context の設置・例外処理・reconciliation など、
        # authority finalize でも conditional lane でもない区間。
        boundary_seconds["finish_other"] = max(
            0.0,
            boundary_seconds["finish"]
            - boundary_seconds["authority_finalize"]
            - boundary_seconds["conditional_lane"],
        )
        # Issue #344: ``not_eq_contract`` (the contract record) is a part of
        # ``finish_other``, reported apart; the existing split is unchanged.
        _attach_boundary_seconds(result, boundary_seconds)
        return result
    finally:
        pair_scope.close()
        if previous_session is None:
            del checker._active_v2_dual_write_pilot_session
        else:
            checker._active_v2_dual_write_pilot_session = previous_session
        if previous_emit is None:
            del checker.emit_v2_dual_write_pilot_event
        else:
            checker.emit_v2_dual_write_pilot_event = previous_emit
        if previous_terminalize is None:
            del checker.terminalize_v2_dual_write_pilot_timeout
        else:
            checker.terminalize_v2_dual_write_pilot_timeout = previous_terminalize
