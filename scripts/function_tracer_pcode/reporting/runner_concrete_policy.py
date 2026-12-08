# -*- coding: utf-8 -*-
"""runner の具体実行の設定（段と予算）の解決（Issue #323, C4）。

runner（Eq / Neq の matrix、固定 subset）が pair へ渡す具体実行の設定を **1 箇所で** 解決する。
規則はここにだけあり、shell 側は `validation_resolve_concrete_policy`
（`scripts/validation_matrix_common.sh`）からこの module を呼ぶだけにする。

============================ =========================================================================
入力                         規則
============================ =========================================================================
`EQBENCH_CONCRETE_STAGES`    段の集合。``witness_replay``（SAT witness の再生、#18 C2）を ``,`` で並べる。
                             ``none`` で無効。未指定・空は既定（``witness_replay`` = CLI の既定と同じ）。
                             段の名前の表は `checker.concrete_replay.CONCRETE_STAGES`（C5 はそこへ足す）
`EQBENCH_CONCRETE_BUDGET`    1 pair の具体実行の予算（秒、正）。未指定・空は既定（CLI の既定 60）
解析の期限                   `runner_timeout_policy` が解決した `analysis_timeout_enabled`
============================ =========================================================================

* 具体実行は解析の期限の中でだけ走る（`authority.decision.concrete_producer` の予算: 期限の残りから予約を引いた値を超えない）。
  期限が無いとき、段を **明示的に** 要求していれば `ConcretePolicyError`（runner は pair を始めずに
  exit 1）。既定のままなら有効な段は無し（``no_analysis_deadline``）として記録し、警告を出す。
* 記録と identity は **実際に有効な** 値で作る。有効な段が無ければ CLI には無効の flag を渡し、
  予算は ``0`` と記録する（期限なしの要求 on は off と同じ計算なので、同じ identity になる）。
* 値の書式（秒）は `runner_timeout_policy.parse_seconds` と同じ規則（CLI と共有）。

記録（`manifest_fields`）: run manifest / subset manifest へ書く key の唯一の一覧。
`concrete_stages` と `concrete_budget` は解析の設定の identity（`execution_receipt` の
analysis config v6）にも入る。

Issue #348（E6、identity v7）: 実効の段の計画（`concrete.stage_plan`: 段・mode・early exit・
予算・予約の規則・上限・入力生成規則）、昇格の設定、判定契約の記述子
（`authority.decision.decision_contract`）を `identity_fields` で run manifest に書き、
analysis config v7 がそれを読む。pair の子には、計画の引数・昇格の設定と、それらから作った
execution binding の digest（`--concrete-execution-binding`）を渡す。子は自分で binding を
作り直して照合し、分類器は署名する pair target の binding と照合する。runner が記述子を読めない
（install の Ghidra の版が読めない）ときは ``concrete_decision_contract_available=0`` と記録して
警告する。その binding で起動された子は、自分の binding と一致しないので結果を出さずに終わる
（照合の正本は子と分類器。runner はそれを先取りしない）。

結果の契約の宣言（`result_contract_fields`、Issue #344）: この code が NOT_EQ に書く契約記録の版を、
pair を始める **前に** run manifest へ書く（``result_contract_not_eq``）。評価レポートは、結果の中身
（列の有無）からではなくこの宣言から「契約を持つべき run か」を決める。列が全件欠けた新しい run を、
契約の無い古い run と取り違えないため。解析の設定の identity には入らない（記録の版であって、計算の
設定ではない）。
"""

from __future__ import annotations

import argparse
import sys
from dataclasses import dataclass
from decimal import Decimal
from typing import Any, Dict, Optional, Sequence, Tuple

from scripts.function_tracer_pcode.checker.concrete_replay import (
    CONCRETE_STAGES,
    INACTIVE_NO_ANALYSIS_DEADLINE,
    INACTIVE_NOT_REQUESTED,
    STAGE_WITNESS_REPLAY,
)
from scripts.function_tracer_pcode.reporting.runner_timeout_policy import (
    TimeoutPolicyError,
    parse_seconds,
    seconds_text,
)

STAGES_VARIABLE = "EQBENCH_CONCRETE_STAGES"
BUDGET_VARIABLE = "EQBENCH_CONCRETE_BUDGET"
#: Issue #344 (E5 PR-B): the concrete main promotion setting of a run
PROMOTION_VARIABLE = "EQBENCH_CONCRETE_MAIN_PROMOTION"

#: 段なしの綴り（空文字列は「未指定」なので、無効は明示的にこう書く）
NO_STAGES = "none"
#: 既定（CLI の既定と同じ: SAT witness の再生が有効、予算 60 秒）
DEFAULT_STAGES = STAGE_WITNESS_REPLAY
DEFAULT_BUDGET = "60"
#: 有効な段が無いときに記録する予算
NO_BUDGET = "0"

#: run manifest の key。並びは manifest に書く順。
KEY_STAGES_REQUESTED = "concrete_stages_requested"
KEY_BUDGET_REQUESTED = "concrete_budget_requested"
KEY_STAGES = "concrete_stages"
KEY_BUDGET = "concrete_budget"
KEY_INACTIVE_REASON = "concrete_inactive_reason"
MANIFEST_KEYS: Tuple[str, ...] = (
    KEY_STAGES_REQUESTED,
    KEY_BUDGET_REQUESTED,
    KEY_STAGES,
    KEY_BUDGET,
    KEY_INACTIVE_REASON,
)
#: 具体実行の主判定への昇格の設定の key（run manifest。runner は ``off`` しか書かない）
KEY_MAIN_PROMOTION = "concrete_main_promotion"
PROMOTION_KEYS: Tuple[str, ...] = (KEY_MAIN_PROMOTION,)
#: runner が ``on`` を拒否する理由（Issue #344、計画 v2 §4.4 の 3 区別）。Issue #348 で設定は
#: execution identity（analysis config v7・execution binding）に入ったが、それだけでは on を
#: 許可しない。
PROMOTION_ON_REFUSAL = (
    f"{PROMOTION_VARIABLE}=on is refused before any pair runs. The promotion setting is part "
    "of the run's execution identity (Issue #348), but an evaluation run with promotion on "
    "starts only after every start condition of the concrete-execution plan v2.3 §3.2 holds "
    "and the user approves that run; production promotion is E7. Use off (the default)."
)

#: Issue #348: analysis config v7 の項目（run manifest の key も同じ名前）
KEY_EXECUTION_MODE = "concrete_execution_mode"
KEY_RUN_TIME_LIMIT = "concrete_run_time_limit_seconds"
KEY_STEP_LIMIT = "concrete_step_limit"
KEY_RESERVE_RULE = "concrete_reserve_rule"
KEY_EARLY_EXIT_RULE = "concrete_early_exit_rule"
KEY_INPUT_GENERATION_RULES = "concrete_input_generation_rules"
KEY_STAGE_PLAN_DIGEST = "concrete_stage_plan_digest"
KEY_DECISION_CONTRACT_DIGEST = "concrete_decision_contract_digest"
KEY_PREMISE_MANIFEST_DIGEST = "research_premise_manifest_digest"
#: 記述子のすべての部品が読めたか（``1`` / ``0``。identity ではなく、実 run の可否の記録）
KEY_DECISION_CONTRACT_AVAILABLE = "concrete_decision_contract_available"
IDENTITY_KEYS: Tuple[str, ...] = (
    KEY_EXECUTION_MODE,
    KEY_RUN_TIME_LIMIT,
    KEY_STEP_LIMIT,
    KEY_RESERVE_RULE,
    KEY_EARLY_EXIT_RULE,
    KEY_INPUT_GENERATION_RULES,
    KEY_STAGE_PLAN_DIGEST,
    KEY_DECISION_CONTRACT_DIGEST,
    KEY_PREMISE_MANIFEST_DIGEST,
    KEY_DECISION_CONTRACT_AVAILABLE,
)
#: 子へ binding の期待値を渡す flag
BINDING_FLAG = "--concrete-execution-binding"
PROMOTION_FLAG = "--concrete-main-promotion"

#: 結果の契約の宣言の key（run manifest。`MANIFEST_KEYS` = 設定とは別）
KEY_RESULT_CONTRACT_NOT_EQ = "result_contract_not_eq"
#: Issue #348 PR-B: the identity binding protocol of the records (each NOT_EQ contract
#: record then carries the result's binding fact; a tree without it is written before)
KEY_RESULT_CONTRACT_IDENTITY_BINDING = "result_contract_identity_binding"
RESULT_CONTRACT_KEYS: Tuple[str, ...] = (KEY_RESULT_CONTRACT_NOT_EQ, KEY_RESULT_CONTRACT_IDENTITY_BINDING)

#: 有効な段があるときの ``concrete_inactive_reason``
ACTIVE = "active"

#: 段ごとの CLI の flag（有効なとき / 無効のとき）。段を足すときはここにも足す。
_WITNESS_REPLAY_BUDGET_FLAG = "--concrete-replay-budget"
_WITNESS_REPLAY_OFF_FLAG = "--no-concrete-replay"


def result_contract_fields() -> Dict[str, str]:
    """この code が結果に書く契約の版（Issue #344: NOT_EQ の契約記録。Issue #348 PR-B: 記録が
    持つ binding の事実の protocol）。"""

    from scripts.function_tracer_pcode.authority.decision.decision_contract import IDENTITY_BINDING_PROTOCOL
    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import NOT_EQ_CONTRACT_VERSION

    return {
        KEY_RESULT_CONTRACT_NOT_EQ: NOT_EQ_CONTRACT_VERSION,
        KEY_RESULT_CONTRACT_IDENTITY_BINDING: IDENTITY_BINDING_PROTOCOL,
    }


class ConcretePolicyError(ValueError):
    """runner の具体実行の設定が不正・不整合（runner は pair を始めずに exit 1 する）。"""


def parse_stages(raw: str) -> Tuple[str, ...]:
    """``witness_replay`` / ``none`` / ``a,b`` を、登録表の順の段の組にする。

    空白・空の要素・重複・未知の段・``none`` と段の混在は拒む（綴りを推測しない）。
    """

    if raw == NO_STAGES:
        return ()
    names = raw.split(",")
    unknown = [name for name in names if name not in CONCRETE_STAGES]
    if not raw or unknown:
        raise ConcretePolicyError(
            f"{STAGES_VARIABLE} must be {NO_STAGES!r} or a comma-separated list of "
            f"{', '.join(CONCRETE_STAGES)}: {raw!r}"
        )
    if len(set(names)) != len(names):
        raise ConcretePolicyError(f"{STAGES_VARIABLE} names a stage twice: {raw!r}")
    return tuple(stage for stage in CONCRETE_STAGES if stage in names)


def stages_text(stages: Sequence[str]) -> str:
    """記録・identity の段の綴り（登録表の順、``,`` 区切り。空は ``none``）。"""

    return ",".join(stages) if stages else NO_STAGES


@dataclass(frozen=True)
class RunnerConcretePolicy:
    """解決済みの runner の具体実行の設定。"""

    requested_stages: Tuple[str, ...]
    requested_budget: Decimal
    stages: Tuple[str, ...]
    inactive_reason: Optional[str]

    @property
    def budget(self) -> Decimal:
        """有効な予算（有効な段が無ければ 0）。"""
        return self.requested_budget if self.stages else Decimal(0)

    def cli_args(self) -> Tuple[str, ...]:
        """pair の CLI へ足す引数（段ごとに、有効ならその設定、無効なら無効の flag）。"""

        args = []
        if STAGE_WITNESS_REPLAY in self.stages:
            args += [_WITNESS_REPLAY_BUDGET_FLAG, seconds_text(self.budget)]
        else:
            args.append(_WITNESS_REPLAY_OFF_FLAG)
        return tuple(args)

    def stage_plan(self):
        """The effective stage plan (``concrete.stage_plan``, Issue #348)."""

        from scripts.function_tracer_pcode.concrete.stage_plan import build_stage_plan

        return build_stage_plan(stages=self.stages, budget_seconds=self.budget)

    def manifest_fields(self) -> Dict[str, str]:
        return {
            KEY_STAGES_REQUESTED: stages_text(self.requested_stages),
            KEY_BUDGET_REQUESTED: seconds_text(self.requested_budget),
            KEY_STAGES: stages_text(self.stages),
            KEY_BUDGET: seconds_text(self.budget) if self.stages else NO_BUDGET,
            KEY_INACTIVE_REASON: self.inactive_reason or ACTIVE,
        }


@dataclass(frozen=True)
class RunnerConcreteIdentity:
    """The v7 identity a run launches its pairs with (Issue #348)."""

    plan: Any
    main_promotion: str
    contract: Any
    binding_digest: str

    def identity_fields(self) -> Dict[str, str]:
        """Run manifest lines read by analysis config v7 (plus the availability row)."""

        plan = self.plan
        return {
            KEY_EXECUTION_MODE: plan.mode,
            KEY_RUN_TIME_LIMIT: plan.run_time_limit_seconds,
            KEY_STEP_LIMIT: str(plan.step_limit),
            KEY_RESERVE_RULE: plan.reserve_rule,
            KEY_EARLY_EXIT_RULE: plan.early_exit_rule,
            KEY_INPUT_GENERATION_RULES: plan.input_generation_rules,
            KEY_STAGE_PLAN_DIGEST: plan.digest,
            KEY_DECISION_CONTRACT_DIGEST: self.contract.digest,
            KEY_PREMISE_MANIFEST_DIGEST: self.contract.premise_manifest_digest,
            KEY_DECISION_CONTRACT_AVAILABLE: "1" if self.contract.available else "0",
        }

    def cli_args(self) -> Tuple[str, ...]:
        """What the pair child needs to rebuild and check the binding."""

        return (PROMOTION_FLAG, self.main_promotion, BINDING_FLAG, self.binding_digest)


def resolve_runner_concrete_identity(
    policy: "RunnerConcretePolicy", main_promotion: str, *, contract: Any = None,
) -> RunnerConcreteIdentity:
    """The plan, promotion setting and decision contract of a run, and their binding."""

    from scripts.function_tracer_pcode.authority.decision.decision_contract import (
        production_decision_contract,
    )
    from scripts.function_tracer_pcode.authority.decision.execution_binding import (
        build_execution_binding,
    )

    plan = policy.stage_plan()
    contract = production_decision_contract() if contract is None else contract
    binding = build_execution_binding(plan=plan, main_promotion=main_promotion, contract=contract)
    return RunnerConcreteIdentity(plan, main_promotion, contract, binding.digest)


def resolve_main_promotion(raw: Optional[str]) -> str:
    """runner の昇格の設定（Issue #344 E5 PR-B）: 未指定・空・``off`` は ``off``、``on`` は拒否。

    ``on`` を受け付けるのは、E6 で設定が identity に入り、on の評価の開始条件（v2.3 §3.2）と
    ユーザーの承認が揃ったとき（評価用の run に限る）。それまでは実行の前に
    `ConcretePolicyError`（runner は pair を始めずに exit 1）。綴りは推測しない。
    """

    value = raw or "off"
    if value == "off":
        return "off"
    if value == "on":
        raise ConcretePolicyError(PROMOTION_ON_REFUSAL)
    raise ConcretePolicyError(f"{PROMOTION_VARIABLE} must be 'off' or 'on': {raw!r}")


def resolve_runner_concrete_policy(
    *,
    stages: Optional[str],
    budget: Optional[str],
    analysis_timeout_enabled: bool,
) -> Tuple[RunnerConcretePolicy, Optional[str]]:
    """runner の具体実行の設定の **唯一の** 解決と検証。

    返り値は ``(設定, 警告)``。警告は既定の段が期限なしで無効になったときだけ（runner は
    stderr に出して続ける）。不正・不整合は `ConcretePolicyError`。
    """

    explicit = bool(stages)
    requested = parse_stages(stages if explicit else DEFAULT_STAGES)
    try:
        requested_budget = parse_seconds(budget or DEFAULT_BUDGET, variable=BUDGET_VARIABLE)
    except TimeoutPolicyError as exc:
        raise ConcretePolicyError(str(exc)) from exc
    warning = None
    if not requested:
        effective: Tuple[str, ...] = ()
        inactive: Optional[str] = INACTIVE_NOT_REQUESTED
    elif not analysis_timeout_enabled:
        if explicit:
            raise ConcretePolicyError(
                f"{STAGES_VARIABLE}={stages_text(requested)} needs the analysis deadline "
                f"(concrete execution runs only inside it), but ANALYSIS_TIMEOUT is 0. Set "
                f"ANALYSIS_TIMEOUT, or {STAGES_VARIABLE}={NO_STAGES}."
            )
        effective, inactive = (), INACTIVE_NO_ANALYSIS_DEADLINE
        warning = (
            f"Warning: ANALYSIS_TIMEOUT is 0, so the default concrete stages "
            f"({stages_text(requested)}) do not run; recorded as {KEY_STAGES}={NO_STAGES} "
            f"({INACTIVE_NO_ANALYSIS_DEADLINE})."
        )
    else:
        effective, inactive = requested, None
    policy = RunnerConcretePolicy(
        requested_stages=requested,
        requested_budget=requested_budget,
        stages=effective,
        inactive_reason=inactive,
    )
    return policy, warning


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    resolve = commands.add_parser(
        "resolve",
        help="validate the concrete settings and print the effective values as key=value "
             "lines, the result contracts this code writes, then the CLI arguments as "
             "cli_arg=... lines",
    )
    resolve.add_argument("--stages", default="", help=f"raw {STAGES_VARIABLE} ('' = unset)")
    resolve.add_argument("--budget", default="", help=f"raw {BUDGET_VARIABLE} ('' = unset)")
    resolve.add_argument(
        "--main-promotion", default="", help=f"raw {PROMOTION_VARIABLE} ('' = unset = off; on is refused)",
    )
    resolve.add_argument(
        "--analysis-timeout-enabled", required=True, choices=("0", "1"),
        help="the resolved analysis_timeout_enabled of runner_timeout_policy",
    )
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = _build_parser().parse_args(argv)
    try:
        promotion = resolve_main_promotion(args.main_promotion)
        policy, warning = resolve_runner_concrete_policy(
            stages=args.stages,
            budget=args.budget,
            analysis_timeout_enabled=args.analysis_timeout_enabled == "1",
        )
    except ConcretePolicyError as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 1
    identity = resolve_runner_concrete_identity(policy, promotion)
    if warning:
        print(warning, file=sys.stderr)
    if not identity.contract.available:
        print(
            f"Warning: the concrete decision contract cannot be read here (the installed Ghidra "
            f"version is unavailable): recorded as {KEY_DECISION_CONTRACT_AVAILABLE}=0. A pair "
            "child that reads another contract does not match this binding and ends without a result.",
            file=sys.stderr,
        )
    for key, value in policy.manifest_fields().items():
        print(f"{key}={value}")
    for key, value in result_contract_fields().items():
        print(f"{key}={value}")
    print(f"{KEY_MAIN_PROMOTION}={promotion}")
    for key, value in identity.identity_fields().items():
        print(f"{key}={value}")
    for value in (*policy.cli_args(), *identity.cli_args()):
        print(f"cli_arg={value}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
