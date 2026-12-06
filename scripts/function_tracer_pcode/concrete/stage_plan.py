# -*- coding: utf-8 -*-
"""The concrete-execution stage plan of one pair (Issue #348, E6).

The single owner of everything about *how* concrete execution runs in a pair:
which stages run and in which order, the execution mode, the early-exit rule,
each stage's budget, the reserve kept after the stages for the rest of the
pair, the limits of one run, and the input-generation rules.  The runner
(``reporting.runner_concrete_policy``), the CLI (``checker.concrete_replay``),
the evidence producer (``authority.decision.concrete_producer``) and the
execution identity (analysis config v7, the execution binding) all read these
values from here, so a change to any of them changes the identity of the runs
that use it.

* ``to_json`` is the canonical form (numbers as decimal text); ``digest`` is
  its digest.  ``from_json`` is the strict reader (exact keys, known values,
  the canonical spelling), so a plan read back from a run manifest or a result
  either is the plan that was written or is refused.
* ``stages`` is ordered by ``CONCRETE_STAGES`` (the registry order is the
  execution order: D5 will choose it when a second stage exists, F2).
* A plan without stages still names the limits and the reserve rule (their
  defaults), so the ``none`` plan has one spelling.

The layer depends on ``core`` only (``concrete`` package contract).
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
import hashlib
import json
from typing import Any, Dict, Mapping, Optional, Tuple

STAGE_PLAN_SCHEMA = "concrete-stage-plan-v1"

#: The stages, in execution order (#18 C2: replaying the solver's witnesses).
STAGE_WITNESS_REPLAY = "witness_replay"
CONCRETE_STAGES: Tuple[str, ...] = (STAGE_WITNESS_REPLAY,)

#: Execution modes.  ``production`` keeps D3 (R only when the main verdict would
#: be UNKNOWN).  A verification mode is a later, opt-in entry (Issue #348 PR-C).
MODE_PRODUCTION = "production"
EXECUTION_MODES: Tuple[str, ...] = (MODE_PRODUCTION,)

#: The early-exit rule of each mode (what makes the stages stop or not start).
EARLY_EXIT_RULES: Mapping[str, str] = {
    # D3 (plan v2 §7): R runs only when the provisional verdict is UNKNOWN and
    # the pair is not terminal; a decisive verdict needs no concrete stage.
    MODE_PRODUCTION: "production-unknown-only-v1",
}

#: The reserve kept, after the concrete stages, for the rest of the pair's
#: ``finish`` (Issue #336 stage 2): a floor plus a multiple of the measured
#: provisional replay.  Changing either value is a new rule (the id names both),
#: so the identity of the runs changes with it (#340 owns the values).
FINALIZE_RESERVE_FLOOR_SECONDS = 30.0
FINALIZE_RESERVE_REPLAY_FACTOR = 10.0
RESERVE_RULE = (
    f"finalize-reserve-v1:floor={FINALIZE_RESERVE_FLOOR_SECONDS:g}"
    f":replay_factor={FINALIZE_RESERVE_REPLAY_FACTOR:g}"
)

#: The limits of one run and the default stage budget (the CLI's defaults).
DEFAULT_BUDGET_SECONDS = Decimal("60")
DEFAULT_RUN_TIME_LIMIT_SECONDS = Decimal("20")
DEFAULT_STEP_LIMIT = 300_000

#: Input-generation rules.  Production's only input sources are the solver's
#: witnesses and the committed counterexample (E3); F2 adds fixed-input rules
#: (id, version, value-set digest, N) as entries here.
INPUT_GENERATION_NONE = "none"

_FIELDS = frozenset({
    "schema", "stages", "mode", "early_exit_rule", "budget_seconds",
    "run_time_limit_seconds", "step_limit", "reserve_rule", "input_generation_rules",
})


class StagePlanError(ValueError):
    """A stage plan, or a value meant for one, is malformed or unknown."""


def seconds_text(value: Any) -> str:
    """The canonical decimal spelling of a number of seconds (``60``, ``0.5``).

    ``bool`` and non-finite values are refused; the spelling of a value is
    always the same whatever its type (``60``, ``60.0`` and ``Decimal('60.00')``
    are ``60``)."""

    if isinstance(value, bool):
        raise StagePlanError(f"not a number of seconds: {value!r}")
    try:
        number = Decimal(str(value)) if not isinstance(value, Decimal) else value
    except (InvalidOperation, ValueError) as exc:
        raise StagePlanError(f"not a number of seconds: {value!r}") from exc
    if not number.is_finite() or number < 0:
        raise StagePlanError(f"not a number of seconds: {value!r}")
    text = format(number.normalize(), "f")
    return "0" if text in ("0", "-0") else text


@dataclass(frozen=True)
class ConcreteStagePlan:
    """The plan of one pair (see the module docstring)."""

    stages: Tuple[str, ...]
    mode: str = MODE_PRODUCTION
    budget_seconds: str = "0"
    run_time_limit_seconds: str = seconds_text(DEFAULT_RUN_TIME_LIMIT_SECONDS)
    step_limit: int = DEFAULT_STEP_LIMIT
    reserve_rule: str = RESERVE_RULE
    input_generation_rules: str = INPUT_GENERATION_NONE

    def __post_init__(self) -> None:
        if type(self.stages) is not tuple or any(stage not in CONCRETE_STAGES for stage in self.stages):
            raise StagePlanError(f"unknown concrete stages: {self.stages!r}")
        if self.stages != tuple(stage for stage in CONCRETE_STAGES if stage in self.stages):
            raise StagePlanError(f"concrete stages out of registry order or repeated: {self.stages!r}")
        if self.mode not in EXECUTION_MODES:
            raise StagePlanError(f"unknown concrete execution mode: {self.mode!r}")
        for name in ("budget_seconds", "run_time_limit_seconds"):
            value = getattr(self, name)
            if type(value) is not str or seconds_text(value) != value:
                raise StagePlanError(f"{name} is not canonical seconds text: {value!r}")
        if (self.budget_seconds == "0") == bool(self.stages):
            raise StagePlanError("a plan has a positive budget exactly when it has stages")
        if self.run_time_limit_seconds == "0":
            raise StagePlanError("the run time limit is positive")
        if type(self.step_limit) is not int or self.step_limit <= 0:
            raise StagePlanError(f"the step limit is a positive int: {self.step_limit!r}")
        if self.reserve_rule != RESERVE_RULE:
            raise StagePlanError(f"unknown reserve rule: {self.reserve_rule!r}")
        if self.input_generation_rules != INPUT_GENERATION_NONE:
            raise StagePlanError(f"unknown input generation rules: {self.input_generation_rules!r}")

    @property
    def early_exit_rule(self) -> str:
        return EARLY_EXIT_RULES[self.mode]

    @property
    def stages_text(self) -> str:
        return ",".join(self.stages) if self.stages else "none"

    def to_json(self) -> Dict[str, Any]:
        return {
            "schema": STAGE_PLAN_SCHEMA,
            "stages": list(self.stages),
            "mode": self.mode,
            "early_exit_rule": self.early_exit_rule,
            "budget_seconds": self.budget_seconds,
            "run_time_limit_seconds": self.run_time_limit_seconds,
            "step_limit": self.step_limit,
            "reserve_rule": self.reserve_rule,
            "input_generation_rules": self.input_generation_rules,
        }

    @property
    def digest(self) -> str:
        return plan_digest(self.to_json())

    @classmethod
    def from_json(cls, payload: Any) -> "ConcreteStagePlan":
        """The strict reader (``StagePlanError`` unless it is exactly a plan's ``to_json``)."""

        if not isinstance(payload, Mapping) or set(payload) != _FIELDS:
            raise StagePlanError("concrete stage plan keys")
        if payload["schema"] != STAGE_PLAN_SCHEMA:
            raise StagePlanError(f"unknown concrete stage plan schema: {payload['schema']!r}")
        stages = payload["stages"]
        if not isinstance(stages, list) or any(type(stage) is not str for stage in stages):
            raise StagePlanError("concrete stage plan stages")
        plan = cls(
            stages=tuple(stages),
            mode=payload["mode"],
            budget_seconds=payload["budget_seconds"],
            run_time_limit_seconds=payload["run_time_limit_seconds"],
            step_limit=payload["step_limit"],
            reserve_rule=payload["reserve_rule"],
            input_generation_rules=payload["input_generation_rules"],
        )
        if plan.to_json() != dict(payload):
            raise StagePlanError("concrete stage plan is not in its canonical form")
        return plan


def plan_digest(payload: Mapping[str, Any]) -> str:
    """sha256 of the canonical JSON of a plan (sorted keys, no spaces)."""

    text = json.dumps(dict(payload), sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def build_stage_plan(
    *,
    stages: Tuple[str, ...],
    budget_seconds: Any,
    mode: str = MODE_PRODUCTION,
    run_time_limit_seconds: Any = DEFAULT_RUN_TIME_LIMIT_SECONDS,
    step_limit: int = DEFAULT_STEP_LIMIT,
) -> ConcreteStagePlan:
    """A plan from its settings.  With no stage the budget is ``0`` (what the stages
    compute); the limits keep their spelling so the ``none`` plan has one form."""

    return ConcreteStagePlan(
        stages=tuple(stages),
        mode=mode,
        budget_seconds=seconds_text(budget_seconds) if stages else "0",
        run_time_limit_seconds=seconds_text(run_time_limit_seconds),
        step_limit=step_limit,
    )


def effective_stage_plan(
    *,
    requested_stages: Tuple[str, ...],
    budget_seconds: Any,
    deadline_active: bool,
    mode: str = MODE_PRODUCTION,
    run_time_limit_seconds: Any = DEFAULT_RUN_TIME_LIMIT_SECONDS,
    step_limit: int = DEFAULT_STEP_LIMIT,
) -> ConcreteStagePlan:
    """The plan that actually runs: concrete stages run only inside the analysis
    deadline, so without one no stage is effective (the runner and the CLI both
    record the effective plan, never the requested one)."""

    return build_stage_plan(
        stages=tuple(requested_stages) if deadline_active else (),
        budget_seconds=budget_seconds,
        mode=mode,
        run_time_limit_seconds=run_time_limit_seconds,
        step_limit=step_limit,
    )


def reserve_seconds(provisional_replay_seconds: Optional[float]) -> float:
    """The reserve of ``RESERVE_RULE`` for a measured provisional replay."""

    measured = max(0.0, float(provisional_replay_seconds or 0.0))
    return FINALIZE_RESERVE_FLOOR_SECONDS + FINALIZE_RESERVE_REPLAY_FACTOR * measured


__all__ = [
    "CONCRETE_STAGES",
    "ConcreteStagePlan",
    "DEFAULT_BUDGET_SECONDS",
    "DEFAULT_RUN_TIME_LIMIT_SECONDS",
    "DEFAULT_STEP_LIMIT",
    "EARLY_EXIT_RULES",
    "EXECUTION_MODES",
    "FINALIZE_RESERVE_FLOOR_SECONDS",
    "FINALIZE_RESERVE_REPLAY_FACTOR",
    "INPUT_GENERATION_NONE",
    "MODE_PRODUCTION",
    "RESERVE_RULE",
    "STAGE_PLAN_SCHEMA",
    "STAGE_WITNESS_REPLAY",
    "StagePlanError",
    "build_stage_plan",
    "effective_stage_plan",
    "plan_digest",
    "reserve_seconds",
    "seconds_text",
]
