# -*- coding: utf-8 -*-
"""The input-validity level of a confirmed concrete difference (Issue #336, E3).

D14 (plan v2.3 §1.1) records, on every NOT_EQ, how far the input ``x`` is shown
to be a valid input of both sources: the level V0..V2 and the means it rests on
(M1 run-time monitors, M2 SMT UB constraints, M3 reference builds, M4 function
classes).  This module assigns the level a concrete difference can claim from
the two confirmed runs' monitor records (``concrete.ub_monitor``) alone.

* ``V1`` -- **condition A** (the user's decision Q1 = A, 2026-11-30): both runs
  close M1 (``m1_closed``: every ``U_RUN`` row ``CHECKED_ABSENT`` /
  ``NOT_EXERCISED``) **and** no row of either run, in any class, holds a trace
  the run left of an unchecked or suspicious operation (``TRACE_STATES``).
  A row that has no rule at all (``NOT_MONITORED``, every ``U_CT`` row and most
  ``U_SRC`` rows) does not deny V1: that kinds are outside M1 in general is the
  limit of V1, recorded as its open rows, not a fact about this input.
* ``V0`` -- otherwise.
* ``V2`` is never assigned here: M3 is evaluation-only (D15) and M4 is not an
  established argument from binary facts (plan v2.3 §2.1).

**V1 does not claim that the input is free of source-level UB.**  It claims
only that, within the ``U_RUN`` kinds, neither run left a trace of a violation,
and that no row of the table recorded a trace on either run.  ``U_SRC`` and
``U_CT`` kinds stay open at every level this module assigns, and every level
below V2 carries the residual assumption ``INPUT_SOURCE_VALIDITY``.

Condition B (``m1_closed`` alone, the literal reading of plan v2.2 §4.1) is
recorded next to condition A, so D16 can count either.

Pure: reads ``ExecutionResult`` s only, never a program, an analysis or SMT.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, FrozenSet, Mapping, Tuple

from scripts.function_tracer_pcode.concrete.executor import ExecutionResult
from scripts.function_tracer_pcode.concrete.ub_monitor import (
    CLOSED_STATES,
    UB_MONITOR_TABLE_VERSION,
    MonitorState,
    UbClass,
    monitor_record,
    row,
)

INPUT_VALIDITY_VERSION = "input-validity-v1"


class ValidityLevel(str, Enum):
    V0 = "V0"
    V1 = "V1"
    V2 = "V2"


#: States that mean the run left a trace of an unchecked or suspicious
#: operation in that row (a confirmed run never holds a refusing one; they are
#: listed so a record that does is never V1).
TRACE_STATES: FrozenSet[MonitorState] = frozenset({
    MonitorState.UNVERIFIABLE_KEPT,
    MonitorState.SUSPECTED,
    MonitorState.DETECTED,
    MonitorState.UNVERIFIABLE_REFUSED,
})

#: The means of plan v2.2 §3 and what this module can say of each.
MEANS_STATUS: Tuple[Tuple[str, str], ...] = (
    ("M2", "not_performed"),        # SMT UB constraints (#314): not applied to concrete evidence
    ("M3", "evaluation_only"),      # reference builds (D15)
    ("M4", "not_established"),      # function classes (plan v2.3 §2.1)
)

_CLASSES = (UbClass.U_RUN, UbClass.U_SRC, UbClass.U_CT)


@dataclass(frozen=True)
class InputValidity:
    """The level of one confirmed difference and its basis (plain data)."""

    level: ValidityLevel
    m1_closed: bool
    tracked: Tuple[bool, bool]
    #: condition A (the level's rule) and condition B (``m1_closed`` only)
    condition_a: bool
    condition_b: bool
    #: per side, per class: rows not closed (any state outside ``CLOSED_STATES``)
    open_rows: Tuple[Mapping[str, Tuple[str, ...]], Mapping[str, Tuple[str, ...]]]
    #: per side: ``(row, class, state)`` of every row holding a trace
    traces: Tuple[Tuple[Tuple[str, str, str], ...], Tuple[Tuple[str, str, str], ...]]

    def to_json(self) -> Dict[str, Any]:
        """Fixed keys; the size is bounded by the table (24 rows x 2 sides)."""
        return {
            "version": INPUT_VALIDITY_VERSION,
            "table": UB_MONITOR_TABLE_VERSION,
            "level": self.level.value,
            "basis": "M1" if self.level is ValidityLevel.V1 else None,
            "m1_closed": self.m1_closed,
            "tracked": list(self.tracked),
            "condition_a": self.condition_a,
            "condition_b": self.condition_b,
            "means": {name: status for name, status in MEANS_STATUS},
            "open_rows": [{name: list(kinds) for name, kinds in side.items()} for side in self.open_rows],
            "traces": [[list(trace) for trace in side] for side in self.traces],
        }


def assess_input_validity(left: ExecutionResult, right: ExecutionResult) -> InputValidity:
    """The level the two confirmed runs show (condition A), with condition B."""
    records = (monitor_record(left), monitor_record(right))
    open_rows = []
    traces = []
    for record in records:
        by_class: Dict[str, list] = {cls.value: [] for cls in _CLASSES}
        side_traces = []
        for entry in record.entries:
            cls = row(entry.kind).ub_class
            if entry.state not in CLOSED_STATES:
                by_class[cls.value].append(entry.kind.value)
            if entry.state in TRACE_STATES:
                side_traces.append((entry.kind.value, cls.value, entry.state.value))
        open_rows.append({name: tuple(kinds) for name, kinds in by_class.items()})
        traces.append(tuple(side_traces))
    tracked = (records[0].tracked, records[1].tracked)
    m1_closed = records[0].u_run_closed and records[1].u_run_closed
    condition_b = m1_closed
    condition_a = m1_closed and not traces[0] and not traces[1]
    return InputValidity(
        level=ValidityLevel.V1 if condition_a else ValidityLevel.V0,
        m1_closed=m1_closed,
        tracked=tracked,
        condition_a=condition_a,
        condition_b=condition_b,
        open_rows=(open_rows[0], open_rows[1]),
        traces=(traces[0], traces[1]),
    )


def input_source_validity_payload(validity: InputValidity) -> Mapping[str, Any]:
    """The payload of the residual assumption ``INPUT_SOURCE_VALIDITY``.

    The keys are fixed (``proof.assumptions.PREMISE_PAYLOAD_KEYS``).  The open
    rows are reduced to the pair (a row is open when it is open on either side)
    so the premise stays within the receipt's per-premise bound.
    """
    open_pair = {}
    for cls in _CLASSES:
        kinds = set(validity.open_rows[0].get(cls.value, ())) | set(validity.open_rows[1].get(cls.value, ()))
        open_pair[cls.value] = sorted(kinds)
    trace_rows = sorted({trace[0] for side in validity.traces for trace in side})
    return {
        "level": validity.level.value,
        "basis": "M1" if validity.level is ValidityLevel.V1 else "none",
        "condition_a": validity.condition_a,
        "condition_b": validity.condition_b,
        "open_rows": open_pair,
        "trace_rows": trace_rows,
        "table": UB_MONITOR_TABLE_VERSION,
        "version": INPUT_VALIDITY_VERSION,
    }


__all__ = [
    "INPUT_VALIDITY_VERSION",
    "InputValidity",
    "MEANS_STATUS",
    "TRACE_STATES",
    "ValidityLevel",
    "assess_input_validity",
    "input_source_validity_payload",
]
