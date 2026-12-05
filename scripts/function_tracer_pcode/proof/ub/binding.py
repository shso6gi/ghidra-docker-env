# -*- coding: utf-8 -*-
"""The M2 record of an SMT counterexample (Issue #344, E5 PR-A).

Plan v2.2 §3 names the means that show an input is valid: M1 run-time monitors,
**M2 the SMT UB constraints of the counterexample's domain**, M3 reference
builds, M4 function classes.  This module records, for one executed SMT query,
which UB constraints the formula builder put into that query, and nothing more:

* ``UbConstraintSet`` -- what the builder emitted for one base context (both
  sides), as typed entries (``proof.ub.constraints.UbConstraintEntry``), never
  re-read from rendered text.
* ``bind_ub_constraint_set`` -- binds a set to one executed query: the query's
  ``formula_digest`` must be the SHA-256 of the query text the solver was given
  (checked here, not trusted), and every emitted assertion line must be a line
  of that text (an integrity check of the same object, not a semantic reading of
  the formula).  A set that is not wholly in the query, or a digest that is not
  the text's, is ``UNBOUND`` and claims nothing.  The record names the query
  path (``SmtQueryPath``) it was taken on.

What the record may claim (user decision 2026-12-05, plan v2 §4.1.1):

* per builder kind: the number of constraints it emitted on each side
  (``CONSTRAINED_RECOGNIZED_FORMS`` / ``RECOGNIZED_NONE``) or that it was not
  requested;
* per U_RUN row of the research UB table (``concrete.ub_monitor``): whether some
  builder kind covers **some forms** of that row (``FORMS_CONSTRAINED`` /
  ``FORMS_NOT_RECOGNIZED``) or none does (``NOT_SUPPORTED``).

No builder kind is complete for any row (each recognizes only some forms of its
operations, and signed add/sub/mul overflow, division and pointer UB are not
built at all, #314), so **no row is ever closed by M2 here** and the record
never supports level V1: an SMT counterexample is V0.  The presence of
constraints and the absence of recognized forms are recorded, never promoted to
"checked absent".

Pure data; no SMT, no program.  Imports downward only (core, concrete).
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, FrozenSet, Iterable, Mapping, Optional, Sequence, Tuple

from scripts.function_tracer_pcode.concrete.ub_monitor import UbClass, UbKind, row
from scripts.function_tracer_pcode.proof.ub.constraints import (
    UB_CONSTRAINT_BUILDER_VERSION,
    UB_CONSTRAINT_KINDS,
    UbConstraintEntry,
)

UB_CONSTRAINT_BINDING_VERSION = "smt-ub-constraint-binding-v1"

#: The research UB rows (concrete.ub_monitor, U_RUN class) each builder kind
#: constrains **some forms** of.  ``negate_min`` (-INT_MIN) and the guarded
#: subset of ``signed_left_shift_overflow`` are forms of signed overflow;
#: ``shift_count`` is the shift-amount row.  A row no kind lists is
#: ``NOT_SUPPORTED``.  None of these coverages is complete for its row.
BUILDER_KIND_ROWS: Mapping[str, Tuple[UbKind, ...]] = {
    "negate_min": (UbKind.SIGNED_OVERFLOW,),
    "shift_count": (UbKind.SHIFT_COUNT,),
    "signed_left_shift_overflow": (UbKind.SIGNED_OVERFLOW,),
}

#: The U_RUN rows the M2 record reports on (the research UB kinds M1 also closes).
U_RUN_ROWS: Tuple[UbKind, ...] = tuple(kind for kind in UbKind if row(kind).ub_class is UbClass.U_RUN)


class SideLabel(str, Enum):
    LEFT = "LEFT"
    RIGHT = "RIGHT"


class KindState(str, Enum):
    """What one builder kind did on one side of one query."""

    NOT_REQUESTED = "NOT_REQUESTED"
    RECOGNIZED_NONE = "RECOGNIZED_NONE"
    CONSTRAINED_RECOGNIZED_FORMS = "CONSTRAINED_RECOGNIZED_FORMS"


class RowState(str, Enum):
    """What M2 says about one research U_RUN row (never "closed", see module doc)."""

    NOT_SUPPORTED = "NOT_SUPPORTED"
    FORMS_NOT_RECOGNIZED = "FORMS_NOT_RECOGNIZED"
    FORMS_CONSTRAINED = "FORMS_CONSTRAINED"


class BindingState(str, Enum):
    BOUND = "BOUND"
    UNBOUND = "UNBOUND"


class SmtQueryPath(str, Enum):
    """The production SAT query paths an M2 record is taken on (closed).

    A committed counterexample names the formula its model was checked against:
    the pairwise query itself, or -- on the monolithic paths -- the fixed-model
    **replay** formula (``_TypedMonolithicCounterexampleEvidence.replay_formula``).
    Both the queries and the replays are recorded, so the lookup by the committed
    formula digest finds the record of the formula the model actually satisfied.
    The conditional lane keeps no model of its counterexample and records none.
    """

    PAIRWISE_QUERY = "PAIRWISE_QUERY"
    MONOLITHIC_QUERY = "MONOLITHIC_QUERY"
    MONOLITHIC_REGION_QUERY = "MONOLITHIC_REGION_QUERY"
    MONOLITHIC_REPLAY = "MONOLITHIC_REPLAY"
    MONOLITHIC_REGION_REPLAY = "MONOLITHIC_REGION_REPLAY"


def query_text_digest(formula_text: str) -> str:
    """The formula digest of a production query: SHA-256 of the text given to the solver."""

    return hashlib.sha256(formula_text.encode("utf-8")).hexdigest()


def _digest(payload: Any) -> str:
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


@dataclass(frozen=True)
class UbConstraintSet:
    """The UB constraints one formula base context emitted (both sides)."""

    requested: FrozenSet[str]
    entries: Tuple[Tuple[SideLabel, UbConstraintEntry], ...]
    builder_version: str = UB_CONSTRAINT_BUILDER_VERSION

    @classmethod
    def build(
        cls,
        *,
        requested: Iterable[str],
        left: Sequence[UbConstraintEntry],
        right: Sequence[UbConstraintEntry],
    ) -> "UbConstraintSet":
        requested_set = frozenset(requested)
        unknown = requested_set - set(UB_CONSTRAINT_KINDS)
        if unknown:
            raise ValueError(f"unknown UB constraint kinds requested: {sorted(unknown)}")
        entries = []
        for side, items in ((SideLabel.LEFT, left), (SideLabel.RIGHT, right)):
            for entry in items:
                if type(entry) is not UbConstraintEntry:
                    raise TypeError("a UB constraint set holds exact UbConstraintEntry values")
                if entry.kind not in requested_set:
                    raise ValueError(f"UB constraint of an unrequested kind: {entry.kind}")
                entries.append((side, entry))
        return cls(requested_set, tuple(entries))

    @classmethod
    def not_requested(cls) -> "UbConstraintSet":
        """The set of a builder run with UB exclusion off (nothing requested)."""

        return cls(frozenset(), ())

    def kind_counts(self) -> Dict[str, Dict[str, int]]:
        counts = {side.value: {kind: 0 for kind in UB_CONSTRAINT_KINDS} for side in SideLabel}
        for side, entry in self.entries:
            counts[side.value][entry.kind] += 1
        return counts

    def digest(self) -> str:
        return _digest({
            "builder_version": self.builder_version,
            "requested": sorted(self.requested),
            "entries": [[side.value, entry.kind, entry.assertion] for side, entry in self.entries],
        })


@dataclass(frozen=True)
class UbConstraintBinding:
    """The M2 record of one executed query (plain data; ``to_json`` is its form)."""

    state: BindingState
    formula_digest: str
    path: Optional[SmtQueryPath]
    constraint_set_digest: Optional[str]
    builder_version: str
    requested: Tuple[str, ...]
    kinds: Mapping[str, Mapping[str, str]]
    kind_counts: Mapping[str, Mapping[str, int]]
    rows: Mapping[str, str]
    detail: str = ""

    def to_json(self) -> Dict[str, Any]:
        return {
            "version": UB_CONSTRAINT_BINDING_VERSION,
            "state": self.state.value,
            "formula_digest": self.formula_digest,
            "path": None if self.path is None else self.path.value,
            "constraint_set_digest": self.constraint_set_digest,
            "builder_version": self.builder_version,
            "requested": list(self.requested),
            "kinds": {side: dict(states) for side, states in self.kinds.items()},
            "kind_counts": {side: dict(counts) for side, counts in self.kind_counts.items()},
            "rows": dict(self.rows),
            "detail": self.detail,
        }


def _row_states(kinds: Mapping[str, Mapping[str, str]]) -> Dict[str, str]:
    rows: Dict[str, str] = {}
    for kind in U_RUN_ROWS:
        covering = [name for name, covered in BUILDER_KIND_ROWS.items() if kind in covered]
        if not covering:
            rows[kind.value] = RowState.NOT_SUPPORTED.value
            continue
        states = {kinds[side][name] for side in kinds for name in covering}
        if KindState.CONSTRAINED_RECOGNIZED_FORMS.value in states:
            rows[kind.value] = RowState.FORMS_CONSTRAINED.value
        elif states == {KindState.NOT_REQUESTED.value}:
            rows[kind.value] = RowState.NOT_SUPPORTED.value
        else:
            rows[kind.value] = RowState.FORMS_NOT_RECOGNIZED.value
    return rows


def unbound_binding(
    formula_digest: str, detail: str, path: Optional[SmtQueryPath] = None,
) -> UbConstraintBinding:
    """A record that claims nothing (no set, the set is not in the query, no model ...)."""

    return UbConstraintBinding(
        state=BindingState.UNBOUND,
        formula_digest=formula_digest,
        path=None if path is None else SmtQueryPath(path),
        constraint_set_digest=None,
        builder_version=UB_CONSTRAINT_BUILDER_VERSION,
        requested=(),
        kinds={},
        kind_counts={},
        rows={kind.value: RowState.NOT_SUPPORTED.value for kind in U_RUN_ROWS},
        detail=detail,
    )


def bind_ub_constraint_set(
    constraint_set: Optional[UbConstraintSet],
    *,
    formula_text: str,
    formula_digest: str,
    path: SmtQueryPath,
) -> UbConstraintBinding:
    """Bind ``constraint_set`` to the executed query ``formula_text`` / ``formula_digest``.

    ``formula_digest`` must be ``query_text_digest(formula_text)`` and every
    emitted assertion line must be a line of the query (exact line equality);
    otherwise the record is ``UNBOUND`` (fail closed).
    """

    path = SmtQueryPath(path)
    if type(formula_digest) is not str or not formula_digest:
        raise TypeError("an M2 record binds to an exact formula digest")
    if constraint_set is None:
        return unbound_binding(formula_digest, "no_constraint_set", path)
    if type(constraint_set) is not UbConstraintSet:
        raise TypeError("an M2 record binds an exact UbConstraintSet")
    if type(formula_text) is not str or not formula_text:
        return unbound_binding(formula_digest, "no_formula_text", path)
    if query_text_digest(formula_text) != formula_digest:
        return unbound_binding(formula_digest, "formula_digest_not_of_query_text", path)
    lines = set(formula_text.splitlines())
    missing = sum(1 for _side, entry in constraint_set.entries if entry.assertion not in lines)
    if missing:
        return unbound_binding(formula_digest, f"constraint_lines_not_in_query:{missing}", path)
    counts = constraint_set.kind_counts()
    kinds = {
        side: {
            kind: (
                KindState.NOT_REQUESTED.value if kind not in constraint_set.requested
                else KindState.CONSTRAINED_RECOGNIZED_FORMS.value if counts[side][kind]
                else KindState.RECOGNIZED_NONE.value
            )
            for kind in UB_CONSTRAINT_KINDS
        }
        for side in counts
    }
    return UbConstraintBinding(
        state=BindingState.BOUND,
        formula_digest=formula_digest,
        path=path,
        constraint_set_digest=constraint_set.digest(),
        builder_version=constraint_set.builder_version,
        requested=tuple(sorted(constraint_set.requested)),
        kinds=kinds,
        kind_counts=counts,
        rows=_row_states(kinds),
    )


__all__ = [
    "BUILDER_KIND_ROWS",
    "BindingState",
    "KindState",
    "RowState",
    "SideLabel",
    "SmtQueryPath",
    "U_RUN_ROWS",
    "UB_CONSTRAINT_BINDING_VERSION",
    "UbConstraintBinding",
    "UbConstraintSet",
    "bind_ub_constraint_set",
    "query_text_digest",
    "unbound_binding",
]
