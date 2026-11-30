# -*- coding: utf-8 -*-
"""The UB monitoring table and each run's monitor record (#331, F0).

A concrete difference (two binaries return different values on one input) is
a fact about the binaries (L-B).  Using it as a fact about the source (L-S)
needs the input to be valid: no undefined behaviour on it in either source.
This module is the one place that says, for each kind of undefined behaviour
C11 names, what the concrete run can check about it from the binary alone
(M1) and what it found on one run.

The table (``UB_TABLE``, version ``UB_MONITOR_TABLE_VERSION``) has one row per
kind.  Each row has

* a class: ``U_RUN`` (an operation the binary keeps leaves a trace in the run
  that checks it), ``U_CT`` (a compiler that exploits it removes every trace),
  ``U_SRC`` (deciding it needs the source's types, signedness or objects);
* the M1 rule, as the hazards (``executor.HazardKind``) that refuse a run and
  the state each stands for, and the rule events (``RuleEvent``) the run
  records without refusing;
* the M2 (SMT) status, as text: this module never changes the SMT side.

A run's record (``monitor_record``) gives each row one ``MonitorState``:

* ``DETECTED`` -- the run did what the binary's facts and the ABI alone show
  to be a violation (a store into read-only data, an access below the stack
  pointer, a return the run's calls did not set up, ...);
* ``SUSPECTED`` -- the run did what is a violation under a reading the binary
  cannot exclude (a signed overflow of an operation whose signedness the
  binary does not keep);
* ``UNVERIFIABLE_REFUSED`` -- whether the run was valid cannot be decided from
  the binary, and the run is refused (an address computed from an input);
* ``UNVERIFIABLE_KEPT`` -- cannot be decided, and the run is not refused (an
  offset that changes during the run with no input-decided branch before it);
* ``CHECKED_ABSENT`` -- the rule examined the operations it applies to and
  found nothing;
* ``NOT_EXERCISED`` -- the run executed none of the operations the rule
  applies to;
* ``NOT_MONITORED`` -- no rule (every ``U_CT`` and ``U_SRC`` row) or the rule
  did not run (its values were not reported).

The first three come from hazards -- or from a doubt that reached a returned
value (``ObservedRegister.unreliable``: the result of an overflow, of an
out-of-range conversion), which refuses the comparison of that register
instead of the whole run -- so a run in any of them is no evidence of a
difference of that value (``concrete.comparison``).  A pair is
``m1_closed`` when both runs were tracked and every ``U_RUN`` row of both is
``CHECKED_ABSENT`` or ``NOT_EXERCISED``.  That means only: within the
``U_RUN`` kinds, neither run left a trace of a violation nor an operation the
rules could not check.  It is not a proof that the input is free of undefined
behaviour -- ``U_CT`` and ``U_SRC`` kinds are outside it by construction and
do not affect it; whether the input is valid in the source is never decided
here (the validity level V is assigned by later stages, E3 / E5).

Nothing here reads the source, a reference build, a sanitizer or an emulator
other than the run's own; the record is derived from the run's result only.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, FrozenSet, Iterable, Mapping, Optional, Tuple

from scripts.function_tracer_pcode.concrete.executor import ExecutionResult, HazardKind
from scripts.function_tracer_pcode.core.fact_reliance import FactKind

UB_MONITOR_TABLE_VERSION = "ub-monitor-table-v1"
UB_MONITOR_RECORD_SCHEMA = "ub-monitor-record-v1"


class UbClass(str, Enum):
    U_RUN = "U_RUN"
    U_CT = "U_CT"
    U_SRC = "U_SRC"


class MonitorState(str, Enum):
    NOT_EXERCISED = "NOT_EXERCISED"
    CHECKED_ABSENT = "CHECKED_ABSENT"
    DETECTED = "DETECTED"
    SUSPECTED = "SUSPECTED"
    UNVERIFIABLE_REFUSED = "UNVERIFIABLE_REFUSED"
    UNVERIFIABLE_KEPT = "UNVERIFIABLE_KEPT"
    NOT_MONITORED = "NOT_MONITORED"


#: States that close M1 for a ``U_RUN`` row.
CLOSED_STATES: FrozenSet[MonitorState] = frozenset({MonitorState.NOT_EXERCISED, MonitorState.CHECKED_ABSENT})
#: States that come from a hazard (the run is refused).
REFUSING_STATES: FrozenSet[MonitorState] = frozenset({
    MonitorState.DETECTED, MonitorState.SUSPECTED, MonitorState.UNVERIFIABLE_REFUSED,
})
_RANK = {
    MonitorState.DETECTED: 5,
    MonitorState.SUSPECTED: 4,
    MonitorState.UNVERIFIABLE_REFUSED: 3,
    MonitorState.UNVERIFIABLE_KEPT: 2,
    MonitorState.CHECKED_ABSENT: 1,
    MonitorState.NOT_EXERCISED: 0,
}


class RuleEvent(str, Enum):
    """What the input-validity rules record about a run without refusing it."""

    # applications of a rule (the rule examined something and allowed it)
    MEMORY_ACCESS = "MEMORY_ACCESS"              # a load / store address classified
    STACK_ACCESS = "STACK_ACCESS"                # ... in the live stack frame
    IMAGE_STORE = "IMAGE_STORE"                  # a store into a writable block
    STACK_POINTER_WRITE = "STACK_POINTER_WRITE"  # the stack pointer changed, not above entry
    INDIRECT_CALL = "INDIRECT_CALL"              # an indirect call to a known entry
    INDIRECT_BRANCH = "INDIRECT_BRANCH"          # an indirect branch whose target no input decided
    RETURN = "RETURN"                            # a return to the address its call left
    ENTRY_VALUE_MOVE = "ENTRY_VALUE_MOVE"        # a callee-saved entry value only moved
    # observations the rules cannot decide and do not refuse (UNVERIFIABLE_KEPT)
    VARYING_STACK_OFFSET = "VARYING_STACK_OFFSET"  # no input-decided branch before it (Q2, B_stack)
    VARYING_IMAGE_OFFSET = "VARYING_IMAGE_OFFSET"
    RETURN_UNCHECKED = "RETURN_UNCHECKED"        # a return to a call whose return address was not reported
    RETURN_PAST_FRAMES = "RETURN_PAST_FRAMES"    # a return to an outer call's return address
    # a conversion to a negative integer: undefined if the destination is
    # unsigned, and P-code ``TRUNC`` does not keep the destination's signedness
    NEGATIVE_FP_TO_INTEGER = "NEGATIVE_FP_TO_INTEGER"
    # U_SRC observations: what the binary executed, not a judgement on the source
    NEGATIVE_LEFT_SHIFT = "NEGATIVE_LEFT_SHIFT"  # INT_LEFT of a negative value at int width or wider
    # (derived from ``ExecutionResult.integer_overflows``, not counted by the rules)
    UNUSED_OVERFLOW = "UNUSED_OVERFLOW"


class UbKind(str, Enum):
    """Rows of the table (kinds of undefined behaviour, C11)."""

    # U_RUN
    INPUT_DEPENDENT_OBJECT_ACCESS = "INPUT_DEPENDENT_OBJECT_ACCESS"
    INVALID_ADDRESS = "INVALID_ADDRESS"
    OBJECT_LIFETIME = "OBJECT_LIFETIME"
    CALLER_STORAGE = "CALLER_STORAGE"
    CONST_OBJECT_MODIFICATION = "CONST_OBJECT_MODIFICATION"
    CONTROL_TRANSFER = "CONTROL_TRANSFER"
    UNINITIALIZED_VALUE = "UNINITIALIZED_VALUE"
    SIGNED_OVERFLOW = "SIGNED_OVERFLOW"
    INTEGER_DIVISION = "INTEGER_DIVISION"
    SHIFT_COUNT = "SHIFT_COUNT"
    FP_TO_INTEGER = "FP_TO_INTEGER"
    ADDRESS_PLACEMENT = "ADDRESS_PLACEMENT"
    # U_SRC
    NEGATIVE_LEFT_SHIFT = "NEGATIVE_LEFT_SHIFT"
    UNUSED_SIGNED_OVERFLOW = "UNUSED_SIGNED_OVERFLOW"
    SHIFT_COUNT_OF_NARROWER_TYPE = "SHIFT_COUNT_OF_NARROWER_TYPE"
    FIXED_OFFSET_OBJECT_BOUNDS = "FIXED_OFFSET_OBJECT_BOUNDS"
    EFFECTIVE_TYPE = "EFFECTIVE_TYPE"
    ALIGNMENT = "ALIGNMENT"
    UNSEQUENCED_OR_RESTRICT = "UNSEQUENCED_OR_RESTRICT"
    INVALID_VALUE_REPRESENTATION = "INVALID_VALUE_REPRESENTATION"
    FUNCTION_TYPE_MISMATCH = "FUNCTION_TYPE_MISMATCH"
    ZERO_SIZE_VLA = "ZERO_SIZE_VLA"
    # U_CT
    COMPILE_TIME_EXPLOITED = "COMPILE_TIME_EXPLOITED"
    NON_TERMINATING_LOOP = "NON_TERMINATING_LOOP"


#: Monitor flags of ``ExecutionResult`` a row's rule needs (all must hold).
_UB_RULES = "ub_rules_tracked"
_INTEGER = "integer_ub_operations_tracked"
_FP = "fp_operations_tracked"
_ADDRESS = "address_provenance_tracked"


@dataclass(frozen=True)
class UbRow:
    kind: UbKind
    ub_class: UbClass
    clauses: Tuple[str, ...]
    m1_rule: str
    m2_status: str
    hazards: Tuple[Tuple[HazardKind, MonitorState], ...] = ()
    kept_events: Tuple[RuleEvent, ...] = ()
    exercised_by_events: Tuple[RuleEvent, ...] = ()
    exercised_by_operations: Tuple[str, ...] = ()
    #: the rule examines every run (its absence of findings is a check)
    always_exercised: bool = False
    requires: Tuple[str, ...] = ()


_R, _S, _C = UbClass.U_RUN, UbClass.U_SRC, UbClass.U_CT
_DET, _SUS = MonitorState.DETECTED, MonitorState.SUSPECTED
_REF = MonitorState.UNVERIFIABLE_REFUSED

UB_TABLE: Tuple[UbRow, ...] = (
    UbRow(
        UbKind.INPUT_DEPENDENT_OBJECT_ACCESS, _R, ("6.5.6p8", "6.3.2.3p5", "6.5.3.2p4"),
        "a load / store address computed from an input is refused (Q1 plan A); a stack offset that "
        "changes after an input-decided branch is refused (Q2 plan B_stack); other changing offsets "
        "are kept and leave M1 open",
        "none",
        hazards=(
            (HazardKind.INPUT_DEPENDENT_ADDRESS, _REF),
            (HazardKind.VARYING_STACK_OFFSET_AFTER_INPUT_BRANCH, _REF),
        ),
        kept_events=(RuleEvent.VARYING_STACK_OFFSET, RuleEvent.VARYING_IMAGE_OFFSET),
        exercised_by_events=(RuleEvent.MEMORY_ACCESS,),
        requires=(_UB_RULES,),
    ),
    UbRow(
        UbKind.INVALID_ADDRESS, _R, ("6.5.3.2p4", "6.3.2.3p5"),
        "an access outside every block of the loaded program and outside the stack, into the block "
        "of external symbols, or whose base cannot be established is refused (the loader's model "
        "cannot be told apart from an invalid pointer, so never DETECTED)",
        "none",
        hazards=(
            (HazardKind.ADDRESS_OUTSIDE_PROGRAM_STORAGE, _REF),
            (HazardKind.UNESTABLISHED_ADDRESS_BASE, _REF),
        ),
        exercised_by_events=(RuleEvent.MEMORY_ACCESS,),
        requires=(_UB_RULES,),
    ),
    UbRow(
        UbKind.OBJECT_LIFETIME, _R, ("6.2.4p2",),
        "an access through a stack-pointer-derived address below the stack pointer of its "
        "instruction is DETECTED (no red zone in AAPCS64 / MIPS n64)",
        "none",
        hazards=((HazardKind.DEAD_STACK_ACCESS, _DET),),
        exercised_by_events=(RuleEvent.STACK_ACCESS,),
        requires=(_UB_RULES,),
    ),
    UbRow(
        UbKind.CALLER_STORAGE, _R, ("6.2.4p2", "6.5.6p8"),
        "the stack pointer above its entry value is DETECTED; an access at or above the entry stack "
        "pointer is refused (the ABI's stack-argument area is there); an unrestored stack pointer at "
        "return is refused",
        "none",
        hazards=(
            (HazardKind.STACK_POINTER_ABOVE_ENTRY, _DET),
            (HazardKind.CALLER_FRAME_ACCESS, _REF),
            (HazardKind.STACK_POINTER_NOT_RESTORED, _REF),
        ),
        always_exercised=True,
        requires=(_UB_RULES,),
    ),
    UbRow(
        UbKind.CONST_OBJECT_MODIFICATION, _R, ("6.7.3p6", "6.4.5p7"),
        "a store into a block that is neither writable nor code is DETECTED",
        "none",
        hazards=((HazardKind.READ_ONLY_IMAGE_WRITE, _DET),),
        exercised_by_operations=("STORE",),
        requires=(_UB_RULES,),
    ),
    UbRow(
        UbKind.CONTROL_TRANSFER, _R, ("6.3.2.3p8", "6.5.3.2p4"),
        "a return to an address no call of the run left is DETECTED (shadow stack); an indirect "
        "target computed from an input, or an indirect call to no known function entry, is refused; "
        "a return to a call whose return address was not reported is kept",
        "none",
        hazards=(
            (HazardKind.RETURN_TARGET_MISMATCH, _DET),
            (HazardKind.INPUT_DEPENDENT_CONTROL_TARGET, _REF),
            (HazardKind.CALL_TARGET_NOT_KNOWN_ENTRY, _REF),
        ),
        kept_events=(RuleEvent.RETURN_UNCHECKED, RuleEvent.RETURN_PAST_FRAMES),
        exercised_by_events=(RuleEvent.RETURN, RuleEvent.INDIRECT_CALL, RuleEvent.INDIRECT_BRANCH),
        requires=(_UB_RULES,),
    ),
    UbRow(
        UbKind.UNINITIALIZED_VALUE, _R, ("6.3.2.1p2", "6.7.9p10"),
        "a callee-saved register's entry value used other than by a move is DETECTED; a read of "
        "storage that holds no value is refused (it may be an unbound argument, not the source's "
        "uninitialised object)",
        "none",
        hazards=(
            (HazardKind.CALLEE_SAVED_ENTRY_VALUE_USED, _DET),
            (HazardKind.UNDEFINED_REGISTER_READ, _REF),
            (HazardKind.UNDEFINED_MEMORY_READ, _REF),
        ),
        always_exercised=True,
        requires=(_UB_RULES,),
    ),
    UbRow(
        UbKind.SIGNED_OVERFLOW, _R, ("6.5p5",),
        "the used result of an operation whose signed reading overflowed (below int width: either "
        "reading) is refused: the binary does not keep the signedness (#314)",
        "negate_min only",
        hazards=((HazardKind.SIGNED_OVERFLOW, _SUS),),
        exercised_by_operations=("INT_ADD", "INT_SUB", "INT_MULT", "INT_2COMP", "INT_LEFT"),
        requires=(_INTEGER,),
    ),
    UbRow(
        UbKind.INTEGER_DIVISION, _R, ("6.5.5p5", "6.5.5p6"),
        "a division by zero or of the most negative value by -1 is refused",
        "none",
        hazards=((HazardKind.INTEGER_DIVISION_UNDEFINED, _SUS),),
        exercised_by_operations=("INT_DIV", "INT_SDIV", "INT_REM", "INT_SREM"),
        requires=(_INTEGER,),
    ),
    UbRow(
        UbKind.SHIFT_COUNT, _R, ("6.5.7p3",),
        "a shift amount the instruction itself reduces modulo its width, not already in range, is "
        "refused",
        "shift_count",
        hazards=((HazardKind.SHIFT_COUNT_OUT_OF_RANGE, _SUS),),
        exercised_by_operations=("INT_LEFT", "INT_RIGHT", "INT_SRIGHT"),
        requires=(_INTEGER,),
    ),
    UbRow(
        UbKind.FP_TO_INTEGER, _R, ("6.3.1.4p1",),
        "a conversion of a NaN, an infinity or a value outside the signed range of its width is "
        "refused; a conversion to a negative value is kept.  P-code TRUNC does not keep the "
        "destination's signedness (Ghidra's AArch64 model emits it for fcvtzu as for fcvtzs), so "
        "an unsigned conversion of [2^(n-1), 2^n) looks out of range and one of a value <= -1 (UB) "
        "looks in range: neither is DETECTED, and the second never closes M1",
        "none",
        hazards=((HazardKind.FP_TO_INTEGER_OUT_OF_RANGE, _SUS),),
        kept_events=(RuleEvent.NEGATIVE_FP_TO_INTEGER,),
        exercised_by_operations=("TRUNC",),
        requires=(_FP, _UB_RULES),
    ),
    UbRow(
        UbKind.ADDRESS_PLACEMENT, _R, ("6.5.8p5", "6.5.6p9", "6.3.2.3p6"),
        "a branch on, or a returned value of, an address or its bits is refused (two objects' "
        "relation is the placement)",
        "none",
        hazards=(
            (HazardKind.STACK_ADDRESS, _SUS), (HazardKind.IMAGE_ADDRESS, _SUS), (HazardKind.ADDRESS_BITS, _SUS),
        ),
        always_exercised=True,
        requires=(_ADDRESS,),
    ),
    UbRow(
        UbKind.NEGATIVE_LEFT_SHIFT, _S, ("6.5.7p4",),
        "recorded only: a left shift of a negative value is also what a compiler emits for a "
        "multiplication or an unsigned shift, so the machine shift does not decide the source",
        "signed_left_shift_overflow (guarded subset)",
        kept_events=(RuleEvent.NEGATIVE_LEFT_SHIFT,),
        requires=(_UB_RULES,),
    ),
    UbRow(
        UbKind.UNUSED_SIGNED_OVERFLOW, _S, ("6.5p5",),
        "recorded only: an operation whose signed reading overflowed but whose value was never used "
        "(overwritten, or only its own instruction's flags read -- a compare) is also what a C "
        "comparison compiles to (#314), so the machine operation does not decide the source",
        "none",
        kept_events=(RuleEvent.UNUSED_OVERFLOW,),
        requires=(_INTEGER,),
    ),
    UbRow(
        UbKind.SHIFT_COUNT_OF_NARROWER_TYPE, _S, ("6.5.7p3",),
        "none: a 32-bit C shift executed by a 64-bit instruction cannot be told from the compiler's "
        "index and sign-extension idioms (F0 probe, H4 refuted)",
        "shift_count",
    ),
    UbRow(
        UbKind.FIXED_OFFSET_OBJECT_BOUNDS, _S, ("6.5.6p8",),
        "none: an access whose address no input decides is the same on every input; whether it is "
        "inside its object needs the source's objects (st_size does not show them, Q1)",
        "none",
    ),
    UbRow(UbKind.EFFECTIVE_TYPE, _S, ("6.5p7",), "none", "none"),
    UbRow(UbKind.ALIGNMENT, _S, ("6.3.2.3p7",), "none", "none"),
    UbRow(UbKind.UNSEQUENCED_OR_RESTRICT, _S, ("6.5p2", "6.7.3.1"), "none", "none"),
    UbRow(UbKind.INVALID_VALUE_REPRESENTATION, _S, ("6.2.6.1p5",), "none", "none"),
    UbRow(
        UbKind.FUNCTION_TYPE_MISMATCH, _S, ("6.3.2.3p8",),
        "none for the type; a call to no known entry is CONTROL_TRANSFER", "none",
    ),
    UbRow(UbKind.ZERO_SIZE_VLA, _S, ("6.7.6.2p5",), "none: a zero-size allocation leaves no trace", "none"),
    UbRow(
        UbKind.COMPILE_TIME_EXPLOITED, _C, ("various",),
        "none: an operation or check the compiler removed leaves no trace in the run", "none",
    ),
    UbRow(UbKind.NON_TERMINATING_LOOP, _C, ("6.8.5p6",), "none: a run past its step limit is no evidence", "none"),
)

#: Hazards that refuse a run for a reason other than undefined behaviour:
#: floating-point results the emulator or another build may compute
#: differently (Annex F rounding, NaN payloads).
NON_UB_HAZARDS: FrozenSet[HazardKind] = frozenset({
    HazardKind.FP_NAN_OPERAND, HazardKind.FP_ROUNDING_SENSITIVE, HazardKind.FP_EMULATION_MISMATCH,
})


def row(kind: UbKind) -> UbRow:
    for item in UB_TABLE:
        if item.kind is kind:
            return item
    raise KeyError(kind)


@dataclass(frozen=True)
class MonitorEntry:
    kind: UbKind
    state: MonitorState
    #: how often the state's cause occurred (rule applications for
    #: CHECKED_ABSENT, kept observations for UNVERIFIABLE_KEPT, 1 for a hazard)
    count: int = 0


@dataclass(frozen=True)
class MonitorRecord:
    """One run's states, one per row of the table."""

    table_version: str
    tracked: bool
    entries: Tuple[MonitorEntry, ...]

    def state(self, kind: UbKind) -> MonitorState:
        for entry in self.entries:
            if entry.kind is kind:
                return entry.state
        raise KeyError(kind)

    @property
    def u_run_closed(self) -> bool:
        """This run's half of ``m1_closed``."""
        return self.tracked and all(
            entry.state in CLOSED_STATES for entry in self.entries if row(entry.kind).ub_class is UbClass.U_RUN
        )

    def open_kinds(self) -> Tuple[UbKind, ...]:
        """``U_RUN`` rows not in a closed state (why M1 is open on this run)."""
        return tuple(
            entry.kind for entry in self.entries
            if row(entry.kind).ub_class is UbClass.U_RUN and entry.state not in CLOSED_STATES
        )

    def to_json(self) -> Dict[str, Any]:
        """Fixed keys, one per row (the size is bounded by the table)."""
        return {
            "schema": UB_MONITOR_RECORD_SCHEMA,
            "table": self.table_version,
            "tracked": self.tracked,
            "states": {entry.kind.value: entry.state.value for entry in self.entries},
            "counts": {entry.kind.value: entry.count for entry in self.entries if entry.count},
        }


def _flags_hold(result: ExecutionResult, flags: Iterable[str]) -> bool:
    return all(getattr(result, flag) is True for flag in flags)


#: Kinds that reach a returned value without being undefined behaviour: a
#: returned pointer is valid C (only its value depends on the placement).
_RETURNED_NOT_UB = frozenset({HazardKind.STACK_ADDRESS, HazardKind.IMAGE_ADDRESS})


def _occurrences(result: ExecutionResult) -> FrozenSet[HazardKind]:
    """The hazards of the run and the doubts that reached an observed register.

    A doubt in a returned value (``ObservedRegister.unreliable``: a signed
    overflow's result, an out-of-range conversion, a shift or a division the
    monitors doubt) refuses the comparison of that register, not the run; it
    is still an occurrence on the run and its row records it.
    """
    kinds = {hazard.kind for hazard in result.hazards}
    for _, observed in result.observed_registers:
        for name in observed.unreliable:
            try:
                kind = HazardKind(name)
            except ValueError:
                continue
            if kind not in _RETURNED_NOT_UB:
                kinds.add(kind)
    return frozenset(kinds)


def monitor_record(result: ExecutionResult) -> MonitorRecord:
    """The run's state for every row of the table (derived from the result only)."""
    from scripts.function_tracer_pcode.concrete.executor import OverflowDisposition

    hazards = _occurrences(result)
    events = dict(result.ub_rule_events)
    unused = sum(o.count for o in result.integer_overflows if o.disposition is OverflowDisposition.VALUE_NOT_USED)
    if unused:
        events[RuleEvent.UNUSED_OVERFLOW.value] = unused
    operations = dict(result.operation_counts)
    entries = []
    for item in UB_TABLE:
        state: Optional[MonitorState] = None
        count = 0
        for kind, mapped in item.hazards:
            if kind in hazards and (state is None or _RANK[mapped] > _RANK[state]):
                state, count = mapped, 1
        if state is None:
            kept = sum(events.get(event.value, 0) for event in item.kept_events)
            tracked = _flags_hold(result, item.requires)
            if item.ub_class is not UbClass.U_RUN:
                state, count = (
                    (MonitorState.UNVERIFIABLE_KEPT, kept) if kept and _flags_hold(result, item.requires or (_UB_RULES,))
                    else (MonitorState.NOT_MONITORED, 0)
                )
            elif not tracked:
                state = MonitorState.NOT_MONITORED
            elif kept:
                state, count = MonitorState.UNVERIFIABLE_KEPT, kept
            else:
                exercised = (
                    sum(events.get(event.value, 0) for event in item.exercised_by_events)
                    + sum(operations.get(name, 0) for name in item.exercised_by_operations)
                )
                if exercised or item.always_exercised:
                    state, count = MonitorState.CHECKED_ABSENT, exercised
                else:
                    state = MonitorState.NOT_EXERCISED
        entries.append(MonitorEntry(item.kind, state, count))
    return MonitorRecord(UB_MONITOR_TABLE_VERSION, result.ub_rules_tracked is True, tuple(entries))


def tracked_events(result: ExecutionResult) -> bool:
    """Whether the run's rule events were recorded at all (a version 4 run)."""
    return result.ub_rules_tracked is True


def m1_closed(left: ExecutionResult, right: ExecutionResult) -> bool:
    """Both runs tracked and every ``U_RUN`` row of both closed (see the module docstring)."""
    return monitor_record(left).u_run_closed and monitor_record(right).u_run_closed


#: Rule events whose application read a program or ABI fact, and that fact.
_PERMIT_FACTS: Tuple[Tuple[RuleEvent, FactKind], ...] = (
    # the region of an address: the blocks Ghidra loaded and their attributes
    (RuleEvent.MEMORY_ACCESS, FactKind.PROGRAM_IMAGE),
    (RuleEvent.IMAGE_STORE, FactKind.PROGRAM_IMAGE),
    # the stack conventions and the callee-saved registers of the ABI model
    (RuleEvent.STACK_ACCESS, FactKind.ABI_MODEL),
    (RuleEvent.STACK_POINTER_WRITE, FactKind.ABI_MODEL),
    (RuleEvent.ENTRY_VALUE_MOVE, FactKind.ABI_MODEL),
    # the function entries of Ghidra's analysis
    (RuleEvent.INDIRECT_CALL, FactKind.PROGRAM_CODE_MODEL),
)


def permit_fact_kinds(result: ExecutionResult) -> FrozenSet[FactKind]:
    """The facts the rules that *allowed* something on this run read.

    Refusals read facts too, but a refusal only removes evidence, so it adds
    nothing to what evidence relies on.  A confirmed difference relies on the
    facts of every rule that let one of its runs through.
    """
    events = dict(result.ub_rule_events)
    return frozenset(kind for event, kind in _PERMIT_FACTS if events.get(event.value, 0) > 0)


def pair_monitor_json(left: ExecutionResult, right: ExecutionResult) -> Dict[str, Any]:
    """The pair's M1 record of a confirmed replay (the artifact binds it)."""
    records = (monitor_record(left), monitor_record(right))
    return {
        "schema": UB_MONITOR_RECORD_SCHEMA,
        "table": UB_MONITOR_TABLE_VERSION,
        "m1_closed": records[0].u_run_closed and records[1].u_run_closed,
        "open": [[kind.value for kind in record.open_kinds()] for record in records],
    }


def table_to_json() -> Tuple[Mapping[str, Any], ...]:
    """The table as data (documentation, the paper's table)."""
    return tuple(
        {
            "kind": item.kind.value,
            "class": item.ub_class.value,
            "clauses": list(item.clauses),
            "m1_rule": item.m1_rule,
            "m2_status": item.m2_status,
            "hazards": [[kind.value, state.value] for kind, state in item.hazards],
            "kept_events": [event.value for event in item.kept_events],
        }
        for item in UB_TABLE
    )
