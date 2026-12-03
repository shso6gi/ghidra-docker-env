# -*- coding: utf-8 -*-
"""The input-validity rules and the UB monitoring table of concrete runs (#331, F0).

Pure Python: the rules are driven through the production ``RunObserver`` by
the P-code machine of ``test_concrete_value_monitor`` (every run is also
replayed from its recorded events), with the program facts an executor
reports (``RunSetup.ub_rule_facts``).  Real-binary counterparts are the
``f0probe_*`` fixtures (``test_issue331_probe_fixtures``).
"""
import json
from pathlib import Path

import pytest

from scripts.function_tracer_pcode.concrete.comparison import NoEvidenceReason, compare_runs
from scripts.function_tracer_pcode.concrete.executor import ExecutionResult, Hazard, HazardKind, Termination
from scripts.function_tracer_pcode.concrete.recording import replay_trace
from scripts.function_tracer_pcode.concrete.run_observer import RegisterFact, RunSetup, Varnode
from scripts.function_tracer_pcode.concrete.ub_monitor import (
    CLOSED_STATES,
    NON_UB_HAZARDS,
    UB_TABLE,
    MonitorState,
    UbClass,
    UbKind,
    m1_closed,
    monitor_record,
    permit_fact_kinds,
    row,
)
from scripts.function_tracer_pcode.core.fact_reliance import FactKind
from scripts.function_tracer_pcode.tests.unit.test_concrete_value_monitor import (
    CODE,
    RET,
    SP,
    C,
    Machine,
    R,
    U,
    op,
)

H = HazardKind
X0R, X1R, X19R, X30R, SPV = R(0x4000, 8), R(0x4008, 8), R(0x4098, 8), R(0x40F0, 8), R(0x8, 8)
IMAGE = ((0x100000, 0x110000), (0x110000, 0x120000))
READ_ONLY = ((0x110000, 0x118000),)
EXTERNAL = ((0x200000, 0x201000),)
ENTRIES = (0x1000, 0x3000)
FIXTURES = Path(__file__).resolve().parents[1] / "fixtures" / "concrete"


def _machine(arguments=(("x0", 5),), facts=True):
    """x0.. bound as inputs, x19 a callee-saved register, x30 the return address."""
    from scripts.function_tracer_pcode.concrete.executor import EntryState, ExecutionRequest
    from scripts.function_tracer_pcode.concrete.recording import RecordingObserver
    from scripts.function_tracer_pcode.concrete.run_observer import RunObserver

    m = Machine.__new__(Machine)
    m.big_endian = False
    m.fp_override = {}
    registers = (
        RegisterFact("x0", 0x4000, 8), RegisterFact("x1", 0x4008, 8), RegisterFact("x19", 0x4098, 8),
        RegisterFact("x30", 0x40F0, 8), RegisterFact("sp", 0x8, 8),
    )
    m.setup = RunSetup(
        big_endian=False, memory_space="ram", registers=registers, stack_pointer="sp",
        code_ranges=(CODE,), external_entries=((0x5000, "puts"),), writable_image_ranges=((0x118000, 0x120000),),
        processor="AARCH64", c_int_bytes=4, image_ranges=IMAGE,
        ub_rule_facts=facts, function_entries=ENTRIES, read_only_ranges=READ_ONLY, external_ranges=EXTERNAL,
        return_address_register="x30", entry_value_registers=("x19",),
    )
    regs = tuple(arguments) + (("x19", 0x5A5A000000001111), ("x30", RET), ("sp", SP))
    m.request = ExecutionRequest(
        0x1000,
        EntryState(regs, SP, RET, tuple((name, 8) for name, _ in arguments),
                   (("sp", H.STACK_ADDRESS), ("x30", H.IMAGE_ADDRESS))),
        ("x0",), 1000,
    )
    m.observer = RecordingObserver(RunObserver(m.setup, m.request))
    m.state = {}
    m.address = 0x1000
    for name, value in m.request.entry_state.registers:
        fact = m.setup.register(name)
        m.write(Varnode("register", fact.offset, fact.size), value)
    return m


def _kinds(result):
    return set(result.hazard_kinds())


def _state(result, kind):
    return monitor_record(result).state(kind)


# ------------------------------------------------------------------ the table

def test_every_hazard_kind_has_one_place_in_the_table():
    mapped = [kind for item in UB_TABLE for kind, _ in item.hazards]
    assert len(mapped) == len(set(mapped))
    assert set(mapped) | NON_UB_HAZARDS == set(HazardKind) and not set(mapped) & NON_UB_HAZARDS


def test_every_row_is_one_kind_and_only_u_run_rows_have_hazards():
    assert [item.kind for item in UB_TABLE] == list(UbKind)
    for item in UB_TABLE:
        assert item.clauses and item.m1_rule
        if item.ub_class is not UbClass.U_RUN:
            assert item.hazards == ()           # never refused, never CHECKED_ABSENT


def test_detected_comes_only_from_rules_the_binary_and_the_abi_decide():
    detected = {kind for item in UB_TABLE for kind, state in item.hazards if state is MonitorState.DETECTED}
    assert detected == {
        H.READ_ONLY_IMAGE_WRITE, H.DEAD_STACK_ACCESS, H.STACK_POINTER_ABOVE_ENTRY, H.RETURN_TARGET_MISMATCH,
        H.CALLEE_SAVED_ENTRY_VALUE_USED,
    }
    # P-code TRUNC does not keep the destination's signedness (fcvtzu is TRUNC in Ghidra's AArch64 model)
    assert {state for item in UB_TABLE for k, state in item.hazards if k is H.FP_TO_INTEGER_OUT_OF_RANGE} == {
        MonitorState.SUSPECTED}
    # what depends on the loader's model or on the analysis is never DETECTED
    for kind in (H.ADDRESS_OUTSIDE_PROGRAM_STORAGE, H.UNESTABLISHED_ADDRESS_BASE, H.CALLER_FRAME_ACCESS,
                 H.CALL_TARGET_NOT_KNOWN_ENTRY, H.INPUT_DEPENDENT_ADDRESS, H.UNDEFINED_MEMORY_READ):
        assert {state for item in UB_TABLE for k, state in item.hazards if k is kind} == {MonitorState.UNVERIFIABLE_REFUSED}


def _clean(**kw):
    kw.setdefault("fp_operations_tracked", True)
    kw.setdefault("integer_ub_operations_tracked", True)
    kw.setdefault("address_provenance_tracked", True)
    kw.setdefault("ub_rules_tracked", True)
    return ExecutionResult(Termination.RETURNED, 1, **kw)


def test_a_record_has_every_row_and_untracked_rules_are_never_checked_absent():
    record = monitor_record(_clean(ub_rules_tracked=False))
    assert [e.kind for e in record.entries] == list(UbKind)
    assert set(record.to_json()["states"]) == {k.value for k in UbKind}
    for item in UB_TABLE:
        if "ub_rules_tracked" in item.requires:
            assert record.state(item.kind) is MonitorState.NOT_MONITORED
    assert not record.u_run_closed


def test_u_src_and_u_ct_rows_do_not_affect_m1():
    shifted = _clean(ub_rule_events=(("NEGATIVE_LEFT_SHIFT", 3),))
    record = monitor_record(shifted)
    assert record.state(UbKind.NEGATIVE_LEFT_SHIFT) is MonitorState.UNVERIFIABLE_KEPT
    assert record.state(UbKind.COMPILE_TIME_EXPLOITED) is MonitorState.NOT_MONITORED
    for item in UB_TABLE:
        if item.ub_class is not UbClass.U_RUN:
            assert record.state(item.kind) is not MonitorState.CHECKED_ABSENT
    assert record.u_run_closed and m1_closed(shifted, shifted)


def test_a_kept_u_run_observation_leaves_m1_open_and_refuses_nothing():
    varying = _clean(ub_rule_events=(("MEMORY_ACCESS", 4), ("VARYING_STACK_OFFSET", 2)))
    assert _state(varying, UbKind.INPUT_DEPENDENT_OBJECT_ACCESS) is MonitorState.UNVERIFIABLE_KEPT
    assert not m1_closed(varying, _clean()) and varying.hazards == ()


def test_a_hazard_gives_its_state_and_the_most_severe_wins():
    run = _clean(hazards=(Hazard(H.CALLER_FRAME_ACCESS), Hazard(H.STACK_POINTER_ABOVE_ENTRY)))
    assert _state(run, UbKind.CALLER_STORAGE) is MonitorState.DETECTED
    assert _state(_clean(hazards=(Hazard(H.UNDEFINED_REGISTER_READ),)), UbKind.UNINITIALIZED_VALUE) \
        is MonitorState.UNVERIFIABLE_REFUSED


def test_checked_absent_needs_an_exercise_and_not_exercised_still_closes():
    assert _state(_clean(), UbKind.CONST_OBJECT_MODIFICATION) is MonitorState.NOT_EXERCISED
    assert _state(_clean(operation_counts=(("STORE", 2),)), UbKind.CONST_OBJECT_MODIFICATION) \
        is MonitorState.CHECKED_ABSENT
    assert MonitorState.NOT_EXERCISED in CLOSED_STATES and m1_closed(_clean(), _clean())


def test_permits_read_facts_only_when_applied():
    assert permit_fact_kinds(_clean()) == frozenset()
    events = (("MEMORY_ACCESS", 1), ("STACK_ACCESS", 1), ("INDIRECT_CALL", 1))
    assert permit_fact_kinds(_clean(ub_rule_events=events)) == {
        FactKind.PROGRAM_IMAGE, FactKind.ABI_MODEL, FactKind.PROGRAM_CODE_MODEL,
    }


# ---------------------------------------------------------------- the rules

def test_a_clean_run_is_tracked_and_closes_m1():
    m = _machine()
    m.ins(op("INT_ADD", X0R, X0R, C(1, 8)))
    result = m.ret()
    assert result.ub_rules_tracked and result.hazards == () and monitor_record(result).u_run_closed


def test_without_the_executors_facts_nothing_runs_and_the_comparison_refuses():
    m = _machine(facts=False)
    m.ins(op("STORE", None, C(0x1B1, 8), C(0x110010, 8), X0R))
    result = m.ret()
    assert not result.ub_rules_tracked and result.ub_rule_events == () and result.hazards == ()
    from scripts.function_tracer_pcode.tests.unit.test_concrete_foundation import _plan
    assert compare_runs(_plan(), result, result).reason is NoEvidenceReason.UB_RULES_NOT_TRACKED


def test_a_store_into_read_only_data_is_detected():
    m = _machine()
    m.ins(op("STORE", None, C(0x1B1, 8), C(0x110010, 8), X0R))
    result = m.ret()
    assert _kinds(result) == {H.READ_ONLY_IMAGE_WRITE}
    assert _state(result, UbKind.CONST_OBJECT_MODIFICATION) is MonitorState.DETECTED


def test_a_store_into_writable_data_is_allowed():
    m = _machine()
    m.ins(op("STORE", None, C(0x1B1, 8), C(0x118010, 8), X0R))
    result = m.ret()
    assert result.hazards == () and dict(result.ub_rule_events)["IMAGE_STORE"] == 1


@pytest.mark.parametrize("base", ["image", "stack", "none"])
def test_an_input_derived_address_is_refused_not_detected(base):
    m = _machine(arguments=(("x0", 3),))
    if base == "image":
        m.ins(op("INT_ADD", U(0x10, 8), C(0x110000, 8), X0R))          # tbl[x] (adrp-folded base)
    elif base == "stack":
        m.ins(op("INT_ADD", U(0x10, 8), SPV, X0R), op("INT_SUB", U(0x10, 8), U(0x10, 8), C(64, 8)))
    else:
        m.ins(op("COPY", U(0x10, 8), X0R))                               # *(int *)x
    if base == "none":
        m.write(Varnode("ram", 3, 4), 0)
    m.ins(op("LOAD", R(0x4000, 4), C(0x1B1, 8), U(0x10, 8)))
    result = m.ret()
    assert H.INPUT_DEPENDENT_ADDRESS in _kinds(result) or base == "none"
    assert _state(result, UbKind.INPUT_DEPENDENT_OBJECT_ACCESS) is not MonitorState.DETECTED
    assert all(state is not MonitorState.DETECTED for state in (
        _state(result, UbKind.INPUT_DEPENDENT_OBJECT_ACCESS), _state(result, UbKind.INVALID_ADDRESS)))


def test_an_address_the_loader_left_unresolved_is_refused_not_detected():
    # a GOT entry the loader did not relocate (MIPS clang) or an external symbol's block
    for address in (0x13098, 0x200010):
        m = _machine()
        m.write(Varnode("ram", address, 8), 7)
        m.ins(op("LOAD", X1R, C(0x1B1, 8), C(address, 8)))
        result = m.ret()
        assert _kinds(result) >= {H.ADDRESS_OUTSIDE_PROGRAM_STORAGE}
        assert _state(result, UbKind.INVALID_ADDRESS) is MonitorState.UNVERIFIABLE_REFUSED


def test_a_constant_image_address_is_an_established_base():
    # MIPS ``lui``/``daddiu`` narrow constants: no mark, inside the image
    m = _machine()
    m.ins(op("COPY", U(0x10, 8), C(0x118000, 4)))
    m.ins(op("INT_ZEXT", U(0x18, 8), R(0x4000, 4)))
    m.ins(op("LOAD", X1R, C(0x1B1, 8), C(0x118000, 8)))
    result = m.ret()
    assert result.hazards == ()


def test_a_dead_stack_access_is_detected_and_a_pre_index_store_is_not():
    m = _machine()
    # ``stp x29, x30, [sp, #-16]!``: the store below the old sp, then sp moves down
    m.ins(op("INT_SUB", U(0x10, 8), SPV, C(16, 8)), op("STORE", None, C(0x1B1, 8), U(0x10, 8), X30R),
          op("COPY", SPV, U(0x10, 8)))
    m.ins(op("INT_ADD", SPV, SPV, C(16, 8)))
    assert m.ret().hazards == ()
    m = _machine()
    m.ins(op("INT_SUB", U(0x10, 8), SPV, C(32, 8)), op("LOAD", X1R, C(0x1B1, 8), U(0x10, 8)))
    result = m.ret()
    assert H.DEAD_STACK_ACCESS in _kinds(result)
    assert _state(result, UbKind.OBJECT_LIFETIME) is MonitorState.DETECTED


def test_the_callers_frame_is_refused_not_detected():
    m = _machine()
    m.ins(op("STORE", None, C(0x1B1, 8), SPV, X0R))                     # at the entry sp
    result = m.ret()
    assert _kinds(result) == {H.CALLER_FRAME_ACCESS}
    assert _state(result, UbKind.CALLER_STORAGE) is MonitorState.UNVERIFIABLE_REFUSED


def test_a_stack_pointer_above_entry_is_detected():
    m = _machine()
    m.ins(op("INT_ADD", SPV, SPV, C(16, 8)))
    m.ins(op("INT_SUB", SPV, SPV, C(16, 8)))
    result = m.ret()
    assert H.STACK_POINTER_ABOVE_ENTRY in _kinds(result)


def test_a_stack_pointer_value_not_reported_is_untracked():
    m = _machine()
    stop = m.observer.instruction(m.address)
    assert stop is None
    m.observer.decoded(m.address, (op("INT_SUB", SPV, SPV, C(16, 8)), op("INT_ADD", SPV, SPV, C(16, 8))))
    assert m.observer.value_request(0).output
    m.observer.op(0, None)                    # the executor omits the value it was asked for
    m.observer.op(1, None)
    m.address += 4
    result = m.ret()
    assert not result.ub_rules_tracked


def _call(m, target, mnemonic="CALL"):
    """``bl``/``blr``: x30 = next instruction, then the call; the machine continues at ``target``."""
    returns_to = m.address + 4
    m.ins(op("COPY", X30R, C(returns_to, 8)), op(mnemonic, None, C(target, 8) if mnemonic == "CALL" else X1R))
    m.address = target
    return returns_to


def _return(m, to):
    m.ins(op("RETURN", None, X30R))
    m.address = to


def test_calls_and_returns_through_the_shadow_stack():
    m = _machine(arguments=(("x0", 5), ("x1", 0x3000)))
    back = _call(m, 0x3000)
    _return(m, back)
    m.ins(op("COPY", X30R, C(RET, 8)))
    result = m.ret()
    # the callee's return (the machine's own return to the sentinel is no RETURN operation)
    assert result.hazards == () and dict(result.ub_rule_events)["RETURN"] == 1


def test_a_return_to_an_address_no_call_left_is_detected():
    m = _machine()
    m.ins(op("COPY", X30R, C(0x2000, 8)))                                  # the saved return address overwritten
    _return(m, 0x2000)
    m.ins(op("COPY", X30R, C(RET, 8)))
    result = m.ret()
    assert H.RETURN_TARGET_MISMATCH in _kinds(result)
    assert _state(result, UbKind.CONTROL_TRANSFER) is MonitorState.DETECTED


def test_an_indirect_call_must_reach_a_known_entry():
    m = _machine(arguments=(("x0", 5), ("x1", 0x2008)))
    m.ins(op("COPY", X1R, C(0x3000, 8)))
    back = _call(m, 0x3000, "CALLIND")
    _return(m, back)
    m.ins(op("COPY", X30R, C(RET, 8)))
    result = m.ret()
    assert result.hazards == () and dict(result.ub_rule_events)["INDIRECT_CALL"] == 1
    m = _machine()
    m.ins(op("COPY", X1R, C(0x2008, 8)))
    back = _call(m, 0x2008, "CALLIND")
    _return(m, back)
    m.ins(op("COPY", X30R, C(RET, 8)))
    result = m.ret()
    assert _kinds(result) == {H.CALL_TARGET_NOT_KNOWN_ENTRY}
    assert _state(result, UbKind.CONTROL_TRANSFER) is MonitorState.UNVERIFIABLE_REFUSED


def test_an_input_decided_indirect_target_is_refused():
    m = _machine(arguments=(("x0", 5), ("x1", 0x3000)))
    back = _call(m, 0x3000, "CALLIND")                                     # x1 is an input
    _return(m, back)
    m.ins(op("COPY", X30R, C(RET, 8)))
    result = m.ret()
    assert H.INPUT_DEPENDENT_CONTROL_TARGET in _kinds(result)


def test_a_call_without_its_return_address_is_kept_unchecked():
    m = _machine()
    m.ins(op("CALL", None, C(0x3000, 8)))                                  # x30 not written by this instruction
    m.address = 0x3000
    _return(m, 0x2004)
    m.ins(op("COPY", X30R, C(RET, 8)))
    result = m.ret()
    assert result.hazards == () and _state(result, UbKind.CONTROL_TRANSFER) is MonitorState.UNVERIFIABLE_KEPT
    assert not monitor_record(result).u_run_closed


@pytest.mark.parametrize("moves", [
    [op("STORE", None, C(0x1B1, 8), U(0x10, 8), X19R), op("LOAD", X19R, C(0x1B1, 8), U(0x10, 8))],
    [op("COPY", X1R, X19R), op("COPY", X19R, X1R)],
    # MIPS ``move``: ``or rd, rs, $zero``
    [op("INT_OR", X1R, X19R, C(0, 8)), op("INT_OR", X19R, X1R, C(0, 8))],
    [op("SUBPIECE", R(0x4008, 4), X19R, C(0, 4))],
])
def test_saving_and_restoring_a_callee_saved_register_is_not_a_use(moves):
    m = _machine()
    m.ins(op("INT_SUB", U(0x10, 8), SPV, C(16, 8)), op("COPY", SPV, U(0x10, 8)))
    m.ins(*moves)
    m.ins(op("INT_ADD", SPV, SPV, C(16, 8)))
    result = m.ret()
    assert result.hazards == () and result.ub_rules_tracked
    assert dict(result.ub_rule_events)["ENTRY_VALUE_MOVE"] >= 1


@pytest.mark.parametrize("use", [
    [op("INT_ADD", X0R, X19R, C(1, 8))],                                  # an uninitialised local in x19
    [op("INT_OR", X0R, X19R, C(4, 8))],
    [op("INT_SLESS", U(0x20, 1), X19R, C(0, 8)), op("CBRANCH", None, C(0x2000, 8), U(0x20, 1))],
    [op("COPY", X0R, X19R)],                                              # returned in x0
])
def test_using_a_callee_saved_entry_value_is_detected(use):
    m = _machine()
    m.ins(*use)
    result = m.ret()
    assert H.CALLEE_SAVED_ENTRY_VALUE_USED in _kinds(result)
    assert _state(result, UbKind.UNINITIALIZED_VALUE) is MonitorState.DETECTED


def test_a_move_whose_operand_values_were_not_reported_is_untracked():
    m = _machine()
    m.observer.instruction(m.address)
    m.observer.decoded(m.address, (op("INT_OR", X1R, X19R, C(0, 8)),))
    assert m.observer.value_request(0).inputs
    m.observer.op(0, None)
    m.address += 4
    assert not m.ret().ub_rules_tracked


def _loop(m, *, input_branch: bool, base):
    if input_branch:
        m.ins(op("INT_SLESS", U(0x20, 1), X0R, C(0, 8)), op("CBRANCH", None, C(0x2000, 8), U(0x20, 1)))
    for i in range(3):
        m.ins(op("INT_ADD", U(0x10, 8), base, C(i * 4, 8)), op("LOAD", R(0x4008, 4), C(0x1B1, 8), U(0x10, 8)))
        m.address -= 4                                                    # one instruction, executed again


def test_a_stack_offset_that_changes_after_an_input_branch_is_refused():
    m = _machine()
    m.ins(op("INT_SUB", SPV, SPV, C(64, 8)))
    _loop(m, input_branch=True, base=SPV)
    m.address += 4
    m.ins(op("INT_ADD", SPV, SPV, C(64, 8)))
    result = m.ret()
    assert H.VARYING_STACK_OFFSET_AFTER_INPUT_BRANCH in _kinds(result)


@pytest.mark.parametrize("stack", [True, False])
def test_other_changing_offsets_are_kept_and_leave_m1_open(stack):
    m = _machine()
    m.ins(op("INT_SUB", SPV, SPV, C(64, 8)))
    _loop(m, input_branch=not stack, base=SPV if stack else C(0x118000, 8))
    m.address += 4
    m.ins(op("INT_ADD", SPV, SPV, C(64, 8)))
    result = m.ret()
    assert result.hazards == ()
    assert _state(result, UbKind.INPUT_DEPENDENT_OBJECT_ACCESS) is MonitorState.UNVERIFIABLE_KEPT
    assert not monitor_record(result).u_run_closed


def test_a_negative_left_shift_is_recorded_never_refused():
    m = _machine(arguments=(("x0", (-3) & 0xFFFFFFFFFFFFFFFF),))
    m.ins(op("INT_LEFT", R(0x4000, 4), R(0x4000, 4), C(3, 4)))            # x * 8 by strength reduction
    result = m.ret()
    assert result.hazards == () and dict(result.ub_rule_events)["NEGATIVE_LEFT_SHIFT"] == 1
    assert _state(result, UbKind.NEGATIVE_LEFT_SHIFT) is MonitorState.UNVERIFIABLE_KEPT
    assert monitor_record(result).u_run_closed


def _double_bits(value):
    import struct
    return struct.unpack("<Q", struct.pack("<d", value))[0]


@pytest.mark.parametrize("value, kept", [(-2.5, True), (-0.5, False), (2.5, False)])
def test_a_conversion_to_a_negative_integer_is_kept_and_leaves_m1_open(value, kept):
    # (unsigned)-2.5 is undefined and (int)-2.5 is not; TRUNC says neither, so M1 stays open
    m = _machine(arguments=(("x0", 0), ("x1", _double_bits(value))))
    m.ins(op("TRUNC", U(0x10, 4), R(0x4008, 8)), op("INT_ZEXT", R(0x4000, 8), U(0x10, 4)))
    result = m.ret()
    assert result.hazards == ()
    assert (dict(result.ub_rule_events).get("NEGATIVE_FP_TO_INTEGER", 0) == 1) is kept
    expected = MonitorState.UNVERIFIABLE_KEPT if kept else MonitorState.CHECKED_ABSENT
    assert _state(result, UbKind.FP_TO_INTEGER) is expected
    assert monitor_record(result).u_run_closed is not kept


def test_input_derived_return_values_stay_reliable():
    m = _machine()
    m.ins(op("INT_MULT", X0R, X0R, C(3, 8)))
    result = m.ret()
    assert result.observed("x0").reliable_low_bytes == 8 and result.observed("x0").unreliable == ()


# ------------------------------------------------------------- old traces

def test_a_version_3_trace_replays_untracked_and_is_refused():
    trace = json.loads((FIXTURES / "legacy" / "arm64_ackermann_returned_v3.json").read_text())
    assert trace["schema"] == "concrete-run-trace-v3"
    replayed, recorded = replay_trace(trace)
    assert replayed == recorded and not replayed.ub_rules_tracked and replayed.ub_rule_events == ()
    # a version 3 trace never runs the rules, even if its setup claimed the facts
    forged = dict(trace, setup=dict(trace["setup"], ub_rule_facts=True))
    assert not replay_trace(forged)[0].ub_rules_tracked
    from scripts.function_tracer_pcode.tests.unit.test_concrete_foundation import _plan
    assert compare_runs(_plan(), replayed, replayed).reason is NoEvidenceReason.UB_RULES_NOT_TRACKED


def test_a_version_4_trace_without_the_stack_pointer_values_is_untracked():
    trace = json.loads((FIXTURES / "arm64_ackermann_returned.json").read_text())
    replayed, recorded = replay_trace(trace)
    assert replayed == recorded and replayed.ub_rules_tracked
    # drop every reported operation output: the stack pointer / return address values vanish
    stripped = dict(trace, events=[e for e in trace["events"] if e[0] != "P"])
    assert not replay_trace(stripped)[0].ub_rules_tracked


# ------------------------------------------------------- the concrete proof

from scripts.function_tracer_pcode.checker.concrete_replay import (  # noqa: E402
    MONITOR_PERMIT_FACTS_PRODUCER_SITE,
    monitor_permit_facts,
)
from scripts.function_tracer_pcode.core.fact_reliance import FactSide  # noqa: E402
from scripts.function_tracer_pcode.proof.concrete_counterexample import (  # noqa: E402
    ConcreteSubject,
    MonitorPermitFacts,
    run_concrete_counterexample_proof,
    subject_reliance,
    verify_concrete_record,
)
from scripts.function_tracer_pcode.tests.unit.test_concrete_counterexample_lane import (  # noqa: E402
    Fixed,
    _clean as _run_result,
    _subjects,
)


def _with_permits(left, right):
    # no execution basis: what a confirmation adds to the closure is the permit facts alone
    base = _subjects(left, right, execution_basis=False)
    return tuple(
        ConcreteSubject(s.executor, s.abi, s.entry_address, s.locate, s.facts, s.side_facts, None,
                        monitor_permit_facts(s.facts, s.abi, side))
        for s, side in zip(base, (FactSide.LEFT, FactSide.RIGHT))
    )


def _prove(subjects):
    return run_concrete_counterexample_proof(
        ({"param_1_1": 3, "param_1_2": 3},), subjects, budget_seconds=30.0, step_limit=1000)


def _added(subjects):
    before = {r for r in subject_reliance(subjects).refs}
    artifact = _prove(subjects)
    return artifact, {(r.target.side, r.kind) for r in subject_reliance(subjects).refs} - {(r.target.side, r.kind) for r in before}


def test_a_confirmation_relies_on_the_facts_of_the_rules_that_allowed_its_runs():
    left = _run_result(13, ub_rule_events=(("MEMORY_ACCESS", 2), ("STACK_ACCESS", 1)))
    right = _run_result(14, ub_rule_events=(("INDIRECT_CALL", 1),))
    artifact, added = _added(_with_permits(Fixed(left), Fixed(right)))
    assert artifact.decisive
    assert added == {(FactSide.LEFT, FactKind.PROGRAM_IMAGE), (FactSide.LEFT, FactKind.ABI_MODEL),
                     (FactSide.RIGHT, FactKind.PROGRAM_CODE_MODEL)}
    handle = next(h for h in _with_permits(Fixed(left), Fixed(right))[0].permit_facts._handles.values())
    assert handle.provenance.producer_site == MONITOR_PERMIT_FACTS_PRODUCER_SITE


@pytest.mark.parametrize("right", [
    _run_result(13, ub_rule_events=(("MEMORY_ACCESS", 2),)),                                  # no difference
    _run_result(14, ub_rule_events=(("MEMORY_ACCESS", 2),),
                hazards=(Hazard(H.INPUT_DEPENDENT_ADDRESS, "LOAD"),)),                       # refused by a rule
    _run_result(14, ub_rule_events=(("MEMORY_ACCESS", 2),), ub_rules_tracked=False),          # untracked
], ids=["no-difference", "refused", "untracked"])
def test_no_confirmation_relies_on_nothing_more(right):
    left = _run_result(13, ub_rule_events=(("MEMORY_ACCESS", 2),))
    artifact, added = _added(_with_permits(Fixed(left), Fixed(right)))
    assert not artifact.decisive and added == set() and artifact.input_monitor is None


def test_a_confirmation_carries_the_pairs_m1_record_bound_in_its_digest():
    closed = _prove(_with_permits(Fixed(_run_result(13)), Fixed(_run_result(14))))
    assert closed.decisive and closed.input_monitor["m1_closed"] is True and closed.input_monitor["open"] == [[], []]
    kept = _prove(_with_permits(
        Fixed(_run_result(13, ub_rule_events=(("VARYING_IMAGE_OFFSET", 1),))), Fixed(_run_result(14))))
    assert kept.decisive and kept.input_monitor["m1_closed"] is False
    assert kept.input_monitor["open"] == [["INPUT_DEPENDENT_OBJECT_ACCESS"], []]
    record = json.loads(json.dumps(kept.to_json()))
    assert verify_concrete_record(record) and record["evidence"]["core"]["input_monitor"] == kept.input_monitor
    replay = record["attempts"]["replays"][0]
    assert replay["results"][0]["ub_monitor"]["states"]["INPUT_DEPENDENT_OBJECT_ACCESS"] == "UNVERIFIABLE_KEPT"


def test_permit_facts_are_typed_by_kind():
    facts = monitor_permit_facts({"sha256": "ab", "ghidra": "12"}, None, FactSide.LEFT)
    with pytest.raises(TypeError):
        MonitorPermitFacts({FactKind.ABI_MODEL: facts._handles[FactKind.PROGRAM_IMAGE]})
    with pytest.raises(ValueError):
        MonitorPermitFacts({}).rely_on({FactKind.PROGRAM_IMAGE})


def test_a_doubt_that_reached_the_returned_value_is_recorded_on_its_row():
    from scripts.function_tracer_pcode.concrete.observation import ObservedRegister
    overflowed = _clean(observed_registers=(("x0", ObservedRegister(1, 8, None, 0, ("SIGNED_OVERFLOW",))),))
    assert overflowed.hazards == ()
    assert _state(overflowed, UbKind.SIGNED_OVERFLOW) is MonitorState.SUSPECTED and not m1_closed(overflowed, overflowed)
    converted = _clean(observed_registers=(("x0", ObservedRegister(1, 8, None, 0, ("FP_TO_INTEGER_OUT_OF_RANGE",))),))
    assert _state(converted, UbKind.FP_TO_INTEGER) is MonitorState.SUSPECTED
    # a returned pointer is valid C: only its value depends on the placement
    pointer = _clean(observed_registers=(("x0", ObservedRegister(1, 8, None, 0, ("IMAGE_ADDRESS",))),))
    assert _state(pointer, UbKind.ADDRESS_PLACEMENT) is MonitorState.CHECKED_ABSENT


def test_an_overflow_whose_value_was_never_used_is_a_u_src_observation():
    from scripts.function_tracer_pcode.concrete.executor import IntegerOverflow, OverflowDisposition
    compared = _clean(integer_overflows=(IntegerOverflow(0x1000, "INT_SUB", 4, OverflowDisposition.VALUE_NOT_USED, 2),))
    record = monitor_record(compared)
    assert record.state(UbKind.UNUSED_SIGNED_OVERFLOW) is MonitorState.UNVERIFIABLE_KEPT
    assert record.state(UbKind.SIGNED_OVERFLOW) is not MonitorState.SUSPECTED and record.u_run_closed


def test_a_huge_allocation_moves_the_stack_pointer_down_not_above_entry():
    # ``int a[n]`` with n = INT_MAX: the stack pointer wraps below address 0; it did not move above
    m = _machine()
    m.ins(op("INT_SUB", SPV, SPV, C(0x40, 8)))
    m.ins(op("INT_ADD", U(0x10, 8), SPV, C(8, 8)), op("STORE", None, C(0x1B1, 8), U(0x10, 8), X0R))
    m.ins(op("INT_SUB", SPV, SPV, C(0x7FFFFFFFC0000000, 8)))
    m.ins(op("INT_ADD", SPV, SPV, C(0x7FFFFFFFC0000000, 8)))
    m.ins(op("INT_ADD", U(0x10, 8), SPV, C(8, 8)), op("LOAD", X1R, C(0x1B1, 8), U(0x10, 8)))
    m.ins(op("INT_ADD", SPV, SPV, C(0x40, 8)))
    result = m.ret()
    assert result.hazards == () and result.ub_rules_tracked
