# -*- coding: utf-8 -*-
"""The input-validity rules on real binaries (#331, F0): the ``f0probe_*`` fixtures.

``fixtures/concrete/f0probe.c`` built for AArch64 / MIPS64 with gcc / clang
(see its header), each run recorded by the production executor and replayed
here through the production observer (``test_concrete_recording`` checks that
every trace replays to its recorded result).  The probe's labels (UB or
valid, by C11 clause) are this test's knowledge, never the checker's.
"""
import json
from itertools import combinations
from pathlib import Path

import pytest

from scripts.function_tracer_pcode.concrete.abi import ArgClass
from scripts.function_tracer_pcode.concrete.comparison import ConcreteDifference, NoEvidenceReason, compare_runs
from scripts.function_tracer_pcode.concrete.executor import HazardKind, Termination
from scripts.function_tracer_pcode.concrete.observation import ReturnLocation, ReturnObservationPlan
from scripts.function_tracer_pcode.concrete.recording import replay_trace
from scripts.function_tracer_pcode.concrete.ub_monitor import MonitorState, UbKind, m1_closed, monitor_record

H = HazardKind
FIXTURES = Path(__file__).resolve().parents[1] / "fixtures" / "concrete"


def _run(name):
    return replay_trace(json.loads((FIXTURES / f"f0probe_{name}.json").read_text()))[0]


def _kinds(result):
    return set(result.hazard_kinds())


def test_the_probe_corpus_is_present_and_tracked():
    names = sorted(p.stem for p in FIXTURES.glob("f0probe_*.json"))
    assert len(names) == 37
    for name in names:
        assert _run(name[len("f0probe_"):]).ub_rules_tracked, name


# ----------------------------------------- UB inputs: refused or recorded (AC 16)

@pytest.mark.parametrize("name, hazard, kind, state", [
    # observed violations (the binary's facts and the ABI alone)
    ("arm64_clang_O0_a10_write_const", H.READ_ONLY_IMAGE_WRITE, UbKind.CONST_OBJECT_MODIFICATION, MonitorState.DETECTED),
    ("mips64_gcc_O0_a10_write_const", H.READ_ONLY_IMAGE_WRITE, UbKind.CONST_OBJECT_MODIFICATION, MonitorState.DETECTED),
    ("arm64_clang_O0_a9_dangling", H.DEAD_STACK_ACCESS, UbKind.OBJECT_LIFETIME, MonitorState.DETECTED),
    ("mips64_clang_O2_a9_dangling", H.DEAD_STACK_ACCESS, UbKind.OBJECT_LIFETIME, MonitorState.DETECTED),
    ("arm64_gcc_O0_a11_smash_return", H.RETURN_TARGET_MISMATCH, UbKind.CONTROL_TRANSFER, MonitorState.DETECTED),
    ("arm64_gcc_O0_a4_local_index_oob", H.CALLEE_SAVED_ENTRY_VALUE_USED, UbKind.UNINITIALIZED_VALUE,
     MonitorState.DETECTED),
    # conservative refusals (the binary cannot show the run valid)
    ("arm64_gcc_O2_a1_deref_int_global", H.INPUT_DEPENDENT_ADDRESS, UbKind.INPUT_DEPENDENT_OBJECT_ACCESS,
     MonitorState.UNVERIFIABLE_REFUSED),
    ("mips64_gcc_O2_a1_deref_int_global", H.INPUT_DEPENDENT_ADDRESS, UbKind.INPUT_DEPENDENT_OBJECT_ACCESS,
     MonitorState.UNVERIFIABLE_REFUSED),
    ("arm64_clang_O2_a3_const_index_oob", H.INPUT_DEPENDENT_ADDRESS, UbKind.INPUT_DEPENDENT_OBJECT_ACCESS,
     MonitorState.UNVERIFIABLE_REFUSED),
    ("arm64_clang_O2_a6_fn_param", H.INPUT_DEPENDENT_CONTROL_TARGET, UbKind.CONTROL_TRANSFER,
     MonitorState.UNVERIFIABLE_REFUSED),
])
def test_ub_inputs_are_refused_with_their_state(name, hazard, kind, state):
    result = _run(name)
    assert hazard in _kinds(result)
    assert monitor_record(result).state(kind) is state


def test_a_huge_allocation_is_not_taken_for_a_stack_pointer_above_entry():
    # ``int a[n]`` with n = INT_MIN: clang sizes it unsigned, the stack pointer moves down by
    # 8 GiB (wrapping below 0): the accesses after it are refused, never "above entry"
    result = _run("arm64_clang_O1_a7_vla_int_min")
    assert H.STACK_POINTER_ABOVE_ENTRY not in _kinds(result) and H.DEAD_STACK_ACCESS not in _kinds(result)
    assert H.INPUT_DEPENDENT_ADDRESS in _kinds(result)


def test_a_negative_left_shift_is_recorded_as_u_src_and_not_refused():
    result = _run("mips64_clang_O1_b1_neg_lshift")
    record = monitor_record(result)
    assert result.hazards == () and record.state(UbKind.NEGATIVE_LEFT_SHIFT) is MonitorState.UNVERIFIABLE_KEPT
    assert record.u_run_closed            # a U-src row never opens M1


# ---------------- what the loader's model decides is never DETECTED (AC 22)

@pytest.mark.parametrize("name, hazard, detail", [
    # AArch64 ``adrp`` page constant + input offset: the base is a table, refused (was DETECTED in the PoC)
    ("arm64_clang_O2_a3_const_masked", H.INPUT_DEPENDENT_ADDRESS, ""),
    # MIPS clang narrow constants + input offset
    ("mips64_clang_O1_a6_fn_table", H.INPUT_DEPENDENT_ADDRESS, ""),
    # a GOT entry the loader left unrelocated (MIPS clang): an address in no block
    ("mips64_clang_O1_a3_const_masked", H.ADDRESS_OUTSIDE_PROGRAM_STORAGE, ""),
    # the stack protector's guard through the GOT: the block of external symbols
    ("arm64_gcc_O0_n6_pass_local", H.ADDRESS_OUTSIDE_PROGRAM_STORAGE, "external block"),
])
def test_what_depends_on_the_loaders_model_is_refused_not_detected(name, hazard, detail):
    result = _run(name)
    assert hazard in _kinds(result)
    assert detail in dict((h.kind, h.detail) for h in result.hazards)[hazard]
    states = {entry.state for entry in monitor_record(result).entries}
    assert MonitorState.DETECTED not in states


def test_an_indirect_call_to_the_first_function_of_a_relocatable_object_is_allowed():
    # EqBench objects are ET_REL: ``lib`` is at offset 0 of ``.text`` (the PoC lost such entries)
    trace = json.loads((FIXTURES / "mips64_factorial_et_rel_first_function_call.json").read_text())
    result = replay_trace(trace)[0]
    assert dict(result.operation_counts)["CALLIND"] == 1 and result.hazards == ()
    assert dict(result.ub_rule_events)["INDIRECT_CALL"] == 1 and result.ub_rules_tracked
    assert result.observed("v0").value == 6           # factorial(3)


# ------------------------------------------- normal paths are kept (AC 17)

NORMAL = [
    "arm64_gcc_O2_n1_nonleaf", "arm64_clang_O0_n1_nonleaf", "mips64_gcc_O0_n1_nonleaf", "mips64_clang_O2_n1_nonleaf",
    "arm64_gcc_O0_n1_many_live", "mips64_clang_O1_n1_many_live", "arm64_gcc_O2_n3_tail", "mips64_clang_O2_n3_tail",
    "arm64_clang_O2_n6_pass_local", "mips64_clang_O0_n6_pass_local", "arm64_gcc_O0_n7_recursion",
    "mips64_gcc_O1_n7_recursion", "arm64_clang_O1_n8_stack_args", "mips64_gcc_O1_n8_stack_args",
    "arm64_clang_O2_n10_walk", "mips64_gcc_O3_n10_walk", "arm64_gcc_O2_a12_image_value", "mips64_gcc_O2_a12_image_value",
]


@pytest.mark.parametrize("name", NORMAL)
def test_normal_paths_are_not_refused(name):
    result = _run(name)
    assert result.termination is Termination.RETURNED and result.hazards == () and result.ub_rules_tracked
    record = monitor_record(result)
    assert not {e.state for e in record.entries} & {MonitorState.DETECTED, MonitorState.UNVERIFIABLE_REFUSED}


def test_callee_saved_registers_are_saved_and_restored_on_real_code():
    for name in ("arm64_gcc_O0_n1_many_live", "mips64_clang_O1_n1_many_live", "arm64_gcc_O0_n7_recursion"):
        events = dict(_run(name).ub_rule_events)
        assert events["ENTRY_VALUE_MOVE"] > 0 and events["RETURN"] > 1


def test_deep_recursion_returns_through_the_shadow_stack():
    events = dict(_run("arm64_gcc_O0_n7_recursion").ub_rule_events)
    assert events["RETURN"] == 11 and "RETURN_UNCHECKED" not in events


@pytest.mark.parametrize("name, hazard", [
    # approved conservative refusals of valid inputs: an image table indexed by the input (Q1 plan A),
    # a stack offset changing after an input-decided branch (Q2 B_stack)
    ("arm64_clang_O2_a3_const_masked", H.INPUT_DEPENDENT_ADDRESS),
    ("mips64_clang_O1_a6_fn_table", H.INPUT_DEPENDENT_ADDRESS),
    ("mips64_clang_O1_a4_loop_bound", H.VARYING_STACK_OFFSET_AFTER_INPUT_BRANCH),
])
def test_valid_inputs_refused_only_by_the_approved_conservative_rules(name, hazard):
    assert _kinds(_run(name)) == {hazard}


# ----------------------------- same source, two builds: no difference (AC 18)

def _plan(name, result):
    register = "x0" if name.startswith("arm64") else "v0"
    width = 8 if "n8_stack_args" in name else 4
    return ReturnLocation(ArgClass.INT, register, 8, width)


SAME_SOURCE = {
    "n1_nonleaf": ["arm64_gcc_O2", "arm64_clang_O0", "mips64_gcc_O0", "mips64_clang_O2"],
    "n1_many_live": ["arm64_gcc_O0", "mips64_clang_O1"],
    "n3_tail": ["arm64_gcc_O2", "mips64_clang_O2"],
    "n6_pass_local": ["arm64_clang_O2", "mips64_clang_O0"],
    "n7_recursion": ["arm64_gcc_O0", "mips64_gcc_O1"],
    "n8_stack_args": ["arm64_clang_O1", "mips64_gcc_O1"],
    "n10_walk": ["arm64_clang_O2", "mips64_gcc_O3"],
}


def test_same_source_builds_execute_and_never_confirm_a_difference():
    executed = 0
    for function, builds in SAME_SOURCE.items():
        for left, right in combinations(builds, 2):
            names = (f"{left}_{function}", f"{right}_{function}")
            runs = tuple(_run(n) for n in names)
            assert all(r.termination is Termination.RETURNED for r in runs)
            executed += 1
            plan = ReturnObservationPlan(ArgClass.INT, tuple(_plan(n, r) for n, r in zip(names, runs)), False)
            outcome = compare_runs(plan, *runs)
            assert not isinstance(outcome, ConcreteDifference), names
            assert outcome.reason is NoEvidenceReason.NO_DIFFERENCE_OBSERVED, names
    assert executed == 12


# -------------------------- compile-time-exploited UB: M1's limit (AC 19)

def test_a_u_ct_difference_leaves_both_runs_m1_closed_and_claims_no_validity():
    # ``int y; if (c) y = ...; return y * 3 + 1`` with c = 0: clang folds the uninitialised y to x,
    # gcc to 0 -- neither run reads anything uninitialised, both are clean and M1-closed
    left, right = _run("arm64_clang_O1_b5_uninit_callee_saved"), _run("arm64_gcc_O1_b5_uninit_callee_saved")
    plan = ReturnObservationPlan(ArgClass.INT, (ReturnLocation(ArgClass.INT, "x0", 8, 4),) * 2, False)
    assert isinstance(compare_runs(plan, left, right), ConcreteDifference)
    assert m1_closed(left, right)
    for run in (left, right):
        record = monitor_record(run)
        # the record does not say the input is valid: U-ct is never monitored
        assert record.state(UbKind.COMPILE_TIME_EXPLOITED) is MonitorState.NOT_MONITORED
        assert record.state(UbKind.UNINITIALIZED_VALUE) is MonitorState.CHECKED_ABSENT
