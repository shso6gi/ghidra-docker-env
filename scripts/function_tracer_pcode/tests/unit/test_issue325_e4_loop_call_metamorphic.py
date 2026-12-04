# -*- coding: utf-8 -*-
"""Issue #325 (E4 PR-B): the metamorphic layer of the loop and call-effect declarations.

Each declaration of ``test_issue325_e4_loop_call_declarations`` rests on recorded
production pairs (``tests/fixtures/pcode_concrete``, recorded with
``--wrapper-identity per_call``: JPype's wrapper identity, so the counted-loop
summarizer takes production's path).  Every pair runs through the whole
production path once per perturbation of the declared obligation's producer
(``tests/fixtures/pcode/concrete_metamorphic.py``, one child process each); the
concrete evidence is produced again on the analyses the adapter received with
the input pinned to the unperturbed run's confirmed difference.

What is asserted, per pair:

* **the SMT side needs the obligation**: the production run tried an SMT witness
  whose two runs returned and gave the same registers (the SMT model's
  difference is not a behaviour) while the declared reason was the only row
  besides SAT-safety (``loopmult10_foo_N_B1_O_B1`` for the recurrence proposal,
  ``barthe_f_N_B8_O_B1`` for the counted-loop relation,
  ``factorial_factorial_N_B11_O_B9`` for the call semantics);
* **the confirmed difference does not rely on it**: perturbing the producer
  changes the rows (another closed form; the relation rows retyped; every direct
  call ineligible as not total / trap-free) but not the
  analyses the concrete proof reads, and the pinned evidence is the same, digest
  for digest;
* the lane: a declared row is ``DISJOINT`` for the concrete closure, an
  undeclared one (``loop_summary_structure_correspondence_unproven``) still
  blocks it; the conditional column follows (NOT_EQ exactly when only declared
  rows remain);
* **positive control**: a parameter storage changed upstream does not reproduce
  the evidence (the replays see a dependence when there is one).

Like the recorded production pair (AC 23), the replays need the z3 CLI on
``PATH`` and fail rather than skip without it.
"""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest

from scripts.function_tracer_pcode.tests.fixtures.pcode.replay_validation import run_replay_worker

pytestmark = pytest.mark.recorded_replay

FIXTURES = Path(__file__).resolve().parents[1] / "fixtures" / "pcode_concrete"
BUDGET_SECONDS = 600
WORKER = "scripts.function_tracer_pcode.tests.fixtures.pcode.concrete_metamorphic"
CONCRETE = "CONDITIONAL_CONCRETE_COUNTEREXAMPLE"
SAT = frozenset({
    "counterexample_analysis_safety_unproven",
    "counterexample_partition_replay_ambiguous",
    "counterexample_replay_unproven",
})
BLOCKING = ("blocks_disequivalence", "blocks_decision")

#: case -> (the declared reason it represents, the perturbations of its producer)
CASES = {
    "loopmult10_foo_N_B1_O_B1": (
        "recurrence_proposal_validation_unproven", ("recurrence_proposal_altered", "parameter_storage_shift"),
    ),
    "loop5_f_N_B1_O_B1": (
        "loop_exact_summary_relation_unproven", ("loop_relation_as_exact", "loop_relation_as_structure"),
    ),
    "factorial_factorial_N_B11_O_B9": ("pure_call_semantics_unproven", ("call_eligibility_widened",)),
}
#: case -> the reason whose SMT witness ran to equal registers (no confirmed difference)
VALUE_MATCH_ONLY = {"barthe_f_N_B8_O_B1": "loop_exact_summary_relation_unproven"}


def _run(work: Path, case: str, perturbation: str, pin=None):
    output = work / f"{case}-{perturbation}.json"
    argv = [sys.executable, "-B", "-m", WORKER, "--case-dir", str(FIXTURES / case), "--case-id", case,
            "--perturbation", perturbation, "--output", str(output)]
    if pin is not None:
        argv += ["--pin", json.dumps(pin)]
    returncode, stdout, stderr = run_replay_worker(
        argv, case_id=case, variant=f"metamorphic-{perturbation}", budget_seconds=BUDGET_SECONDS,
    )
    assert returncode == 0 and output.is_file(), (case, perturbation, stdout[-4000:], stderr[-4000:])
    return json.loads(output.read_text(encoding="utf-8"))


@pytest.fixture(scope="module")
def reports():
    if shutil.which("z3") is None:
        raise AssertionError("the metamorphic replays need the z3 CLI on PATH")
    with tempfile.TemporaryDirectory(prefix="loop-call-metamorphic-") as work:
        work = Path(work)
        cases = [*CASES, *VALUE_MATCH_ONLY]
        with ThreadPoolExecutor(max_workers=len(cases)) as pool:
            baselines = dict(zip(cases, pool.map(lambda case: _run(work, case, "none"), cases)))
        jobs = [(case, name) for case, (_reason, names) in CASES.items() for name in names]
        for case in CASES:
            assert baselines[case]["pin"], f"{case}: the unperturbed run confirmed no difference to pin"
        with ThreadPoolExecutor(max_workers=len(jobs)) as pool:
            perturbed = dict(zip(jobs, pool.map(
                lambda job: _run(work, job[0], job[1], baselines[job[0]]["pin"]), jobs,
            )))
        return {(case, "none"): report for case, report in baselines.items()} | perturbed


def _blocking(report):
    return {row["reason_id"] for row in report["active_rows"] if row["decision_effect"] in BLOCKING}


def _causes(report, reason):
    return sorted(row["cause_id"] for row in report["active_rows"] if row["reason_id"] == reason)


def _replays(report):
    replay = (report.get("lane") or {}).get("concrete_replay") or {}
    return [item for item in (replay.get("attempts") or {}).get("replays") or () if isinstance(item, dict)]


def _value_match(replay):
    """Both runs returned and the observed registers are equal (not only the compared bits)."""
    results = replay.get("results") or []
    return (
        replay.get("status") == "NO_EVIDENCE" and str(replay.get("reason")) == "NO_DIFFERENCE_OBSERVED"
        and len(results) == 2 and all(item.get("termination") == "RETURNED" for item in results)
        and results[0].get("observed_registers") == results[1].get("observed_registers")
    )


def _scope_bases(report):
    """reason -> the bases of its causes for the concrete difference."""
    scope = report["conditional_obligation_scope"]
    index = [item["proof_kind"] for item in scope["evidence"]].index(CONCRETE)
    reasons = {row["cause_id"]: row["reason_id"] for row in report["active_rows"]}
    bases = {}
    for cause in scope["causes"]:
        bases.setdefault(reasons[cause["cause_id"]], set()).add(cause["bases"][index])
    return bases


def test_every_replay_stays_inside_its_recording(reports):
    for (case, name), report in reports.items():
        assert report["failure"] is None, (case, name, report["failure"])
        assert report["missing_accesses"] == {"left": [], "right": []}, (case, name)
        assert report["adapter_calls"] >= 1, (case, name)
        if name not in ("none", "parameter_storage_shift"):
            # the perturbation reached its producer
            assert report["perturbation_notes"], (case, name)


@pytest.mark.parametrize("case", sorted([*CASES, *VALUE_MATCH_ONLY]))
def test_the_recording_reproduces_the_production_rows(case, reports):
    report = reports[(case, "none")]
    reason = CASES[case][0] if case in CASES else VALUE_MATCH_ONLY[case]
    assert report["final_outcome"] == "UNKNOWN"
    assert reason in _blocking(report)


@pytest.mark.parametrize("case", ["loopmult10_foo_N_B1_O_B1", "barthe_f_N_B8_O_B1",
                                  "factorial_factorial_N_B11_O_B9"])
def test_the_smt_side_needs_the_obligation(case, reports):
    """An SMT witness whose runs returned equal registers, while the declared reason was
    the only blocking row besides SAT-safety: the SMT model's difference was not real."""
    report = reports[(case, "none")]
    reason = CASES[case][0] if case in CASES else VALUE_MATCH_ONLY[case]
    assert _blocking(report) - SAT == {reason}
    replays = _replays(report)
    assert any(_value_match(item) for item in replays), replays
    assert all(item.get("origin") == "smt_witness" for item in replays if _value_match(item))


@pytest.mark.parametrize("case", sorted(CASES))
def test_the_pinned_input_reproduces_the_production_difference(case, reports):
    baseline = reports[(case, "none")]
    production = baseline["production_evidence"]["core"]["difference"]
    pinned = baseline["pinned"]
    assert pinned["status"] == "confirmed"
    for member in ("compared", "observed_values", "requests"):
        assert pinned["core"]["difference"][member] == production[member], member
    assert pinned["core"]["difference"]["input"]["values"] == baseline["pin"]
    assert pinned["core"]["reliance"] == baseline["production_evidence"]["core"]["reliance"]
    assert pinned["core"]["reliance"]["basis"] == "CLOSURE"


@pytest.mark.parametrize("case,name", [(case, name) for case, (_r, names) in sorted(CASES.items())
                                       for name in names if name != "parameter_storage_shift"])
def test_a_producer_perturbation_leaves_the_analyses_and_the_evidence_as_they_were(case, name, reports):
    baseline, report = reports[(case, "none")], reports[(case, name)]
    reason = CASES[case][0]
    # the perturbation changed what the obligation's producer emitted ...
    assert (_blocking(report), _causes(report, reason)) != (_blocking(baseline), _causes(baseline, reason))
    # ... and nothing the concrete proof reads, nor what it proved on the pinned input
    assert report["analysis_surface"] == baseline["analysis_surface"]
    assert report["observation_inputs_digest"] == baseline["observation_inputs_digest"]
    assert report["pinned"]["status"] == "confirmed"
    assert report["pinned"]["core"] == baseline["pinned"]["core"]
    assert report["pinned"]["core_digest"] == baseline["pinned"]["core_digest"]


def test_an_altered_closed_form_is_another_proposal(reports):
    baseline = reports[("loopmult10_foo_N_B1_O_B1", "none")]
    report = reports[("loopmult10_foo_N_B1_O_B1", "recurrence_proposal_altered")]
    reason = "recurrence_proposal_validation_unproven"
    assert _causes(report, reason) and not set(_causes(report, reason)) & set(_causes(baseline, reason))


def test_a_widened_call_eligibility_is_another_call_semantics_row(reports):
    baseline = reports[("factorial_factorial_N_B11_O_B9", "none")]
    report = reports[("factorial_factorial_N_B11_O_B9", "call_eligibility_widened")]
    reason = "pure_call_semantics_unproven"
    assert _causes(report, reason) and _causes(report, reason) != _causes(baseline, reason)


def test_retyping_the_relation_rows_moves_them_between_the_loop_reasons(reports):
    baseline = reports[("loop5_f_N_B1_O_B1", "none")]
    exact = reports[("loop5_f_N_B1_O_B1", "loop_relation_as_exact")]
    structure = reports[("loop5_f_N_B1_O_B1", "loop_relation_as_structure")]
    assert {"loop_exact_summary_relation_unproven", "loop_summary_structure_correspondence_unproven"} \
        <= _blocking(baseline)
    assert "loop_summary_structure_correspondence_unproven" not in _blocking(exact)
    assert "loop_exact_summary_relation_unproven" not in _blocking(structure)


#: (case, perturbation) -> the conditional column under the production declarations
CONDITIONAL = {
    ("loopmult10_foo_N_B1_O_B1", "none"): "NOT_EQ",
    ("loopmult10_foo_N_B1_O_B1", "recurrence_proposal_altered"): "NOT_EQ",
    ("loop5_f_N_B1_O_B1", "none"): "UNKNOWN",                  # the structure row is undeclared
    ("loop5_f_N_B1_O_B1", "loop_relation_as_exact"): "NOT_EQ",
    ("loop5_f_N_B1_O_B1", "loop_relation_as_structure"): "UNKNOWN",
    ("factorial_factorial_N_B11_O_B9", "none"): "NOT_EQ",
    ("factorial_factorial_N_B11_O_B9", "call_eligibility_widened"): "NOT_EQ",
}


@pytest.mark.parametrize("key", sorted(CONDITIONAL))
def test_the_lane_spares_declared_rows_only(key, reports):
    from scripts.function_tracer_pcode.authority.decision.obligation_scope import production_guard_registry

    report = reports[key]
    registry = production_guard_registry()
    scope = report["conditional_obligation_scope"]
    assert scope["guard_registry_digest"] == registry.digest
    assert scope["row_count"] == len(report["active_rows"])        # nothing left the projection
    for reason, bases in _scope_bases(report).items():
        effect = next(row["decision_effect"] for row in report["active_rows"] if row["reason_id"] == reason)
        if effect not in BLOCKING:
            assert bases == {"EFFECT_NOT_APPLICABLE"}, (key, reason)
        elif registry.guards_for(reason) is not None:
            assert bases == {"DISJOINT"}, (key, reason)
        else:
            assert bases == {"GUARDS_UNDECLARED"}, (key, reason)
    assert report["conditional_outcome"] == CONDITIONAL[key]
    index = [item["proof_kind"] for item in scope["evidence"]].index(CONCRETE)
    assert scope["evidence"][index]["unblocked"] is (CONDITIONAL[key] == "NOT_EQ")


def test_the_evidence_is_a_function_of_the_analysis_it_reads(reports):
    semantic = {}
    for (case, name), report in reports.items():
        pinned = report.get("pinned")
        if not pinned or pinned.get("status") != "confirmed":
            continue
        surface = "+".join(item["digest"] for item in report["analysis_surface"])
        semantic.setdefault((case, surface), set()).add(pinned["semantic_digest"])
    assert semantic
    for key, digests in semantic.items():
        assert len(digests) == 1, key


def test_positive_control_a_changed_parameter_storage_does_not_reproduce_the_evidence(reports):
    baseline = reports[("loopmult10_foo_N_B1_O_B1", "none")]
    report = reports[("loopmult10_foo_N_B1_O_B1", "parameter_storage_shift")]
    changed = [a["parameters"] != b["parameters"]
               for a, b in zip(baseline["analysis_surface"], report["analysis_surface"])]
    assert any(changed)
    pinned = report["pinned"]
    assert pinned["status"] != "confirmed" or pinned["semantic_digest"] != baseline["pinned"]["semantic_digest"]
