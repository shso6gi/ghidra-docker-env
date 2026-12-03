# -*- coding: utf-8 -*-
"""Issue #325 (E4): the metamorphic layer of a guard declaration, on a recorded production pair.

A declaration says a concrete difference does not rely on what the declared
obligation guarantees.  The boundary test shows no concrete producer creates a
handle of a guarded kind; these replays show there is no *indirect* dependence
either (through a type hypothesis, a re-analysis, or analysis state shared with
the obligation's producer): the recorded pair runs through the whole production
path once per perturbation (``tests/fixtures/pcode/concrete_metamorphic.py``,
one child process each), the analyses the concrete adapter received are
captured, and the evidence is produced again on them with the **pinned** input
of the unperturbed run's confirmed difference.

What is asserted:

* **the evidence is a function of the analysis it reads** (M1): across every
  run and every analysis pair a run went through, one analysis surface (what
  ``concrete_side_facts`` reads, the entry, the signature hypotheses) gives one
  semantic evidence (input images, requests, observed values, compared range,
  sides, determinism, input validity, monitor, reliance, premises), and one
  observation record per observation input;
* **a declared obligation's producer reaches the evidence only through that
  choice**: perturbing it either leaves the analysis surface and the evidence
  exactly as they were, or moves the run onto another analysis the unperturbed
  run also went through, whose evidence is the one recorded for it (with its
  own reliance) -- never a different evidence on the same analysis;
* **positive controls**: the replay sees a dependence when there is one -- the
  ``TYPE_HYPOTHESIS`` closure differs between a retry phase's base analysis and
  the final analysis of the same run, and a parameter storage changed upstream
  does not reproduce the evidence.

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
CASE = "loopmult10_foo_N_B10_O_B10"
BUDGET_SECONDS = 600
WORKER = "scripts.function_tracer_pcode.tests.fixtures.pcode.concrete_metamorphic"
SAT_PERTURBATIONS = ("sat_unsafety_facts", "sat_replay_type")
PERTURBATIONS = ("none", *SAT_PERTURBATIONS, "parameter_storage_shift")


def _run(work: Path, perturbation: str, pin=None):
    output = work / f"{perturbation}.json"
    argv = [sys.executable, "-B", "-m", WORKER, "--case-dir", str(FIXTURES / CASE), "--case-id", CASE,
            "--perturbation", perturbation, "--output", str(output)]
    if pin is not None:
        argv += ["--pin", json.dumps(pin)]
    returncode, stdout, stderr = run_replay_worker(
        argv, case_id=CASE, variant=f"metamorphic-{perturbation}", budget_seconds=BUDGET_SECONDS,
    )
    assert returncode == 0 and output.is_file(), (perturbation, stdout[-4000:], stderr[-4000:])
    return json.loads(output.read_text(encoding="utf-8"))


@pytest.fixture(scope="module")
def reports():
    if shutil.which("z3") is None:
        raise AssertionError("the metamorphic replays need the z3 CLI on PATH")
    with tempfile.TemporaryDirectory(prefix="concrete-metamorphic-") as work:
        work = Path(work)
        baseline = _run(work, "none")
        assert baseline["pin"], "the unperturbed run confirmed no difference to pin"
        with ThreadPoolExecutor(max_workers=len(PERTURBATIONS) - 1) as pool:
            others = dict(zip(
                PERTURBATIONS[1:],
                pool.map(lambda name: _run(work, name, baseline["pin"]), PERTURBATIONS[1:]),
            ))
        return {"none": baseline, **others}


def _sat_rows(report):
    from scripts.function_tracer_pcode.proof.sat_safety_resolution import SAT_SAFETY_TYPED_REASON_IDS

    return sorted(row["reason_id"] for row in report["active_rows"] if row["reason_id"] in SAT_SAFETY_TYPED_REASON_IDS)


def _surface_key(surface):
    return "+".join(item["digest"] for item in surface)


def _pinned_points(report):
    """(surface key, observation-inputs digest, pinned result) of every analysis pair of a run."""
    yield _surface_key(report["analysis_surface"]), report["observation_inputs_digest"], report["pinned"]
    for entry in report["phase_entries"]:
        yield _surface_key(entry["analysis_surface"]), report["observation_inputs_digest"], entry["pinned"]


def test_every_replay_stays_inside_its_recording(reports):
    for name, report in reports.items():
        assert report["failure"] is None, (name, report["failure"])
        assert report["missing_accesses"] == {"left": [], "right": []}, name
        assert report["adapter_calls"] >= 1, name


def test_the_pinned_input_reproduces_the_production_difference(reports):
    baseline = reports["none"]
    assert baseline["final_outcome"] == "UNKNOWN" and baseline["conditional_outcome"] == "NOT_EQ"
    production = baseline["production_evidence"]["core"]["difference"]
    pinned = baseline["pinned"]
    assert pinned["status"] == "confirmed"
    replayed = pinned["core"]["difference"]
    # the same input meaning (bound images per side), the same runs, the same values
    for member in ("compared", "observed_values", "requests"):
        assert replayed[member] == production[member], member
    assert replayed["input"]["images"] == production["input"]["images"]
    assert replayed["input"]["values"] == production["input"]["values"] == baseline["pin"]
    # the reliance and every premise other than the input's origin are the production record's
    assert pinned["core"]["reliance"] == baseline["production_evidence"]["core"]["reliance"]


def test_the_evidence_is_a_function_of_the_analysis_it_reads(reports):
    semantic = {}
    observation = {}
    for name, report in reports.items():
        for surface, inputs, pinned in _pinned_points(report):
            if pinned is None or pinned.get("status") != "confirmed":
                continue
            semantic.setdefault(surface, {}).setdefault(pinned["semantic_digest"], []).append(name)
            observation.setdefault((surface, inputs), {}).setdefault(pinned["observation_digest"], []).append(name)
    assert semantic, "no pinned evidence was confirmed"
    for surface, digests in semantic.items():
        assert len(digests) == 1, (surface, digests)
    for key, digests in observation.items():
        assert len(digests) == 1, (key, digests)


@pytest.mark.parametrize("name", SAT_PERTURBATIONS)
def test_a_sat_safety_perturbation_reaches_the_evidence_only_through_the_analysis_choice(reports, name):
    baseline = reports["none"]
    report = reports[name]
    assert report["final_outcome"] == "UNKNOWN"
    # the perturbation reached the obligation's producer: its rows changed
    assert _sat_rows(report) and _sat_rows(report) != _sat_rows(baseline)
    # the concrete difference still backs the conditional column
    assert report["conditional_outcome"] == "NOT_EQ"
    assert report["pinned"]["status"] == "confirmed"
    final = _surface_key(report["analysis_surface"])
    baseline_surfaces = {surface for surface, _inputs, _pinned in _pinned_points(baseline)}
    # either the analyses the concrete proof read are untouched, or the run moved onto
    # an analysis the unperturbed run also went through (M1 pins its evidence)
    assert final in baseline_surfaces, (name, final, baseline_surfaces)
    if final == _surface_key(baseline["analysis_surface"]):
        assert report["pinned"]["core_digest"] == baseline["pinned"]["core_digest"]


def test_sat_unsafety_facts_leave_the_analyses_and_the_evidence_as_they_were(reports):
    baseline, report = reports["none"], reports["sat_unsafety_facts"]
    assert report["analysis_surface"] == baseline["analysis_surface"]
    assert report["observation_inputs_digest"] == baseline["observation_inputs_digest"]
    assert report["pinned"]["core"] == baseline["pinned"]["core"]
    assert report["production_evidence"]["core"] == baseline["production_evidence"]["core"]
    rows = lambda r: [x for x in r["active_rows"] if x["reason_id"] == "counterexample_analysis_safety_unproven"]  # noqa: E731
    assert len(rows(report)) > len(rows(baseline))


def test_positive_control_the_type_hypothesis_is_in_the_reliance(reports):
    baseline = reports["none"]
    hypothesised = [bool(side["signature_hypotheses"]) for side in baseline["analysis_surface"]]
    assert any(hypothesised), "the recording reached no type-hypothesis phase"
    bases = [entry for entry in baseline["phase_entries"]
             if not any(side["signature_hypotheses"] for side in entry["analysis_surface"])]
    assert bases, "the run went through no analysis without a hypothesis"
    final, base = baseline["pinned"], bases[0]["pinned"]
    assert final["status"] == base["status"] == "confirmed"
    assert final["semantic_digest"] != base["semantic_digest"]
    refs = lambda pinned: {tuple(ref) for ref in pinned["core"]["reliance"]["refs"]}  # noqa: E731
    assert {ref for ref in refs(final) - refs(base)} == {
        ("TYPE_HYPOTHESIS", side, "FUNCTION")
        for side, has in zip(("LEFT", "RIGHT"), hypothesised) if has
    }
    assert not refs(base) - refs(final)


def test_positive_control_a_changed_parameter_storage_does_not_reproduce_the_evidence(reports):
    baseline, report = reports["none"], reports["parameter_storage_shift"]
    changed = [a["parameters"] != b["parameters"] for a, b in zip(baseline["analysis_surface"], report["analysis_surface"])]
    assert any(changed)
    pinned = report["pinned"]
    assert pinned["status"] != "confirmed" or pinned["semantic_digest"] != baseline["pinned"]["semantic_digest"]


@pytest.mark.parametrize("name", ("none", *SAT_PERTURBATIONS))
def test_the_sat_safety_rows_are_not_applicable_to_the_concrete_difference(reports, name):
    """E4 C2 (AC11): the SAT-safety rows stay in the lane's projection and are judged
    ``DISJOINT`` for the concrete difference (their declared guards), whichever SAT-safety
    type the producer emitted; nothing is discharged."""
    from scripts.function_tracer_pcode.authority.decision.obligation_scope import production_guard_registry

    report = reports[name]
    scope = report["conditional_obligation_scope"]
    assert scope["guard_registry_digest"] == production_guard_registry().digest
    assert scope["row_count"] == len(report["active_rows"])        # no row left the projection
    index = [item["proof_kind"] for item in scope["evidence"]].index("CONDITIONAL_CONCRETE_COUNTEREXAMPLE")
    assert scope["evidence"][index]["unblocked"] is True
    reasons = {row["cause_id"]: row["reason_id"] for row in report["active_rows"]}
    sat = [cause for cause in scope["causes"] if reasons[cause["cause_id"]] in _sat_reason_ids()]
    assert sat and len(sat) == len({row["cause_id"] for row in report["active_rows"]
                                    if row["reason_id"] in _sat_reason_ids()})
    for cause in sat:
        assert cause["bases"][index] == "DISJOINT" and cause["guards_declared"] is True
    lane = report.get("lane") or {}
    assert lane.get("discharged_cause_count", 0) == 0


def _sat_reason_ids():
    from scripts.function_tracer_pcode.proof.sat_safety_resolution import SAT_SAFETY_TYPED_REASON_IDS

    return SAT_SAFETY_TYPED_REASON_IDS
