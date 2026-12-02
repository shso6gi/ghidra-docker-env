# -*- coding: utf-8 -*-
"""Issue #336 (E3) stage 2, AC 23: a recorded pair through the whole production path with
concrete execution on, without Ghidra.

The fixture under ``tests/fixtures/pcode_concrete`` was recorded by
``tests/tools/record_pcode_fixture.py --concrete`` on two real EqBench binaries:
Ghidra's API surface (``recorded-pcode-fixture-v1``, as the recorded corpus) and what
the concrete executors answered (``concrete.json``: program facts, ABI per entry,
register locations, every run's trace).  The replay runs, in a child process (one pair
per process, as production), the production ``check_from_binaries`` with the
production connector over the recorded programs, the production ``ReturnAnalyzer`` and
its retry phases, the production adapter and producer R before the decision, the
production conditional lane, and then the canonical finalization bundle.

* 23-a: the recorded P-code reaches a concrete confirmation through the production
  ``ReturnAnalyzer`` and adapter (not a recorded analysis value);
* 23-b: the confirmation rests on the analysis of a type-hypothesis retry phase: the
  evidence's ``relies_on`` holds the ``TYPE_HYPOTHESIS`` leaf of each side, the same
  hypotheses the result records;
* 23-c: the evidence reaches the result's ``conditional_concrete_evidence`` column and
  verifies, and R's record is a ``CONCRETE_EVIDENCE_RECORDED`` event of the pair's
  sealed stream in the canonical bundle.

The replay needs the z3 CLI on ``PATH`` (the witnesses come from the real solver) and
fails rather than skips without it, like the recorded corpus.
"""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
from pathlib import Path

import pytest

from scripts.function_tracer_pcode.tests.fixtures.pcode.replay_validation import run_replay_worker

pytestmark = pytest.mark.recorded_replay

FIXTURES = Path(__file__).resolve().parents[1] / "fixtures" / "pcode_concrete"
CASE = "loopmult10_foo_N_B10_O_B10"
BUDGET_SECONDS = 600
WORKER = "scripts.function_tracer_pcode.tests.fixtures.pcode.replay_worker"


@pytest.fixture(scope="module")
def report():
    if shutil.which("z3") is None:
        raise AssertionError("the recorded production replay needs the z3 CLI on PATH")
    with tempfile.TemporaryDirectory(prefix="recorded-concrete-") as work:
        output = Path(work) / "report.json"
        returncode, stdout, stderr = run_replay_worker(
            [sys.executable, "-B", "-m", WORKER, "--case-dir", str(FIXTURES / CASE), "--case-id", CASE,
             "--variant", "concrete", "--output", str(output), "--concrete"],
            case_id=CASE, variant="concrete", budget_seconds=BUDGET_SECONDS,
        )
        assert returncode == 0 and output.is_file(), (stdout[-4000:], stderr[-4000:])
        return json.loads(output.read_text(encoding="utf-8"))


def test_the_replay_stays_inside_its_recording(report):
    assert report["failure"] is None
    assert report["missing_accesses"] == {"left": [], "right": []}
    assert not report["decompiler_module_imported"]


def test_23a_the_recorded_pcode_reaches_a_concrete_confirmation_through_production(report):
    payload = report["payload"]
    assert payload["final_outcome"] == "UNKNOWN"
    assert payload["conditional_outcome"] == "NOT_EQ"
    producer = payload["diagnostics"]["concrete_producer"]
    assert producer["activation"] == "run" and producer["provisional_outcome"] == "UNKNOWN"
    assert producer["event"]["published"] is True
    lane = payload["diagnostics"]["conditional_lane"]
    assert lane["conditional_lane"] == "issued" and lane["concrete_proof_kind"] == "CONDITIONAL_CONCRETE_COUNTEREXAMPLE"
    # the parameters R ran on came from the production ReturnAnalyzer of the recorded P-code
    # (no analysis value was recorded), and the runs from the executors' recorded traces
    assert report["analyzer_factory_calls"], "the production ReturnAnalyzer did not run"


def test_23b_the_confirmation_rests_on_the_type_hypothesis_phase(report):
    payload = report["payload"]
    column = payload["conditional_concrete_evidence"]
    refs = {(ref[0], ref[1]) for ref in column["core"]["reliance"]["refs"]}   # [kind, side, slot]
    hypotheses = {
        "LEFT": payload.get("function1_signature_hypotheses") or [],
        "RIGHT": payload.get("function2_signature_hypotheses") or [],
    }
    for side, recorded in hypotheses.items():
        # the TYPE_HYPOTHESIS leaf is there exactly when the analysis of that side carries hypotheses
        assert (("TYPE_HYPOTHESIS", side) in refs) is bool(recorded), side
    assert any(hypotheses.values()), "the recording reached no type-hypothesis phase"
    assert column["core"]["reliance"]["basis"] == "CLOSURE"


def test_23c_the_evidence_reaches_the_result_column_and_the_sealed_stream(report):
    from scripts.function_tracer_pcode.proof.concrete_counterexample import verify_concrete_record
    from scripts.function_tracer_pcode.proof.concrete_evidence import verify_evidence_record

    payload = report["payload"]
    column = payload["conditional_concrete_evidence"]
    assert verify_evidence_record(column)
    lane = payload["diagnostics"]["conditional_lane"]
    assert verify_concrete_record(lane["concrete_replay"], evidence=column)
    assert column["core"]["difference"]["input"]["origin"] == "smt_witness"
    # R's record in the pair's sealed stream (the canonical bundle carries the stream)
    encoded = json.dumps(payload["canonical_result_finalization_bundle"])
    assert "CONCRETE_EVIDENCE_RECORDED" in encoded
    assert column["record_digest"] in encoded
