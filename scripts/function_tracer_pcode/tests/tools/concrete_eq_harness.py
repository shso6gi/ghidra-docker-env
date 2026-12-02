# -*- coding: utf-8 -*-
"""Evaluation harness: drive the concrete evidence producer on Eq pairs (Issue #336, E3 stage 2, AC 22).

**Evaluation only, never a production stage.**  The production stage R replays SMT
witnesses (and a committed counterexample); an Eq pair rarely has a SAT witness, so
the runner's records cannot show that concrete execution actually runs on Eq pairs.
This harness supplies inputs the production stage never supplies: argument vectors
from a fixed value table (``InputOrigin.EVALUATION_HARNESS``), through the
production producer entry (``proof.concrete_counterexample.produce_concrete_evidence``),
the production adapter (``checker.concrete_replay.open_concrete_subjects``) and the
production executors, on each pair's initial ``ReturnAnalyzer`` analysis.  It records,
per pair, the plan, how many candidates ran on both sides, their statuses and the
confirmations (expected: none on an Eq pair; any confirmation is reported as found,
never filtered).

Input selection (recorded in the output):

* per abstract argument of the pair's input correspondence, the values of
  ``INT_VALUES`` (sign-extended, masked to the argument's widest reading) or the
  bit patterns of ``FP_VALUES`` (at the argument's width);
* vector ``k`` takes, for argument ``i``, the table entry ``(k + 3 * i) mod len``;
  ``VECTORS`` vectors per pair (the producer's ``MAX_WITNESSES``).

Needs PyGhidra (run it in the container), one process per chunk of pairs::

    python3 -B -m scripts.function_tracer_pcode.tests.tools.concrete_eq_harness \\
      --bench-root targets/EqBench/benchmarks --pairs pairs.tsv --output out.json

``pairs.tsv``: ``<pair key>\\t<function>\\t<left binary name>\\t<right binary name>``;
the binaries are ``<bench-root>/<key up to /Eq>/source/<name>``.
"""

from __future__ import annotations

import argparse
import json
import struct
import sys
import tempfile
import time
from pathlib import Path

HARNESS_VERSION = "concrete-eq-harness-v1"
INT_VALUES = (0, 1, 2, 3, 7, 10, 100, -1, -2, -100, 2**31 - 1, -(2**31), 2**16, 255, 4096, 12345)
FP_VALUES = (0.0, 1.0, -1.0, 0.5, 2.5, -3.75, 100.0, 1e-3, 3.141592653589793, -0.0, 1e10, 7.0, -2.0, 0.25, 42.0, 9.5)
VECTORS = 16


def _int_bits(value: int, width: int) -> int:
    return value & ((1 << (8 * width)) - 1)


def _fp_bits(value: float, width: int) -> int:
    if width == 4:
        return struct.unpack("<I", struct.pack("<f", value))[0]
    return struct.unpack("<Q", struct.pack("<d", value))[0]


def argument_vectors(correspondence, count: int = VECTORS):
    """``count`` argument vectors over the correspondence's abstract arguments (the table above)."""
    from scripts.function_tracer_pcode.concrete.abi import ArgClass

    vectors = []
    for k in range(count):
        values = []
        for i, argument in enumerate(correspondence.arguments):
            width = max(argument.readings)
            if argument.arg_class is ArgClass.INT:
                values.append(_int_bits(INT_VALUES[(k + 3 * i) % len(INT_VALUES)], min(width, 8)))
            else:
                values.append(_fp_bits(FP_VALUES[(k + 3 * i) % len(FP_VALUES)], width))
        vectors.append(tuple(values))
    return vectors


def _plan(subjects, step_limit):
    from scripts.function_tracer_pcode.concrete.observation import ReturnStorage
    from scripts.function_tracer_pcode.concrete.replay import ReplaySide, plan_replay
    from scripts.function_tracer_pcode.proof.concrete_counterexample import (
        SIDE_SUFFIXES,
        formula_inputs,
        return_storage,
    )

    sides = []
    for subject, suffix in zip(subjects, SIDE_SUFFIXES):
        facts = subject.side_facts
        storage = return_storage(facts.return_location, facts.return_value_class, subject.locate) or ReturnStorage(False, ())
        sides.append(ReplaySide(subject.abi, subject.entry_address,
                                formula_inputs(facts.parameters, suffix, subject.locate), storage))
    return plan_replay(sides[0], sides[1], step_limit)


def run_pair(project, bench: Path, key: str, function: str, left: str, right: str) -> dict:
    import pyghidra

    from scripts.function_tracer_pcode.analysis import ReturnAnalyzer
    from scripts.function_tracer_pcode.checker.concrete_replay import ConcreteReplayOptions, open_concrete_subjects
    from scripts.function_tracer_pcode.concrete.input_candidate import ArgumentVectorCandidate, InputOrigin
    from scripts.function_tracer_pcode.concrete.replay import PlanRefusal
    from scripts.function_tracer_pcode.core.deadline import DeadlinePolicy, deadline_scope
    from scripts.function_tracer_pcode.proof.concrete_counterexample import (
        ConcreteSubject,
        produce_concrete_evidence,
    )

    sample = key.split("/Eq/")[0] + "/Eq"
    record = {"pair": key, "function": function, "binaries": [left, right]}
    started = time.monotonic()
    loaders, programs, analyses = [], [], []
    try:
        for side, name in (("left", left), ("right", right)):
            loader = pyghidra.program_loader().project(project).source(str(bench / sample / "source" / name)).name(
                f"{side}-{name}-{len(loaders)}").load()
            loaders.append(loader)
            program = loader.__enter__().getPrimaryDomainObject()
            pyghidra.analyze(program)
            programs.append(program)
            analyses.append(ReturnAnalyzer(program).analyze_function_by_name(function, 120))
        if any(a is None for a in analyses):
            record["status"] = "no_analysis"
            return record
        options = ConcreteReplayOptions()
        with deadline_scope(DeadlinePolicy(600.0)):
            subjects = open_concrete_subjects(tuple(programs), tuple(analyses), options)
            if not all(isinstance(s, ConcreteSubject) for s in subjects):
                record["status"] = "side_refused"
                record["refusal"] = [s if isinstance(s, str) else None for s in subjects]
                return record
            plan = _plan(subjects, options.step_limit)
            if isinstance(plan, PlanRefusal):
                record["status"] = "plan_refused"
                record["plan"] = plan.describe()
                return record
            vectors = argument_vectors(plan.correspondence)
            record["arguments"] = [
                {"class": a.arg_class.value, "readings": list(a.readings)} for a in plan.correspondence.arguments
            ]
            candidates = [ArgumentVectorCandidate(InputOrigin.EVALUATION_HARNESS, v, source={"harness": HARNESS_VERSION,
                          "vector": k}) for k, v in enumerate(vectors)]
            artifact = produce_concrete_evidence(candidates, subjects, budget_seconds=options.budget_seconds,
                                                 step_limit=options.step_limit, result_occurrence_id="eq-harness")
        replays = list(artifact.replays)
        record["status"] = "ran"
        record["candidates"] = len(candidates)
        record["runs_executed"] = sum(1 for r in replays if any(x is not None for x in (r.get("results") or [])))
        record["statuses"] = [r.get("status") for r in replays]
        record["reasons"] = [r.get("reason") for r in replays]
        record["confirmed"] = sum(1 for r in replays if r.get("status") == "CONFIRMED")
        record["decisive"] = artifact.decisive
        record["non_decisive_reasons"] = list(artifact.non_decisive_reasons)
        if artifact.decisive:
            record["confirmed_input"] = artifact.evidence.core["difference"]["input"]
            record["observed_values"] = artifact.evidence.core["difference"]["observed_values"]
        return record
    except Exception as exc:  # noqa: BLE001 - recorded per pair
        record["status"] = "harness_error"
        record["error"] = f"{type(exc).__name__}: {exc}"[:300]
        return record
    finally:
        record["seconds"] = round(time.monotonic() - started, 2)
        for loader in loaders:
            try:
                loader.__exit__(None, None, None)
            except Exception:  # noqa: BLE001
                pass


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--bench-root", required=True)
    parser.add_argument("--pairs", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args(argv)

    import pyghidra

    pyghidra.start()
    rows = [line.rstrip("\n").split("\t") for line in Path(args.pairs).read_text().splitlines() if line.strip()]
    work = tempfile.mkdtemp(prefix="concrete-eq-harness-")
    out = []
    with pyghidra.open_project(work, "ConcreteEqHarness", create=True) as project:
        for key, function, left, right in rows:
            out.append(run_pair(project, Path(args.bench_root), key, function, left, right))
            print(out[-1]["pair"], out[-1]["status"], out[-1].get("runs_executed"), out[-1].get("confirmed"), flush=True)
    Path(args.output).write_text(json.dumps({
        "harness": HARNESS_VERSION, "int_values": list(INT_VALUES), "fp_values": list(FP_VALUES),
        "vectors_per_pair": VECTORS, "pairs": out,
    }, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
