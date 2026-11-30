# -*- coding: utf-8 -*-
"""Record a concrete *pair* fixture: everything the concrete proof read of a
pair, so the production proof, the evidence record, the issuance check and the
conditional receipt can be replayed without Ghidra (Issue #336, E3).

Needs PyGhidra (run it in the container).  The tool imports and analyses both
binaries, analyses the function with the production ``ReturnAnalyzer``, opens
the production subjects (``checker.concrete_replay.open_concrete_subjects``)
with executors that record every run (``record=True``), runs the production
proof (``proof.concrete_counterexample.run_concrete_counterexample_proof``) on
the given witnesses and writes:

* per side: the program facts and ABI of the executor, the entry, what the
  adapter reads of the analysis (parameter records, return storage descriptor,
  pointer class, signature hypotheses), the register locations the proof asked
  for, the caller-demand evidence the observation classification read, and
  every run trace (``concrete-run-trace``; the confirmed request and its re-run
  replay from the same trace);
* the witnesses, in order;
* the digests the recording produced (``expected``): the replay must reproduce
  the evidence core exactly.

Binaries are named relative to ``--bench-root`` and identified by SHA-256; they
are never copied into the repository.  Example::

    python3 -B -m scripts.function_tracer_pcode.tests.tools.record_concrete_pair_fixture \\
      --bench-root targets/EqBench/benchmarks \\
      --left CLEVER/LoopMult10/Neq/source/new-mips64-clang-O1 \\
      --right CLEVER/LoopMult10/Neq/source/old-mips64-clang-O1 --function foo \\
      --witnesses '[{"param_1_1": 1, "param_1_2": 1, "param_2_1": 1, "param_2_2": 1}]' \\
      --fixture-id loopmult10_foo_N_B10_O_B10 \\
      --output-dir scripts/function_tracer_pcode/tests/fixtures/concrete_pairs
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import os
import sys
import tempfile
from pathlib import Path

FIXTURE_SCHEMA = "concrete-pair-fixture-v1"


def _plain(value):
    """Plain JSON data: mappings (a fact handle's read-only ``MappingProxyType``
    included) become dicts, sequences lists, dataclasses their fields; anything
    else (a live Ghidra object the proof never reads) its class and name."""
    from collections.abc import Mapping

    if dataclasses.is_dataclass(value) and not isinstance(value, type):
        return _plain(dataclasses.asdict(value))
    if isinstance(value, Mapping):
        return {str(k): _plain(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_plain(v) for v in value]
    if value is None or isinstance(value, (bool, int, float, str)):
        return value
    if hasattr(value, "value") and isinstance(getattr(value, "value"), (str, int)):   # an Enum member
        return value.value
    # a live Ghidra object in an analysis record (a parameter's data type): the
    # concrete proof never reads it, so its name is enough
    return f"<{type(value).__name__}:{value}>"


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--bench-root", required=True)
    parser.add_argument("--left", required=True)
    parser.add_argument("--right", required=True)
    parser.add_argument("--function", required=True)
    parser.add_argument("--witnesses", required=True, help="JSON list of witness assignments, in order")
    parser.add_argument("--fixture-id", required=True)
    parser.add_argument("--output-dir", required=True)
    parser.add_argument("--decompile-timeout", type=int, default=120)
    args = parser.parse_args(argv)

    import pyghidra

    pyghidra.start()

    from scripts.function_tracer_pcode.analysis import ReturnAnalyzer
    from scripts.function_tracer_pcode.checker import concrete_replay as adapter
    from scripts.function_tracer_pcode.core.deadline import DeadlinePolicy, deadline_scope
    from scripts.function_tracer_pcode.ghidra import concrete_executor
    from scripts.function_tracer_pcode.proof.concrete_counterexample import (
        run_concrete_counterexample_proof,
    )

    witnesses = json.loads(args.witnesses)
    traces = {"left": [], "right": []}
    locations = {"left": [], "right": []}
    real_open = concrete_executor.open_executor
    sides_by_program = {}

    def recording_open(program, **options):
        executor = real_open(program, record=True, **options)
        side = sides_by_program.get(id(program))
        if isinstance(executor, concrete_executor.ExecutorRefusal) or side is None:
            return executor
        execute, locate = executor.execute, executor.register_location

        def recorded_execute(request):
            result = execute(request)
            traces[side].append(_plain(executor.last_trace))
            return result

        def recorded_locate(space, offset, size):
            location = locate(space, offset, size)
            locations[side].append([space, offset, size, None if location is None else _plain(location)])
            return location

        executor.execute = recorded_execute
        executor.register_location = recorded_locate
        return executor

    concrete_executor.open_executor = recording_open
    work = tempfile.mkdtemp(prefix="record-concrete-pair-")
    bench = Path(args.bench_root)
    with pyghidra.open_project(work, "RecordConcretePair", create=True) as project:
        programs, analyses, loaders = [], [], []
        for side, relative in (("left", args.left), ("right", args.right)):
            loader = pyghidra.program_loader().project(project).source(str(bench / relative)).name(side).load()
            loaders.append(loader)
            program = loader.__enter__().getPrimaryDomainObject()
            pyghidra.analyze(program)
            sides_by_program[id(program)] = side
            analysis = ReturnAnalyzer(program).analyze_function_by_name(args.function, args.decompile_timeout)
            if analysis is None:
                print(f"no analysis of {args.function} in {relative}", file=sys.stderr)
                return 2
            programs.append(program)
            analyses.append(analysis)
        options = adapter.ConcreteReplayOptions()
        with deadline_scope(DeadlinePolicy(600.0)):
            subjects = adapter.open_concrete_subjects(tuple(programs), tuple(analyses), options)
            artifact = run_concrete_counterexample_proof(
                witnesses, subjects, budget_seconds=options.budget_seconds, step_limit=options.step_limit,
                result_occurrence_id="recorded",
            )
        sides = []
        for side, relative, analysis, subject in zip(("left", "right"), (args.left, args.right), analyses, subjects):
            facts = analysis.return_abi_facts or {}
            observation = None
            lazy = getattr(subject, "observation_facts", None)
            if lazy is not None and lazy._asked and lazy.get() is not None:
                got = lazy.get()
                observation = {
                    "caller_demand": _plain(got.caller_demand.value) if got.caller_demand is not None else None,
                    "caller_demand_status": got.caller_demand_status.value,
                }
            from scripts.function_tracer_pcode.core.signature import is_pointer_data_type

            sides.append({
                "binary": relative,
                "sha256": subject.facts.get("sha256"),
                "program_facts": _plain(subject.facts),
                "abi_id": subject.abi.abi_id.value,
                "entry_address": subject.entry_address,
                "analysis": {
                    "parameters": _plain(list(analysis.parameters or ())),
                    "return_storage_descriptor": _plain(facts.get("return_storage_descriptor")),
                    "return_is_pointer": bool(is_pointer_data_type(
                        getattr(analysis, "return_type_obj", None), getattr(analysis, "return_type", None))),
                    "return_type": str(getattr(analysis, "return_type", "")),
                    "signature_hypotheses": _plain(list(analysis.signature_hypotheses or ())),
                },
                "locations": locations[side],
                "observation": observation,
                "traces": traces[side],
            })
        evidence = artifact.evidence
        fixture = {
            "schema": FIXTURE_SCHEMA,
            "fixture_id": args.fixture_id,
            "function": args.function,
            "witnesses": witnesses,
            "options": {"budget_seconds": options.budget_seconds, "step_limit": options.step_limit},
            "sides": sides,
            "expected": {
                "decisive": artifact.decisive,
                "non_decisive_reasons": list(artifact.non_decisive_reasons),
                "core_digest": None if evidence is None else evidence.core_digest,
                "difference_digest": None if evidence is None else evidence.difference_digest,
                "basis_digest": None if evidence is None else evidence.basis_digest,
                "input_validity_level": None if evidence is None else evidence.core["input_validity"]["level"],
                "observed_values": None if evidence is None else evidence.core["difference"]["observed_values"],
                # the whole core, so a replay that differs shows where
                "core": None if evidence is None else evidence.core,
                "observation_evidence": _plain(artifact.diagnostics.get("observation_evidence")),
            },
            "recording": {"commit": os.environ.get("RECORDING_COMMIT", "")},
        }
        for loader in loaders:
            loader.__exit__(None, None, None)
    out = Path(args.output_dir)
    out.mkdir(parents=True, exist_ok=True)
    path = out / f"{args.fixture_id}.json"
    path.write_text(json.dumps(fixture, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print(path, fixture["expected"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
