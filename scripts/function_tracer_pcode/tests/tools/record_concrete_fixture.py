# -*- coding: utf-8 -*-
"""Record concrete-run traces and compiler-spec facts as test fixtures.

Needs PyGhidra (run it in the container).  Each run goes through
``ghidra.concrete_worker.run_isolated`` -- the same child-process path and
the same executor as production -- with recording on, and is written as one
``concrete-run-trace`` file (``concrete/recording.py``, current schema).  The fixture's
binary is named relative to ``--bench-root`` and identified by its SHA-256;
binaries are never copied into the repository.

Example::

    python3 -B -m scripts.function_tracer_pcode.tests.tools.record_concrete_fixture \\
      --bench-root targets/EqBench/benchmarks \\
      --binary REVE/ackermann/Eq/source/newV-arm64-gcc-O0 --function f \\
      --set x0=1 --set x1=1 --observe x0 --fixture-id arm64_ackermann_returned \\
      --output-dir scripts/function_tracer_pcode/tests/fixtures/concrete

``--set REGISTER=VALUE[:BYTES]`` writes VALUE (a register image, taken as
given) to the low BYTES bytes of REGISTER; ``--facts-only`` writes the
program's compiler-spec facts instead of running anything.

``--from-fixture FILE`` (repeatable) records an existing fixture again with the
current executor: the same binary (found under ``--bench-root``, or under
``--synthetic-root`` for a ``synthetic:<name>`` binary, and refused unless its
SHA-256 is the recorded one), the same request and the same fixture id.  A
schema change of the trace is re-recorded this way, never edited by hand.
"""

from __future__ import annotations

import argparse
import json
import os
import sys

from scripts.function_tracer_pcode.concrete.abi import AbiId, abi_model
from scripts.function_tracer_pcode.concrete.executor import ExecutionRequest, build_entry_state
from scripts.function_tracer_pcode.concrete.input_surface import RegisterImage
from scripts.function_tracer_pcode.concrete.recording import request_from_json
from scripts.function_tracer_pcode.ghidra.concrete_worker import run_isolated


def _parse_set(text: str):
    register, _, rest = text.partition("=")
    value, _, count = rest.partition(":")
    return register, int(value, 0), int(count) if count else None


def _write(output_dir: str, fixture_id: str, trace) -> None:
    with open(os.path.join(output_dir, f"{fixture_id}.json"), "w") as handle:
        json.dump(trace, handle, separators=(",", ":"), sort_keys=True)
        handle.write("\n")


def rerecord(paths, bench_root: str, synthetic_root: str, output_dir: str, timeout: float) -> int:
    """Record existing fixtures again (same binary by SHA-256, same request)."""
    import hashlib

    groups = {}
    for path in paths:
        with open(path) as handle:
            old = json.load(handle)
        binary = old["provenance"]["binary"]
        if binary.startswith("synthetic:"):
            location = os.path.join(synthetic_root, binary.split(":", 1)[1])
        else:
            location = os.path.join(bench_root, binary)
        with open(location, "rb") as handle:
            digest = hashlib.sha256(handle.read()).hexdigest()
        if digest != old["program"]["sha256"]:
            print(f"{path}: {location} is not the recorded binary ({digest})", file=sys.stderr)
            return 1
        fixture_id = os.path.splitext(os.path.basename(path))[0]
        groups.setdefault(location, []).append((fixture_id, old, request_from_json(old["request"])))
    os.makedirs(output_dir, exist_ok=True)
    for location, items in groups.items():
        run = run_isolated(location, [request for _, _, request in items], timeout_seconds=timeout,
                           options={"record": True})
        for (fixture_id, old, _), trace in zip(items, run.traces):
            if trace is None:
                print(f"{fixture_id}: no trace ({run.exit}) {run.stderr_tail[-300:]}", file=sys.stderr)
                return 1
            trace = dict(trace)
            trace["provenance"] = dict(trace["provenance"], binary=old["provenance"]["binary"],
                                       function=old["provenance"]["function"])
            _write(output_dir, fixture_id, trace)
            print(fixture_id, trace["result"]["termination"], [h[0] for h in trace["result"]["hazards"]])
    return 0


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--bench-root", required=True)
    parser.add_argument("--binary", help="path relative to --bench-root")
    parser.add_argument("--function")
    parser.add_argument("--set", action="append", default=[])
    parser.add_argument("--observe", action="append", default=[])
    parser.add_argument("--step-limit", type=int, default=100_000)
    parser.add_argument("--fixture-id")
    parser.add_argument("--output-dir", required=True)
    parser.add_argument("--facts-only", action="store_true")
    parser.add_argument("--timeout", type=float, default=600.0)
    parser.add_argument("--from-fixture", action="append", default=[])
    parser.add_argument("--synthetic-root", default="")
    args = parser.parse_args(argv)
    if args.from_fixture:
        return rerecord(args.from_fixture, args.bench_root, args.synthetic_root, args.output_dir, args.timeout)
    if not (args.binary and args.function and args.fixture_id):
        parser.error("--binary, --function and --fixture-id are required without --from-fixture")

    if args.binary.startswith("synthetic:"):
        # a probe built for the tests (its source is under fixtures/concrete), found under --synthetic-root
        path = os.path.join(args.synthetic_root, args.binary.split(":", 1)[1])
    else:
        path = os.path.join(args.bench_root, args.binary)
    opened = run_isolated(path, [], timeout_seconds=args.timeout, resolve_functions=[args.function])
    if opened.facts is None:
        print(f"no facts: {opened.exit} {opened.refusal} {opened.stderr_tail[-500:]}", file=sys.stderr)
        return 1
    os.makedirs(args.output_dir, exist_ok=True)
    if args.facts_only:
        record = {
            "schema": "concrete-compiler-spec-facts-v1",
            "binary": args.binary,
            "refusal": opened.refusal,
            "facts": opened.facts["compiler_spec"],
        }
        with open(os.path.join(args.output_dir, f"{args.fixture_id}.json"), "w") as handle:
            json.dump(record, handle, indent=1, sort_keys=True)
            handle.write("\n")
        return 0
    if opened.refusal is not None:
        print(f"refused: {opened.refusal}", file=sys.stderr)
        return 1
    entry = opened.functions.get(args.function)
    if entry is None:
        print(f"no unique function {args.function!r}", file=sys.stderr)
        return 1
    abi = abi_model(AbiId(opened.facts["abi_id"]))
    images = []
    for text in args.set:
        register, value, count = _parse_set(text)
        images.append(RegisterImage(register, count or 8, value))
    request = ExecutionRequest(
        entry, build_entry_state(abi, entry, tuple(images)), tuple(args.observe), args.step_limit
    )
    run = run_isolated(path, [request], timeout_seconds=args.timeout, options={"record": True})
    trace = run.traces[0]
    if trace is None:
        print(f"no trace: {run.exit} {run.results[0]} {run.stderr_tail[-500:]}", file=sys.stderr)
        return 1
    trace = dict(trace)
    trace["provenance"] = dict(trace["provenance"], binary=args.binary, function=args.function)
    _write(args.output_dir, args.fixture_id, trace)
    print(json.dumps(trace["result"])[:400])
    return 0


if __name__ == "__main__":
    sys.exit(main())
