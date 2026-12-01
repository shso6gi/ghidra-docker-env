# -*- coding: utf-8 -*-
"""The concrete executors of a recorded pair (Issue #336, E3 stage 2, AC 23).

A recorded P-code pair (``recorded-pcode-fixture-v1``) replays Ghidra's API
surface, but the concrete executor runs Ghidra's ``PcodeEmulator``, which no
surface recording can stand for.  When the recording run had concrete execution
on (``record_pcode_fixture.py --concrete``), it also wrote ``concrete.json``:
per side, what ``ghidra.concrete_executor.open_executor`` answered -- the
program facts, the ABI of each function entry it was asked for, the register
locations it named, and the trace of every run (``concrete-run-trace``).

``recorded_open_executor`` stands in for ``open_executor`` in the replay: the
production adapter (``checker.concrete_replay``), the production producer, the
production observer (``concrete.recording.RecordedExecutor``) and the
production lane run on those recordings.  A request that was not recorded is an
``EXECUTOR_ERROR`` run (never a confirmation); a function entry, a register or a
program that was not recorded raises (the replay left its recording).
"""

from __future__ import annotations

from typing import Any, Dict, Mapping, Optional, Tuple

CONCRETE_RECORDING_SCHEMA = "recorded-concrete-executors-v1"


class ConcreteRecordingMissing(LookupError):
    """The replay asked the executor something the recording does not hold."""


class RecordedConcreteExecutor:
    """One side's executor, answered from its recording."""

    def __init__(self, recorded: Mapping[str, Any]) -> None:
        from scripts.function_tracer_pcode.concrete.recording import RecordedExecutor
        from scripts.function_tracer_pcode.concrete.storage import StorageLocation

        self._facts = dict(recorded["program_facts"])
        self._abi = {int(entry): value for entry, value in recorded["function_abi"].items()}
        self._locations: Dict[Tuple[str, int, int], Optional[Any]] = {
            (space, int(offset), int(size)): None if location is None else StorageLocation(**location)
            for space, offset, size, location in recorded["locations"]
        }
        self._runs = RecordedExecutor(recorded["traces"])

    @property
    def program_facts(self) -> Dict[str, Any]:
        return dict(self._facts)

    def function_abi(self, entry_address: int) -> Any:
        from scripts.function_tracer_pcode.concrete.abi import AbiId, abi_model
        from scripts.function_tracer_pcode.ghidra.concrete_executor import (
            ExecutorRefusal,
            ExecutorRefusalReason,
        )

        if entry_address not in self._abi:
            raise ConcreteRecordingMissing(f"function_abi({entry_address:#x}) was not recorded")
        value = self._abi[entry_address]
        if isinstance(value, Mapping):
            return ExecutorRefusal(ExecutorRefusalReason(value["reason"]), value["detail"])
        return abi_model(AbiId(value))

    def register_location(self, space: str, offset: int, size: int) -> Any:
        key = (space, int(offset), int(size))
        if key not in self._locations:
            raise ConcreteRecordingMissing(f"register_location{key} was not recorded")
        return self._locations[key]

    def execute(self, request: Any) -> Any:
        return self._runs.execute(request)


class RecordedReturnUse:
    """A recorded caller-demand scan (``ghidra.return_use_evidence.ReturnUseEvidence``):
    the adapter reads its ``status`` and ``to_json()``."""

    def __init__(self, recorded: Mapping[str, Any]) -> None:
        self._json = dict(recorded)
        self.status = self._json["status"]

    def to_json(self) -> Mapping[str, Any]:
        return dict(self._json)


def recorded_return_use_scan(recording: Mapping[str, Any], programs: Mapping[int, str]):
    """A ``scan_return_use_or_failure`` over ``recording`` (per side, entry and registers)."""

    def scan(program: Any, entry_offset: int, register_names: Mapping[str, str], **_options: Any) -> Any:
        side = programs.get(id(program))
        registers = sorted([str(k), str(v)] for k, v in dict(register_names).items())
        for row in (recording["sides"].get(side) or {}).get("return_use") or ():
            if row["entry"] == int(entry_offset) and row["registers"] == registers:
                return RecordedReturnUse(row["evidence"])
        raise ConcreteRecordingMissing(f"return-use scan of {side}:{entry_offset:#x} was not recorded")

    return scan


def recorded_open_executor(recording: Mapping[str, Any], programs: Mapping[int, str]):
    """An ``open_executor`` over ``recording`` (``programs``: ``id(program)`` -> side)."""
    from scripts.function_tracer_pcode.ghidra.concrete_executor import (
        ExecutorRefusal,
        ExecutorRefusalReason,
    )

    if recording.get("schema") != CONCRETE_RECORDING_SCHEMA:
        raise ValueError(f"not a {CONCRETE_RECORDING_SCHEMA} recording")
    executors: Dict[str, Any] = {}

    def open_executor(program: Any, **_options: Any) -> Any:
        side = programs.get(id(program))
        if side is None or side not in recording["sides"]:
            raise ConcreteRecordingMissing("open_executor of a program the recording does not hold")
        recorded = recording["sides"][side]
        if "refusal" in recorded:
            return ExecutorRefusal(ExecutorRefusalReason(recorded["refusal"]["reason"]), recorded["refusal"]["detail"])
        if side not in executors:
            executors[side] = RecordedConcreteExecutor(recorded)
        return executors[side]

    return open_executor


__all__ = [
    "CONCRETE_RECORDING_SCHEMA",
    "ConcreteRecordingMissing",
    "RecordedConcreteExecutor",
    "RecordedReturnUse",
    "recorded_open_executor",
    "recorded_return_use_scan",
]
