# -*- coding: utf-8 -*-
"""Inputs of the concrete evidence producer: argument vectors with their origin (Issue #336, E3 stage 2).

The producer (``proof.concrete_counterexample``) runs both binaries on inputs
and records what the runs establish.  Where an input comes from is not its
business: it receives a sequence of **input candidates**, each of which says
where it came from (``origin``, ``source``) and, given the pair's replay plan,
which **argument vector** it names -- one value per abstract argument of the
plan's input correspondence (``concrete.input_surface``) -- or why it names
none.  The runs, not the supplier, decide what a candidate shows.

Two suppliers exist today, both handing a *formula assignment* (a value per
input variable of the symbolic formula, named ``<parameter><side suffix>``):

* ``SMT_WITNESS`` -- a satisfying assignment on the pair's solver rows;
* ``COMMITTED_COUNTEREXAMPLE`` -- the assignment of the counterexample the pair
  committed as decisive, retrieved by the authority and matched against the
  commit record before it is handed over (``authority.decision.concrete_producer``).

A supplier of fixed inputs (F2) hands argument vectors directly: one more
``InputCandidate`` kind, the same producer entry.

A candidate's ``source`` is its provenance as plain data (digests and keys the
supplier verified).  It is recorded with the producer's artifact, never relied
on: the evidence relies on the facts the runs rest on, not on the supplier.

This module reads no analysis, no formula object and no authority.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Mapping, Optional, Sequence, Tuple, Union

from scripts.function_tracer_pcode.concrete.input_surface import InputCorrespondence
from scripts.function_tracer_pcode.concrete.witness import (
    FormulaInput,
    WitnessRefusal,
    witness_input,
)
from scripts.function_tracer_pcode.core.structural import exact_value_key

INPUT_CANDIDATE_VERSION = "concrete-input-candidate-v1"


class InputOrigin(str, Enum):
    """Where an input candidate comes from (closed)."""

    SMT_WITNESS = "smt_witness"
    COMMITTED_COUNTEREXAMPLE = "committed_counterexample"
    #: an input chosen by an evaluation harness (never by the production stage)
    EVALUATION_HARNESS = "evaluation_harness"


@dataclass(frozen=True)
class ArgumentVector:
    """One value per abstract argument of a correspondence (whose readings may
    include the supplier's widths)."""

    correspondence: InputCorrespondence
    values: Tuple[int, ...]


def assignment_digest(assignment: Mapping[str, object]) -> str:
    """The identity of a formula assignment (``concrete.replay.witness_digest``)."""
    canonical = json.dumps(sorted((str(k), repr(v)) for k, v in assignment.items()), separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def _plain_source(source: Optional[Mapping[str, Any]]) -> Mapping[str, Any]:
    if source is None:
        return {}
    plain = json.loads(json.dumps(dict(source), sort_keys=True, allow_nan=False))
    if not isinstance(plain, dict):  # pragma: no cover - a mapping stays a mapping
        raise TypeError("an input candidate's source is a mapping")
    return plain


@dataclass(frozen=True)
class FormulaAssignmentCandidate:
    """An input named by a formula assignment (SMT witness, committed counterexample)."""

    origin: InputOrigin
    assignment: Mapping[str, object]
    source: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if type(self.origin) is not InputOrigin:
            raise TypeError("an input candidate names its InputOrigin")
        if not isinstance(self.assignment, Mapping):
            raise TypeError("a formula assignment candidate carries a mapping")
        object.__setattr__(self, "assignment", dict(self.assignment))
        object.__setattr__(self, "source", _plain_source(self.source))

    @property
    def identity(self) -> str:
        """The digest naming this input (the evidence's ``witness_digest``)."""
        return assignment_digest(self.assignment)

    def dedupe_key(self) -> Any:
        """Exact identity of the input (never its digest; ``core.structural``)."""
        return exact_value_key(tuple(sorted((str(name), value) for name, value in self.assignment.items())))

    def argument_vector(
        self, correspondence: InputCorrespondence, sides: Tuple[Sequence[FormulaInput], Sequence[FormulaInput]],
    ) -> Union[ArgumentVector, WitnessRefusal]:
        """The argument vector the assignment names under the plan, or why it names none
        (``concrete.witness.witness_input``: storage-bound, full-width readings)."""
        named = witness_input(correspondence, sides, self.assignment)
        if isinstance(named, WitnessRefusal):
            return named
        return ArgumentVector(named.correspondence, named.values)

    def provenance(self) -> Mapping[str, Any]:
        return {"origin": self.origin.value, "identity": self.identity, "source": dict(self.source)}


@dataclass(frozen=True)
class ArgumentVectorCandidate:
    """An input given directly as one value per abstract argument (no formula names).

    The values are bit patterns of each argument (an integer argument: its value under
    the widest reading; a floating-point one: its bits).  Whether they fit every reading
    of the argument is the binding's decision (``concrete.input_surface.bind_arguments``).
    The F2 fixed inputs and evaluation harnesses supply inputs this way.
    """

    origin: InputOrigin
    values: Tuple[int, ...]
    source: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if type(self.origin) is not InputOrigin:
            raise TypeError("an input candidate names its InputOrigin")
        values = tuple(self.values)
        if any(type(value) is not int or value < 0 for value in values):
            raise TypeError("an argument vector holds non-negative integer bit patterns")
        object.__setattr__(self, "values", values)
        object.__setattr__(self, "source", _plain_source(self.source))

    @property
    def identity(self) -> str:
        canonical = json.dumps(["argument_vector", list(self.values)], separators=(",", ":"))
        return hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    def dedupe_key(self) -> Any:
        return exact_value_key(("argument_vector", self.values))

    def argument_vector(
        self, correspondence: InputCorrespondence, sides: Tuple[Sequence[FormulaInput], Sequence[FormulaInput]],
    ) -> Union[ArgumentVector, WitnessRefusal]:
        if len(self.values) != len(correspondence.arguments):
            return WitnessRefusal.VALUE_MISSING
        return ArgumentVector(correspondence, self.values)

    def provenance(self) -> Mapping[str, Any]:
        return {"origin": self.origin.value, "identity": self.identity, "source": dict(self.source)}


#: Every candidate kind the producer accepts.
InputCandidate = Union[FormulaAssignmentCandidate, ArgumentVectorCandidate]
INPUT_CANDIDATE_TYPES = (FormulaAssignmentCandidate, ArgumentVectorCandidate)


def smt_witness_candidates(witnesses: Sequence[Mapping[str, object]]) -> Tuple[FormulaAssignmentCandidate, ...]:
    """The SMT witnesses as input candidates, in order."""
    return tuple(FormulaAssignmentCandidate(InputOrigin.SMT_WITNESS, witness) for witness in witnesses)


__all__ = [
    "ArgumentVector",
    "ArgumentVectorCandidate",
    "FormulaAssignmentCandidate",
    "INPUT_CANDIDATE_TYPES",
    "INPUT_CANDIDATE_VERSION",
    "InputCandidate",
    "InputOrigin",
    "assignment_digest",
    "smt_witness_candidates",
]
