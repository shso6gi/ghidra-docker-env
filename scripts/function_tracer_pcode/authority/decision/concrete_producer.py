# -*- coding: utf-8 -*-
"""The concrete evidence producer stage R, before the decision (Issue #336, E3 stage 2).

Plan v2 §4 (案 C) and §7 (D3): concrete execution is an evidence producer that
runs **before** the decision, and its record enters the pair's own lifecycle
stream; the decision is still made only by ``finalize_decision`` (main column)
and ``finalize_conditional_decision`` (conditional column).  This module owns
the stage's rules; the production boundary calls it from ``connector.finish``
through a ``PreSealContext`` (after the stream is complete, before Phase 7
finalization, the seal and the decision).

Activation (one rule, ``producer_activation``; plan v2 §7, #336 "R の起動規則"):

======================================== ==============================================
state of the pair                        R
======================================== ==============================================
pair terminal (deadline, limitation,     not started (``PAIR_TERMINAL``, G4-c)
internal bug)
no analysis deadline                     not started (``NO_ANALYSIS_DEADLINE``)
no input candidate                       not started (``NO_INPUT``)
deadline leaves no more than the reserve not started (``NO_BUDGET``; checked before the
floor                                    provisional decision, which replays the stream)
provisional decision NOT_EQ / EQ         not started (``NOT_NEEDED``)
provisional decision TIMEOUT / ERROR     not started (``NOT_ELIGIBLE``)
provisional decision UNKNOWN             **started** (``RUN``), committed pairs included
======================================== ==============================================

The provisional decision is the candidate decision of the completed stream
(``PreSealContext.provisional``); it is the decision ``finish`` makes, because
R publishes record events only (no decision effect).  Every row before it is
cheap: a pair whose deadline is already (nearly) spent when ``finish`` reaches R
-- a heavy finalization runs past the analysis deadline, it has no checkpoint --
pays nothing for R, not even the provisional replay.

Inputs.  A pair that committed a safe counterexample (#130 A-5) replays that
counterexample only (D3: verifying the evidence the pair already has is not new
semantic analysis; the external-callee lane stays stopped).  Its assignment is
retrieved from the result and admitted only when it is bound to the commit
record (``committed_input``): the commit's decisive event is in this session's
stream, and the assignment's digest is the commit's model digest.  Otherwise the
stage records why and runs nothing (fail closed).  Any other pair replays the
SAT witnesses on its solver rows.

Containment (#336 "第 2 段での主判定の不変性").  R

* gets ``min(configured budget, pair deadline remaining - reserve)`` seconds and
  runs under its **own** deadline of that length (``core.deadline.deadline_scope``):
  a checkpoint inside R trips R's deadline, never the pair's, so the pair never
  becomes terminal through R; R never extends the pair's deadline;
* keeps a reserve for the work of ``finish`` after it (``finalize_reserve_seconds``):
  a fixed floor plus a multiple of the provisional replay this very pair just
  took (the seal's final replay repeats it), so a pair whose finalization is slow
  leaves R less time, or none;
* runs in its own failure ledger (``pair_failure_scope`` with an identity no pair
  has): a limitation or internal bug inside R stays in R's ledger; the pair's
  ledger, failure gate, ``error_message`` and exit code are untouched; any
  exception is contained and recorded as R's stop;
* publishes one record event (``CONCRETE_EVIDENCE_RECORDED``) only when the event
  contract admits it without a refusal; a failed publication leaves no event.

The conditional lane (after the decision) may issue from R's artifact only when
the sealed stream holds R's event for that artifact's digest
(``concrete_record_in_stream``).
"""

from __future__ import annotations

import hashlib
import time
from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Callable, Mapping, Optional, Sequence, Tuple

from scripts.function_tracer_pcode.authority.contracts import Outcome
from scripts.function_tracer_pcode.authority.lifecycle.stream import (
    ConcreteEvidenceEventAuthority,
    EventIntent,
    EventType,
)
# The reserve kept after R for the rest of ``finish`` (floor + a multiple of the
# provisional replay): the values and their rule id are owned by the stage plan
# (Issue #348), so they are part of the execution identity of the runs that use them.
from scripts.function_tracer_pcode.concrete.stage_plan import (
    FINALIZE_RESERVE_FLOOR_SECONDS,
    FINALIZE_RESERVE_REPLAY_FACTOR,
    reserve_seconds as _plan_reserve_seconds,
)

CONCRETE_PRODUCER_VERSION = "concrete-evidence-producer-v1"

#: Why the reserve has these values (``concrete.stage_plan.RESERVE_RULE``): what follows
#: R scales with the stream, as the replay does: on the heaviest finish of the stage-1
#: runs (dart/test N_B16/O_B13, profiled unloaded at main 49e632ad: finish 112 s) one
#: replay took 1.8 s, the work after the hook point (Phase 7 finalization 7.2 s, the
#: projected reasons 3.9 s, the seal and the final replay) about 7-8 replays, and the
#: result's emission about 8 more.


class ProducerActivation(str, Enum):
    """Whether R starts, and why not (closed; the rows of the activation table)."""

    RUN = "run"
    PAIR_TERMINAL = "pair_terminal"
    NO_ANALYSIS_DEADLINE = "no_analysis_deadline"
    NO_INPUT = "no_input"
    #: the pair's deadline leaves no more than ``FINALIZE_RESERVE_FLOOR_SECONDS``: R does
    #: not start, and the provisional decision (a replay of the stream) is not computed
    NO_BUDGET = "no_budget"
    NOT_NEEDED = "not_needed"
    NOT_ELIGIBLE = "not_eligible"
    #: deciding the activation itself failed (reading the commit record, the provisional
    #: decision): R does not run, the failure is R's record
    ACTIVATION_FAILED = "activation_failed"


class ProducerStop(str, Enum):
    """How a started (or budgeted) R ended without an artifact (closed)."""

    BUDGET_EXHAUSTED = "budget_exhausted"
    STOPPED_BY_LIMITATION = "stopped_by_limitation"
    STOPPED_BY_INTERNAL_ERROR = "stopped_by_internal_error"
    FAILED = "failed"


class CommittedInputStatus(str, Enum):
    """The retrieval of a committed counterexample's assignment (closed)."""

    RETRIEVED = "retrieved"
    COMMIT_RECORD_INVALID = "commit_record_invalid"
    COMMIT_NOT_IN_STREAM = "commit_not_in_stream"
    WITNESS_UNAVAILABLE = "witness_unavailable"


def producer_activation(
    *, pair_terminal: bool, analysis_deadline: bool, has_input: bool,
    provisional_outcome: Optional[Callable[[], Outcome]],
    remaining_seconds: Optional[float] = None,
) -> ProducerActivation:
    """The activation table (module docstring).  ``provisional_outcome`` is called
    only when every cheaper row has passed (it replays the stream)."""
    if pair_terminal:
        return ProducerActivation.PAIR_TERMINAL
    if not analysis_deadline:
        return ProducerActivation.NO_ANALYSIS_DEADLINE
    if not has_input:
        return ProducerActivation.NO_INPUT
    if remaining_seconds is not None and remaining_seconds <= FINALIZE_RESERVE_FLOOR_SECONDS:
        return ProducerActivation.NO_BUDGET
    if provisional_outcome is None:
        raise ValueError("the activation needs the provisional decision")
    outcome = Outcome(provisional_outcome())
    if outcome in (Outcome.NOT_EQ, Outcome.EQUIVALENT):
        return ProducerActivation.NOT_NEEDED
    if outcome in (Outcome.TIMEOUT, Outcome.ERROR):
        return ProducerActivation.NOT_ELIGIBLE
    return ProducerActivation.RUN


def finalize_reserve_seconds(provisional_replay_seconds: float) -> float:
    """The time kept after R for the rest of ``finish``: a floor, and a multiple of
    the provisional replay this pair took (the final replay repeats that work)."""
    return _plan_reserve_seconds(provisional_replay_seconds)


def producer_budget(configured_seconds: float, remaining_seconds: float, reserve_seconds: float) -> float:
    """R's seconds: the configured budget, never past the pair's deadline minus the reserve."""
    return min(float(configured_seconds), float(remaining_seconds) - float(reserve_seconds))


def model_digest(model: Any) -> str:
    """The commit record's model digest scheme (``sha256(repr(counterexample_raw))``:
    ``proof.obligations.pair_disposition`` and the monolithic strategy)."""
    return hashlib.sha256(repr(model).encode("utf-8")).hexdigest()


def _candidate_models(result: Any) -> Tuple[Any, ...]:
    """The assignments the result holds: its counterexample and its SAT rows' models."""
    from scripts.function_tracer_pcode.smt.interface import SolverStatus

    found = []
    raw = getattr(result, "counterexample_raw", None)
    if isinstance(raw, Mapping) and raw:
        found.append(raw)
    for row in getattr(getattr(result, "solver_results", None), "results", None) or ():
        model = getattr(row, "model", None)
        if getattr(row, "status", None) is SolverStatus.SAT and isinstance(model, Mapping) and model:
            found.append(model)
    return tuple(found)


@dataclass(frozen=True)
class CommittedInput:
    """The retrieval of a committed counterexample's assignment."""

    status: CommittedInputStatus
    candidate: Any = None
    detail: Mapping[str, Any] = field(default_factory=dict)

    def to_json(self) -> Mapping[str, Any]:
        return {"status": self.status.value, **dict(self.detail)}


def committed_input(committed: Any, result: Any, prefix_events: Sequence[Any], result_occurrence_id: str) -> CommittedInput:
    """The committed counterexample's assignment, bound to the commit record (D3).

    Admitted only when (1) the commit record is exact, (2) this session's stream
    holds exactly one ``COUNTEREXAMPLE`` event of this pair occurrence whose proof
    artifact digest is the commit's, and (3) an assignment the result holds has
    the commit's model digest.  The candidate's source carries the commit's
    identities (model, formula, premise, pair key, proof artifact, event).
    """
    from scripts.function_tracer_pcode.authority.lifecycle.production_signals import (
        CommittedSafeCounterexample,
    )
    from scripts.function_tracer_pcode.concrete.input_candidate import (
        FormulaAssignmentCandidate,
        InputOrigin,
    )

    if type(committed) is not CommittedSafeCounterexample:
        return CommittedInput(CommittedInputStatus.COMMIT_RECORD_INVALID)
    binding = committed.counterexample_binding
    events = [
        event for event in prefix_events
        if event.header.event_type is EventType.COUNTEREXAMPLE
        and event.header.result_occurrence_id == result_occurrence_id
        and getattr(event.authority_payload, "proof_artifact_digest", None) == committed.proof_artifact_digest
    ]
    detail = {
        "model_digest": binding.model_digest,
        "formula_digest": binding.formula_digest,
        "premise_digest": binding.premise_digest,
        "pair_key": repr(binding.pair_key),
        "commit_proof_artifact_digest": committed.proof_artifact_digest,
    }
    if len(events) != 1:
        return CommittedInput(CommittedInputStatus.COMMIT_NOT_IN_STREAM, detail={**detail, "events": len(events)})
    detail["commit_event_sequence"] = events[0].header.sequence_number
    matches = [model for model in _candidate_models(result) if model_digest(model) == binding.model_digest]
    if not matches:
        return CommittedInput(CommittedInputStatus.WITNESS_UNAVAILABLE, detail=detail)
    candidate = FormulaAssignmentCandidate(InputOrigin.COMMITTED_COUNTEREXAMPLE, matches[0], source=detail)
    return CommittedInput(CommittedInputStatus.RETRIEVED, candidate, detail)


@dataclass
class ProducerRecord:
    """What the stage did for one pair (plain data plus the artifact, if any)."""

    activation: ProducerActivation
    artifact: Any = None
    stop: Optional[ProducerStop] = None
    committed: Optional[CommittedInput] = None
    budget_seconds: Optional[float] = None
    reserve_seconds: Optional[float] = None
    provisional_outcome: Optional[str] = None
    provisional_seconds: Optional[float] = None
    seconds: Optional[float] = None
    stop_detail: Optional[Mapping[str, Any]] = None
    event_published: bool = False
    event_failure: Optional[str] = None
    event_sequence: Optional[int] = None
    #: the input candidates R runs (not serialized: the artifact records their provenance)
    candidates: Tuple[Any, ...] = ()

    def to_json(self) -> Mapping[str, Any]:
        return {
            "version": CONCRETE_PRODUCER_VERSION,
            "activation": self.activation.value,
            "stop": None if self.stop is None else self.stop.value,
            "stop_detail": None if self.stop_detail is None else dict(self.stop_detail),
            "committed_input": None if self.committed is None else self.committed.to_json(),
            "provisional_outcome": self.provisional_outcome,
            "provisional_seconds": self.provisional_seconds,
            "budget_seconds": None if self.budget_seconds is None else round(self.budget_seconds, 4),
            "reserve_seconds": None if self.reserve_seconds is None else round(self.reserve_seconds, 4),
            "seconds": self.seconds,
            "artifact_digest": None if self.artifact is None else self.artifact.artifact_digest,
            "event": {
                "published": self.event_published,
                "failure": self.event_failure,
                "sequence": self.event_sequence,
            },
        }


def concrete_event_intent(artifact: Any) -> EventIntent:
    """The record event of R's artifact."""
    evidence = getattr(artifact, "evidence", None)
    recorded = artifact.decisive and evidence is not None
    return EventIntent(
        EventType.CONCRETE_EVIDENCE_RECORDED,
        ConcreteEvidenceEventAuthority(
            producer_version=CONCRETE_PRODUCER_VERSION,
            outcome="EVIDENCE_RECORDED" if recorded else "NO_EVIDENCE",
            artifact_digest=artifact.artifact_digest,
            evidence_record_digest=evidence.record_digest if recorded else None,
        ),
    )


def concrete_record_in_stream(stream: Any, artifact: Any) -> bool:
    """The sealed stream holds exactly one R record and it names this artifact (and its evidence)."""
    records = [
        event for event in getattr(stream, "events", ()) or ()
        if event.header.event_type is EventType.CONCRETE_EVIDENCE_RECORDED
    ]
    if len(records) != 1 or artifact is None:
        return False
    payload = records[0].authority_payload
    evidence = getattr(artifact, "evidence", None)
    expected = evidence.record_digest if artifact.decisive and evidence is not None else None
    return (
        payload.artifact_digest == artifact.artifact_digest
        and payload.evidence_record_digest == expected
        and payload.producer_version == CONCRETE_PRODUCER_VERSION
    )


class _ProducerConsumer:
    """The failure-ledger identity of R (no pair has it)."""

    __slots__ = ()

    def __repr__(self) -> str:  # pragma: no cover - debug display
        return "ConcreteEvidenceProducer"


def _stop_detail(exc: BaseException) -> Mapping[str, Any]:
    reason_id = getattr(exc, "reason_id", None)
    return {
        "reason_id": reason_id if reason_id is not None else getattr(exc, "exception_type", type(exc).__name__),
        "site": getattr(exc, "site", None),
    }


def run_concrete_producer(
    context: Any,
    *,
    result: Any,
    options: Any,
    subjects_factory: Optional[Callable[..., Any]],
    analyses: Optional[Tuple[Any, Any]],
    pair_terminal: bool,
    observation_inputs: Callable[[Any, Any], Mapping[str, Any]],
    clock: Callable[[], float] = time.monotonic,
) -> Optional[ProducerRecord]:
    """Run R for one pair inside ``finish`` (``context`` is the ``PreSealContext``).

    Returns ``None`` when concrete execution is not configured (no record, no
    event: the stage does not exist for this checker).  Never raises an
    ``Exception``: whatever happens is R's record.
    """
    from scripts.function_tracer_pcode.core.deadline import DeadlinePolicy, deadline_scope
    from scripts.function_tracer_pcode.core.errors import AnalysisLimitation, pair_failure_scope
    from scripts.function_tracer_pcode.proof.concrete_counterexample import produce_concrete_evidence

    if options is None or subjects_factory is None:
        return None
    started = clock()
    record = ProducerRecord(ProducerActivation.ACTIVATION_FAILED)
    try:
        # R's boundary: everything R does (decide its activation, open the subjects, run,
        # record) fails as R
        if not _activate(record, context, result=result, options=options, analyses=analyses,
                         pair_terminal=pair_terminal, clock=clock):
            return _finished(record, started, clock)
        if record.artifact is None:
            budget, candidates = record.budget_seconds, record.candidates
            _outcome, projection = context.provisional()
            with pair_failure_scope(_ProducerConsumer(), None) as ledger, \
                    deadline_scope(DeadlinePolicy(budget_seconds=budget)):
                subjects = subjects_factory(*analyses, observation_inputs=observation_inputs(projection, result))
                artifact = produce_concrete_evidence(
                    candidates, subjects, budget_seconds=budget,
                    step_limit=int(getattr(options, "step_limit", 0)),
                    clock=clock, result_occurrence_id=context.result_occurrence_id,
                )
                pending = ledger.pending_failure()
            if pending is not None:
                # a limitation / internal bug recorded inside R and swallowed somewhere:
                # the artifact is incomplete; R produced nothing (fail closed)
                exc = pending.exception
                record.stop = (
                    ProducerStop.STOPPED_BY_LIMITATION if getattr(exc, "reason_id", None) is not None
                    else ProducerStop.STOPPED_BY_INTERNAL_ERROR
                )
                record.stop_detail = {**_stop_detail(exc), "swallowed": True}
                return _finished(record, started, clock)
            record.artifact = artifact
        record.seconds = round(clock() - started, 4)
        record.event_published = context.emit_records((concrete_event_intent(record.artifact),))
        if record.event_published:
            record.event_sequence = context.emitted[0]
        else:
            record.event_failure = context.emission_failure
    except AnalysisLimitation as exc:
        _stopped(record, ProducerStop.STOPPED_BY_LIMITATION, {**_stop_detail(exc), "swallowed": False}, context)
    except Exception as exc:  # noqa: BLE001 - R's boundary (Issue #336, approved 2026-12-01: the one handler)
        # an unexpected failure of R (a bug) is R's record (stop ``failed`` with the exception
        # type, in the result's diagnostics); the pair's decision, ledger and exit code are not R's
        _stopped(record, ProducerStop.FAILED, {"error": f"{type(exc).__name__}: {exc}"[:300]}, context)
    return _finished(record, started, clock)


def _activate(record: ProducerRecord, context: Any, *, result: Any, options: Any, analyses: Any,
              pair_terminal: bool, clock: Callable[[], float]) -> bool:
    """Decide R's activation, inputs and budget into ``record``; ``True`` when R runs now
    (a spent budget leaves its non-decisive artifact in ``record`` and runs nothing)."""
    from scripts.function_tracer_pcode.authority.lifecycle.production_signals import (
        committed_safe_counterexample,
    )
    from scripts.function_tracer_pcode.concrete.input_candidate import smt_witness_candidates
    from scripts.function_tracer_pcode.core.deadline import active_deadline
    from scripts.function_tracer_pcode.proof.concrete_counterexample import (
        CONCRETE_BUDGET_EXHAUSTED,
        ConcreteCounterexampleArtifact,
        solver_witnesses,
    )

    deadline = active_deadline()
    try:
        committed = committed_safe_counterexample(context.session)
    except TypeError:
        committed = None
        record.committed = CommittedInput(CommittedInputStatus.COMMIT_RECORD_INVALID)
    if committed is not None:
        record.committed = committed_input(committed, result, context.prefix_events(), context.result_occurrence_id)
        candidates = (record.committed.candidate,) if record.committed.candidate is not None else ()
    elif record.committed is not None:
        candidates = ()
    else:
        candidates = smt_witness_candidates(solver_witnesses(result))
    provisional_seconds = []

    def provisional() -> Outcome:
        began = clock()
        outcome, _projection = context.provisional()
        provisional_seconds.append(clock() - began)
        return outcome

    record.activation = producer_activation(
        pair_terminal=pair_terminal,
        analysis_deadline=deadline is not None,
        has_input=bool(candidates) and analyses is not None,
        provisional_outcome=provisional,
        remaining_seconds=deadline.remaining_seconds() if deadline is not None else None,
    )
    if provisional_seconds:
        record.provisional_seconds = round(provisional_seconds[0], 4)
        record.provisional_outcome = context.provisional()[0].value
    if record.activation is not ProducerActivation.RUN:
        return False
    record.candidates = tuple(candidates)
    record.reserve_seconds = finalize_reserve_seconds(record.provisional_seconds or 0.0)
    record.budget_seconds = producer_budget(
        getattr(options, "budget_seconds", 0.0), deadline.remaining_seconds(), record.reserve_seconds,
    )
    if record.budget_seconds <= 0:
        record.stop = ProducerStop.BUDGET_EXHAUSTED
        record.artifact = ConcreteCounterexampleArtifact._create(
            witness_count=len(candidates), inputs=tuple(c.provenance() for c in candidates),
            non_decisive_reasons=(CONCRETE_BUDGET_EXHAUSTED,),
        )
    return True


def _stopped(record: ProducerRecord, stop: ProducerStop, detail: Mapping[str, Any], context: Any) -> None:
    """R stopped: before an artifact, R produced nothing; after it, its record is not published."""
    if record.artifact is not None and getattr(context, "emission_failure", None) is not None:
        record.event_failure = f"{context.emission_failure}:{detail.get('error') or detail.get('reason_id')}"[:300]
        return
    record.artifact = None
    record.stop = stop
    record.stop_detail = dict(detail)


def _finished(record: ProducerRecord, started: float, clock: Callable[[], float]) -> ProducerRecord:
    if record.seconds is None:
        record.seconds = round(clock() - started, 4)
    return record


__all__ = [
    "CONCRETE_PRODUCER_VERSION",
    "CommittedInput",
    "CommittedInputStatus",
    "FINALIZE_RESERVE_FLOOR_SECONDS",
    "FINALIZE_RESERVE_REPLAY_FACTOR",
    "ProducerActivation",
    "ProducerRecord",
    "ProducerStop",
    "committed_input",
    "concrete_event_intent",
    "concrete_record_in_stream",
    "finalize_reserve_seconds",
    "model_digest",
    "producer_activation",
    "producer_budget",
    "run_concrete_producer",
]
