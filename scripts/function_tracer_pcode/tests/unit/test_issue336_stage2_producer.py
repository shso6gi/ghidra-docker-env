# -*- coding: utf-8 -*-
"""Issue #336 (E3) stage 2: the concrete evidence producer R runs before the decision.

AC 15  R runs inside ``finish`` before the decision; its record is a
       ``CONCRETE_EVIDENCE_RECORDED`` event of the same session's stream; no path
       after the decision runs concrete execution or changes the decision.
AC 16  the activation table (UNKNOWN / decided / terminal / no deadline / committed).
AC 17  failure paths: an exception, an ``AnalysisLimitation`` (raised or swallowed),
       R's own deadline, the budget, non-determinism, an executor refusal and a
       failed event publication leave the pair's decision, ledger, failure gate,
       ``error_message`` and exit code unchanged.
AC 18  the deadline boundary: R's budget is what is left of the pair's deadline
       after the finalization reserve; the reserve follows the pair's replay
       cost; a deadline expiring inside R stops R, never the pair.
AC 19  a committed counterexample: retrieved and bound to the commit record ->
       evidence of origin ``committed_counterexample``; otherwise recorded, R does
       not run, the decision is unchanged.
"""

from __future__ import annotations

import ast
import json
import pathlib
import time
from types import SimpleNamespace
from unittest.mock import patch

import pytest

from scripts.function_tracer_pcode.authority.contracts import CLI_EXIT_CODE_BY_OUTCOME, Outcome
from scripts.function_tracer_pcode.authority.decision import concrete_producer as producer_module
from scripts.function_tracer_pcode.authority.decision.concrete_producer import (
    FINALIZE_RESERVE_FLOOR_SECONDS,
    FINALIZE_RESERVE_REPLAY_FACTOR,
    CommittedInputStatus,
    ProducerActivation,
    ProducerStop,
    committed_input,
    concrete_event_intent,
    concrete_record_in_stream,
    finalize_reserve_seconds,
    model_digest,
    producer_activation,
    producer_budget,
)
from scripts.function_tracer_pcode.authority.decision.conditional_lane import run_production_conditional_lane
from scripts.function_tracer_pcode.authority.lifecycle.production_signals import (
    CommittedSafeCounterexample,
    SAFE_COUNTEREXAMPLE_COMMITTED_KEY,
    SatCounterexampleEvidenceBinding,
)
from scripts.function_tracer_pcode.authority.lifecycle.stream import (
    ConcreteEvidenceEventAuthority,
    DecisiveProofEventAuthority,
    EventIntent,
    EventType,
)
from scripts.function_tracer_pcode.core.deadline import DeadlinePolicy, active_deadline, checkpoint, deadline_scope
from scripts.function_tracer_pcode.core.errors import (
    AnalysisLimitation,
    current_pair_ledger,
    pair_failure_scope,
    raise_limitation,
    record_limitation,
    reset_pair_failure_scopes,
)
from scripts.function_tracer_pcode.core.deadline import finalization as deadline_finalization
from scripts.function_tracer_pcode.smt.interface import SolverStatus
from scripts.function_tracer_pcode.tests.unit._concrete_producer_harness import (
    PreSealContextDouble,
    StreamDouble,
    recorded,
    run_producer,
)
from scripts.function_tracer_pcode.tests.unit.test_concrete_counterexample_lane import (
    NO_OBSERVATION,
    SAT_REASON,
    WITNESS,
    Fixed,
    _analysis,
    _clean,
    _sat_pair,
    _Solver,
    _subjects,
)

PACKAGE_ROOT = pathlib.Path(__file__).resolve().parents[2]
ANALYSES = (_analysis(), _analysis(0x2000))
OPTIONS = SimpleNamespace(budget_seconds=30.0, step_limit=1000)
BUDGET_REASON = "analysis_budget_exceeded"


@pytest.fixture(autouse=True)
def _clean_ledgers():
    reset_pair_failure_scopes()
    yield
    reset_pair_failure_scopes()


def _factory(left, right):
    return lambda a1, a2, observation_inputs=None: _subjects(left, right, (a1, a2))


def _lane(result, projection, context, record, *, external_lane=True):
    return run_production_conditional_lane(
        result, projection=projection, analyses=ANALYSES, observation_policy=NO_OBSERVATION,
        solver_runner=_Solver(True), concrete_record=record, sealed_stream=context.sealed_stream(),
        external_lane=external_lane,
        input_correspondence_factory=lambda: None,
    )


class _PairScope:
    """The pair's own ledger and deadline, in the finalization R runs in (``finish``)."""

    def __init__(self, seconds=600.0):
        self.seconds = seconds

    def __enter__(self):
        self._ledger_cm = pair_failure_scope(("pair", "identity"), None)
        self.ledger = self._ledger_cm.__enter__()
        self._deadline_cm = deadline_scope(DeadlinePolicy(self.seconds))
        self.deadline = self._deadline_cm.__enter__()
        self._final_cm = deadline_finalization()
        self._final_cm.__enter__()
        return self

    def __exit__(self, *exc):
        self._final_cm.__exit__(*exc)
        self._deadline_cm.__exit__(*exc)
        self._ledger_cm.__exit__(*exc)
        return False


def _assert_pair_untouched(scope):
    assert current_pair_ledger() is scope.ledger
    assert scope.ledger.pending_failure() is None
    assert scope.deadline.tripped is False


# ---------------------------------------------------------------- AC 16

@pytest.mark.parametrize("state, expected, consulted", [
    (dict(pair_terminal=True, analysis_deadline=True, has_input=True), ProducerActivation.PAIR_TERMINAL, False),
    (dict(pair_terminal=False, analysis_deadline=False, has_input=True),
     ProducerActivation.NO_ANALYSIS_DEADLINE, False),
    (dict(pair_terminal=False, analysis_deadline=True, has_input=False), ProducerActivation.NO_INPUT, False),
    (dict(pair_terminal=False, analysis_deadline=True, has_input=True, outcome=Outcome.NOT_EQ),
     ProducerActivation.NOT_NEEDED, True),
    (dict(pair_terminal=False, analysis_deadline=True, has_input=True, outcome=Outcome.EQUIVALENT),
     ProducerActivation.NOT_NEEDED, True),
    (dict(pair_terminal=False, analysis_deadline=True, has_input=True, outcome=Outcome.TIMEOUT),
     ProducerActivation.NOT_ELIGIBLE, True),
    (dict(pair_terminal=False, analysis_deadline=True, has_input=True, outcome=Outcome.ERROR),
     ProducerActivation.NOT_ELIGIBLE, True),
    (dict(pair_terminal=False, analysis_deadline=True, has_input=True, outcome=Outcome.UNKNOWN),
     ProducerActivation.RUN, True),
])
def test_each_row_of_the_activation_table(state, expected, consulted):
    calls = []
    outcome = state.pop("outcome", Outcome.UNKNOWN)

    def provisional():
        calls.append(1)
        return outcome

    assert producer_activation(provisional_outcome=provisional, **state) is expected
    # the provisional decision (a replay of the stream) is read only after every cheaper row
    assert bool(calls) is consulted


@pytest.mark.wall_clock
@pytest.mark.parametrize("outcome, activation", [
    (Outcome.NOT_EQ, ProducerActivation.NOT_NEEDED), (Outcome.EQUIVALENT, ProducerActivation.NOT_NEEDED),
    (Outcome.TIMEOUT, ProducerActivation.NOT_ELIGIBLE), (Outcome.ERROR, ProducerActivation.NOT_ELIGIBLE),
])
def test_a_decided_pair_runs_nothing_and_publishes_nothing(outcome, activation):
    projection, result = _sat_pair(SAT_REASON)
    left = Fixed(_clean(13))
    context = PreSealContextDouble(projection, outcome)
    with _PairScope() as scope:
        record = run_producer(context, result, subjects_factory=_factory(left, Fixed(_clean(14))), analyses=ANALYSES)
        _assert_pair_untouched(scope)
    assert record.activation is activation and record.artifact is None
    assert left.requests == [] and context.published == []
    assert record.to_json()["provisional_outcome"] == outcome.value


@pytest.mark.wall_clock
def test_a_terminal_pair_and_a_pair_without_deadline_run_nothing():
    projection, result = _sat_pair(SAT_REASON)
    left = Fixed(_clean(13))
    context = PreSealContextDouble(projection)
    with _PairScope():
        terminal = run_producer(context, result, subjects_factory=_factory(left, Fixed(_clean(14))),
                                analyses=ANALYSES, pair_terminal=True)
    assert terminal.activation is ProducerActivation.PAIR_TERMINAL
    no_deadline = run_producer(context, result, subjects_factory=_factory(left, Fixed(_clean(14))), analyses=ANALYSES)
    assert no_deadline.activation is ProducerActivation.NO_ANALYSIS_DEADLINE
    assert left.requests == [] and context.provisional_calls == 0


def test_without_concrete_execution_there_is_no_stage():
    projection, result = _sat_pair(SAT_REASON)
    context = PreSealContextDouble(projection)
    assert run_producer(context, result, subjects_factory=None, analyses=ANALYSES) is None


# ---------------------------------------------------------------- AC 15

@pytest.mark.wall_clock
def test_r_publishes_one_record_naming_its_artifact_and_the_lane_issues_only_from_it():
    projection, result = _sat_pair(SAT_REASON)
    context = PreSealContextDouble(projection)
    with _PairScope() as scope:
        record = run_producer(context, result, subjects_factory=_factory(Fixed(_clean(13)), Fixed(_clean(14))),
                              analyses=ANALYSES)
        _assert_pair_untouched(scope)
    assert record.activation is ProducerActivation.RUN and record.artifact.decisive
    (event,) = context.published
    assert event.header.event_type is EventType.CONCRETE_EVIDENCE_RECORDED
    payload = event.authority_payload
    assert payload.artifact_digest == record.artifact.artifact_digest
    assert payload.evidence_record_digest == record.artifact.evidence.record_digest
    assert payload.outcome == "EVIDENCE_RECORDED"
    assert record.event_published and record.event_sequence == event.header.sequence_number
    assert concrete_record_in_stream(context.sealed_stream(), record.artifact)
    diagnostics = _lane(result, projection, context, record)
    assert diagnostics["conditional_lane"] == "issued" and diagnostics["conditional_outcome"] == "NOT_EQ"
    # the decision itself was never touched by R or by the lane
    assert result.decision_receipt.outcome is Outcome.UNKNOWN and result.final_outcome == "UNKNOWN"


@pytest.mark.wall_clock
@pytest.mark.parametrize("stream_events", ["none", "other_artifact", "two_records"])
def test_an_artifact_whose_record_is_not_in_the_sealed_stream_backs_nothing(stream_events):
    projection, result = _sat_pair(SAT_REASON)
    context = PreSealContextDouble(projection)
    with _PairScope():
        record = run_producer(context, result, subjects_factory=_factory(Fixed(_clean(13)), Fixed(_clean(14))),
                              analyses=ANALYSES)
    (event,) = context.published
    other = recorded(EventIntent(EventType.CONCRETE_EVIDENCE_RECORDED, ConcreteEvidenceEventAuthority(
        producer_version=producer_module.CONCRETE_PRODUCER_VERSION, outcome="NO_EVIDENCE", artifact_digest="f" * 64,
    )), 9)
    context.published = {"none": [], "other_artifact": [other], "two_records": [event, event]}[stream_events]
    diagnostics = _lane(result, projection, context, record)
    assert result.conditional_outcome is None and result.conditional_decision_receipt is None
    assert diagnostics.get("concrete_not_in_stream") is True
    assert "concrete_replay" not in diagnostics


def test_the_record_event_carries_no_record_digest_without_evidence():
    with pytest.raises(TypeError):
        ConcreteEvidenceEventAuthority("v", "EVIDENCE_RECORDED", "a" * 64, None)
    with pytest.raises(ValueError):
        ConcreteEvidenceEventAuthority("v", "NO_EVIDENCE", "a" * 64, "b" * 64)
    with pytest.raises(ValueError):
        ConcreteEvidenceEventAuthority("v", "SOMETHING", "a" * 64, None)


def _production_modules():
    for path in sorted(PACKAGE_ROOT.rglob("*.py")):
        relative = path.relative_to(PACKAGE_ROOT).as_posix()
        if relative.startswith("tests/"):
            continue
        yield relative, ast.parse(path.read_text(encoding="utf-8"))


def test_only_the_producer_stage_runs_concrete_execution():
    """No path after the decision runs concrete execution (AC 15): the producer entry is
    referenced only by the stage before the decision (and defined by the proof module)."""
    entries = {"produce_concrete_evidence", "run_concrete_counterexample_proof", "replay_inputs", "replay_witnesses"}
    users = set()
    for relative, tree in _production_modules():
        for node in ast.walk(tree):
            name = node.id if isinstance(node, ast.Name) else node.attr if isinstance(node, ast.Attribute) else (
                node.name if isinstance(node, ast.alias) else None)
            if name in entries:
                users.add(relative)
    assert users == {
        "authority/decision/concrete_producer.py",
        "proof/concrete_counterexample.py",
        "concrete/replay.py",
    }


def test_the_conditional_lane_never_finalizes_the_unconditional_decision():
    lane = (PACKAGE_ROOT / "authority/decision/conditional_lane.py").read_text(encoding="utf-8")
    tree = ast.parse(lane)
    called = {node.func.attr if isinstance(node.func, ast.Attribute) else getattr(node.func, "id", None)
              for node in ast.walk(tree) if isinstance(node, ast.Call)}
    assert "finalize_decision" not in called and "attach_canonical_decision" not in called
    assert "finalize_conditional_decision_with_scope" in called


# ---------------------------------------------------------------- AC 17

def _raise(exc):
    def factory(*_a, **_k):
        raise exc
    return factory


def _swallowed_limitation(*_a, **_k):
    try:
        raise_limitation(AnalysisLimitation(BUDGET_REASON, "inside R", site="r_site", target_key=("r",)))
    except AnalysisLimitation:
        pass
    return _subjects(Fixed(_clean(13)), Fixed(_clean(14)))


@pytest.mark.wall_clock
@pytest.mark.parametrize("factory, stop", [
    (_raise(RuntimeError("bug in R")), ProducerStop.FAILED),
    (_raise(AnalysisLimitation(BUDGET_REASON, "limit", site="r_site", target_key=("r",))),
     ProducerStop.STOPPED_BY_LIMITATION),
    (_swallowed_limitation, ProducerStop.STOPPED_BY_LIMITATION),
], ids=["exception", "limitation", "swallowed_limitation"])
def test_a_failure_inside_r_stays_in_rs_record(factory, stop):
    projection, result = _sat_pair(SAT_REASON)
    context = PreSealContextDouble(projection)
    with _PairScope() as scope:
        record = run_producer(context, result, subjects_factory=factory, analyses=ANALYSES)
        _assert_pair_untouched(scope)
    assert record.stop is stop and record.artifact is None and context.published == []
    assert _lane(result, projection, context, record)["conditional_lane"] in ("not_constructed", "non_decisive")
    assert result.conditional_outcome is None and result.decision_receipt.outcome is Outcome.UNKNOWN


@pytest.mark.wall_clock
def test_a_failure_deciding_the_activation_is_rs_record():
    projection, result = _sat_pair(SAT_REASON)

    class BrokenProvisional(PreSealContextDouble):
        def provisional(self):
            raise ValueError("the prefix does not replay")

    context = BrokenProvisional(projection)
    left = Fixed(_clean(13))
    with _PairScope() as scope:
        record = run_producer(context, result, subjects_factory=_factory(left, Fixed(_clean(14))), analyses=ANALYSES)
        _assert_pair_untouched(scope)
    assert record.activation is ProducerActivation.ACTIVATION_FAILED and record.stop is ProducerStop.FAILED
    assert left.requests == [] and context.published == [] and record.artifact is None


@pytest.mark.wall_clock
def test_rs_own_deadline_stops_r_and_never_the_pair():
    projection, result = _sat_pair(SAT_REASON)
    context = PreSealContextDouble(projection)
    seen = {}

    def factory(*_a, **_k):
        inner = active_deadline()
        seen["inner"] = inner
        end = time.monotonic() + 1.0
        while time.monotonic() < end and inner.remaining_seconds() > 0:
            pass
        checkpoint("inside_r")   # past R's budget: R's deadline trips
        raise AssertionError("unreachable")

    with _PairScope() as scope:
        record = run_producer(context, result, subjects_factory=factory, analyses=ANALYSES,
                              options=SimpleNamespace(budget_seconds=0.05, step_limit=1000))
        _assert_pair_untouched(scope)
        assert seen["inner"] is not scope.deadline and seen["inner"].tripped
        assert seen["inner"].absolute <= scope.deadline.absolute - FINALIZE_RESERVE_FLOOR_SECONDS
    assert record.stop is ProducerStop.STOPPED_BY_LIMITATION and record.stop_detail["site"] == "inside_r"


@pytest.mark.wall_clock
def test_a_deadline_spent_before_r_costs_nothing_not_even_the_provisional_replay():
    # a heavy finalization runs past the analysis deadline (it has no checkpoint): by the time
    # finish reaches R, no more than the reserve's floor is left (runner regression at 21552009:
    # dart/test N_B16/O_B13 paid the provisional replay, ~8 s, at 538 s of a 600 s process limit)
    projection, result = _sat_pair(SAT_REASON)
    left = Fixed(_clean(13))
    context = PreSealContextDouble(projection)
    with _PairScope(seconds=FINALIZE_RESERVE_FLOOR_SECONDS - 1.0) as scope:
        record = run_producer(context, result, subjects_factory=_factory(left, Fixed(_clean(14))), analyses=ANALYSES)
        _assert_pair_untouched(scope)
    assert record.activation is ProducerActivation.NO_BUDGET and left.requests == []
    assert context.provisional_calls == 0 and record.provisional_outcome is None
    assert record.artifact is None and context.published == []
    assert result.conditional_outcome is None


@pytest.mark.wall_clock
def test_a_budget_spent_by_the_reserve_runs_nothing_but_is_recorded():
    projection, result = _sat_pair(SAT_REASON)
    ticks = {"now": 1000.0}

    class SlowProvisional(PreSealContextDouble):
        def provisional(self):
            if self.provisional_calls == 0:
                ticks["now"] += 2.0   # the replay took 2 s: the reserve is floor + 20 s
            return super().provisional()

    left = Fixed(_clean(13))
    context = SlowProvisional(projection)
    with _PairScope(seconds=FINALIZE_RESERVE_FLOOR_SECONDS + 10.0) as scope:
        record = run_producer(context, result, subjects_factory=_factory(left, Fixed(_clean(14))), analyses=ANALYSES,
                              clock=lambda: ticks["now"])
        _assert_pair_untouched(scope)
    assert record.activation is ProducerActivation.RUN
    assert record.stop is ProducerStop.BUDGET_EXHAUSTED and left.requests == []
    assert record.artifact.non_decisive_reasons == ("concrete_replay_budget_exhausted",)
    (event,) = context.published   # a non-decisive artifact is recorded too
    assert event.authority_payload.outcome == "NO_EVIDENCE"
    assert result.conditional_outcome is None


@pytest.mark.wall_clock
@pytest.mark.parametrize("left, factory_kind, reason", [
    (Fixed(_clean(13), _clean(15)), "subjects", "concrete_replay_nondeterministic"),
    (None, "refused", "concrete_replay_side_unavailable"),
])
def test_non_determinism_and_an_executor_refusal_back_no_verdict(left, factory_kind, reason):
    projection, result = _sat_pair(SAT_REASON)
    context = PreSealContextDouble(projection)
    if factory_kind == "subjects":
        factory = _factory(left, Fixed(_clean(14)))
    else:
        def factory(a1, a2, observation_inputs=None):
            return ("PROGRAM_NOT_MODELLED:x", _subjects(Fixed(_clean(13)), Fixed(_clean(14)), (a1, a2))[1])
    with _PairScope() as scope:
        record = run_producer(context, result, subjects_factory=factory, analyses=ANALYSES)
        _assert_pair_untouched(scope)
    assert not record.artifact.decisive and reason in record.artifact.non_decisive_reasons
    _lane(result, projection, context, record)
    assert result.conditional_outcome is None and result.decision_receipt.outcome is Outcome.UNKNOWN


@pytest.mark.wall_clock
@pytest.mark.parametrize("context_kw, failure", [
    (dict(admits=False), "event_contract_not_admitted"),
    (dict(emit_error=RuntimeError("x")), "emission_failed:RuntimeError"),
])
def test_a_failed_publication_leaves_no_record_and_no_verdict(context_kw, failure):
    projection, result = _sat_pair(SAT_REASON)
    context = PreSealContextDouble(projection, **context_kw)
    with _PairScope() as scope:
        record = run_producer(context, result, subjects_factory=_factory(Fixed(_clean(13)), Fixed(_clean(14))),
                              analyses=ANALYSES)
        _assert_pair_untouched(scope)
    assert record.artifact.decisive and not record.event_published and record.event_failure == failure
    diagnostics = _lane(result, projection, context, record)
    assert diagnostics["concrete_not_in_stream"] is True and result.conditional_outcome is None


# ---------------------------------------------------------------- AC 18

def test_the_budget_keeps_the_finalization_reserve():
    assert finalize_reserve_seconds(0.0) == FINALIZE_RESERVE_FLOOR_SECONDS
    assert finalize_reserve_seconds(2.0) == FINALIZE_RESERVE_FLOOR_SECONDS + 2.0 * FINALIZE_RESERVE_REPLAY_FACTOR
    assert producer_budget(60.0, 400.0, 50.0) == 60.0          # the configured budget
    assert producer_budget(60.0, 80.0, 50.0) == 30.0           # what is left after the reserve
    assert producer_budget(60.0, 40.0, 50.0) < 0               # nothing left: R does not start


@pytest.mark.wall_clock
def test_r_never_runs_into_the_reserve_and_the_reserve_follows_the_replay_cost():
    projection, result = _sat_pair(SAT_REASON)
    ticks = {"now": 1000.0}

    class SlowProvisional(PreSealContextDouble):
        def provisional(self):
            if self.provisional_calls == 0:
                ticks["now"] += 4.0   # this pair's replay took 4 s
            return super().provisional()

    context = SlowProvisional(projection)
    left, right = Fixed(_clean(13)), Fixed(_clean(14))
    with _PairScope(seconds=120.0) as scope:
        remaining = scope.deadline.remaining_seconds()
        record = run_producer(context, result, subjects_factory=_factory(left, right), analyses=ANALYSES,
                              options=SimpleNamespace(budget_seconds=600.0, step_limit=1000),
                              clock=lambda: ticks["now"])
        _assert_pair_untouched(scope)
    reserve = FINALIZE_RESERVE_FLOOR_SECONDS + 4.0 * FINALIZE_RESERVE_REPLAY_FACTOR
    assert record.reserve_seconds == pytest.approx(reserve)
    assert record.budget_seconds <= remaining - reserve
    assert all(r.time_limit_seconds <= record.budget_seconds for r in left.requests + right.requests)


# ---------------------------------------------------------------- AC 19

def _committed(model, digest=None):
    return CommittedSafeCounterexample(
        "p" * 64, SatCounterexampleEvidenceBinding("f" * 64, digest or model_digest(model), "q" * 64, (0, 1)),
    )


def _commit_event(occurrence, digest="p" * 64, sequence=3):
    return recorded(EventIntent(EventType.COUNTEREXAMPLE, DecisiveProofEventAuthority(digest)), sequence, occurrence)


def _committed_pair(model=WITNESS, *, digest=None, events=None, rows_model=None):
    projection, result = _sat_pair(SAT_REASON)
    occurrence = projection.result_occurrence_id
    other = dict(WITNESS, param_1_1=5, param_1_2=5)
    result.counterexample_raw = dict(model) if model is not None else None
    result.solver_results = SimpleNamespace(results=[
        SimpleNamespace(status=SolverStatus.SAT, model=dict(rows_model or other)),
    ])
    prefix = [_commit_event(occurrence)] if events is None else events(occurrence)
    context = PreSealContextDouble(projection, committed=_committed(model or WITNESS, digest), prefix=prefix)
    return projection, result, context


@pytest.mark.wall_clock
def test_a_committed_pair_replays_its_committed_counterexample_only():
    projection, result, context = _committed_pair()
    left, right = Fixed(_clean(13)), Fixed(_clean(14))
    with _PairScope() as scope:
        record = run_producer(context, result, subjects_factory=_factory(left, right), analyses=ANALYSES)
        _assert_pair_untouched(scope)
    assert record.activation is ProducerActivation.RUN
    assert record.committed.status is CommittedInputStatus.RETRIEVED
    # one candidate: the committed one (the other SAT row's witness is not replayed)
    assert len(left.requests) == 2 and dict(left.requests[0].entry_state.registers)["x0"] == 3
    artifact = record.artifact
    assert artifact.decisive
    assert artifact.evidence.core["difference"]["input"]["origin"] == "committed_counterexample"
    (source,) = artifact.inputs
    assert source["origin"] == "committed_counterexample"
    assert source["source"]["model_digest"] == model_digest(WITNESS)
    assert source["source"]["commit_proof_artifact_digest"] == "p" * 64
    assert source["source"]["commit_event_sequence"] == 3
    # the external-callee lane stays stopped; the conditional column comes from the evidence only
    diagnostics = _lane(result, projection, context, record, external_lane=False)
    assert diagnostics["external_lane"] == "not_run" and diagnostics["conditional_outcome"] == "NOT_EQ"


@pytest.mark.wall_clock
@pytest.mark.parametrize("variant, status", [
    ("no_commit_event", CommittedInputStatus.COMMIT_NOT_IN_STREAM),
    ("event_of_another_occurrence", CommittedInputStatus.COMMIT_NOT_IN_STREAM),
    ("event_of_another_commit", CommittedInputStatus.COMMIT_NOT_IN_STREAM),
    ("model_digest_differs", CommittedInputStatus.WITNESS_UNAVAILABLE),
    ("no_model_in_the_result", CommittedInputStatus.WITNESS_UNAVAILABLE),
])
def test_a_committed_counterexample_not_bound_to_its_record_runs_nothing(variant, status):
    kw = {
        "no_commit_event": dict(events=lambda occ: []),
        "event_of_another_occurrence": dict(events=lambda occ: [_commit_event("another-occurrence")]),
        "event_of_another_commit": dict(events=lambda occ: [_commit_event(occ, digest="z" * 64)]),
        "model_digest_differs": dict(digest="0" * 64),
        "no_model_in_the_result": dict(model=None),
    }[variant]
    projection, result, context = _committed_pair(**kw)
    left = Fixed(_clean(13))
    with _PairScope() as scope:
        record = run_producer(context, result, subjects_factory=_factory(left, Fixed(_clean(14))), analyses=ANALYSES)
        _assert_pair_untouched(scope)
    assert record.committed.status is status
    assert record.activation is ProducerActivation.NO_INPUT and record.artifact is None
    assert left.requests == [] and context.published == []
    assert record.to_json()["committed_input"]["status"] == status.value
    assert result.decision_receipt.outcome is Outcome.UNKNOWN


def test_an_inexact_commit_record_is_refused():
    assert committed_input(object(), None, (), "occ").status is CommittedInputStatus.COMMIT_RECORD_INVALID
    projection, result = _sat_pair(SAT_REASON)
    context = PreSealContextDouble(projection)
    context.session.domain_signal_state[SAFE_COUNTEREXAMPLE_COMMITTED_KEY] = "digest-only"
    with _PairScope():
        record = run_producer(context, result, subjects_factory=_factory(Fixed(_clean(13)), Fixed(_clean(14))),
                              analyses=ANALYSES)
    assert record.committed.status is CommittedInputStatus.COMMIT_RECORD_INVALID
    assert record.activation is ProducerActivation.NO_INPUT


def test_the_event_intent_names_the_record_or_its_absence():
    projection, result = _sat_pair(SAT_REASON)
    context = PreSealContextDouble(projection)
    with _PairScope():
        record = run_producer(context, result, subjects_factory=_factory(Fixed(_clean(13)), Fixed(_clean(13))),
                              analyses=ANALYSES)
    intent = concrete_event_intent(record.artifact)
    assert intent.authority_payload.outcome == "NO_EVIDENCE" and intent.authority_payload.evidence_record_digest is None
    assert concrete_record_in_stream(StreamDouble([recorded(intent, 1)]), record.artifact)
    assert not concrete_record_in_stream(StreamDouble([]), record.artifact)
    assert CLI_EXIT_CODE_BY_OUTCOME[Outcome.UNKNOWN] == CLI_EXIT_CODE_BY_OUTCOME[result.decision_receipt.outcome]


# ------------------------------------------------- AC 15 / 17: the production pair flow

def _pair_flow(*, concrete, subjects_factory=None, patch_admission=None, hook_error=False, emission_error=False,
               extra_patches=(), options=OPTIONS, pair_seconds=600.0):
    """One pair through ``check_from_binaries`` with the production connector: the stage
    plan leaves a SAT-safety blocker and a SAT witness (an unconditional UNKNOWN)."""
    from scripts.function_tracer_pcode.authority.decision.canonical_result import (
        build_canonical_result_finalization_bundle,
        validate_canonical_result_finalization_bundle,
    )
    from scripts.function_tracer_pcode.authority.event_contract import EventContractLedger
    from scripts.function_tracer_pcode.authority.lifecycle import production_boundary
    from scripts.function_tracer_pcode.authority.lifecycle.production_signals import emit_sat_safety_signal
    from scripts.function_tracer_pcode.authority.seal_work import SealWorkBudget
    from scripts.function_tracer_pcode.tests.unit.test_issue106_pair_limitation_propagation import (
        _new_checker,
    )
    from scripts.function_tracer_pcode.tests.unit.test_issue125_limitation_finalization import (
        _connector,
        _sat_blocker,
    )
    from conftest import MockProgram, create_mock_result

    analysis1, analysis2 = _analysis(), _analysis(0x2000)
    analysis1.function_name = "func1"
    analysis2.function_name = "func2"

    def analyze(self, name, timeout):
        return analysis1 if name == "func1" else analysis2

    def stage_plan(*_a, **_k):
        emit_sat_safety_signal(_sat_blocker(), producer_site_manifest_id="sat-safety-blocker-observed")
        result = create_mock_result(is_equivalent=None, solver_status=SolverStatus.UNKNOWN)
        from scripts.function_tracer_pcode.smt.interface import SolverResult
        from scripts.function_tracer_pcode.smt.parallel import ParallelResult

        result.solver_results = ParallelResult(results=[SolverResult("z3", SolverStatus.SAT, model=dict(WITNESS))])
        return result

    checker = _new_checker(_connector())
    if concrete:
        checker.concrete_replay = options
        checker.concrete_replay_subjects = subjects_factory or _factory(Fixed(_clean(13)), Fixed(_clean(14)))
    seen = {}
    original = production_boundary._concrete_pre_seal

    def spy(checker_, result_, holder):
        hook = original(checker_, result_, holder)
        if hook is None:
            return None

        def wrapped(context):
            seen["session_open"] = not context.session.closed
            seen["provisional"] = context.provisional()[0]
            hook(context)
        return wrapped

    stack = [
        patch("scripts.function_tracer_pcode.analysis.returns.analyzer.ReturnAnalyzer.analyze_function_by_name", analyze),
        patch.object(checker, "_run_stage_plan", side_effect=stage_plan),
        patch("scripts.function_tracer_pcode.checker.checker.TypeFixer"),
        patch.object(production_boundary, "_concrete_pre_seal", spy),
    ]
    if patch_admission is not None:
        stack.append(patch.object(EventContractLedger, "admits_records", patch_admission))
    if hook_error:
        # a failure inside R after its artifact (building its record event)
        stack.append(patch.object(producer_module, "concrete_event_intent", _raise(RuntimeError("intent"))))
    if emission_error:
        # the record's publication fails inside the session's transaction: nothing is appended
        from scripts.function_tracer_pcode.authority.lifecycle.stream import EventRecorder

        original_append = EventRecorder.append_many

        def append_many(self, intents, commit_callback=None):
            batch = tuple(intents)
            if any(i.event_type is EventType.CONCRETE_EVIDENCE_RECORDED for i in batch):
                raise RuntimeError("the record's publication failed")
            return original_append(self, batch, commit_callback)

        stack.append(patch.object(EventRecorder, "append_many", append_many))
    stack.extend(extra_patches)
    for item in stack:
        item.start()
    try:
        result = checker.check_from_binaries(
            program1=MockProgram(name="binary1.exe", architecture="x86:LE:64:default"),
            program2=MockProgram(name="binary2.exe", architecture="x86:LE:64:default"),
            function_name1="func1", function_name2="func2", decompile_timeout=60,
            analysis_deadline=DeadlinePolicy(pair_seconds),
        )
    finally:
        for item in reversed(stack):
            item.stop()
    payload = json.loads(json.dumps(result.to_dict(), default=str))
    evidence, session = result._canonical_finalization_context
    bundle = build_canonical_result_finalization_bundle(
        result_payload_preimage=result.to_dict(), evidence=evidence, session=session, work=SealWorkBudget.for_result(),
    )
    validate_canonical_result_finalization_bundle(
        bundle, result_payload_preimage=result.to_dict(), work=SealWorkBudget.for_result(),
    )
    events = evidence.pilot_result.sealed_event_stream.events
    return result, payload, events, seen, session


def _decision_surface(result, payload):
    projection = result._canonical_finalization_context[0].pilot_result.reduction.projection
    return {
        "final_outcome": result.final_outcome,
        "decision": result.decision_receipt.outcome,
        "exit_code": CLI_EXIT_CODE_BY_OUTCOME[result.decision_receipt.outcome],
        "error_message": result.error_message,
        "failure_status": getattr(result, "failure_status", None),
        "failures": (payload.get("diagnostics") or {}).get("failures"),
        "c_active_base": tuple((r.reason_id, r.decision_effect) for r in projection.c_active_base),
        "q_open_base": len(projection.q_open_base),
    }


def _records(events):
    return [e for e in events if e.header.event_type is EventType.CONCRETE_EVIDENCE_RECORDED]


@pytest.mark.wall_clock
def test_r_runs_inside_finish_before_the_decision_and_its_record_is_in_the_same_stream():
    baseline, base_payload, base_events, _, _ = _pair_flow(concrete=False)
    result, payload, events, seen, session = _pair_flow(concrete=True)
    # R ran inside finish, before the seal, on the provisional decision the pair then got
    assert seen["session_open"] is True and seen["provisional"] is Outcome.UNKNOWN
    (event,) = _records(events)
    producer = payload["diagnostics"]["concrete_producer"]
    assert producer["activation"] == "run" and producer["event"]["published"] is True
    assert event.authority_payload.artifact_digest == producer["artifact_digest"]
    assert event.header.result_occurrence_id == session.identity.result_occurrence_id
    # the decision, the exit code, the ledger's failures and the blockers are those without R
    assert _decision_surface(result, payload) == _decision_surface(baseline, base_payload)
    assert _records(base_events) == [] and "concrete_producer" not in base_payload["diagnostics"]
    # the conditional column comes from R's record (the SAT-safety blocker is discharged)
    assert result.conditional_outcome == "NOT_EQ" and baseline.conditional_outcome is None
    assert payload["conditional_concrete_evidence"]["record_digest"] == event.authority_payload.evidence_record_digest


@pytest.mark.wall_clock
@pytest.mark.parametrize("variant", [
    "record_intent_raises", "subjects_raise", "limitation", "admission_refused", "publication_raises",
])
def test_a_failing_r_leaves_the_production_decision_unchanged(variant):
    baseline, base_payload, _, _, _ = _pair_flow(concrete=False)
    kw = {
        "record_intent_raises": dict(hook_error=True),
        "publication_raises": dict(emission_error=True),
        "subjects_raise": dict(subjects_factory=_raise(RuntimeError("bug in R"))),
        "limitation": dict(subjects_factory=_raise(
            AnalysisLimitation(BUDGET_REASON, "limit", site="r_site", target_key=("r",)))),
        "admission_refused": dict(patch_admission=lambda self, intents: False),
    }[variant]
    result, payload, events, _, session = _pair_flow(concrete=True, **kw)
    assert _decision_surface(result, payload) == _decision_surface(baseline, base_payload)
    assert _records(events) == [] and result.conditional_outcome is None
    assert session.domain_signal_error_kinds == []
    producer = payload["diagnostics"]["concrete_producer"]
    if variant == "admission_refused":
        assert producer["event"]["failure"] == "event_contract_not_admitted"
    if variant == "publication_raises":
        # the artifact stays R's record; its publication failed atomically (no event, no producer error)
        assert producer["artifact_digest"] is not None and producer["event"]["published"] is False
        assert producer["event"]["failure"].startswith("emission_failed")
    if variant in ("record_intent_raises", "subjects_raise"):
        assert producer["stop"] == "failed" and producer["artifact_digest"] is None


def _rebinding_patches(variant):
    from scripts.function_tracer_pcode.authority.lifecycle.pilot import ProductionDualWritePilotSession
    from scripts.function_tracer_pcode.authority.lifecycle.stream import EventRecorder

    if variant == "rebinding_refused":
        # the solver evidence could not move onto the stream with the record (any reason of the rule)
        return [patch.object(ProductionDualWritePilotSession, "execution_evidence_rebinding_refusal",
                             lambda self, *a: "record events changed the lifecycle projection (q_open_base_digest)")]
    # the candidate stream cannot even be built or replayed
    return [patch.object(EventRecorder, "continue_from_prefix", classmethod(_raise(RuntimeError("candidate"))))]


def _spin_past_rs_deadline(*_a, **_k):
    inner = active_deadline()
    end = time.monotonic() + 1.0
    while time.monotonic() < end and inner.remaining_seconds() > 0:
        pass
    checkpoint("inside_r")   # past R's own budget: R's deadline trips, never the pair's
    raise AssertionError("unreachable")


@pytest.mark.wall_clock
@pytest.mark.parametrize("variant", ["rs_deadline", "no_budget", "reserve_takes_the_budget"])
def test_rs_deadline_and_reserve_leave_the_production_decision_unchanged(variant):
    """The deadline paths on the production path: R's own deadline trips inside R, the pair's
    deadline leaves no more than the reserve's floor, the reserve leaves no budget."""
    baseline, base_payload, _, _, _ = _pair_flow(concrete=False, pair_seconds={
        "rs_deadline": 600.0, "no_budget": 20.0, "reserve_takes_the_budget": 35.0}[variant])
    kw = {
        "rs_deadline": dict(subjects_factory=_spin_past_rs_deadline,
                            options=SimpleNamespace(budget_seconds=0.05, step_limit=1000)),
        "no_budget": dict(pair_seconds=20.0),
        "reserve_takes_the_budget": dict(pair_seconds=35.0, extra_patches=[
            patch.object(producer_module, "finalize_reserve_seconds", lambda _measured: 1e9)]),   # the reserve takes it all
    }[variant]
    result, payload, events, _, session = _pair_flow(concrete=True, **kw)
    assert _decision_surface(result, payload) == _decision_surface(baseline, base_payload)
    assert result.conditional_outcome is None and session.domain_signal_error_kinds == []
    producer = payload["diagnostics"]["concrete_producer"]
    if variant == "rs_deadline":
        assert producer["stop"] == "stopped_by_limitation" and _records(events) == []
    elif variant == "no_budget":
        assert producer["activation"] == "no_budget" and _records(events) == []
    else:
        assert producer["stop"] == "budget_exhausted" and producer["event"]["published"] is True
        (event,) = _records(events)
        assert event.authority_payload.outcome == "NO_EVIDENCE"


@pytest.mark.wall_clock
@pytest.mark.parametrize("variant", ["rebinding_refused", "candidate_fails"])
def test_a_record_the_solver_evidence_cannot_follow_is_never_published(variant):
    """The rebinding rule is checked on the candidate stream before R's record is published:
    a refusal (or a failure of the check) is R's record, and the seal, the rebinding and the
    decision never fail because of R (the containment of E3 holds after the publication too)."""
    baseline, base_payload, _, _, _ = _pair_flow(concrete=False)
    result, payload, events, _, session = _pair_flow(concrete=True, extra_patches=_rebinding_patches(variant))
    assert _decision_surface(result, payload) == _decision_surface(baseline, base_payload)
    assert _records(events) == [] and result.conditional_outcome is None
    assert session.domain_signal_error_kinds == []
    producer = payload["diagnostics"]["concrete_producer"]
    assert producer["artifact_digest"] is not None and producer["event"]["published"] is False
    expected = "rebinding_refused:record events changed" if variant == "rebinding_refused" else "emission_failed:RuntimeError"
    assert producer["event"]["failure"].startswith(expected)


@pytest.mark.wall_clock
def test_finish_reuses_the_replay_the_publication_checked():
    from scripts.function_tracer_pcode.authority.lifecycle import pilot as pilot_module

    seen = {}
    original = pilot_module.PreSealContext.emit_records

    def emit_records(self, intents):
        published = original(self, intents)
        seen["checked"] = self.final_reduction
        return published

    result, _payload, events, _, _ = _pair_flow(
        concrete=True, extra_patches=[patch.object(pilot_module.PreSealContext, "emit_records", emit_records)])
    (event,) = _records(events)
    evidence = result._canonical_finalization_context[0]
    # the decision is made on the replay checked before the publication (no further replay)
    assert evidence.pilot_result.reduction is seen["checked"]
    assert seen["checked"].snapshot.event_stream_authority_digest == event.authority_digest


# ------------------------------------------- Scope 9: argument vectors with their origin

def test_the_producer_takes_argument_vectors_whatever_supplies_them():
    from scripts.function_tracer_pcode.concrete.input_candidate import (
        ArgumentVectorCandidate,
        FormulaAssignmentCandidate,
        InputOrigin,
    )
    from scripts.function_tracer_pcode.proof.concrete_counterexample import produce_concrete_evidence

    def produce(candidates):
        return produce_concrete_evidence(candidates, _subjects(Fixed(_clean(13)), Fixed(_clean(14))),
                                         budget_seconds=30.0, step_limit=1000, result_occurrence_id="occ")

    smt = produce([FormulaAssignmentCandidate(InputOrigin.SMT_WITNESS, WITNESS)])
    vector = produce([ArgumentVectorCandidate(InputOrigin.EVALUATION_HARNESS, (3,), source={"set": "t"})])
    assert smt.decisive and vector.decisive
    # the same input: the same requests and results; only the origin and its identity differ
    a, b = smt.evidence.core["difference"], vector.evidence.core["difference"]
    assert a["requests"] == b["requests"] and a["results"] == b["results"] and a["input"]["values"] == [3]
    assert (a["input"]["origin"], b["input"]["origin"]) == ("smt_witness", "evaluation_harness")
    assert vector.inputs[0]["source"] == {"set": "t"}
    # an argument vector of another arity names no input of the pair
    refused = produce([ArgumentVectorCandidate(InputOrigin.EVALUATION_HARNESS, (3, 4))])
    assert refused.replays[0]["status"] == "INPUT_REFUSED" and refused.replays[0]["origin"] == "evaluation_harness"
    with pytest.raises(TypeError):
        produce([WITNESS])   # a bare assignment is not an input candidate
    with pytest.raises(TypeError):
        ArgumentVectorCandidate(InputOrigin.EVALUATION_HARNESS, (-1,))


def test_the_production_stage_supplies_smt_and_committed_inputs_only():
    names = {"EVALUATION_HARNESS", "ArgumentVectorCandidate"}
    users = set()
    for relative, tree in _production_modules():
        for node in ast.walk(tree):
            name = node.attr if isinstance(node, ast.Attribute) else node.id if isinstance(node, ast.Name) else None
            if name in names:
                users.add(relative)
    # only the module that defines them (and the replay that accepts every kind)
    assert users <= {"concrete/input_candidate.py"}


# --- R's record after the solver evidence (runner regression at 21552009: 22 pairs ERROR) ---------------
#
# The domains seal their solver execution evidence at the terminal timeout selection, with the lifecycle
# projection of that stream as the *final* one; R's record extends the stream.  ``finish`` now rebinds the
# evidence to the replay of the sealed stream, only for record events and an unchanged decision.


def _record_intent(digest="a" * 64):
    from scripts.function_tracer_pcode.authority.lifecycle.stream import ConcreteEvidenceEventAuthority

    return EventIntent(EventType.CONCRETE_EVIDENCE_RECORDED, ConcreteEvidenceEventAuthority(
        producer_version=producer_module.CONCRETE_PRODUCER_VERSION, outcome="NO_EVIDENCE",
        artifact_digest=digest, evidence_record_digest=None,
    ))


def _finish_call_effect_session(pre_seal=None):
    from scripts.function_tracer_pcode.tests.unit.test_call_effect_obligations import v2_call_stage_chain_session

    connector, session = v2_call_stage_chain_session()
    legacy = SimpleNamespace(error_message=None, is_equivalent=None, failure_status=None, failure_message=None,
                             is_timeout=lambda: False)
    evidence = connector.finish(session, legacy, case_id="issue336-solver-evidence", pre_seal=pre_seal)
    return evidence, session


def test_a_record_after_the_solver_evidence_rebinds_it_to_the_final_stream():
    pytest.importorskip("z3")
    without, _ = _finish_call_effect_session()
    seen = {}

    def pre_seal(context):
        seen["sealed_on"] = context.session.execution_authority_evidence_bundles[0][1]
        seen["provisional"] = context.provisional()
        assert context.emit_records((_record_intent(),)) is True

    evidence, session = _finish_call_effect_session(pre_seal)
    evidence.validate()
    evidence.to_dict()
    (registry, bundle), = evidence.execution_authority_evidence_bundles
    final = evidence.pilot_result.reduction.projection
    before = seen["sealed_on"]
    # sealed on the selection stream, rebound to the sealed stream: same history, final projection
    assert before.final_lifecycle_projection_digest == seen["provisional"][1].lifecycle_projection_digest
    assert bundle.final_lifecycle_projection_digest == final.lifecycle_projection_digest != (
        before.final_lifecycle_projection_digest)
    assert bundle.census is before.census and bundle.terminal_selection is before.terminal_selection
    assert bundle.observed_stream_receipt_digests == before.observed_stream_receipt_digests
    assert evidence.pilot_result.execution_authority_evidence_digests[0] == bundle.evidence_digest
    # no stale copy in the domain state
    assert all(value is not before for value in session.domain_signal_state.values())
    assert all(item is not before for value in session.domain_signal_state.values() if isinstance(value, dict)
               for item in value.values())
    # the record is in the stream, the decision and its rows are those without R
    assert len(_records(evidence.pilot_result.sealed_event_stream.events)) == 1
    other = without.pilot_result
    assert evidence.pilot_result.candidate.decision_receipt.outcome is other.candidate.decision_receipt.outcome
    # (row digests carry each session's own occurrence ids: compare the rows' meaning)
    def rows(projection):
        return (sorted((r.reason_id, r.decision_effect) for r in projection.c_active_base),
                sorted(r.proof_kind for r in projection.q_open_base))

    assert rows(final) == rows(other.reduction.projection)
    # within the session, rebinding required the decision rows of the selection stream unchanged
    for name in ("c_active_base_digest", "q_open_base_digest", "blocker_eligibility_base_digest",
                 "satisfaction_projection_digest"):
        assert getattr(final, name) == getattr(seen["provisional"][1], name)


def test_without_a_record_the_solver_evidence_is_not_rebound():
    pytest.importorskip("z3")
    seen = {}

    def pre_seal(context):
        seen["sealed_on"] = context.session.execution_authority_evidence_bundles[0][1]

    evidence, _ = _finish_call_effect_session(pre_seal)
    assert evidence.execution_authority_evidence_bundles[0][1] is seen["sealed_on"]


def test_the_rebinding_refuses_anything_but_records_on_an_unchanged_decision():
    pytest.importorskip("z3")
    from dataclasses import replace

    from scripts.function_tracer_pcode.authority.lifecycle.pilot import run_dual_write_pilot

    captured = {}

    def pre_seal(context):
        captured["selection"] = context._prefix_stream
        captured["projection"] = context.provisional()[1]
        assert context.emit_records((_record_intent(),)) is True

    evidence, session = _finish_call_effect_session(pre_seal)
    stream = evidence.pilot_result.sealed_event_stream
    reduction = evidence.pilot_result.reduction
    selection, projection = captured["selection"], captured["projection"]
    session.execution_authority_evidence_bundles[:] = [
        (registry, bundle.rebound_to_final_projection(registry, projection.lifecycle_projection_digest))
        for registry, bundle in session.execution_authority_evidence_bundles
    ]
    # a decision row that differs
    with pytest.raises(ValueError, match="changed the lifecycle projection"):
        session.rebind_execution_evidence(
            selection, replace(projection, q_open_base_digest="0" * 64), stream, reduction)
    # an event other than a record after the selection stream (a shorter "selection" prefix)
    from scripts.function_tracer_pcode.authority.lifecycle.stream import SealedEventStream

    events = tuple(sorted(selection.events, key=lambda e: e.header.sequence_number))
    shorter = SealedEventStream(replace(selection.envelope, authority_chain_digest=events[-2].authority_digest),
                                events[:-1])
    with pytest.raises(ValueError, match="only record events"):
        session.rebind_execution_evidence(shorter, projection, stream, reduction)
    # a reduction of another stream
    with pytest.raises(ValueError, match="not the replay of the sealed stream"):
        session.rebind_execution_evidence(selection, projection, selection, reduction)
    with pytest.raises(ValueError, match="not the replay of this stream"):
        run_dual_write_pilot(legacy_outcome=Outcome.UNKNOWN, reducer=session.reducer, stream=selection,
                             reduction=reduction)
    # evidence sealed on another projection is never moved
    session.execution_authority_evidence_bundles[:] = [
        (registry, bundle.rebound_to_final_projection(registry, "f" * 64))
        for registry, bundle in session.execution_authority_evidence_bundles
    ]
    with pytest.raises(ValueError, match="not sealed on the terminal selection stream"):
        session.rebind_execution_evidence(selection, projection, stream, reduction)


@pytest.mark.parametrize("remaining, expected, consulted", [
    (5.0, ProducerActivation.NO_BUDGET, False),
    (producer_module.FINALIZE_RESERVE_FLOOR_SECONDS, ProducerActivation.NO_BUDGET, False),
    (producer_module.FINALIZE_RESERVE_FLOOR_SECONDS + 1.0, ProducerActivation.RUN, True),
    (None, ProducerActivation.RUN, True),
])
def test_a_spent_deadline_stops_r_before_the_provisional_replay(remaining, expected, consulted):
    calls = []

    def provisional():
        calls.append(1)
        return Outcome.UNKNOWN

    assert producer_activation(pair_terminal=False, analysis_deadline=True, has_input=True,
                               provisional_outcome=provisional, remaining_seconds=remaining) is expected
    assert bool(calls) is consulted
