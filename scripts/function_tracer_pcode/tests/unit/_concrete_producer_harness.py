# -*- coding: utf-8 -*-
"""Test harness of the concrete evidence producer R before the decision (Issue #336, E3 stage 2).

``PreSealContextDouble`` stands for ``authority.lifecycle.pilot.PreSealContext``
in unit tests that do not build a production session: it answers the
provisional decision, the stream prefix and the committed record, and keeps
the record events R publishes in a sealed-stream double.  ``producer_then_lane``
runs R through ``run_concrete_producer`` and then the production conditional
lane with R's record, the way the production boundary does.
"""

from __future__ import annotations

from types import SimpleNamespace
from typing import Any, Optional, Sequence

from scripts.function_tracer_pcode.authority.contracts import Outcome
from scripts.function_tracer_pcode.authority.lifecycle.production_signals import (
    SAFE_COUNTEREXAMPLE_COMMITTED_KEY,
)


class StreamDouble:
    """The sealed stream as the conditional lane reads it (``events`` with headers)."""

    def __init__(self, events: Sequence[Any] = ()) -> None:
        self.events = tuple(events)


def recorded(intent: Any, sequence: int, occurrence: str = "occurrence") -> Any:
    header = SimpleNamespace(event_type=intent.event_type, sequence_number=sequence, result_occurrence_id=occurrence)
    return SimpleNamespace(header=header, authority_payload=intent.authority_payload)


class PreSealContextDouble:
    def __init__(
        self, projection: Any, outcome: Outcome = Outcome.UNKNOWN, *, committed: Any = None,
        prefix: Sequence[Any] = (), admits: bool = True, emit_error: Optional[BaseException] = None,
        occurrence: Optional[str] = None,
    ) -> None:
        self.projection = projection
        self.outcome = outcome
        self._prefix = tuple(prefix)
        self._admits = admits
        self._emit_error = emit_error
        self.result_occurrence_id = occurrence or getattr(projection, "result_occurrence_id", "occurrence")
        state = {} if committed is None else {SAFE_COUNTEREXAMPLE_COMMITTED_KEY: committed}
        self.session = SimpleNamespace(domain_signal_state=state)
        self.provisional_calls = 0
        self.emitted = ()
        self.emission_failure = None
        self.published: list = []

    def provisional(self):
        self.provisional_calls += 1
        return self.outcome, self.projection

    def prefix_events(self):
        return self._prefix

    def emit_records(self, intents):
        if not self._admits:
            self.emission_failure = "event_contract_not_admitted"
            return False
        if self._emit_error is not None:
            self.emission_failure = f"emission_failed:{type(self._emit_error).__name__}"
            return False
        start = len(self._prefix) + 1
        self.published = [recorded(intent, start + i, self.result_occurrence_id) for i, intent in enumerate(intents)]
        self.emitted = tuple(event.header.sequence_number for event in self.published)
        return True

    def sealed_stream(self) -> StreamDouble:
        return StreamDouble((*self._prefix, *self.published))


def run_producer(context, result, *, subjects_factory, analyses, options=None, pair_terminal=False,
                 observation_inputs=None, clock=None):
    from scripts.function_tracer_pcode.authority.decision.concrete_producer import run_concrete_producer
    from scripts.function_tracer_pcode.authority.decision.conditional_lane import return_width_parity_inputs

    kwargs = {} if clock is None else {"clock": clock}
    return run_concrete_producer(
        context, result=result,
        options=options or SimpleNamespace(budget_seconds=30.0, step_limit=1000),
        subjects_factory=subjects_factory, analyses=analyses, pair_terminal=pair_terminal,
        observation_inputs=observation_inputs or return_width_parity_inputs, **kwargs,
    )


def producer_then_lane(result, projection, *, subjects_factory, analyses, lane, options=None,
                       context: Optional[PreSealContextDouble] = None, external_lane: bool = True, **lane_kwargs):
    """R (in the context) and then the conditional lane with R's record; ``(lane diagnostics, record)``."""
    context = context or PreSealContextDouble(projection)
    record = run_producer(context, result, subjects_factory=subjects_factory, analyses=analyses, options=options)
    diagnostics = lane(
        result, projection=projection, analyses=analyses, concrete_record=record,
        sealed_stream=context.sealed_stream(), external_lane=external_lane, **lane_kwargs,
    )
    return diagnostics, record
