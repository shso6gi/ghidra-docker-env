# -*- coding: utf-8 -*-
"""Deciding what two concrete runs on corresponding inputs establish.

``compare_runs`` returns either a ``ConcreteDifference`` -- both calls
completed without a hazard, both were examined by the floating-point, the
integer-UB and the address-provenance monitors and by the input-validity
rules (#331), neither read writable program data it had not written, and the
observed return values differ -- or a
``ConcreteNoEvidence`` with the reason nothing was established.

Writable program data (``.data``, ``.bss``, the GOT) holds the program's
state when the function is called: the executor knows only its value at
program start, which a call in a running program need not see, and two
binaries do not share it.  A run that read such data is no evidence (#18);
reads of data the run itself wrote first, and of read-only data (constants
of the function), are not such reads.

Neither is a final outcome of a pair.  ``ConcreteNoEvidence`` in particular is
internal: its reasons become registered UNKNOWN reasons where a proof consumes
them, and "the runs did not differ" is never evidence of equivalence.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Tuple, Union

from scripts.function_tracer_pcode.concrete.executor import (
    ExecutionResult,
    HazardKind,
    Termination,
)
from scripts.function_tracer_pcode.concrete.observation import (
    ObservationRefusal,
    ObservationRelation,
    ReturnObservationPlan,
    compare_return_values,
)


class NoEvidenceReason(str, Enum):
    RUN_DID_NOT_RETURN = "RUN_DID_NOT_RETURN"
    RUN_HAS_HAZARD = "RUN_HAS_HAZARD"
    FP_OPERATIONS_NOT_TRACKED = "FP_OPERATIONS_NOT_TRACKED"
    INTEGER_UB_NOT_TRACKED = "INTEGER_UB_NOT_TRACKED"
    ADDRESS_PROVENANCE_NOT_TRACKED = "ADDRESS_PROVENANCE_NOT_TRACKED"
    UB_RULES_NOT_TRACKED = "UB_RULES_NOT_TRACKED"
    WRITABLE_IMAGE_READ = "WRITABLE_IMAGE_READ"
    OBSERVATION_MISSING = "OBSERVATION_MISSING"
    OBSERVATION_REFUSED = "OBSERVATION_REFUSED"
    NO_DIFFERENCE_OBSERVED = "NO_DIFFERENCE_OBSERVED"


@dataclass(frozen=True)
class ConcreteDifference:
    """Both calls returned cleanly and the return values differ."""

    plan: ReturnObservationPlan
    # Full values of the two return registers at return.
    observed_values: Tuple[int, int]


@dataclass(frozen=True)
class ConcreteNoEvidence:
    reason: NoEvidenceReason
    # Which side (0 / 1) the reason comes from, when it is one-sided.
    side: Union[int, None] = None
    termination: Union[Termination, None] = None
    hazard_kinds: Tuple[HazardKind, ...] = ()
    observation_refusal: Union[ObservationRefusal, None] = None


def compare_runs(
    plan: ReturnObservationPlan, left: ExecutionResult, right: ExecutionResult
) -> Union[ConcreteDifference, ConcreteNoEvidence]:
    runs = (left, right)
    for side, run in enumerate(runs):
        if run.termination is not Termination.RETURNED:
            return ConcreteNoEvidence(
                NoEvidenceReason.RUN_DID_NOT_RETURN, side=side, termination=run.termination
            )
    for side, run in enumerate(runs):
        if run.hazards:
            return ConcreteNoEvidence(
                NoEvidenceReason.RUN_HAS_HAZARD, side=side, hazard_kinds=run.hazard_kinds()
            )
    for side, run in enumerate(runs):
        if not run.fp_operations_tracked:
            return ConcreteNoEvidence(NoEvidenceReason.FP_OPERATIONS_NOT_TRACKED, side=side)
    for side, run in enumerate(runs):
        if not run.integer_ub_operations_tracked:
            return ConcreteNoEvidence(NoEvidenceReason.INTEGER_UB_NOT_TRACKED, side=side)
    for side, run in enumerate(runs):
        if not run.address_provenance_tracked:
            return ConcreteNoEvidence(NoEvidenceReason.ADDRESS_PROVENANCE_NOT_TRACKED, side=side)
    for side, run in enumerate(runs):
        if not run.ub_rules_tracked:
            # the input-validity rules (#331) did not run on every operation
            return ConcreteNoEvidence(NoEvidenceReason.UB_RULES_NOT_TRACKED, side=side)
    for side, run in enumerate(runs):
        if run.writable_image_reads:
            return ConcreteNoEvidence(NoEvidenceReason.WRITABLE_IMAGE_READ, side=side)
    values = []
    for side, (run, location) in enumerate(zip(runs, plan.locations)):
        value = run.observed(location.register)
        if value is None:
            return ConcreteNoEvidence(NoEvidenceReason.OBSERVATION_MISSING, side=side)
        values.append(value)
    relation = compare_return_values(plan, values[0], values[1])
    if isinstance(relation, ObservationRefusal):
        return ConcreteNoEvidence(
            NoEvidenceReason.OBSERVATION_REFUSED, observation_refusal=relation
        )
    if relation is ObservationRelation.DIFFERENT:
        return ConcreteDifference(plan, (values[0].value, values[1].value))
    return ConcreteNoEvidence(NoEvidenceReason.NO_DIFFERENCE_OBSERVED)
