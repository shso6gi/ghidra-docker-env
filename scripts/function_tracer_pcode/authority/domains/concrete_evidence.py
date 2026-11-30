# -*- coding: utf-8 -*-
"""The concrete evidence domain: may a concrete difference back a conditional NOT_EQ? (Issue #336, E3)

The proof layer produces a concrete difference as a self-contained record
(``proof.concrete_evidence.ConcreteDisequivalenceEvidence``) inside its artifact
(``proof.concrete_counterexample.ConcreteCounterexampleArtifact``).  Whether that
record may back a conditional NOT_EQ is decided here, from the record alone,
by one function (``check_concrete_issuance``); the conditional lane reads only
its answer.  The producer never decides it.

The issuance conditions (plan v2.3 §2.2, and the per-run conditions of plan v2
§4.2 that #336 adds as condition 5).  A record must satisfy all of them:

1. ``RUNS_CLEAN`` -- both confirmed runs returned, carry no hazard, were tracked
   by every monitor (FP, integer UB, address provenance, the input-validity
   rules), read no writable program data, and no monitor row of either run is
   in a refusing state (``DETECTED`` / ``SUSPECTED`` / ``UNVERIFIABLE_REFUSED``).
2. ``OBSERVATION_CLASSIFIED`` -- every element O1..O4 of both sides is in one
   of ``VERIFIED`` / ``ASSUMED`` / ``CONFLICT`` / ``NOT_APPLICABLE``, none is in
   ``CONFLICT``, and a side with an ``ASSUMED`` element carries its
   ``CONCRETE_RETURN_OBSERVATION`` premise.
3. ``INPUT_VALIDITY_RECORDED`` -- the record names its validity level (V0 or
   V1; V2 is not assigned by any production means yet) with condition A / B,
   and, below V2, carries the residual premise ``INPUT_SOURCE_VALIDITY`` with
   the same level.
4. ``PREMISES_REGISTERED`` -- every premise is of a registered concrete kind
   (``proof.assumptions.CONCRETE_PREMISE_PAYLOAD_KEYS``) with exactly its keys:
   no free-text assumption.
5. ``DETERMINISTIC_AND_BOUND`` -- the confirmed request re-ran to the same
   results, the record's digests verify, it is bound to this pair occurrence,
   the ABI model was checked against both programs, both requests observe the
   compared register, and the record fits its result column
   (``CONCRETE_EVIDENCE_MAX_BYTES``).

A record that fails any condition backs no conditional verdict; the failed
condition ids are recorded (``ConcreteIssuance.failed``).  Nothing here can make
a conditional NOT_EQ appear: the lane may only *drop* a concrete artifact it
would otherwise have used.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from enum import Enum
from typing import Any, Mapping, Optional, Tuple

CONCRETE_ISSUANCE_VERSION = "concrete-issuance-v1"


class IssuanceCondition(str, Enum):
    """The issuance conditions, as the closed vocabulary of a failed check."""

    RUNS_CLEAN = "RUNS_CLEAN"
    OBSERVATION_CLASSIFIED = "OBSERVATION_CLASSIFIED"
    INPUT_VALIDITY_RECORDED = "INPUT_VALIDITY_RECORDED"
    PREMISES_REGISTERED = "PREMISES_REGISTERED"
    DETERMINISTIC_AND_BOUND = "DETERMINISTIC_AND_BOUND"
    #: the artifact is not decisive or carries no record (nothing to issue from)
    NO_DECISIVE_RECORD = "NO_DECISIVE_RECORD"


_ELEMENT_STATES = frozenset({"VERIFIED", "ASSUMED", "CONFLICT", "NOT_APPLICABLE"})
_REFUSING_MONITOR_STATES = frozenset({"DETECTED", "SUSPECTED", "UNVERIFIABLE_REFUSED"})
_TRACKED_FLAGS = (
    "fp_operations_tracked", "integer_ub_operations_tracked", "address_provenance_tracked", "ub_rules_tracked",
)
_ISSUABLE_LEVELS = frozenset({"V0", "V1"})


@dataclass(frozen=True)
class ConcreteIssuance:
    """The answer for one concrete artifact (plain data)."""

    issuable: bool
    failed: Tuple[IssuanceCondition, ...]
    record_digest: Optional[str]
    level: Optional[str]

    def to_json(self) -> Mapping[str, Any]:
        return {
            "version": CONCRETE_ISSUANCE_VERSION,
            "issuable": self.issuable,
            "failed": [condition.value for condition in self.failed],
            "record_digest": self.record_digest,
            "input_validity_level": self.level,
        }


def _runs_clean(core: Mapping[str, Any]) -> bool:
    results = (core.get("difference") or {}).get("results")
    if not isinstance(results, list) or len(results) != 2:
        return False
    for result in results:
        if not isinstance(result, Mapping) or result.get("termination") != "RETURNED":
            return False
        if result.get("hazards") or result.get("writable_image_reads"):
            return False
        if any(result.get(flag) is not True for flag in _TRACKED_FLAGS):
            return False
        monitor = result.get("ub_monitor")
        states = monitor.get("states") if isinstance(monitor, Mapping) else None
        if not isinstance(states, Mapping) or monitor.get("tracked") is not True:
            return False
        if any(state in _REFUSING_MONITOR_STATES for state in states.values()):
            return False
    return True


def _premises(core: Mapping[str, Any]) -> Tuple[Mapping[str, Any], ...]:
    premises = core.get("premises")
    return tuple(p for p in premises if isinstance(p, Mapping)) if isinstance(premises, list) else ()


def _observation_classified(core: Mapping[str, Any]) -> bool:
    observation = core.get("observation")
    if not isinstance(observation, Mapping) or observation.get("conflict") is not False:
        return False
    sides = observation.get("sides")
    if not isinstance(sides, list) or len(sides) != 2:
        return False
    observed_subjects = {
        p.get("subject") for p in _premises(core) if p.get("kind") == "CONCRETE_RETURN_OBSERVATION"
    }
    for index, side in enumerate(sides):
        elements = side.get("elements") if isinstance(side, Mapping) else None
        if not isinstance(elements, list) or not elements:
            return False
        states = [element.get("state") if isinstance(element, Mapping) else None for element in elements]
        if any(state not in _ELEMENT_STATES for state in states) or "CONFLICT" in states:
            return False
        if "ASSUMED" in states and f"function{index + 1}" not in observed_subjects:
            return False
    return True


def _input_validity_recorded(core: Mapping[str, Any]) -> bool:
    validity = core.get("input_validity")
    if not isinstance(validity, Mapping):
        return False
    level = validity.get("level")
    if level not in _ISSUABLE_LEVELS:
        return False
    if not isinstance(validity.get("condition_a"), bool) or not isinstance(validity.get("condition_b"), bool):
        return False
    if (level == "V1") != (validity.get("condition_a") is True):
        return False
    residual = [p for p in _premises(core) if p.get("kind") == "INPUT_SOURCE_VALIDITY"]
    if len(residual) != 1:
        return False
    payload = residual[0].get("payload")
    return isinstance(payload, Mapping) and payload.get("level") == level


def _premises_registered(core: Mapping[str, Any]) -> bool:
    from scripts.function_tracer_pcode.proof.assumptions import (
        CONCRETE_PREMISE_PAYLOAD_KEYS,
        AssumptionKind,
    )

    premises = _premises(core)
    if not premises or len(premises) != len(core.get("premises") or ()):
        return False
    for premise in premises:
        try:
            kind = AssumptionKind(premise.get("kind"))
        except ValueError:
            return False
        keys = CONCRETE_PREMISE_PAYLOAD_KEYS.get(kind)
        payload = premise.get("payload")
        if keys is None or not isinstance(payload, Mapping) or set(payload) != keys:
            return False
        if not isinstance(premise.get("subject"), str) or not premise.get("subject"):
            return False
    return True


def _deterministic_and_bound(evidence: Any, result_occurrence_id: Optional[str]) -> bool:
    from scripts.function_tracer_pcode.proof.concrete_evidence import (
        CONCRETE_EVIDENCE_MAX_BYTES,
        encoded_size,
    )

    try:
        evidence.validate()
    except (TypeError, ValueError, KeyError):
        return False
    core = evidence.core
    if (core.get("determinism") or {}).get("matched") is not True:
        return False
    if result_occurrence_id is None or evidence.result_occurrence_id != result_occurrence_id:
        return False
    sides = core.get("sides")
    if not isinstance(sides, list) or len(sides) != 2:
        return False
    if any(not isinstance(side, Mapping) or side.get("abi_conformance") != "checked" for side in sides):
        return False
    difference = core.get("difference") or {}
    requests = difference.get("requests")
    results = difference.get("results")
    if not isinstance(requests, list) or len(requests) != 2 or not isinstance(results, list):
        return False
    for request, result in zip(requests, results):
        observed = {entry[0] for entry in (result or {}).get("observed_registers") or () if entry}
        wanted = set((request or {}).get("observe_registers") or ())
        if not wanted or not wanted <= observed:
            return False
    return encoded_size(evidence.to_json()) <= CONCRETE_EVIDENCE_MAX_BYTES


def check_concrete_issuance(artifact: Any, *, result_occurrence_id: Optional[str]) -> ConcreteIssuance:
    """Whether a concrete artifact's record may back a conditional NOT_EQ of the
    pair occurrence ``result_occurrence_id`` (the one function that decides it)."""
    evidence = getattr(artifact, "evidence", None)
    if artifact is None or not getattr(artifact, "decisive", False) or evidence is None:
        return ConcreteIssuance(False, (IssuanceCondition.NO_DECISIVE_RECORD,), None, None)
    core = evidence.core if isinstance(getattr(evidence, "core", None), Mapping) else {}
    failed = []
    checks = (
        (IssuanceCondition.RUNS_CLEAN, lambda: _runs_clean(core)),
        (IssuanceCondition.OBSERVATION_CLASSIFIED, lambda: _observation_classified(core)),
        (IssuanceCondition.INPUT_VALIDITY_RECORDED, lambda: _input_validity_recorded(core)),
        (IssuanceCondition.PREMISES_REGISTERED, lambda: _premises_registered(core)),
        (IssuanceCondition.DETERMINISTIC_AND_BOUND, lambda: _deterministic_and_bound(evidence, result_occurrence_id)),
    )
    for condition, check in checks:
        try:
            ok = bool(check())
        except (AttributeError, KeyError, TypeError, ValueError, IndexError):
            ok = False
        if not ok:
            failed.append(condition)
    level = (core.get("input_validity") or {}).get("level") if isinstance(core.get("input_validity"), Mapping) else None
    return ConcreteIssuance(not failed, tuple(failed), getattr(evidence, "record_digest", None), level)


def concrete_evidence_column_max_bytes() -> int:
    """The byte bound of the result column that carries an issued record (#110):
    no record above it is ever issued (condition 5)."""
    from scripts.function_tracer_pcode.proof.concrete_evidence import CONCRETE_EVIDENCE_MAX_BYTES

    return CONCRETE_EVIDENCE_MAX_BYTES


_COLUMN_FACTORY_TOKEN = object()


@dataclass(frozen=True, init=False)
class ConcreteEvidenceColumn:
    """The concrete evidence record of an issued conditional column, as the
    authority keeps it for the result (Issue #336): the record's canonical JSON,
    its digest and its pair occurrence, checked once when the column is installed."""

    encoded: str
    record_digest: str
    result_occurrence_id: str

    def __init__(self, *, _token: object = None, **fields: Any) -> None:
        if _token is not _COLUMN_FACTORY_TOKEN:
            raise ValueError("a concrete evidence column is built by ConcreteEvidenceColumn.from_record")
        for name in ("encoded", "record_digest", "result_occurrence_id"):
            object.__setattr__(self, name, fields[name])

    @classmethod
    def from_record(cls, record: Any, *, result_occurrence_id: str) -> "ConcreteEvidenceColumn":
        from scripts.function_tracer_pcode.proof.concrete_evidence import (
            CONCRETE_EVIDENCE_MAX_BYTES,
            ConcreteDisequivalenceEvidence,
            encoded_size,
            verify_evidence_record,
        )

        if type(record) is not ConcreteDisequivalenceEvidence:
            raise TypeError("the concrete evidence column requires an exact ConcreteDisequivalenceEvidence")
        record.validate()
        if record.result_occurrence_id != result_occurrence_id:
            raise ValueError("a concrete evidence record is bound to another pair occurrence")
        payload = record.to_json()
        if encoded_size(payload) > CONCRETE_EVIDENCE_MAX_BYTES:
            # the lane never issues such a record (issuance condition 5)
            raise ValueError("a concrete evidence record exceeds its column bound")
        encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        if not verify_evidence_record(json.loads(encoded)):
            raise ValueError("a concrete evidence record does not survive its serialization")
        return cls(_token=_COLUMN_FACTORY_TOKEN, encoded=encoded, record_digest=record.record_digest,
                   result_occurrence_id=result_occurrence_id)

    def payload(self) -> Mapping[str, Any]:
        return json.loads(self.encoded)


def concrete_evidence_payload(column: Any, *, receipt: Any) -> Mapping[str, Any]:
    """The serialized concrete evidence column, joined to the conditional receipt."""
    if type(column) is not ConcreteEvidenceColumn:
        raise TypeError("the concrete evidence column requires an exact ConcreteEvidenceColumn")
    if column.result_occurrence_id != getattr(receipt, "result_occurrence_id", None):
        raise ValueError("a concrete evidence record is bound to another pair occurrence")
    return column.payload()


__all__ = [
    "CONCRETE_ISSUANCE_VERSION",
    "ConcreteEvidenceColumn",
    "concrete_evidence_column_max_bytes",
    "concrete_evidence_payload",
    "ConcreteIssuance",
    "IssuanceCondition",
    "check_concrete_issuance",
]
