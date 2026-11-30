# -*- coding: utf-8 -*-
"""The concrete disequivalence evidence record (Issue #336, E3).

A confirmed concrete difference is recorded as one self-contained record: what
was run, on which binaries, with which input, what each side returned, what the
monitors saw, how valid the input is shown to be, what the record assumes and
which facts it relies on.  The record is the proof layer's product; whether it
may back a conditional verdict is decided by the authority layer
(``authority.domains.concrete_evidence``) from the record alone.

The record separates four kinds of information (plan: #336 "証拠レコード"):

* the **core** -- deterministic content: two productions from the same witness,
  the same binaries and the same facts give the same core.  It is bound by
  ``core_digest``.  Its ``difference`` member is the difference claim itself
  (input, requests without their time limits, results, compared range); its
  ``reliance`` member is the evidence's basis (``relies_on``).
* the **binding** -- the pair occurrence the record was produced for
  (``result_occurrence_id``) and the core digest, bound by ``record_digest``.
* **diagnostics** -- what varies from run to run (seconds, the effective budget,
  the time limit handed to each run, the witnesses tried before the
  confirmation, which may have ended by a time limit).  Never bound, never read
  to decide; they live next to the record, not in it.
* the authority's **issuance result** -- derived from the record by the
  authority layer, never part of it.

``determinism`` in the core records the re-run of the confirmed request: the
whole serialized result of both runs (``concrete.recording.result_to_json``) must
be equal; a record whose re-run differed is no evidence.

This module reads no analysis, no program and no authority.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from typing import Any, Mapping, Optional

from scripts.function_tracer_pcode.core.fact_reliance import ReliesOn

CONCRETE_EVIDENCE_SCHEMA = "concrete-disequivalence-evidence-v1"

#: The largest encoded record the result may carry (bytes, under the widest
#: encoding: ASCII escapes and spaced separators).  A larger record is never
#: issued (``authority.domains.concrete_evidence``), so the result's column that
#: carries issued records has this bound (#110).
CONCRETE_EVIDENCE_MAX_BYTES = 32_768

#: The members of the core (fixed: a record with others is malformed).
CORE_MEMBERS = frozenset({
    "schema", "versions", "sides", "difference", "determinism", "observation",
    "input_monitor", "input_validity", "premises", "reliance",
})
#: The members of ``difference`` (the difference claim).
DIFFERENCE_MEMBERS = frozenset({
    "input", "step_limit", "requests", "results", "observed_values", "value_class", "compared",
})


def canonical_digest(payload: Any) -> str:
    """sha256 of the canonical JSON of ``payload`` (sorted keys, compact)."""
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(encoded.encode("utf-8")).hexdigest()


def plain_json(value: Any) -> Any:
    """``value`` as plain JSON data (mappings -> dict, sequences -> list); raises
    on anything JSON cannot hold, so a record never carries a live object."""
    return json.loads(json.dumps(value, sort_keys=True, allow_nan=False))


def encoded_size(record: Mapping[str, Any]) -> int:
    """The record's size under the widest encoding the result uses (ASCII
    escapes, spaced separators): an upper bound of its size in the result."""
    return len(json.dumps(record, sort_keys=True, ensure_ascii=True, separators=(", ", ": ")).encode("utf-8"))


_EVIDENCE_FACTORY_TOKEN = object()


@dataclass(frozen=True, init=False)
class ConcreteDisequivalenceEvidence:
    """One confirmed concrete difference, as a self-contained record.

    ``reliance`` is the ``ReliesOn`` the core's ``reliance`` member serializes
    (the authority's obligation scope reads it; ``validate`` checks the two agree).
    """

    core: Mapping[str, Any]
    core_digest: str
    result_occurrence_id: Optional[str]
    record_digest: str
    reliance: ReliesOn

    def __init__(self, *, _token: object = None, **fields: Any) -> None:
        if _token is not _EVIDENCE_FACTORY_TOKEN:
            raise ValueError("concrete evidence records are built by ConcreteDisequivalenceEvidence.create")
        for name in ("core", "core_digest", "result_occurrence_id", "record_digest", "reliance"):
            object.__setattr__(self, name, fields[name])

    @classmethod
    def create(
        cls, core: Mapping[str, Any], *, reliance: ReliesOn, result_occurrence_id: Optional[str]
    ) -> "ConcreteDisequivalenceEvidence":
        if type(reliance) is not ReliesOn:
            raise TypeError("a concrete evidence record carries its ReliesOn")
        if result_occurrence_id is not None and (type(result_occurrence_id) is not str or not result_occurrence_id):
            raise TypeError("a concrete evidence record is bound to a non-empty result occurrence id")
        plain = plain_json(dict(core))
        core_digest = canonical_digest(plain)
        record = cls(
            _token=_EVIDENCE_FACTORY_TOKEN,
            core=plain,
            core_digest=core_digest,
            result_occurrence_id=result_occurrence_id,
            record_digest=canonical_digest(_binding(core_digest, result_occurrence_id)),
            reliance=reliance,
        )
        record.validate()
        return record

    def validate(self) -> None:
        if not isinstance(self.core, Mapping) or set(self.core) != CORE_MEMBERS:
            raise ValueError("a concrete evidence core carries exactly its fixed members")
        if self.core.get("schema") != CONCRETE_EVIDENCE_SCHEMA:
            raise ValueError(f"not a {CONCRETE_EVIDENCE_SCHEMA} record")
        difference = self.core.get("difference")
        if not isinstance(difference, Mapping) or set(difference) != DIFFERENCE_MEMBERS:
            raise ValueError("a concrete evidence difference carries exactly its fixed members")
        if canonical_digest(self.core) != self.core_digest:
            raise ValueError("concrete evidence core digest mismatch")
        if canonical_digest(_binding(self.core_digest, self.result_occurrence_id)) != self.record_digest:
            raise ValueError("concrete evidence record digest mismatch")
        reliance = self.core.get("reliance")
        if not isinstance(reliance, Mapping) or reliance.get("digest") != self.reliance.digest:
            raise ValueError("concrete evidence reliance does not match its record")
        if reliance.get("basis") != self.reliance.basis.value:
            raise ValueError("concrete evidence reliance basis does not match its record")

    @property
    def difference_digest(self) -> str:
        """Digest of the difference claim alone (input, runs, compared range)."""
        return canonical_digest(self.core["difference"])

    @property
    def basis_digest(self) -> str:
        """Digest of what the evidence relies on (``relies_on``)."""
        return str(self.core["reliance"]["digest"])

    def to_json(self) -> Mapping[str, Any]:
        return {
            "schema": CONCRETE_EVIDENCE_SCHEMA,
            "core": self.core,
            "core_digest": self.core_digest,
            "binding": {"result_occurrence_id": self.result_occurrence_id},
            "record_digest": self.record_digest,
        }


def _binding(core_digest: str, result_occurrence_id: Optional[str]) -> Mapping[str, Any]:
    return {"core_digest": core_digest, "result_occurrence_id": result_occurrence_id}


def verify_evidence_record(record: Any) -> bool:
    """A written record's digests are those of its core and binding."""
    if not isinstance(record, Mapping) or record.get("schema") != CONCRETE_EVIDENCE_SCHEMA:
        return False
    core = record.get("core")
    binding = record.get("binding")
    if not isinstance(core, Mapping) or not isinstance(binding, Mapping):
        return False
    core_digest = canonical_digest(core)
    if core_digest != record.get("core_digest"):
        return False
    return canonical_digest(_binding(core_digest, binding.get("result_occurrence_id"))) == record.get("record_digest")


__all__ = [
    "CONCRETE_EVIDENCE_MAX_BYTES",
    "CONCRETE_EVIDENCE_SCHEMA",
    "CORE_MEMBERS",
    "ConcreteDisequivalenceEvidence",
    "DIFFERENCE_MEMBERS",
    "canonical_digest",
    "encoded_size",
    "plain_json",
    "verify_evidence_record",
]
