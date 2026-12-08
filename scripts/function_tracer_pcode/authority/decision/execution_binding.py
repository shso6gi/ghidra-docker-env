# -*- coding: utf-8 -*-
"""The execution binding of a pair: what it actually ran under (Issue #348, E6).

A pair's result means what it means only under the concrete stage plan it ran
(stages, order, mode, early exit, budget, reserve, limits, input rules), the
promotion setting, and the decision contract (``decision_contract``: research
premises, guard registry, requirement tables, record versions).  The **binding**
is those three, and its digest is part of the signed pair execution target
(``eqbench-pair-execution-target-v2``).

The binding is checked twice, so a CLI argument alone never establishes it:

1. **the pair child, before its analysis** (``cli.commands.equivalence``): it
   rebuilds the binding from the options it actually parsed and from the
   descriptor it builds itself, and compares it with the runner's expected
   digest.  A mismatch, or a descriptor it cannot build, ends the child without a
   result (``BINDING_REFUSED_EXIT``): the supervisor sees no envelope, the pair
   gets no signed status, and it is never reused.  So does a running JVM whose
   Ghidra version is not the installed one.
2. **the classifier, before it signs** (``canonical_result``): a resolved result
   is signed only when it carries this record (a fixed-bound column, never
   truncated), in state ``BOUND``, with the digest of the target being signed
   (``verify_record_against_target``).

Every result the child emits (an analysis result, or a startup / import /
output-contract ERROR) carries the record.  Nothing here is a decision input.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Any, Dict, Mapping, Optional

from scripts.function_tracer_pcode.authority.contracts import authority_digest

EXECUTION_BINDING_SCHEMA = "concrete-execution-binding-v1"
EXECUTION_BINDING_RECORD_SCHEMA = "concrete-execution-binding-record-v1"

#: The child's exit code when it refuses to run (no result is written):
#: ``EX_CONFIG`` -- the configuration it was launched with is not the one it runs.
BINDING_REFUSED_EXIT = 78

#: The bound of the result column (encoded JSON bytes).
EXECUTION_BINDING_RECORD_MAX_BYTES = 4096

STATE_BOUND = "BOUND"
STATE_NOT_SUPPLIED = "NOT_SUPPLIED"
STATE_MISMATCH = "MISMATCH"
STATE_UNAVAILABLE = "UNAVAILABLE"
#: States a result may carry (a mismatch or an unavailable descriptor emits nothing)
RECORD_STATES = frozenset({STATE_BOUND, STATE_NOT_SUPPLIED})

PROMOTION_SETTINGS = frozenset({"off", "on"})

_BODY_FIELDS = frozenset({
    "schema", "stage_plan", "stage_plan_digest", "main_promotion",
    "decision_contract_digest", "premise_manifest_digest",
})
_RECORD_FIELDS = frozenset({
    "schema", "state", "binding", "binding_digest", "expected_binding_digest",
    "ghidra_installed", "ghidra_runtime_check",
})
_HEX64 = frozenset("0123456789abcdef")


class BindingRefused(ValueError):
    """A binding record is missing, malformed, or not the one a target names."""


def _is_digest(value: Any) -> bool:
    return type(value) is str and len(value) == 64 and set(value) <= _HEX64


@dataclass(frozen=True)
class ExecutionBinding:
    """The binding body and its digest."""

    body: Mapping[str, Any]
    digest: str


def build_execution_binding(*, plan: Any, main_promotion: str, contract: Any) -> ExecutionBinding:
    """The binding of ``plan`` (``concrete.stage_plan.ConcreteStagePlan``),
    ``main_promotion`` and ``contract`` (``decision_contract.DecisionContract``)."""

    if main_promotion not in PROMOTION_SETTINGS:
        raise BindingRefused(f"unknown promotion setting: {main_promotion!r}")
    body = {
        "schema": EXECUTION_BINDING_SCHEMA,
        "stage_plan": plan.to_json(),
        "stage_plan_digest": plan.digest,
        "main_promotion": main_promotion,
        "decision_contract_digest": contract.digest,
        "premise_manifest_digest": contract.premise_manifest_digest,
    }
    return ExecutionBinding(body, authority_digest(body))


def expected_state(binding: ExecutionBinding, *, contract_available: bool, expected: Optional[str]) -> str:
    """The child's check: ``NOT_SUPPLIED`` without an expected digest; ``UNAVAILABLE``
    when the descriptor could not be read; ``BOUND`` only on an exact match."""

    if expected is None:
        return STATE_NOT_SUPPLIED
    if not contract_available:
        return STATE_UNAVAILABLE
    return STATE_BOUND if expected == binding.digest else STATE_MISMATCH


def binding_record(
    binding: ExecutionBinding, *, state: str, expected: Optional[str],
    ghidra_installed: str, ghidra_runtime_check: str,
) -> Dict[str, Any]:
    """The result column (state ``BOUND`` or ``NOT_SUPPLIED``)."""

    record = {
        "schema": EXECUTION_BINDING_RECORD_SCHEMA,
        "state": state,
        "binding": dict(binding.body),
        "binding_digest": binding.digest,
        "expected_binding_digest": expected,
        "ghidra_installed": ghidra_installed,
        "ghidra_runtime_check": ghidra_runtime_check,
    }
    validate_binding_record(record)
    return record


def encoded_size(record: Mapping[str, Any]) -> int:
    return len(json.dumps(record, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8"))


def validate_binding_record(record: Any) -> Mapping[str, Any]:
    """The strict reader of the column (``BindingRefused`` otherwise).

    Exact keys and schema, a state a result may carry, the binding digest
    recomputed from the body (never taken as given), ``BOUND`` exactly when the
    expected digest is the binding's, and the column bound.
    """

    from scripts.function_tracer_pcode.authority.decision.decision_contract import (
        GHIDRA_RUNTIME_MATCH,
        GHIDRA_RUNTIME_NOT_CHECKED,
        GHIDRA_RUNTIME_UNAVAILABLE,
    )
    from scripts.function_tracer_pcode.concrete.stage_plan import ConcreteStagePlan, StagePlanError

    if not isinstance(record, Mapping) or set(record) != _RECORD_FIELDS:
        raise BindingRefused("execution binding record keys")
    if record["schema"] != EXECUTION_BINDING_RECORD_SCHEMA:
        raise BindingRefused("unknown execution binding record schema")
    if record["state"] not in RECORD_STATES:
        raise BindingRefused(f"execution binding state {record['state']!r} is not a result's")
    body = record["binding"]
    if not isinstance(body, Mapping) or set(body) != _BODY_FIELDS or body["schema"] != EXECUTION_BINDING_SCHEMA:
        raise BindingRefused("execution binding body")
    try:
        plan = ConcreteStagePlan.from_json(body["stage_plan"])
    except StagePlanError as exc:
        raise BindingRefused(f"execution binding stage plan: {exc}") from exc
    if (
        body["stage_plan_digest"] != plan.digest
        or body["main_promotion"] not in PROMOTION_SETTINGS
        or not _is_digest(body["decision_contract_digest"])
        or not _is_digest(body["premise_manifest_digest"])
    ):
        raise BindingRefused("execution binding body values")
    if record["binding_digest"] != authority_digest(dict(body)):
        raise BindingRefused("execution binding digest")
    expected = record["expected_binding_digest"]
    if record["state"] == STATE_BOUND:
        if expected != record["binding_digest"]:
            raise BindingRefused("a BOUND record names another expected digest")
    elif expected is not None:
        raise BindingRefused("an unbound record names an expected digest")
    if type(record["ghidra_installed"]) is not str or not record["ghidra_installed"]:
        raise BindingRefused("execution binding Ghidra version")
    if record["ghidra_runtime_check"] not in (
        GHIDRA_RUNTIME_MATCH, GHIDRA_RUNTIME_NOT_CHECKED, GHIDRA_RUNTIME_UNAVAILABLE,
    ):
        raise BindingRefused("execution binding runtime check")
    if encoded_size(record) > EXECUTION_BINDING_RECORD_MAX_BYTES:
        raise BindingRefused("execution binding record over its bound")
    return record


def verify_record_against_target(
    payload: Mapping[str, Any], target: Mapping[str, Any], *, outcome: str,
) -> None:
    """The classifier's check before signing a resolved result (``BindingRefused`` otherwise).

    The result must carry the column, in state ``BOUND``, with the binding digest
    the target names, and a JVM that was the installed Ghidra.  ``NOT_CHECKED`` (no
    JVM was started) is accepted only for an ``ERROR`` result (``outcome``, the
    signed envelope's): a startup / import ERROR the child emits before its JVM
    runs.  Any analysis outcome comes after the JVM check, so it must be ``MATCH``.
    A target without a binding digest (v1) is refused: it cannot say what the
    result was meant to run under.
    """

    from scripts.function_tracer_pcode.authority.decision.decision_contract import (
        GHIDRA_RUNTIME_MATCH,
        GHIDRA_RUNTIME_NOT_CHECKED,
    )

    target_digest = target.get("concrete_execution_binding_digest") if isinstance(target, Mapping) else None
    if not _is_digest(target_digest):
        raise BindingRefused("the pair target names no execution binding")
    if not isinstance(payload, Mapping) or payload.get("concrete_execution_binding") is None:
        raise BindingRefused("the result carries no execution binding record")
    record = validate_binding_record(payload["concrete_execution_binding"])
    if record["state"] != STATE_BOUND:
        raise BindingRefused(f"the result's execution binding is {record['state']}")
    if record["binding_digest"] != target_digest:
        raise BindingRefused("the result ran under another execution binding than its target")
    runtime = record["ghidra_runtime_check"]
    if runtime == GHIDRA_RUNTIME_NOT_CHECKED and outcome != "ERROR":
        raise BindingRefused(f"an {outcome} result whose running Ghidra was never checked")
    if runtime not in (GHIDRA_RUNTIME_MATCH, GHIDRA_RUNTIME_NOT_CHECKED):
        raise BindingRefused("the result's running Ghidra was not checked against the installed one")


#: The keys of a NOT_EQ contract record's binding fact (Issue #348 PR-B).
IDENTITY_BINDING_FACT_KEYS = frozenset({
    "protocol", "state", "binding_digest", "decision_contract_digest",
    "premise_manifest_digest", "ghidra_runtime_check",
})


def identity_binding_fact(record: Any, *, protocol: Optional[str] = None) -> Dict[str, Any]:
    """What a NOT_EQ contract record states about the binding its result ran under.

    Derived from the result's own binding column (``record``, read strictly here),
    never from a CLI value: the protocol of this code, the column's state and
    binding digest, and the decision contract and premise manifest the binding
    names, with the running Ghidra's check.  The record states these as facts; its
    ``PREMISE_MANIFEST_IN_IDENTITY`` condition is assessed from them
    (``not_eq_contract.assess_conditions``), the classifier signs the result only
    when every record's fact is its column's (``verify_contract_identity_bindings``),
    and a report joins it to the config and the signed target again.

    ``protocol`` is this code's protocol unless given: a report rebuilds the fact of
    an older tree under the protocol that tree declares, never under its own.
    """

    from scripts.function_tracer_pcode.authority.decision.decision_contract import IDENTITY_BINDING_PROTOCOL

    column = validate_binding_record(record)
    return {
        "protocol": IDENTITY_BINDING_PROTOCOL if protocol is None else protocol,
        "state": column["state"],
        "binding_digest": column["binding_digest"],
        "decision_contract_digest": column["binding"]["decision_contract_digest"],
        "premise_manifest_digest": column["binding"]["premise_manifest_digest"],
        "ghidra_runtime_check": column["ghidra_runtime_check"],
    }


def validate_identity_binding_fact(fact: Any) -> Optional[Mapping[str, Any]]:
    """The strict reader of a record's fact (``None`` is the fact of a result that ran
    with no binding at all; anything malformed is ``BindingRefused``)."""

    if fact is None:
        return None
    if not isinstance(fact, Mapping) or set(fact) != IDENTITY_BINDING_FACT_KEYS:
        raise BindingRefused("identity binding fact keys")
    if type(fact["protocol"]) is not str or not fact["protocol"]:
        raise BindingRefused("identity binding fact protocol")
    if fact["state"] not in RECORD_STATES:
        raise BindingRefused("identity binding fact state")
    for key in ("binding_digest", "decision_contract_digest", "premise_manifest_digest"):
        if not _is_digest(fact[key]):
            raise BindingRefused(f"identity binding fact {key}")
    if type(fact["ghidra_runtime_check"]) is not str or not fact["ghidra_runtime_check"]:
        raise BindingRefused("identity binding fact runtime check")
    return fact


def verify_contract_identity_bindings(payload: Mapping[str, Any]) -> None:
    """The classifier's check of the NOT_EQ contract records before signing (PR-B).

    Every record of the result's NOT_EQ contract column must carry exactly the
    binding fact of the result's own binding column (``identity_binding_fact``),
    which ``verify_record_against_target`` has already joined to the target being
    signed.  So a signed record's identity condition rests on the signed target's
    binding, not on what the child was told.  ``BindingRefused`` otherwise; a result
    without the column (no NOT_EQ) has nothing to check.
    """

    column = payload.get("not_eq_contract") if isinstance(payload, Mapping) else None
    if column is None:
        return
    records = column.get("records") if isinstance(column, Mapping) else None
    if not isinstance(records, list) or not records:
        raise BindingRefused("the NOT_EQ contract column has no records")
    expected = identity_binding_fact(payload.get("concrete_execution_binding"))
    for record in records:
        inputs = record.get("inputs") if isinstance(record, Mapping) else None
        if not isinstance(inputs, Mapping) or "identity_binding" not in inputs:
            raise BindingRefused("a NOT_EQ contract record without its binding fact")
        if inputs["identity_binding"] != expected:
            raise BindingRefused("a NOT_EQ contract record's binding fact is not its result's binding")


__all__ = [
    "BINDING_REFUSED_EXIT",
    "IDENTITY_BINDING_FACT_KEYS",
    "identity_binding_fact",
    "validate_identity_binding_fact",
    "verify_contract_identity_bindings",
    "BindingRefused",
    "EXECUTION_BINDING_RECORD_MAX_BYTES",
    "EXECUTION_BINDING_RECORD_SCHEMA",
    "EXECUTION_BINDING_SCHEMA",
    "ExecutionBinding",
    "RECORD_STATES",
    "STATE_BOUND",
    "STATE_MISMATCH",
    "STATE_NOT_SUPPLIED",
    "STATE_UNAVAILABLE",
    "binding_record",
    "build_execution_binding",
    "encoded_size",
    "expected_state",
    "validate_binding_record",
    "verify_record_against_target",
]
