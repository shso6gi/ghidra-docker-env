# -*- coding: utf-8 -*-
"""The pair execution target: the identity a signed pair status is bound to.

The runner builds the target of every pair it schedules
(``reporting.execution_identity.build_pair_execution_target``), the classifier
signs it into the pair status, and a resume reuses a signed status only when its
target equals the target the current run builds -- the whole mapping, digest
included.  This module owns the schemas and the strict reader.

* ``eqbench-pair-execution-target-v1``: sample, function, binary ids / paths /
  sha256, source path / sha256, analysis source digest, analysis config digest.
* ``eqbench-pair-execution-target-v2`` (Issue #348, E6): v1 plus the
  ``concrete_execution_binding_digest`` (stage plan, promotion setting, decision
  contract: ``authority.decision.execution_binding``) and the
  ``execution_environment_digest`` (tool versions, resource limits, evaluation
  fingerprint: ``reporting.execution_identity.execution_environment_digest``).

Readers accept both schemas (old trees stay readable and verifiable); the runner
builds only the current one, so a v1 status never equals an expected target and
is never reused.
"""

from __future__ import annotations

from typing import Any, FrozenSet, Mapping

from scripts.function_tracer_pcode.authority.contracts import authority_digest

PAIR_EXECUTION_TARGET_SCHEMA_V1 = "eqbench-pair-execution-target-v1"
PAIR_EXECUTION_TARGET_SCHEMA_V2 = "eqbench-pair-execution-target-v2"
#: The schema the runner builds.
PAIR_EXECUTION_TARGET_SCHEMA = PAIR_EXECUTION_TARGET_SCHEMA_V2
PAIR_EXECUTION_TARGET_KIND = "PairExecutionTargetReceipt"

PAIR_EXECUTION_TARGET_V1_FIELDS: FrozenSet[str] = frozenset({
    "schema", "authority_kind", "sample_identity",
    "output_sample_relative_path", "function_name", "left_binary_id",
    "right_binary_id", "source_path", "source_sha256",
    "left_binary_path", "left_binary_sha256", "right_binary_path",
    "right_binary_sha256", "analysis_source_digest",
    "analysis_config_digest", "target_digest",
})
PAIR_EXECUTION_TARGET_V2_FIELDS: FrozenSet[str] = PAIR_EXECUTION_TARGET_V1_FIELDS | {
    "concrete_execution_binding_digest", "execution_environment_digest",
}
PAIR_EXECUTION_TARGET_FIELDS_BY_SCHEMA: Mapping[str, FrozenSet[str]] = {
    PAIR_EXECUTION_TARGET_SCHEMA_V1: PAIR_EXECUTION_TARGET_V1_FIELDS,
    PAIR_EXECUTION_TARGET_SCHEMA_V2: PAIR_EXECUTION_TARGET_V2_FIELDS,
}


def validate_pair_execution_target(target: Any) -> Mapping[str, Any]:
    """The strict reader (``ValueError``): a known schema with exactly its fields,
    non-empty strings, and the digest recomputed from the body."""

    if not isinstance(target, Mapping):
        raise ValueError("pair execution target schema differs")
    fields = PAIR_EXECUTION_TARGET_FIELDS_BY_SCHEMA.get(target.get("schema"))
    if fields is None or set(target) != fields:
        raise ValueError("pair execution target schema differs")
    body = {key: target[key] for key in target if key != "target_digest"}
    if (
        target["authority_kind"] != PAIR_EXECUTION_TARGET_KIND
        or any(type(target[field]) is not str or not target[field] for field in fields)
        or target["target_digest"] != authority_digest(body)
    ):
        raise ValueError("pair execution target authority is invalid")
    return target


def seal_pair_execution_target(body: Mapping[str, Any]) -> Mapping[str, Any]:
    """The current-schema target of ``body`` (all fields but the digest), validated."""

    target = {**body, "target_digest": authority_digest(dict(body))}
    if target.get("schema") != PAIR_EXECUTION_TARGET_SCHEMA:
        raise ValueError("the runner builds only the current pair execution target schema")
    return validate_pair_execution_target(target)


__all__ = [
    "PAIR_EXECUTION_TARGET_FIELDS_BY_SCHEMA",
    "PAIR_EXECUTION_TARGET_KIND",
    "PAIR_EXECUTION_TARGET_SCHEMA",
    "PAIR_EXECUTION_TARGET_SCHEMA_V1",
    "PAIR_EXECUTION_TARGET_SCHEMA_V2",
    "PAIR_EXECUTION_TARGET_V1_FIELDS",
    "PAIR_EXECUTION_TARGET_V2_FIELDS",
    "seal_pair_execution_target",
    "validate_pair_execution_target",
]
