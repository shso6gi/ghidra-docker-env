"""Build the NOT_EQ contract column of one pair from its finalized result (Issue #344, E5 PR-A).

Runs after the unconditional decision and the conditional lane are final, so it
only reads them.  It never changes the decision, the conditional column, the
causes, a receipt, the exit code or the pair ledger: a failure is contained in
the returned diagnostic and the column is simply not attached.

Sources (all already part of the finalized pair):

* main NOT_EQ -- the candidate's decisive receipts and obligation scope, the
  session's committed safe counterexample (its formula / model digests) and the
  session's M2 record of that formula (``production_signals``);
* conditional NOT_EQ -- the conditional obligation scope (which conditional
  proofs are unblocked), the external-callee artifact the lane used, and the E3
  concrete evidence column with the rows E4's declarations spared.
"""

from __future__ import annotations

from typing import Any, Dict, List, Mapping, Optional, Tuple

from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
    NOT_EQ_CONTRACT_MAX_BYTES,
    ConditionBasis,
    ContractLane,
    NotEqContractColumn,
    build_column,
    build_record,
    concrete_inputs,
    encoded_size,
    smt_inputs,
)

#: The diagnostic states of the producer (closed; never a reason or a decision input).
CONTRACT_ATTACHED = "attached"
CONTRACT_NOT_NOT_EQ = "not_not_eq"
CONTRACT_FAILED = "failed"
CONTRACT_OVER_BOUND = "over_bound"


def _evidence_items(scope: Any) -> List[Mapping[str, Any]]:
    if scope is None:
        return []
    payload = scope.to_json()
    return [item for item in payload.get("evidence") or () if isinstance(item, Mapping)]


def _unblocked_disequivalence(scope: Any) -> List[Tuple[int, Mapping[str, Any]]]:
    return [
        (index, item) for index, item in enumerate(_evidence_items(scope))
        if item.get("side") == "DISEQUIVALENCE" and item.get("unblocked") is True
    ]


def _eq_side_present(*scopes: Any) -> bool:
    return any(item.get("side") == "EQUIVALENCE" for scope in scopes for item in _evidence_items(scope))


def _m2_payload(formula_digest: Optional[str], session: Any, detail: str) -> Mapping[str, Any]:
    from scripts.function_tracer_pcode.authority.lifecycle.production_signals import smt_ub_constraint_binding
    from scripts.function_tracer_pcode.proof.ub.binding import unbound_binding

    if not formula_digest:
        return unbound_binding("unknown", detail).to_json()
    binding = smt_ub_constraint_binding(formula_digest, session)
    if binding is None:
        return unbound_binding(formula_digest, "no_record_for_formula").to_json()
    return binding.to_json()


def _check_registry(scope: Any, registry: Any) -> None:
    """The scope was judged under the registry the record reads its declarations from."""

    if scope is None:
        return
    recorded = scope.to_json().get("guard_registry_digest")
    if recorded != registry.digest:
        raise ValueError("the obligation scope was judged under another guard registry")


def _promotion(result: Any) -> Tuple[str, Any]:
    """The promotion setting and authority the decision was made with (Issue #344 PR-B)."""

    setting, authority = getattr(result, "_concrete_promotion", ("off", None)) or ("off", None)
    return (setting if setting in ("off", "on") else "off"), authority


def _promotion_field(result: Any, *, concrete: bool) -> Dict[str, Any]:
    from scripts.function_tracer_pcode.authority.decision.not_eq_promotion import contract_promotion_field

    setting, authority = _promotion(result)
    return contract_promotion_field(authority if concrete else None, setting=setting)


class _ReceiptArtifacts:
    """The (receipt digest, proof artifact digest) pairs of a decision, compared exactly."""

    def __init__(self, pairs: Tuple[Tuple[str, str], ...]) -> None:
        self.pairs = pairs

    def __contains__(self, receipt_digest: Any) -> bool:
        return any(receipt == receipt_digest for receipt, _artifact in self.pairs)

    def get(self, receipt_digest: Any) -> Optional[str]:
        for receipt, artifact in self.pairs:
            if receipt == receipt_digest:
                return artifact
        return None

    def __getitem__(self, receipt_digest: Any) -> str:
        artifact = self.get(receipt_digest)
        if artifact is None:
            raise KeyError("no decisive receipt of that digest")
        return artifact

    def __eq__(self, other: Any) -> bool:
        if isinstance(other, Mapping):
            return sorted(self.pairs) == sorted(other.items())
        return isinstance(other, _ReceiptArtifacts) and sorted(self.pairs) == sorted(other.pairs)


def _receipt_artifacts(result: Any, candidate: Any) -> _ReceiptArtifacts:
    """The (receipt digest, proof artifact digest) pairs of the decision's decisive receipts.

    Read from the receipts themselves (the pilot's), never by pairing the candidate's
    two digest lists, which are each sorted on their own (Issue #344 PR-B: a decision
    may hold an SMT and a concrete receipt).  Without the receipts, only a single
    receipt can be paired.
    """

    evidence = getattr(result, "_v2_dual_write_evidence", None)
    receipts = getattr(getattr(evidence, "pilot_result", None), "decisive_proof_receipts", None)
    receipt_digests = tuple(getattr(candidate, "decisive_proof_receipt_digests", ()) or ())
    artifact_digests = tuple(getattr(candidate, "decisive_proof_artifact_digests", ()) or ())
    if len(receipt_digests) != len(artifact_digests):
        raise ValueError("candidate decisive receipts and artifacts do not pair up")
    if receipts is not None:
        pairs = tuple((receipt.receipt_digest, receipt.proof_artifact_digest) for receipt in receipts)
        if sorted(r for r, _a in pairs) != sorted(receipt_digests) or sorted(a for _r, a in pairs) != sorted(artifact_digests):
            raise ValueError("the pilot's decisive receipts are not the candidate's")
        return _ReceiptArtifacts(pairs)
    if len(receipt_digests) > 1:
        raise ValueError("decisive receipts cannot be paired with their artifacts")
    return _ReceiptArtifacts(tuple(zip(receipt_digests, artifact_digests)))


def _main_concrete_record(result: Any, item: Mapping[str, Any], artifacts: "_ReceiptArtifacts") -> Dict[str, Any]:
    """The record of a promoted concrete counterexample the main decision adopted."""

    from scripts.function_tracer_pcode.authority.decision.not_eq_promotion import PromotionState

    _setting, authority = _promotion(result)
    if authority is None or authority.judgment.state is not PromotionState.PROMOTED:
        raise ValueError("a main concrete NOT_EQ without its PROMOTED authority")
    receipt_digest = item.get("evidence_id")
    evidence = authority.payload["evidence"]
    if artifacts.get(receipt_digest) != evidence["record_digest"]:
        raise ValueError("the main concrete evidence is not the promoted receipt")
    decision = result.decision_receipt
    return build_record(
        lane=ContractLane.UNCONDITIONAL,
        inputs=authority.payload["basis"]["inputs"],
        binding={
            "result_occurrence_id": decision.result_occurrence_id,
            "decision_receipt_digest": decision.receipt_digest,
            "conditional_receipt_digest": None,
            "evidence_receipt_digest": receipt_digest,
            "proof_artifact_digest": None,
            "formula_digest": None,
            "model_digest": None,
            "evidence_record_digest": evidence["record_digest"],
        },
        manifest=authority.payload["manifest"],
        promotion=_promotion_field(result, concrete=True),
    )


def _main_records(
    result: Any, candidate: Any, session: Any, eq_side: bool, manifest: Mapping[str, Any],
    identity_binding: Optional[Mapping[str, Any]],
) -> List[Dict[str, Any]]:
    from scripts.function_tracer_pcode.authority.lifecycle.production_signals import committed_safe_counterexample

    scope = getattr(candidate, "obligation_scope", None)
    artifacts = _receipt_artifacts(result, candidate)
    records = []
    decision = result.decision_receipt
    for _index, item in _unblocked_disequivalence(scope):
        if item.get("proof_kind") == "CONCRETE_COUNTEREXAMPLE":
            records.append(_main_concrete_record(result, item, artifacts))
            continue
        if item.get("proof_kind") != "SAFE_COUNTEREXAMPLE":
            raise ValueError(f"unknown unconditional NOT_EQ proof kind: {item.get('proof_kind')}")
        receipt_digest = item.get("evidence_id")
        if receipt_digest not in artifacts:
            raise ValueError("the scope's NOT_EQ evidence is not a decisive receipt of the candidate")
        artifact = artifacts[receipt_digest]
        committed = committed_safe_counterexample(session)
        formula = model = None
        detail = "no_committed_counterexample"
        if committed is not None:
            if committed.proof_artifact_digest == artifact:
                formula = committed.counterexample_binding.formula_digest
                model = committed.counterexample_binding.model_digest
            else:
                detail = "committed_counterexample_is_another_artifact"
        records.append(build_record(
            lane=ContractLane.UNCONDITIONAL,
            inputs=smt_inputs(
                proof_kind="SAFE_COUNTEREXAMPLE",
                proof_artifact_digest=artifact,
                safety_basis=ConditionBasis.SAT_SAFETY_RESOLVED,
                m2=_m2_payload(formula, session, detail),
                residual_assumptions=(),
                eq_side_present=eq_side,
                identity_binding=identity_binding,
            ),
            binding={
                "result_occurrence_id": decision.result_occurrence_id,
                "decision_receipt_digest": decision.receipt_digest,
                "conditional_receipt_digest": None,
                "evidence_receipt_digest": receipt_digest,
                "proof_artifact_digest": artifact,
                "formula_digest": formula,
                "model_digest": model,
                "evidence_record_digest": None,
            },
            manifest=manifest,
            promotion=_promotion_field(result, concrete=False),
        ))
    return records


def _conditional_records(
    result: Any, projection: Any, registry: Any, eq_side: bool, manifest: Mapping[str, Any],
    identity_binding: Optional[Mapping[str, Any]],
) -> List[Dict[str, Any]]:
    scope = getattr(result, "conditional_obligation_scope", None)
    receipt = result.conditional_decision_receipt
    scope_payload = scope.to_json() if scope is not None else {}
    causes = [item for item in scope_payload.get("causes") or () if isinstance(item, Mapping)]
    reason_of = {row.cause_id: row.reason_id for row in projection.c_active_base}
    records = []
    for index, item in _unblocked_disequivalence(scope):
        kind = item.get("proof_kind")
        binding = {
            "result_occurrence_id": receipt.result_occurrence_id,
            "decision_receipt_digest": result.decision_receipt.receipt_digest,
            "conditional_receipt_digest": receipt.receipt_digest,
            "evidence_receipt_digest": item.get("evidence_id"),
        }
        if kind == "CONDITIONAL_SAFE_COUNTEREXAMPLE":
            artifact = getattr(result, "_conditional_external_artifact", None)
            if artifact is None or artifact.proof_kind != "CONDITIONAL_SAFE_COUNTEREXAMPLE":
                raise ValueError("a conditional SMT NOT_EQ without its external-callee artifact")
            # the conditional lane keeps no model of its counterexample (its artifact
            # carries the formula digest only), so the M2 record cannot be bound to
            # the counterexample: UNBOUND, and the record claims nothing of M2
            from scripts.function_tracer_pcode.proof.ub.binding import unbound_binding

            m2 = unbound_binding(
                artifact.formula_digest or "unknown", "conditional_lane_keeps_no_counterexample_model",
            ).to_json()
            records.append(build_record(
                lane=ContractLane.CONDITIONAL,
                inputs=smt_inputs(
                    proof_kind=kind,
                    proof_artifact_digest=artifact.artifact_digest,
                    safety_basis=ConditionBasis.CONDITIONAL_SAFETY_REASONS_EMPTY,
                    m2=m2,
                    residual_assumptions=(premise.kind.value for premise in artifact.assumption_set),
                    eq_side_present=eq_side,
                    identity_binding=identity_binding,
                ),
                binding={
                    **binding,
                    "proof_artifact_digest": artifact.artifact_digest,
                    "formula_digest": artifact.formula_digest,
                    "model_digest": None,
                    "evidence_record_digest": None,
                },
                manifest=manifest,
                promotion=_promotion_field(result, concrete=False),
            ))
        elif kind == "CONDITIONAL_CONCRETE_COUNTEREXAMPLE":
            column = getattr(result, "conditional_concrete_evidence", None)
            if column is None:
                raise ValueError("a conditional concrete NOT_EQ without its evidence column")
            payload = column.payload()
            sparing = []
            for cause in causes:
                bases = cause.get("bases") or ()
                if index < len(bases) and bases[index] == "DISJOINT":
                    reason = reason_of.get(cause.get("cause_id"))
                    declaration = registry.declaration_for(reason) if reason else None
                    if declaration is None:
                        raise ValueError("a spared row without a guard declaration")
                    sparing.append((reason, [lane.value for lane in declaration.admitted_lanes]))
            records.append(build_record(
                lane=ContractLane.CONDITIONAL,
                inputs=concrete_inputs(
                    proof_kind=kind,
                    evidence_payload=payload,
                    sparing_declarations=sorted(set((r, tuple(sorted(l))) for r, l in sparing)),
                    eq_side_present=eq_side,
                    identity_binding=identity_binding,
                ),
                binding={
                    **binding,
                    "proof_artifact_digest": None,
                    "formula_digest": None,
                    "model_digest": None,
                    "evidence_record_digest": payload.get("record_digest"),
                },
                manifest=manifest,
                promotion=_promotion_field(result, concrete=True),
            ))
        else:
            raise ValueError(f"unknown conditional NOT_EQ proof kind: {kind}")
    return records


def build_not_eq_contract(
    result: Any,
    *,
    candidate: Any,
    projection: Any,
    session: Any,
    registry: Any = None,
    manifest: Any = None,
    identity_binding: Optional[Mapping[str, Any]] = None,
) -> Tuple[Optional[NotEqContractColumn], Dict[str, Any]]:
    """The column (``None`` when the pair has no NOT_EQ or the build failed) and a diagnostic.

    ``identity_binding`` is the binding fact of the result's own binding column
    (Issue #348 PR-B; ``None`` when the pair ran with no binding), recorded in
    every record."""

    from scripts.function_tracer_pcode.authority.decision.obligation_scope import production_guard_registry
    from scripts.function_tracer_pcode.authority.decision.research_premises import (
        production_research_premise_manifest,
    )

    final = getattr(getattr(result, "decision_receipt", None), "outcome", None)
    conditional = getattr(getattr(result, "conditional_decision_receipt", None), "conditional_outcome", None)
    main_not_eq = getattr(final, "value", None) == "NOT_EQ"
    conditional_not_eq = getattr(conditional, "value", None) == "NOT_EQ"
    if not main_not_eq and not conditional_not_eq:
        return None, {"state": CONTRACT_NOT_NOT_EQ}
    try:
        registry = production_guard_registry() if registry is None else registry
        manifest = production_research_premise_manifest() if manifest is None else manifest
        main_scope = getattr(candidate, "obligation_scope", None)
        conditional_scope = getattr(result, "conditional_obligation_scope", None)
        _check_registry(main_scope, registry)
        _check_registry(conditional_scope, registry)
        eq_side = _eq_side_present(main_scope, conditional_scope)
        manifest_payload = manifest.to_json()
        if main_not_eq:
            records = _main_records(result, candidate, session, eq_side, manifest_payload, identity_binding)
            lane = ContractLane.UNCONDITIONAL
        else:
            records = _conditional_records(result, projection, registry, eq_side, manifest_payload, identity_binding)
            lane = ContractLane.CONDITIONAL
        if not records:
            raise ValueError(f"a {lane.value} NOT_EQ without an unblocked NOT_EQ evidence")
        column = build_column(
            result_occurrence_id=result.decision_receipt.result_occurrence_id,
            manifest=manifest_payload,
            records=records,
        )
    except (TypeError, ValueError, KeyError, AttributeError, AssertionError) as exc:
        return None, {"state": CONTRACT_FAILED, "error": f"{type(exc).__name__}: {exc}"[:500]}
    size = encoded_size(column.to_json())
    if size > NOT_EQ_CONTRACT_MAX_BYTES:
        return None, {"state": CONTRACT_OVER_BOUND, "bytes": size}
    return column, {"state": CONTRACT_ATTACHED, "bytes": size, "records": len(column.to_json()["records"])}


__all__ = [
    "CONTRACT_ATTACHED",
    "CONTRACT_FAILED",
    "CONTRACT_NOT_NOT_EQ",
    "CONTRACT_OVER_BOUND",
    "build_not_eq_contract",
]
