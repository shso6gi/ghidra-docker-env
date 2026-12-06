"""Five-value decision authority over one verified lifecycle bundle."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Tuple

from scripts.function_tracer_pcode.authority.contracts import (
    Outcome,
    VerifiedLifecycleProjection,
    authority_digest,
)
from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
    DecisionSide,
    Lane,
    ObligationScopeRecord,
    evaluate_obligation_scope,
    scoped_evidence,
)


class DecisiveProofKind(str, Enum):
    EQ_CLOSURE = "EQ_CLOSURE"
    SAFE_COUNTEREXAMPLE = "SAFE_COUNTEREXAMPLE"
    # Issue #344 (E5 PR-B): a concrete counterexample the promotion judgment admitted
    # to the main verdict (``not_eq_promotion``; off by default).  Its artifact is the
    # evidence record of the one ``CONCRETE_EVIDENCE_RECORDED`` event of the sealed
    # stream; it has no decisive event of its own (the R event keeps no decision_effect).
    CONCRETE_COUNTEREXAMPLE = "CONCRETE_COUNTEREXAMPLE"


#: The decisive kinds that establish NOT_EQ in the main verdict.
NOT_EQ_PROOF_KINDS = frozenset({DecisiveProofKind.SAFE_COUNTEREXAMPLE, DecisiveProofKind.CONCRETE_COUNTEREXAMPLE})


@dataclass(frozen=True)
class DecisiveProofReceipt:
    result_occurrence_id: str
    lifecycle_projection_digest: str
    proof_kind: DecisiveProofKind
    proof_artifact_digest: str
    receipt_digest: str

    @classmethod
    def create(
        cls,
        *,
        result_occurrence_id: str,
        lifecycle_projection_digest: str,
        proof_kind: DecisiveProofKind,
        proof_artifact_digest: str,
    ) -> "DecisiveProofReceipt":
        payload = {
            "result_occurrence_id": result_occurrence_id,
            "lifecycle_projection_digest": lifecycle_projection_digest,
            "proof_kind": proof_kind.value,
            "proof_artifact_digest": proof_artifact_digest,
        }
        return cls(
            result_occurrence_id,
            lifecycle_projection_digest,
            proof_kind,
            proof_artifact_digest,
            authority_digest(payload),
        )

    def validate(self) -> None:
        expected = DecisiveProofReceipt.create(
            result_occurrence_id=self.result_occurrence_id,
            lifecycle_projection_digest=self.lifecycle_projection_digest,
            proof_kind=self.proof_kind,
            proof_artifact_digest=self.proof_artifact_digest,
        )
        if expected != self or not self.proof_artifact_digest:
            raise ValueError("invalid decisive proof receipt")


@dataclass(frozen=True)
class TerminalTimeoutReceipt:
    result_occurrence_id: str
    lifecycle_projection_digest: str
    proof_requirement_id: str
    execution_event_digest: str
    receipt_digest: str

    @classmethod
    def create(
        cls,
        *,
        result_occurrence_id: str,
        lifecycle_projection_digest: str,
        proof_requirement_id: str,
        execution_event_digest: str,
    ) -> "TerminalTimeoutReceipt":
        payload = {
            "result_occurrence_id": result_occurrence_id,
            "lifecycle_projection_digest": lifecycle_projection_digest,
            "proof_requirement_id": proof_requirement_id,
            "execution_event_digest": execution_event_digest,
        }
        return cls(
            result_occurrence_id,
            lifecycle_projection_digest,
            proof_requirement_id,
            execution_event_digest,
            authority_digest(payload),
        )

    def validate(self) -> None:
        expected = TerminalTimeoutReceipt.create(
            result_occurrence_id=self.result_occurrence_id,
            lifecycle_projection_digest=self.lifecycle_projection_digest,
            proof_requirement_id=self.proof_requirement_id,
            execution_event_digest=self.execution_event_digest,
        )
        if expected != self or not self.proof_requirement_id or not self.execution_event_digest:
            raise ValueError("invalid terminal timeout receipt")


@dataclass(frozen=True)
class ErrorReceipt:
    result_occurrence_id: str
    lifecycle_projection_digest: str
    error_kind: str
    error_artifact_digest: str
    receipt_digest: str

    @classmethod
    def create(
        cls,
        *,
        result_occurrence_id: str,
        lifecycle_projection_digest: str,
        error_kind: str,
        error_artifact_digest: str,
    ) -> "ErrorReceipt":
        payload = {
            "result_occurrence_id": result_occurrence_id,
            "lifecycle_projection_digest": lifecycle_projection_digest,
            "error_kind": error_kind,
            "error_artifact_digest": error_artifact_digest,
        }
        return cls(
            result_occurrence_id,
            lifecycle_projection_digest,
            error_kind,
            error_artifact_digest,
            authority_digest(payload),
        )

    def validate(self) -> None:
        expected = ErrorReceipt.create(
            result_occurrence_id=self.result_occurrence_id,
            lifecycle_projection_digest=self.lifecycle_projection_digest,
            error_kind=self.error_kind,
            error_artifact_digest=self.error_artifact_digest,
        )
        if expected != self or not self.error_kind or not self.error_artifact_digest:
            raise ValueError("invalid error receipt")


@dataclass(frozen=True)
class FinalizationAuthority:
    result_occurrence_id: str
    lifecycle_projection: VerifiedLifecycleProjection
    decisive_proof_receipts: Tuple[DecisiveProofReceipt, ...] = ()
    terminal_timeout_receipts: Tuple[TerminalTimeoutReceipt, ...] = ()
    error_receipts: Tuple[ErrorReceipt, ...] = ()
    malformed_authority: bool = False
    #: Issue #344 (E5 PR-B): the reliance of the promoted concrete evidence (its
    #: evidence record's closure); required exactly when a CONCRETE_COUNTEREXAMPLE
    #: receipt is given
    concrete_reliance: Any = None
    #: Issue #344 (E5 PR-B): the classification of an EQ_CLOSURE / concrete NOT_EQ
    #: pair (``contradiction.ContradictionClassification``), when both are given
    contradiction: Any = None

    def __post_init__(self) -> None:
        if type(self.lifecycle_projection) is not VerifiedLifecycleProjection:
            raise TypeError("decision finalization requires FINAL lifecycle authority")
        # The unconditional lane accepts exactly these receipt types.  A
        # conditional (assumption-dependent) proof carries a different type and
        # is rejected here rather than falling through as a receipt whose kind
        # the outcome derivation happens not to recognise.
        for receipts, expected in (
            (self.decisive_proof_receipts, DecisiveProofReceipt),
            (self.terminal_timeout_receipts, TerminalTimeoutReceipt),
            (self.error_receipts, ErrorReceipt),
        ):
            for receipt in receipts:
                if type(receipt) is not expected:
                    raise TypeError(
                        "the unconditional decision accepts "
                        f"{expected.__name__} only: {type(receipt).__name__}"
                    )
        object.__setattr__(self, "decisive_proof_receipts", tuple(self.decisive_proof_receipts))
        object.__setattr__(self, "terminal_timeout_receipts", tuple(self.terminal_timeout_receipts))
        object.__setattr__(self, "error_receipts", tuple(self.error_receipts))


_DECISION_RECEIPT_FACTORY_TOKEN = object()
_DECISION_RECEIPT_CODEC_TOKEN = object()


@dataclass(frozen=True, init=False)
class DecisionReceipt:
    result_occurrence_id: str
    outcome: Outcome
    lifecycle_projection_digest: str
    authority_input_digest: str
    receipt_digest: str

    def __init__(
        self,
        result_occurrence_id: str,
        outcome: Outcome,
        lifecycle_projection_digest: str,
        authority_input_digest: str,
        receipt_digest: str,
        *,
        _factory_token: object = None,
    ) -> None:
        if _factory_token is not _DECISION_RECEIPT_FACTORY_TOKEN:
            raise ValueError("decision receipts are issued only by DecisionFinalizer")
        object.__setattr__(self, "result_occurrence_id", result_occurrence_id)
        object.__setattr__(self, "outcome", Outcome(outcome))
        object.__setattr__(self, "lifecycle_projection_digest", lifecycle_projection_digest)
        object.__setattr__(self, "authority_input_digest", authority_input_digest)
        object.__setattr__(self, "receipt_digest", receipt_digest)

    def validate(self) -> None:
        expected = authority_digest(
            {
                "result_occurrence_id": self.result_occurrence_id,
                "outcome": self.outcome.value,
                "lifecycle_projection_digest": self.lifecycle_projection_digest,
                "authority_input_digest": self.authority_input_digest,
            }
        )
        if expected != self.receipt_digest:
            raise ValueError("decision receipt digest mismatch")

    @classmethod
    def from_persisted(
        cls,
        *,
        result_occurrence_id: str,
        outcome: Outcome,
        lifecycle_projection_digest: str,
        authority_input_digest: str,
        receipt_digest: str,
        _codec_token: object = None,
    ) -> "DecisionReceipt":
        if _codec_token is not _DECISION_RECEIPT_CODEC_TOKEN:
            raise ValueError("persisted decision receipts require the strict codec")
        receipt = cls(
            result_occurrence_id,
            outcome,
            lifecycle_projection_digest,
            authority_input_digest,
            receipt_digest,
            _factory_token=_DECISION_RECEIPT_FACTORY_TOKEN,
        )
        receipt.validate()
        return receipt


@dataclass(frozen=True)
class DecisionFinalization:
    """One unconditional decision and the obligation-scope record it was derived with."""

    receipt: "DecisionReceipt"
    obligation_scope: ObligationScopeRecord
    #: Issue #344 (E5 PR-B): the classification the receipt applied (an EQ_CLOSURE /
    #: concrete pair), ``None`` otherwise; recorded next to the receipt
    #: (``contradiction.ContradictionRecord``) so a B2 / C UNKNOWN names why
    contradiction: Any = None


def finalize_decision(authority: FinalizationAuthority) -> DecisionReceipt:
    """The five-value decision (the receipt alone; see `finalize_decision_with_scope`)."""

    return finalize_decision_with_scope(authority).receipt


def finalize_decision_with_scope(authority: FinalizationAuthority) -> DecisionFinalization:
    """Derive the decision and the row-by-row obligation scope it used (Issue #325).

    Whether an active row blocks a side is answered by
    ``obligation_scope.evaluate_obligation_scope`` (the one blocking rule shared
    with the conditional finalizer).  Everything else -- receipt validation,
    the EQ/NOT_EQ conflict, TIMEOUT and ERROR -- is this finalizer's own rule.
    """

    projection = authority.lifecycle_projection
    malformed = authority.malformed_authority
    try:
        projection.validate()
    except (TypeError, ValueError):
        malformed = True
    if (
        projection.result_occurrence_id != authority.result_occurrence_id
        or any(
            row.result_occurrence_id != authority.result_occurrence_id
            for row in (*projection.c_active_base, *projection.q_open_base)
        )
    ):
        malformed = True
    for receipt in (
        *authority.decisive_proof_receipts,
        *authority.terminal_timeout_receipts,
        *authority.error_receipts,
    ):
        try:
            receipt.validate()
        except (TypeError, ValueError):
            malformed = True
        if (
            receipt.result_occurrence_id != authority.result_occurrence_id
            or receipt.lifecycle_projection_digest != projection.lifecycle_projection_digest
        ):
            malformed = True
    decisive_kinds = [receipt.proof_kind for receipt in authority.decisive_proof_receipts]
    if len(decisive_kinds) != len(set(decisive_kinds)):
        malformed = True
    if len(authority.terminal_timeout_receipts) > 1:
        malformed = True
    active = projection.c_active_base
    open_requirement_ids = {row.proof_requirement_id for row in projection.q_open_base}
    if authority.terminal_timeout_receipts and (
        authority.terminal_timeout_receipts[0].proof_requirement_id
        not in open_requirement_ids
    ):
        malformed = True
    has_eq = DecisiveProofKind.EQ_CLOSURE in decisive_kinds
    has_smt_not_eq = DecisiveProofKind.SAFE_COUNTEREXAMPLE in decisive_kinds
    has_concrete = DecisiveProofKind.CONCRETE_COUNTEREXAMPLE in decisive_kinds
    # Issue #344 (E5 PR-B): a concrete receipt carries its evidence's closure, and only
    # it does; a classification is given exactly for an EQ_CLOSURE / concrete pair
    from scripts.function_tracer_pcode.authority.decision.contradiction import (
        ContradictionClass,
        ContradictionClassification,
    )
    from scripts.function_tracer_pcode.core.fact_reliance import ReliesOn

    if has_concrete != (type(authority.concrete_reliance) is ReliesOn):
        malformed = True
    classification = authority.contradiction
    if classification is not None and (
        type(classification) is not ContradictionClassification or not (has_eq and has_concrete)
    ):
        malformed = True
        classification = None
    contradiction_applied = has_eq and has_concrete and not has_smt_not_eq
    if contradiction_applied and classification is None:
        # an EQ_CLOSURE / concrete pair with no classification is not compatible: C
        from scripts.function_tracer_pcode.authority.decision.contradiction import classify_contradiction_safely

        classification = classify_contradiction_safely(lambda: ())
    # the order of application (plan v2 §4.7, PR-B): (1) an SMT EQ / NOT_EQ pair is
    # ERROR (the SMT contract, unchanged); (2) an EQ_CLOSURE / concrete NOT_EQ pair is
    # the classification's: A ERROR, B1 the EQ stands (the concrete evidence does not
    # apply), B2 / C UNKNOWN; (3) an SMT and a concrete NOT_EQ together are no conflict.
    concrete_dropped = contradiction_applied and classification.klass is ContradictionClass.B1
    contradiction_error = contradiction_applied and classification.klass is ContradictionClass.A
    contradiction_unknown = contradiction_applied and classification.klass in (
        ContradictionClass.B2, ContradictionClass.C,
    )
    has_not_eq = has_smt_not_eq or (has_concrete and not concrete_dropped)
    conflict = (has_eq and has_smt_not_eq) or contradiction_error or (
        (has_eq or has_not_eq) and bool(authority.terminal_timeout_receipts)
    )
    # The SMT receipts rely on every fact, so every row whose decision_effect applies
    # to a side blocks it; the concrete receipt relies on its evidence's closure, and
    # whether a row blocks it is the lane's scope rule (a declaration not admitted for
    # the main lane blocks it: ``DECLARATION_NOT_ADMITTED_FOR_LANE``).
    try:
        evidence = tuple(
            scoped_evidence(
                receipt.proof_kind.value,
                receipt.receipt_digest,
                relies_on=(
                    authority.concrete_reliance
                    if receipt.proof_kind is DecisiveProofKind.CONCRETE_COUNTEREXAMPLE
                    else None
                ),
            )
            for receipt in authority.decisive_proof_receipts
            if receipt.proof_kind in (
                DecisiveProofKind.EQ_CLOSURE, DecisiveProofKind.SAFE_COUNTEREXAMPLE,
                DecisiveProofKind.CONCRETE_COUNTEREXAMPLE,
            )
            and not (concrete_dropped and receipt.proof_kind is DecisiveProofKind.CONCRETE_COUNTEREXAMPLE)
        )
    except (TypeError, ValueError):
        # A receipt that cannot even name itself already failed validate(); the
        # decision is ERROR and the record lists no evidence.
        malformed = True
        evidence = ()

    def _scope(items):
        return evaluate_obligation_scope(
            lane=Lane.UNCONDITIONAL,
            result_occurrence_id=authority.result_occurrence_id,
            lifecycle_projection_digest=projection.lifecycle_projection_digest,
            rows=active,
            evidence=items,
        )

    try:
        scope = _scope(evidence)
    except ValueError:
        # two rows of one cause judged differently: the projection is not a
        # projection of one lifecycle (ERROR); record the rows without evidence
        malformed = True
        scope = _scope(())
    if malformed or authority.error_receipts or conflict:
        outcome = Outcome.ERROR
    elif contradiction_unknown:
        # B2 / C: the two pieces of evidence are not shown to be about the same thing
        outcome = Outcome.UNKNOWN
    elif has_eq:
        outcome = (
            Outcome.EQUIVALENT if scope.side_decisive(DecisionSide.EQUIVALENCE)
            else Outcome.UNKNOWN
        )
    elif has_not_eq:
        outcome = (
            Outcome.NOT_EQ if scope.side_decisive(DecisionSide.DISEQUIVALENCE)
            else Outcome.UNKNOWN
        )
    elif authority.terminal_timeout_receipts:
        outcome = Outcome.TIMEOUT if active and projection.q_open_base else Outcome.ERROR
    elif active:
        outcome = Outcome.UNKNOWN
    else:
        outcome = Outcome.ERROR
    authority_input = {
        "result_occurrence_id": authority.result_occurrence_id,
        "lifecycle_projection_digest": projection.lifecycle_projection_digest,
        "decisive_receipt_digests": tuple(
            receipt.receipt_digest for receipt in authority.decisive_proof_receipts
        ),
        "terminal_timeout_receipt_digests": tuple(
            receipt.receipt_digest for receipt in authority.terminal_timeout_receipts
        ),
        "error_receipt_digests": tuple(
            receipt.receipt_digest for receipt in authority.error_receipts
        ),
        "malformed_authority": malformed,
    }
    if scope.bound_to_receipt:
        # Only a narrowed reliance can make the scope differ from the plain
        # decision_effect rule; the receipt then commits to the evaluation.
        authority_input["obligation_scope_digest"] = scope.record_digest
    if contradiction_applied:
        # Issue #344: the receipt commits to the classification it applied (absent
        # otherwise, so a decision without an EQ / concrete pair is unchanged)
        authority_input["contradiction_classification_digest"] = classification.digest
    input_digest = authority_digest(authority_input)
    receipt_digest = authority_digest(
        {
            "result_occurrence_id": authority.result_occurrence_id,
            "outcome": outcome.value,
            "lifecycle_projection_digest": projection.lifecycle_projection_digest,
            "authority_input_digest": input_digest,
        }
    )
    receipt = DecisionReceipt(
        authority.result_occurrence_id,
        outcome,
        projection.lifecycle_projection_digest,
        input_digest,
        receipt_digest,
        _factory_token=_DECISION_RECEIPT_FACTORY_TOKEN,
    )
    receipt.validate()
    return DecisionFinalization(receipt, scope, classification if contradiction_applied else None)
