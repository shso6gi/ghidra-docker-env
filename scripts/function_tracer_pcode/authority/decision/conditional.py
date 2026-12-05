"""Conditional (assumption-dependent) decision authority.

A conditional proof is never authority over the pair's outcome.  The five-value
``Outcome`` and the CLI exit code are read from the unconditional
``DecisionReceipt`` alone; the receipts issued here live in their own column and
carry the whole assumption set the conditional proof depended on.

Ownership follows the layering: the premise contract belongs to the proof layer
(``proof.assumptions``) and is imported downward here, so no new
``proof -> authority`` edge is created.  Nothing in this module can turn a
conditional proof into an unconditional one -- the unconditional finalizer
accepts exactly ``DecisiveProofReceipt`` and rejects every conditional receipt
by type.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Iterable, Mapping, Optional, Tuple

from scripts.function_tracer_pcode.authority.contracts import (
    Outcome,
    VerifiedLifecycleProjection,
    assert_deep_immutable,
    authority_digest,
    authority_identity_key,
    freeze_authority_value,
)
from scripts.function_tracer_pcode.authority.decision.decision import DecisionReceipt
from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
    DecisionSide,
    Lane,
    ObligationScopeRecord,
    evaluate_obligation_scope,
    scoped_evidence,
)
from scripts.function_tracer_pcode.core.fact_reliance import ReliesOn
from scripts.function_tracer_pcode.proof.assumptions import (
    AssumptionKind,
    AssumptionPremise,
)


class ConditionalDecisiveProofKind(str, Enum):
    CONDITIONAL_EQ_CLOSURE = "CONDITIONAL_EQ_CLOSURE"
    CONDITIONAL_SAFE_COUNTEREXAMPLE = "CONDITIONAL_SAFE_COUNTEREXAMPLE"
    # Issue #18: two runs of the binaries on corresponding inputs returned
    # different values (``proof.concrete_counterexample``).
    CONDITIONAL_CONCRETE_COUNTEREXAMPLE = "CONDITIONAL_CONCRETE_COUNTEREXAMPLE"


#: The conditional proof kinds that establish NOT_EQ.
CONDITIONAL_NOT_EQ_PROOF_KINDS = frozenset({
    ConditionalDecisiveProofKind.CONDITIONAL_SAFE_COUNTEREXAMPLE,
    ConditionalDecisiveProofKind.CONDITIONAL_CONCRETE_COUNTEREXAMPLE,
})


def canonical_assumption_dependencies(
    premises: Iterable[AssumptionPremise],
) -> Tuple[AssumptionPremise, ...]:
    """Return the assumption set in a deterministic, digest-ordered form.

    The premises are frozen and checked with the existing authority
    immutability contract, de-duplicated, and ordered by their own digest, so
    the receipt digest does not depend on the order the proof happened to
    collect them in.
    """
    frozen = freeze_authority_value(tuple(premises))
    ordered = []
    seen = set()
    for premise in frozen:
        if type(premise) is not AssumptionPremise:
            raise TypeError(
                "conditional receipts carry proof-owned AssumptionPremise only: "
                f"{type(premise).__name__}"
            )
        assert_deep_immutable(premise)
        # 同じ premise かは authority の厳密な identity で決める（digest の衝突・型を落とす preimage の
        # 一致で別の premise を落とさない: #218 PR-D）。並びは従来どおり digest の順
        identity = authority_identity_key(premise)
        if identity in seen:
            continue
        seen.add(identity)
        ordered.append(((authority_digest(premise), len(ordered)), premise))
    return tuple(premise for _order, premise in sorted(ordered, key=lambda item: item[0]))


def assumption_dependencies_digest(premises: Iterable[AssumptionPremise]) -> str:
    """Digest one canonical assumption set."""
    return authority_digest(canonical_assumption_dependencies(premises))


@dataclass(frozen=True)
class ConditionalDecisiveProofReceipt:
    """One decisive proof that holds only under its assumption dependencies."""

    result_occurrence_id: str
    lifecycle_projection_digest: str
    proof_kind: ConditionalDecisiveProofKind
    proof_artifact_digest: str
    assumption_dependencies: Tuple[AssumptionPremise, ...]
    assumption_set_digest: str
    receipt_digest: str

    @classmethod
    def create(
        cls,
        *,
        result_occurrence_id: str,
        lifecycle_projection_digest: str,
        proof_kind: ConditionalDecisiveProofKind,
        proof_artifact_digest: str,
        assumption_dependencies: Iterable[AssumptionPremise],
    ) -> "ConditionalDecisiveProofReceipt":
        dependencies = canonical_assumption_dependencies(assumption_dependencies)
        if not dependencies:
            raise ValueError("a conditional proof receipt requires assumption dependencies")
        kind = ConditionalDecisiveProofKind(proof_kind)
        digest = authority_digest(dependencies)
        payload = {
            "result_occurrence_id": result_occurrence_id,
            "lifecycle_projection_digest": lifecycle_projection_digest,
            "proof_kind": kind.value,
            "proof_artifact_digest": proof_artifact_digest,
            "assumption_set_digest": digest,
        }
        return cls(
            result_occurrence_id,
            lifecycle_projection_digest,
            kind,
            proof_artifact_digest,
            dependencies,
            digest,
            authority_digest(payload),
        )

    def validate(self) -> None:
        if not self.assumption_dependencies:
            raise ValueError("conditional proof receipt lost its assumption dependencies")
        expected = ConditionalDecisiveProofReceipt.create(
            result_occurrence_id=self.result_occurrence_id,
            lifecycle_projection_digest=self.lifecycle_projection_digest,
            proof_kind=self.proof_kind,
            proof_artifact_digest=self.proof_artifact_digest,
            assumption_dependencies=self.assumption_dependencies,
        )
        if expected != self or not self.proof_artifact_digest:
            raise ValueError("invalid conditional decisive proof receipt")
        assert_deep_immutable(self)


@dataclass(frozen=True)
class ConditionalFinalizationAuthority:
    """The inputs of one conditional lane run.

    ``assumption_set`` is the conditional view's whole assumption set.  Issue
    #20 does not minimize dependencies, so every decisive receipt must depend
    on exactly this set; a receipt that carries a smaller set is malformed.
    """

    result_occurrence_id: str
    unconditional_decision: DecisionReceipt
    lifecycle_projection: VerifiedLifecycleProjection
    assumption_set: Tuple[AssumptionPremise, ...]
    conditional_decisive_proof_receipts: Tuple[ConditionalDecisiveProofReceipt, ...] = ()
    malformed_authority: bool = False
    #: What the concrete counterexample relied on (Issue #325).  ``None`` = the
    #: producer recorded nothing, i.e. every fact.  The SMT kinds always rely on
    #: every fact, whatever is passed here.
    concrete_reliance: Optional[ReliesOn] = None
    #: Issue #344 (E5 PR-B): the classification of a conditional EQ closure / concrete
    #: NOT_EQ pair (``contradiction.ContradictionClassification``), recorded whenever
    #: both are decisive; ``apply_contradiction`` (the promotion setting on) makes it
    #: decide the column, otherwise the pair is ERROR as before (Q2 = (a))
    contradiction: Any = None
    apply_contradiction: bool = False

    def __post_init__(self) -> None:
        if self.concrete_reliance is not None and type(self.concrete_reliance) is not ReliesOn:
            raise TypeError("a concrete reliance is an exact ReliesOn")
        if type(self.apply_contradiction) is not bool:
            raise TypeError("apply_contradiction is an exact bool")
        if type(self.unconditional_decision) is not DecisionReceipt:
            raise TypeError("the conditional lane requires the unconditional DecisionReceipt")
        if type(self.lifecycle_projection) is not VerifiedLifecycleProjection:
            raise TypeError("conditional finalization requires FINAL lifecycle authority")
        for receipt in self.conditional_decisive_proof_receipts:
            if type(receipt) is not ConditionalDecisiveProofReceipt:
                raise TypeError(
                    "the conditional lane collects ConditionalDecisiveProofReceipt only: "
                    f"{type(receipt).__name__}"
                )
        assumption_set = canonical_assumption_dependencies(self.assumption_set)
        if not assumption_set:
            raise ValueError("a conditional lane requires a non-empty assumption set")
        object.__setattr__(self, "assumption_set", assumption_set)
        object.__setattr__(
            self,
            "conditional_decisive_proof_receipts",
            tuple(self.conditional_decisive_proof_receipts),
        )


_CONDITIONAL_DECISION_FACTORY_TOKEN = object()
_CONDITIONAL_DECISION_CODEC_TOKEN = object()


@dataclass(frozen=True, init=False)
class ConditionalDecisionReceipt:
    """The conditional column of one pair, bound to its unconditional decision."""

    result_occurrence_id: str
    conditional_outcome: Outcome
    unconditional_outcome: Outcome
    unconditional_receipt_digest: str
    lifecycle_projection_digest: str
    assumption_set_digest: str
    assumption_set: Tuple[AssumptionPremise, ...]
    authority_input_digest: str
    receipt_digest: str

    def __init__(
        self,
        result_occurrence_id: str,
        conditional_outcome: Outcome,
        unconditional_outcome: Outcome,
        unconditional_receipt_digest: str,
        lifecycle_projection_digest: str,
        assumption_set_digest: str,
        assumption_set: Iterable[AssumptionPremise],
        authority_input_digest: str,
        receipt_digest: str,
        *,
        _factory_token: object = None,
    ) -> None:
        if _factory_token is not _CONDITIONAL_DECISION_FACTORY_TOKEN:
            raise ValueError(
                "conditional decision receipts are issued only by finalize_conditional_decision"
            )
        object.__setattr__(self, "result_occurrence_id", result_occurrence_id)
        object.__setattr__(self, "conditional_outcome", Outcome(conditional_outcome))
        object.__setattr__(self, "unconditional_outcome", Outcome(unconditional_outcome))
        object.__setattr__(self, "unconditional_receipt_digest", unconditional_receipt_digest)
        object.__setattr__(self, "lifecycle_projection_digest", lifecycle_projection_digest)
        object.__setattr__(self, "assumption_set_digest", assumption_set_digest)
        # Stored exactly as given: canonicality is checked, never imposed, so a
        # persisted set that repeats or reorders a premise cannot validate.
        object.__setattr__(self, "assumption_set", tuple(assumption_set))
        object.__setattr__(self, "authority_input_digest", authority_input_digest)
        object.__setattr__(self, "receipt_digest", receipt_digest)

    def is_decisive(self) -> bool:
        return self.conditional_outcome in (Outcome.EQUIVALENT, Outcome.NOT_EQ)

    def validate(self) -> None:
        expected = authority_digest(
            {
                "result_occurrence_id": self.result_occurrence_id,
                "conditional_outcome": self.conditional_outcome.value,
                "unconditional_outcome": self.unconditional_outcome.value,
                "unconditional_receipt_digest": self.unconditional_receipt_digest,
                "lifecycle_projection_digest": self.lifecycle_projection_digest,
                "assumption_set_digest": self.assumption_set_digest,
                "authority_input_digest": self.authority_input_digest,
            }
        )
        if expected != self.receipt_digest:
            raise ValueError("conditional decision receipt digest mismatch")
        if self.unconditional_outcome is not Outcome.UNKNOWN and self.is_decisive():
            raise ValueError("a conditional decision cannot follow an unconditional decision")
        if not self.assumption_set:
            raise ValueError("a conditional decision receipt requires its assumption set")
        # The premises carried here are the ones the digest names: a repeated,
        # reordered or edited set does not reproduce it and is refused.
        if self.assumption_set != canonical_assumption_dependencies(self.assumption_set):
            raise ValueError("conditional decision assumption set is not canonical")
        if authority_digest(self.assumption_set) != self.assumption_set_digest:
            raise ValueError("conditional decision assumption set digest mismatch")

    @classmethod
    def from_persisted(
        cls,
        *,
        result_occurrence_id: str,
        conditional_outcome: Outcome,
        unconditional_outcome: Outcome,
        unconditional_receipt_digest: str,
        lifecycle_projection_digest: str,
        assumption_set_digest: str,
        assumption_set: Iterable[AssumptionPremise],
        authority_input_digest: str,
        receipt_digest: str,
        _codec_token: object = None,
    ) -> "ConditionalDecisionReceipt":
        if _codec_token is not _CONDITIONAL_DECISION_CODEC_TOKEN:
            raise ValueError("persisted conditional decision receipts require the strict codec")
        receipt = cls(
            result_occurrence_id,
            conditional_outcome,
            unconditional_outcome,
            unconditional_receipt_digest,
            lifecycle_projection_digest,
            assumption_set_digest,
            assumption_set,
            authority_input_digest,
            receipt_digest,
            _factory_token=_CONDITIONAL_DECISION_FACTORY_TOKEN,
        )
        receipt.validate()
        return receipt


CONDITIONAL_DECISION_RECEIPT_FIELDS = frozenset({
    "result_occurrence_id", "conditional_outcome", "unconditional_outcome",
    "unconditional_receipt_digest", "lifecycle_projection_digest",
    "assumption_set_digest", "assumption_set", "authority_input_digest",
    "receipt_digest",
})


def _json_payload_value(value: Any) -> Any:
    """Render one premise payload level with JSON containers only.

    ``canonical_value`` maps a tuple and a list to the same canonical form, so
    this changes no digest; it only makes the in-memory payload identical to
    what comes back out of a JSON file.
    """
    if isinstance(value, tuple):
        return [_json_payload_value(item) for item in value]
    return value


def assumption_premise_payload(premise: AssumptionPremise) -> dict:
    """Return the strict public representation of one proof premise."""
    if type(premise) is not AssumptionPremise:
        raise TypeError(
            f"assumption payloads carry AssumptionPremise only: {type(premise).__name__}"
        )
    return {
        "kind": premise.kind.value,
        "subject": premise.subject,
        "payload": _json_payload_value(premise.payload),
        "schema_version": premise.schema_version,
    }


def assumption_premise_from_payload(payload: Any) -> AssumptionPremise:
    """Rebuild one persisted premise; the proof layer re-checks its shape."""
    if not isinstance(payload, Mapping) or set(payload) != {
        "kind", "subject", "payload", "schema_version",
    }:
        raise ValueError("serialized assumption premise shape is invalid")
    for name in ("kind", "subject"):
        if type(payload[name]) is not str or not payload[name]:
            raise TypeError(f"assumption premise field {name} must be a non-empty exact str")
    if type(payload["schema_version"]) is not int:
        raise TypeError("assumption premise schema version must be an exact int")
    if not isinstance(payload["payload"], (list, tuple)):
        raise TypeError("assumption premise payload must be a sequence of pairs")
    return AssumptionPremise(
        kind=AssumptionKind(payload["kind"]),
        subject=payload["subject"],
        payload=payload["payload"],
        schema_version=payload["schema_version"],
    )


def assumption_set_payload(premises: Iterable[AssumptionPremise]) -> list:
    return [assumption_premise_payload(premise) for premise in premises]


#: receipt の契約（Issue #22 PR-22-D）: conditional receipt が運ぶ仮定の数と、premise 1 つの JSON
#: byte の上限。**receipt の表現の上限**（出力 schema の headroom の根拠）で、証明の能力の上限では
#: ない。固定の parameter で、実行時に catalog を読まない（catalog の欠け・破損で全 pair の出力を
#: 止めない）。値の根拠は今の catalog の形の見積もり — 名前（canonical 名と alias 名）の数 ×
#: external import の provenance の種類 × 2 binary = 528 件（binary 1 つが名前 1 つに external を
#: 1 つ持つ形。1 binary に同じ名前の external が複数あれば超え得る）、binary 由来の名前を
#: `PREMISE_BINARY_LABEL_MAX_CHARS` 字・最悪の escape にした premise = 10,080 B — を 64 件・1 KiB の
#: 単位へ切り上げた値。見積もりは `tests/unit/test_issue20_prb3_conditional_lane.py` が catalog から
#: 求め、上限を超えると落ちる（catalog が育ったら上限と headroom を決め直す）。上限を超える集合は
#: receipt にしない（lane は fail closed、発行する側も拒む。検証は構造だけ）。
MAX_ASSUMPTION_PREMISES = 576
ASSUMPTION_PREMISE_MAX_BYTES = 10_240
#: 見積もりに使う binary 由来の名前（library 名・external の名前）1 つの文字数（receipt の契約の
#: 根拠の parameter。長い名前の premise は `ASSUMPTION_PREMISE_MAX_BYTES` で拒まれる）
PREMISE_BINARY_LABEL_MAX_CHARS = 256
#: external function の名前の数（original imported name と自身の名前。`_external_symbol_names`）
_EXTERNAL_SYMBOL_NAME_COUNT = 2
#: `conditional_decision_receipt_payload` の固定長の member（id・digest・語彙）。`assumption_set` 以外
CONDITIONAL_RECEIPT_FIXED_FIELDS = (
    "result_occurrence_id", "conditional_outcome", "unconditional_outcome",
    "unconditional_receipt_digest", "lifecycle_projection_digest", "assumption_set_digest",
    "authority_input_digest", "receipt_digest",
)


def assumption_premise_max_bytes() -> int:
    """premise 1 つの JSON byte の上限（receipt の契約の固定の parameter）。"""

    return ASSUMPTION_PREMISE_MAX_BYTES


def max_assumption_premises() -> int:
    """conditional receipt が運ぶ仮定の数の上限（**表現の上限**。証明の能力の上限ではない）。"""

    return MAX_ASSUMPTION_PREMISES


def assumption_set_receipt_bound_violation(premises: Tuple[AssumptionPremise, ...]) -> Any:
    """仮定の集合が receipt の上限を超えるなら理由（超えなければ `None`）。

    数を先に比べ、1 つずつの大きさは上限の中でだけ数える（上限を超えた premise を書き切らない）。
    lane はこれを receipt を発行する **前** に確かめ、超えれば receipt を作らない（fail closed。
    確定後に出力の契約違反で ERROR にしない）。
    """
    from scripts.function_tracer_pcode.core.json_encoding import JsonBudgetExhausted, RESULT_JSON_POLICY

    count = len(premises)
    limit = max_assumption_premises()
    if count > limit:
        return f"assumption_set has {count} premises (> {limit})"
    premise_limit = assumption_premise_max_bytes()
    for index, premise in enumerate(premises):
        if type(premise) is not AssumptionPremise:
            raise TypeError(f"assumption sets carry AssumptionPremise only: {type(premise).__name__}")
        # 書く形（`assumption_premise_payload`）と同じ byte を、payload を写さずに上限の中で数える
        # （tuple と list は同じ JSON の配列。上限を超える premise の payload を先に組み立てない）
        shape = {
            "kind": premise.kind.value,
            "subject": premise.subject,
            "payload": premise.payload,
            "schema_version": premise.schema_version,
        }
        try:
            RESULT_JSON_POLICY.measure(shape, max_bytes=premise_limit)
        except JsonBudgetExhausted:
            return f"assumption premise {index} exceeds {premise_limit} bytes"
    return None


def assumption_set_from_payload(payload: Any) -> Tuple[AssumptionPremise, ...]:
    """Rebuild a persisted assumption set exactly as it was written.

    The premises are *not* re-canonicalized here: a persisted set that repeats
    or reorders a premise must fail the receipt's canonicality check rather
    than be silently normalized into a valid one.
    """
    if not isinstance(payload, (list, tuple)):
        raise ValueError("serialized assumption set must be a JSON array")
    return tuple(assumption_premise_from_payload(item) for item in payload)


def conditional_decision_receipt_payload(receipt: Any) -> dict:
    """Return the strict public representation of one conditional receipt.

    The payload repeats the unconditional outcome and the receipt digest the
    conditional decision was issued against, so every consumer can re-check the
    join instead of trusting the column it is printed next to.
    """
    if type(receipt) is not ConditionalDecisionReceipt:
        raise TypeError("the conditional column requires an exact ConditionalDecisionReceipt")
    receipt.validate()
    return {
        "result_occurrence_id": receipt.result_occurrence_id,
        "conditional_outcome": receipt.conditional_outcome.value,
        "unconditional_outcome": receipt.unconditional_outcome.value,
        "unconditional_receipt_digest": receipt.unconditional_receipt_digest,
        "lifecycle_projection_digest": receipt.lifecycle_projection_digest,
        "assumption_set_digest": receipt.assumption_set_digest,
        # The premises themselves travel with the decision, so a reader of the
        # final artifact alone can say what the conditional result assumed.
        "assumption_set": assumption_set_payload(receipt.assumption_set),
        "authority_input_digest": receipt.authority_input_digest,
        "receipt_digest": receipt.receipt_digest,
    }


def conditional_decision_receipt_from_payload(payload: Any) -> ConditionalDecisionReceipt:
    """Rebuild one persisted conditional receipt through its own validation.

    Every consumer of a serialized conditional column goes through here, so the
    digest check is the receipt's own ``validate()`` and no second, weaker
    verification exists anywhere.
    """
    if not isinstance(payload, Mapping) or set(payload) != set(
        CONDITIONAL_DECISION_RECEIPT_FIELDS
    ):
        raise ValueError("serialized conditional decision receipt shape is invalid")
    for name in CONDITIONAL_DECISION_RECEIPT_FIELDS - {
        "conditional_outcome", "unconditional_outcome", "assumption_set",
    }:
        if type(payload[name]) is not str or not payload[name]:
            raise TypeError(
                f"conditional decision receipt field {name} must be a non-empty exact string"
            )
    return ConditionalDecisionReceipt.from_persisted(
        **{
            **payload,
            "conditional_outcome": Outcome(payload["conditional_outcome"]),
            "unconditional_outcome": Outcome(payload["unconditional_outcome"]),
            "assumption_set": assumption_set_from_payload(payload["assumption_set"]),
        },
        _codec_token=_CONDITIONAL_DECISION_CODEC_TOKEN,
    )


def validate_conditional_decision_join(
    receipt: ConditionalDecisionReceipt,
    *,
    result_occurrence_id: str,
    unconditional_outcome: Outcome,
    unconditional_receipt_digest: str,
) -> None:
    """Bind one conditional receipt to the exact unconditional decision it followed.

    A conditional receipt is only ever meaningful next to its own pair's
    unconditional decision: a receipt from another pair, or one issued against
    a different ``DecisionReceipt`` of the same pair, is rejected rather than
    reported in the conditional column of whatever it was pasted into.
    """
    if type(receipt) is not ConditionalDecisionReceipt:
        raise TypeError("the conditional join requires an exact ConditionalDecisionReceipt")
    receipt.validate()
    if receipt.result_occurrence_id != result_occurrence_id:
        raise ValueError("conditional receipt belongs to a different pair")
    if receipt.unconditional_receipt_digest != unconditional_receipt_digest:
        raise ValueError("conditional receipt joins a different DecisionReceipt")
    if receipt.unconditional_outcome is not Outcome(unconditional_outcome):
        raise ValueError("conditional receipt contradicts the unconditional outcome")


@dataclass(frozen=True)
class ConditionalDecisionFinalization:
    """One conditional decision and the obligation-scope record it was derived with."""

    receipt: "ConditionalDecisionReceipt"
    obligation_scope: ObligationScopeRecord
    #: Issue #344: the classification of a conditional EQ / concrete NOT_EQ pair, when
    #: there was one (recorded off; applied on), and whether it decided the column
    contradiction: Any = None
    contradiction_applied: bool = False


def finalize_conditional_decision(
    authority: ConditionalFinalizationAuthority,
) -> ConditionalDecisionReceipt:
    """The conditional column (the receipt alone; see `finalize_conditional_decision_with_scope`)."""

    return finalize_conditional_decision_with_scope(authority).receipt


def finalize_conditional_decision_with_scope(
    authority: ConditionalFinalizationAuthority,
) -> ConditionalDecisionFinalization:
    """Derive the conditional column from one conditional lane bundle.

    Whether an active row of the lane projection blocks a side is answered by
    the shared ``obligation_scope`` rule (Issue #325); the lane's own adoption
    rule -- unconditional UNKNOWN, the join, the whole assumption set -- stays
    here.

    The lane runs only after an unconditional ``UNKNOWN``; every other
    unconditional outcome, a broken join, or a receipt that depends on less
    than the whole assumption set is malformed and yields ``ERROR`` in the
    conditional column.  The unconditional decision is never touched.
    """
    over_bound = assumption_set_receipt_bound_violation(tuple(authority.assumption_set))
    if over_bound is not None:
        # receipt の契約の外の集合は発行しない（lane は発行の前に確かめて fail closed にする）。
        # 検証（`validate`）は構造だけを見る: 契約より前に永続化した receipt の読み手を止めない
        raise ValueError(f"conditional decision receipt exceeds its contract: {over_bound}")
    projection = authority.lifecycle_projection
    unconditional = authority.unconditional_decision
    malformed = authority.malformed_authority
    try:
        projection.validate()
        unconditional.validate()
    except (TypeError, ValueError):
        malformed = True
    if (
        projection.result_occurrence_id != authority.result_occurrence_id
        or unconditional.result_occurrence_id != authority.result_occurrence_id
        or any(
            row.result_occurrence_id != authority.result_occurrence_id
            for row in (*projection.c_active_base, *projection.q_open_base)
        )
    ):
        malformed = True
    if unconditional.outcome is not Outcome.UNKNOWN:
        # The lane must not start after a decided pair; refuse to claim anything.
        malformed = True
    set_digest = authority_digest(authority.assumption_set)
    for receipt in authority.conditional_decisive_proof_receipts:
        try:
            receipt.validate()
        except (TypeError, ValueError):
            malformed = True
            continue
        if (
            receipt.result_occurrence_id != authority.result_occurrence_id
            or receipt.lifecycle_projection_digest != projection.lifecycle_projection_digest
            or receipt.assumption_set_digest != set_digest
            or receipt.assumption_dependencies != authority.assumption_set
        ):
            malformed = True
    kinds = [receipt.proof_kind for receipt in authority.conditional_decisive_proof_receipts]
    if len(kinds) != len(set(kinds)):
        malformed = True
    has_eq = ConditionalDecisiveProofKind.CONDITIONAL_EQ_CLOSURE in kinds
    has_smt_not_eq = ConditionalDecisiveProofKind.CONDITIONAL_SAFE_COUNTEREXAMPLE in kinds
    has_concrete = ConditionalDecisiveProofKind.CONDITIONAL_CONCRETE_COUNTEREXAMPLE in kinds
    has_not_eq = has_smt_not_eq or has_concrete
    # Issue #344 (E5 PR-B): a conditional EQ closure and a concrete NOT_EQ (and no SMT
    # NOT_EQ, whose pair with an EQ stays ERROR) are classified; the class decides the
    # column only with the setting on, otherwise it is recorded and the pair is ERROR
    from scripts.function_tracer_pcode.authority.decision.contradiction import (
        ContradictionClass,
        ContradictionClassification,
        classify_contradiction_safely,
    )

    classification = authority.contradiction
    if classification is not None and type(classification) is not ContradictionClassification:
        malformed = True
        classification = None
    eq_concrete_pair = has_eq and has_concrete and not has_smt_not_eq
    if eq_concrete_pair and classification is None:
        classification = classify_contradiction_safely(lambda: ())
    if not eq_concrete_pair:
        classification = None
    contradiction_applied = eq_concrete_pair and authority.apply_contradiction
    concrete_dropped = contradiction_applied and classification.klass is ContradictionClass.B1
    contradiction_error = contradiction_applied and classification.klass is ContradictionClass.A
    contradiction_unknown = contradiction_applied and classification.klass in (
        ContradictionClass.B2, ContradictionClass.C,
    )
    if concrete_dropped:
        has_not_eq = has_smt_not_eq
    active = projection.c_active_base
    try:
        evidence = tuple(
            scoped_evidence(
                receipt.proof_kind.value,
                receipt.receipt_digest,
                relies_on=(
                    authority.concrete_reliance
                    if receipt.proof_kind is ConditionalDecisiveProofKind.CONDITIONAL_CONCRETE_COUNTEREXAMPLE
                    else None
                ),
            )
            for receipt in authority.conditional_decisive_proof_receipts
            if isinstance(receipt.proof_kind, ConditionalDecisiveProofKind)
            and not (
                concrete_dropped
                and receipt.proof_kind is ConditionalDecisiveProofKind.CONDITIONAL_CONCRETE_COUNTEREXAMPLE
            )
        )
    except (TypeError, ValueError):
        # A receipt that cannot name itself already failed validate() (ERROR).
        malformed = True
        evidence = ()

    def _scope(items):
        return evaluate_obligation_scope(
            lane=Lane.CONDITIONAL,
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
    if malformed or contradiction_error or (has_eq and has_not_eq and not contradiction_applied):
        conditional_outcome = Outcome.ERROR
    elif contradiction_unknown:
        conditional_outcome = Outcome.UNKNOWN
    elif has_eq:
        conditional_outcome = (
            Outcome.EQUIVALENT if scope.side_decisive(DecisionSide.EQUIVALENCE)
            else Outcome.UNKNOWN
        )
    elif has_not_eq:
        conditional_outcome = (
            Outcome.NOT_EQ if scope.side_decisive(DecisionSide.DISEQUIVALENCE)
            else Outcome.UNKNOWN
        )
    else:
        conditional_outcome = Outcome.UNKNOWN
    authority_input = {
        "result_occurrence_id": authority.result_occurrence_id,
        "lifecycle_projection_digest": projection.lifecycle_projection_digest,
        "unconditional_receipt_digest": unconditional.receipt_digest,
        "assumption_set_digest": set_digest,
        "conditional_receipt_digests": tuple(
            receipt.receipt_digest
            for receipt in authority.conditional_decisive_proof_receipts
        ),
        "malformed_authority": malformed,
    }
    if scope.bound_to_receipt:
        authority_input["obligation_scope_digest"] = scope.record_digest
    if contradiction_applied:
        # Issue #344: the receipt commits to the classification it applied (only on)
        authority_input["contradiction_classification_digest"] = classification.digest
    input_digest = authority_digest(authority_input)
    receipt_digest = authority_digest(
        {
            "result_occurrence_id": authority.result_occurrence_id,
            "conditional_outcome": conditional_outcome.value,
            "unconditional_outcome": unconditional.outcome.value,
            "unconditional_receipt_digest": unconditional.receipt_digest,
            "lifecycle_projection_digest": projection.lifecycle_projection_digest,
            "assumption_set_digest": set_digest,
            "authority_input_digest": input_digest,
        }
    )
    receipt = ConditionalDecisionReceipt(
        authority.result_occurrence_id,
        conditional_outcome,
        unconditional.outcome,
        unconditional.receipt_digest,
        projection.lifecycle_projection_digest,
        set_digest,
        authority.assumption_set,
        input_digest,
        receipt_digest,
        _factory_token=_CONDITIONAL_DECISION_FACTORY_TOKEN,
    )
    receipt.validate()
    return ConditionalDecisionFinalization(receipt, scope, classification, contradiction_applied)
