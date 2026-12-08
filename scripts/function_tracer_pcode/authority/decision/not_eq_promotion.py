"""The promotion of a concrete counterexample to the main verdict (Issue #344, E5 PR-B; plan v2 §4.4).

Default **off**.  With the setting on, the concrete evidence the producer R
recorded in the sealed stream (one ``CONCRETE_EVIDENCE_RECORDED`` event) may
become a ``CONCRETE_COUNTEREXAMPLE`` receipt of the main decision, and only
when every condition the contract version requires is ``ESTABLISHED``.  Off,
nothing here runs and the main decision is the stream's alone.

* ``judge_main_promotion`` -- the one rule: off is ``NOT_EVALUATED``; on, the
  record's conditions against ``PROMOTION_REQUIRED_CONDITIONS[version]`` (the
  single requirement set, PR-A's conditions included) and its residual
  assumptions against ``RESIDUAL_ASSUMPTION_COVERAGE``; anything missing,
  unknown or unreadable is ``REFUSED`` (fail closed), never an exception.
* ``ConcretePromotionAuthority`` -- what the judgment read and said: the R
  artifact, its evidence record, the research premise manifest, the
  declarations that spared (or would spare) its rows in the main lane, whether
  EQ-side evidence stands in the stream, the recorded inputs and conditions,
  and the judgment.  It is derived after the stream is sealed and before the
  decision, by pure functions of the stream, the lifecycle projection, the
  registry and the manifest; the canonical result carries it and
  ``verify_promotion_authority`` derives it again on replay.
* The receipt it yields names the evidence record (``record_digest``) as its
  artifact; the R event keeps no ``decision_effect`` and the reducer is
  unchanged (E3's rebinding check of the six decision digests holds).

The order of application and the reach (PR-B):

1. ``NO_EQ_SIDE_EVIDENCE`` is a required condition: any ``EQ_CLOSURE`` event of
   the stream -- decisive or blocked -- refuses promotion.  So under contract v1
   a promoted concrete receipt never meets an EQ_CLOSURE receipt in the main
   finalizer, and the contradiction classification of the main lane is
   unreachable in production (the finalizer still applies it if both are given:
   ``decision.finalize_decision_with_scope``).
2. ``PROMOTED`` makes the concrete evidence an **adoption candidate** (a receipt);
   whether it is **decisive** is the main lane's scope rule: a row its reliance
   meets, or one spared only by a declaration not admitted for the main lane,
   blocks it, and the decision stays UNKNOWN.
3. R runs only on a pair whose provisional decision is UNKNOWN (D3), so a
   promotion never meets a decisive SMT verdict of its own pair in production.

Promotion and the contradiction classification are separate rules: this module
never imports ``contradiction`` (and the reverse holds).
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from scripts.function_tracer_pcode.authority.contracts import authority_digest
from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
    NOT_EQ_CONTRACT_VERSION,
    PROMOTION_REQUIRED_CONDITIONS,
    ConditionState,
    ContractFamily,
    NotEqContractCondition,
    assess_conditions,
    concrete_inputs,
    residual_coverage,
)

#: v2 (Issue #348 PR-B): the authority carries the result's execution binding fact,
#: from which the record's PREMISE_MANIFEST_IN_IDENTITY condition is assessed.
PROMOTION_AUTHORITY_SCHEMA = "concrete-promotion-authority-v2"
#: The proof kind name the recorded inputs of a promoted record carry.
CONCRETE_PROOF_KIND = "CONCRETE_COUNTEREXAMPLE"


class PromotionSetting(str, Enum):
    OFF = "off"
    ON = "on"


class PromotionState(str, Enum):
    NOT_EVALUATED = "NOT_EVALUATED"
    PROMOTED = "PROMOTED"
    REFUSED = "REFUSED"


class PromotionRefusal(str, Enum):
    #: a required condition is not ESTABLISHED (``missing`` names them)
    CONDITIONS_UNESTABLISHED = "CONDITIONS_UNESTABLISHED"
    #: a residual assumption no required condition covers (``missing`` names it)
    UNCOVERED_RESIDUAL_ASSUMPTION = "UNCOVERED_RESIDUAL_ASSUMPTION"
    #: the contract version has no requirement set
    UNKNOWN_CONTRACT_VERSION = "UNKNOWN_CONTRACT_VERSION"
    #: only a concrete counterexample is promoted
    NOT_CONCRETE = "NOT_CONCRETE"
    #: the record's conditions could not be read (unknown condition / state)
    BASIS_UNREADABLE = "BASIS_UNREADABLE"
    #: the judgment or the derivation of its inputs failed (contained)
    PROMOTION_JUDGMENT_FAILED = "promotion_judgment_failed"
    #: the main contract record of the promoted evidence could not be built (checked
    #: before the decision: the record written after it is the same function of the
    #: same inputs, so a NOT_EQ is never issued without a contract record it can carry)
    CONTRACT_RECORD_UNBUILDABLE = "CONTRACT_RECORD_UNBUILDABLE"
    #: that contract column would exceed ``NOT_EQ_CONTRACT_MAX_BYTES``
    CONTRACT_RECORD_OVER_BOUND = "CONTRACT_RECORD_OVER_BOUND"


@dataclass(frozen=True)
class PromotionJudgment:
    state: PromotionState
    refusal: Optional[PromotionRefusal] = None
    missing: Tuple[str, ...] = ()

    def to_json(self) -> Dict[str, Any]:
        return {
            "state": self.state.value,
            "refusal": None if self.refusal is None else self.refusal.value,
            "missing": list(self.missing),
        }

    @classmethod
    def from_json(cls, payload: Any) -> "PromotionJudgment":
        if not isinstance(payload, Mapping) or set(payload) != {"state", "refusal", "missing"}:
            raise ValueError("a promotion judgment carries exactly state, refusal and missing")
        state = PromotionState(payload["state"])
        refusal = None if payload["refusal"] is None else PromotionRefusal(payload["refusal"])
        missing = tuple(payload["missing"])
        if (state is PromotionState.REFUSED) != (refusal is not None):
            raise ValueError("a refused judgment, and only it, names its refusal")
        if any(type(item) is not str or not item for item in missing):
            raise ValueError("a judgment's missing items are names")
        return cls(state, refusal, missing)


def judge_main_promotion(
    *,
    setting: PromotionSetting,
    contract_version: Any,
    family: Any,
    conditions: Any,
    residual_assumptions: Any,
) -> PromotionJudgment:
    """The promotion judgment (pure; never raises: a failure is ``REFUSED``)."""

    try:
        setting = PromotionSetting(setting)
        if setting is PromotionSetting.OFF:
            return PromotionJudgment(PromotionState.NOT_EVALUATED)
        required = PROMOTION_REQUIRED_CONDITIONS.get(contract_version)
        if required is None:
            return PromotionJudgment(PromotionState.REFUSED, PromotionRefusal.UNKNOWN_CONTRACT_VERSION)
        if ContractFamily(family) is not ContractFamily.CONCRETE_COUNTEREXAMPLE:
            return PromotionJudgment(PromotionState.REFUSED, PromotionRefusal.NOT_CONCRETE)
        try:
            states = {}
            for item in conditions:
                condition = NotEqContractCondition(item["condition"])
                if condition in states:
                    raise ValueError("a condition listed twice")
                states[condition] = ConditionState(item["state"])
        except (KeyError, TypeError, ValueError):
            return PromotionJudgment(PromotionState.REFUSED, PromotionRefusal.BASIS_UNREADABLE)
        # the residual assumptions against the version's own coverage table: a kind
        # covered by nothing the version requires is uncovered (fail closed under D16)
        uncovered, unestablished = residual_coverage(contract_version, residual_assumptions, states)
        if uncovered:
            return PromotionJudgment(
                PromotionState.REFUSED, PromotionRefusal.UNCOVERED_RESIDUAL_ASSUMPTION, uncovered,
            )
        missing = tuple(sorted(
            condition.value for condition in required
            if states.get(condition) is not ConditionState.ESTABLISHED
        ))
        if missing:
            return PromotionJudgment(PromotionState.REFUSED, PromotionRefusal.CONDITIONS_UNESTABLISHED, missing)
        if unestablished:
            # unreachable while every covering condition is required (checked above);
            # kept so the coverage is judged by itself, not through the requirement set
            return PromotionJudgment(
                PromotionState.REFUSED, PromotionRefusal.CONDITIONS_UNESTABLISHED, unestablished,
            )
        return PromotionJudgment(PromotionState.PROMOTED)
    except (KeyError, TypeError, ValueError, AttributeError):
        return PromotionJudgment(PromotionState.REFUSED, PromotionRefusal.PROMOTION_JUDGMENT_FAILED)


# ---------------------------------------------------------------- the derivation


def concrete_evidence_events(stream: Any) -> List[Any]:
    from scripts.function_tracer_pcode.authority.lifecycle.stream import EventType

    return [
        event for event in getattr(stream, "events", ()) or ()
        if event.header.event_type is EventType.CONCRETE_EVIDENCE_RECORDED
    ]


def eq_side_in_stream(stream: Any) -> bool:
    """Whether EQ-side evidence stands in the stream (any EQ_CLOSURE event, decisive or blocked)."""
    from scripts.function_tracer_pcode.authority.lifecycle.stream import EventType

    return any(event.header.event_type is EventType.EQ_CLOSURE for event in getattr(stream, "events", ()) or ())


def evidence_object(evidence: Mapping[str, Any]) -> Any:
    """The evidence record object of a serialized record (strict: its digests must hold)."""
    from scripts.function_tracer_pcode.core.fact_reliance import ReliesOn
    from scripts.function_tracer_pcode.proof.concrete_evidence import (
        ConcreteDisequivalenceEvidence,
        verify_evidence_record,
    )

    if not verify_evidence_record(evidence):
        raise ValueError("a concrete evidence record whose digests do not hold")
    # the core's reliance member is the closure (``ReliesOn.to_json``) plus its digest and
    # the subjects' annotations; the closure is read strictly and must give that digest
    recorded = evidence["core"]["reliance"]
    reliance = ReliesOn.from_json({name: recorded[name] for name in ("schema", "basis", "refs", "unrecorded_sites")})
    if reliance.digest != recorded.get("digest"):
        raise ValueError("a concrete evidence reliance that does not rebuild to its digest")
    record = ConcreteDisequivalenceEvidence.create(
        evidence["core"],
        reliance=reliance,
        result_occurrence_id=evidence["binding"]["result_occurrence_id"],
    )
    if record.record_digest != evidence["record_digest"]:
        raise ValueError("a concrete evidence record that does not rebuild to its digest")
    return record


def main_lane_sparing(*, projection: Any, reliance: Any, registry: Any) -> List[List[Any]]:
    """The declarations whose rows the main lane would set aside for this evidence.

    A row judged ``DISJOINT`` (a declaration admitted for the main lane) or
    ``DECLARATION_NOT_ADMITTED_FOR_LANE`` (declared and disjoint, but admitted for
    the conditional lane only) is listed with the lanes its declaration is
    admitted for; ``DECLARATIONS_ADMITTED_FOR_MAIN`` reads the list.
    """

    from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
        Lane,
        ScopeBasis,
        evaluate_obligation_scope,
        scoped_evidence,
    )

    scope = evaluate_obligation_scope(
        lane=Lane.UNCONDITIONAL,
        result_occurrence_id=projection.result_occurrence_id,
        lifecycle_projection_digest=projection.lifecycle_projection_digest,
        rows=projection.c_active_base,
        evidence=(scoped_evidence(CONCRETE_PROOF_KIND, "promotion-probe", relies_on=reliance),),
        registry=registry,
    )
    reason_of = {row.cause_id: row.reason_id for row in projection.c_active_base}
    spared = set()
    for cause in scope.to_json().get("causes") or ():
        bases = cause.get("bases") or ()
        if bases and bases[0] in (ScopeBasis.DISJOINT.value, ScopeBasis.DECLARATION_NOT_ADMITTED_FOR_LANE.value):
            reason = reason_of.get(cause.get("cause_id"))
            declaration = registry.declaration_for(reason) if reason else None
            if declaration is None:
                raise ValueError("a row set aside without a guard declaration")
            spared.add((reason, tuple(sorted(lane.value for lane in declaration.admitted_lanes))))
    return sorted([reason, list(lanes)] for reason, lanes in spared)


def _issuable(evidence_record: Any, result_occurrence_id: str) -> bool:
    from types import SimpleNamespace

    from scripts.function_tracer_pcode.authority.domains.concrete_evidence import check_concrete_issuance

    artifact = SimpleNamespace(decisive=True, evidence=evidence_record)
    return check_concrete_issuance(artifact, result_occurrence_id=result_occurrence_id).issuable


_AUTHORITY_KEYS = frozenset({
    "schema", "setting", "contract_version", "result_occurrence_id", "artifact_digest", "evidence",
    "manifest", "sparing_declarations", "eq_side_present", "basis", "judgment", "authority_digest",
    "identity_binding",
})


@dataclass(frozen=True)
class ConcretePromotionAuthority:
    """What the promotion judgment read and said (plain data; ``payload`` is its form)."""

    payload: Mapping[str, Any]

    @property
    def judgment(self) -> PromotionJudgment:
        return PromotionJudgment.from_json(self.payload["judgment"])

    @property
    def digest(self) -> str:
        return self.payload["authority_digest"]

    def to_json(self) -> Mapping[str, Any]:
        return self.payload


def _seal(body: Mapping[str, Any]) -> ConcretePromotionAuthority:
    import json

    plain = json.loads(json.dumps(dict(body)))  # the form it is persisted and read back in
    return ConcretePromotionAuthority({**plain, "authority_digest": authority_digest(plain)})


def _derive(
    *,
    setting: PromotionSetting,
    stream: Any,
    projection: Any,
    artifact_digest: str,
    evidence: Mapping[str, Any],
    manifest: Mapping[str, Any],
    registry: Any,
    identity_binding: Optional[Mapping[str, Any]],
) -> ConcretePromotionAuthority:
    """The authority of one evidence record (pure; a failure is a contained refusal)."""

    body: Dict[str, Any] = {
        "schema": PROMOTION_AUTHORITY_SCHEMA,
        "setting": PromotionSetting(setting).value,
        "contract_version": NOT_EQ_CONTRACT_VERSION,
        "result_occurrence_id": projection.result_occurrence_id,
        "artifact_digest": artifact_digest,
        "evidence": dict(evidence),
        "manifest": dict(manifest),
        "identity_binding": None if identity_binding is None else dict(identity_binding),
        "sparing_declarations": None,
        "eq_side_present": None,
        "basis": None,
    }
    try:
        record = evidence_object(evidence)
        if not _issuable(record, projection.result_occurrence_id):
            raise ValueError("the evidence record fails its issuance conditions")
        sparing = main_lane_sparing(projection=projection, reliance=record.reliance, registry=registry)
        eq_side = eq_side_in_stream(stream)
        inputs = concrete_inputs(
            proof_kind=CONCRETE_PROOF_KIND, evidence_payload=evidence,
            sparing_declarations=sparing, eq_side_present=eq_side,
            identity_binding=identity_binding,
        )
        conditions = assess_conditions(inputs, manifest=manifest)
    except (KeyError, TypeError, ValueError, AttributeError, IndexError):
        body["judgment"] = PromotionJudgment(
            PromotionState.REFUSED, PromotionRefusal.PROMOTION_JUDGMENT_FAILED,
        ).to_json()
        return _seal(body)
    body["sparing_declarations"] = sparing
    body["eq_side_present"] = eq_side
    body["basis"] = {"inputs": inputs, "conditions": conditions}
    judgment = judge_main_promotion(
        setting=setting,
        contract_version=NOT_EQ_CONTRACT_VERSION,
        family=inputs["family"],
        conditions=conditions,
        residual_assumptions=inputs["residual_assumptions"],
    )
    if judgment.state is PromotionState.PROMOTED:
        refusal = contract_record_preflight(
            inputs=inputs, manifest=manifest, result_occurrence_id=projection.result_occurrence_id,
        )
        if refusal is not None:
            judgment = PromotionJudgment(PromotionState.REFUSED, refusal)
    body["judgment"] = judgment.to_json()
    return _seal(body)


#: The width of every digest the contract record binds (sha256 hex).
_DIGEST_WIDTH = 64


def contract_record_preflight(
    *, inputs: Mapping[str, Any], manifest: Mapping[str, Any], result_occurrence_id: str,
) -> Optional[PromotionRefusal]:
    """Whether the main contract record of a promoted evidence can be built and fits.

    Run before the decision, on the inputs the authority records.  The digests the
    record binds after the decision (decision receipt, evidence receipt, this
    authority) are not known yet and are not inputs of any check the record makes;
    each is a sha256 of the same width, so the record is built here with fixed-width
    stand-ins and has, after the decision, the same validity and the same encoded
    size.  ``None`` when it fits; otherwise the refusal (no NOT_EQ is issued).
    """

    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
        NOT_EQ_CONTRACT_MAX_BYTES,
        ContractLane,
        build_column,
        build_record,
        encoded_size,
    )

    stand_in = "0" * _DIGEST_WIDTH
    try:
        record = build_record(
            lane=ContractLane.UNCONDITIONAL,
            inputs=inputs,
            binding={
                "result_occurrence_id": result_occurrence_id,
                "decision_receipt_digest": stand_in,
                "conditional_receipt_digest": None,
                "evidence_receipt_digest": stand_in,
                "proof_artifact_digest": None,
                "formula_digest": None,
                "model_digest": None,
                "evidence_record_digest": inputs["evidence_record_digest"],
            },
            manifest=manifest,
            promotion={
                "setting": PromotionSetting.ON.value,
                "judgment": PromotionState.PROMOTED.value,
                "refusal": None,
                "missing": [],
                "authority_digest": stand_in,
            },
        )
        column = build_column(result_occurrence_id=result_occurrence_id, manifest=manifest, records=[record])
    except (KeyError, TypeError, ValueError, AttributeError, IndexError):
        return PromotionRefusal.CONTRACT_RECORD_UNBUILDABLE
    if encoded_size(column.to_json()) > NOT_EQ_CONTRACT_MAX_BYTES:
        return PromotionRefusal.CONTRACT_RECORD_OVER_BOUND
    return None


def build_promotion_authority(
    *,
    setting: Any,
    stream: Any,
    projection: Any,
    artifact: Any,
    registry: Any = None,
    manifest: Any = None,
    identity_binding: Optional[Mapping[str, Any]] = None,
) -> Optional[ConcretePromotionAuthority]:
    """The authority for R's artifact, or ``None`` when there is nothing to judge.

    ``identity_binding`` is the result's binding fact (Issue #348 PR-B): the judgment's
    record assesses ``PREMISE_MANIFEST_IN_IDENTITY`` from it, like the contract record.

    Nothing to judge: the setting is off, or R recorded no decisive evidence that
    the sealed stream names (``concrete_record_in_stream``).
    """

    from scripts.function_tracer_pcode.authority.decision.concrete_producer import concrete_record_in_stream
    from scripts.function_tracer_pcode.authority.decision.obligation_scope import production_guard_registry
    from scripts.function_tracer_pcode.authority.decision.research_premises import (
        production_research_premise_manifest,
    )

    if PromotionSetting(setting) is PromotionSetting.OFF:
        return None
    evidence = getattr(artifact, "evidence", None)
    if artifact is None or not getattr(artifact, "decisive", False) or evidence is None:
        return None
    if not concrete_record_in_stream(stream, artifact):
        return None
    registry = production_guard_registry() if registry is None else registry
    manifest = production_research_premise_manifest().to_json() if manifest is None else manifest
    return _derive(
        setting=PromotionSetting(setting),
        stream=stream,
        projection=projection,
        artifact_digest=artifact.artifact_digest,
        evidence=evidence.to_json(),
        manifest=manifest,
        registry=registry,
        identity_binding=identity_binding,
    )


def verify_promotion_authority(
    authority: Any, *, stream: Any, projection: Any, registry: Any = None,
) -> Tuple[Any, Any]:
    """Derive ``authority`` again from the sealed stream and return ``(receipt, reliance)``.

    ``(None, None)`` unless the judgment is ``PROMOTED``.  Any difference from the
    derivation -- another evidence, manifest, sparing list, EQ side, condition or
    judgment -- is ``ValueError`` (the bundle is malformed: ERROR).
    """

    from scripts.function_tracer_pcode.authority.decision.concrete_producer import CONCRETE_PRODUCER_VERSION
    from scripts.function_tracer_pcode.authority.decision.decision import (
        DecisiveProofKind,
        DecisiveProofReceipt,
    )
    from scripts.function_tracer_pcode.authority.decision.obligation_scope import production_guard_registry
    from scripts.function_tracer_pcode.authority.decision.research_premises import (
        build_research_premise_manifest,
        validate_manifest_payload,
    )

    if type(authority) is not ConcretePromotionAuthority:
        raise TypeError("a promotion authority is an exact ConcretePromotionAuthority")
    payload = authority.payload
    if not isinstance(payload, Mapping) or set(payload) != _AUTHORITY_KEYS:
        raise ValueError("promotion authority keys")
    if payload["schema"] != PROMOTION_AUTHORITY_SCHEMA:
        raise ValueError("unknown promotion authority schema")
    if PromotionSetting(payload["setting"]) is not PromotionSetting.ON:
        raise ValueError("a promotion authority exists only with the setting on")
    events = concrete_evidence_events(stream)
    evidence = payload["evidence"]
    if (
        len(events) != 1
        or not isinstance(evidence, Mapping)
        or events[0].authority_payload.artifact_digest != payload["artifact_digest"]
        or events[0].authority_payload.evidence_record_digest != evidence.get("record_digest")
        or events[0].authority_payload.producer_version != CONCRETE_PRODUCER_VERSION
        or payload["result_occurrence_id"] != stream.envelope.result_occurrence_id
    ):
        raise ValueError("a promotion authority does not join the stream's one R record")
    components = validate_manifest_payload(payload["manifest"])
    current = build_research_premise_manifest(ghidra_version=components["pcode.ghidra"]).to_json()
    if current != payload["manifest"]:
        raise ValueError("a promotion authority's manifest is not this code's")
    again = _derive(
        setting=PromotionSetting.ON,
        stream=stream,
        projection=projection,
        artifact_digest=payload["artifact_digest"],
        evidence=evidence,
        manifest=payload["manifest"],
        registry=production_guard_registry() if registry is None else registry,
        # the fact is the result's own; the classifier joins every contract record's
        # copy of it to the signed target before the result is signed
        identity_binding=payload["identity_binding"],
    )
    if again.payload != payload:
        raise ValueError("a promotion authority differs from its derivation")
    if authority.judgment.state is not PromotionState.PROMOTED:
        return None, None
    receipt = DecisiveProofReceipt.create(
        result_occurrence_id=projection.result_occurrence_id,
        lifecycle_projection_digest=projection.lifecycle_projection_digest,
        proof_kind=DecisiveProofKind.CONCRETE_COUNTEREXAMPLE,
        proof_artifact_digest=evidence["record_digest"],
    )
    return receipt, evidence_object(evidence).reliance


def promotion_authority_from_json(payload: Any) -> ConcretePromotionAuthority:
    """The authority of a persisted payload (shape only; ``verify_promotion_authority`` decides)."""

    if not isinstance(payload, Mapping) or set(payload) != _AUTHORITY_KEYS:
        raise ValueError("promotion authority keys")
    body = {key: payload[key] for key in payload if key != "authority_digest"}
    if authority_digest(body) != payload["authority_digest"]:
        raise ValueError("promotion authority digest")
    return ConcretePromotionAuthority(dict(payload))


def contract_promotion_field(authority: Any, *, setting: Any) -> Dict[str, Any]:
    """The ``promotion`` member of a NOT_EQ contract record (a record of the judgment)."""

    setting = PromotionSetting(setting)
    if setting is PromotionSetting.OFF or authority is None:
        return {"setting": setting.value, "judgment": PromotionState.NOT_EVALUATED.value}
    judgment = authority.judgment
    return {
        "setting": setting.value,
        "judgment": judgment.state.value,
        "refusal": None if judgment.refusal is None else judgment.refusal.value,
        "missing": list(judgment.missing),
        "authority_digest": authority.digest,
    }


__all__ = [
    "CONCRETE_PROOF_KIND",
    "ConcretePromotionAuthority",
    "PROMOTION_AUTHORITY_SCHEMA",
    "PromotionJudgment",
    "PromotionRefusal",
    "PromotionSetting",
    "PromotionState",
    "build_promotion_authority",
    "concrete_evidence_events",
    "contract_record_preflight",
    "contract_promotion_field",
    "eq_side_in_stream",
    "evidence_object",
    "judge_main_promotion",
    "main_lane_sparing",
    "promotion_authority_from_json",
    "verify_promotion_authority",
]
