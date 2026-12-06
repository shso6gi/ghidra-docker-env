"""The classification of an EQ / concrete NOT_EQ disagreement (Issue #344, E5 PR-B; plan v2 §4.7).

When decisive evidence of both sides stands in one lane -- an EQ closure and a
concrete counterexample -- the two are not simply a contradiction: they may rest
on different premises.  This module classifies such a pair, and nothing more:

* ``A``  -- genuine contradiction: all five checks positively show the two
  pieces of evidence are about the same semantics, inputs, input domain,
  observation and assumptions (reason ``cross_method_contradiction``);
* ``B1`` -- the concrete input violates a premise of the research domain the EQ
  proof uses: the NOT_EQ evidence does not apply (record ``concrete_contract_gap``,
  a sign of a gap in the concrete contract);
* ``B2`` -- the input is in the research domain and the EQ proof depends on a
  premise that only narrows its method: the EQ does not cover the input
  (reason ``evidence_domain_mismatch``);
* ``C``  -- some check cannot be evaluated, or a premise has no registered role
  (reason ``contradiction_compatibility_unverified``).

B1 and B2 are given only when their applicability is **shown** (the input-domain
check names the violated premises and every one of them has a registered role);
anything short of that is C.  Evidence under different assumptions is never
taken as a contradiction unless the assumption check shows them compatible.

What this module does **not** do: decide.  Whether a classification changes a
verdict is the lane's application rule (the finalizers; off by default, where
the class is only recorded).  It never imports the promotion judgment
(``not_eq_promotion``) and the promotion judgment never imports it: the two are
independent rules (user decision 2026-12-05, plan v2 §4.7 "責務の分離").

The classes are typed record values, not lifecycle reasons: the lanes may add no
event (E3's lifecycle contract), so a classification is bound to the receipt
that applied it through its digest (``ContradictionClassification.digest``).
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, FrozenSet, Iterable, Mapping, Optional, Sequence, Tuple

from scripts.function_tracer_pcode.authority.contracts import authority_digest

CONTRADICTION_CLASSIFIER_VERSION = "contradiction-classifier-v1"


class ContradictionClass(str, Enum):
    A = "A"
    B1 = "B1"
    B2 = "B2"
    C = "C"


#: The record value / reason each class names (plan v2 §4.7).
CLASS_REASONS: Mapping[ContradictionClass, str] = {
    ContradictionClass.A: "cross_method_contradiction",
    ContradictionClass.B1: "concrete_contract_gap",
    ContradictionClass.B2: "evidence_domain_mismatch",
    ContradictionClass.C: "contradiction_compatibility_unverified",
}


class ContradictionCheck(str, Enum):
    """The five checks (plan v2 §4.7; v2 §8.1)."""

    SEMANTICS = "SEMANTICS"
    INPUT_CORRESPONDENCE = "INPUT_CORRESPONDENCE"
    INPUT_DOMAIN = "INPUT_DOMAIN"
    OBSERVATION = "OBSERVATION"
    ASSUMPTIONS = "ASSUMPTIONS"


class CheckVerdict(str, Enum):
    #: positively shown compatible
    COMPATIBLE = "COMPATIBLE"
    #: the check could not be evaluated (no evaluator, missing fact, bound exceeded)
    NOT_EVALUABLE = "NOT_EVALUABLE"
    #: the input domain check showed the concrete input violates the named premises
    PREMISE_VIOLATED = "PREMISE_VIOLATED"


class PremiseRole(str, Enum):
    #: part of the research input domain (declared-type values, research UB exclusion)
    RESEARCH_DOMAIN = "RESEARCH_DOMAIN"
    #: a narrowing the proof method made (type / width hypotheses, callee specs)
    METHOD_NARROWING = "METHOD_NARROWING"


#: The registered role of each premise an EQ proof may use.  A premise not listed
#: here is never used to classify (the pair is C).  Add a premise here only with
#: its role argued in the PR that adds it.
PREMISE_ROLES: Mapping[str, PremiseRole] = {
    # D9: the input domain is the declared-type values without UB
    "DECLARED_TYPE_DOMAIN": PremiseRole.RESEARCH_DOMAIN,
    "RESEARCH_UB_EXCLUSION": PremiseRole.RESEARCH_DOMAIN,
    # the method's narrowings
    "TYPE_HYPOTHESIS": PremiseRole.METHOD_NARROWING,
    "WIDTH_HYPOTHESIS": PremiseRole.METHOD_NARROWING,
    "EXTERNAL_CALLEE_SPEC": PremiseRole.METHOD_NARROWING,
}


#: The bounds of one classification (the ``contradiction_records`` column is bounded).
MAX_VIOLATED_PREMISES = 16
MAX_TOKEN_CHARS = 64
_TOKEN_CHARS = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_:.-")


def _token(value: Any) -> bool:
    return type(value) is str and 0 < len(value) <= MAX_TOKEN_CHARS and set(value) <= _TOKEN_CHARS


@dataclass(frozen=True)
class CheckResult:
    check: ContradictionCheck
    verdict: CheckVerdict
    #: the premises the input violates (INPUT_DOMAIN with PREMISE_VIOLATED only)
    violated_premises: Tuple[str, ...] = ()
    #: why (a short closed token, e.g. ``no_premise_evaluator``)
    basis: str = ""

    def __post_init__(self) -> None:
        object.__setattr__(self, "check", ContradictionCheck(self.check))
        object.__setattr__(self, "verdict", CheckVerdict(self.verdict))
        object.__setattr__(self, "violated_premises", tuple(sorted({str(p) for p in self.violated_premises})))
        if (self.verdict is CheckVerdict.PREMISE_VIOLATED) != bool(self.violated_premises):
            raise ValueError("a violated premise check names its premises, and only it does")
        # a check is a bounded record (the result column that carries it has a byte bound)
        if len(self.violated_premises) > MAX_VIOLATED_PREMISES:
            raise ValueError("a check names at most MAX_VIOLATED_PREMISES premises")
        if not all(_token(name) for name in self.violated_premises) or not (self.basis == "" or _token(self.basis)):
            raise ValueError("a premise name or basis is a closed token")

    def to_json(self) -> Dict[str, Any]:
        return {
            "check": self.check.value,
            "verdict": self.verdict.value,
            "violated_premises": list(self.violated_premises),
            "basis": self.basis,
        }


@dataclass(frozen=True)
class ContradictionClassification:
    klass: ContradictionClass
    checks: Tuple[CheckResult, ...]
    detail: str
    digest: str

    @property
    def reason(self) -> str:
        return CLASS_REASONS[self.klass]

    def to_json(self) -> Dict[str, Any]:
        return {
            "version": CONTRADICTION_CLASSIFIER_VERSION,
            "class": self.klass.value,
            "reason": self.reason,
            "detail": self.detail,
            "checks": [check.to_json() for check in self.checks],
            "digest": self.digest,
        }


def _classification(klass: ContradictionClass, checks: Sequence[CheckResult], detail: str) -> ContradictionClassification:
    body = {
        "version": CONTRADICTION_CLASSIFIER_VERSION,
        "class": klass.value,
        "detail": detail,
        "checks": [check.to_json() for check in checks],
    }
    return ContradictionClassification(klass, tuple(checks), detail, authority_digest(body))


def classify_contradiction(
    checks: Iterable[CheckResult],
    *,
    premise_roles: Mapping[str, PremiseRole] = PREMISE_ROLES,
) -> ContradictionClassification:
    """The class of one EQ / concrete NOT_EQ pair from its five check results (pure).

    Never raises on a well-typed input; an input it cannot read is ``C``
    (``classify_contradiction_safely``).
    """

    results = tuple(checks)
    by_check: Dict[ContradictionCheck, CheckResult] = {}
    for result in results:
        if type(result) is not CheckResult:
            return _classification(ContradictionClass.C, (), f"{FAILED_DETAIL_PREFIX}check_result_not_typed")
        if result.check in by_check:
            return _classification(ContradictionClass.C, results, "check_repeated")
        by_check[result.check] = result
    ordered = tuple(by_check[check] for check in ContradictionCheck if check in by_check)
    if len(by_check) != len(ContradictionCheck):
        return _classification(ContradictionClass.C, ordered, "check_set_incomplete")
    if any(result.verdict is CheckVerdict.NOT_EVALUABLE for result in ordered):
        return _classification(ContradictionClass.C, ordered, "check_not_evaluable")
    violated = [result for result in ordered if result.verdict is CheckVerdict.PREMISE_VIOLATED]
    if any(result.check is not ContradictionCheck.INPUT_DOMAIN for result in violated):
        # only the input domain check can name a violated premise
        return _classification(ContradictionClass.C, ordered, "premise_violation_outside_domain_check")
    if not violated:
        return _classification(ContradictionClass.A, ordered, "all_checks_compatible")
    premises = violated[0].violated_premises
    roles = [premise_roles.get(premise) for premise in premises]
    if any(role is None for role in roles):
        return _classification(ContradictionClass.C, ordered, "premise_role_unregistered")
    if PremiseRole.RESEARCH_DOMAIN in roles:
        return _classification(ContradictionClass.B1, ordered, "research_domain_premise_violated")
    return _classification(ContradictionClass.B2, ordered, "method_narrowing_premise_violated")


def classify_contradiction_safely(build_checks: Any) -> ContradictionClassification:
    """``classify_contradiction`` over the checks ``build_checks()`` returns; a failure is ``C``.

    A failure to evaluate the checks never escapes into the finalizer (plan v2 §4.8).
    """

    try:
        return classify_contradiction(build_checks())
    except (TypeError, ValueError, KeyError, AttributeError, IndexError) as exc:
        return _classification(ContradictionClass.C, (), f"{FAILED_DETAIL_PREFIX}{type(exc).__name__}"[:MAX_TOKEN_CHARS])


#: The detail of a classification whose checks could not be evaluated at all.
FAILED_DETAIL_PREFIX = "classification_failed:"


# ---------------------------------------------------------------- the check evaluators


#: The concrete premises both methods share by construction: the P-code semantics of
#: Ghidra, the one the EQ proof is lifted from and the executor runs, bound to one
#: manifest component (``pcode.ghidra``) that the semantics check compares.  Any other
#: residual premise of the concrete record (calling convention, return observation,
#: input source) is the concrete method's own; it makes the assumptions incomparable.
SHARED_PREMISE_KINDS: FrozenSet[str] = frozenset({"CONCRETE_PCODE_SEMANTICS"})

#: The value classes whose bit difference is a value difference (FP is not: ``+0`` /
#: ``-0`` and NaN payloads differ in bits and may be equal as the EQ proof compares).
BITWISE_VALUE_CLASSES: FrozenSet[str] = frozenset({"INT"})


@dataclass(frozen=True)
class EqSideFacts:
    """What the evaluators read of the EQ side (all optional: a missing fact is not evaluable).

    Each fact is what the EQ proof itself was made over, not a value read back from
    the concrete record: a check compares the two, so a fact taken from the concrete
    side would make it circular.
    """

    #: the research premise manifest the EQ proof was made under (serialized)
    manifest: Optional[Mapping[str, Any]] = None
    #: the program identities (sha256, left / right) the EQ proof was made over
    program_digests: Optional[Tuple[str, str]] = None
    #: the assumption kinds the EQ proof rests on (empty for an unconditional EQ)
    assumption_kinds: Tuple[str, ...] = ()
    #: the return locations (left / right register) the EQ proof compared
    observation_registers: Optional[Tuple[str, str]] = None
    #: the return value class and the low bits of it the EQ proof shows equal
    value_class: Optional[str] = None
    compared_bits: Optional[int] = None


def _manifest_digest(manifest: Any) -> Optional[str]:
    if not isinstance(manifest, Mapping):
        return None
    components = manifest.get("components")
    if not isinstance(components, Mapping) or "unavailable" in components.values():
        return None
    digest = manifest.get("digest")
    return digest if type(digest) is str and digest else None


def _check(check: ContradictionCheck, ok: bool, basis_ok: str, basis_not: str) -> CheckResult:
    return CheckResult(check, CheckVerdict.COMPATIBLE if ok else CheckVerdict.NOT_EVALUABLE,
                       basis=basis_ok if ok else basis_not)


def _semantics(eq_side: EqSideFacts, core: Mapping[str, Any], concrete_manifest: Any) -> CheckResult:
    """Same programs, same P-code semantics: the EQ proof's manifest and programs are
    the concrete record's, and the record's versions are that manifest's components."""

    from scripts.function_tracer_pcode.authority.decision.research_premises import manifest_consistency

    eq_manifest = _manifest_digest(eq_side.manifest)
    concrete = _manifest_digest(concrete_manifest)
    if eq_manifest is None or eq_manifest != concrete:
        return CheckResult(ContradictionCheck.SEMANTICS, CheckVerdict.NOT_EVALUABLE, basis="manifest_missing_or_differs")
    consistency, _refs = manifest_consistency(
        concrete_manifest["components"],
        evidence_versions=core["versions"],
        abi_ids=[side.get("abi_id") for side in core["sides"]],
    )
    if consistency != "consistent":
        return CheckResult(ContradictionCheck.SEMANTICS, CheckVerdict.NOT_EVALUABLE, basis="evidence_versions_not_manifest")
    programs = tuple(side.get("program_sha256") for side in core["sides"])
    same_programs = eq_side.program_digests is not None and tuple(eq_side.program_digests) == programs
    return _check(ContradictionCheck.SEMANTICS, same_programs, "same_manifest_and_programs", "programs_not_comparable")


def _observation(eq_side: EqSideFacts, core: Mapping[str, Any]) -> CheckResult:
    """The difference lies where the EQ proof shows equality: the same return location
    and value class, a bitwise class, and a known first differing bit below both the
    bits the EQ proof compares and the bits every observation element verifies."""

    observation = core["observation"]
    difference = core["difference"]
    if observation.get("difference_range") != "VERIFIED_RANGE":
        return CheckResult(ContradictionCheck.OBSERVATION, CheckVerdict.NOT_EVALUABLE, basis="difference_not_in_verified_range")
    value_class = difference.get("value_class")
    if eq_side.value_class is None or eq_side.value_class != value_class:
        return CheckResult(ContradictionCheck.OBSERVATION, CheckVerdict.NOT_EVALUABLE, basis="value_class_not_comparable")
    if value_class not in BITWISE_VALUE_CLASSES:
        return CheckResult(ContradictionCheck.OBSERVATION, CheckVerdict.NOT_EVALUABLE, basis="bit_difference_not_value_difference")
    registers = tuple(side.get("register") for side in observation.get("sides") or ())
    if eq_side.observation_registers is None or tuple(eq_side.observation_registers) != registers:
        return CheckResult(ContradictionCheck.OBSERVATION, CheckVerdict.NOT_EVALUABLE, basis="location_not_comparable")
    first = observation.get("first_difference_bit")
    verified = observation.get("verified_bits")
    eq_bits = eq_side.compared_bits
    known = all(type(value) is int and value >= 0 for value in (first, verified, eq_bits))
    inside = known and first < eq_bits and first < verified
    return _check(ContradictionCheck.OBSERVATION, inside, "difference_inside_eq_and_verified_bits",
                  "difference_position_not_inside_eq_range")


def _assumptions(eq_side: EqSideFacts, core: Mapping[str, Any]) -> CheckResult:
    """Neither side rests on a premise the other does not: the EQ proof has none, and
    every residual premise of the concrete record is one both methods share."""

    if eq_side.assumption_kinds:
        return CheckResult(ContradictionCheck.ASSUMPTIONS, CheckVerdict.NOT_EVALUABLE, basis="no_assumption_rule")
    kinds = {premise.get("kind") for premise in core.get("premises") or ()}
    return _check(ContradictionCheck.ASSUMPTIONS, kinds <= SHARED_PREMISE_KINDS,
                  "no_unshared_assumption", "concrete_assumption_not_shared")


def evaluate_checks(
    eq_side: EqSideFacts,
    *,
    concrete_evidence: Mapping[str, Any],
    concrete_manifest: Optional[Mapping[str, Any]],
) -> Tuple[CheckResult, ...]:
    """The five checks over what the records hold (each one positive, or not evaluable).

    The checks only read; none searches, and none takes a fact of the EQ side from
    the concrete record.  Contract v1 has no evaluator of the EQ premises at a
    concrete input (INPUT_DOMAIN) and no evaluator of the input relation at the
    concrete input (INPUT_CORRESPONDENCE: the record keeps the input values, not the
    relation the EQ proof used), so both are ``NOT_EVALUABLE`` and every production
    classification is ``C`` (the reachability the PR records).
    """

    core = concrete_evidence["core"]
    return (
        _semantics(eq_side, core, concrete_manifest),
        CheckResult(ContradictionCheck.INPUT_CORRESPONDENCE, CheckVerdict.NOT_EVALUABLE, basis="no_relation_evaluator"),
        CheckResult(ContradictionCheck.INPUT_DOMAIN, CheckVerdict.NOT_EVALUABLE, basis="no_premise_evaluator"),
        _observation(eq_side, core),
        _assumptions(eq_side, core),
    )


# ---------------------------------------------------------------- the result column


CONTRADICTION_RECORD_SCHEMA = "contradiction-record-v1"
#: The byte bound of the ``contradiction_records`` column (at most one record per
#: lane; a record is bounded by ``MAX_VIOLATED_PREMISES`` / ``MAX_TOKEN_CHARS``,
#: ``test_issue344_contradiction_record`` measures the widest one under it).
CONTRADICTION_RECORDS_MAX_BYTES = 24_576


class ContradictionLane(str, Enum):
    UNCONDITIONAL = "UNCONDITIONAL"
    CONDITIONAL = "CONDITIONAL"


@dataclass(frozen=True)
class ContradictionRecord:
    """The classification one lane made of its EQ / concrete NOT_EQ pair, joined to the
    receipt it explains (the receipt commits to the classification digest when the
    class was applied; ``applied`` False is the conditional lane with the setting off).

    The record is what makes a decision without an active cause traceable: a B2 / C
    UNKNOWN names no cause row, and this record names why.
    """

    lane: ContradictionLane
    applied: bool
    result_occurrence_id: str
    receipt_digest: str
    classification: ContradictionClassification

    def to_json(self) -> Dict[str, Any]:
        return {
            "schema": CONTRADICTION_RECORD_SCHEMA,
            "lane": self.lane.value,
            "applied": self.applied,
            "result_occurrence_id": self.result_occurrence_id,
            "receipt_digest": self.receipt_digest,
            "classification": self.classification.to_json(),
        }


def _receipt_outcome(lane: ContradictionLane, receipt: Any) -> Any:
    from scripts.function_tracer_pcode.authority.decision.conditional import ConditionalDecisionReceipt
    from scripts.function_tracer_pcode.authority.decision.decision import DecisionReceipt

    if lane is ContradictionLane.UNCONDITIONAL:
        if type(receipt) is not DecisionReceipt:
            raise TypeError("a main contradiction record explains a DecisionReceipt")
        return receipt.outcome
    if type(receipt) is not ConditionalDecisionReceipt:
        raise TypeError("a conditional contradiction record explains a ConditionalDecisionReceipt")
    return receipt.conditional_outcome


def contradiction_join_problem(
    record: ContradictionRecord, *, result_occurrence_id: Any, receipt_digest: Any, outcome: Any,
) -> Optional[str]:
    """Why ``record`` does not explain the receipt named by these values (``None`` when it does).

    The rule is the finalizers' order of application: an EQ / concrete pair is never
    NOT_EQ; not applied (off) or class A is ERROR; B2 / C is UNKNOWN (or ERROR when the
    authority was malformed); B1 leaves the EQ side, so anything but NOT_EQ.  The
    report applies the same rule to the serialized receipts.
    """

    outcome = getattr(outcome, "value", outcome)
    if record.result_occurrence_id != result_occurrence_id or record.receipt_digest != receipt_digest:
        return "receipt_not_joined"
    if record.lane is ContradictionLane.UNCONDITIONAL and not record.applied:
        return "main_lane_unapplied"
    klass = record.classification.klass
    if outcome == "NOT_EQ":
        return "pair_decided_not_eq"
    if (not record.applied or klass is ContradictionClass.A) and outcome != "ERROR":
        return "unapplied_or_a_not_error"
    if record.applied and klass in (ContradictionClass.B2, ContradictionClass.C) and outcome not in ("UNKNOWN", "ERROR"):
        return "b2_c_not_unknown"
    return None


def validate_contradiction_join(record: ContradictionRecord, *, receipt: Any) -> None:
    """``record`` explains ``receipt``: same pair, that receipt, and an outcome its class allows."""

    if type(record) is not ContradictionRecord:
        raise TypeError("a contradiction record is an exact ContradictionRecord")
    outcome = _receipt_outcome(record.lane, receipt)  # the receipt's type first (TypeError)
    problem = contradiction_join_problem(
        record,
        result_occurrence_id=receipt.result_occurrence_id,
        receipt_digest=receipt.receipt_digest,
        outcome=outcome,
    )
    if problem is not None:
        raise ValueError(f"a contradiction record does not explain its receipt: {problem}")


def contradiction_record(
    *, lane: Any, applied: bool, receipt: Any, classification: ContradictionClassification,
) -> ContradictionRecord:
    """The record of ``classification`` for ``receipt`` (validated against it)."""

    if type(classification) is not ContradictionClassification or type(applied) is not bool:
        raise TypeError("a contradiction record holds an exact classification and an exact bool")
    record = ContradictionRecord(
        ContradictionLane(lane), applied, receipt.result_occurrence_id, receipt.receipt_digest, classification,
    )
    validate_contradiction_join(record, receipt=receipt)
    return record


def classification_from_json(payload: Any) -> ContradictionClassification:
    """A classification read back strictly: its class must follow from its checks
    (``classify_contradiction``) and its digest must rebuild."""

    keys = {"version", "class", "reason", "detail", "checks", "digest"}
    if not isinstance(payload, Mapping) or set(payload) != keys:
        raise ValueError("classification keys")
    if payload["version"] != CONTRADICTION_CLASSIFIER_VERSION:
        raise ValueError("unknown contradiction classifier version")
    checks = []
    for item in payload["checks"]:
        if not isinstance(item, Mapping) or set(item) != {"check", "verdict", "violated_premises", "basis"}:
            raise ValueError("check keys")
        checks.append(CheckResult(item["check"], item["verdict"], tuple(item["violated_premises"]), item["basis"]))
    if [check.to_json() for check in checks] != list(payload["checks"]):
        raise ValueError("checks are not in their written form")
    detail = payload["detail"]
    if type(detail) is str and detail.startswith(FAILED_DETAIL_PREFIX):
        if checks or payload["class"] != ContradictionClass.C.value or not _token(detail):
            raise ValueError("a failed classification is C with no checks")
        rebuilt = _classification(ContradictionClass.C, (), detail)
    else:
        rebuilt = classify_contradiction(checks)
    if rebuilt.to_json() != dict(payload):
        raise ValueError("a classification that does not follow from its checks")
    return rebuilt


def contradiction_record_from_json(payload: Any) -> ContradictionRecord:
    keys = {"schema", "lane", "applied", "result_occurrence_id", "receipt_digest", "classification"}
    if not isinstance(payload, Mapping) or set(payload) != keys:
        raise ValueError("contradiction record keys")
    if payload["schema"] != CONTRADICTION_RECORD_SCHEMA or type(payload["applied"]) is not bool:
        raise ValueError("contradiction record schema")
    for name in ("result_occurrence_id", "receipt_digest"):
        if type(payload[name]) is not str or not payload[name]:
            raise ValueError(f"contradiction record {name}")
    return ContradictionRecord(
        ContradictionLane(payload["lane"]), payload["applied"], payload["result_occurrence_id"],
        payload["receipt_digest"], classification_from_json(payload["classification"]),
    )


@dataclass(frozen=True)
class ContradictionColumn:
    """The ``contradiction_records`` column: at most one record per lane."""

    records: Tuple[ContradictionRecord, ...]

    def __post_init__(self) -> None:
        records = tuple(self.records)
        lanes = [record.lane for record in records]
        if not records or len(lanes) != len(set(lanes)) or any(type(r) is not ContradictionRecord for r in records):
            raise ValueError("the contradiction column holds one record per lane")
        object.__setattr__(self, "records", tuple(sorted(records, key=lambda r: r.lane.value)))

    def with_record(self, record: ContradictionRecord) -> "ContradictionColumn":
        return ContradictionColumn((*self.records, record))


def contradiction_column_payload(
    column: Any, *, decision_receipt: Any, conditional_receipt: Any = None,
) -> list:
    """The serialized column, each record joined to its lane's receipt, within its bound."""

    import json

    if type(column) is not ContradictionColumn:
        raise TypeError("the contradiction column requires an exact ContradictionColumn")
    receipts = {ContradictionLane.UNCONDITIONAL: decision_receipt, ContradictionLane.CONDITIONAL: conditional_receipt}
    for record in column.records:
        validate_contradiction_join(record, receipt=receipts[record.lane])
    payload = [record.to_json() for record in column.records]
    if len(json.dumps(payload, ensure_ascii=True)) > CONTRADICTION_RECORDS_MAX_BYTES:
        raise ValueError("the contradiction column exceeds its bound")
    return payload


__all__ = [
    "CLASS_REASONS",
    "CONTRADICTION_CLASSIFIER_VERSION",
    "CONTRADICTION_RECORDS_MAX_BYTES",
    "CONTRADICTION_RECORD_SCHEMA",
    "ContradictionLane",
    "ContradictionRecord",
    "FAILED_DETAIL_PREFIX",
    "MAX_TOKEN_CHARS",
    "MAX_VIOLATED_PREMISES",
    "classification_from_json",
    "contradiction_join_problem",
    "contradiction_record",
    "contradiction_record_from_json",
    "ContradictionColumn",
    "contradiction_column_payload",
    "validate_contradiction_join",
    "CheckResult",
    "CheckVerdict",
    "ContradictionCheck",
    "ContradictionClass",
    "ContradictionClassification",
    "EqSideFacts",
    "BITWISE_VALUE_CLASSES",
    "PREMISE_ROLES",
    "PremiseRole",
    "SHARED_PREMISE_KINDS",
    "classify_contradiction",
    "classify_contradiction_safely",
    "evaluate_checks",
]
