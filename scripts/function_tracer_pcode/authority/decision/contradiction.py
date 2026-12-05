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
from typing import Any, Dict, Iterable, Mapping, Optional, Sequence, Tuple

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
            return _classification(ContradictionClass.C, (), "check_result_not_typed")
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
        return _classification(ContradictionClass.C, (), f"classification_failed:{type(exc).__name__}")


# ---------------------------------------------------------------- the check evaluators


@dataclass(frozen=True)
class EqSideFacts:
    """What the evaluators read of the EQ side (all optional: a missing fact is not evaluable)."""

    #: the research premise manifest the EQ proof was made under (serialized)
    manifest: Optional[Mapping[str, Any]] = None
    #: the input correspondence (#167 relation) digest the EQ proof used
    relation_digest: Optional[str] = None
    #: the assumption kinds the EQ proof rests on (empty for an unconditional EQ)
    assumption_kinds: Tuple[str, ...] = ()
    #: the return value class and the compared width of the EQ proof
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


def evaluate_checks(
    eq_side: EqSideFacts,
    *,
    concrete_evidence: Mapping[str, Any],
    concrete_manifest: Optional[Mapping[str, Any]],
) -> Tuple[CheckResult, ...]:
    """The five checks over what the records hold (each one positive, or not evaluable).

    The checks only read; none searches.  In contract v1 the input domain check has
    no evaluator of the EQ premises at a concrete input, so it is ``NOT_EVALUABLE``
    and every production classification is ``C`` (the reachability the PR records).
    """

    core = concrete_evidence["core"]
    observation = core["observation"]
    difference = core["difference"]
    results = []
    eq_manifest = _manifest_digest(eq_side.manifest)
    concrete = _manifest_digest(concrete_manifest)
    results.append(CheckResult(
        ContradictionCheck.SEMANTICS,
        CheckVerdict.COMPATIBLE if eq_manifest is not None and eq_manifest == concrete else CheckVerdict.NOT_EVALUABLE,
        basis="manifest_digests_equal" if eq_manifest is not None and eq_manifest == concrete else "manifest_missing_or_differs",
    ))
    concrete_relation = (difference.get("input") or {}).get("relation_digest") if isinstance(difference.get("input"), Mapping) else None
    same_relation = eq_side.relation_digest is not None and eq_side.relation_digest == concrete_relation
    results.append(CheckResult(
        ContradictionCheck.INPUT_CORRESPONDENCE,
        CheckVerdict.COMPATIBLE if same_relation else CheckVerdict.NOT_EVALUABLE,
        basis="relation_digests_equal" if same_relation else "relation_not_comparable",
    ))
    results.append(CheckResult(
        ContradictionCheck.INPUT_DOMAIN, CheckVerdict.NOT_EVALUABLE, basis="no_premise_evaluator",
    ))
    verified = observation.get("difference_range") == "VERIFIED_RANGE"
    same_class = eq_side.value_class is not None and eq_side.value_class == difference.get("value_class")
    width_known = eq_side.compared_bits is not None and observation.get("verified_bits") is not None
    observation_ok = verified and same_class and width_known and eq_side.compared_bits <= observation["verified_bits"]
    results.append(CheckResult(
        ContradictionCheck.OBSERVATION,
        CheckVerdict.COMPATIBLE if observation_ok else CheckVerdict.NOT_EVALUABLE,
        basis="difference_in_verified_range_of_eq_width" if observation_ok else "observation_not_verified",
    ))
    results.append(CheckResult(
        ContradictionCheck.ASSUMPTIONS,
        CheckVerdict.COMPATIBLE if not eq_side.assumption_kinds else CheckVerdict.NOT_EVALUABLE,
        basis="no_eq_assumption" if not eq_side.assumption_kinds else "no_assumption_rule",
    ))
    return tuple(results)


__all__ = [
    "CLASS_REASONS",
    "CONTRADICTION_CLASSIFIER_VERSION",
    "CheckResult",
    "CheckVerdict",
    "ContradictionCheck",
    "ContradictionClass",
    "ContradictionClassification",
    "EqSideFacts",
    "PREMISE_ROLES",
    "PremiseRole",
    "classify_contradiction",
    "classify_contradiction_safely",
    "evaluate_checks",
]
