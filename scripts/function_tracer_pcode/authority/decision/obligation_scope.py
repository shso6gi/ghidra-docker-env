"""Obligation scope: which active cause rows block which decisive evidence (Issue #325, E1).

The decision authorities (``decision.finalize_decision`` and
``conditional.finalize_conditional_decision``) used to decide "does an active
row block this side" from ``decision_effect`` alone, each with its own copy of
the rule.  This module is now the **only** owner of that rule, and it scopes
it to what the evidence relies on:

    row r blocks evidence E  <=>  decision_effect(r) applies to E's side
                                  and guards(r) intersects relies_on(E)

* ``guards(r)`` is the static declaration of the facts r's obligation
  guarantees (`SealedGuardRegistry`).  A reason without a declaration guards
  **every** fact.
* ``relies_on(E)`` is the closure of the facts E depended on
  (``core.fact_reliance.ReliesOn``).  SMT evidence relies on every fact by
  rule; evidence whose provenance is not fully recorded relies on every fact.
* A row is about the fact targets its reason's declaration maps it onto
  (``GuardTargetScope``; ``PAIR_WIDE`` = every target of the pair).  A row
  whose declaration maps no target blocks (``TARGET_UNMAPPED``).

Every undecidable case falls on the "blocks" side (fail-closed).  With no
declaration and no narrow reliance the evaluation reproduces the old
``decision_effect`` rule exactly.  The rule itself is one pure function
(`judge_scope_basis`) over plain values, so a reader of a serialized result
rebuilds a verdict with the same code the authority decided it with.

What stays with each finalizer is its own adoption rule (receipt validation,
conflicts, TIMEOUT / ERROR, the conditional lane's join and assumption set).
This module only answers, per side, whether some decisive evidence is left
unblocked, and records the answer row by row (`ObligationScopeRecord`).

Discharge (``REQUIREMENT_COMPLETED``: the obligation was met) and
non-applicability (``DISJOINT``: the evidence does not rely on what the
obligation guards) stay different things: this module never completes an
obligation, it only says an evidence did not rely on it.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from functools import lru_cache
from importlib import import_module
from typing import Any, FrozenSet, Iterable, Mapping, Optional, Sequence, Tuple

from scripts.function_tracer_pcode.authority.contracts import authority_digest
from scripts.function_tracer_pcode.core.fact_reliance import (
    CONCRETE_FACT_KINDS,
    FactKind,
    FactRef,
    FactSide,
    FactSlot,
    FactTarget,
    RelianceBasis,
    ReliesOn,
)

OBLIGATION_SCOPE_SCHEMA = "obligation-scope-v1"


class DecisionSide(str, Enum):
    """The side of the decision an evidence supports."""

    EQUIVALENCE = "EQUIVALENCE"
    DISEQUIVALENCE = "DISEQUIVALENCE"


#: ``decision_effect`` values that make a row apply to a side (the rule the two
#: finalizers used to spell out separately).
BLOCKING_EFFECTS: Mapping[DecisionSide, FrozenSet[str]] = {
    DecisionSide.EQUIVALENCE: frozenset({"blocks_equivalence", "blocks_decision"}),
    DecisionSide.DISEQUIVALENCE: frozenset({"blocks_disequivalence", "blocks_decision"}),
}


class ProofFamily(str, Enum):
    """The proof method an evidence comes from."""

    SMT_EQ_CLOSURE = "SMT_EQ_CLOSURE"
    SMT_COUNTEREXAMPLE = "SMT_COUNTEREXAMPLE"
    CONCRETE_COUNTEREXAMPLE = "CONCRETE_COUNTEREXAMPLE"


#: The families whose evidence relies on every fact by rule (the SMT proofs
#: read the whole static analysis; narrowing them is not part of this scope).
ALL_FACT_FAMILIES: FrozenSet[ProofFamily] = frozenset({
    ProofFamily.SMT_EQ_CLOSURE,
    ProofFamily.SMT_COUNTEREXAMPLE,
})

FAMILY_SIDE: Mapping[ProofFamily, DecisionSide] = {
    ProofFamily.SMT_EQ_CLOSURE: DecisionSide.EQUIVALENCE,
    ProofFamily.SMT_COUNTEREXAMPLE: DecisionSide.DISEQUIVALENCE,
    ProofFamily.CONCRETE_COUNTEREXAMPLE: DecisionSide.DISEQUIVALENCE,
}

#: Decisive proof kind (its ``.value``) -> family.  Keyed by value so this
#: module needs neither finalizer; a unit test pins that every member of
#: ``DecisiveProofKind`` and ``ConditionalDecisiveProofKind`` is mapped.
FAMILY_BY_PROOF_KIND: Mapping[str, ProofFamily] = {
    "EQ_CLOSURE": ProofFamily.SMT_EQ_CLOSURE,
    "SAFE_COUNTEREXAMPLE": ProofFamily.SMT_COUNTEREXAMPLE,
    # Issue #344 (E5 PR-B): a concrete counterexample promoted to the main verdict
    "CONCRETE_COUNTEREXAMPLE": ProofFamily.CONCRETE_COUNTEREXAMPLE,
    "CONDITIONAL_EQ_CLOSURE": ProofFamily.SMT_EQ_CLOSURE,
    "CONDITIONAL_SAFE_COUNTEREXAMPLE": ProofFamily.SMT_COUNTEREXAMPLE,
    "CONDITIONAL_CONCRETE_COUNTEREXAMPLE": ProofFamily.CONCRETE_COUNTEREXAMPLE,
}

#: At most one evidence per proof kind (a finalizer that sees a repeated kind is
#: malformed and decides ERROR; the record keeps the first of each kind).
MAX_SCOPE_EVIDENCE = len(FAMILY_BY_PROOF_KIND)


class Lane(str, Enum):
    UNCONDITIONAL = "UNCONDITIONAL"
    CONDITIONAL = "CONDITIONAL"


class ScopeBasis(str, Enum):
    """Why one row does or does not block one evidence."""

    #: the row's decision_effect does not apply to the evidence's side (spares)
    EFFECT_NOT_APPLICABLE = "EFFECT_NOT_APPLICABLE"
    #: the evidence relies on every fact by its family's rule (blocks)
    RELIES_ON_ALL_FACTS = "RELIES_ON_ALL_FACTS"
    #: the evidence's reliance has an unrecorded provenance (blocks)
    RELIES_ON_UNKNOWN_PROVENANCE = "RELIES_ON_UNKNOWN_PROVENANCE"
    #: the row's reason declares no guards, so it guards every fact (blocks)
    GUARDS_UNDECLARED = "GUARDS_UNDECLARED"
    #: the row's target cannot be mapped onto fact targets (blocks)
    TARGET_UNMAPPED = "TARGET_UNMAPPED"
    #: guards and reliance share a fact on a common target (blocks)
    INTERSECTS = "INTERSECTS"
    #: guards and reliance share nothing (spares: non-applicability)
    DISJOINT = "DISJOINT"
    #: guards and reliance share nothing, but the reason's declaration is not
    #: admitted for this lane (blocks; Issue #344: a declaration backed for the
    #: conditional column is not, by that alone, backed for the main verdict)
    DECLARATION_NOT_ADMITTED_FOR_LANE = "DECLARATION_NOT_ADMITTED_FOR_LANE"


_SPARING_BASES = frozenset({ScopeBasis.EFFECT_NOT_APPLICABLE, ScopeBasis.DISJOINT})

#: The longest vocabulary string a serialized record carries (schema, lane,
#: proof kind, family, side, reliance basis, scope basis): the output bound
#: (``checker.output_schema.obligation_scope_max_bytes``) reads this one value.
SCOPE_VOCABULARY_MAX_CHARS = max(
    len(value)
    for value in (
        OBLIGATION_SCOPE_SCHEMA,
        *FAMILY_BY_PROOF_KIND,
        *(item.value for item in ProofFamily),
        *(item.value for item in DecisionSide),
        *(item.value for item in Lane),
        *(item.value for item in ScopeBasis),
        *(item.value for item in RelianceBasis),
    )
)


# ---------------------------------------------------------------- guards


class GuardTargetScope(str, Enum):
    """Which fact targets a declared reason's rows are about (Issue #325, E4).

    A declaration without a target scope has no mapping: its rows are
    ``TARGET_UNMAPPED`` and block (fail-closed).  ``PAIR_WIDE`` maps every row
    of the reason onto **every** fact target of the pair (both sides and the
    pair, every slot), so guards and reliance intersect as soon as the evidence
    relies on a guarded kind anywhere: the widest, most conservative mapping.
    A row's own side or object never narrows it, so mistaking the side or the
    object of a row can never spare an evidence.  Narrower scopes (per side,
    per object) are added only with an authority-owned target mapping.
    """

    PAIR_WIDE = "PAIR_WIDE"


#: Every fact target of a pair (3 sides x 4 slots): what ``PAIR_WIDE`` maps a row onto.
PAIR_FACT_TARGETS: FrozenSet[FactTarget] = frozenset(
    FactTarget(side, slot) for side in FactSide for slot in FactSlot
)


@dataclass(frozen=True)
class GuardDeclaration:
    """One reason's declared guards and where the declaration's evidence lives.

    ``basis`` names the tests that back the declaration (Issue #325 Must: the
    producer that guarantees the fact, the boundary test, a representative
    pair, the metamorphic test).  ``target_scope`` says which fact targets the
    reason's rows are about (``None``: unmapped, the rows block).
    """

    reason_id: str
    guards: FrozenSet[FactKind]
    basis: str
    target_scope: Optional[GuardTargetScope] = None
    #: The lanes whose evidence the declaration may spare (Issue #344).  The
    #: conditional column only by default: a declaration is admitted for the
    #: main verdict (``Lane.UNCONDITIONAL``) only by naming it here, with the
    #: evidence that lane requires.
    admitted_lanes: FrozenSet["Lane"] = frozenset({Lane.CONDITIONAL})

    def __post_init__(self) -> None:
        if type(self.reason_id) is not str or not self.reason_id:
            raise TypeError("a guard declaration names an exact reason id")
        if type(self.basis) is not str or not self.basis:
            raise TypeError("a guard declaration names the evidence it rests on")
        guards = frozenset(self.guards)
        if not guards or any(type(kind) is not FactKind for kind in guards):
            raise TypeError("a guard declaration lists one or more exact FactKind values")
        if not guards <= CONCRETE_FACT_KINDS:
            raise ValueError("guards name concrete fact kinds (UNKNOWN_PROVENANCE is not a fact)")
        if self.target_scope is not None and type(self.target_scope) is not GuardTargetScope:
            raise TypeError("a guard declaration's target scope is an exact GuardTargetScope")
        lanes = frozenset(self.admitted_lanes)
        if not lanes or any(type(lane) is not Lane for lane in lanes):
            raise TypeError("a guard declaration is admitted for one or more exact Lane values")
        object.__setattr__(self, "guards", guards)
        object.__setattr__(self, "admitted_lanes", lanes)

    def admits(self, lane: "Lane") -> bool:
        return lane in self.admitted_lanes

    def to_json(self) -> Mapping[str, Any]:
        return {
            "reason_id": self.reason_id,
            "guards": sorted(kind.value for kind in self.guards),
            "basis": self.basis,
            "target_scope": None if self.target_scope is None else self.target_scope.value,
            "admitted_lanes": sorted(lane.value for lane in self.admitted_lanes),
        }


_GUARD_REGISTRY_FACTORY_TOKEN = object()


@dataclass(frozen=True, init=False)
class SealedGuardRegistry:
    """reason id -> declared guards.  Undeclared reasons guard every fact."""

    _declarations: Mapping[str, GuardDeclaration]
    digest: str

    def __init__(self, declarations, digest, *, _token=None):
        if _token is not _GUARD_REGISTRY_FACTORY_TOKEN:
            raise ValueError("guard registries are built by SealedGuardRegistry.build")
        object.__setattr__(self, "_declarations", dict(declarations))
        object.__setattr__(self, "digest", digest)

    @classmethod
    def build(
        cls,
        declarations: Iterable[GuardDeclaration],
        *,
        known_reason_ids: Optional[FrozenSet[str]] = None,
    ) -> "SealedGuardRegistry":
        """Seal ``declarations``; each reason at most once and (when given) a known reason."""

        indexed: dict = {}
        for declaration in declarations:
            if type(declaration) is not GuardDeclaration:
                raise TypeError("a guard registry accepts exact GuardDeclaration values")
            if declaration.reason_id in indexed:
                raise ValueError(f"duplicate guard declaration: {declaration.reason_id}")
            if known_reason_ids is not None and declaration.reason_id not in known_reason_ids:
                raise ValueError(f"guard declaration for an unregistered reason: {declaration.reason_id}")
            indexed[declaration.reason_id] = declaration
        ordered = dict(sorted(indexed.items()))
        digest = authority_digest({
            "schema": OBLIGATION_SCOPE_SCHEMA,
            "declarations": [item.to_json() for item in ordered.values()],
        })
        return cls(ordered, digest, _token=_GUARD_REGISTRY_FACTORY_TOKEN)

    def guards_for(self, reason_id: str) -> Optional[FrozenSet[FactKind]]:
        """The declared guards, or ``None`` when the reason declares none (= every fact)."""

        declaration = self._declarations.get(reason_id)
        return None if declaration is None else declaration.guards

    def declaration_for(self, reason_id: str) -> Optional[GuardDeclaration]:
        return self._declarations.get(reason_id)

    def declared_reason_ids(self) -> Tuple[str, ...]:
        return tuple(self._declarations)

    def to_json(self) -> Mapping[str, Any]:
        """The declarations and the digest (what a report names a registry by)."""

        return {
            "digest": self.digest,
            "declarations": [item.to_json() for item in self._declarations.values()],
        }


#: Where the evidence of a SAT-safety declaration lives (Issue #325 Must: the
#: guaranteed fact, the boundary, a representative pair, the metamorphic layer).
_SAT_SAFETY_DECLARATION_BASIS = (
    "E4 C2 (AC11, replaces the C2 concrete discharge list): the three SAT-safety obligations guarantee "
    "that the symbolic counterexample's SMT model is a real behaviour (proof.sat_safety_resolution: "
    "replay of the witness, safety of the analysis it was drawn from, the case partition); a concrete "
    "difference is two runs of the binaries and reads no SMT model (the witness is only an input choice). "
    "Boundary: tests/unit/test_issue325_e4_scope_mechanism.py (no production code creates an "
    "SMT_MODEL_REALIZABILITY handle). Representative pair: tests/fixtures/pcode_concrete/"
    "loopmult10_foo_N_B10_O_B10. Metamorphic: tests/unit/test_issue325_e4_concrete_metamorphic.py "
    "(the SAT-safety producer reaches the evidence only through the choice of analysis, which the "
    "reliance records as TYPE_HYPOTHESIS; the storage that choice yields is not checked by the runs beyond "
    "refusing an argument register left out, and stays the residual assumption CONCRETE_CALLING_CONVENTION). "
    "counterexample_replay_unproven has no natural representative pair; it is "
    "declared because AC11 reproduces the C2 contract for all three, and the metamorphic replay that "
    "turns every blocker into the replay type backs it."
)

#: Where the evidence of a loop-summary declaration lives (Issue #325 E4 C3).
_LOOP_SUMMARY_DECLARATION_BASIS = (
    "E4 C3: the two loop obligations guarantee that a loop summary the SMT formula reads is the loop's "
    "value -- a quarantined structural recurrence proposal is the loop's closed form "
    "(recurrence_proposal_validation_unproven, checker.recurrence_stage), two counted-loop summaries "
    "compute the same expression (loop_exact_summary_relation_unproven, "
    "proof.strategies.pairwise_services.loop_summary).  A concrete difference executes the loops as "
    "instructions and reads no summary.  A quarantined proposal's content never enters the returns, "
    "the parameters or the return facts the concrete adapter reads; its presence only selects the "
    "analysis path (no bounded refinement while it is open, analysis.returns.analyze_function), and "
    "what that path yields is read as PARAMETER_STORAGE / RETURN_* facts the reliance records.  The runs "
    "refuse only an argument register left out (an undefined read); a wrong storage, width or observation "
    "position is not detected and stays a residual assumption (CONCRETE_CALLING_CONVENTION / "
    "CONCRETE_RETURN_OBSERVATION).  "
    "Boundary: tests/unit/test_issue325_e4_scope_mechanism.py (no production code creates a "
    "LOOP_SUMMARY_VALIDITY handle).  Representative pairs (natural: the row active, the concrete "
    "difference confirmed after SMT witnesses whose runs returned equal registers): "
    "tests/fixtures/pcode_concrete/loopmult10_foo_N_B1_O_B1, loop5_f_N_B1_O_B1.  Metamorphic: "
    "tests/unit/test_issue325_e4_loop_call_metamorphic.py (an altered closed form, the relation "
    "rows retyped: the analyses and the pinned evidence do not change).  Not declared: "
    "loop_summary_structure_correspondence_unproven and summary_return_partition_totality_unproven "
    "(no SMT witness of a pair whose only other rows are SAT-safety returned equal registers)."
)

#: Where the evidence of the call-effect declaration lives (Issue #325 E4 C4).
_CALL_EFFECT_DECLARATION_BASIS = (
    "E4 C4: pure_call_semantics_unproven guarantees that a call the SMT formula models as a value "
    "function is one -- the callee is total, trap-free and scalar, its effect summary complete, its "
    "dependency closure / recursive SCC proven, its target internal (authority.domains.call_effect: "
    "classify_call_eligibility_blocker; checker.preflight_gate).  A concrete difference executes the "
    "callee as instructions of the same program and reads no call summary: a call leaving the program "
    "(an external symbol, an indirect target that is not a known entry) stops the run "
    "(LEFT_PROGRAM_CODE / CALL_TARGET_NOT_KNOWN_ENTRY), a trap is not RETURNED, a read of writable "
    "image memory is a hazard.  Indirect paths: the callee's recovered parameters feed the caller's "
    "implicit pass-through parameters and the bounded call refinement shapes the returns the "
    "parameters are synchronized from; both are read as PARAMETER_STORAGE, which the reliance records.  "
    "The runs refuse only an argument register left out (an undefined read); a wrong storage, width or "
    "observation position is not detected and stays a residual assumption (CONCRETE_CALLING_CONVENTION / "
    "CONCRETE_RETURN_OBSERVATION).  "
    "Boundary: tests/unit/test_issue325_e4_scope_mechanism.py (no production code creates a "
    "CALL_EFFECT_SUMMARY handle).  Representative pair (natural: the row active, the concrete "
    "difference confirmed after an SMT witness whose runs returned equal registers): "
    "tests/fixtures/pcode_concrete/factorial_factorial_N_B11_O_B9.  Metamorphic: "
    "tests/unit/test_issue325_e4_loop_call_metamorphic.py (every direct call made ineligible as "
    "not total / trap-free: the analyses and the pinned evidence do not change).  Not declared: "
    "callsite_correspondence_unproven (no SMT witness of a pair carrying it ran to equal registers)."
)

#: The production declarations (Issue #325 E4; one domain per commit, each with
#: the evidence the Issue's Must lists).  A reason without a declaration guards
#: every fact.
PRODUCTION_GUARD_DECLARATIONS: Tuple[GuardDeclaration, ...] = tuple(
    GuardDeclaration(
        reason_id,
        frozenset({FactKind.SMT_MODEL_REALIZABILITY}),
        basis=_SAT_SAFETY_DECLARATION_BASIS,
        target_scope=GuardTargetScope.PAIR_WIDE,
    )
    for reason_id in (
        "counterexample_analysis_safety_unproven",
        "counterexample_partition_replay_ambiguous",
        "counterexample_replay_unproven",
    )
) + tuple(
    GuardDeclaration(
        reason_id,
        frozenset({FactKind.LOOP_SUMMARY_VALIDITY}),
        basis=_LOOP_SUMMARY_DECLARATION_BASIS,
        target_scope=GuardTargetScope.PAIR_WIDE,
    )
    for reason_id in (
        "recurrence_proposal_validation_unproven",
        "loop_exact_summary_relation_unproven",
    )
) + (
    GuardDeclaration(
        "pure_call_semantics_unproven",
        frozenset({FactKind.CALL_EFFECT_SUMMARY}),
        basis=_CALL_EFFECT_DECLARATION_BASIS,
        target_scope=GuardTargetScope.PAIR_WIDE,
    ),
)

#: The sealed reason registries whose ids a declaration may name
#: (``module:attribute``).  A unit test pins this list against every
#: module-level ``SealedReasonRegistry.build`` in the authority layer.
PRODUCTION_REASON_REGISTRIES: Tuple[str, ...] = (
    "scripts.function_tracer_pcode.authority.domains.abi_width_readonly:ABI_WIDTH_READONLY_REASON_REGISTRY",
    "scripts.function_tracer_pcode.authority.domains.analysis_limitation:ANALYSIS_LIMITATION_REASON_REGISTRY",
    "scripts.function_tracer_pcode.authority.domains.call_effect:CALL_EFFECT_REASON_REGISTRY",
    "scripts.function_tracer_pcode.authority.domains.cross_side_identity:CROSS_SIDE_IDENTITY_REASON_REGISTRY",
    "scripts.function_tracer_pcode.authority.domains.loop_recurrence:LOOP_REASON_REGISTRY",
    "scripts.function_tracer_pcode.authority.domains.return_coverage:RETURN_COVERAGE_REASON_REGISTRY",
    "scripts.function_tracer_pcode.authority.domains.return_outcome:RETURN_OUTCOME_REASON_REGISTRY",
    "scripts.function_tracer_pcode.authority.domains.sat_safety:SAT_SAFETY_REASON_REGISTRY",
    "scripts.function_tracer_pcode.authority.lifecycle.production_signals:COMPARISON_CLOSURE_REASON_REGISTRY",
    "scripts.function_tracer_pcode.authority.process.operational_extraction:OPERATIONAL_REASON_REGISTRY",
    "scripts.function_tracer_pcode.authority.process.supervisor:PROCESS_COMPLETION_REASON_REGISTRY",
    "scripts.function_tracer_pcode.authority.process.supervisor:PROCESS_DURABLE_REASON_REGISTRY",
)


def production_reason_ids() -> FrozenSet[str]:
    """Every reason id of the production sealed registries (imported lazily: no cycle)."""

    ids = set()
    for spec in PRODUCTION_REASON_REGISTRIES:
        module_name, attribute = spec.split(":")
        registry = getattr(import_module(module_name), attribute)
        ids.update(definition.reason_id for definition in registry.snapshot())
    return frozenset(ids)


@lru_cache(maxsize=1)
def production_guard_registry() -> SealedGuardRegistry:
    """The production guard registry (sealed once per process)."""

    known = production_reason_ids() if PRODUCTION_GUARD_DECLARATIONS else None
    return SealedGuardRegistry.build(PRODUCTION_GUARD_DECLARATIONS, known_reason_ids=known)


# ---------------------------------------------------------------- evidence


@dataclass(frozen=True)
class ScopedEvidence:
    """One decisive evidence as the scope evaluation sees it."""

    evidence_id: str
    proof_kind: str
    family: ProofFamily
    relies_on: ReliesOn

    def __post_init__(self) -> None:
        if type(self.evidence_id) is not str or not self.evidence_id:
            raise TypeError("a scoped evidence names its receipt")
        if type(self.relies_on) is not ReliesOn:
            raise TypeError("a scoped evidence carries an exact ReliesOn")
        if self.family in ALL_FACT_FAMILIES and self.relies_on.basis is not RelianceBasis.ALL_FACTS:
            raise ValueError(f"{self.family.value} evidence relies on every fact")

    @property
    def side(self) -> DecisionSide:
        return FAMILY_SIDE[self.family]

    def to_json(self) -> Mapping[str, Any]:
        return {
            "evidence_id": self.evidence_id,
            "proof_kind": self.proof_kind,
            "family": self.family.value,
            "side": self.side.value,
            "relies_on_basis": self.relies_on.basis.value,
            "relies_on_digest": self.relies_on.digest,
        }


def scoped_evidence(
    proof_kind: str, evidence_id: str, *, relies_on: Optional[ReliesOn] = None,
) -> ScopedEvidence:
    """The evidence of one decisive receipt.

    SMT families rely on every fact whatever is passed.  A family that may be
    narrowed relies on what its producer supplied, or on every fact (unknown
    provenance) when nothing was supplied.
    """

    family = FAMILY_BY_PROOF_KIND[proof_kind]
    if family in ALL_FACT_FAMILIES:
        if relies_on is not None and relies_on.basis is not RelianceBasis.ALL_FACTS:
            raise ValueError(f"{family.value} evidence cannot carry a narrowed reliance")
        reliance = ReliesOn.all_facts()
    else:
        reliance = relies_on if relies_on is not None else ReliesOn.unknown_provenance(
            reason="the producer supplied no reliance",
        )
    return ScopedEvidence(evidence_id, proof_kind, family, reliance)


# ---------------------------------------------------------------- evaluation


def declaration_fact_targets(declaration: GuardDeclaration) -> Optional[FrozenSet[FactTarget]]:
    """The fact targets the rows of a declared reason are about, or ``None`` when
    the declaration maps none (the rows block: ``TARGET_UNMAPPED``).

    The mapping is a property of the declaration (its ``target_scope``), never of
    one row: every row of a reason is judged the same way, so a verdict stays a
    property of the cause.
    """

    if declaration.target_scope is GuardTargetScope.PAIR_WIDE:
        return PAIR_FACT_TARGETS
    return None


def judge_scope_basis(
    *,
    decision_effect: Any,
    reason_id: Any,
    side: DecisionSide,
    reliance_basis: RelianceBasis,
    refs: Iterable[FactRef],
    registry: SealedGuardRegistry,
) -> ScopeBasis:
    """Why one row does or does not block one evidence (the one blocking rule).

    Plain values only, so the authority's evaluation and a reader that rebuilds
    a verdict from a serialized result (``reporting.concrete_evaluation``) run
    the same function.  The order is the rule's: the effect, then an evidence
    that relies on every fact, then a reason without guards, then a row without
    a target mapping, and only then the intersection.
    """

    if decision_effect not in BLOCKING_EFFECTS[side]:
        return ScopeBasis.EFFECT_NOT_APPLICABLE
    if reliance_basis is RelianceBasis.ALL_FACTS:
        return ScopeBasis.RELIES_ON_ALL_FACTS
    if reliance_basis is not RelianceBasis.CLOSURE:
        # UNKNOWN_PROVENANCE, or anything that is not a recorded closure
        return ScopeBasis.RELIES_ON_UNKNOWN_PROVENANCE
    declaration = registry.declaration_for(reason_id) if type(reason_id) is str else None
    if declaration is None:
        return ScopeBasis.GUARDS_UNDECLARED
    targets = declaration_fact_targets(declaration)
    if targets is None:
        return ScopeBasis.TARGET_UNMAPPED
    guards = declaration.guards
    if any(ref.kind in guards and ref.target in targets for ref in refs):
        return ScopeBasis.INTERSECTS
    return ScopeBasis.DISJOINT


def judge_scope_basis_for_lane(
    *,
    lane: Lane,
    decision_effect: Any,
    reason_id: Any,
    side: DecisionSide,
    reliance_basis: RelianceBasis,
    refs: Iterable[FactRef],
    registry: SealedGuardRegistry,
) -> ScopeBasis:
    """``judge_scope_basis`` with the lane's admission of the declaration (Issue #344).

    A row the lane-free rule spares as ``DISJOINT`` still blocks when its
    reason's declaration is not admitted for ``lane``
    (``DECLARATION_NOT_ADMITTED_FOR_LANE``).  Every other basis is the
    lane-free rule's (they either block already or do not depend on a
    declaration).  The authority and the report rebuild call this function.
    """

    if type(lane) is not Lane:
        raise TypeError("a scope judgment names an exact Lane")
    basis = judge_scope_basis(
        decision_effect=decision_effect,
        reason_id=reason_id,
        side=side,
        reliance_basis=reliance_basis,
        refs=refs,
        registry=registry,
    )
    if basis is ScopeBasis.DISJOINT:
        declaration = registry.declaration_for(reason_id)
        if declaration is None or not declaration.admits(lane):
            return ScopeBasis.DECLARATION_NOT_ADMITTED_FOR_LANE
    return basis


def _judge(row: Any, evidence: ScopedEvidence, registry: SealedGuardRegistry, lane: Lane) -> ScopeBasis:
    reliance = evidence.relies_on
    return judge_scope_basis_for_lane(
        lane=lane,
        decision_effect=row.decision_effect,
        reason_id=row.reason_id,
        side=evidence.side,
        reliance_basis=reliance.basis,
        refs=reliance.refs,
        registry=registry,
    )


def scope_basis_blocks(basis: ScopeBasis) -> bool:
    """A basis blocks unless it is ``EFFECT_NOT_APPLICABLE`` or ``DISJOINT``."""

    return basis not in _SPARING_BASES


@dataclass(frozen=True)
class CauseScope:
    """The verdicts of one cause against each recorded evidence (in evidence order).

    A verdict depends only on the cause (its reason, decision_effect and
    target), never on the occurrence, so the record keeps one entry per cause;
    every active row with that ``cause_id`` has these verdicts.
    """

    cause_id: str
    guards_declared: bool
    bases: Tuple[ScopeBasis, ...]

    def blocks(self, index: int) -> bool:
        return scope_basis_blocks(self.bases[index])

    def to_json(self) -> Mapping[str, Any]:
        return {
            "cause_id": self.cause_id,
            "guards_declared": self.guards_declared,
            "bases": [basis.value for basis in self.bases],
        }


@dataclass(frozen=True)
class ObligationScopeRecord:
    """The cause-by-cause answer of one scope evaluation (what blocked what, and why).

    ``rows_digest`` is the digest of the evaluated active rows' keys
    ``(occurrence_id, cause_id)`` in projection order, so a reader can check
    the record against the relation rows it explains.  A basis is "blocks"
    unless it is ``EFFECT_NOT_APPLICABLE`` or ``DISJOINT``.

    ``bound_to_receipt`` is true when some evidence relies on a narrowed
    closure: only then can the evaluation differ from the plain
    ``decision_effect`` rule, and the finalizer then puts ``record_digest``
    into the receipt's authority input.  A record whose evidence all relies on
    every fact is fully determined by the projection and the receipts, and the
    receipt keeps its pre-#325 digest.
    """

    lane: Lane
    result_occurrence_id: str
    lifecycle_projection_digest: str
    guard_registry_digest: str
    evidence: Tuple[ScopedEvidence, ...]
    row_count: int
    rows_digest: str
    causes: Tuple[CauseScope, ...]

    @property
    def bound_to_receipt(self) -> bool:
        return any(not item.relies_on.universal for item in self.evidence)

    def evidence_unblocked(self, index: int) -> bool:
        return not any(cause.blocks(index) for cause in self.causes)

    def side_decisive(self, side: DecisionSide) -> bool:
        """Some decisive evidence of ``side`` is left unblocked by every active row."""

        return any(
            item.side is side and self.evidence_unblocked(index)
            for index, item in enumerate(self.evidence)
        )

    def _body(self) -> Mapping[str, Any]:
        return {
            "schema": OBLIGATION_SCOPE_SCHEMA,
            "lane": self.lane.value,
            "result_occurrence_id": self.result_occurrence_id,
            "lifecycle_projection_digest": self.lifecycle_projection_digest,
            "guard_registry_digest": self.guard_registry_digest,
            "bound_to_receipt": self.bound_to_receipt,
            "evidence": [
                {**item.to_json(), "unblocked": self.evidence_unblocked(index)}
                for index, item in enumerate(self.evidence)
            ],
            "row_count": self.row_count,
            "rows_digest": self.rows_digest,
            "causes": [cause.to_json() for cause in self.causes],
        }

    @property
    def record_digest(self) -> str:
        return authority_digest(self._body())

    def to_json(self) -> Mapping[str, Any]:
        return {**self._body(), "record_digest": self.record_digest}


def rows_digest(rows: Sequence[Any]) -> str:
    """The digest of active rows' keys ``(occurrence_id, cause_id)`` in the given order."""

    return authority_digest([[row.occurrence_id, row.cause_id] for row in rows])


def evaluate_obligation_scope(
    *,
    lane: Lane,
    result_occurrence_id: str,
    lifecycle_projection_digest: str,
    rows: Sequence[Any],
    evidence: Iterable[ScopedEvidence],
    registry: Optional[SealedGuardRegistry] = None,
) -> ObligationScopeRecord:
    """Evaluate every active row against every decisive evidence (the one blocking rule).

    A row that applies to a side and shares a fact with the evidence's reliance
    blocks it; ``ScopeBasis`` says why for each (cause, evidence).
    """

    registry = production_guard_registry() if registry is None else registry
    if type(registry) is not SealedGuardRegistry:
        raise TypeError("scope evaluation needs a SealedGuardRegistry")
    lane = Lane(lane)
    unique: list = []
    seen_kinds = set()
    for item in evidence:
        if type(item) is not ScopedEvidence:
            raise TypeError("scope evaluation reads ScopedEvidence only")
        if item.proof_kind in seen_kinds:
            continue
        seen_kinds.add(item.proof_kind)
        unique.append(item)
    scoped = tuple(unique)
    rows = tuple(rows)
    by_cause: dict = {}
    for row in rows:
        scope = CauseScope(
            cause_id=row.cause_id,
            guards_declared=registry.guards_for(row.reason_id) is not None,
            bases=tuple(_judge(row, item, registry, lane) for item in scoped),
        )
        seen = by_cause.setdefault(row.cause_id, scope)
        if seen != scope:
            # a verdict must be a property of the cause; two rows of one cause
            # judged differently means a mapping read something else (fail loudly)
            raise ValueError(f"rows of cause {row.cause_id} were judged differently")
    return ObligationScopeRecord(
        lane=lane,
        result_occurrence_id=result_occurrence_id,
        lifecycle_projection_digest=lifecycle_projection_digest,
        guard_registry_digest=registry.digest,
        evidence=scoped,
        row_count=len(rows),
        rows_digest=rows_digest(rows),
        causes=tuple(by_cause[key] for key in sorted(by_cause)),
    )


__all__ = [
    "ALL_FACT_FAMILIES",
    "BLOCKING_EFFECTS",
    "DecisionSide",
    "FAMILY_BY_PROOF_KIND",
    "GuardDeclaration",
    "GuardTargetScope",
    "Lane",
    "MAX_SCOPE_EVIDENCE",
    "OBLIGATION_SCOPE_SCHEMA",
    "PAIR_FACT_TARGETS",
    "ObligationScopeRecord",
    "PRODUCTION_GUARD_DECLARATIONS",
    "PRODUCTION_REASON_REGISTRIES",
    "ProofFamily",
    "CauseScope",
    "SCOPE_VOCABULARY_MAX_CHARS",
    "ScopeBasis",
    "ScopedEvidence",
    "SealedGuardRegistry",
    "evaluate_obligation_scope",
    "production_guard_registry",
    "declaration_fact_targets",
    "judge_scope_basis",
    "judge_scope_basis_for_lane",
    "production_reason_ids",
    "rows_digest",
    "scope_basis_blocks",
    "scoped_evidence",
]
