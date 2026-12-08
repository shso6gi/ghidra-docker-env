# -*- coding: utf-8 -*-
"""Concrete-execution evaluation: a baseline tree against a treatment tree (Issue #323, C4).

Usage::

    python3 -B -m scripts.function_tracer_pcode.reporting.concrete_evaluation \\
        --baseline <tree run with EQBENCH_CONCRETE_STAGES=none> \\
        --treatment <tree run with EQBENCH_CONCRETE_STAGES=witness_replay> \\
        [--json report.json] [--pairs pairs.tsv] [--allow-difference NAME ...]

The two trees are meant to differ in the concrete-execution setting only: same
source, same analysis config apart from the concrete fields, same pairs, same
binaries.  The report first checks that (``conditions``); a difference it finds
makes the comparison *not comparable* (exit 4) unless it is named with
``--allow-difference``, and the report says which differences were allowed.

What is counted, and kept apart:

* **main** -- the unconditional ``canonical_outcome`` (pair status);
* **conditional** -- the assumption-dependent ``conditional_outcome``; a
  conditional ``NOT_EQ`` is never counted as a ``NOT_EQ``;
* **concrete difference** -- a replay that established a difference
  (``CONDITIONAL_CONCRETE_COUNTEREXAMPLE``), whatever the conditional column
  then says.  A diagnostic fact, not a verdict.

Sections: the setting each pair actually ran under against its tree's manifest;
main and conditional transitions; Eq false ``NOT_EQ`` and Neq detection (by
ground truth, and the Neq-Core view); concrete differences (pairs, function
pairs, witnesses); confirmed pairs held at conditional ``UNKNOWN`` by other
blockers, per reason, per combination and per sole remaining reason; the rows
a confirmed difference was not blocked by (``spared``: non-applicability under
the guard declarations, Issue #325 E4); why a replay was not run or
established nothing; cost against the baseline.

What blocked or spared a confirmed difference is read from the pair's own
record (``conditional_obligation_scope``: one basis per cause and evidence),
named by the result's ``c_active_base``; no list of reasons is kept here.  When
the record names the production guard registry, the bases are also rebuilt
with the authority's rule (``obligation_scope.judge_scope_basis``) from the
rows and the evidence's recorded reliance, and the record, the rebuild and the
conditional verdict must agree pair by pair.

Every count comes from the pair status, the result JSON in the pair log, the
runtime receipt and the run manifest.  Nothing is read as zero or as a match
when it cannot be read: missing and unreadable records are counted on their own.
The integrity section checks the aggregate against those records (the pair
status and the result JSON agree, the concrete artifact digests verify, the
scope record, its rebuild and the conditional verdict agree).  The
report never feeds a verdict.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, Iterable, Iterator, List, Mapping, Optional, Sequence, Set, Tuple

from scripts.function_tracer_pcode.reporting.pair_outcomes import (
    HALVES,
    LABEL_EQ,
    LABEL_NEQ,
    PairKey,
    PairOutcome,
    load_pair_outcomes,
    neq_core_excluded,
    normalized_sha256,
)

REPORT_SCHEMA = "concrete-evaluation-report-v5"
RUN_MANIFEST_FILE = "run_manifest.txt"

EXIT_OK = 0
EXIT_USAGE = 1
EXIT_NOT_COMPARABLE = 4
EXIT_INTEGRITY = 5

OUTCOME_NOT_EQ = "NOT_EQ"
OUTCOME_UNKNOWN = "UNKNOWN"

#: The proof kind of a concrete difference in a scope record.
CONCRETE_PROOF_KIND = "CONDITIONAL_CONCRETE_COUNTEREXAMPLE"

#: Lane states (``conditional_lane`` diagnostic) in which the lane reached the
#: concrete record: it carries the replay's record whenever it was given one.
LANE_RAN_STATES = frozenset({"issued", "non_decisive", "not_constructed", "over_receipt_bound"})

#: Environment rows of the run manifest whose difference changes what a run
#: measures (tool versions and resource limits).
ENVIRONMENT_KEYS = (
    "python_version", "ghidra_version", "java_version", "z3_version",
    "cgroup_memory_max", "cgroup_cpu_max",
)

# Witness-level classes of a replay that established nothing.
CLASS_INPUT_REFUSED = "input_refused"
CLASS_OBSERVATION_REFUSED = "observation_refused"
CLASS_HAZARD = "hazard"
CLASS_MONITOR_INCOMPLETE = "monitor_incomplete"
CLASS_LIMIT = "limit"
CLASS_DID_NOT_RETURN = "did_not_return"
CLASS_NO_DIFFERENCE = "no_difference"
CLASS_UNRECOGNISED = "unrecognised"

_LIMIT_TERMINATIONS = frozenset({"TIME_LIMIT", "STEP_LIMIT", "RESOURCE_LIMIT"})


def _concrete_vocabulary() -> Tuple[str, ...]:
    from scripts.function_tracer_pcode.proof.concrete_counterexample import (
        CONCRETE_BUDGET_EXHAUSTED,
        CONCRETE_EXECUTOR_UNAVAILABLE,
        CONCRETE_NO_DEADLINE,
        CONCRETE_NO_WITNESS,
        CONCRETE_NOT_CONFIRMED,
        CONCRETE_PLAN_REFUSED,
        CONCRETE_SIDE_UNAVAILABLE,
    )

    return (
        CONCRETE_NO_WITNESS, CONCRETE_EXECUTOR_UNAVAILABLE, CONCRETE_SIDE_UNAVAILABLE,
        CONCRETE_PLAN_REFUSED, CONCRETE_NOT_CONFIRMED, CONCRETE_BUDGET_EXHAUSTED,
        CONCRETE_NO_DEADLINE,
    )


def production_guard_registry() -> Any:
    """The guard registry the scope rule is evaluated with in production (the authority's)."""
    from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
        production_guard_registry as registry,
    )

    return registry()


# --------------------------------------------------------------------------
# Per-pair facts (each result payload is read once)
# --------------------------------------------------------------------------


@dataclass
class PairFacts:
    """What the report needs of one pair of one tree."""

    key: PairKey
    label: str
    neq_core: bool
    outcome: str
    conditional: Optional[str]
    left_sha256: Optional[str]
    right_sha256: Optional[str]
    payload_read: bool = False
    payload_final_outcome: Optional[str] = None
    payload_conditional: Optional[str] = None
    status_receipt_conditional: Optional[str] = None
    status_receipt_occurrence: Optional[str] = None
    status_receipt_premise_kinds: Tuple[str, ...] = ()
    result_occurrence_id: Optional[str] = None
    setting: Optional[Mapping[str, Any]] = None
    #: Issue #348: the execution binding column (what the pair actually ran under)
    binding: Any = None
    #: Issue #348: whether the log's result is the one the verified status signed
    #: (``None`` for a status that signs no child result, or that does not verify)
    payload_signed: Optional[bool] = None
    #: Issue #348 PR-B: how the signed status ended (``pair_status_finalization``) and the
    #: binding its signed target names (a claim unless the finalization is verified)
    finalization: Optional[str] = None
    target_binding: Optional[str] = None
    lane: Optional[str] = None
    lane_skipped: Optional[str] = None
    lane_external_proof_kind: Optional[str] = None
    #: Issue #336: the lane found no record event of R's artifact in the sealed stream
    lane_concrete_not_in_stream: bool = False
    lane_seconds: Optional[float] = None
    concrete: Optional[Mapping[str, Any]] = None
    #: Issue #336: the issued evidence record (the result's column), when there is one
    concrete_evidence_column: Optional[Mapping[str, Any]] = None
    concrete_digest_ok: Optional[bool] = None
    #: Issue #336 (E3 stage 2): the concrete evidence producer's record (R before the decision)
    producer: Optional[Mapping[str, Any]] = None
    #: ``c_active_base`` as ``(occurrence_id, cause_id, reason_id, decision_effect)``, in order
    active_rows: Tuple[Tuple[str, str, str, str], ...] = ()
    #: Issue #325: the conditional column's obligation-scope record (``None`` without one)
    scope_record: Optional[Mapping[str, Any]] = None
    ground_truth: Optional[str] = None
    #: Issue #344: the NOT_EQ contract column and its builder's diagnostic state
    not_eq_contract: Optional[Mapping[str, Any]] = None
    not_eq_contract_state: Optional[Mapping[str, Any]] = None
    #: Issue #344 PR-B: the ``contradiction_records`` column (an EQ / concrete pair's class)
    contradiction_records: Optional[Any] = None
    not_eq_contract_seconds: Optional[float] = None
    decision_receipt_digest: Optional[str] = None
    #: Issue #344: the pair's own objects a contract column is joined against
    #: (decision / conditional receipts, the main scope, the canonical bundle's
    #: decisive receipts, the completed counterexample replays, the conditional
    #: receipt's P-code premise)
    contract_refs: Optional[Mapping[str, Any]] = None

    @property
    def function_pair(self) -> Tuple[str, str]:
        return (self.key[0], self.key[1])

    @property
    def concrete_payload(self) -> Mapping[str, Any]:
        payload = (self.concrete or {}).get("artifact_payload")
        return payload if isinstance(payload, Mapping) else {}

    @property
    def concrete_decisive(self) -> bool:
        return bool(self.concrete_payload.get("proof_kind"))

    @property
    def replays(self) -> List[Mapping[str, Any]]:
        attempts = (self.concrete or {}).get("attempts")
        replays = attempts.get("replays") if isinstance(attempts, Mapping) else self.concrete_payload.get("replays")
        return [r for r in replays if isinstance(r, Mapping)] if isinstance(replays, list) else []

    @property
    def concrete_evidence(self) -> Optional[Mapping[str, Any]]:
        """The evidence record (Issue #336): the result's column for an issued one,
        else the record written with the replay (``None`` without one)."""
        if isinstance(self.concrete_evidence_column, Mapping):
            return self.concrete_evidence_column
        evidence = (self.concrete or {}).get("evidence")
        return evidence if isinstance(evidence, Mapping) and "core" in evidence else None

    @property
    def evidence_core(self) -> Mapping[str, Any]:
        core = (self.concrete_evidence or {}).get("core")
        return core if isinstance(core, Mapping) else {}

    @property
    def concrete_observation(self) -> Optional[Mapping[str, Any]]:
        """The classification of a confirmed difference: the evidence's, else (a
        refused one) the attempts', else (a record before #336) the payload's."""
        for record in (
            self.evidence_core.get("observation"),
            ((self.concrete or {}).get("attempts") or {}).get("observation"),
            self.concrete_payload.get("observation"),
        ):
            if isinstance(record, Mapping):
                return record
        return None

    @property
    def issuance(self) -> Optional[Mapping[str, Any]]:
        issuance = (self.concrete or {}).get("issuance")
        return issuance if isinstance(issuance, Mapping) else None

    @property
    def concrete_seconds(self) -> Optional[float]:
        diagnostics = (self.concrete or {}).get("diagnostics")
        value = diagnostics.get("seconds") if isinstance(diagnostics, Mapping) else None
        return float(value) if isinstance(value, (int, float)) and not isinstance(value, bool) else None


def _text(value: Any) -> Optional[str]:
    return value if isinstance(value, str) and value else None


def _number(value: Any) -> Optional[float]:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    return float(value)


def _receipt_facts(receipt: Any) -> Tuple[Optional[str], Optional[str], Tuple[str, ...]]:
    if not isinstance(receipt, Mapping):
        return None, None, ()
    kinds = []
    for premise in receipt.get("assumption_set") or ():
        if isinstance(premise, Mapping) and isinstance(premise.get("kind"), str):
            kinds.append(premise["kind"])
    return (
        _text(receipt.get("conditional_outcome")),
        _text(receipt.get("result_occurrence_id")),
        tuple(sorted(set(kinds))),
    )


def read_pair_facts(record: PairOutcome, ground_truth_manifest: Any = None) -> PairFacts:
    """One pair's facts from its status record and its result payload."""
    from scripts.function_tracer_pcode.proof.concrete_counterexample import (
        verify_concrete_record,
    )
    from scripts.function_tracer_pcode.reporting.outcome_transition import (
        final_result_payload,
    )

    receipt_conditional, receipt_occurrence, receipt_kinds = _receipt_facts(
        record.conditional_decision_receipt
    )
    facts = PairFacts(
        key=record.key,
        label=record.label,
        neq_core=record.label == LABEL_NEQ
        and not neq_core_excluded(record.sample_identity, record.function_name),
        outcome=record.outcome,
        conditional=record.conditional_outcome,
        left_sha256=normalized_sha256(record.left_binary_sha256),
        right_sha256=normalized_sha256(record.right_binary_sha256),
        status_receipt_conditional=receipt_conditional,
        status_receipt_occurrence=receipt_occurrence,
        status_receipt_premise_kinds=receipt_kinds,
        result_occurrence_id=record.result_occurrence_id,
    )
    facts.finalization = record.finalization
    facts.target_binding = record.target_execution_binding_digest
    if ground_truth_manifest is not None and record.label == LABEL_NEQ:
        fact, _reason = ground_truth_manifest.lookup(record.sample_identity, record.function_name)
        facts.ground_truth = getattr(fact, "semantic_ground_truth", None) if fact is not None else None
    payload = final_result_payload(record)
    if payload is None:
        return facts
    facts.payload_read = True
    from scripts.function_tracer_pcode.authority.decision.pair_status_authority import (
        FINALIZATION_RESOLVED,
        result_payload_preimage_digest,
    )

    if record.finalization == FINALIZATION_RESOLVED:
        facts.payload_signed = (
            record.payload_preimage_digest is not None
            and result_payload_preimage_digest(dict(payload)) == record.payload_preimage_digest
        )
    facts.payload_final_outcome = _text(payload.get("final_outcome"))
    facts.payload_conditional = _text(payload.get("conditional_outcome"))
    diagnostics = payload.get("diagnostics")
    diagnostics = diagnostics if isinstance(diagnostics, Mapping) else {}
    setting = diagnostics.get("concrete_execution_setting")
    facts.setting = setting if isinstance(setting, Mapping) else None
    # kept as found: a value that is not a record is ``invalid`` (``binding_state``)
    facts.binding = payload.get("concrete_execution_binding")
    producer = diagnostics.get("concrete_producer")
    if isinstance(producer, Mapping):
        facts.producer = producer
    # the evidence column is read whether or not a lane record exists (a column
    # without the lane's record naming it is an inconsistency: concrete_record_state)
    column = payload.get("conditional_concrete_evidence")
    if isinstance(column, Mapping):
        facts.concrete_evidence_column = column
    lane = diagnostics.get("conditional_lane")
    if isinstance(lane, Mapping):
        facts.lane = _text(lane.get("conditional_lane"))
        facts.lane_skipped = _text(lane.get("skipped"))
        facts.lane_external_proof_kind = _text(lane.get("proof_kind"))
        facts.lane_concrete_not_in_stream = lane.get("concrete_not_in_stream") is True
        concrete = lane.get("concrete_replay")
        if isinstance(concrete, Mapping):
            facts.concrete = concrete
            facts.concrete_digest_ok = bool(verify_concrete_record(
                concrete, evidence=column if isinstance(column, Mapping) else None,
            ))
    timings = diagnostics.get("timings")
    boundary = timings.get("boundary_seconds") if isinstance(timings, Mapping) else None
    if isinstance(boundary, Mapping):
        facts.lane_seconds = _number(boundary.get("conditional_lane"))
        facts.not_eq_contract_seconds = _number(boundary.get("not_eq_contract"))
    contract = payload.get("not_eq_contract")
    facts.not_eq_contract = contract if isinstance(contract, Mapping) else None
    contract_state = diagnostics.get("not_eq_contract")
    facts.not_eq_contract_state = contract_state if isinstance(contract_state, Mapping) else None
    facts.contradiction_records = payload.get("contradiction_records")
    decision = payload.get("decision_receipt")
    facts.decision_receipt_digest = _text(decision.get("receipt_digest")) if isinstance(decision, Mapping) else None
    rows = []
    for row in payload.get("c_active_base") or ():
        if isinstance(row, Mapping):
            rows.append(tuple(
                row.get(name) if isinstance(row.get(name), str) else ""
                for name in ("occurrence_id", "cause_id", "reason_id", "decision_effect")
            ))
    facts.active_rows = tuple(rows)
    scope = payload.get("conditional_obligation_scope")
    facts.scope_record = scope if isinstance(scope, Mapping) else None
    facts.contract_refs = _contract_refs(payload)
    return facts


def _contract_refs(payload: Mapping[str, Any]) -> Dict[str, Any]:
    """The pair objects a NOT_EQ contract column is joined against (small projections)."""

    def mapping(value: Any) -> Optional[Mapping[str, Any]]:
        return value if isinstance(value, Mapping) else None

    bundle = mapping(payload.get("canonical_result_finalization_bundle")) or {}
    decisive = []
    for item in bundle.get("decisive_proof_receipts") or ():
        inner = mapping(mapping(item) and item.get("payload")) if mapping(item) else None
        if inner is not None:
            decisive.append({
                "receipt_digest": inner.get("receipt_digest"),
                "proof_artifact_digest": inner.get("proof_artifact_digest"),
                "proof_kind": inner.get("proof_kind"),
            })
    replays = set()
    for item in payload.get("completed_recovery_proof_evidence") or ():
        evidence = mapping(mapping(item) and item.get("evidence")) if mapping(item) else None
        content = mapping(evidence.get("proof_content")) if evidence else None
        replay = mapping(content.get("counterexample_replay")) if content else None
        if replay and replay.get("formula_digest") and replay.get("model_digest"):
            replays.add((replay["formula_digest"], replay["model_digest"]))
    conditional = mapping(payload.get("conditional_decision_receipt"))
    pcode = {}
    for premise in (conditional or {}).get("assumption_set") or ():
        if mapping(premise) and premise.get("kind") == "CONCRETE_PCODE_SEMANTICS":
            for name, value in premise.get("payload") or ():
                if name in ("languages", "compiler_specs"):
                    pcode[name] = list(value)
    promotion = mapping(bundle.get("concrete_promotion_authority"))
    return {
        # Issue #344 PR-B: the promotion authority the decision was made with (setting on only)
        "promotion_authority": promotion,
        "decision_receipt": mapping(payload.get("decision_receipt")),
        "conditional_receipt": (
            {key: value for key, value in conditional.items() if key != "assumption_set"} if conditional else None
        ),
        "main_scope": mapping(payload.get("obligation_scope")),
        "decisive_receipts": decisive,
        "counterexample_replays": sorted(replays),
        "pcode_premise": pcode,
    }


# --------------------------------------------------------------------------
# Trees and their conditions
# --------------------------------------------------------------------------


@dataclass
class Tree:
    root: Path
    #: ``None`` for a matrix tree, else the half (``eq`` / ``neq``) of a subset run.
    scopes: Dict[Optional[str], Path]
    manifests: Dict[Optional[str], Dict[str, str]]
    records: Dict[PairKey, PairOutcome]
    facts: Dict[PairKey, PairFacts] = field(default_factory=dict)

    def manifest_for(self, record: PairOutcome) -> Mapping[str, str]:
        return self.manifests.get(record.half, self.manifests.get(None, {}))


def _tree_scopes(root: Path) -> Dict[Optional[str], Path]:
    if (root / RUN_MANIFEST_FILE).is_file():
        return {None: root}
    scopes = {half: root / half for half in HALVES if (root / half / RUN_MANIFEST_FILE).is_file()}
    return scopes or {None: root}


def load_tree(root: Path) -> Tree:
    from scripts.function_tracer_pcode.reporting.outcome_transition import load_ground_truth
    from scripts.function_tracer_pcode.reporting.verification_ledger import (
        read_key_value_manifest,
    )

    root = Path(root)
    scopes = _tree_scopes(root)
    manifests = {
        scope: dict(read_key_value_manifest(path / RUN_MANIFEST_FILE)) for scope, path in scopes.items()
    }
    tree = Tree(root=root, scopes=scopes, manifests=manifests, records=load_pair_outcomes(root))
    truths = {scope: load_ground_truth(path)[0] for scope, path in scopes.items()}
    for key, record in tree.records.items():
        truth = truths.get(record.half, truths.get(None))
        tree.facts[key] = read_pair_facts(record, truth)
    return tree


@dataclass(frozen=True)
class ConditionCheck:
    name: str
    status: str  # same / differs / unavailable
    baseline: Any = None
    treatment: Any = None
    allowed: bool = False

    @property
    def blocking(self) -> bool:
        return self.status != "same" and not self.allowed

    def as_dict(self) -> Dict[str, Any]:
        return {
            "name": self.name, "status": self.status, "allowed": self.allowed,
            "baseline": self.baseline, "treatment": self.treatment,
        }


def _analysis_config(manifest: Mapping[str, str]) -> Tuple[Optional[Dict[str, Any]], Optional[str]]:
    from scripts.function_tracer_pcode.reporting.execution_receipt import (
        analysis_config_from_run,
    )

    try:
        return dict(analysis_config_from_run(manifest)), None
    except (KeyError, ValueError) as exc:
        return None, str(exc)


def concrete_setting_of(manifest: Mapping[str, str]) -> Dict[str, Optional[str]]:
    """The tree's effective concrete setting, as its run manifest records it."""
    from scripts.function_tracer_pcode.reporting.runner_concrete_policy import (
        KEY_BUDGET,
        KEY_INACTIVE_REASON,
        KEY_STAGES,
        KEY_STAGES_REQUESTED,
    )

    return {
        "stages": manifest.get(KEY_STAGES),
        "budget": manifest.get(KEY_BUDGET),
        "requested_stages": manifest.get(KEY_STAGES_REQUESTED),
        "inactive_reason": manifest.get(KEY_INACTIVE_REASON),
    }


def compare_conditions(
    baseline: Tree, treatment: Tree, allowed: Iterable[str] = (),
) -> List[ConditionCheck]:
    """Every condition two trees must share to compare their concrete setting only."""
    from scripts.function_tracer_pcode.reporting.execution_receipt import (
        ANALYSIS_CONFIG_CONCRETE_SETTING_FIELDS,
    )
    from scripts.function_tracer_pcode.reporting.outcome_transition import tree_completeness

    allowed = set(allowed)
    checks: List[ConditionCheck] = []

    def add(name: str, base: Any, treat: Any, *, unavailable: bool = False) -> None:
        status = "unavailable" if unavailable else ("same" if base == treat else "differs")
        checks.append(ConditionCheck(name, status, base, treat, name in allowed))

    scopes = sorted(set(baseline.scopes) | set(treatment.scopes), key=lambda s: s or "")
    add("scopes", sorted(s or "" for s in baseline.scopes), sorted(s or "" for s in treatment.scopes))
    for scope in scopes:
        prefix = f"{scope}." if scope else ""
        base_m = baseline.manifests.get(scope, {})
        treat_m = treatment.manifests.get(scope, {})
        for side_name, manifest in (("baseline", base_m), ("treatment", treat_m)):
            start = manifest.get("analysis_source_digest_start")
            end = manifest.get("analysis_source_digest_end")
            if start is None or start != end:
                add(f"{prefix}source_stable.{side_name}", start, end, unavailable=start is None or end is None)
        add(f"{prefix}source_digest", base_m.get("analysis_source_digest_start"),
            treat_m.get("analysis_source_digest_start"),
            unavailable=not (base_m.get("analysis_source_digest_start")
                             and treat_m.get("analysis_source_digest_start")))
        base_c, base_err = _analysis_config(base_m)
        treat_c, treat_err = _analysis_config(treat_m)
        if base_c is None or treat_c is None:
            add(f"{prefix}analysis_config", base_err, treat_err, unavailable=True)
        else:
            fields = sorted(
                (set(base_c) | set(treat_c)) - set(ANALYSIS_CONFIG_CONCRETE_SETTING_FIELDS) - {"schema"}
            )
            for name in fields:
                if base_c.get(name) != treat_c.get(name):
                    add(f"{prefix}analysis_config.{name}", base_c.get(name), treat_c.get(name))
            add(f"{prefix}analysis_config.schema", base_c.get("schema"), treat_c.get("schema"))
            recorded = all("concrete_stages" in c for c in (base_c, treat_c))
            if not recorded:
                add(f"{prefix}concrete_setting_recorded",
                    "concrete_stages" in base_c, "concrete_stages" in treat_c, unavailable=True)
        for key in ENVIRONMENT_KEYS:
            if base_m.get(key) != treat_m.get(key):
                add(f"{prefix}environment.{key}", base_m.get(key), treat_m.get(key))
        for side_name, tree in (("baseline", baseline), ("treatment", treatment)):
            path = tree.scopes.get(scope)
            if path is None:
                continue
            completeness = tree_completeness(path)
            if completeness.status != "complete":
                add(f"{prefix}completeness.{side_name}", completeness.status, completeness.detail,
                    unavailable=True)
    base_keys, treat_keys = set(baseline.records), set(treatment.records)
    add("pair_set", len(base_keys - treat_keys), len(treat_keys - base_keys))
    differing = unverifiable = 0
    for key in sorted(base_keys & treat_keys):
        b, t = baseline.facts[key], treatment.facts[key]
        sides = (b.left_sha256, b.right_sha256, t.left_sha256, t.right_sha256)
        if any(value is None for value in sides):
            unverifiable += 1
        elif (b.left_sha256, b.right_sha256) != (t.left_sha256, t.right_sha256):
            differing += 1
    add("binaries.differing_pairs", 0, differing)
    if unverifiable:
        add("binaries.unverifiable_pairs", 0, unverifiable, unavailable=True)
    return checks


# --------------------------------------------------------------------------
# The setting each pair ran under, against its tree's manifest
# --------------------------------------------------------------------------


def _effective_stages_on(facts: PairFacts) -> bool:
    effective = (facts.setting or {}).get("effective_stages")
    return isinstance(effective, list) and bool(effective)


def concrete_record_state(facts: PairFacts) -> Tuple[str, Optional[str]]:
    """``(state, inconsistency)`` of one pair's concrete records (``inconsistency`` is ``None``
    when the records agree with each other).

    The records are the run setting, the producer's record (R, Issue #336), the lane's
    concrete record and the result's evidence column.  Production writes them under one
    contract (``authority.decision.concrete_producer`` / ``conditional_lane``):

    * R that did not start (``no_input``, ``no_budget``, ``pair_terminal``, ...) has no
      artifact and no event, and the lane has no concrete record: a state, not a failure.
      Only a failed activation may also record a stop.
    * R that started has either an artifact or a stop that left nothing; only a spent
      budget leaves both (a non-decisive artifact).
    * The lane's record is R's artifact (same artifact digest), and only when R's record
      event is in the sealed stream; a lane that reached the concrete record carries it.
    * An issued record names the evidence column, and the column exists only then.

    A tree written before #336 has no producer record: there, a lane that ran carries
    the replay's record (the stage ran inside the lane).
    """
    from scripts.function_tracer_pcode.authority.decision.concrete_producer import (
        ProducerActivation,
        ProducerStop,
    )

    concrete, column, producer = facts.concrete, facts.concrete_evidence_column, facts.producer
    written = (concrete or {}).get("evidence")
    names_column = isinstance(written, Mapping) and "column" in written
    if column is not None and not names_column:
        return "evidence_column", "evidence_column_without_issued_record"
    if names_column and column is None:
        return "evidence_column", "issued_record_without_evidence_column"
    if not _effective_stages_on(facts):
        if producer is not None or concrete is not None or column is not None:
            return "stage_off", "concrete_record_without_stage"
        return "stage_off", None
    if producer is None:
        if facts.lane in LANE_RAN_STATES and concrete is None:
            return "before_producer", "lane_without_concrete_record"
        return "before_producer", None
    activation = _text(producer.get("activation"))
    artifact = _text(producer.get("artifact_digest"))
    stop = _text(producer.get("stop"))
    event = producer.get("event")
    published = isinstance(event, Mapping) and event.get("published") is True
    known_activations = {item.value for item in ProducerActivation}
    if activation not in known_activations:
        return "producer", "producer_activation_unrecognised"
    if stop is not None and stop not in {item.value for item in ProducerStop}:
        return "producer", "producer_stop_unrecognised"
    if activation != ProducerActivation.RUN.value:
        if artifact is not None or published or concrete is not None:
            return f"not_run:{activation}", "concrete_record_without_producer_run"
        if stop is not None and activation != ProducerActivation.ACTIVATION_FAILED.value:
            return f"not_run:{activation}", "producer_stop_without_run"
        return f"not_run:{activation}", None
    if artifact is None:
        if stop is None or stop == ProducerStop.BUDGET_EXHAUSTED.value:
            return "run", "producer_run_without_artifact_or_stop"
        if published or concrete is not None:
            return f"stopped:{stop}", "concrete_record_without_producer_artifact"
        return f"stopped:{stop}", None
    if stop is not None and stop != ProducerStop.BUDGET_EXHAUSTED.value:
        return "run", "producer_artifact_with_stop"
    if concrete is not None and concrete.get("artifact_digest") != artifact:
        return "run", "lane_record_is_not_producer_artifact"
    if not published:
        if concrete is not None:
            return "event_unpublished", "concrete_record_without_recorded_event"
        return "event_unpublished", None
    if facts.lane_concrete_not_in_stream:
        return "run", "published_event_not_in_sealed_stream"
    if concrete is None:
        if facts.lane in LANE_RAN_STATES:
            return "run", "producer_artifact_absent_from_lane"
        return "run_lane_not_reached", None
    return "replayed", None


def setting_check(tree: Tree) -> Dict[str, Any]:
    """Does every pair's own record show the setting its tree's manifest declares, and do
    its concrete records agree with each other (``concrete_record_state``)?"""
    counts: Counter = Counter()
    examples: List[str] = []
    states: Counter = Counter()
    inconsistencies: Counter = Counter()
    inconsistent_examples: List[str] = []
    bindings: Counter = Counter()
    binding_examples: List[str] = []
    expected_bindings: Dict[int, ExpectedBinding] = {}
    for key, record in tree.records.items():
        facts = tree.facts[key]
        run_manifest = tree.manifest_for(record)
        manifest = concrete_setting_of(run_manifest)
        declared = manifest["stages"]
        # Issue #348: every pair of a v7 run, with or without a result payload, against
        # the binding the run launched it with (``binding_state``)
        if id(run_manifest) not in expected_bindings:
            expected_bindings[id(run_manifest)] = expected_binding(run_manifest)
        state = binding_state(
            expected_bindings[id(run_manifest)],
            finalization=record.finalization,
            target_binding=record.target_execution_binding_digest,
            column=facts.binding if facts.payload_read else None,
            result_signed=facts.payload_signed is not False,
        )
        bindings[state] += 1
        if state not in BINDING_OK_STATES and len(binding_examples) < 10:
            binding_examples.append(f"{state}: {'/'.join(key)}")
        if not facts.payload_read:
            counts["no_result_payload"] += 1
            continue
        if facts.setting is None:
            counts["record_missing"] += 1
            continue
        effective = facts.setting.get("effective_stages")
        effective_text = ",".join(effective) if isinstance(effective, list) and effective else "none"
        budget_ok = True
        if effective_text != "none":
            try:
                budget_ok = math.isclose(float(manifest["budget"] or "nan"),
                                         float(facts.setting.get("budget_seconds")))
            except (TypeError, ValueError):
                budget_ok = False
        if declared is None:
            counts["manifest_unrecorded"] += 1
        elif effective_text == declared and budget_ok:
            counts["agrees"] += 1
        else:
            counts["disagrees"] += 1
            if len(examples) < 10:
                examples.append(f"{'/'.join(key)}: manifest {declared} record {effective_text}")
        state, inconsistency = concrete_record_state(facts)
        states[state.split(":", 1)[0] if inconsistency else state] += 1
        if inconsistency is not None:
            inconsistencies[inconsistency] += 1
            if len(inconsistent_examples) < 10:
                inconsistent_examples.append(f"{inconsistency}: {'/'.join(key)}")
    return {
        "pairs": len(tree.records),
        "counts": dict(sorted(counts.items())),
        "concrete_record_states": dict(sorted(states.items())),
        "concrete_record_inconsistencies": dict(sorted(inconsistencies.items())),
        "examples": examples,
        "inconsistent_examples": inconsistent_examples,
        "execution_bindings": dict(sorted(bindings.items())),
        "execution_binding_examples": binding_examples,
        "ok": counts["disagrees"] == 0 and counts["record_missing"] == 0
        and counts["manifest_unrecorded"] == 0 and not inconsistencies
        and set(bindings) <= BINDING_OK_STATES,
    }


#: Issue #348: one pair's execution binding against its run (``setting_check``).
#:
#: Each state is decided from an authority of its own, never from how a result payload
#: happens to look: whether the run is a v7 run is the run manifest's own schema key
#: (a manifest that names v7 but cannot be read is ``manifest_invalid``, never "before
#: v7"); how the pair ended is the signed pair status's verified finalization
#: (``pair_status_finalization``: ``resolved`` = the child's result was signed,
#: ``durable`` = the supervisor's own deadline terminal); the binding the status was
#: signed under is its signed target's; what the child ran under is the column.
BINDING_BOUND = "bound"  # a signed child result, its target and its column the run's binding
BINDING_NOT_APPLICABLE = "not_applicable"  # a run before v7 (its manifest names an older schema)
#: the supervisor's own signed terminal (a deadline TIMEOUT) under the run's binding: it
#: signs no child result, so whatever the child printed anyway is not read
BINDING_SUPERVISOR_TERMINAL = "supervisor_terminal"
BINDING_RESULT_NOT_SIGNED = "result_not_signed"  # the log's result is not the one the status signed
BINDING_MANIFEST_INVALID = "manifest_invalid"  # names v7 (or an unknown schema) but does not read
BINDING_STATUS_UNVERIFIED = "status_unverified"  # no valid signed status (refused, INCOMPLETE, forged)
BINDING_TARGET_OTHER = "target_other_binding"  # the signed target names another binding (or none)
BINDING_MISSING = "missing"  # a signed child result whose payload or column is missing
BINDING_INVALID = "invalid"  # the column does not validate
BINDING_UNBOUND = "unbound"  # the column says the child was not given the binding
BINDING_OTHER = "other_binding"  # the column names another binding than the run's
BINDING_OK_STATES = frozenset({BINDING_BOUND, BINDING_NOT_APPLICABLE, BINDING_SUPERVISOR_TERMINAL})


@dataclass(frozen=True)
class ExpectedBinding:
    """What a run manifest says about its pairs' binding: ``applies`` (a v7 run),
    ``digest`` (``None`` when the manifest does not read: ``manifest_invalid``)."""

    applies: bool
    digest: Optional[str] = None
    error: Optional[str] = None


def expected_binding(run_manifest: Mapping[str, str]) -> ExpectedBinding:
    """The binding a run manifest launches its pairs with.

    Decided by the manifest's own ``analysis_config_schema``: absent or a schema before
    v7 is a run without a binding; v7 must read and derive (anything else is an
    unreadable v7 manifest); a schema this reader does not know is never taken as
    "before v7".
    """
    from scripts.function_tracer_pcode.reporting.execution_receipt import (
        ANALYSIS_CONFIG_SCHEMA_KEY,
        ANALYSIS_CONFIG_SCHEMAS_WITH_FAST_PATH,
        ANALYSIS_CONFIG_V7_SCHEMA,
        concrete_execution_binding_digest,
    )

    schema = run_manifest.get(ANALYSIS_CONFIG_SCHEMA_KEY)
    if schema is not None and schema not in ANALYSIS_CONFIG_SCHEMAS_WITH_FAST_PATH:
        return ExpectedBinding(True, None, f"unknown analysis config schema {schema!r}")
    if schema != ANALYSIS_CONFIG_V7_SCHEMA:
        return ExpectedBinding(False)
    config, error = _analysis_config(run_manifest)
    if config is None:
        return ExpectedBinding(True, None, error)
    if config.get("schema") != ANALYSIS_CONFIG_V7_SCHEMA:
        return ExpectedBinding(True, None, "the v7 manifest reads as another schema")
    try:
        return ExpectedBinding(True, concrete_execution_binding_digest(config))
    except (KeyError, TypeError, ValueError) as exc:
        return ExpectedBinding(True, None, f"{type(exc).__name__}: {exc}")


def expected_binding_digest(run_manifest: Mapping[str, str]) -> Optional[str]:
    """The binding digest a v7 run manifest launches its pairs with, else ``None``."""
    return expected_binding(run_manifest).digest


def binding_state(
    expected: ExpectedBinding, *, finalization: str, target_binding: Optional[str],
    column: Any, result_signed: bool = True,
) -> str:
    """One pair's binding against its run (see the ``BINDING_*`` states above).

    ``result_signed`` is whether the log's result is the one a resolved status signed
    (``PairFacts.payload_signed``); the column is read only from that result."""
    from scripts.function_tracer_pcode.authority.decision.execution_binding import (
        STATE_BOUND,
        BindingRefused,
        validate_binding_record,
    )
    from scripts.function_tracer_pcode.authority.decision.pair_status_authority import (
        FINALIZATION_DURABLE,
        FINALIZATION_RESOLVED,
    )

    if not expected.applies:
        return BINDING_NOT_APPLICABLE
    if expected.digest is None:
        return BINDING_MANIFEST_INVALID
    if finalization not in (FINALIZATION_RESOLVED, FINALIZATION_DURABLE):
        return BINDING_STATUS_UNVERIFIED
    if target_binding != expected.digest:
        return BINDING_TARGET_OTHER
    if finalization == FINALIZATION_DURABLE:
        return BINDING_SUPERVISOR_TERMINAL
    if column is None:
        return BINDING_MISSING
    if not result_signed:
        return BINDING_RESULT_NOT_SIGNED
    try:
        record = validate_binding_record(column)
    except BindingRefused:
        return BINDING_INVALID
    if record["state"] != STATE_BOUND:
        return BINDING_UNBOUND
    if record["binding_digest"] != expected.digest:
        return BINDING_OTHER
    return BINDING_BOUND


# --------------------------------------------------------------------------
# Classification of the concrete replay of one pair
# --------------------------------------------------------------------------


def witness_class(replay: Mapping[str, Any]) -> Tuple[str, str]:
    """``(class, detail)`` of a replay that established nothing."""
    status = replay.get("status")
    reason = str(replay.get("reason") or "")
    if status == "INPUT_REFUSED":
        return CLASS_INPUT_REFUSED, reason
    parts = reason.split(":")
    head = parts[0]
    if head == "NO_DIFFERENCE_OBSERVED":
        return CLASS_NO_DIFFERENCE, reason
    if head in ("RUN_HAS_HAZARD", "WRITABLE_IMAGE_READ"):
        return CLASS_HAZARD, reason
    if head.endswith("_NOT_TRACKED"):
        return CLASS_MONITOR_INCOMPLETE, reason
    if head in ("OBSERVATION_REFUSED", "OBSERVATION_MISSING"):
        return CLASS_OBSERVATION_REFUSED, reason
    if head == "RUN_DID_NOT_RETURN":
        if any(part in _LIMIT_TERMINATIONS for part in parts[1:]):
            return CLASS_LIMIT, reason
        return CLASS_DID_NOT_RETURN, reason
    return CLASS_UNRECOGNISED, reason


def pair_funnel_class(facts: PairFacts) -> Tuple[str, str]:
    """``(class, detail)``: where this pair left the concrete replay (mutually exclusive)."""
    (no_witness, executor_unavailable, side_unavailable, plan_refused,
     not_confirmed, budget_exhausted, no_deadline) = _concrete_vocabulary()
    if facts.outcome != OUTCOME_UNKNOWN:
        return "not_eligible", f"main {facts.outcome}"
    if not facts.payload_read:
        return "no_result_payload", ""
    state, inconsistency = concrete_record_state(facts)
    if inconsistency is not None:
        # the records contradict each other (setting_check fails the report on it)
        return "records_inconsistent", inconsistency
    producer = facts.producer
    if producer is not None:
        # Issue #336 (E3 stage 2): R runs before the decision and records why it did not run
        activation = _text(producer.get("activation"))
        if activation and activation != "run":
            return "producer_not_run", activation
        if producer.get("artifact_digest") is None and producer.get("stop"):
            return "producer_stopped", _text(producer.get("stop")) or ""
        if state == "event_unpublished":
            # R's artifact exists but its record event was refused: the lane never uses it
            event = producer.get("event")
            return "producer_event_unpublished", _text((event or {}).get("failure")) or ""
    if facts.lane_skipped:
        return "lane_not_run", facts.lane_skipped
    if facts.lane is None:
        return "lane_not_run", "no_lane_record"
    if facts.concrete is None:
        # concrete_record_state admits a lane that ran without the replay's record only
        # when the stage was off
        if facts.lane in LANE_RAN_STATES:
            return "stage_off", facts.lane
        return "lane_stopped", facts.lane
    payload = facts.concrete_payload
    if payload.get("proof_kind"):
        issuance = facts.issuance
        if issuance is not None and issuance.get("issuable") is False:
            # Issue #336: confirmed, but the record meets not every issuance condition
            return "confirmed_not_issued", "+".join(str(c) for c in issuance.get("failed") or ())
        return "confirmed", ""
    reasons = [str(r) for r in payload.get("non_decisive_reasons") or ()]
    first = reasons[0] if reasons else ""
    if first in ("concrete_replay_nondeterministic", "concrete_replay_determinism_unchecked"):
        return "confirmed_refused_determinism", first
    if first == "concrete_replay_observation_conflict":
        return "confirmed_refused_conflict", ""
    plan = str(payload.get("plan") or "")
    if first == no_witness:
        return "no_witness", ""
    if first == no_deadline:
        return "not_run_no_deadline", ""
    if first == budget_exhausted:
        return "not_run_budget_exhausted", ""
    if first == executor_unavailable:
        return "executor_unavailable", ""
    if first == side_unavailable:
        return "side_unavailable", plan.split(":", 2)[-1].split(":")[0] if plan else ""
    if first == plan_refused:
        stage = plan.split(":", 1)[0]
        if stage in ("INPUT_SURFACE", "INPUT_CORRESPONDENCE"):
            return "plan_refused_input", plan
        return "plan_refused_observation", plan
    if first == not_confirmed:
        classes = sorted({witness_class(r)[0] for r in facts.replays})
        detail = "+".join(classes) if classes else "no_replay"
        if budget_exhausted in reasons:
            detail += "+budget_exhausted"
        return "replayed_no_evidence", detail
    return "unrecognised", ",".join(reasons)


# Why a confirmed difference's scope cannot be read (not an integrity failure: no column)
SCOPE_NO_RECORD = "no_scope_record"
SCOPE_CONCRETE_NOT_IN_RECORD = "concrete_not_in_record"
# Why it is read from the record alone (no rebuild)
REBUILD_REGISTRY_DIFFERS = "registry_differs"
REBUILD_EXTERNAL_LANE = "external_lane_decisive"
REBUILD_NO_RELIANCE = "no_recorded_reliance"


@dataclass(frozen=True)
class ScopeReading:
    """What blocked and what spared one pair's concrete evidence, from its records.

    ``status`` is ``read`` or why there is nothing to read.  ``blocking`` names the
    reasons of the causes whose basis blocks the concrete evidence, ``spared`` the
    ``(reason_id, cause_id)`` of the causes judged ``DISJOINT`` (non-applicability).
    ``record_consistent``: the record's verdict per evidence, its ``unblocked``
    flags and the conditional outcome agree.  ``rebuilt`` is ``True`` / ``False``
    when the bases were rebuilt with the authority's rule and agree / disagree,
    ``None`` when not rebuilt (``rebuild_skipped`` says why).  ``problems`` lists
    integrity failures (a cause the rows do not name, an unknown basis, ...).
    """

    status: str
    blocking: Tuple[str, ...] = ()
    spared: Tuple[Tuple[str, str], ...] = ()
    record_consistent: Optional[bool] = None
    rebuilt: Optional[bool] = None
    rebuild_skipped: Optional[str] = None
    registry_digest: Optional[str] = None
    problems: Tuple[str, ...] = ()


def _reliance_digest(reliance: Mapping[str, Any]) -> Optional[str]:
    """The digest a recorded reliance names, recomputed from its members (``ReliesOn.digest``)."""
    import hashlib

    try:
        body = {name: reliance[name] for name in ("schema", "basis", "refs", "unrecorded_sites")}
    except KeyError:
        return None
    encoded = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(encoded.encode("utf-8")).hexdigest()


def _expected_conditional(evidence: Sequence[Mapping[str, Any]], blocked_by: Sequence[bool]) -> str:
    """The conditional outcome a record's per-evidence verdicts imply (the lane's adoption rule)."""
    sides = [item.get("side") for item in evidence]
    if "EQUIVALENCE" in sides and "DISEQUIVALENCE" in sides:
        return "ERROR"
    for side, outcome in (("EQUIVALENCE", "EQUIVALENT"), ("DISEQUIVALENCE", "NOT_EQ")):
        if side in sides:
            return outcome if any(s == side and not b for s, b in zip(sides, blocked_by)) else OUTCOME_UNKNOWN
    return OUTCOME_UNKNOWN


def scope_reading(facts: PairFacts, registry: Any) -> ScopeReading:
    """Read (and, under the production registry, rebuild) one pair's concrete scope."""
    from scripts.function_tracer_pcode.authority.contracts import authority_digest
    from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
        DecisionSide,
        Lane,
        ScopeBasis,
        judge_scope_basis_for_lane,
        scope_basis_blocks,
    )
    from scripts.function_tracer_pcode.core.fact_reliance import (
        FactKind,
        FactRef,
        FactSide,
        FactSlot,
        FactTarget,
        RelianceBasis,
    )

    record = facts.scope_record
    if record is None:
        return ScopeReading(SCOPE_NO_RECORD)
    evidence = [item for item in record.get("evidence") or () if isinstance(item, Mapping)]
    kinds = [item.get("proof_kind") for item in evidence]
    if CONCRETE_PROOF_KIND not in kinds:
        return ScopeReading(SCOPE_CONCRETE_NOT_IN_RECORD, registry_digest=record.get("guard_registry_digest"))
    index = kinds.index(CONCRETE_PROOF_KIND)
    rows_by_cause = {cause: (reason, effect) for _occ, cause, reason, effect in facts.active_rows}
    problems: List[str] = []
    causes = [item for item in record.get("causes") or () if isinstance(item, Mapping)]
    blocked_by = [False] * len(evidence)
    blocking: Set[str] = set()
    spared: List[Tuple[str, str]] = []
    bases_of: Dict[str, List[str]] = {}
    for cause in causes:
        cause_id = cause.get("cause_id")
        bases = cause.get("bases")
        if cause_id not in rows_by_cause:
            problems.append("cause_not_in_rows")
            continue
        if not isinstance(bases, list) or len(bases) != len(evidence):
            problems.append("bases_not_per_evidence")
            continue
        try:
            parsed = [ScopeBasis(value) for value in bases]
        except ValueError:
            problems.append("unknown_basis")
            continue
        bases_of[cause_id] = list(bases)
        reason = rows_by_cause[cause_id][0]
        for position, basis in enumerate(parsed):
            if scope_basis_blocks(basis):
                blocked_by[position] = True
        if scope_basis_blocks(parsed[index]):
            blocking.add(reason)
        elif parsed[index] is ScopeBasis.DISJOINT:
            spared.append((reason, cause_id))
    flags = [item.get("unblocked") for item in evidence]
    record_consistent = (
        not problems
        and flags == [not b for b in blocked_by]
        and _expected_conditional(evidence, blocked_by) == (facts.conditional or OUTCOME_UNKNOWN)
    )
    reading = dict(
        status="read", blocking=tuple(sorted(blocking)), spared=tuple(sorted(spared)),
        record_consistent=record_consistent, registry_digest=record.get("guard_registry_digest"),
        problems=tuple(sorted(set(problems))),
    )
    # the rebuild: only under the registry this code evaluates with, only when the
    # rows of the lane are the result's rows (no external-callee discharge)
    if record.get("guard_registry_digest") != registry.digest:
        return ScopeReading(**reading, rebuild_skipped=REBUILD_REGISTRY_DIFFERS)
    if facts.lane_external_proof_kind:
        return ScopeReading(**reading, rebuild_skipped=REBUILD_EXTERNAL_LANE)
    reliance = facts.evidence_core.get("reliance")
    if not isinstance(reliance, Mapping) or not isinstance(reliance.get("refs"), list):
        return ScopeReading(**reading, rebuild_skipped=REBUILD_NO_RELIANCE)
    rebuilt = True
    try:
        refs = [
            FactRef(FactKind(kind), FactTarget(FactSide(side), FactSlot(slot)))
            for kind, side, slot in reliance["refs"]
        ]
        basis = RelianceBasis(reliance.get("basis"))
        lane = Lane(record.get("lane"))
    except (TypeError, ValueError):
        return ScopeReading(**{**reading, "problems": tuple(sorted({*problems, "reliance_unreadable"}))}, rebuilt=False)
    if (
        _reliance_digest(reliance) != reliance.get("digest")
        or evidence[index].get("relies_on_digest") != reliance.get("digest")
        or evidence[index].get("relies_on_basis") != basis.value
    ):
        rebuilt = False
    rows = facts.active_rows
    if (
        record.get("row_count") != len(rows)
        or record.get("rows_digest") != authority_digest([[occ, cause] for occ, cause, _r, _e in rows])
        or set(bases_of) != {cause for _occ, cause, _r, _e in rows}
    ):
        rebuilt = False
    for cause_id, bases in bases_of.items():
        reason, effect = rows_by_cause[cause_id]
        again = judge_scope_basis_for_lane(
            lane=lane, decision_effect=effect, reason_id=reason, side=DecisionSide.DISEQUIVALENCE,
            reliance_basis=basis, refs=refs, registry=registry,
        )
        if again.value != bases[index]:
            rebuilt = False
    return ScopeReading(**reading, rebuilt=rebuilt)


def remaining_blockers(facts: PairFacts, registry: Any) -> Optional[Tuple[str, ...]]:
    """The reasons blocking a pair's concrete evidence, from its scope record (``None`` unread)."""
    reading = scope_reading(facts, registry)
    return reading.blocking if reading.status == "read" else None


# --------------------------------------------------------------------------
# Sections
# --------------------------------------------------------------------------


def _distribution(values: Sequence[float]) -> Dict[str, Any]:
    if not values:
        return {"n": 0}
    ordered = sorted(values)

    def q(p: float) -> float:
        return round(ordered[min(len(ordered) - 1, int(p * len(ordered)))], 4)

    return {
        "n": len(ordered), "sum": round(sum(ordered), 4), "mean": round(sum(ordered) / len(ordered), 4),
        "p50": q(0.5), "p90": q(0.9), "p99": q(0.99), "max": round(ordered[-1], 4),
    }


def _pairs_and_functions(facts: Iterable[PairFacts]) -> Dict[str, int]:
    facts = list(facts)
    return {"pairs": len(facts), "function_pairs": len({f.function_pair for f in facts})}


def detection(tree: Tree) -> Dict[str, Any]:
    """Main / conditional / concrete-difference counts per label, ground truth and Neq-Core."""

    def tiers(selection: List[PairFacts]) -> Dict[str, Any]:
        return {
            "pairs": len(selection),
            "function_pairs": len({f.function_pair for f in selection}),
            "main_not_eq": _pairs_and_functions(f for f in selection if f.outcome == OUTCOME_NOT_EQ),
            "conditional_not_eq": _pairs_and_functions(
                f for f in selection if f.conditional == OUTCOME_NOT_EQ),
            "conditional_not_eq_without_main": _pairs_and_functions(
                f for f in selection if f.conditional == OUTCOME_NOT_EQ and f.outcome != OUTCOME_NOT_EQ),
            "concrete_difference": _pairs_and_functions(f for f in selection if f.concrete_decisive),
            "main_or_conditional_not_eq": _pairs_and_functions(
                f for f in selection if OUTCOME_NOT_EQ in (f.outcome, f.conditional)),
            "main_outcomes": dict(sorted(Counter(f.outcome for f in selection).items())),
            "conditional_outcomes": dict(sorted(Counter(
                f.conditional or "NONE" for f in selection).items())),
        }

    all_facts = list(tree.facts.values())
    eq = [f for f in all_facts if f.label == LABEL_EQ]
    neq = [f for f in all_facts if f.label == LABEL_NEQ]
    view: Dict[str, Any] = {"eq": tiers(eq), "neq": tiers(neq),
                            "neq_core": tiers([f for f in neq if f.neq_core])}
    by_truth: Dict[str, List[PairFacts]] = {}
    for f in neq:
        by_truth.setdefault(f.ground_truth or "unreviewed", []).append(f)
    view["neq_by_ground_truth"] = {truth: tiers(sel) for truth, sel in sorted(by_truth.items())}
    false_not_eq = [
        "/".join(f.key) + f" main={f.outcome} conditional={f.conditional} concrete={f.concrete_decisive}"
        for f in eq if OUTCOME_NOT_EQ in (f.outcome, f.conditional) or f.concrete_decisive
    ]
    contradicted = [
        "/".join(f.key) for f in neq
        if f.ground_truth == "CONFIRMED_EQ" and (OUTCOME_NOT_EQ in (f.outcome, f.conditional) or f.concrete_decisive)
    ]
    view["eq_false_not_eq"] = {
        "main": sum(f.outcome == OUTCOME_NOT_EQ for f in eq),
        "conditional": sum(f.conditional == OUTCOME_NOT_EQ for f in eq),
        "concrete_difference": sum(f.concrete_decisive for f in eq),
        "pairs": false_not_eq[:50],
    }
    view["neq_confirmed_eq_contradicted"] = contradicted[:50]
    return view


def against_baseline(baseline: Tree, treatment: Tree) -> Dict[str, Any]:
    """Detection of the treatment against the SMT-only baseline, as pair / function-pair sets.

    ``gained_*``: decided ``NOT_EQ`` in the treatment (main, or conditional only) but not a
    main ``NOT_EQ`` in the baseline.  ``lost_main``: a baseline main ``NOT_EQ`` the
    treatment does not have (run-to-run variation; the replay runs after the decision).
    ``difference_only``: a concrete difference neither column turned into ``NOT_EQ``.
    """

    common = sorted(set(baseline.facts) & set(treatment.facts))

    def view(select) -> Dict[str, Any]:
        keys = [k for k in common if select(baseline.facts[k], treatment.facts[k])]
        functions = {treatment.facts[k].function_pair for k in keys}
        return {"pairs": len(keys), "function_pairs": len(functions)}

    def groups(label_filter) -> Dict[str, Any]:
        def sel(rule):
            return view(lambda b, t: label_filter(t) and rule(b, t))
        return {
            "baseline_main_not_eq": sel(lambda b, t: b.outcome == OUTCOME_NOT_EQ),
            "treatment_main_not_eq": sel(lambda b, t: t.outcome == OUTCOME_NOT_EQ),
            "gained_main": sel(lambda b, t: t.outcome == OUTCOME_NOT_EQ and b.outcome != OUTCOME_NOT_EQ),
            "gained_conditional_only": sel(
                lambda b, t: t.conditional == OUTCOME_NOT_EQ and OUTCOME_NOT_EQ not in (t.outcome, b.outcome)),
            "lost_main": sel(lambda b, t: b.outcome == OUTCOME_NOT_EQ and t.outcome != OUTCOME_NOT_EQ),
            "difference_only": sel(
                lambda b, t: t.concrete_decisive and OUTCOME_NOT_EQ not in (t.outcome, t.conditional)),
        }

    return {
        "pairs_compared": len(common),
        "eq": groups(lambda f: f.label == LABEL_EQ),
        "neq": groups(lambda f: f.label == LABEL_NEQ),
        "neq_core": groups(lambda f: f.neq_core),
        "note": "a conditional NOT_EQ is reported apart from main NOT_EQ and never added to it",
    }


def concrete_differences(tree: Tree) -> Dict[str, Any]:
    confirmed = [f for f in tree.facts.values() if f.concrete_decisive]
    witnesses = 0
    digests: Set[str] = set()
    for f in confirmed:
        for replay in f.replays:
            if replay.get("status") == "CONFIRMED":
                witnesses += 1
                digest = replay.get("witness_digest")
                if isinstance(digest, str):
                    digests.add(digest)
    by_label = {
        label: _pairs_and_functions(f for f in confirmed if f.label == label)
        for label in (LABEL_EQ, LABEL_NEQ)
    }
    return {
        **_pairs_and_functions(confirmed),
        "by_label": by_label,
        "confirmed_witness_replays": witnesses,
        "distinct_confirmed_witnesses": len(digests),
        "conditional_of_confirmed": dict(sorted(Counter(
            f.conditional or "NONE" for f in confirmed).items())),
    }


def input_validity(tree: Tree) -> Dict[str, Any]:
    """The input-validity record of every confirmed difference (Issue #336).

    Per level (V0 / V1), the counts under condition A (the level's rule: M1
    closed and no trace on any row) and condition B (M1 closed only), so D16 can
    compare both; the rows holding traces; whether each record was issued and,
    if not, which conditions it failed.  A confirmed difference without a record
    is counted as ``unrecorded`` (fail closed).
    """

    levels: Counter = Counter()
    conditions: Counter = Counter()
    trace_rows: Counter = Counter()
    issued: Counter = Counter()
    failed: Counter = Counter()
    unrecorded = 0
    for f in tree.facts.values():
        if not f.concrete_decisive:
            continue
        validity = f.evidence_core.get("input_validity")
        if not isinstance(validity, Mapping):
            unrecorded += 1
            continue
        level = str(validity.get("level"))
        levels[level] += 1
        conditions[(f"A={validity.get('condition_a')}", f"B={validity.get('condition_b')}")] += 1
        for side in validity.get("traces") or ():
            for trace in side or ():
                if isinstance(trace, list) and len(trace) == 3:
                    trace_rows["/".join(str(x) for x in trace)] += 1
        issuance = f.issuance or {}
        issued[(level, str(issuance.get("issuable")), str(f.conditional))] += 1
        for condition in issuance.get("failed") or ():
            failed[str(condition)] += 1
    return {
        "confirmed_with_record": sum(levels.values()),
        "unrecorded": unrecorded,
        "levels": dict(sorted(levels.items())),
        "conditions": {"/".join(k): v for k, v in sorted(conditions.items())},
        "trace_rows": dict(trace_rows.most_common()),
        "issued_by_level": {"/".join(k): v for k, v in sorted(issued.items())},
        "failed_conditions": dict(sorted(failed.items())),
    }


def observation(tree: Tree) -> Dict[str, Any]:
    """The return-observation classification of the confirmed differences (Issue #327).

    Over every pair whose replay confirmed a difference (adopted, or refused by a
    ``CONFLICT``): where the difference lies (the verified range R_V or only the
    assumed range), each element's state with its evidence level and methods, how
    each side's evidence was consulted, and R_V's widths.  A pair whose record
    carries no classification is counted as ``unclassified`` (fail closed).
    """

    from scripts.function_tracer_pcode.proof.concrete_counterexample import CONCRETE_OBSERVATION_CONFLICT

    classified = []
    unclassified = []
    for f in tree.facts.values():
        payload = f.concrete_payload
        confirmed = f.concrete_decisive or CONCRETE_OBSERVATION_CONFLICT in (payload.get("non_decisive_reasons") or ())
        if not confirmed:
            continue
        record = f.concrete_observation
        (classified if isinstance(record, Mapping) else unclassified).append((f, record))
    ranges: Counter = Counter()
    elements: Counter = Counter()
    statuses: Counter = Counter()
    verified: Counter = Counter()
    conflicts = []
    for f, record in classified:
        ranges[str(record.get("difference_range"))] += 1
        verified[str(record.get("verified_bits"))] += 1
        if record.get("conflict"):
            conflicts.append(f.key)
        for side in record.get("sides") or ():
            if not isinstance(side, Mapping):
                continue
            statuses[(str(side.get("value_class")), "caller_demand", str(side.get("caller_demand")))] += 1
            statuses[(str(side.get("value_class")), "smt_parity", str(side.get("smt_parity")))] += 1
            for element in side.get("elements") or ():
                if isinstance(element, Mapping):
                    elements[(str(side.get("value_class")), str(element.get("element")), str(element.get("state")),
                              str(element.get("level")), "+".join(element.get("methods") or ()) or "-")] += 1
    return {
        "pairs": len(classified) + len(unclassified),
        "unclassified_pairs": [list(f.key) for f, _ in unclassified][:50],
        "unclassified_count": len(unclassified),
        "difference_range": dict(sorted(ranges.items())),
        "verified_bits": dict(sorted(verified.items())),
        "conflict_pairs": [list(key) for key in conflicts],
        "evidence_status": {"/".join(k): v for k, v in sorted(statuses.items())},
        "elements": {"/".join(k): v for k, v in sorted(elements.items())},
    }


def blocked(tree: Tree) -> Dict[str, Any]:
    """Confirmed pairs whose conditional column stayed short of NOT_EQ, and why;
    and what every confirmed difference was spared by (Issue #325 E4)."""
    registry = production_guard_registry()
    per_reason: Counter = Counter()
    per_reason_functions: Dict[str, Set[Tuple[str, str]]] = {}
    sole: Counter = Counter()
    combos: Counter = Counter()
    consistency: Counter = Counter()
    unread: Counter = Counter()
    rebuild_skipped: Counter = Counter()
    problems: Counter = Counter()
    record_registries: Counter = Counter()
    spared_pairs = []
    spared_reasons: Counter = Counter()
    spared_reason_functions: Dict[str, Set[Tuple[str, str]]] = {}
    spared_causes: Counter = Counter()
    spared_origins: Counter = Counter()
    spared_validity: Counter = Counter()
    spared_premises: Counter = Counter()
    spared_type_hypothesis = 0
    held = []
    for f in tree.facts.values():
        if not f.concrete_decisive:
            continue
        reading = scope_reading(f, registry)
        if reading.status != "read":
            unread[reading.status] += 1
            continue
        record_registries[reading.registry_digest or ""] += 1
        consistency["record_agrees" if reading.record_consistent else "record_disagrees"] += 1
        if reading.rebuilt is None:
            rebuild_skipped[reading.rebuild_skipped] += 1
        else:
            consistency["rebuild_agrees" if reading.rebuilt else "rebuild_disagrees"] += 1
        for problem in reading.problems:
            problems[problem] += 1
        if reading.spared and f.conditional == OUTCOME_NOT_EQ and not reading.blocking:
            spared_pairs.append(f)
            origin = ((f.evidence_core.get("difference") or {}).get("input") or {}).get("origin")
            spared_origins[origin or "unknown"] += 1
            core = f.evidence_core
            spared_validity[str((core.get("input_validity") or {}).get("level"))] += 1
            for kind in sorted({str(item.get("kind")) for item in core.get("premises") or ()
                                if isinstance(item, Mapping)}):
                spared_premises[kind] += 1
            if any(ref and ref[0] == "TYPE_HYPOTHESIS" for ref in (core.get("reliance") or {}).get("refs") or ()):
                spared_type_hypothesis += 1
            for reason in sorted({reason for reason, _cause in reading.spared}):
                spared_reasons[reason] += 1
                spared_reason_functions.setdefault(reason, set()).add(f.function_pair)
            for reason, _cause in reading.spared:
                spared_causes[reason] += 1
        if f.conditional == OUTCOME_NOT_EQ:
            continue
        rest = reading.blocking
        held.append(f)
        combos[",".join(rest) or "<none>"] += 1
        for reason in rest:
            per_reason[reason] += 1
            per_reason_functions.setdefault(reason, set()).add(f.function_pair)
        if len(rest) == 1:
            sole[rest[0]] += 1
    registry_json = registry.to_json()
    return {
        **_pairs_and_functions(held),
        "by_label": {label: _pairs_and_functions(f for f in held if f.label == label)
                     for label in (LABEL_EQ, LABEL_NEQ)},
        "per_reason": {reason: {"pairs": count,
                                "function_pairs": len(per_reason_functions[reason]),
                                "sole_remaining_reason_pairs": sole.get(reason, 0)}
                       for reason, count in per_reason.most_common()},
        "combinations": dict(combos.most_common()),
        "reconstruction": {
            **{key: consistency.get(key, 0) for key in
               ("record_agrees", "record_disagrees", "rebuild_agrees", "rebuild_disagrees")},
            "rebuild_skipped": dict(sorted(rebuild_skipped.items())),
            "unread": dict(sorted(unread.items())),
            "problems": dict(sorted(problems.items())),
        },
        "scope": {
            "registry_digest": registry_json["digest"],
            "declarations": [
                {key: item[key] for key in ("reason_id", "guards", "target_scope")}
                for item in registry_json["declarations"]
            ],
            "record_registry_digests": dict(sorted(record_registries.items())),
        },
        "spared": {
            **_pairs_and_functions(spared_pairs),
            "by_label": {label: _pairs_and_functions(f for f in spared_pairs if f.label == label)
                         for label in (LABEL_EQ, LABEL_NEQ)},
            "per_reason": {reason: {"pairs": count, "causes": spared_causes[reason],
                                    "function_pairs": len(spared_reason_functions[reason])}
                           for reason, count in spared_reasons.most_common()},
            "input_origins": dict(sorted(spared_origins.items())),
            "input_validity": dict(sorted(spared_validity.items())),
            "residual_assumptions": dict(sorted(spared_premises.items())),
            "relies_on_type_hypothesis": spared_type_hypothesis,
            "note": ("confirmed differences issued as conditional NOT_EQ while active rows of these reasons "
                     "were judged DISJOINT (non-applicability under the guard declarations), not discharged"),
        },
        "note": ("sole_remaining_reason_pairs: confirmed pairs that would reach conditional NOT_EQ "
                 "if that one reason were declared non-applicable as well (material, not a decision)"),
    }


def funnel(tree: Tree) -> Dict[str, Any]:
    classes: Counter = Counter()
    details: Dict[str, Counter] = {}
    witness_classes: Counter = Counter()
    witness_details: Counter = Counter()
    terminations: Counter = Counter()
    for f in tree.facts.values():
        cls, detail = pair_funnel_class(f)
        classes[cls] += 1
        if detail:
            details.setdefault(cls, Counter())[detail] += 1
        if f.concrete is None:
            continue
        for replay in f.replays:
            for result in replay.get("results") or ():
                if isinstance(result, Mapping) and isinstance(result.get("termination"), str):
                    terminations[result["termination"]] += 1
            if replay.get("status") == "CONFIRMED":
                witness_classes["confirmed"] += 1
                continue
            wcls, wdetail = witness_class(replay)
            witness_classes[wcls] += 1
            witness_details[f"{wcls} {wdetail}"] += 1
    return {
        "pairs": dict(classes.most_common()),
        "pair_details": {cls: dict(counter.most_common(30)) for cls, counter in sorted(details.items())},
        "witnesses": dict(witness_classes.most_common()),
        "witness_details": dict(witness_details.most_common(40)),
        "run_terminations": dict(terminations.most_common()),
    }


def cost(baseline: Tree, treatment: Tree) -> Dict[str, Any]:
    from scripts.function_tracer_pcode.reporting.outcome_transition import load_runtime_metrics

    base, base_unusable = load_runtime_metrics(baseline.root)
    treat, treat_unusable = load_runtime_metrics(treatment.root)
    common = sorted(set(base) & set(treat) & set(baseline.records) & set(treatment.records))
    deltas = [treat[k] - base[k] for k in common]
    replayed = [k for k in common if treatment.facts[k].concrete is not None
                and treatment.facts[k].replays]
    return {
        "wall_seconds": {
            "baseline": _distribution([base[k] for k in common]),
            "treatment": _distribution([treat[k] for k in common]),
            "delta_treatment_minus_baseline": _distribution(deltas),
            "delta_on_pairs_with_replays": _distribution([treat[k] - base[k] for k in replayed]),
            "pairs_measured_on_both_sides": len(common),
            "unusable_receipts": {"baseline": base_unusable, "treatment": treat_unusable},
        },
        "concrete_replay_seconds": _distribution([
            s for f in treatment.facts.values() if (s := f.concrete_seconds) is not None]),
        "conditional_lane_seconds": {
            "baseline": _distribution([s for f in baseline.facts.values()
                                       if (s := f.lane_seconds) is not None]),
            "treatment": _distribution([s for f in treatment.facts.values()
                                        if (s := f.lane_seconds) is not None]),
        },
        "timeouts": {
            "baseline": sum(f.outcome == "TIMEOUT" for f in baseline.facts.values()),
            "treatment": sum(f.outcome == "TIMEOUT" for f in treatment.facts.values()),
        },
        "informational_only": True,
    }


def integrity(tree: Tree) -> Dict[str, Any]:
    """The aggregate's inputs agree with each other, pair by pair."""
    counts: Counter = Counter()
    examples: List[str] = []

    def bad(name: str, key: PairKey) -> None:
        counts[name] += 1
        if len(examples) < 20:
            examples.append(f"{name}: {'/'.join(key)}")

    for key, f in tree.facts.items():
        if not f.payload_read:
            continue
        # Issue #348: every column below is read from the log; it must be the signed result
        if f.payload_signed is False:
            bad("result_json_not_the_signed_result", key)
        if (f.conditional or None) != (f.payload_conditional or None):
            bad("status_conditional_vs_result_json", key)
        if f.conditional is not None and f.status_receipt_conditional != f.conditional:
            bad("status_conditional_vs_its_receipt", key)
        if (f.status_receipt_occurrence and f.result_occurrence_id
                and f.status_receipt_occurrence != f.result_occurrence_id):
            bad("conditional_receipt_occurrence", key)
        if f.concrete is not None and not f.concrete_digest_ok:
            bad("concrete_artifact_digest", key)
        if f.concrete_decisive and f.conditional is not None and not any(
            kind.startswith("CONCRETE_") for kind in f.status_receipt_premise_kinds
        ):
            bad("confirmed_without_concrete_premises", key)
        # the evidence column, the conditional verdict and its receipt's premises go together
        if f.concrete_evidence_column is not None and f.conditional is None:
            bad("evidence_column_without_conditional", key)
        if any(kind.startswith("CONCRETE_") for kind in f.status_receipt_premise_kinds) and (
            f.concrete_evidence_column is None
        ):
            bad("concrete_premises_without_evidence_column", key)
        if (f.payload_final_outcome is not None and f.outcome in ("EQUIVALENT", "NOT_EQ", "UNKNOWN")
                and f.payload_final_outcome != f.outcome):
            bad("status_main_vs_result_json", key)
    return {"pairs_with_payload": sum(f.payload_read for f in tree.facts.values()),
            "failures": dict(sorted(counts.items())), "examples": examples,
            "ok": not counts}


#: The tree-level states of the NOT_EQ contract section (Issue #344).  The
#: tree's run manifest **declares** the contract version its code writes
#: (``runner_concrete_policy.result_contract_fields``, written before any pair
#: runs); the state is derived from that declaration and the pairs, never from
#: whether some pair happens to carry a column.
CONTRACT_PRE_CONTRACT = "PRE_CONTRACT"  # no declaration and no column: a run before #344
CONTRACT_NO_NOT_EQ = "NO_NOT_EQ"  # declared; the tree has no NOT_EQ
CONTRACT_COMPLETE = "COMPLETE"  # declared; every NOT_EQ carries a valid, joined column
CONTRACT_ALL_MISSING = "ALL_MISSING"  # declared; no NOT_EQ carries a column
CONTRACT_PARTIAL_MISSING = "PARTIAL_MISSING"  # declared; some NOT_EQ carries none
CONTRACT_MALFORMED = "MALFORMED"  # some column the strict reader refuses
CONTRACT_INCONSISTENT = "INCONSISTENT"  # a valid column that does not join the pair's receipts / scope / evidence
CONTRACT_UNDECLARED = "UNDECLARED_COLUMNS"  # columns in a tree that declares no contract
CONTRACT_UNKNOWN_VERSION = "UNKNOWN_VERSION"  # a declaration this reader does not know

_CONTRACT_OK_STATES = frozenset({CONTRACT_PRE_CONTRACT, CONTRACT_NO_NOT_EQ, CONTRACT_COMPLETE})


def _declared_contract(tree: Tree) -> Tuple[Optional[str], bool]:
    """The NOT_EQ contract version the tree's run manifest(s) declare, and whether the halves agree."""

    from scripts.function_tracer_pcode.reporting.runner_concrete_policy import KEY_RESULT_CONTRACT_NOT_EQ

    values = {manifest.get(KEY_RESULT_CONTRACT_NOT_EQ) for manifest in tree.manifests.values()}
    if not values:
        return None, True
    if len(values) > 1:
        return sorted(str(value) for value in values)[0], False
    return next(iter(values)), True


def _scope_evidence(scope: Optional[Mapping[str, Any]]) -> List[Mapping[str, Any]]:
    if not isinstance(scope, Mapping):
        return []
    return [item for item in scope.get("evidence") or () if isinstance(item, Mapping)]


def _unblocked_not_eq(scope: Optional[Mapping[str, Any]]) -> List[Tuple[int, Mapping[str, Any]]]:
    return [
        (index, item) for index, item in enumerate(_scope_evidence(scope))
        if item.get("side") == "DISEQUIVALENCE" and item.get("unblocked") is True
    ]


def _sparing_from_scope(
    scope: Mapping[str, Any], index: int, reason_of: Mapping[str, str], registry: Any,
) -> List[List[Any]]:
    """The declarations that spared evidence ``index`` -- recomputed from the scope and the registry."""

    sparing = set()
    # a declaration sets a row aside as DISJOINT (admitted for the lane) or, in the main
    # lane, as DECLARATION_NOT_ADMITTED_FOR_LANE (declared and disjoint, admitted for the
    # conditional lane only); both are listed, with the lanes the registry admits
    set_aside = ("DISJOINT", "DECLARATION_NOT_ADMITTED_FOR_LANE")
    for cause in scope.get("causes") or ():
        if not isinstance(cause, Mapping):
            continue
        bases = cause.get("bases") or ()
        if index < len(bases) and bases[index] in set_aside:
            reason = reason_of.get(cause.get("cause_id"))
            declaration = registry.declaration_for(reason) if reason else None
            if declaration is None:
                raise ValueError("a spared row without a guard declaration")
            sparing.add((reason, tuple(sorted(lane.value for lane in declaration.admitted_lanes))))
    return sorted([reason, list(lanes)] for reason, lanes in sparing)


def contract_join_problems(f: PairFacts, column: Mapping[str, Any], registry: Any) -> List[str]:
    """Where a (strictly valid) column fails to join the pair's own objects (Issue #344).

    Every check reads an object **other than the record**: the decision receipt,
    the conditional receipt, the obligation scopes, the canonical bundle's
    decisive receipts, the completed counterexample replays, the E3 evidence
    column and the guard registry.  The record's own values are only what is
    compared, never a source (no circular check).
    """

    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import concrete_inputs

    refs = f.contract_refs or {}
    problems: List[str] = []
    decision = refs.get("decision_receipt") or {}
    if column.get("result_occurrence_id") != decision.get("result_occurrence_id"):
        problems.append("join_occurrence")
    main_scope = refs.get("main_scope")
    conditional_scope = f.scope_record
    conditional_receipt = refs.get("conditional_receipt") or {}
    eq_side = any(
        item.get("side") == "EQUIVALENCE"
        for scope in (main_scope, conditional_scope) for item in _scope_evidence(scope)
    )
    reason_of = {row[1]: row[2] for row in f.active_rows}
    registry_ok = all(
        not isinstance(scope, Mapping) or scope.get("guard_registry_digest") == registry.digest
        for scope in (main_scope, conditional_scope)
    )
    if not registry_ok:
        problems.append("join_registry_differs")
    records = list(column.get("records") or ())
    lane = records[0]["lane"] if records else None
    scope = main_scope if lane == "UNCONDITIONAL" else conditional_scope
    if lane == "UNCONDITIONAL" and f.payload_final_outcome != "NOT_EQ":
        problems.append("join_lane_outcome")
    if lane == "CONDITIONAL" and (f.payload_final_outcome == "NOT_EQ" or f.payload_conditional != "NOT_EQ"):
        problems.append("join_lane_outcome")
    if not isinstance(scope, Mapping):
        return problems + ["join_scope_missing"]
    receipt = decision if lane == "UNCONDITIONAL" else conditional_receipt
    if scope.get("lifecycle_projection_digest") != receipt.get("lifecycle_projection_digest"):
        problems.append("join_scope_receipt")
    if lane == "CONDITIONAL":
        if conditional_receipt.get("conditional_outcome") != "NOT_EQ":
            problems.append("join_conditional_receipt_outcome")
        if conditional_receipt.get("unconditional_receipt_digest") != decision.get("receipt_digest"):
            problems.append("join_conditional_receipt_unconditional")
        if scope.get("bound_to_receipt") is not True:
            problems.append("join_scope_unbound")
    unblocked = _unblocked_not_eq(scope)
    if sorted(item.get("evidence_id") or "" for _i, item in unblocked) != sorted(
        record["binding"]["evidence_receipt_digest"] for record in records
    ):
        problems.append("join_evidence_set")
    index_of = {item.get("evidence_id"): (index, item) for index, item in unblocked}
    decisive = {
        item.get("receipt_digest"): item for item in refs.get("decisive_receipts") or () if isinstance(item, Mapping)
    }
    replays = {tuple(pair) for pair in refs.get("counterexample_replays") or ()}
    for record in records:
        binding = record["binding"]
        inputs = record["inputs"]
        if binding["decision_receipt_digest"] != decision.get("receipt_digest"):
            problems.append("join_decision_receipt")
        if lane == "CONDITIONAL" and binding["conditional_receipt_digest"] != conditional_receipt.get("receipt_digest"):
            problems.append("join_conditional_receipt")
        if bool(inputs["eq_side_present"]) != eq_side:
            problems.append("join_eq_side")
        located = index_of.get(binding["evidence_receipt_digest"])
        if located is None:
            continue
        index, item = located
        if item.get("proof_kind") != inputs["proof_kind"]:
            problems.append("join_proof_kind")
        promotion = record.get("promotion") or {}
        authority = refs.get("promotion_authority")
        if promotion.get("setting") == "on" and promotion.get("authority_digest") is not None and (
            not isinstance(authority, Mapping) or authority.get("authority_digest") != promotion["authority_digest"]
            or (authority.get("judgment") or {}).get("state") != promotion.get("judgment")
        ):
            problems.append("join_promotion_authority")
        if inputs["family"] == "SMT_COUNTEREXAMPLE":
            if lane == "UNCONDITIONAL":
                receipt_row = decisive.get(binding["evidence_receipt_digest"])
                if receipt_row is None or receipt_row.get("proof_artifact_digest") != binding["proof_artifact_digest"]:
                    problems.append("join_decisive_receipt")
                if binding["formula_digest"] is not None and (
                    (binding["formula_digest"], binding["model_digest"]) not in replays
                ):
                    problems.append("join_counterexample_replay")
            continue
        if lane == "UNCONDITIONAL":
            # a promoted concrete receipt: its evidence is the promotion authority's, and the
            # decisive receipt names that record (it has no decisive event of its own)
            evidence = authority.get("evidence") if isinstance(authority, Mapping) else None
            receipt_row = decisive.get(binding["evidence_receipt_digest"])
            if receipt_row is None or receipt_row.get("proof_kind") != "CONCRETE_COUNTEREXAMPLE" or (
                receipt_row.get("proof_artifact_digest") != binding["evidence_record_digest"]
            ):
                problems.append("join_decisive_receipt")
            if promotion.get("judgment") != "PROMOTED":
                problems.append("join_promotion_authority")
        else:
            evidence = f.concrete_evidence_column
        if not isinstance(evidence, Mapping) or binding["evidence_record_digest"] != evidence.get("record_digest"):
            problems.append("join_evidence_record")
            continue
        if not registry_ok:
            continue
        try:
            again = concrete_inputs(
                proof_kind=item.get("proof_kind"),
                evidence_payload=evidence,
                sparing_declarations=_sparing_from_scope(scope, index, reason_of, registry),
                eq_side_present=eq_side,
                identity_binding=None,
            )
        except (KeyError, TypeError, ValueError):
            problems.append("join_concrete_inputs_unreadable")
            continue
        # the binding fact is joined to its own sources apart (``identity_binding_join``)
        again.pop("identity_binding", None)
        if again != {key: value for key, value in inputs.items() if key != "identity_binding"}:
            problems.append("join_concrete_inputs")
        receipt_sides = refs.get("pcode_premise") or {}
        if receipt_sides and (
            receipt_sides.get("languages") != [side["language_id"] for side in inputs["run_sides"]]
            or receipt_sides.get("compiler_specs") != [side["compiler_spec_id"] for side in inputs["run_sides"]]
        ):
            problems.append("join_pcode_premise")
    return sorted(set(problems))


#: Issue #348 PR-B: what a NOT_EQ's records say about P13, per pair (``identity_binding_join``)
IDENTITY_PRE_BINDING = "pre_identity_binding"  # a tree written before PR-B (no fact, none declared)
IDENTITY_VERIFIED = "joined"  # every fact joins the column, the signed target, the config and the signed result
IDENTITY_MISMATCH = "mismatch"  # a declared tree whose facts fail a join (or are missing)


def identity_binding_join(
    f: PairFacts, column: Mapping[str, Any], *, declared: Optional[str],
    expected: "ExpectedBinding", run_manifest: Mapping[str, str],
) -> Tuple[str, List[str]]:
    """``(class, problems)`` of one NOT_EQ column's binding facts (Issue #348 PR-B).

    Every check compares the records' fact with an object **other than the record**:
    the result's binding column, the signed target's binding, the run's config (the
    binding derived from it, its contract and premise manifest digests) and the
    signed result's preimage (the log's result is the signed one).  Which trees must
    carry the fact is the run manifest's declaration
    (``result_contract_identity_binding``), never the records' own shape.
    """
    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import IDENTITY_ASSESSMENT_RULES
    from scripts.function_tracer_pcode.authority.decision.execution_binding import (
        BindingRefused,
        identity_binding_fact,
    )
    from scripts.function_tracer_pcode.reporting.runner_concrete_policy import (
        KEY_DECISION_CONTRACT_DIGEST,
        KEY_PREMISE_MANIFEST_DIGEST,
    )

    facts = [record["inputs"].get("identity_binding", _ABSENT) for record in column["records"]]
    if declared is None:
        if any(fact is not _ABSENT for fact in facts):
            return IDENTITY_MISMATCH, ["identity_binding_without_declaration"]
        return IDENTITY_PRE_BINDING, []
    # any protocol this code has a rule for is read (an old tree is never re-interpreted
    # by a later protocol: ``not_eq_contract.IDENTITY_ASSESSMENT_RULES``); reuse is not
    # decided here (the descriptor and the target keep protocols apart)
    if declared not in IDENTITY_ASSESSMENT_RULES:
        return IDENTITY_MISMATCH, ["identity_binding_protocol_unknown"]
    if any(fact is _ABSENT for fact in facts):
        return IDENTITY_MISMATCH, ["record_without_identity_binding"]
    problems: List[str] = []
    if any(isinstance(fact, Mapping) and fact.get("protocol") != declared for fact in facts):
        problems.append("identity_binding_protocol_not_the_declared")
    if f.payload_signed is not True:
        problems.append("identity_binding_result_not_signed")
    try:
        own = identity_binding_fact(f.binding, protocol=declared)
    except BindingRefused:
        own = None
        problems.append("identity_binding_column_unreadable")
    for fact in facts:
        if own is not None and fact != own:
            problems.append("identity_binding_not_the_result_column")
        if not isinstance(fact, Mapping):
            continue
        if fact.get("binding_digest") != f.target_binding:
            problems.append("identity_binding_not_the_signed_target")
        if not expected.applies or expected.digest is None or fact.get("binding_digest") != expected.digest:
            problems.append("identity_binding_not_the_config")
        if fact.get("premise_manifest_digest") != column["manifest"].get("digest"):
            problems.append("identity_binding_manifest_not_the_column")
        if fact.get("premise_manifest_digest") != run_manifest.get(KEY_PREMISE_MANIFEST_DIGEST):
            problems.append("identity_binding_manifest_not_the_config")
        if fact.get("decision_contract_digest") != run_manifest.get(KEY_DECISION_CONTRACT_DIGEST):
            problems.append("identity_binding_contract_not_the_config")
    problems = sorted(set(problems))
    return (IDENTITY_MISMATCH if problems else IDENTITY_VERIFIED), problems


_ABSENT = object()


def _declared_identity_binding(tree: Tree) -> Tuple[Optional[str], bool]:
    from scripts.function_tracer_pcode.reporting.runner_concrete_policy import (
        KEY_RESULT_CONTRACT_IDENTITY_BINDING,
    )

    values = {manifest.get(KEY_RESULT_CONTRACT_IDENTITY_BINDING) for manifest in tree.manifests.values()}
    if not values:
        return None, True
    if len(values) > 1:
        return sorted(str(value) for value in values)[0], False
    return next(iter(values)), True


def not_eq_contract(tree: Tree) -> Dict[str, Any]:
    """Issue #344 (E5): every NOT_EQ's contract record, re-read strictly, joined and summarized.

    The tree's run manifest declares the contract version its code writes.  A
    tree that declares none and carries no column is a run before #344
    (``PRE_CONTRACT``, nothing to check); one that declares a version must give
    every NOT_EQ (main or conditional) a column the strict reader accepts and
    that joins the pair's receipts, scopes, evidence and registry
    (``contract_join_problems``); and no other pair may carry one.
    """
    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
        NOT_EQ_CONTRACT_VERSION,
        validate_column,
    )

    declared, halves_agree = _declared_contract(tree)
    declared_identity, identity_agree = _declared_identity_binding(tree)
    expected_bindings: Dict[int, ExpectedBinding] = {}
    identity_classes: Counter = Counter()
    identity_conditions: Counter = Counter()
    #: Issue #348 PR-B (AC 24): the denominators kept apart
    census: Counter = Counter()
    registry = production_guard_registry()
    problems: Counter = Counter()
    examples: List[str] = []
    by_lane_family: Counter = Counter()
    levels: Counter = Counter()
    means: Counter = Counter()
    states: Counter = Counter()
    m2_rows: Counter = Counter()
    m2_binding: Counter = Counter()
    m2_kinds: Counter = Counter()
    hazards: Counter = Counter()
    observation_levels: Counter = Counter()
    manifests: Counter = Counter()
    builder: Counter = Counter()
    sizes: List[float] = []
    seconds: List[float] = []
    counts: Counter = Counter()

    def bad(name: str, key: PairKey) -> None:
        problems[name] += 1
        if len(examples) < 20:
            examples.append(f"{name}: {'/'.join(key)}")

    if not halves_agree:
        problems["declaration_differs_between_halves"] += 1
    if not identity_agree:
        problems["identity_binding_declaration_differs_between_halves"] += 1
    for key, f in tree.facts.items():
        census["pairs"] += 1
        if f.finalization == "durable":
            census["supervisor_terminal"] += 1
        elif f.finalization != "resolved":
            census["status_unverified"] += 1
        elif not f.payload_read:
            census["resolved_without_payload"] += 1
    columns_present = any(f.not_eq_contract is not None or f.not_eq_contract_state is not None
                          for f in tree.facts.values())
    if declared is None:
        state = CONTRACT_UNDECLARED if columns_present else CONTRACT_PRE_CONTRACT
        if columns_present:
            problems["columns_without_declaration"] += 1
    elif declared != NOT_EQ_CONTRACT_VERSION:
        state = CONTRACT_UNKNOWN_VERSION
        problems["unknown_declared_version"] += 1
    else:
        state = None
    for key, f in tree.facts.items():
        if state is not None:
            break
        main_not_eq = f.payload_final_outcome == "NOT_EQ"
        conditional_not_eq = f.payload_conditional == "NOT_EQ"
        if not f.payload_read:
            if f.outcome == "NOT_EQ" or f.conditional == "NOT_EQ":
                counts["not_eq"] += 1
                counts["missing"] += 1
                bad("not_eq_payload_unread", key)
            continue
        if f.not_eq_contract_state is not None:
            builder[str(f.not_eq_contract_state.get("state"))] += 1
            if isinstance(f.not_eq_contract_state.get("bytes"), int):
                sizes.append(float(f.not_eq_contract_state["bytes"]))
        if f.not_eq_contract_seconds is not None and (f.not_eq_contract is not None or f.not_eq_contract_state):
            seconds.append(f.not_eq_contract_seconds)
        column = f.not_eq_contract
        if main_not_eq or conditional_not_eq:
            counts["not_eq"] += 1
        if column is None:
            if main_not_eq or conditional_not_eq:
                counts["missing"] += 1
                bad("not_eq_without_contract", key)
            continue
        if not (main_not_eq or conditional_not_eq):
            bad("contract_without_not_eq", key)
            continue
        try:
            validate_column(column)
        except (KeyError, TypeError, ValueError):
            counts["malformed"] += 1
            bad("contract_invalid", key)
            continue
        join = contract_join_problems(f, column, registry)
        if join:
            counts["inconsistent"] += 1
            for name in join:
                bad(name, key)
        counts["complete" if not join else "joined_with_problems"] += 1
        manifests[column["manifest"]["digest"]] += 1
        if declared_identity is None:
            # a tree that declares no protocol: its records carry no fact (checked in the join)
            run_manifest, expected = {}, ExpectedBinding(False)
        else:
            run_manifest = tree.manifest_for(tree.records[key])
            if id(run_manifest) not in expected_bindings:
                expected_bindings[id(run_manifest)] = expected_binding(run_manifest)
            expected = expected_bindings[id(run_manifest)]
        identity_class, identity_problems = identity_binding_join(
            f, column, declared=declared_identity, expected=expected, run_manifest=run_manifest,
        )
        identity_classes[identity_class] += 1
        for name in identity_problems:
            bad(name, key)
        for record in column["records"]:
            identity_item = next(
                item for item in record["conditions"] if item["condition"] == "PREMISE_MANIFEST_IN_IDENTITY"
            )
            identity_conditions[
                f"{identity_class}/{record['lane']}/{record['inputs']['family']}/"
                f"{identity_item['state']}/{identity_item['basis']}"
            ] += 1
        for record in column["records"]:
            inputs = record["inputs"]
            family = inputs["family"]
            lane = record["lane"]
            by_lane_family[f"{lane}/{family}"] += 1
            levels[f"{family}/{record['validity']['level']}"] += 1
            for name, value in sorted(record["validity"]["means"].items()):
                means[f"{family}/{name}={value}"] += 1
            for item in record["conditions"]:
                states[f"{family}/{item['condition']}={item['state']}/{item['basis']}"] += 1
            if family == "SMT_COUNTEREXAMPLE":
                m2 = inputs["m2"]
                m2_binding[f"{lane}/{m2['path'] or '-'}/{m2['state']}/{m2['detail'] or '-'}"] += 1
                for row_name, row_state in sorted((m2.get("rows") or {}).items()):
                    m2_rows[f"{row_name}={row_state}"] += 1
                for side, kinds in sorted((m2.get("kinds") or {}).items()):
                    for kind, value in sorted(kinds.items()):
                        m2_kinds[f"{side}/{kind}={value}"] += 1
                if record["validity"]["level"] != "V0":
                    bad("smt_not_v0", key)
            else:
                for name, value in sorted((record.get("hazards") or {}).items()):
                    hazards[f"{name}={value}"] += 1
                for side in inputs["observation"]["sides"]:
                    for element, (value, basis) in sorted(side["elements"].items()):
                        observation_levels[f"{side.get('value_class')}/{element}={value}/{basis}"] += 1
    if state is None:
        if len(manifests) > 1:
            problems["manifest_digests_differ"] += 1
        if counts["not_eq"] == 0:
            state = CONTRACT_NO_NOT_EQ
        elif counts["missing"] == counts["not_eq"]:
            state = CONTRACT_ALL_MISSING
        elif counts["missing"]:
            state = CONTRACT_PARTIAL_MISSING
        elif counts["malformed"]:
            state = CONTRACT_MALFORMED
        elif counts["inconsistent"] or problems:
            state = CONTRACT_INCONSISTENT
        else:
            state = CONTRACT_COMPLETE
    return {
        "declared_version": declared,
        "state": state,
        "aware": state not in (CONTRACT_PRE_CONTRACT,),
        "ok": state in _CONTRACT_OK_STATES and not problems,
        "counts": dict(sorted(counts.items())),
        "problems": dict(sorted(problems.items())),
        "examples": examples,
        "records_by_lane_family": dict(sorted(by_lane_family.items())),
        "validity_levels": dict(sorted(levels.items())),
        "means": dict(sorted(means.items())),
        "condition_states": dict(sorted(states.items())),
        "m2_binding": dict(sorted(m2_binding.items())),
        "m2_rows": dict(sorted(m2_rows.items())),
        "m2_kinds": dict(sorted(m2_kinds.items())),
        "hazards": dict(sorted(hazards.items())),
        "observation_elements": dict(sorted(observation_levels.items())),
        "manifest_digests": dict(sorted((str(k), v) for k, v in manifests.items())),
        "builder_states": dict(sorted(builder.items())),
        "column_bytes": _distribution(sizes),
        "builder_seconds": _distribution(seconds),
        "identity_binding": {
            "declared_protocol": declared_identity,
            "census": dict(sorted(census.items())),
            "not_eq_pairs": counts["not_eq"],
            "not_eq_without_column": counts["missing"],
            "columns": dict(sorted(identity_classes.items())),
            "records_p13": dict(sorted(identity_conditions.items())),
            "note": ("P13 is read from a record only in a column whose facts join the result's "
                     "binding column, the signed target, the config and the signed result (#348)"),
        },
        "note": ("a record, never a decision input: conditions are ESTABLISHED / UNESTABLISHED / "
                 "UNCHECKED / NOT_APPLICABLE; counts here are not promotions (#344)"),
    }


def transitions(baseline: Tree, treatment: Tree) -> Dict[str, Any]:
    from scripts.function_tracer_pcode.reporting.outcome_transition import build_transition

    report = build_transition(baseline.records, treatment.records)
    main_changes = [
        f"{row.sample_identity}/{row.function_name}/{row.pair_id}: {row.before} -> {row.after}"
        for row in report.changed_rows
    ]
    return {
        "main": report.as_dict(),
        "main_changed_pairs": main_changes[:100],
        "note": ("concrete execution runs after the unconditional decision, so a main change "
                 "between the two trees is run-to-run variation (#161, #183, load), not its effect"),
    }


# --------------------------------------------------------------------------
# Report
# --------------------------------------------------------------------------


def build_report(baseline_root: Path, treatment_root: Path, allowed: Sequence[str] = ()) -> Dict[str, Any]:
    return build_report_from_trees(load_tree(baseline_root), load_tree(treatment_root), allowed)


def build_report_from_trees(baseline: Tree, treatment: Tree, allowed: Sequence[str] = ()) -> Dict[str, Any]:
    checks = compare_conditions(baseline, treatment, allowed)
    settings = {
        "baseline": {scope or "": concrete_setting_of(m) for scope, m in baseline.manifests.items()},
        "treatment": {scope or "": concrete_setting_of(m) for scope, m in treatment.manifests.items()},
    }
    report = {
        "schema": REPORT_SCHEMA,
        "baseline": str(baseline.root),
        "treatment": str(treatment.root),
        "concrete_settings": settings,
        "conditions": {
            "comparable": not any(check.blocking for check in checks),
            "checks": [check.as_dict() for check in checks],
            "allowed": sorted(set(allowed)),
        },
        "setting_records": {"baseline": setting_check(baseline), "treatment": setting_check(treatment)},
        "integrity": {"baseline": integrity(baseline), "treatment": integrity(treatment)},
        "transitions": transitions(baseline, treatment),
        "detection": {"baseline": detection(baseline), "treatment": detection(treatment)},
        "against_baseline": against_baseline(baseline, treatment),
        "concrete_differences": concrete_differences(treatment),
        "observation": observation(treatment),
        "input_validity": input_validity(treatment),
        "blocked": blocked(treatment),
        "spared_against_baseline": spared_against_baseline(baseline, treatment),
        "funnel": funnel(treatment),
        "cost": cost(baseline, treatment),
        "not_eq_contract": {"baseline": not_eq_contract(baseline), "treatment": not_eq_contract(treatment)},
        "contradiction": {"baseline": contradiction(baseline), "treatment": contradiction(treatment)},
    }
    return report


def contradiction(tree: Tree) -> Dict[str, Any]:
    """Issue #344 PR-B: each EQ / concrete pair's classification, re-read and joined.

    A record must follow from its checks (``classification_from_json``) and explain its
    lane's receipt in the payload (``contradiction_join_problem``): a B2 / C UNKNOWN,
    which names no active cause, is traced by it.
    """
    from scripts.function_tracer_pcode.authority.decision.contradiction import (
        ContradictionLane,
        contradiction_join_problem,
        contradiction_record_from_json,
    )

    classes: Counter = Counter()
    problems: Counter = Counter()
    examples: List[str] = []
    for key, f in tree.facts.items():
        if f.contradiction_records is None:
            continue
        refs = f.contract_refs or {}
        receipts = {
            ContradictionLane.UNCONDITIONAL: (refs.get("decision_receipt"), "outcome"),
            ContradictionLane.CONDITIONAL: (refs.get("conditional_receipt"), "conditional_outcome"),
        }
        lanes = []
        try:
            records = [contradiction_record_from_json(item) for item in f.contradiction_records]
        except (TypeError, ValueError, KeyError, AttributeError):
            records, problem = [], "unreadable"
        else:
            problem = None if records else "empty_column"
        for record in records:
            receipt, outcome_key = receipts[record.lane]
            lanes.append(record.lane)
            problem = problem or (
                "receipt_missing" if not isinstance(receipt, Mapping) else contradiction_join_problem(
                    record, result_occurrence_id=receipt.get("result_occurrence_id"),
                    receipt_digest=receipt.get("receipt_digest"), outcome=receipt.get(outcome_key),
                )
            )
            classes[(record.lane.value, record.classification.klass.value,
                     "applied" if record.applied else "recorded")] += 1
        if len(lanes) != len(set(lanes)):
            problem = problem or "lane_repeated"
        if problem is not None:
            problems[problem] += 1
            if len(examples) < 20:
                examples.append(f"{problem}: {'/'.join(key)}")
    return {
        "ok": not problems,
        "classes": {"/".join(k): v for k, v in sorted(classes.items())},
        "problems": dict(sorted(problems.items())),
        "examples": examples,
    }


def report_exit_code(report: Mapping[str, Any]) -> int:
    if not report["conditions"]["comparable"]:
        return EXIT_NOT_COMPARABLE
    sides = ("baseline", "treatment")
    if not all(report["setting_records"][s]["ok"] and report["integrity"][s]["ok"] for s in sides):
        return EXIT_INTEGRITY
    contract = report.get("not_eq_contract") or {}
    if not all((contract.get(s) or {}).get("ok", True) for s in sides):
        return EXIT_INTEGRITY
    classified = report.get("contradiction") or {}
    if not all((classified.get(s) or {}).get("ok", True) for s in sides):
        return EXIT_INTEGRITY
    reconstruction = report["blocked"]["reconstruction"]
    if (reconstruction.get("record_disagrees") or reconstruction.get("rebuild_disagrees")
            or reconstruction.get("problems")):
        return EXIT_INTEGRITY
    return EXIT_OK


def pair_rows(baseline: Tree, treatment: Tree) -> List[str]:
    """One TSV row per pair (for audits outside the report)."""
    registry = production_guard_registry()
    rows = ["\t".join((
        "sample", "function", "left", "right", "label", "ground_truth",
        "baseline_main", "treatment_main", "baseline_conditional", "treatment_conditional",
        "funnel", "funnel_detail", "concrete_difference", "remaining_blockers", "spared_reasons", "scope_check",
    ))]
    for key in sorted(set(baseline.facts) | set(treatment.facts)):
        b = baseline.facts.get(key)
        t = treatment.facts.get(key)
        ref = t or b
        cls, detail = pair_funnel_class(t) if t else ("missing", "")
        reading = scope_reading(t, registry) if t and t.concrete_decisive else None
        if reading is None:
            rest, spared, check = "", "", ""
        elif reading.status != "read":
            rest, spared, check = "?", "?", reading.status
        else:
            rest = ",".join(reading.blocking)
            spared = ",".join(sorted({reason for reason, _cause in reading.spared}))
            check = ("record_ok" if reading.record_consistent else "record_DISAGREES") + "/" + (
                reading.rebuild_skipped if reading.rebuilt is None
                else "rebuilt_ok" if reading.rebuilt else "rebuild_DISAGREES"
            )
        rows.append("\t".join((
            *key, ref.label, ref.ground_truth or "",
            b.outcome if b else "MISSING", t.outcome if t else "MISSING",
            (b.conditional or "NONE") if b else "MISSING", (t.conditional or "NONE") if t else "MISSING",
            cls, detail, "1" if t and t.concrete_decisive else "0", rest, spared, check,
        )))
    return rows


#: The columns of the spared tracking table (Issue #325 AC15, E4 PR-B).
SPARED_TSV_COLUMNS = (
    "sample", "function", "left", "right", "label", "ground_truth", "baseline_conditional", "change",
    "spared_reasons", "spared_causes", "guards", "record_registry", "relies_on", "annotations",
    "residual_assumptions", "input_origin", "input_values", "input_validity", "observation",
    "observed_values", "terminations", "first_difference_bit", "value_class",
)


def _join(items: Iterable[Any]) -> str:
    return ";".join(str(item) for item in items)


def _observation_summary(observation: Mapping[str, Any]) -> str:
    """``compared/range/verified`` and, per side, ``element=state/basis``."""
    parts = [
        f"compared={observation.get('compared_bits')}",
        f"range={observation.get('difference_range')}",
        f"verified={observation.get('verified_bits')}",
        f"conflict={observation.get('conflict')}",
    ]
    for side in observation.get("sides") or ():
        if not isinstance(side, Mapping):
            continue
        elements = ",".join(
            f"{item.get('element')}={item.get('state')}/{item.get('basis')}"
            for item in side.get("elements") or () if isinstance(item, Mapping)
        )
        parts.append(f"side{side.get('side')}[{side.get('register')}:{side.get('value_class')}:{elements}]")
    return " ".join(parts)


#: How a spared conditional NOT_EQ relates to the baseline's conditional column
#: (``--spared``'s ``change`` and the report's ``spared_against_baseline``).
SPARED_CHANGE_NEW = "new"                          # baseline conditional UNKNOWN
SPARED_CHANGE_EXISTING = "existing"                # baseline conditional NOT_EQ already
SPARED_CHANGE_NO_BASELINE_CONDITIONAL = "new_no_baseline_conditional"  # baseline pair without one
SPARED_CHANGE_BASELINE_MISSING = "baseline_missing"                    # the pair is not in the baseline


def spared_change(key: Tuple[str, ...], baseline: Optional[Tree]) -> str:
    """The ``change`` of one spared treatment conditional NOT_EQ against the baseline
    (``""`` without a baseline).  Only ``new`` is a transition a declaration can explain:
    ``existing`` was NOT_EQ before, and the other classes have no baseline verdict to move."""
    if baseline is None:
        return ""
    before = baseline.facts.get(key)
    if before is None:
        return SPARED_CHANGE_BASELINE_MISSING
    if not before.conditional:
        return SPARED_CHANGE_NO_BASELINE_CONDITIONAL
    if before.conditional == OUTCOME_NOT_EQ:
        return SPARED_CHANGE_EXISTING
    if before.conditional == OUTCOME_UNKNOWN:
        return SPARED_CHANGE_NEW
    return f"from_{before.conditional}"


def _spared_facts(tree: Tree, registry: Any) -> Iterator[Tuple[Tuple[str, ...], PairFacts, "ScopeReading"]]:
    """Every treatment conditional NOT_EQ whose concrete evidence some active row spared and none blocked."""
    for key in sorted(tree.facts):
        f = tree.facts[key]
        if not f.concrete_decisive or f.conditional != OUTCOME_NOT_EQ:
            continue
        reading = scope_reading(f, registry)
        if reading.status != "read" or not reading.spared or reading.blocking:
            continue
        yield key, f, reading


def spared_against_baseline(baseline: Tree, treatment: Tree) -> Dict[str, Any]:
    """The spared conditional NOT_EQ split by ``spared_change`` (Issue #325 AC15): pairs,
    function pairs and the pairs per spared reason, so new and existing NOT_EQ are not summed."""
    registry = production_guard_registry()
    classes: Dict[str, List[PairFacts]] = {}
    reasons: Dict[str, Counter] = {}
    for key, f, reading in _spared_facts(treatment, registry):
        change = spared_change(key, baseline)
        classes.setdefault(change, []).append(f)
        for reason in sorted({reason for reason, _cause in reading.spared}):
            reasons.setdefault(change, Counter())[reason] += 1
    return {
        change: {**_pairs_and_functions(facts), "per_reason": dict(reasons[change].most_common())}
        for change, facts in sorted(classes.items())
    }


def spared_rows(tree: Tree, baseline: Optional[Tree] = None) -> List[str]:
    """One TSV row per conditional NOT_EQ that a declared row did not block (Issue #325 AC15).

    For each pair: the spared causes (reason, cause, basis ``DISJOINT``) and the
    guards of their declarations, what the evidence relies on (kind / side /
    slot) and its annotations, the residual assumptions (premise kinds), the
    input's origin and values, its validity level (V) and basis, the
    observation's elements per side, and the runs (observed values,
    terminations, the first differing bit).  ``baseline_conditional`` is the
    pair's conditional column in ``baseline`` (when given), so the table names
    the transitions.
    """
    registry = production_guard_registry()
    rows = ["\t".join(SPARED_TSV_COLUMNS)]
    for key, f, reading in _spared_facts(tree, registry):
        core = f.evidence_core
        difference = core.get("difference") or {}
        validity = core.get("input_validity") or {}
        reliance = core.get("reliance") or {}
        reasons = sorted({reason for reason, _cause in reading.spared})
        guards = []
        for reason in reasons:
            declared = registry.guards_for(reason)
            guards.append(f"{reason}=" + ("?" if declared is None else ",".join(sorted(k.value for k in declared))))
        before = baseline.facts.get(key) if baseline is not None else None
        rows.append("\t".join((
            *key, f.label, f.ground_truth or "",
            "" if baseline is None else ("MISSING" if before is None else (before.conditional or "NONE")),
            spared_change(key, baseline),
            _join(reasons),
            _join(f"{reason}:{cause[:16]}:DISJOINT" for reason, cause in sorted(reading.spared)),
            _join(guards),
            (reading.registry_digest or "")[:16],
            _join("/".join(str(part) for part in ref) for ref in reliance.get("refs") or ()),
            _join("/".join(str(part) for part in ref) for ref in reliance.get("annotations") or ()),
            _join(sorted({str(item.get("kind")) for item in core.get("premises") or () if isinstance(item, Mapping)})),
            str((difference.get("input") or {}).get("origin") or ""),
            json.dumps((difference.get("input") or {}).get("values")),
            f"{validity.get('level')}/{validity.get('basis')}",
            _observation_summary(core.get("observation") or {}),
            json.dumps(difference.get("observed_values")),
            _join(str((item or {}).get("termination")) for item in difference.get("results") or ()),
            str((difference.get("compared") or {}).get("first_difference_bit")),
            str(difference.get("value_class") or ""),
        )))
    return rows


def format_report(report: Mapping[str, Any]) -> str:
    lines = [f"concrete evaluation ({report['schema']})",
             f"  baseline : {report['baseline']}", f"  treatment: {report['treatment']}"]
    for side, scopes in report["concrete_settings"].items():
        for scope, value in scopes.items():
            lines.append(f"  {side}{'/' + scope if scope else ''} concrete: {value}")
    cond = report["conditions"]
    lines.append(f"conditions: {'COMPARABLE' if cond['comparable'] else 'NOT COMPARABLE'}")
    for check in cond["checks"]:
        if check["status"] != "same":
            mark = "allowed" if check["allowed"] else "BLOCKING"
            lines.append(f"  [{mark}] {check['name']} {check['status']}: "
                         f"{check['baseline']!r} -> {check['treatment']!r}")
    for section in ("setting_records", "integrity"):
        for side, value in report[section].items():
            lines.append(f"{section} {side}: ok={value['ok']} "
                         f"{value.get('counts') or value.get('failures')}")
            if section == "setting_records":
                lines.append(f"  concrete records {side}: {value['concrete_record_states']} "
                             f"inconsistent {value['concrete_record_inconsistencies']}")
                lines.extend(f"    {example}" for example in value["inconsistent_examples"])
    trans = report["transitions"]
    matrix = {f"{row['before']}->{row['after']}": row["count"] for row in trans["main"].get("matrix", [])}
    lines.append(f"main transitions: {matrix}")
    lines.append(f"  changed: {len(trans['main_changed_pairs'])} listed ({trans['note']})")
    for side in ("baseline", "treatment"):
        det = report["detection"][side]
        lines.append(f"detection {side}: Eq false NOT_EQ {det['eq_false_not_eq']['main']} main / "
                     f"{det['eq_false_not_eq']['conditional']} conditional / "
                     f"{det['eq_false_not_eq']['concrete_difference']} concrete")
        for view in ("neq", "neq_core"):
            v = det[view]
            lines.append(f"  {view}: pairs {v['pairs']} main NOT_EQ {v['main_not_eq']} conditional "
                         f"NOT_EQ {v['conditional_not_eq']} concrete {v['concrete_difference']}")
    for view in ("eq", "neq", "neq_core"):
        lines.append(f"against baseline {view}: {report['against_baseline'][view]}")
    cd = report["concrete_differences"]
    lines.append(f"concrete differences: {cd['pairs']} pairs / {cd['function_pairs']} function pairs / "
                 f"{cd['confirmed_witness_replays']} witnesses; conditional {cd['conditional_of_confirmed']}")
    ob = report["observation"]
    lines.append(f"observation (#327): {ob['pairs']} confirmed pairs; range {ob['difference_range']}; "
                 f"verified bits {ob['verified_bits']}; conflicts {len(ob['conflict_pairs'])}; "
                 f"unclassified {ob['unclassified_count']}")
    for key, value in ob["elements"].items():
        lines.append(f"  {key}: {value}")
    bl = report["blocked"]
    lines.append(f"scope: registry {bl['scope']['registry_digest'][:16]} "
                 f"({len(bl['scope']['declarations'])} declarations); records name "
                 f"{ {digest[:16]: n for digest, n in bl['scope']['record_registry_digests'].items()} }")
    lines.append(f"confirmed but held: {bl['pairs']} pairs / {bl['function_pairs']} function pairs; "
                 f"reconstruction {bl['reconstruction']}")
    for reason, value in bl["per_reason"].items():
        lines.append(f"  {reason}: {value}")
    sp = bl["spared"]
    lines.append(f"spared (non-applicability): {sp['pairs']} pairs / {sp['function_pairs']} function pairs; "
                 f"origins {sp['input_origins']}")
    lines.append(f"  V {sp['input_validity']}; TYPE_HYPOTHESIS {sp['relies_on_type_hypothesis']}; "
                 f"residual assumptions {sp['residual_assumptions']}")
    for reason, value in sp["per_reason"].items():
        lines.append(f"  {reason}: {value}")
    for change, value in report["spared_against_baseline"].items():
        lines.append(f"  against baseline {change}: {value['pairs']} pairs / {value['function_pairs']} "
                     f"function pairs; {value['per_reason']}")
    lines.append(f"funnel: {report['funnel']['pairs']}")
    lines.append(f"witnesses: {report['funnel']['witnesses']}")
    c = report["cost"]
    lines.append(f"wall delta: {c['wall_seconds']['delta_treatment_minus_baseline']}")
    lines.append(f"replay seconds: {c['concrete_replay_seconds']}; timeouts {c['timeouts']}")
    for side in ("baseline", "treatment"):
        contract = (report.get("not_eq_contract") or {}).get(side) or {}
        if contract.get("state") == CONTRACT_PRE_CONTRACT:
            lines.append(f"NOT_EQ contract ({side}): none declared (a tree before #344)")
            continue
        lines.append(f"NOT_EQ contract ({side}): {contract.get('state')} (declared "
                     f"{contract.get('declared_version')}) ok={contract['ok']} counts {contract.get('counts')} "
                     f"problems {contract['problems']}; records {contract['records_by_lane_family']}; "
                     f"builder {contract['builder_states']}")
        lines.append(f"  V {contract['validity_levels']}; means {contract['means']}")
        lines.append(f"  M2 binding {contract['m2_binding']}; hazards {contract['hazards']}")
        lines.append(f"  bytes {contract['column_bytes']}; seconds {contract['builder_seconds']}")
    for side in ("baseline", "treatment"):
        classified = (report.get("contradiction") or {}).get(side) or {}
        if classified:
            lines.append(f"EQ / concrete classes ({side}): ok={classified['ok']} {classified['classes']} "
                         f"problems {classified['problems']}")
    return "\n".join(lines) + "\n"


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--baseline", required=True, type=Path,
                        help="result tree without the concrete stages under evaluation")
    parser.add_argument("--treatment", required=True, type=Path,
                        help="result tree with them, otherwise run under the same conditions")
    parser.add_argument("--json", type=Path, default=None, help="write the report as JSON")
    parser.add_argument("--pairs", type=Path, default=None, help="write one TSV row per pair")
    parser.add_argument("--spared", type=Path, default=None,
                        help="write the spared tracking table: one TSV row per treatment conditional "
                             "NOT_EQ a declared row did not block (Issue #325 AC15)")
    parser.add_argument("--allow-difference", action="append", default=[], metavar="NAME",
                        help="a condition check (by the name the report prints) whose difference "
                             "is accepted; repeat for each")
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = build_parser().parse_args(argv)
    for path in (args.baseline, args.treatment):
        if not path.is_dir():
            print(f"error: not a directory: {path}", file=sys.stderr)
            return EXIT_USAGE
    try:
        baseline, treatment = load_tree(args.baseline), load_tree(args.treatment)
        report = build_report_from_trees(baseline, treatment, args.allow_difference)
    except (OSError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return EXIT_USAGE
    if args.json is not None:
        args.json.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    if args.pairs is not None:
        args.pairs.write_text("\n".join(pair_rows(baseline, treatment)) + "\n", encoding="utf-8")
    if args.spared is not None:
        args.spared.write_text("\n".join(spared_rows(treatment, baseline)) + "\n", encoding="utf-8")
    sys.stdout.write(format_report(report))
    return report_exit_code(report)


if __name__ == "__main__":
    sys.exit(main())
