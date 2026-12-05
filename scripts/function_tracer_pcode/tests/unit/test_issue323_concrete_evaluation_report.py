# -*- coding: utf-8 -*-
"""Issue #323 (C4): the concrete-execution evaluation report over synthetic trees.

Each tree is laid out as the runners write it -- ``run_manifest.txt``, the
publication manifest, ``<sample>/<function>/<function>_<pair>.pair-status.json``
and the pair log with the result JSON block -- so the report reads it through
the same readers as a real run.  The counts asserted here fix how each section
counts, including what it does with missing and unreadable records.

A confirmed pair with a conditional column carries what production writes for it
(Issue #325 E4): the evidence record in ``conditional_concrete_evidence`` and the
obligation-scope record the authority's rule produced, either under the
production guard registry or as a tree before E4 wrote it (the SAT-safety rows
removed from the lane's projection, no declaration).
"""
from __future__ import annotations

import collections
import json
import types
from pathlib import Path
from typing import Any, Dict, List, Optional

import pytest

from scripts.function_tracer_pcode.authority.contracts import CActiveBaseRow
from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
    Lane,
    SealedGuardRegistry,
    evaluate_obligation_scope,
    production_guard_registry,
    scoped_evidence,
)
from scripts.function_tracer_pcode.core.fact_reliance import (
    FactHandle,
    FactKind,
    FactProvenance,
    FactSide,
    FactSlot,
    FactTarget,
    ReliesOn,
)
from scripts.function_tracer_pcode.proof.concrete_counterexample import _digest
from scripts.function_tracer_pcode.proof.concrete_evidence import (
    CONCRETE_EVIDENCE_SCHEMA,
    CORE_MEMBERS,
    DIFFERENCE_MEMBERS,
    ConcreteDisequivalenceEvidence,
)
from scripts.function_tracer_pcode.proof.sat_safety_resolution import SAT_SAFETY_TYPED_REASON_IDS
from scripts.function_tracer_pcode.reporting import concrete_evaluation as ce

SHA_A = "a" * 64
SHA_B = "b" * 64
EQ_SAMPLE = "S/Eq/newV"
NEQ_SAMPLE = "S/Neq/newV-oldV"
CORE_EXCLUDED_SAMPLE = "CLEVER/UnchLoop/Neq/newV-oldV"


def _manifest(stages: str, budget: str, **overrides: str) -> Dict[str, str]:
    run = {
        "run_scope": "REPRESENTATIVE", "build_policy": "REUSE_OR_COMPILE", "max_samples": "0",
        "sample_filter": "", "pair_filter": "", "debug": "0", "dry_run": "0",
        "parallel_jobs": "4", "validation_summary_level": "compact", "equiv_timeout": "10",
        "decompile_timeout": "60", "pairwise_timeout": "5", "pairwise_timeout_hard": "30",
        "pair_process_timeout_seconds": "600", "pair_process_kill_after_seconds": "30",
        "prefilter_source_census_digest": "0" * 64, "identical_fast_path": "1",
        "analysis_timeout": "410", "analysis_timeout_margin": "190",
        "expander_dedup_case_limit_effective": "16", "callee_unbound_reuse": "1",
        "callee_unbound_reuse_shadow": "0",
        "analysis_config_schema": "eqbench-analysis-config-v6",
        "concrete_stages_requested": stages, "concrete_budget_requested": "60",
        "concrete_stages": stages, "concrete_budget": budget,
        "concrete_inactive_reason": "active" if stages != "none" else "not_requested",
        "analysis_source_digest_start": "1" * 64, "analysis_source_digest_end": "1" * 64,
        "python_version": "3.10", "ghidra_version": "12.0.1",
    }
    run.update(overrides)
    return run


def _setting(on: bool) -> Dict[str, Any]:
    return {
        "schema": "concrete-execution-setting-v1",
        "stages": ["witness_replay"] if on else [],
        "effective_stages": ["witness_replay"] if on else [],
        "inactive_reason": None if on else "not_requested",
        "budget_seconds": 60.0 if on else None, "run_time_limit_seconds": 20.0 if on else None,
        "step_limit": 300000 if on else None, "analysis_deadline_seconds": 410.0,
    }


def _concrete(confirmed: bool, replays: List[Dict[str, Any]], reasons=None, plan="OK",
              evidence: Optional[ConcreteDisequivalenceEvidence] = None) -> Dict[str, Any]:
    payload = {
        "adapter": "concrete-counterexample-proof-v1",
        "proof_kind": "CONDITIONAL_CONCRETE_COUNTEREXAMPLE" if confirmed else None,
        "assumption_set": [], "plan": plan, "witness_count": len(replays) or 1,
        "replays": replays, "confirmed": 0 if confirmed else None, "programs": [],
        "non_decisive_reasons": [] if confirmed else list(reasons or ["concrete_replay_not_confirmed"]),
    }
    if evidence is not None:
        payload["evidence_record_digest"] = evidence.record_digest
    record = {"artifact_payload": payload, "artifact_digest": _digest(payload), "premises": [],
              "diagnostics": {"seconds": 0.5, "replayed": len(replays)}}
    if evidence is not None:
        record["evidence"] = {"column": "conditional_concrete_evidence", "record_digest": evidence.record_digest}
    return record


def _reliance() -> ReliesOn:
    """A recorded closure like a production concrete difference's (execution basis and input surface)."""
    handles = []
    for side in (FactSide.LEFT, FactSide.RIGHT):
        for kind, slot in ((FactKind.PROGRAM_IMAGE, FactSlot.PROGRAM), (FactKind.ABI_MODEL, FactSlot.FUNCTION),
                           (FactKind.PARAMETER_STORAGE, FactSlot.PARAMETERS), (FactKind.RETURN_LOCATION, FactSlot.RETURN)):
            handles.append(FactHandle(kind, FactTarget(side, slot),
                                      provenance=FactProvenance.leaf(producer_site="test", origin="leaf")))
    return ReliesOn.closure_of(handles)


def _evidence(reliance: ReliesOn, origin: str = "smt_witness") -> ConcreteDisequivalenceEvidence:
    core: Dict[str, Any] = {member: {} for member in CORE_MEMBERS}
    core["schema"] = CONCRETE_EVIDENCE_SCHEMA
    core["difference"] = {member: None for member in DIFFERENCE_MEMBERS}
    core["difference"]["input"] = {"origin": origin}
    core["reliance"] = {**reliance.to_json(), "digest": reliance.digest, "annotations": []}
    return ConcreteDisequivalenceEvidence.create(core, reliance=reliance, result_occurrence_id="occ")


def _scope_record(rows, reliance: ReliesOn, scope: str) -> Dict[str, Any]:
    """The conditional obligation-scope record the authority writes for a concrete difference:
    ``production`` (the production guard registry, no discharge) or ``pre_e4`` (the C2 lane:
    SAT-safety rows removed from the projection, no declaration)."""
    active = [CActiveBaseRow("occ", row["occurrence_id"], row["cause_id"], row["reason_id"], "d",
                             row["decision_effect"], "t") for row in rows]
    if scope == "pre_e4":
        active = [row for row in active if row.reason_id not in SAT_SAFETY_TYPED_REASON_IDS]
        registry = SealedGuardRegistry.build(())
    else:
        registry = production_guard_registry()
    record = evaluate_obligation_scope(
        lane=Lane.CONDITIONAL, result_occurrence_id="occ", lifecycle_projection_digest="projection",
        rows=active, evidence=[scoped_evidence("CONDITIONAL_CONCRETE_COUNTEREXAMPLE", "e", relies_on=reliance)],
        registry=registry,
    )
    return json.loads(json.dumps(record.to_json()))


def _replay(status: str, reason: str, digest: str = "w1") -> Dict[str, Any]:
    return {"schema": "concrete-witness-replay-v1", "status": status, "reason": reason,
            "witness_digest": digest, "results": [{"termination": "RETURNED"}]}


def _row(reason: str, effect: str = "blocks_disequivalence") -> Dict[str, Any]:
    return {"reason_id": reason, "decision_effect": effect, "cause_id": reason, "occurrence_id": reason}


SAT = "counterexample_analysis_safety_unproven"


class TreeBuilder:
    def __init__(self, root: Path, stages: str, budget: str, *, producer: bool = False, **manifest: str) -> None:
        self.root = root
        self.on = stages != "none"
        #: write the producer's record as production does since #336 (``False``: a tree before it)
        self.producer = producer and self.on
        root.mkdir(parents=True)
        self.manifest = _manifest(stages, budget, **manifest)
        self.paths: List[str] = []

    def pair(self, sample: str, function: str, left: str, right: str, *, outcome: str,
             conditional: Optional[str] = None, lane: Optional[Dict[str, Any]] = None,
             rows=(), payload: bool = True, setting: Optional[Dict[str, Any]] = None,
             shas=(SHA_A, SHA_B), payload_conditional: Any = "same", premise_kinds=None,
             scope: Optional[str] = "production", scope_record: Optional[Dict[str, Any]] = None,
             producer: Any = "auto", column: Any = "auto",
             ) -> None:
        concrete = (lane or {}).get("concrete_replay")
        confirmed = bool(((concrete or {}).get("artifact_payload") or {}).get("proof_kind"))
        evidence = None
        if confirmed and conditional is not None and scope is not None:
            # an issued concrete column: the evidence record and its scope record
            reliance = _reliance()
            evidence = _evidence(reliance)
            lane = dict(lane, concrete_replay=_concrete(
                True, concrete["artifact_payload"]["replays"], evidence=evidence))
            if scope_record is None:
                scope_record = _scope_record(rows, reliance, scope)
        directory = self.root / sample / function
        directory.mkdir(parents=True, exist_ok=True)
        stem = f"{function}_{left}_{right}"
        status: Dict[str, Any] = {
            "canonical_outcome": outcome, "result_occurrence_id": "occ",
            "pair_execution_target": {
                "sample_identity": sample, "function_name": function,
                "left_binary_id": left, "right_binary_id": right,
                "left_binary_sha256": shas[0], "right_binary_sha256": shas[1],
            },
        }
        if conditional is not None:
            kinds = premise_kinds if premise_kinds is not None else (
                ["CONCRETE_CALLING_CONVENTION"] if lane and lane.get("concrete_replay") else ["X"])
            status["conditional_outcome"] = conditional
            status["conditional_decision_receipt"] = {
                "conditional_outcome": conditional, "result_occurrence_id": "occ",
                "assumption_set": [{"kind": kind} for kind in kinds],
            }
        (directory / f"{stem}.pair-status.json").write_text(json.dumps(status))
        log = "header\n"
        if payload:
            result = {
                "final_outcome": outcome,
                "conditional_outcome": conditional if payload_conditional == "same" else payload_conditional,
                "c_active_base": list(rows),
                "diagnostics": {
                    "concrete_execution_setting": setting if setting is not None else _setting(self.on),
                    "timings": {"boundary_seconds": {"conditional_lane": 0.25}},
                },
            }
            if lane is not None:
                result["diagnostics"]["conditional_lane"] = lane
            if producer == "auto":
                producer = self._production_producer(lane, outcome) if self.producer else None
            if producer is not None:
                result["diagnostics"]["concrete_producer"] = producer
            if column == "auto":
                column = dict(evidence.to_json()) if evidence is not None else None
            if column is not None:
                result["conditional_concrete_evidence"] = column
            if scope_record is not None:
                result["conditional_obligation_scope"] = scope_record
            log += ("=== EQUIVALENCE_RESULT_JSON_BEGIN ===\n" + json.dumps(result)
                    + "\n=== EQUIVALENCE_RESULT_JSON_END ===\n")
        (directory / f"{stem}.log").write_text(log)
        self.paths.append(f"{sample}/{function}/{stem}.pair-status.json")

    @staticmethod
    def _production_producer(lane: Optional[Dict[str, Any]], outcome: str) -> Dict[str, Any]:
        """R's record as production writes it for this lane record and outcome (Issue #336)."""
        lane = lane or {}
        if outcome == "NOT_EQ":
            return _producer("not_needed")
        concrete = lane.get("concrete_replay")
        if concrete is not None:
            return _producer("run", artifact=concrete["artifact_digest"])
        if lane.get("skipped") == "counterexample_committed":
            return _producer("not_needed")
        if lane.get("skipped") == "pair_terminal":
            return _producer("pair_terminal")
        return _producer("no_input")

    def close(self) -> Path:
        (self.root / "run_manifest.txt").write_text(
            "".join(f"{k}={v}\n" for k, v in self.manifest.items()))
        (self.root / "matrix-publication-manifest.json").write_text(json.dumps({
            "schema": "eqbench-matrix-publication-manifest-v4", "run_scope": "REPRESENTATIVE",
            "expected_pair_status_paths": sorted(self.paths), "verified_skipped_pair_status_paths": [],
        }))
        return self.root


def _producer(activation: str, *, artifact: Optional[str] = None, stop: Optional[str] = None,
              published: Optional[bool] = None) -> Dict[str, Any]:
    """The producer's record (``authority.decision.concrete_producer.ProducerRecord.to_json``)."""
    published = artifact is not None if published is None else published
    return {
        "version": "concrete-evidence-producer-v1", "activation": activation, "stop": stop,
        "stop_detail": None, "committed_input": None, "provisional_outcome": "UNKNOWN",
        "provisional_seconds": 0.1, "budget_seconds": 60.0 if activation == "run" else None,
        "reserve_seconds": 31.0 if activation == "run" else None, "seconds": 0.5,
        "artifact_digest": artifact,
        "event": {"published": published, "failure": None if published or artifact is None else "refused",
                  "sequence": 13 if published else None},
    }


def _lane(concrete=None, **extra) -> Dict[str, Any]:
    lane = {"conditional_lane": "non_decisive", **extra}
    if concrete is not None:
        lane["concrete_replay"] = concrete
    return lane


#: Reasons no E4 declaration covers (the return-width domain, R_V = 0): the rows that hold
#: a confirmed difference back in these fixtures, whatever E4 declares.
HELD_A = "return_width_provenance_unavailable"
HELD_B = "return_observation_contract_unproven"
#: A declared loop reason (E4 C3): spared like SAT-safety.
DECLARED_LOOP = "recurrence_proposal_validation_unproven"


def _populate(builder: TreeBuilder, scope: str = "production") -> None:
    """One pair per situation the report has to tell apart."""
    on = builder.on
    pair = builder.pair

    def scoped(*args, **kwargs):
        return pair(*args, scope=scope, **kwargs)

    builder = type("Scoped", (), {"pair": staticmethod(scoped)})()
    confirmed = _concrete(True, [_replay("CONFIRMED", "INT")]) if on else None
    # 1. confirmed, only declared rows (SAT-safety; with the production registry also a
    #    recurrence proposal, E4 C3) -> conditional NOT_EQ
    builder.pair(NEQ_SAMPLE, "f", "N_B1", "O_B1", outcome="UNKNOWN",
                 conditional="NOT_EQ" if on else None,
                 lane=_lane(confirmed, conditional_lane="issued") if on else _lane(),
                 rows=[_row(SAT)] + ([_row(DECLARED_LOOP, "blocks_decision")] if scope == "production" else []))
    # 2. confirmed, a recurrence row remains -> held at conditional UNKNOWN
    builder.pair(NEQ_SAMPLE, "f", "N_B2", "O_B2", outcome="UNKNOWN",
                 conditional="UNKNOWN" if on else None,
                 lane=_lane(confirmed, conditional_lane="issued") if on else _lane(),
                 rows=[_row(SAT), _row(HELD_A, "blocks_decision"),
                       _row("outcome_path_region_completeness_unproven", "blocks_equivalence")])
    # 3. confirmed (other function), two other reasons remain
    builder.pair(NEQ_SAMPLE, "g", "N_B1", "O_B1", outcome="UNKNOWN",
                 conditional="UNKNOWN" if on else None,
                 lane=_lane(confirmed, conditional_lane="issued") if on else _lane(),
                 rows=[_row(SAT), _row(HELD_A),
                       _row(HELD_B)])
    # 4. replayed, no evidence: one hazard and one time limit
    nothing = _concrete(False, [
        _replay("NO_EVIDENCE", "RUN_HAS_HAZARD:side0:UNDEFINED_MEMORY_READ", "w2"),
        _replay("NO_EVIDENCE", "RUN_DID_NOT_RETURN:side1:TIME_LIMIT", "w3"),
    ], reasons=["concrete_replay_not_confirmed", "concrete_replay_budget_exhausted"]) if on else None
    builder.pair(NEQ_SAMPLE, "h", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane(nothing), rows=[_row(SAT)])
    # 5. no witness
    builder.pair(NEQ_SAMPLE, "h", "N_B2", "O_B2", outcome="UNKNOWN",
                 lane=_lane(_concrete(False, [], reasons=["concrete_replay_no_witness"]) if on else None))
    # 6. input correspondence refused at the plan
    refused = _concrete(False, [], reasons=["concrete_replay_plan_refused"],
                        plan="INPUT_SURFACE:side0:PARAMETER_NOT_IN_REGISTER") if on else None
    builder.pair(NEQ_SAMPLE, "h", "N_B3", "O_B3", outcome="UNKNOWN", lane=_lane(refused))
    # 7. lane not run (counterexample committed)
    builder.pair(NEQ_SAMPLE, "k", "N_B1", "O_B1", outcome="UNKNOWN",
                 lane={"skipped": "counterexample_committed", "pair_stop_state": "x"})
    # 8. main NOT_EQ (not eligible)
    builder.pair(NEQ_SAMPLE, "k", "N_B2", "O_B2", outcome="NOT_EQ")
    # 9. TIMEOUT without a payload
    builder.pair(NEQ_SAMPLE, "k", "N_B3", "O_B3", outcome="TIMEOUT", payload=False)
    # 10. Neq-Core excluded function, confirmed
    builder.pair(CORE_EXCLUDED_SAMPLE, "foo", "N_B1", "O_B1", outcome="UNKNOWN",
                 conditional="NOT_EQ" if on else None,
                 lane=_lane(confirmed, conditional_lane="issued") if on else _lane(),
                 rows=[_row(SAT)])
    # 11/12. Eq pairs: equivalent, and UNKNOWN whose replay found no difference
    builder.pair(EQ_SAMPLE, "e", "B1", "B2", outcome="EQUIVALENT")
    same = _concrete(False, [_replay("NO_EVIDENCE", "NO_DIFFERENCE_OBSERVED", "w4")]) if on else None
    builder.pair(EQ_SAMPLE, "e", "B1", "B3", outcome="UNKNOWN", lane=_lane(same), rows=[_row(SAT)])


@pytest.fixture(params=[True, False], ids=["producer", "before_producer"])
def trees(tmp_path, request):
    """An OFF and an ON tree; the ON tree as production writes it since #336 (with the
    producer's records) or as a tree before it."""
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60", producer=request.param)
    _populate(off)
    _populate(on)
    return off.close(), on.close()


def test_a_matched_pair_of_trees_is_comparable_and_consistent(trees):
    report = ce.build_report(*trees)

    assert report["conditions"]["comparable"], report["conditions"]
    assert report["setting_records"]["baseline"]["ok"]
    assert report["setting_records"]["treatment"]["ok"]
    assert report["setting_records"]["treatment"]["counts"] == {"agrees": 11, "no_result_payload": 1}
    assert report["integrity"]["treatment"]["ok"], report["integrity"]
    assert ce.report_exit_code(report) == ce.EXIT_OK


def test_the_three_tiers_are_counted_apart(trees):
    det = ce.build_report(*trees)["detection"]

    neq = det["treatment"]["neq"]
    assert neq["main_not_eq"] == {"pairs": 1, "function_pairs": 1}
    assert neq["conditional_not_eq"] == {"pairs": 2, "function_pairs": 2}
    assert neq["concrete_difference"] == {"pairs": 4, "function_pairs": 3}
    assert neq["main_or_conditional_not_eq"] == {"pairs": 3, "function_pairs": 3}
    # Neq-Core leaves the UnchLoop foo out
    core = det["treatment"]["neq_core"]
    assert core["pairs"] == neq["pairs"] - 1
    assert core["conditional_not_eq"] == {"pairs": 1, "function_pairs": 1}
    # the baseline (SMT only) has the main column and nothing else
    assert det["baseline"]["neq"]["conditional_not_eq"] == {"pairs": 0, "function_pairs": 0}
    assert det["baseline"]["neq"]["concrete_difference"] == {"pairs": 0, "function_pairs": 0}
    assert det["treatment"]["eq_false_not_eq"] == {
        "main": 0, "conditional": 0, "concrete_difference": 0, "pairs": []}


def test_detection_against_the_smt_only_baseline_keeps_the_columns_apart(trees):
    against = ce.build_report(*trees)["against_baseline"]

    neq = against["neq"]
    assert neq["baseline_main_not_eq"] == {"pairs": 1, "function_pairs": 1}
    assert neq["gained_main"] == {"pairs": 0, "function_pairs": 0}
    assert neq["gained_conditional_only"] == {"pairs": 2, "function_pairs": 2}
    assert neq["lost_main"] == {"pairs": 0, "function_pairs": 0}
    assert neq["difference_only"] == {"pairs": 2, "function_pairs": 2}
    assert against["neq_core"]["gained_conditional_only"] == {"pairs": 1, "function_pairs": 1}
    assert against["eq"]["gained_conditional_only"] == {"pairs": 0, "function_pairs": 0}


def test_confirmed_pairs_held_back_are_broken_down_by_remaining_reason(trees):
    blocked = ce.build_report(*trees)["blocked"]

    assert blocked["pairs"] == 2 and blocked["function_pairs"] == 2
    # blocks_equivalence rows never hold a NOT_EQ back; SAT-safety is not applicable to a
    # concrete difference (its declared guards; read from the scope record, not a list)
    assert blocked["per_reason"] == {
        HELD_A: {
            "pairs": 2, "function_pairs": 2, "sole_remaining_reason_pairs": 1},
        HELD_B: {
            "pairs": 1, "function_pairs": 1, "sole_remaining_reason_pairs": 0},
    }
    assert blocked["combinations"] == {
        HELD_A: 1,
        HELD_B + "," + HELD_A: 1,
    }
    assert blocked["reconstruction"] == {
        "record_agrees": 4, "record_disagrees": 0, "rebuild_agrees": 4, "rebuild_disagrees": 0,
        "rebuild_skipped": {}, "unread": {}, "problems": {},
    }
    # the declarations the records were read and rebuilt under
    registry = production_guard_registry()
    assert blocked["scope"]["registry_digest"] == registry.digest
    assert blocked["scope"]["record_registry_digests"] == {registry.digest: 4}
    assert {item["reason_id"] for item in blocked["scope"]["declarations"]} == set(registry.declared_reason_ids())
    assert set(SAT_SAFETY_TYPED_REASON_IDS) <= set(registry.declared_reason_ids())
    # the confirmed differences issued while declared rows were active (non-applicability)
    spared = blocked["spared"]
    assert spared["pairs"] == 2 and spared["function_pairs"] == 2
    assert spared["per_reason"] == {
        "counterexample_analysis_safety_unproven": {"pairs": 2, "causes": 2, "function_pairs": 2},
        DECLARED_LOOP: {"pairs": 1, "causes": 1, "function_pairs": 1},
    }
    assert spared["input_origins"] == {"smt_witness": 2}
    assert spared["by_label"]["Eq"] == {"pairs": 0, "function_pairs": 0}


def test_the_spared_tracking_table_names_every_spared_not_eq(trees, tmp_path):
    """Issue #325 AC15 (E4 PR-B): one row per conditional NOT_EQ a declared row did not
    block -- the spared causes and their guards, the reliance, the residual assumptions,
    the input (origin, values, V), the observation and the runs."""
    baseline, treatment = (ce.load_tree(path) for path in trees)
    rows = ce.spared_rows(treatment, baseline)
    header = rows[0].split("\t")
    assert tuple(header) == ce.SPARED_TSV_COLUMNS
    body = [dict(zip(header, row.split("\t"))) for row in rows[1:]]
    spared = ce.build_report(*trees)["blocked"]["spared"]
    assert len(body) == spared["pairs"] == 2
    registry = production_guard_registry()
    guards = {SAT: "SMT_MODEL_REALIZABILITY", DECLARED_LOOP: "LOOP_SUMMARY_VALIDITY"}
    assert sorted(row["spared_reasons"] for row in body) == [SAT, SAT + ";" + DECLARED_LOOP]
    for row in body:
        reasons = row["spared_reasons"].split(";")
        assert row["guards"] == ";".join(f"{reason}={guards[reason]}" for reason in reasons)
        assert all(item.endswith(":DISJOINT") for item in row["spared_causes"].split(";"))
        assert row["record_registry"] == registry.digest[:16]
        assert row["baseline_conditional"] in ("NONE", "UNKNOWN")
        assert row["change"] == {"NONE": ce.SPARED_CHANGE_NO_BASELINE_CONDITIONAL,
                                 "UNKNOWN": ce.SPARED_CHANGE_NEW}[row["baseline_conditional"]]
        assert row["input_origin"] == "smt_witness"
        assert row["relies_on"] and row["input_validity"].count("/") == 1
    # the aggregates over the same pairs
    assert sum(spared["input_validity"].values()) == spared["pairs"]
    assert 0 <= spared["relies_on_type_hypothesis"] <= spared["pairs"]
    # new and existing NOT_EQ are split, never summed: the classes partition the spared pairs
    split = ce.build_report(*trees)["spared_against_baseline"]
    assert sum(value["pairs"] for value in split.values()) == spared["pairs"]
    for change, value in split.items():
        assert value["pairs"] == sum(1 for row in body if row["change"] == change)
        assert value["per_reason"] == dict(collections.Counter(
            reason for row in body if row["change"] == change for reason in row["spared_reasons"].split(";")))
    out = tmp_path / "s.tsv"
    assert ce.main(["--baseline", str(trees[0]), "--treatment", str(trees[1]), "--spared", str(out)]) == ce.EXIT_OK
    assert out.read_text().splitlines() == rows


@pytest.mark.parametrize(("before", "change"), [
    ("absent", "baseline_missing"),
    (None, "new_no_baseline_conditional"),
    ("UNKNOWN", "new"),
    ("NOT_EQ", "existing"),
    ("EQUIVALENT", "from_EQUIVALENT"),
])
def test_a_spared_not_eq_is_named_new_only_against_a_baseline_unknown(before, change):
    """``--spared``'s ``change``: only a baseline conditional UNKNOWN is a new NOT_EQ; one that
    was NOT_EQ already is ``existing``, and no baseline verdict is not counted as a transition."""
    key = ("s", "f", "L", "R")
    facts = {} if before == "absent" else {key: types.SimpleNamespace(conditional=before)}
    assert ce.spared_change(key, types.SimpleNamespace(facts=facts)) == change
    assert ce.spared_change(key, None) == ""


def test_a_tree_written_before_e4_is_read_from_its_records_alone(tmp_path):
    """A tree whose records name another registry (before E4: SAT-safety rows were removed
    from the lane's projection) is read from the records without a rebuild, and gives the
    same breakdown: no list of reasons is needed to read it."""
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60")
    _populate(off)
    _populate(on, scope="pre_e4")
    report = ce.build_report(off.close(), on.close())
    blocked = report["blocked"]

    assert blocked["per_reason"][HELD_A]["pairs"] == 2
    assert blocked["reconstruction"]["record_agrees"] == 4
    assert blocked["reconstruction"]["rebuild_skipped"] == {"registry_differs": 4}
    assert blocked["spared"]["pairs"] == 0      # nothing was judged: the rows were removed
    assert ce.report_exit_code(report) == ce.EXIT_OK


def test_the_funnel_separates_each_reason_a_pair_left_the_replay(trees):
    funnel = ce.build_report(*trees)["funnel"]
    # with the producer's records, the committed pair says why R did not start (#336)
    with_producer = any(f.producer is not None for f in ce.load_tree(trees[1]).facts.values())
    left = ("producer_not_run", {"not_needed": 1}) if with_producer else (
        "lane_not_run", {"counterexample_committed": 1})

    assert funnel["pairs"] == {
        "confirmed": 4, "not_eligible": 3, "replayed_no_evidence": 2, "no_witness": 1,
        "plan_refused_input": 1, left[0]: 1,
    }
    assert funnel["pair_details"]["replayed_no_evidence"] == {
        "hazard+limit+budget_exhausted": 1, "no_difference": 1}
    assert funnel["pair_details"][left[0]] == left[1]
    assert funnel["witnesses"] == {"confirmed": 4, "hazard": 1, "limit": 1, "no_difference": 1}


def test_the_baseline_funnel_says_the_stage_was_off(trees):
    baseline = ce.load_tree(trees[0])

    classes = {ce.pair_funnel_class(f)[0] for f in baseline.facts.values() if f.outcome == "UNKNOWN"}
    assert classes == {"stage_off", "lane_not_run"}


def test_differences_count_pairs_function_pairs_and_witnesses(trees):
    diff = ce.build_report(*trees)["concrete_differences"]

    assert (diff["pairs"], diff["function_pairs"], diff["confirmed_witness_replays"]) == (4, 3, 4)
    assert diff["distinct_confirmed_witnesses"] == 1
    assert diff["conditional_of_confirmed"] == {"NOT_EQ": 2, "UNKNOWN": 2}


@pytest.mark.parametrize("override,name", [
    ({"analysis_source_digest_start": "2" * 64, "analysis_source_digest_end": "2" * 64}, "source_digest"),
    ({"parallel_jobs": "8"}, "analysis_config.parallel_jobs"),
    ({"analysis_timeout": "300"}, "analysis_config.analysis_timeout_seconds"),
    ({"ghidra_version": "12.1"}, "environment.ghidra_version"),
    ({"analysis_source_digest_end": "3" * 64}, "source_stable.treatment"),
])
def test_a_difference_in_conditions_is_named_and_blocks_unless_allowed(tmp_path, override, name):
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60", **override)
    _populate(off)
    _populate(on)
    roots = off.close(), on.close()

    report = ce.build_report(*roots)
    names = {c["name"] for c in report["conditions"]["checks"] if c["status"] != "same"}
    assert name in names
    assert ce.report_exit_code(report) == ce.EXIT_NOT_COMPARABLE

    allowed = ce.build_report(*roots, allowed=sorted(names))
    assert allowed["conditions"]["comparable"]
    assert allowed["conditions"]["allowed"] == sorted(names)


def test_different_binaries_or_pairs_block(tmp_path):
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60")
    _populate(off)
    _populate(on)
    on.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN")
    off.pair(NEQ_SAMPLE, "z", "N_B2", "O_B2", outcome="UNKNOWN", shas=(SHA_A, SHA_A))
    on.pair(NEQ_SAMPLE, "z", "N_B2", "O_B2", outcome="UNKNOWN", shas=(SHA_A, SHA_B))
    report = ce.build_report(off.close(), on.close())

    checks = {c["name"]: c for c in report["conditions"]["checks"]}
    assert checks["pair_set"]["status"] == "differs"
    assert checks["pair_set"]["treatment"] == 1
    assert checks["binaries.differing_pairs"]["treatment"] == 1
    assert not report["conditions"]["comparable"]


def test_a_tree_without_the_concrete_identity_is_not_comparable(tmp_path):
    off = TreeBuilder(tmp_path / "off", "none", "0", analysis_config_schema="eqbench-analysis-config-v5")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60")
    _populate(off)
    _populate(on)
    report = ce.build_report(off.close(), on.close())

    names = {c["name"] for c in report["conditions"]["checks"] if c["status"] != "same"}
    assert "concrete_setting_recorded" in names
    assert not report["conditions"]["comparable"]


def test_a_pair_whose_record_contradicts_its_manifest_is_an_integrity_failure(tmp_path):
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60")
    _populate(off)
    _populate(on)
    off.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane())
    # the treatment says ON, this pair ran OFF (and so left no replay record)
    on.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane(), setting=_setting(False))
    report = ce.build_report(off.close(), on.close())

    assert report["setting_records"]["treatment"]["counts"]["disagrees"] == 1
    assert not report["setting_records"]["treatment"]["ok"]
    assert ce.report_exit_code(report) == ce.EXIT_INTEGRITY


def test_a_replay_record_in_an_off_tree_is_an_integrity_failure(tmp_path):
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60")
    _populate(off)
    _populate(on)
    record = _concrete(False, [], reasons=["concrete_replay_no_witness"])
    off.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane(record))
    on.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane(record))
    report = ce.build_report(off.close(), on.close())

    assert report["setting_records"]["baseline"]["concrete_record_inconsistencies"] == {
        "concrete_record_without_stage": 1}
    assert ce.report_exit_code(report) == ce.EXIT_INTEGRITY


def test_status_and_result_json_disagreeing_is_an_integrity_failure(tmp_path):
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60")
    _populate(off)
    _populate(on)
    off.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane())
    on.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", conditional="NOT_EQ",
            payload_conditional="UNKNOWN", lane=_lane())
    report = ce.build_report(off.close(), on.close())

    assert report["integrity"]["treatment"]["failures"] == {"status_conditional_vs_result_json": 1}
    assert ce.report_exit_code(report) == ce.EXIT_INTEGRITY


def test_a_tampered_replay_record_fails_its_digest(tmp_path):
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60")
    _populate(off)
    _populate(on)
    record = _concrete(False, [], reasons=["concrete_replay_no_witness"])
    record["artifact_payload"]["witness_count"] = 99
    off.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane())
    on.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane(record))
    report = ce.build_report(off.close(), on.close())

    assert report["integrity"]["treatment"]["failures"] == {"concrete_artifact_digest": 1}


def _with_extra_pair(tmp_path, **kwargs):
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60")
    _populate(off)
    _populate(on)
    off.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane())
    on.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN",
            lane=_lane(_concrete(True, [_replay("CONFIRMED", "INT")]), conditional_lane="issued"), **kwargs)
    return ce.build_report(off.close(), on.close())


def test_a_record_that_contradicts_the_verdict_fails(tmp_path):
    # NOT_EQ issued although the record says an undeclared row blocks the concrete difference
    report = _with_extra_pair(tmp_path, conditional="NOT_EQ", rows=[_row(HELD_B)])

    assert report["blocked"]["reconstruction"]["record_disagrees"] == 1
    assert ce.report_exit_code(report) == ce.EXIT_INTEGRITY


def test_a_record_its_rebuild_contradicts_fails(tmp_path):
    # the record spares an undeclared row (DISJOINT) and the verdict follows it: the record is
    # self-consistent, the rule rebuilt from the rows and the reliance is not
    rows = [_row(HELD_B)]
    record = _scope_record(rows, _reliance(), "production")
    record["causes"][0]["bases"] = ["DISJOINT"]
    record["evidence"][0]["unblocked"] = True
    report = _with_extra_pair(tmp_path, conditional="NOT_EQ", rows=rows, scope_record=record)

    assert report["blocked"]["reconstruction"]["record_agrees"] == 5
    assert report["blocked"]["reconstruction"]["rebuild_disagrees"] == 1
    assert ce.report_exit_code(report) == ce.EXIT_INTEGRITY


def test_a_record_naming_a_cause_the_rows_do_not_have_fails(tmp_path):
    rows = [_row(SAT)]
    record = _scope_record(rows, _reliance(), "production")
    record["causes"][0]["cause_id"] = "not-a-row"
    report = _with_extra_pair(tmp_path, conditional="NOT_EQ", rows=rows, scope_record=record)

    assert report["blocked"]["reconstruction"]["problems"] == {"cause_not_in_rows": 1}
    assert ce.report_exit_code(report) == ce.EXIT_INTEGRITY


def test_a_pair_whose_external_lane_was_decisive_is_read_from_its_record(tmp_path):
    # the assumption discharge is not written row by row: no rebuild, the record decides
    report = _with_extra_pair(tmp_path, conditional="UNKNOWN", rows=[_row(SAT), _row(HELD_B)])
    assert report["blocked"]["reconstruction"]["rebuild_agrees"] == 5
    off = TreeBuilder(tmp_path / "off2", "none", "0")
    on = TreeBuilder(tmp_path / "on2", "witness_replay", "60")
    off.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane())
    on.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", conditional="NOT_EQ",
            lane=_lane(_concrete(True, [_replay("CONFIRMED", "INT")]), conditional_lane="issued",
                       proof_kind="CONDITIONAL_SAFE_COUNTEREXAMPLE"),
            rows=[_row(SAT)])
    blocked = ce.build_report(off.close(), on.close())["blocked"]
    assert blocked["reconstruction"]["rebuild_skipped"] == {"external_lane_decisive": 1}
    assert blocked["reconstruction"]["record_agrees"] == 1


def test_a_confirmed_pair_without_a_column_is_unread_not_a_failure(tmp_path):
    # a decisive artifact whose record was not issued (an issuance condition failed)
    report = _with_extra_pair(tmp_path, conditional=None, rows=[_row(SAT)])
    assert report["blocked"]["reconstruction"]["unread"] == {"no_scope_record": 1}
    assert ce.report_exit_code(report) == ce.EXIT_OK


def test_an_eq_difference_is_reported_as_a_false_not_eq(tmp_path):
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60")
    _populate(off)
    _populate(on)
    off.pair(EQ_SAMPLE, "e", "B2", "B3", outcome="UNKNOWN", lane=_lane())
    on.pair(EQ_SAMPLE, "e", "B2", "B3", outcome="UNKNOWN", conditional="UNKNOWN",
            lane=_lane(_concrete(True, [_replay("CONFIRMED", "INT")]), conditional_lane="issued"),
            rows=[_row(SAT), _row(HELD_B)])
    det = ce.build_report(off.close(), on.close())["detection"]["treatment"]

    assert det["eq_false_not_eq"]["concrete_difference"] == 1
    assert det["eq_false_not_eq"]["conditional"] == 0
    assert len(det["eq_false_not_eq"]["pairs"]) == 1


def test_the_cli_writes_json_and_tsv_and_returns_the_exit_code(trees, tmp_path, capsys):
    out, tsv = tmp_path / "r.json", tmp_path / "p.tsv"
    code = ce.main(["--baseline", str(trees[0]), "--treatment", str(trees[1]),
                    "--json", str(out), "--pairs", str(tsv)])

    assert code == ce.EXIT_OK
    assert json.loads(out.read_text())["schema"] == ce.REPORT_SCHEMA
    rows = tsv.read_text().splitlines()
    assert len(rows) == 13  # header + 12 pairs
    header = rows[0].split("\t")
    assert header[13:] == ["remaining_blockers", "spared_reasons", "scope_check"]
    held = [r for r in rows if r.split("\t")[13] == HELD_B + "," + HELD_A]
    assert len(held) == 1
    assert held[0].split("\t")[14:] == ["counterexample_analysis_safety_unproven", "record_ok/rebuilt_ok"]
    assert "COMPARABLE" in capsys.readouterr().out


# --------------------------------------------------------------------------
# The concrete records against the producer contract (Issue #336; #325 E4 PR-A)
# --------------------------------------------------------------------------


def _producer_trees(tmp_path):
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60", producer=True)
    _populate(off)
    _populate(on)
    return off, on


@pytest.mark.parametrize("activation,lane", [
    ("no_input", _lane()),
    ("no_input", _lane(conditional_lane="not_constructed")),
    ("no_budget", _lane(conditional_lane="not_constructed")),
    ("pair_terminal", {"skipped": "pair_terminal"}),
    ("not_eligible", None),
    ("no_analysis_deadline", _lane(conditional_lane="not_constructed")),
])
def test_a_producer_that_did_not_start_is_a_state_not_an_inconsistency(tmp_path, activation, lane):
    off, on = _producer_trees(tmp_path)
    off.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=lane)
    on.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=lane, producer=_producer(activation))
    report = ce.build_report(off.close(), on.close())

    records = report["setting_records"]["treatment"]
    assert records["ok"], records
    assert records["concrete_record_inconsistencies"] == {}
    assert records["concrete_record_states"][f"not_run:{activation}"] >= 1
    assert ce.report_exit_code(report) == ce.EXIT_OK
    facts = [f for f in ce.load_tree(on.root).facts.values() if f.key[1] == "z"][0]
    assert ce.pair_funnel_class(facts) == ("producer_not_run", activation)


def test_a_stopped_producer_and_a_refused_event_are_states(tmp_path):
    off, on = _producer_trees(tmp_path)
    nothing = _concrete(False, [], reasons=["concrete_replay_no_witness"])
    for name in ("y", "z"):
        off.pair(NEQ_SAMPLE, name, "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane())
    on.pair(NEQ_SAMPLE, "y", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane(conditional_lane="not_constructed"),
            producer=_producer("run", stop="stopped_by_limitation"))
    on.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane(conditional_lane="not_constructed"),
            producer=_producer("run", artifact=nothing["artifact_digest"], published=False))
    report = ce.build_report(off.close(), on.close())

    records = report["setting_records"]["treatment"]
    assert records["ok"], records
    assert records["concrete_record_states"]["stopped:stopped_by_limitation"] == 1
    assert records["concrete_record_states"]["event_unpublished"] == 1
    funnel = report["funnel"]["pair_details"]
    assert funnel["producer_stopped"] == {"stopped_by_limitation": 1}
    assert funnel["producer_event_unpublished"] == {"refused": 1}


def _inconsistent(tmp_path, *, lane, producer, column="auto", stage_on=True, conditional=None, rows=()):
    off, on = _producer_trees(tmp_path)
    off.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane())
    on.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=lane, producer=producer, column=column,
            conditional=conditional, rows=rows, setting=None if stage_on else _setting(False))
    return ce.build_report(off.close(), on.close())


_RECORD = _concrete(False, [_replay("NO_EVIDENCE", "NO_DIFFERENCE_OBSERVED")])


@pytest.mark.parametrize("lane,producer,name", [
    # R did not start, yet the lane carries a replay record
    (_lane(_RECORD), _producer("no_input"), "concrete_record_without_producer_run"),
    # R ran and published its artifact; the lane reached the record but carries none
    (_lane(conditional_lane="not_constructed"), _producer("run", artifact=_RECORD["artifact_digest"]),
     "producer_artifact_absent_from_lane"),
    # the lane's record is another artifact than R's
    (_lane(_RECORD), _producer("run", artifact="f" * 64), "lane_record_is_not_producer_artifact"),
    # the lane used an artifact whose record event was never published
    (_lane(_RECORD), _producer("run", artifact=_RECORD["artifact_digest"], published=False),
     "concrete_record_without_recorded_event"),
    # the event was published, yet the lane did not find it in the sealed stream
    (_lane(conditional_lane="not_constructed", concrete_not_in_stream=True),
     _producer("run", artifact=_RECORD["artifact_digest"]), "published_event_not_in_sealed_stream"),
    # R started but left neither an artifact nor a stop
    (_lane(conditional_lane="not_constructed"), _producer("run"), "producer_run_without_artifact_or_stop"),
    # R stopped before an artifact, yet the lane carries a replay record
    (_lane(_RECORD), _producer("run", stop="failed"), "concrete_record_without_producer_artifact"),
    # a stop recorded by an R that never started (only a failed activation may)
    (_lane(), _producer("no_input", stop="failed"), "producer_stop_without_run"),
    # an R that left an artifact and a stop other than the spent budget
    (_lane(_RECORD), _producer("run", artifact=_RECORD["artifact_digest"], stop="failed"),
     "producer_artifact_with_stop"),
    # an activation outside the producer's vocabulary
    (_lane(), _producer("started_somehow"), "producer_activation_unrecognised"),
])
def test_each_record_contradiction_fails_the_report(tmp_path, lane, producer, name):
    report = _inconsistent(tmp_path, lane=lane, producer=producer)

    records = report["setting_records"]["treatment"]
    assert records["concrete_record_inconsistencies"] == {name: 1}
    assert not records["ok"]
    assert ce.report_exit_code(report) == ce.EXIT_INTEGRITY
    assert report["funnel"]["pair_details"]["records_inconsistent"] == {name: 1}


def test_a_spent_budget_leaves_an_artifact_and_a_stop(tmp_path):
    spent = _concrete(False, [], reasons=["concrete_replay_budget_exhausted"])
    report = _inconsistent(
        tmp_path, lane=_lane(spent, conditional_lane="not_constructed"),
        producer=_producer("run", artifact=spent["artifact_digest"], stop="budget_exhausted"),
    )

    assert report["setting_records"]["treatment"]["ok"]
    assert ce.report_exit_code(report) == ce.EXIT_OK


def test_an_evidence_column_must_be_named_by_an_issued_record(tmp_path):
    reliance = _reliance()
    stray = dict(_evidence(reliance).to_json())
    # the column exists but the lane's record does not name it
    report = _inconsistent(tmp_path, lane=_lane(_RECORD), producer=_producer("run", artifact=_RECORD["artifact_digest"]),
                           column=stray)
    assert report["setting_records"]["treatment"]["concrete_record_inconsistencies"] == {
        "evidence_column_without_issued_record": 1}
    assert report["integrity"]["treatment"]["failures"]["evidence_column_without_conditional"] == 1
    assert ce.report_exit_code(report) == ce.EXIT_INTEGRITY


def test_an_issued_record_without_its_column_fails_the_report(tmp_path):
    confirmed = _concrete(True, [_replay("CONFIRMED", "INT")])
    report = _inconsistent(tmp_path, lane=_lane(confirmed, conditional_lane="issued"),
                           producer=_producer("run", artifact=confirmed["artifact_digest"]),
                           column=None, conditional="NOT_EQ", rows=[_row(SAT)])

    records = report["setting_records"]["treatment"]
    assert records["concrete_record_inconsistencies"] == {"issued_record_without_evidence_column": 1}
    assert report["integrity"]["treatment"]["failures"]["concrete_premises_without_evidence_column"] == 1
    assert ce.report_exit_code(report) == ce.EXIT_INTEGRITY


def test_a_tree_before_the_producer_still_needs_the_lanes_record(tmp_path):
    off = TreeBuilder(tmp_path / "off", "none", "0")
    on = TreeBuilder(tmp_path / "on", "witness_replay", "60")
    _populate(off)
    _populate(on)
    off.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane())
    # before #336 the stage ran inside the lane: a lane that ran without the record is broken
    on.pair(NEQ_SAMPLE, "z", "N_B1", "O_B1", outcome="UNKNOWN", lane=_lane(conditional_lane="not_constructed"))
    report = ce.build_report(off.close(), on.close())

    assert report["setting_records"]["treatment"]["concrete_record_inconsistencies"] == {
        "lane_without_concrete_record": 1}
    assert ce.report_exit_code(report) == ce.EXIT_INTEGRITY
