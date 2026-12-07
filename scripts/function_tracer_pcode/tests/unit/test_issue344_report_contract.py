"""Issue #344 (E5 PR-A): the evaluation report's NOT_EQ contract section (report schema v5).

The tree's run manifest **declares** the contract version its code writes; the
section's state follows that declaration and the pairs, never whether some
pair happens to carry a column:

* no declaration and no column -- ``PRE_CONTRACT`` (a run before #344, ok);
* declared, no NOT_EQ -- ``NO_NOT_EQ`` (ok);
* declared, every NOT_EQ with a valid column that joins the pair -- ``COMPLETE`` (ok);
* declared, every / some NOT_EQ without a column -- ``ALL_MISSING`` / ``PARTIAL_MISSING``;
* a column the strict reader refuses -- ``MALFORMED``;
* a valid column that does not join the pair's own objects -- ``INCONSISTENT``;
* columns without a declaration -- ``UNDECLARED_COLUMNS``; an unknown declaration -- ``UNKNOWN_VERSION``.

The joins read objects other than the record (receipts, scopes, decisive
receipts, counterexample replays, the evidence column, the registry): each test
below tampers one of them on an otherwise valid, resealed record and expects the
report to find it (positive controls).
"""

from __future__ import annotations

import copy
from types import SimpleNamespace

from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
    NOT_EQ_CONTRACT_VERSION,
    ConditionBasis,
    ContractLane,
    build_column,
    build_record,
    concrete_inputs,
    smt_inputs,
)
from scripts.function_tracer_pcode.reporting import concrete_evaluation as ce
from scripts.function_tracer_pcode.reporting.runner_concrete_policy import KEY_RESULT_CONTRACT_NOT_EQ
from scripts.function_tracer_pcode.tests.unit.test_issue344_not_eq_contract import MANIFEST, _evidence

REASON = "recurrence_proposal_validation_unproven"


def _registry_digest():
    return ce.production_guard_registry().digest


# ------------------------------------------------------------------ a main SMT NOT_EQ


def _smt_pair(key=("s", "f", "1", "1"), *, eq_scope=False, binding_change=None, refs_change=None):
    decision = {"result_occurrence_id": "occ", "receipt_digest": "D" * 64, "lifecycle_projection_digest": "L" * 64}
    evidence = [{"side": "DISEQUIVALENCE", "unblocked": True, "proof_kind": "SAFE_COUNTEREXAMPLE", "evidence_id": "E" * 64}]
    if eq_scope:
        evidence.append({"side": "EQUIVALENCE", "unblocked": False, "proof_kind": "EQ_CLOSURE", "evidence_id": "Z" * 64})
    refs = {
        "decision_receipt": decision,
        "conditional_receipt": None,
        "main_scope": {"evidence": evidence, "causes": [], "guard_registry_digest": _registry_digest(),
                       "lifecycle_projection_digest": "L" * 64},
        "decisive_receipts": [{"receipt_digest": "E" * 64, "proof_artifact_digest": "A" * 64,
                               "proof_kind": "SAFE_COUNTEREXAMPLE"}],
        "counterexample_replays": [("F" * 64, "M" * 64)],
        "pcode_premise": {},
    }
    refs.update(refs_change or {})
    m2 = {
        "version": "smt-ub-constraint-binding-v1", "state": "BOUND", "formula_digest": "F" * 64,
        "path": "PAIRWISE_QUERY", "constraint_set_digest": "c" * 64, "builder_version": "ub-constraint-builder-v1",
        "requested": [], "kinds": {}, "kind_counts": {}, "rows": {}, "detail": "",
    }
    inputs = smt_inputs(
        proof_kind="SAFE_COUNTEREXAMPLE", proof_artifact_digest="A" * 64,
        safety_basis=ConditionBasis.SAT_SAFETY_RESOLVED, m2=m2, residual_assumptions=(), eq_side_present=False,
        identity_binding=None,
    )
    inputs.pop("identity_binding")  # a record of a tree before Issue #348 PR-B (test_issue348_contract_identity)
    binding = {
        "result_occurrence_id": "occ", "decision_receipt_digest": "D" * 64, "conditional_receipt_digest": None,
        "evidence_receipt_digest": "E" * 64, "proof_artifact_digest": "A" * 64, "formula_digest": "F" * 64,
        "model_digest": "M" * 64, "evidence_record_digest": None,
    }
    binding.update(binding_change or {})
    record = build_record(lane=ContractLane.UNCONDITIONAL, inputs=inputs, binding=binding, manifest=MANIFEST)
    column = build_column(result_occurrence_id="occ", manifest=MANIFEST, records=[record]).to_json()
    return _facts(key, main="NOT_EQ", column=column, refs=refs)


# ------------------------------------------------------------------ a conditional concrete NOT_EQ


def _concrete_pair(key=("s", "f", "2", "2"), *, sparing=None, refs_change=None, scope_change=None, evidence=None):
    evidence = evidence or _evidence()
    scope = {
        "evidence": [{"side": "DISEQUIVALENCE", "unblocked": True,
                      "proof_kind": "CONDITIONAL_CONCRETE_COUNTEREXAMPLE", "evidence_id": "K" * 64}],
        "causes": [{"cause_id": "c1", "bases": ["DISJOINT"], "guards_declared": True},
                   {"cause_id": "c2", "bases": ["EFFECT_NOT_APPLICABLE"], "guards_declared": False}],
        "bound_to_receipt": True, "lifecycle_projection_digest": "N" * 64,
        "guard_registry_digest": _registry_digest(),
    }
    scope.update(scope_change or {})
    languages = [side["language_id"] for side in evidence["core"]["sides"]]
    refs = {
        "decision_receipt": {"result_occurrence_id": "occ", "receipt_digest": "D" * 64,
                             "lifecycle_projection_digest": "L" * 64},
        "conditional_receipt": {"receipt_digest": "Q" * 64, "conditional_outcome": "NOT_EQ",
                                "unconditional_receipt_digest": "D" * 64, "lifecycle_projection_digest": "N" * 64},
        "main_scope": {"evidence": [], "causes": [], "guard_registry_digest": _registry_digest(),
                       "lifecycle_projection_digest": "L" * 64},
        "decisive_receipts": [],
        "counterexample_replays": [],
        "pcode_premise": {"languages": languages, "compiler_specs": ["default"] * len(languages)},
    }
    refs.update(refs_change or {})
    inputs = concrete_inputs(
        proof_kind="CONDITIONAL_CONCRETE_COUNTEREXAMPLE", evidence_payload=evidence,
        sparing_declarations=[(REASON, ["CONDITIONAL"])] if sparing is None else sparing,
        eq_side_present=False, identity_binding=None,
    )
    inputs.pop("identity_binding")  # a record of a tree before Issue #348 PR-B
    binding = {
        "result_occurrence_id": "occ", "decision_receipt_digest": "D" * 64, "conditional_receipt_digest": "Q" * 64,
        "evidence_receipt_digest": "K" * 64, "proof_artifact_digest": None, "formula_digest": None,
        "model_digest": None, "evidence_record_digest": evidence["record_digest"],
    }
    record = build_record(lane=ContractLane.CONDITIONAL, inputs=inputs, binding=binding, manifest=MANIFEST)
    column = build_column(result_occurrence_id="occ", manifest=MANIFEST, records=[record]).to_json()
    facts = _facts(key, conditional="NOT_EQ", column=column, refs=refs, evidence=evidence)
    facts.scope_record = scope
    facts.active_rows = (("o", "c1", REASON, "BLOCKS"), ("o", "c2", "return_width_provenance_unavailable", "BLOCKS"))
    return facts


def _facts(key, *, main="UNKNOWN", conditional=None, column=None, refs=None, evidence=None, state=None):
    return ce.PairFacts(
        key=key, label="Neq", neq_core=True, outcome=main, conditional=conditional,
        left_sha256=None, right_sha256=None, payload_read=True, payload_final_outcome=main,
        payload_conditional=conditional, result_occurrence_id="occ", concrete_evidence_column=evidence,
        not_eq_contract=column, not_eq_contract_state=state or ({"state": "attached"} if column else None),
        decision_receipt_digest="D" * 64, contract_refs=refs,
    )


def _tree(*facts, declared=NOT_EQ_CONTRACT_VERSION):
    manifest = {} if declared is None else {KEY_RESULT_CONTRACT_NOT_EQ: declared}
    return SimpleNamespace(facts={f.key: f for f in facts}, manifests={None: manifest})


def _section(*facts, declared=NOT_EQ_CONTRACT_VERSION):
    return ce.not_eq_contract(_tree(*facts, declared=declared))


# ------------------------------------------------------------------ the states


def test_a_complete_tree_joins_every_record_to_its_pair():
    section = _section(_smt_pair(), _concrete_pair(), _facts(("s", "f", "3", "3")))
    assert section["state"] == ce.CONTRACT_COMPLETE and section["ok"], section["problems"]
    assert section["records_by_lane_family"] == {
        "CONDITIONAL/CONCRETE_COUNTEREXAMPLE": 1, "UNCONDITIONAL/SMT_COUNTEREXAMPLE": 1,
    }
    assert section["m2_binding"] == {"UNCONDITIONAL/PAIRWISE_QUERY/BOUND/-": 1}
    assert section["counts"] == {"complete": 2, "not_eq": 2}


def test_a_tree_before_the_contract_is_pre_contract_and_one_with_columns_is_not():
    plain = _facts(("s", "f", "1", "1"), main="NOT_EQ")
    section = _section(plain, declared=None)
    assert section["state"] == ce.CONTRACT_PRE_CONTRACT and section["ok"]
    undeclared = _section(_smt_pair(), declared=None)
    assert undeclared["state"] == ce.CONTRACT_UNDECLARED and not undeclared["ok"]


def test_a_declared_tree_without_not_eq_is_ok():
    section = _section(_facts(("s", "f", "1", "1")), _facts(("s", "f", "2", "2"), main="EQ"))
    assert section["state"] == ce.CONTRACT_NO_NOT_EQ and section["ok"]


def test_every_column_missing_in_a_declared_tree_is_all_missing():
    """The case a column-presence rule would read as a tree before #344."""

    section = _section(_facts(("s", "f", "1", "1"), main="NOT_EQ"), _facts(("s", "f", "2", "2"), conditional="NOT_EQ"))
    assert section["state"] == ce.CONTRACT_ALL_MISSING and not section["ok"]
    assert section["problems"] == {"not_eq_without_contract": 2}


def test_some_column_missing_is_partial_missing():
    section = _section(_smt_pair(), _facts(("s", "f", "2", "2"), main="NOT_EQ", state={"state": "failed"}))
    assert section["state"] == ce.CONTRACT_PARTIAL_MISSING and not section["ok"]
    assert section["builder_states"] == {"attached": 1, "failed": 1}


def test_a_column_the_reader_refuses_is_malformed():
    pair = _smt_pair()
    pair.not_eq_contract = copy.deepcopy(pair.not_eq_contract)
    pair.not_eq_contract["records"][0]["inputs"]["eq_side_present"] = True  # digest no longer matches
    section = _section(pair)
    assert section["state"] == ce.CONTRACT_MALFORMED and section["problems"] == {"contract_invalid": 1}


def test_an_unknown_declaration_or_disagreeing_halves_are_refused():
    section = _section(_smt_pair(), declared="not-eq-contract-v0")
    assert section["state"] == ce.CONTRACT_UNKNOWN_VERSION and not section["ok"]
    tree = _tree(_smt_pair())
    tree.manifests = {"eq": {KEY_RESULT_CONTRACT_NOT_EQ: NOT_EQ_CONTRACT_VERSION}, "neq": {}}
    assert ce.not_eq_contract(tree)["problems"].get("declaration_differs_between_halves") == 1


def test_a_column_on_a_pair_without_not_eq_is_counted():
    pair = _smt_pair()
    pair.payload_final_outcome = "UNKNOWN"
    assert _section(pair)["problems"] == {"contract_without_not_eq": 1}


# ------------------------------------------------------------------ joins (positive controls)


def _join(facts):
    section = _section(facts)
    assert section["state"] == ce.CONTRACT_INCONSISTENT and not section["ok"], section
    return set(section["problems"])


def test_joins_of_a_main_smt_record_read_the_pairs_own_objects():
    assert "join_decision_receipt" in _join(_smt_pair(binding_change={"decision_receipt_digest": "X" * 64}))
    assert "join_evidence_set" in _join(_smt_pair(binding_change={"evidence_receipt_digest": "X" * 64}))
    other_receipt = [{"receipt_digest": "E" * 64, "proof_artifact_digest": "Y" * 64}]
    assert "join_decisive_receipt" in _join(_smt_pair(refs_change={"decisive_receipts": other_receipt}))
    assert "join_counterexample_replay" in _join(_smt_pair(refs_change={"counterexample_replays": []}))
    # the record says no EQ-side evidence, the pair's scope holds one (recomputed, not read from the record)
    assert "join_eq_side" in _join(_smt_pair(eq_scope=True))
    stale = {"main_scope": {**_smt_pair().contract_refs["main_scope"], "guard_registry_digest": "0" * 64}}
    assert "join_registry_differs" in _join(_smt_pair(refs_change=stale))
    moved = {"main_scope": {**_smt_pair().contract_refs["main_scope"], "lifecycle_projection_digest": "X" * 64}}
    assert "join_scope_receipt" in _join(_smt_pair(refs_change=moved))
    other = {"decision_receipt": {**_smt_pair().contract_refs["decision_receipt"], "result_occurrence_id": "other"}}
    assert "join_occurrence" in _join(_smt_pair(refs_change=other))


def test_joins_of_a_conditional_concrete_record_recompute_its_declarations_and_evidence():
    # the record lists no sparing declaration; the scope and the registry say one spared it
    assert "join_concrete_inputs" in _join(_concrete_pair(sparing=[]))
    # the record claims the declaration is admitted for the main lane; the registry says not
    assert "join_concrete_inputs" in _join(_concrete_pair(sparing=[(REASON, ["CONDITIONAL", "UNCONDITIONAL"])]))
    other_evidence = _evidence(level="V0")
    pair = _concrete_pair()
    pair.concrete_evidence_column = other_evidence
    assert _join(pair) & {"join_evidence_record", "join_concrete_inputs"}
    receipt = {**_concrete_pair().contract_refs["conditional_receipt"], "unconditional_receipt_digest": "X" * 64}
    assert "join_conditional_receipt_unconditional" in _join(_concrete_pair(refs_change={"conditional_receipt": receipt}))
    receipt = {**_concrete_pair().contract_refs["conditional_receipt"], "receipt_digest": "X" * 64}
    assert "join_conditional_receipt" in _join(_concrete_pair(refs_change={"conditional_receipt": receipt}))
    assert "join_scope_unbound" in _join(_concrete_pair(scope_change={"bound_to_receipt": False}))
    premise = {"languages": ["MIPS:BE:64:default", "MIPS:BE:64:default"], "compiler_specs": ["default", "default"]}
    assert "join_pcode_premise" in _join(_concrete_pair(refs_change={"pcode_premise": premise}))


def test_a_section_that_is_not_ok_is_an_integrity_failure():
    ok = {"ok": True}
    report = {
        "conditions": {"comparable": True},
        "setting_records": {"baseline": ok, "treatment": ok},
        "integrity": {"baseline": ok, "treatment": ok},
        "blocked": {"reconstruction": {}},
        "not_eq_contract": {"baseline": ok, "treatment": {"ok": False}},
    }
    assert ce.report_exit_code(report) == ce.EXIT_INTEGRITY
    report["not_eq_contract"]["treatment"] = ok
    assert ce.report_exit_code(report) == 0
