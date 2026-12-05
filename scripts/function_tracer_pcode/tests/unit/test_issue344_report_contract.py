"""Issue #344 (E5 PR-A): the evaluation report's NOT_EQ contract section (report schema v5).

* a tree with no contract at all (before #344) is ``aware: false`` and checked for nothing;
* in an aware tree every NOT_EQ (main or conditional) carries a valid column and
  no other pair does; a concrete record agrees with its E3 evidence column;
* a section that is not ok makes the report exit with the integrity code.
"""

from __future__ import annotations

from types import SimpleNamespace

from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
    ConditionBasis,
    ContractLane,
    build_column,
    build_record,
    concrete_inputs,
    smt_inputs,
)
from scripts.function_tracer_pcode.reporting.concrete_evaluation import (
    EXIT_INTEGRITY,
    PairFacts,
    not_eq_contract,
    report_exit_code,
)
from scripts.function_tracer_pcode.tests.unit.test_issue344_not_eq_contract import MANIFEST, _evidence


def _facts(key, *, main="UNKNOWN", conditional=None, column=None, evidence=None, state=None):
    return PairFacts(
        key=key, label="Neq", neq_core=True, outcome=main, conditional=conditional,
        left_sha256=None, right_sha256=None, payload_read=True, payload_final_outcome=main,
        payload_conditional=conditional, result_occurrence_id="occ", concrete_evidence_column=evidence,
        not_eq_contract=column, not_eq_contract_state=state, decision_receipt_digest="D" * 64,
    )


def _smt_column(lane=ContractLane.UNCONDITIONAL):
    record = build_record(
        lane=lane,
        inputs=smt_inputs(
            proof_kind="SAFE_COUNTEREXAMPLE", proof_artifact_digest="a" * 64,
            safety_basis=ConditionBasis.SAT_SAFETY_RESOLVED, m2=None, residual_assumptions=(), eq_side_present=False,
        ),
        binding={"result_occurrence_id": "occ", "decision_receipt_digest": "D" * 64},
        manifest_digest=MANIFEST["digest"],
    )
    return build_column(result_occurrence_id="occ", manifest=MANIFEST, records=[record]).to_json()


def _concrete_column(evidence):
    record = build_record(
        lane=ContractLane.CONDITIONAL,
        inputs=concrete_inputs(
            proof_kind="CONDITIONAL_CONCRETE_COUNTEREXAMPLE", evidence_payload=evidence,
            sparing_declarations=[], eq_side_present=False,
        ),
        binding={"result_occurrence_id": "occ", "decision_receipt_digest": "D" * 64,
                 "evidence_record_digest": evidence["record_digest"]},
        manifest_digest=MANIFEST["digest"],
    )
    return build_column(result_occurrence_id="occ", manifest=MANIFEST, records=[record]).to_json()


def _tree(*facts):
    return SimpleNamespace(facts={f.key: f for f in facts})


def test_a_tree_before_the_contract_is_not_checked():
    section = not_eq_contract(_tree(_facts(("s", "f", "l", "r"), main="NOT_EQ")))
    assert section["aware"] is False and section["ok"] is True


def test_an_aware_tree_requires_one_valid_column_per_not_eq():
    evidence = _evidence()
    good = not_eq_contract(_tree(
        _facts(("s", "f", "1", "1"), main="NOT_EQ", column=_smt_column(), state={"state": "attached", "bytes": 10}),
        _facts(("s", "f", "2", "2"), conditional="NOT_EQ", column=_concrete_column(evidence), evidence=evidence),
        _facts(("s", "f", "3", "3")),
    ))
    assert good["aware"] and good["ok"], good["problems"]
    assert good["records_by_lane_family"] == {
        "CONDITIONAL/CONCRETE_COUNTEREXAMPLE": 1, "UNCONDITIONAL/SMT_COUNTEREXAMPLE": 1,
    }
    assert good["validity_levels"] == {"CONCRETE_COUNTEREXAMPLE/V1": 1, "SMT_COUNTEREXAMPLE/V0": 1}
    bad = not_eq_contract(_tree(
        _facts(("s", "f", "1", "1"), main="NOT_EQ", column=_smt_column(), state={"state": "attached"}),
        _facts(("s", "f", "2", "2"), main="NOT_EQ", state={"state": "failed"}),
        _facts(("s", "f", "3", "3"), column=_smt_column()),
        _facts(("s", "f", "4", "4"), conditional="NOT_EQ", column=_smt_column()),
        _facts(("s", "f", "5", "5"), conditional="NOT_EQ", column=_concrete_column(evidence), evidence=_evidence(level="V0")),
    ))
    assert bad["problems"] == {
        "concrete_inputs_vs_evidence": 1,
        "contract_lane": 1,
        "contract_without_not_eq": 1,
        "not_eq_without_contract": 1,
    }
    assert bad["builder_states"] == {"attached": 1, "failed": 1}


def test_a_section_that_is_not_ok_is_an_integrity_failure():
    ok = {"ok": True}
    report = {
        "conditions": {"comparable": True},
        "setting_records": {"baseline": ok, "treatment": ok},
        "integrity": {"baseline": ok, "treatment": ok},
        "blocked": {"reconstruction": {}},
        "not_eq_contract": {"baseline": ok, "treatment": {"ok": False}},
    }
    assert report_exit_code(report) == EXIT_INTEGRITY
    report["not_eq_contract"]["treatment"] = ok
    assert report_exit_code(report) == 0
