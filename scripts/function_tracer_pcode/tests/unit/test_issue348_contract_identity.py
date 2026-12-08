# -*- coding: utf-8 -*-
"""Issue #348 (E6 PR-B): ``PREMISE_MANIFEST_IN_IDENTITY`` from the result's own binding.

Three responsibilities, each with its own check:

* **generation** (the pair child) -- every NOT_EQ contract record carries the binding
  fact of the result's binding column (``execution_binding.identity_binding_fact``);
  the condition is assessed from it (``not_eq_contract.assess_conditions``):
  ESTABLISHED only for a fact of this protocol, BOUND, with a matched running Ghidra
  and the column's own premise manifest.  A record written before PR-B (no fact)
  re-assesses to the UNCHECKED it was written with.
* **signing** (the classifier) -- every record's fact must be the result's column's
  (``verify_contract_identity_bindings``), which is already joined to the target
  being signed.  A CLI value or the record alone never establishes the condition.
* **adoption** (the report) -- each fact is joined again to objects other than the
  record: the binding column, the signed target, the config (binding, contract and
  manifest digests) and the signed result; which trees must carry it is the run
  manifest's declaration (``result_contract_identity_binding``).
"""

from __future__ import annotations

import copy

import pytest

from scripts.function_tracer_pcode.authority.decision import decision_contract as dc
from scripts.function_tracer_pcode.authority.decision import execution_binding as eb
from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
    ContractLane,
    assess_conditions,
    build_column,
    build_record,
)
from scripts.function_tracer_pcode.reporting import concrete_evaluation as ce
from scripts.function_tracer_pcode.reporting import runner_concrete_policy as rcp
from scripts.function_tracer_pcode.tests.unit.test_issue344_not_eq_contract import MANIFEST, _smt, _states
from scripts.function_tracer_pcode.tests.unit.test_issue348_identity_v7 import _binding, _record

P13 = "PREMISE_MANIFEST_IN_IDENTITY"


def _fact(**changes):
    fact = eb.identity_binding_fact(_record())
    fact.update(changes)
    return fact


def _p13(fact):
    return _states(assess_conditions(_smt(identity_binding=fact), manifest=MANIFEST))[P13]


# --------------------------------------------------------------------------
# generation: the fact and the assessment


def test_the_fact_is_read_from_the_binding_column_never_given():
    record = _record()
    fact = eb.identity_binding_fact(record)
    assert set(fact) == eb.IDENTITY_BINDING_FACT_KEYS
    assert fact["protocol"] == dc.IDENTITY_BINDING_PROTOCOL == "contract-binding-v2"
    assert fact["binding_digest"] == record["binding_digest"]
    assert fact["premise_manifest_digest"] == record["binding"]["premise_manifest_digest"] == MANIFEST["digest"]
    tampered = copy.deepcopy(record)
    tampered["binding"]["premise_manifest_digest"] = "0" * 64  # the column's digest no longer recomputes
    with pytest.raises(eb.BindingRefused):
        eb.identity_binding_fact(tampered)


def test_the_identity_condition_is_established_only_by_a_consistent_bound_fact():
    assert _p13(_fact()) == ("ESTABLISHED", "MANIFEST_BOUND_IN_IDENTITY")
    assert _p13(None) == ("UNCHECKED", "NO_EXECUTION_BINDING")
    unestablished = {
        "EXECUTION_BINDING_NOT_BOUND": eb.identity_binding_fact(_record(state=eb.STATE_NOT_SUPPLIED)),
        "GHIDRA_RUNTIME_NOT_MATCHED": eb.identity_binding_fact(_record(runtime="NOT_CHECKED")),
        "MANIFEST_NOT_THE_BOUND_ONE": eb.identity_binding_fact(_record(_binding(version="12.0.2"))),
    }
    for basis, fact in unestablished.items():
        assert _p13(fact) == ("UNESTABLISHED", basis), basis
    # a fact of a protocol this code has no rule for is refused, never re-interpreted
    for broken in (_fact(state="MISMATCH"), _fact(binding_digest="x"), {"protocol": "contract-binding-v2"},
                   _fact(protocol="pair-binding-v1"), _fact(protocol="contract-binding-v9")):
        with pytest.raises(ValueError):  # the shape at input, the protocol at assessment
            assess_conditions(_smt(identity_binding=broken), manifest=MANIFEST)
    # a record written before PR-B re-assesses to what it was written with
    legacy = {key: value for key, value in _smt().items() if key != "identity_binding"}
    assert _states(assess_conditions(legacy, manifest=MANIFEST))[P13] == ("UNCHECKED", "E6_IDENTITY_NOT_IMPLEMENTED")


def test_the_protocol_is_a_contract_component():
    """A new protocol changes the descriptor, hence the binding and the pair target:
    a PR-A tree's results are never reused as PR-B's (S17)."""
    contract = dc.build_decision_contract(ghidra_version="12.0.1")
    assert contract.component("identity_binding_protocol") == "contract-binding-v2"
    assert rcp.result_contract_fields()[rcp.KEY_RESULT_CONTRACT_IDENTITY_BINDING] == "contract-binding-v2"


# --------------------------------------------------------------------------
# signing: the classifier's check


def _column(fact, *, record_change=None):
    inputs = _smt(identity_binding=fact)
    if record_change is not None:
        record_change(inputs)
    binding = {
        "result_occurrence_id": "occ", "decision_receipt_digest": "d" * 64, "conditional_receipt_digest": None,
        "evidence_receipt_digest": "e" * 64, "proof_artifact_digest": "a" * 64, "formula_digest": "f" * 64,
        "model_digest": "m" * 64, "evidence_record_digest": None,
    }
    record = build_record(lane=ContractLane.UNCONDITIONAL, inputs=inputs, binding=binding, manifest=MANIFEST)
    return build_column(result_occurrence_id="occ", manifest=MANIFEST, records=[record]).to_json()


def test_the_classifier_signs_only_records_whose_fact_is_the_results_column():
    column_record = _record()
    fact = eb.identity_binding_fact(column_record)
    eb.verify_contract_identity_bindings({"concrete_execution_binding": column_record})  # no NOT_EQ
    eb.verify_contract_identity_bindings(
        {"concrete_execution_binding": column_record, "not_eq_contract": _column(fact)},
    )
    refusals = [
        _column(None),                                            # the checker was given no binding
        _column(eb.identity_binding_fact(_record(_binding(promotion="on")))),  # another binding
        _column(fact, record_change=lambda inputs: inputs.pop("identity_binding")),  # no fact at all
    ]
    for column in refusals:
        with pytest.raises(eb.BindingRefused):
            eb.verify_contract_identity_bindings({"concrete_execution_binding": column_record, "not_eq_contract": column})
    with pytest.raises(eb.BindingRefused):  # a result without its column cannot carry facts
        eb.verify_contract_identity_bindings({"not_eq_contract": _column(fact)})


# --------------------------------------------------------------------------
# adoption: the report joins each fact to objects other than the record


def _manifest_row(record=None):
    record = record or _record()
    return {
        rcp.KEY_PREMISE_MANIFEST_DIGEST: record["binding"]["premise_manifest_digest"],
        rcp.KEY_DECISION_CONTRACT_DIGEST: record["binding"]["decision_contract_digest"],
    }


def _join(*, facts=None, column=None, declared="contract-binding-v2", expected=None, run_manifest=None):
    column_record = _record()
    defaults = dict(
        key=("s", "f", "B1", "B2"), label="NEQ", neq_core=True, outcome="NOT_EQ", conditional=None,
        left_sha256=None, right_sha256=None, payload_read=True, payload_final_outcome="NOT_EQ",
        binding=column_record, payload_signed=True, finalization="resolved",
        target_binding=column_record["binding_digest"],
    )
    defaults.update(facts or {})
    pair = ce.PairFacts(**defaults)
    return ce.identity_binding_join(
        pair,
        column if column is not None else _column(eb.identity_binding_fact(column_record)),
        declared=declared,
        expected=expected or ce.ExpectedBinding(True, column_record["binding_digest"]),
        run_manifest=run_manifest if run_manifest is not None else _manifest_row(column_record),
    )


def test_the_report_joins_a_declared_trees_facts_to_every_source():
    assert _join() == (ce.IDENTITY_VERIFIED, [])
    other = _record(_binding(promotion="on"))
    cases = {
        "identity_binding_result_not_signed": dict(facts={"payload_signed": False}),
        "identity_binding_column_unreadable": dict(facts={"binding": {"schema": "x"}}),
        "identity_binding_not_the_result_column": dict(facts={"binding": other}),
        "identity_binding_not_the_signed_target": dict(facts={"target_binding": "f" * 64}),
        "identity_binding_not_the_config": dict(expected=ce.ExpectedBinding(True, "f" * 64)),
        "identity_binding_manifest_not_the_config": dict(run_manifest={
            **_manifest_row(), rcp.KEY_PREMISE_MANIFEST_DIGEST: "0" * 64}),
        "identity_binding_contract_not_the_config": dict(run_manifest={
            **_manifest_row(), rcp.KEY_DECISION_CONTRACT_DIGEST: "0" * 64}),
    }
    for problem, change in cases.items():
        verdict, problems = _join(**change)
        assert verdict == ce.IDENTITY_MISMATCH and problem in problems, (problem, problems)
    # a v7 tree whose config cannot be read is never "joined"
    assert _join(expected=ce.ExpectedBinding(True, None))[0] == ce.IDENTITY_MISMATCH


def test_the_declaration_decides_which_trees_carry_the_fact():
    fact = eb.identity_binding_fact(_record())
    legacy = _column(fact, record_change=lambda inputs: inputs.pop("identity_binding"))
    # a tree before PR-B: no declaration, no fact
    assert _join(column=legacy, declared=None) == (ce.IDENTITY_PRE_BINDING, [])
    # a fact in a tree that declares none, a declared tree without facts, an unknown protocol
    assert _join(declared=None) == (ce.IDENTITY_MISMATCH, ["identity_binding_without_declaration"])
    assert _join(column=legacy) == (ce.IDENTITY_MISMATCH, ["record_without_identity_binding"])
    assert _join(declared="contract-binding-v9") == (ce.IDENTITY_MISMATCH, ["identity_binding_protocol_unknown"])


# --------------------------------------------------------------------------
# compatibility: re-assessment of old records vs reuse


def test_a_later_protocol_never_reinterprets_a_record_of_an_earlier_one(monkeypatch):
    """Simulate the next protocol: a new constant and a new rule (the table is append-only).
    A v2 record still re-assesses to what it was written with and a v2 tree still joins;
    reuse is kept apart by the descriptor (the protocol is one of its components)."""
    from scripts.function_tracer_pcode.authority.decision import not_eq_contract as nec
    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import validate_column

    record_v2 = _record()
    fact_v2 = eb.identity_binding_fact(record_v2)
    column_v2 = _column(fact_v2)
    tree_v2 = dict(
        column=column_v2,
        facts={"binding": record_v2, "target_binding": record_v2["binding_digest"]},
        expected=ce.ExpectedBinding(True, record_v2["binding_digest"]),
        run_manifest=_manifest_row(record_v2),
    )
    contract_v2 = dc.build_decision_contract(ghidra_version="12.0.1")
    assert dc.IDENTITY_BINDING_PROTOCOL in nec.IDENTITY_ASSESSMENT_RULES
    monkeypatch.setattr(dc, "IDENTITY_BINDING_PROTOCOL", "contract-binding-v3")
    monkeypatch.setitem(
        nec.IDENTITY_ASSESSMENT_RULES, "contract-binding-v3", lambda fact, digest: ("UNESTABLISHED", "EXECUTION_BINDING_NOT_BOUND"),
    )
    validate_column(column_v2)  # the conditions still follow the v2 record's inputs
    assert _p13(fact_v2) == ("ESTABLISHED", "MANIFEST_BOUND_IN_IDENTITY")
    assert _join(declared="contract-binding-v2", **tree_v2) == (ce.IDENTITY_VERIFIED, [])
    # a fact naming another protocol than its tree declares is a mismatch
    assert "identity_binding_protocol_not_the_declared" in _join(declared="contract-binding-v3", **tree_v2)[1]
    # ... while the descriptor (hence the binding and the target) differs: never reused
    assert dc.build_decision_contract(ghidra_version="12.0.1").digest != contract_v2.digest


def test_the_v2_rule_is_frozen():
    """The rule of ``contract-binding-v2`` is pinned here; changing it fails this test
    (a change of rule is a new protocol, never an edit)."""
    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import IDENTITY_ASSESSMENT_RULES

    rule = IDENTITY_ASSESSMENT_RULES["contract-binding-v2"]
    base = {"state": "BOUND", "ghidra_runtime_check": "MATCH", "premise_manifest_digest": "m" * 64}
    assert rule(base, "m" * 64) == ("ESTABLISHED", "MANIFEST_BOUND_IN_IDENTITY")
    assert rule({**base, "state": "NOT_SUPPLIED"}, "m" * 64) == ("UNESTABLISHED", "EXECUTION_BINDING_NOT_BOUND")
    assert rule({**base, "ghidra_runtime_check": "NOT_CHECKED"}, "m" * 64) == ("UNESTABLISHED", "GHIDRA_RUNTIME_NOT_MATCHED")
    assert rule(base, "n" * 64) == ("UNESTABLISHED", "MANIFEST_NOT_THE_BOUND_ONE")


def test_a_result_without_a_contract_column_has_nothing_to_join_at_signing():
    """The classifier checks the facts of the records a result carries.  A result without
    the column is either no NOT_EQ, or a NOT_EQ whose record could not be built: E5 keeps
    that NOT_EQ (a record is never a decision input) and the report counts it
    (``not_eq_without_contract``), except a promoted concrete NOT_EQ, which E5 turns
    into a durable ERROR (``PROMOTED_CONCRETE_CONTRACT_UNATTACHED``)."""
    from scripts.function_tracer_pcode.authority.lifecycle.production_boundary import PROMOTED_CONTRACT_UNATTACHED

    eb.verify_contract_identity_bindings({"concrete_execution_binding": _record(), "final_outcome": "NOT_EQ"})
    assert PROMOTED_CONTRACT_UNATTACHED == "PROMOTED_CONCRETE_CONTRACT_UNATTACHED"
