# -*- coding: utf-8 -*-
"""Issue #336 (E3, stage 1): the concrete evidence record, its provenance, its
input-validity level and the issuance conditions of a conditional NOT_EQ.

The executors are stand-ins answering with given ``ExecutionResult`` s (as in
``test_concrete_counterexample_lane``); the subjects are built by the production
adapter (``checker.concrete_replay``) with an execution basis, so the evidence's
reliance is a known closure.  The proof, the record, the issuance check, the
receipts and the conditional decision are the production ones.
"""
import copy
import dataclasses
import json
from types import SimpleNamespace

import pytest

from scripts.function_tracer_pcode.authority.contracts import Outcome
from scripts.function_tracer_pcode.authority.decision import conditional_lane as lane_module
from scripts.function_tracer_pcode.authority.decision.conditional_lane import issue_conditional_decision
from scripts.function_tracer_pcode.authority.domains.concrete_evidence import (
    ConcreteIssuance,
    IssuanceCondition,
    check_concrete_issuance,
)
from scripts.function_tracer_pcode.checker import concrete_replay as adapter
from scripts.function_tracer_pcode.concrete.executor import (
    ExecutionResult,
    IntegerOverflow,
    OverflowDisposition,
    Termination,
)
from scripts.function_tracer_pcode.concrete.input_validity import (
    ValidityLevel,
    assess_input_validity,
    input_source_validity_payload,
)
from scripts.function_tracer_pcode.concrete.observation import ObservedRegister
from scripts.function_tracer_pcode.concrete.observation_claim import EvidenceStatus
from scripts.function_tracer_pcode.core.fact_reliance import (
    FactHandle,
    FactKind,
    FactProvenance,
    FactSide,
    FactSlot,
    FactTarget,
    RelianceBasis,
)
from scripts.function_tracer_pcode.proof.assumptions import CONCRETE_PREMISE_PAYLOAD_KEYS, AssumptionKind
from scripts.function_tracer_pcode.proof.concrete_counterexample import (
    CONCRETE_DETERMINISM_UNCHECKED,
    CONCRETE_NONDETERMINISTIC,
    ConcreteCounterexampleArtifact,
    ConcreteSubject,
    ExecutionBasisFacts,
    LazyObservationFacts,
    MonitorPermitFacts,
    ReturnObservationFacts,
    run_concrete_counterexample_proof,
    verify_concrete_record,
)
from scripts.function_tracer_pcode.proof.concrete_evidence import (
    CONCRETE_EVIDENCE_MAX_BYTES,
    ConcreteDisequivalenceEvidence,
    encoded_size,
    verify_evidence_record,
)
from scripts.function_tracer_pcode.smt.interface import SolverStatus
from scripts.function_tracer_pcode.tests.unit.test_concrete_counterexample_lane import (
    ARM,
    FACTS,
    SAT_REASON,
    WITNESS,
    Fixed,
    _analysis,
    _clean,
    _locate,
    _sat_pair,
)
from scripts.function_tracer_pcode.tests.unit.test_issue20_prb3_conditional_lane import (
    NO_OBSERVATION,
    _Solver,
    run_production_conditional_lane,
)

RESULT_ID = "occ-336"
RIGHT_FACTS = dict(FACTS, sha256="cd" * 32)


# --------------------------------------------------------------------- helpers

def _execution(facts, side):
    return adapter.program_fact_handles(facts, ARM, side, adapter.EXECUTION_FACTS_PRODUCER_SITE)


def _observation(side, execution, *, parity=None, demand_status=EvidenceStatus.CONSULTED):
    """Consulted caller demand that decides nothing (the callers read nothing) and,
    when given, an SMT_PARITY level: both are annotations only."""
    target = FactTarget(side, FactSlot.RETURN)
    demand = FactHandle(
        FactKind.RETURN_CALLER_DEMAND, target,
        provenance=FactProvenance.derived(producer_site="test", rule="test", upstream=tuple(execution.values())),
        value={"status": "SCANNED", "callers": []},
    )
    parity_handle = None
    if parity is not None:
        parity_handle = FactHandle(
            FactKind.RETURN_PAYLOAD_WIDTH, target,
            provenance=FactProvenance.derived(producer_site="test", rule="parity", upstream=tuple(execution.values())),
            value=parity,
        )
    return ReturnObservationFacts(
        demand, demand_status, parity_handle,
        EvidenceStatus.CONSULTED if parity_handle is not None else EvidenceStatus.NOT_CONSULTED,
    )


def _subjects(left, right, *, analyses=None, parity=None, permits=True):
    """Production-shaped subjects: execution basis, derived side facts, lazy
    observation evidence and permit facts."""
    analyses = analyses or (_analysis(), _analysis(0x2000))
    out = []
    for executor, analysis, facts, side, entry in (
        (left, analyses[0], FACTS, FactSide.LEFT, 0x1000), (right, analyses[1], RIGHT_FACTS, FactSide.RIGHT, 0x2000),
    ):
        execution = _execution(facts, side)
        out.append(ConcreteSubject(
            executor, ARM, entry, _locate, facts,
            adapter.concrete_side_facts(analysis, side, execution),
            LazyObservationFacts(lambda side=side, execution=execution: _observation(side, execution, parity=parity)),
            adapter.monitor_permit_facts(facts, ARM, side) if permits else None,
            ExecutionBasisFacts(execution),
        ))
    return tuple(out)


def _prove(left, right, *, occurrence=RESULT_ID, clock=None, **subject_kw):
    kw = {} if clock is None else {"clock": clock}
    return run_concrete_counterexample_proof(
        (WITNESS,), _subjects(left, right, **subject_kw), budget_seconds=30.0, step_limit=1000,
        result_occurrence_id=occurrence, **kw,
    )


def _decisive(**kw):
    artifact = _prove(Fixed(_clean(13)), Fixed(_clean(14)), **kw)
    assert artifact.decisive and artifact.validates()
    return artifact


def _with_core(artifact, mutate, *, occurrence=RESULT_ID):
    """A stand-in artifact whose record has a mutated core (digests rebuilt, so
    only the issuance conditions can refuse it)."""
    core = copy.deepcopy(dict(artifact.evidence.core))
    mutate(core)
    evidence = ConcreteDisequivalenceEvidence.create(
        core, reliance=artifact.evidence.reliance, result_occurrence_id=occurrence,
    )
    return SimpleNamespace(decisive=True, evidence=evidence)


def _failed(artifact, occurrence=RESULT_ID):
    return check_concrete_issuance(artifact, result_occurrence_id=occurrence).failed


# ----------------------------------------------------- AC 1: what is bound where

def test_the_core_binds_the_difference_and_the_diagnostics_stay_outside():
    ticks_a = iter(x * 0.5 for x in range(100))
    ticks_b = iter(x * 3.0 for x in range(100))
    first = _prove(Fixed(_clean(13)), Fixed(_clean(14)), clock=lambda: next(ticks_a))
    second = _prove(Fixed(_clean(13)), Fixed(_clean(14)), clock=lambda: next(ticks_b))
    # the same witness, binaries and facts: the same core and record, whatever the clock said
    assert first.evidence.core_digest == second.evidence.core_digest
    assert first.evidence.record_digest == second.evidence.record_digest
    assert first.artifact_digest == second.artifact_digest
    assert first.diagnostics["seconds"] != second.diagnostics["seconds"]
    assert first.replays[0]["seconds"] != second.replays[0]["seconds"]
    # the time limit handed to each run is not part of the evidence's requests
    for request in first.evidence.core["difference"]["requests"]:
        assert "time_limit_seconds" not in request
    # another pair occurrence: the same core, another record
    other = _prove(Fixed(_clean(13)), Fixed(_clean(14)), occurrence="occ-other")
    assert other.evidence.core_digest == first.evidence.core_digest
    assert other.evidence.record_digest != first.evidence.record_digest


def test_a_written_record_verifies_after_a_json_round_trip_and_only_bound_members_matter():
    record = json.loads(json.dumps(_decisive().to_json()))
    assert verify_concrete_record(record)
    # diagnostics (the replays tried) are free to vary
    changed = copy.deepcopy(record)
    changed["attempts"]["replays"][0]["seconds"] = 99.0
    changed["attempts"]["replays"][0]["requests"][0]["time_limit_seconds"] = 1.0
    assert verify_concrete_record(changed)
    # every bound member is checked
    for path in (("evidence", "core", "difference", "results", 0, "steps"),
                 ("evidence", "core", "input_validity", "level"),
                 ("evidence", "core", "reliance", "digest"),
                 ("evidence", "binding", "result_occurrence_id"),
                 ("artifact_payload", "plan")):
        tampered = copy.deepcopy(record)
        node = tampered
        for key in path[:-1]:
            node = node[key]
        node[path[-1]] = "x"
        assert not verify_concrete_record(tampered), path
    assert verify_evidence_record(record["evidence"])


@pytest.mark.wall_clock   # the production field table (Issue #239)
def test_an_issued_record_reaches_the_results_column_through_the_field_table():
    from scripts.function_tracer_pcode.authority.decision.production_cutover import (
        attach_canonical_decision,
        attach_conditional_decision,
    )
    from scripts.function_tracer_pcode.checker.result import EquivalenceResult

    projection, result = _sat_pair(SAT_REASON)
    diagnostics = _lane(result, projection, Fixed(_clean(13)), Fixed(_clean(14)))
    assert diagnostics["conditional_outcome"] == "NOT_EQ"
    real = EquivalenceResult(is_equivalent=None, function1_name="f", function2_name="f",
                             binary1_name="a", binary2_name="b", solver_results=None)
    attach_canonical_decision(real, result.decision_receipt)
    attach_conditional_decision(real, result.conditional_decision_receipt, result.conditional_obligation_scope)
    real.conditional_concrete_evidence = result.conditional_concrete_evidence   # the column the lane installed
    payload = json.loads(json.dumps(real.to_dict()))
    column = payload["conditional_concrete_evidence"]
    assert verify_evidence_record(column)
    assert column["binding"]["result_occurrence_id"] == payload["conditional_decision_receipt"]["result_occurrence_id"]
    assert verify_concrete_record(diagnostics["concrete_replay"], evidence=column)
    assert encoded_size(column) <= CONCRETE_EVIDENCE_MAX_BYTES
    # a record bound to another occurrence is refused at attachment
    with pytest.raises(ValueError):
        attach_conditional_decision(real, result.conditional_decision_receipt, None,
                                    concrete_evidence=_decisive(occurrence="occ-foreign").evidence)


# ---------------------------------------------------- AC 2-3: issuance conditions

def test_a_clean_decisive_record_meets_every_condition():
    issuance = check_concrete_issuance(_decisive(), result_occurrence_id=RESULT_ID)
    assert issuance.issuable and issuance.failed == () and issuance.level == "V1"


def _set(path, value):
    def mutate(core):
        node = core
        for key in path[:-1]:
            node = node[key]
        node[path[-1]] = value
    return mutate


@pytest.mark.parametrize("mutate, condition", [
    # 1. runs clean
    (_set(("difference", "results", 0, "termination"), "TIME_LIMIT"), IssuanceCondition.RUNS_CLEAN),
    (_set(("difference", "results", 1, "hazards"), [["SIGNED_OVERFLOW", "x"]]), IssuanceCondition.RUNS_CLEAN),
    (_set(("difference", "results", 0, "ub_rules_tracked"), False), IssuanceCondition.RUNS_CLEAN),
    (_set(("difference", "results", 0, "writable_image_reads"), [[4096, 4]]), IssuanceCondition.RUNS_CLEAN),
    (_set(("difference", "results", 1, "ub_monitor", "states", "SIGNED_OVERFLOW"), "SUSPECTED"),
     IssuanceCondition.RUNS_CLEAN),
    # 2. observation classified
    (_set(("observation", "sides", 0, "elements", 0, "state"), "UNKNOWN"), IssuanceCondition.OBSERVATION_CLASSIFIED),
    (_set(("observation", "conflict"), True), IssuanceCondition.OBSERVATION_CLASSIFIED),
    (lambda core: core.__setitem__("premises", [p for p in core["premises"]
                                               if p["kind"] != "CONCRETE_RETURN_OBSERVATION"]),
     IssuanceCondition.OBSERVATION_CLASSIFIED),
    # 3. input validity recorded
    (_set(("input_validity", "level"), "V2"), IssuanceCondition.INPUT_VALIDITY_RECORDED),
    (_set(("input_validity", "condition_a"), False), IssuanceCondition.INPUT_VALIDITY_RECORDED),
    (lambda core: core.__setitem__("premises", [p for p in core["premises"] if p["kind"] != "INPUT_SOURCE_VALIDITY"]),
     IssuanceCondition.INPUT_VALIDITY_RECORDED),
    # 4. premises registered
    (lambda core: core["premises"].append({"kind": "EXTERNAL_CALLEE_SPEC", "subject": "log", "payload": {}}),
     IssuanceCondition.PREMISES_REGISTERED),
    (lambda core: core["premises"][0]["payload"].__setitem__("note", "free text"),
     IssuanceCondition.PREMISES_REGISTERED),
    # 5. deterministic and bound
    (_set(("determinism", "matched"), False), IssuanceCondition.DETERMINISTIC_AND_BOUND),
    (_set(("sides", 1, "abi_conformance"), None), IssuanceCondition.DETERMINISTIC_AND_BOUND),
    (_set(("difference", "requests", 0, "observe_registers"), ["x9"]), IssuanceCondition.DETERMINISTIC_AND_BOUND),
    (_set(("difference", "results", 0, "detail"), "x" * CONCRETE_EVIDENCE_MAX_BYTES),
     IssuanceCondition.DETERMINISTIC_AND_BOUND),
])
def test_each_issuance_condition_refuses_its_own_violation(mutate, condition):
    assert condition in _failed(_with_core(_decisive(), mutate))


def test_a_record_of_another_occurrence_or_without_one_is_not_issued():
    artifact = _decisive()
    assert _failed(artifact, occurrence="occ-other") == (IssuanceCondition.DETERMINISTIC_AND_BOUND,)
    unbound = _decisive(occurrence=None)
    assert _failed(unbound) == (IssuanceCondition.DETERMINISTIC_AND_BOUND,)
    assert _failed(None) == (IssuanceCondition.NO_DECISIVE_RECORD,)
    refused = _prove(Fixed(_clean(13)), Fixed(_clean(13)))
    assert _failed(refused) == (IssuanceCondition.NO_DECISIVE_RECORD,)


def test_the_authority_refuses_a_non_issuable_concrete_artifact():
    projection, result = _sat_pair(SAT_REASON)
    with pytest.raises(ValueError, match="issuance"):
        issue_conditional_decision(unconditional_decision=result.decision_receipt, projection=projection,
                                   artifact=None, concrete_artifact=_decisive(occurrence="occ-other"))


def _lane(result, projection, left, right, **subject_kw):
    from scripts.function_tracer_pcode.core.deadline import DeadlinePolicy, deadline_scope

    from scripts.function_tracer_pcode.tests.unit._concrete_producer_harness import producer_then_lane

    with deadline_scope(DeadlinePolicy(600.0)):
        # Issue #336 stage 2: R before the decision, then the lane from R's record
        diagnostics, _record = producer_then_lane(
            result, projection,
            subjects_factory=lambda a1, a2, observation_inputs=None: _subjects(left, right, analyses=(a1, a2),
                                                                               **subject_kw),
            analyses=(_analysis(), _analysis(0x2000)), lane=run_production_conditional_lane,
            options=SimpleNamespace(budget_seconds=30.0, step_limit=1000),
            observation_policy=NO_OBSERVATION, solver_runner=_Solver(True),
        )
        return diagnostics


@pytest.mark.wall_clock
def test_a_confirmed_record_that_fails_a_condition_stays_a_diagnostic(monkeypatch):
    projection, result = _sat_pair(SAT_REASON)
    refused = ConcreteIssuance(False, (IssuanceCondition.RUNS_CLEAN,), "d", "V1")
    monkeypatch.setattr(lane_module, "check_concrete_issuance", lambda *a, **k: refused)
    diagnostics = _lane(result, projection, Fixed(_clean(13)), Fixed(_clean(14)))
    assert diagnostics["conditional_lane"] == "not_constructed"
    assert result.conditional_decision_receipt is None and result.conditional_outcome is None
    record = diagnostics["concrete_replay"]
    assert record["issuance"]["issuable"] is False and record["issuance"]["failed"] == ["RUNS_CLEAN"]
    assert record["evidence"]["schema"] == "concrete-disequivalence-evidence-v1"   # the record itself is kept
    assert getattr(result, "conditional_concrete_evidence", None) is None


# ----------------------------------------------------------- AC 2(e): determinism

def test_a_confirmed_request_is_re_run_and_a_different_result_refuses_it():
    left, right = Fixed(_clean(13)), Fixed(_clean(14), _clean(15))
    artifact = _prove(left, right)
    assert len(left.requests) == 2 and len(right.requests) == 2
    assert left.requests[0].entry_state == left.requests[1].entry_state
    assert not artifact.decisive and artifact.non_decisive_reasons == (CONCRETE_NONDETERMINISTIC,)
    assert artifact.evidence.core["determinism"]["matched"] is False   # recorded, not adopted
    assert artifact.confirmed is None and artifact.validates()


def test_no_time_left_for_the_re_run_leaves_the_difference_unadopted():
    now = [0.0]

    def clock():
        now[0] += 10.0
        return now[0]

    artifact = run_concrete_counterexample_proof(
        (WITNESS,), _subjects(Fixed(_clean(13)), Fixed(_clean(14))), budget_seconds=25.0, step_limit=1000,
        result_occurrence_id=RESULT_ID, clock=clock,
    )
    assert not artifact.decisive and artifact.non_decisive_reasons[0] == CONCRETE_DETERMINISM_UNCHECKED
    assert artifact.evidence is None


# ------------------------------------------------------- AC 4: the validity level

def _run(**kw):
    return dataclasses.replace(_clean(13), **kw)


def test_closed_runs_without_traces_are_v1_under_both_conditions():
    validity = assess_input_validity(_run(), _run())
    assert validity.level is ValidityLevel.V1 and validity.condition_a and validity.condition_b
    # U_SRC / U_CT rows without a rule are open, which does not deny V1
    assert "COMPILE_TIME_EXPLOITED" in validity.open_rows[0]["U_CT"]
    assert "EFFECTIVE_TYPE" in validity.open_rows[0]["U_SRC"]
    assert validity.traces == ((), ())


def test_a_u_run_row_left_open_is_v0_under_both_conditions():
    validity = assess_input_validity(_run(ub_rule_events=(("VARYING_IMAGE_OFFSET", 1),)), _run())
    assert validity.level is ValidityLevel.V0 and not validity.condition_a and not validity.condition_b
    assert validity.traces[0] == (("INPUT_DEPENDENT_OBJECT_ACCESS", "U_RUN", "UNVERIFIABLE_KEPT"),)


@pytest.mark.parametrize("left", [
    _run(integer_overflows=(IntegerOverflow(0x1000, "INT_ADD", 4, OverflowDisposition.VALUE_NOT_USED, 1, ()),)),
    _run(ub_rule_events=(("NEGATIVE_LEFT_SHIFT", 1),)),
], ids=["unused-overflow", "negative-left-shift"])
def test_a_trace_on_a_u_src_row_is_v0_while_m1_stays_closed(left):
    validity = assess_input_validity(left, _run())
    assert validity.m1_closed and validity.condition_b          # condition B would say V1
    assert not validity.condition_a and validity.level is ValidityLevel.V0
    assert all(cls == "U_SRC" and state == "UNVERIFIABLE_KEPT" for _row, cls, state in validity.traces[0])


def test_an_untracked_run_is_v0_and_v2_is_never_assigned():
    validity = assess_input_validity(_run(ub_rules_tracked=False), _run())
    assert validity.level is ValidityLevel.V0 and validity.tracked == (False, True)
    for left in (_run(), _run(ub_rule_events=(("VARYING_IMAGE_OFFSET", 1),))):
        assert assess_input_validity(left, _run()).level is not ValidityLevel.V2


def test_every_record_below_v2_carries_the_residual_premise_with_its_level():
    for left, level in ((_clean(13), "V1"),
                        (_clean(13, ub_rule_events=(("NEGATIVE_LEFT_SHIFT", 1),)), "V0")):
        artifact = _prove(Fixed(left), Fixed(_clean(14)))
        (premise,) = [p for p in artifact.assumption_set if p.kind is AssumptionKind.INPUT_SOURCE_VALIDITY]
        assert premise.subject == "pair" and premise.payload_value("level") == level
        assert {key for key, _ in premise.payload} == CONCRETE_PREMISE_PAYLOAD_KEYS[AssumptionKind.INPUT_SOURCE_VALIDITY]
        record = artifact.evidence.core["input_validity"]
        assert record["level"] == level and record["condition_b"] is True
        assert record["condition_a"] is (level == "V1")
    payload = input_source_validity_payload(assess_input_validity(_run(), _run()))
    assert payload["open_rows"]["U_CT"] == ["COMPILE_TIME_EXPLOITED", "NON_TERMINATING_LOOP"]


# ----------------------------------------------------------- AC 5-6: provenance

def test_the_side_facts_derive_from_the_execution_basis_and_any_type_hypothesis():
    execution = _execution(FACTS, FactSide.LEFT)
    plain = adapter.concrete_side_facts(_analysis(), FactSide.LEFT, execution)
    upstream = {h.ref.kind for h in plain.parameters.provenance.upstream}
    assert upstream == {FactKind.PROGRAM_IMAGE, FactKind.PROGRAM_CODE_MODEL, FactKind.ABI_MODEL}
    hypothesised = _analysis()
    hypothesised.signature_hypotheses = [{"phase": "P1_SIGNEDNESS", "param_overrides": {"0": "uint"}}]
    typed = adapter.concrete_side_facts(hypothesised, FactSide.LEFT, execution)
    kinds = {h.ref.kind for h in typed.parameters.provenance.upstream}
    assert FactKind.TYPE_HYPOTHESIS in kinds
    # no execution basis, or an analysis that does not say: unrecorded (every fact)
    assert adapter.concrete_side_facts(_analysis(), FactSide.LEFT).parameters.provenance.kind.value == "UNRECORDED"
    silent = SimpleNamespace(parameters=[], return_abi_facts={}, return_type="int")
    assert adapter.concrete_side_facts(silent, FactSide.LEFT, execution).parameters.provenance.kind.value == "UNRECORDED"


def test_a_decisive_record_relies_on_its_basis_and_records_its_annotations_apart():
    artifact = _decisive(parity={"complete": True, "payload_bits": 32})
    reliance = artifact.evidence.reliance
    assert reliance.basis is RelianceBasis.CLOSURE
    kinds = {(r.target.side, r.kind) for r in reliance.refs}
    expected = {
        (side, kind) for side in (FactSide.LEFT, FactSide.RIGHT)
        for kind in (FactKind.PROGRAM_IMAGE, FactKind.PROGRAM_CODE_MODEL, FactKind.ABI_MODEL,
                     FactKind.PARAMETER_STORAGE, FactKind.RETURN_LOCATION, FactKind.RETURN_VALUE_CLASS)
    }
    assert kinds == expected
    # read but never relied on: the SMT_PARITY level and caller demand that decided nothing
    annotations = {tuple(ref) for ref in artifact.evidence.core["reliance"]["annotations"]}
    assert {(kind, side) for kind, side, _slot in annotations} == {
        (k.value, s.value) for k in (FactKind.RETURN_CALLER_DEMAND, FactKind.RETURN_PAYLOAD_WIDTH)
        for s in (FactSide.LEFT, FactSide.RIGHT)
    }
    assert not {FactKind.RETURN_CALLER_DEMAND, FactKind.RETURN_PAYLOAD_WIDTH} & {r.kind for r in reliance.refs}
    # never: anything of the symbolic proof
    assert not {FactKind.SMT_MODEL_REALIZABILITY, FactKind.LOOP_SUMMARY_VALIDITY,
                FactKind.CALL_EFFECT_SUMMARY} & {r.kind for r in reliance.refs}


def test_a_type_hypothesis_enters_the_closure_and_a_missing_basis_makes_it_universal():
    hypothesised = _analysis()
    hypothesised.signature_hypotheses = [{"phase": "sat_return_type_fix"}]
    artifact = _decisive(analyses=(hypothesised, _analysis(0x2000)))
    assert (FactSide.LEFT, FactKind.TYPE_HYPOTHESIS) in {(r.target.side, r.kind) for r in artifact.evidence.reliance.refs}
    assert (FactSide.RIGHT, FactKind.TYPE_HYPOTHESIS) not in {
        (r.target.side, r.kind) for r in artifact.evidence.reliance.refs}
    bare = run_concrete_counterexample_proof(
        (WITNESS,), tuple(dataclasses.replace(s, execution_facts=None) for s in _subjects(Fixed(_clean(13)),
                                                                                          Fixed(_clean(14)))),
        budget_seconds=30.0, step_limit=1000, result_occurrence_id=RESULT_ID,
    )
    assert bare.evidence.reliance.basis is RelianceBasis.UNKNOWN_PROVENANCE
    assert bare.evidence.core["reliance"]["basis"] == "UNKNOWN_PROVENANCE"


def test_the_permit_facts_of_the_allowing_rules_join_the_basis():
    # an indirect call to a known entry was allowed by reading Ghidra's code model:
    # already part of the execution basis, so the closure stays the same set
    base = _decisive()
    left = _clean(13, ub_rule_events=(("INDIRECT_CALL", 1),))
    artifact = _prove(Fixed(left), Fixed(_clean(14)))
    assert artifact.decisive
    assert ["PROGRAM_CODE_MODEL", "LEFT", "PROGRAM"] in artifact.evidence.core["reliance"]["refs"]
    assert artifact.evidence.basis_digest == base.evidence.basis_digest


# --------------------------------------------------------- AC 7: metamorphic layer

def _difference_basis_issuance(artifact):
    return (
        artifact.evidence.difference_digest,
        artifact.evidence.basis_digest,
        # the issuance's answer (the record digest it names may change with an annotation)
        {k: v for k, v in check_concrete_issuance(artifact, result_occurrence_id=RESULT_ID).to_json().items()
         if k != "record_digest"},
    )


def test_the_difference_and_its_basis_do_not_move_with_the_symbolic_producers():
    """Same witness, same binaries: what the symbolic side produced (a return-width
    proof's SMT_PARITY, the SAT-safety outcome, recurrence causes, the external
    view) changes neither the difference claim, nor the basis, nor the issuance."""
    base = _decisive()
    with_parity = _decisive(parity={"complete": True, "payload_bits": 32})
    assert _difference_basis_issuance(base) == _difference_basis_issuance(with_parity)
    # the return-width proof may legitimately change the observation's annotation (the
    # assumed elements' evidence level): the record differs there and only there
    changed = {key for key in base.evidence.core if base.evidence.core[key] != with_parity.evidence.core[key]}
    assert changed == {"observation", "premises", "reliance"}
    assert base.evidence.basis_digest == with_parity.evidence.basis_digest          # relied facts: unchanged
    assert base.evidence.core["reliance"]["annotations"] != with_parity.evidence.core["reliance"]["annotations"]
    for side_base, side_parity in zip(base.evidence.core["observation"]["sides"],
                                      with_parity.evidence.core["observation"]["sides"]):
        assert [e["state"] for e in side_base["elements"]] == [e["state"] for e in side_parity["elements"]]
    assert ({p["kind"] for p in base.evidence.core["premises"]}
            == {p["kind"] for p in with_parity.evidence.core["premises"]})


@pytest.mark.wall_clock
@pytest.mark.parametrize("causes", [
    (SAT_REASON,),
    (SAT_REASON, "counterexample_replay_unproven"),
    (SAT_REASON, "recurrence_proposal_validation_unproven"),
])
def test_the_lanes_record_does_not_move_with_the_pairs_symbolic_blockers(causes):
    records = []
    for solver in (True, False):   # the external-callee view proves or does not
        projection, result = _sat_pair(*causes)
        from scripts.function_tracer_pcode.core.deadline import DeadlinePolicy, deadline_scope

        from scripts.function_tracer_pcode.tests.unit._concrete_producer_harness import producer_then_lane

        with deadline_scope(DeadlinePolicy(600.0)):
            producer_then_lane(
                result, projection,
                subjects_factory=lambda a1, a2, observation_inputs=None: _subjects(
                    Fixed(_clean(13)), Fixed(_clean(14)), analyses=(a1, a2)),
                analyses=(_analysis(), _analysis(0x2000)), lane=run_production_conditional_lane,
                options=SimpleNamespace(budget_seconds=30.0, step_limit=1000),
                observation_policy=NO_OBSERVATION, solver_runner=_Solver(solver),
            )
        records.append(result)
    reference = _decisive()
    from scripts.function_tracer_pcode.proof.concrete_evidence import canonical_digest

    for result in records:
        column = getattr(result, "conditional_concrete_evidence", None)
        if column is not None:
            core = column.payload()["core"]
            assert canonical_digest(core["difference"]) == reference.evidence.difference_digest
            assert core["reliance"]["digest"] == reference.evidence.basis_digest


def test_a_changed_analysis_stage_moves_the_basis_and_only_the_basis():
    base = _decisive()
    hypothesised = _analysis()
    hypothesised.signature_hypotheses = [{"phase": "P1_SIGNEDNESS"}]
    typed = _decisive(analyses=(hypothesised, _analysis(0x2000)))
    assert typed.evidence.difference_digest == base.evidence.difference_digest
    assert typed.evidence.basis_digest != base.evidence.basis_digest


# ------------------------------------------------------------- AC 8: boundaries

def test_the_evidence_record_module_reads_no_analysis_program_or_authority():
    import ast
    from pathlib import Path

    for name in ("proof/concrete_evidence.py", "concrete/input_validity.py"):
        path = Path(__file__).resolve().parents[2] / name
        tree = ast.parse(path.read_text(encoding="utf-8"))
        imported = {n.module for n in ast.walk(tree) if isinstance(n, ast.ImportFrom) and n.module}
        project = {m for m in imported if m.startswith("scripts.function_tracer_pcode.")}
        assert all(m.split(".")[2] in ("core", "concrete") for m in project), (name, project)


def test_an_execution_basis_names_exactly_its_three_kinds():
    execution = _execution(FACTS, FactSide.LEFT)
    with pytest.raises(ValueError):
        ExecutionBasisFacts({FactKind.PROGRAM_IMAGE: execution[FactKind.PROGRAM_IMAGE]})
    with pytest.raises(TypeError):
        ConcreteSubject(Fixed(), ARM, 0, _locate, FACTS, adapter.concrete_side_facts(_analysis(), FactSide.LEFT),
                        execution_facts=dict(execution))
    with pytest.raises(TypeError):
        MonitorPermitFacts({FactKind.ABI_MODEL: execution[FactKind.PROGRAM_IMAGE]})


def test_the_artifact_payload_names_the_record_and_a_decisive_one_requires_it():
    artifact = _decisive()
    assert artifact.artifact_payload()["evidence_record_digest"] == artifact.evidence.record_digest
    with pytest.raises(ValueError):
        ConcreteCounterexampleArtifact._create(
            proof_kind=artifact.proof_kind, assumption_set=artifact.assumption_set, plan="OK",
            witness_count=1, replays=artifact.replays, confirmed=0, programs=artifact.programs,
        )
