# -*- coding: utf-8 -*-
"""Issue #336 (E3) Scope 12: replay recorded concrete pairs without Ghidra.

Each fixture under ``tests/fixtures/concrete_pairs`` was recorded on two real
EqBench binaries by ``tests/tools/record_concrete_pair_fixture.py``: what the
adapter read of each side's analysis, the executor's program facts and register
locations, the caller-demand evidence and every run trace.  The replay feeds
those recordings through the production adapter
(``checker.concrete_replay.concrete_side_facts`` / ``program_fact_handles`` /
``monitor_permit_facts``), the production executor observer
(``concrete.recording.RecordedExecutor``), the production proof, the issuance
check and the conditional finalization, and must reproduce the recorded
evidence core exactly.
"""
import json
from pathlib import Path
from types import SimpleNamespace

import pytest

from scripts.function_tracer_pcode.authority.contracts import Outcome
from scripts.function_tracer_pcode.authority.decision.conditional_lane import issue_conditional_decision
from scripts.function_tracer_pcode.authority.domains.concrete_evidence import check_concrete_issuance
from scripts.function_tracer_pcode.checker import concrete_replay as adapter
from scripts.function_tracer_pcode.concrete.abi import AbiId, abi_model
from scripts.function_tracer_pcode.concrete.observation_claim import EvidenceStatus
from scripts.function_tracer_pcode.concrete.recording import RecordedExecutor
from scripts.function_tracer_pcode.concrete.storage import StorageLocation
from scripts.function_tracer_pcode.core.fact_reliance import (
    FactHandle,
    FactKind,
    FactProvenance,
    FactSide,
    FactSlot,
    FactTarget,
    RelianceBasis,
)
from scripts.function_tracer_pcode.proof.concrete_counterexample import (
    ConcreteSubject,
    ExecutionBasisFacts,
    LazyObservationFacts,
    ReturnObservationFacts,
    run_concrete_counterexample_proof,
    verify_concrete_record,
)
from scripts.function_tracer_pcode.tests.unit.test_concrete_counterexample_lane import SAT_REASON, _sat_pair

FIXTURES = Path(__file__).resolve().parents[1] / "fixtures" / "concrete_pairs"
CASES = sorted(path.stem for path in FIXTURES.glob("*.json"))


def _fixture(case):
    return json.loads((FIXTURES / f"{case}.json").read_text(encoding="utf-8"))


def _analysis(recorded, hypotheses=None):
    return SimpleNamespace(
        parameters=recorded["parameters"],
        return_abi_facts={"return_storage_descriptor": recorded["return_storage_descriptor"]},
        return_type_obj=None,
        return_type="int *" if recorded["return_is_pointer"] else "int",
        signature_hypotheses=list(recorded["signature_hypotheses"] if hypotheses is None else hypotheses),
    )


def _locate(table):
    known = {(space, offset, size): location for space, offset, size, location in table}

    def locate(space, offset, size):
        location = known.get((space, offset, size))
        return None if location is None else StorageLocation(**location)

    return locate


def _subjects(fixture, *, hypotheses=(None, None)):
    from scripts.function_tracer_pcode.ghidra.return_use_evidence import RETURN_USE_EVIDENCE_VERSION

    subjects = []
    for recorded, side, extra in zip(fixture["sides"], (FactSide.LEFT, FactSide.RIGHT), hypotheses):
        abi = abi_model(AbiId(recorded["abi_id"]))
        facts = recorded["program_facts"]
        execution = adapter.program_fact_handles(facts, abi, side, adapter.EXECUTION_FACTS_PRODUCER_SITE)
        observation = recorded["observation"]

        def build(observation=observation, side=side, facts=facts, abi=abi):
            upstream = adapter.program_fact_handles(facts, abi, side, adapter.OBSERVATION_FACTS_PRODUCER_SITE)
            demand = FactHandle(
                FactKind.RETURN_CALLER_DEMAND, FactTarget(side, FactSlot.RETURN),
                provenance=FactProvenance.derived(
                    producer_site=adapter.OBSERVATION_FACTS_PRODUCER_SITE, rule=RETURN_USE_EVIDENCE_VERSION,
                    upstream=tuple(upstream.values()),
                ),
                value=observation["caller_demand"],
            )
            return ReturnObservationFacts(demand, EvidenceStatus(observation["caller_demand_status"]),
                                          None, EvidenceStatus.NOT_CONSULTED)

        subjects.append(ConcreteSubject(
            RecordedExecutor(recorded["traces"]), abi, recorded["entry_address"], _locate(recorded["locations"]),
            facts, adapter.concrete_side_facts(_analysis(recorded["analysis"], extra), side, execution),
            LazyObservationFacts(build) if observation is not None else None,
            adapter.monitor_permit_facts(facts, abi, side),
            ExecutionBasisFacts(execution),
        ))
    return tuple(subjects)


def _replay(fixture, occurrence="recorded", **kw):
    options = fixture["options"]
    return run_concrete_counterexample_proof(
        fixture["witnesses"], _subjects(fixture, **kw), budget_seconds=float(options["budget_seconds"]),
        step_limit=int(options["step_limit"]), result_occurrence_id=occurrence,
    )


def test_the_corpus_has_recorded_pairs_of_both_isas():
    languages = {f["sides"][0]["program_facts"]["language_id"].split(":")[0] for f in map(_fixture, CASES)}
    assert {"AARCH64", "MIPS"} <= languages


@pytest.mark.parametrize("case", CASES)
def test_a_recorded_pair_replays_to_the_recorded_evidence(case):
    fixture = _fixture(case)
    expected = fixture["expected"]
    artifact = _replay(fixture)
    assert artifact.decisive is expected["decisive"] and artifact.validates()
    evidence = artifact.evidence
    assert evidence.core_digest == expected["core_digest"]
    assert evidence.difference_digest == expected["difference_digest"]
    assert evidence.basis_digest == expected["basis_digest"]
    assert evidence.core["input_validity"]["level"] == expected["input_validity_level"]
    assert evidence.core["difference"]["observed_values"] == expected["observed_values"]
    assert evidence.core["determinism"]["matched"] is True
    # the same recording replayed again: the same core (AC 1: deterministic content only)
    assert _replay(fixture).evidence.core_digest == evidence.core_digest
    record = json.loads(json.dumps(artifact.to_json()))
    assert verify_concrete_record(record)
    # a relied-on basis: the execution basis and the analysis' facts of both sides, nothing symbolic
    assert evidence.reliance.basis is RelianceBasis.CLOSURE
    kinds = {ref.kind for ref in evidence.reliance.refs}
    assert kinds == {FactKind.PROGRAM_IMAGE, FactKind.PROGRAM_CODE_MODEL, FactKind.ABI_MODEL,
                     FactKind.PARAMETER_STORAGE, FactKind.RETURN_LOCATION, FactKind.RETURN_VALUE_CLASS}


@pytest.mark.parametrize("case", CASES)
@pytest.mark.parametrize("blockers, outcome", [
    ((SAT_REASON,), Outcome.NOT_EQ),                                            # the C2 discharge
    ((SAT_REASON, "outcome_path_region_completeness_unproven"), Outcome.UNKNOWN),  # another blocker stays
])
def test_a_recorded_pair_reaches_the_conditional_receipt(case, blockers, outcome):
    fixture = _fixture(case)
    projection, result = _sat_pair(*blockers)
    artifact = _replay(fixture, occurrence=projection.result_occurrence_id)
    issuance = check_concrete_issuance(artifact, result_occurrence_id=projection.result_occurrence_id)
    assert issuance.issuable, issuance.failed
    receipt = issue_conditional_decision(
        unconditional_decision=result.decision_receipt, projection=projection,
        artifact=None, concrete_artifact=artifact,
    )
    assert receipt.conditional_outcome is outcome
    kinds = {premise.kind.value for premise in receipt.assumption_set}
    assert "INPUT_SOURCE_VALIDITY" in kinds and "CONCRETE_RETURN_OBSERVATION" in kinds


@pytest.mark.parametrize("case", CASES)
def test_a_type_hypothesis_moves_only_the_basis_of_a_recorded_pair(case):
    fixture = _fixture(case)
    base = _replay(fixture)
    typed = _replay(fixture, hypotheses=([{"phase": "P1_SIGNEDNESS"}], None))
    assert typed.evidence.difference_digest == base.evidence.difference_digest
    assert typed.evidence.basis_digest != base.evidence.basis_digest
    assert FactKind.TYPE_HYPOTHESIS in {ref.kind for ref in typed.evidence.reliance.refs}
