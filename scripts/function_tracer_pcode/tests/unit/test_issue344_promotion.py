"""Issue #344 (E5 PR-B): the promotion judgment and the runner's refusal.

* AC 14 -- ``not_eq_promotion.judge_main_promotion``: only a record whose every
  required condition is ESTABLISHED (and whose residual assumptions are all covered)
  is PROMOTED; each required condition missing alone refuses; R_V = 0, V0 / V1 and
  residual assumptions refuse; off is NOT_EVALUATED; a failure is a refusal (AC 19);
* the requirement set is the one rule, PR-A's split manifest conditions included,
  and the common-premise move of P-code semantics is kept apart from the
  individual guarantees;
* AC 20 -- the runner refuses ``on`` before any pair runs;
* the contract record pairs each decisive receipt with its own artifact;
* the promotion judgment and the contradiction classifier never import each other.
"""

from __future__ import annotations

import ast
from pathlib import Path

import pytest

from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
    NOT_EQ_CONTRACT_VERSION,
    PROMOTION_REQUIRED_CONDITIONS,
    RESIDUAL_ASSUMPTION_COVERAGE,
    NotEqContractCondition,
    assess_conditions,
    concrete_inputs,
)
from scripts.function_tracer_pcode.authority.decision.not_eq_promotion import (
    PromotionRefusal,
    PromotionSetting,
    PromotionState,
    judge_main_promotion,
)
from scripts.function_tracer_pcode.tests.unit.test_issue344_not_eq_contract import MANIFEST, _evidence

PACKAGE_ROOT = Path(__file__).resolve().parents[2]
REQUIRED = sorted(PROMOTION_REQUIRED_CONDITIONS[NOT_EQ_CONTRACT_VERSION], key=lambda c: c.value)
#: a production declaration admitted for the conditional lane only (E4)
CONDITIONAL_ONLY_REASON = "pure_call_semantics_unproven"


def _all_established():
    return [{"condition": c.value, "state": "ESTABLISHED", "basis": "TEST", "refs": []} for c in NotEqContractCondition]


def _judge(conditions, *, setting=PromotionSetting.ON, residual=(), family="CONCRETE_COUNTEREXAMPLE",
           version=NOT_EQ_CONTRACT_VERSION):
    return judge_main_promotion(
        setting=setting, contract_version=version, family=family, conditions=conditions,
        residual_assumptions=residual,
    )


# ------------------------------------------------------------------ AC 14: the judgment


def test_off_is_never_evaluated():
    assert _judge(_all_established(), setting=PromotionSetting.OFF).state is PromotionState.NOT_EVALUATED


def test_every_required_condition_established_is_promoted():
    """The success path on an artificial record (no production input establishes all yet)."""
    judgment = _judge(_all_established(), residual=sorted(RESIDUAL_ASSUMPTION_COVERAGE))
    assert judgment.state is PromotionState.PROMOTED and judgment.missing == ()


@pytest.mark.parametrize("missing", REQUIRED, ids=lambda c: c.value)
@pytest.mark.parametrize("state", ["UNESTABLISHED", "UNCHECKED", "NOT_APPLICABLE"])
def test_each_required_condition_missing_alone_refuses(missing, state):
    conditions = [
        {**item, "state": state} if item["condition"] == missing.value else item for item in _all_established()
    ]
    judgment = _judge(conditions)
    assert judgment.state is PromotionState.REFUSED
    assert judgment.refusal is PromotionRefusal.CONDITIONS_UNESTABLISHED
    assert judgment.missing == (missing.value,)


@pytest.mark.parametrize("missing", REQUIRED, ids=lambda c: c.value)
def test_each_required_condition_absent_refuses(missing):
    conditions = [item for item in _all_established() if item["condition"] != missing.value]
    assert _judge(conditions).missing == (missing.value,)


def test_the_requirement_set_is_the_one_rule_and_covers_every_residual_assumption():
    required = PROMOTION_REQUIRED_CONDITIONS[NOT_EQ_CONTRACT_VERSION]
    # PR-A's split manifest conditions are both required; analysis safety is the SMT family's
    assert NotEqContractCondition.PREMISE_MANIFEST_CONSISTENT in required
    assert NotEqContractCondition.PREMISE_MANIFEST_IN_IDENTITY in required
    assert NotEqContractCondition.NO_EQ_SIDE_EVIDENCE in required
    assert required == frozenset(NotEqContractCondition) - {NotEqContractCondition.ANALYSIS_SAFETY}
    for kind, covering in RESIDUAL_ASSUMPTION_COVERAGE.items():
        assert covering and covering <= required, kind
    # the common-premise move (P-code semantics -> the manifest) is not an individual guarantee
    assert RESIDUAL_ASSUMPTION_COVERAGE["CONCRETE_PCODE_SEMANTICS"] == {
        NotEqContractCondition.PREMISE_MANIFEST_CONSISTENT, NotEqContractCondition.PREMISE_MANIFEST_IN_IDENTITY,
    }


def test_an_uncovered_residual_assumption_refuses():
    judgment = _judge(_all_established(), residual=["EXTERNAL_CALLEE_SPEC"])
    assert judgment.refusal is PromotionRefusal.UNCOVERED_RESIDUAL_ASSUMPTION
    assert judgment.missing == ("EXTERNAL_CALLEE_SPEC",)


def test_unknown_version_family_or_condition_refuses_and_never_raises():
    assert _judge(_all_established(), version="not-eq-contract-v0").refusal is PromotionRefusal.UNKNOWN_CONTRACT_VERSION
    assert _judge(_all_established(), family="SMT_COUNTEREXAMPLE").refusal is PromotionRefusal.NOT_CONCRETE
    unknown = _all_established() + [{"condition": "NEW_CONDITION", "state": "ESTABLISHED"}]
    assert _judge(unknown).refusal is PromotionRefusal.BASIS_UNREADABLE
    twice = _all_established() + _all_established()[:1]
    assert _judge(twice).refusal is PromotionRefusal.BASIS_UNREADABLE
    assert _judge(None).state is PromotionState.REFUSED
    assert _judge(_all_established(), setting="maybe").refusal is PromotionRefusal.PROMOTION_JUDGMENT_FAILED


@pytest.mark.parametrize("evidence_kw, must_miss", [
    ({}, {"OBSERVATION_VERIFIED_RANGE", "INPUT_SOURCE_VALID", "PREMISE_MANIFEST_IN_IDENTITY"}),  # V1, R_V = 0
    ({"level": "V0"}, {"INPUT_U_RUN_CLOSED", "OBSERVATION_VERIFIED_RANGE"}),
    ({"difference_range": "VERIFIED_RANGE"}, {"INPUT_SOURCE_VALID", "PREMISE_MANIFEST_IN_IDENTITY"}),
    ({"value_class": "FP"}, {"VALUE_CLASS_ADMITTED"}),
    ({"languages": ("MIPS:BE:64:default",) * 2}, {"NO_OPEN_HAZARD"}),
])
def test_real_concrete_records_are_refused_with_their_missing_conditions(evidence_kw, must_miss):
    inputs = concrete_inputs(
        proof_kind="CONCRETE_COUNTEREXAMPLE", evidence_payload=_evidence(**evidence_kw),
        sparing_declarations=[], eq_side_present=False, identity_binding=None,
    )
    judgment = _judge(assess_conditions(inputs, manifest=MANIFEST), residual=inputs["residual_assumptions"])
    assert judgment.state is PromotionState.REFUSED
    assert must_miss <= set(judgment.missing)


def test_eq_side_evidence_or_a_conditional_only_declaration_refuses():
    for kw in ({"eq_side_present": True}, {"sparing_declarations": [[CONDITIONAL_ONLY_REASON, ["CONDITIONAL"]]]}):
        inputs = concrete_inputs(
            proof_kind="CONCRETE_COUNTEREXAMPLE", evidence_payload=_evidence(),
            **{"sparing_declarations": [], "eq_side_present": False, "identity_binding": None, **kw},
        )
        missing = set(_judge(assess_conditions(inputs, manifest=MANIFEST)).missing)
        assert missing & {"NO_EQ_SIDE_EVIDENCE", "DECLARATIONS_ADMITTED_FOR_MAIN"}


# ------------------------------------------------------------------ AC 20: the runner


def test_the_runner_refuses_on_before_any_pair(capsys):
    from scripts.function_tracer_pcode.reporting import runner_concrete_policy as policy

    assert policy.resolve_main_promotion("") == "off" and policy.resolve_main_promotion("off") == "off"
    for raw in ("on", "ON", "yes", "1"):
        with pytest.raises(policy.ConcretePolicyError):
            policy.resolve_main_promotion(raw)
    code = policy.main(["resolve", "--main-promotion", "on", "--analysis-timeout-enabled", "1"])
    assert code == 1
    err = capsys.readouterr().err
    # Issue #348: the setting is in the identity now, and on is still refused: the reason
    # is the v2.3 §3.2 start conditions and the user's approval (production on is E7)
    assert "refused before any pair runs" in err and "v2.3 §3.2" in err and "E7" in err


def test_the_shared_runner_function_passes_the_setting():
    text = (PACKAGE_ROOT.parents[1] / "scripts" / "validation_matrix_common.sh").read_text(encoding="utf-8")
    assert '--main-promotion "${EQBENCH_CONCRETE_MAIN_PROMOTION-}"' in text


def test_the_contract_pairs_each_receipt_with_its_own_artifact():
    """A decision may hold an SMT and a concrete receipt: pairing two separately sorted digest
    lists by index would cross them (the producer reads the receipts themselves)."""
    from types import SimpleNamespace

    from scripts.function_tracer_pcode.authority.decision.not_eq_contract_producer import _receipt_artifacts

    receipts = (SimpleNamespace(receipt_digest="a", proof_artifact_digest="z"),
                SimpleNamespace(receipt_digest="b", proof_artifact_digest="y"))
    candidate = SimpleNamespace(decisive_proof_receipt_digests=("a", "b"), decisive_proof_artifact_digests=("y", "z"))
    result = SimpleNamespace(_v2_dual_write_evidence=SimpleNamespace(pilot_result=SimpleNamespace(decisive_proof_receipts=receipts)))
    assert _receipt_artifacts(result, candidate) == {"a": "z", "b": "y"}
    with pytest.raises(ValueError):
        _receipt_artifacts(SimpleNamespace(), candidate)  # two receipts, no objects: cannot pair
    assert _receipt_artifacts(SimpleNamespace(), SimpleNamespace(
        decisive_proof_receipt_digests=("a",), decisive_proof_artifact_digests=("z",))) == {"a": "z"}


def _imports(path):
    tree = ast.parse(path.read_text(encoding="utf-8"))
    names = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom) and node.module:
            names.add(node.module)
        elif isinstance(node, ast.Import):
            names.update(alias.name for alias in node.names)
    return names


def test_the_classifier_and_the_promotion_judgment_never_import_each_other():
    decision_dir = PACKAGE_ROOT / "authority" / "decision"
    assert not any("not_eq_promotion" in name for name in _imports(decision_dir / "contradiction.py"))
    assert not any("contradiction" in name for name in _imports(decision_dir / "not_eq_promotion.py"))
