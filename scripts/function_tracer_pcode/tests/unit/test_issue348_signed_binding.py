# -*- coding: utf-8 -*-
"""Issue #348 (E6 PR-A): what is checked is what is signed, and reporting reads authorities.

* **The classifier** reads the pair execution target once, checks the result's
  execution binding against that object, and returns the same (private, validated)
  copy as ``pair_execution_target``; ``canonical_result.main`` signs exactly that and
  never reads the file again.  The negative control changes the target file *between*
  the check and the seal: the signed status still names the target that was checked.
* **Reporting** (``concrete_evaluation.binding_state``) decides each state from an
  authority of its own: whether a binding applies from the run manifest's own schema
  key (a v7 manifest that does not read is ``manifest_invalid``, never "before v7");
  how the pair ended from the signed status's verified finalization; the signed target's
  binding; then the column.  A child result whose column was deleted is ``missing``,
  never the supervisor's terminal; an unsigned status is never a terminal.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from scripts.function_tracer_pcode.authority.decision import execution_binding as eb
from scripts.function_tracer_pcode.authority.decision.pair_status_authority import (
    FINALIZATION_DURABLE,
    FINALIZATION_RESOLVED,
    FINALIZATION_UNVERIFIED,
    generate_pair_status_keypair,
    validate_signed_pair_status,
)
from scripts.function_tracer_pcode.reporting import concrete_evaluation as ce
from scripts.function_tracer_pcode.tests.unit.test_conditional_signed_pair_status import (
    _classified_pair_status,
)
from scripts.function_tracer_pcode.tests.unit.test_issue348_identity_v7 import (
    _identity,
    _record,
    _run_manifest,
    _v2_target,
)


# --------------------------------------------------------------------------
# the classifier: one read, and the read that was checked is the one signed


def test_the_classifier_reads_the_target_once_and_returns_the_checked_copy(tmp_path, monkeypatch):
    record = _record()
    checked = _v2_target(record["binding_digest"])
    other = _v2_target("f" * 64)
    calls = []

    def load():
        calls.append(1)
        return checked if len(calls) == 1 else other

    run = _classified_pair_status(
        tmp_path, monkeypatch, case="once", binding_record=record, load_target=load,
    )
    assert len(calls) == 1
    assert run.status["pair_execution_target"] == checked
    # a private copy: changing the loaded object afterwards does not reach it
    checked["source_path"] = "changed"
    assert run.status["pair_execution_target"]["source_path"] == "x"


def test_the_classifier_refuses_a_result_bound_to_another_target(tmp_path, monkeypatch):
    record = _record()
    with pytest.raises(eb.BindingRefused, match="another execution binding"):
        _classified_pair_status(
            tmp_path, monkeypatch, case="other", binding_record=record,
            load_target=lambda: _v2_target("f" * 64),
        )


def test_the_classifier_refuses_an_unreadable_target(tmp_path, monkeypatch):
    record = _record()
    broken = dict(_v2_target(record["binding_digest"]), source_path="tampered")  # digest drifts
    with pytest.raises(ValueError):
        _classified_pair_status(
            tmp_path, monkeypatch, case="broken", binding_record=record, load_target=lambda: broken,
        )


def _main_arguments(run, target_file: Path, output: Path):
    keys = run.workspace / "pair-status-keys"
    keys.mkdir()
    private, public = keys / "private.key", keys / "pair-status-verification-key.json"
    generate_pair_status_keypair(private, public)
    return [
        "--classify-pair-log", str(run.log_path),
        "--supervisor-projection", str(run.projection_path),
        "--checkpoint-root", str(run.checkpoint_root),
        "--execution-nonce", run.nonce,
        "--supervisor-signing-key-id", "supervisor-key-v1",
        "--supervisor-signing-key-file", str(run.supervisor_key_file),
        "--worker-signing-key-id", "worker-key-v1",
        "--worker-signing-key-file", str(run.worker_key_file),
        "--pair-status-signing-private-key-file", str(private),
        "--pair-status-verification-key-file", str(public),
        "--pair-execution-target-file", str(target_file),
        "--pair-status-output", str(output),
    ], public


def test_main_signs_the_target_it_checked_even_when_the_file_changes_in_between(tmp_path, monkeypatch):
    """Negative control: the target file is replaced right after the binding check
    passes (an injected change between check and seal).  Re-reading it for the seal
    would sign a target the result was never checked against."""
    from scripts.function_tracer_pcode.authority.decision import canonical_result

    record = _record()
    checked = _v2_target(record["binding_digest"])
    swapped = _v2_target("f" * 64)
    run = _classified_pair_status(tmp_path, monkeypatch, case="main", binding_record=record, classify=False)
    target_file = run.workspace / "target.json"
    target_file.write_text(json.dumps(checked), encoding="utf-8")
    real_verify = eb.verify_record_against_target
    verified = []

    def verify_then_swap(payload, target, **kwargs):
        real_verify(payload, target, **kwargs)
        verified.append(dict(target))
        target_file.write_text(json.dumps(swapped), encoding="utf-8")

    monkeypatch.setattr(eb, "verify_record_against_target", verify_then_swap)
    output = run.workspace / "pair-status.json"
    arguments, public = _main_arguments(run, target_file, output)
    assert canonical_result.main(arguments) == 0
    assert verified == [checked]
    body = validate_signed_pair_status(json.loads(output.read_text(encoding="utf-8")), public_key_path=public)
    assert body["pair_execution_target"] == checked
    assert body["pair_execution_target"]["concrete_execution_binding_digest"] == record["binding_digest"]


# --------------------------------------------------------------------------
# reporting: each state from its own authority


def test_the_run_manifests_schema_key_decides_whether_a_binding_applies():
    v7 = _run_manifest()
    identity_key = next(iter(_identity()[1].identity_fields()))
    expected = ce.expected_binding(v7)
    assert expected.applies and expected.digest is not None and expected.error is None
    # before v7: no binding (absent schema, or an older one)
    v6 = {k: v for k, v in v7.items()}
    v6["analysis_config_schema"] = "eqbench-analysis-config-v6"
    assert ce.expected_binding(v6).applies is False
    legacy = {k: v for k, v in v7.items() if k != "analysis_config_schema"}
    assert ce.expected_binding(legacy).applies is False
    # a v7 manifest that does not read, or an unknown schema: never "before v7"
    for broken in (
        {k: v for k, v in v7.items() if k != identity_key},
        dict(v7, concrete_main_promotion="maybe"),
        dict(v7, analysis_config_schema="eqbench-analysis-config-v8"),
    ):
        result = ce.expected_binding(broken)
        assert result.applies and result.digest is None and result.error
        assert ce.binding_state(
            result, finalization=FINALIZATION_RESOLVED, target_binding=None, column=None,
        ) == ce.BINDING_MANIFEST_INVALID


def _state(finalization, column, *, target=None, expected=None, signed=True):
    record = _record()
    expected = expected or ce.ExpectedBinding(True, record["binding_digest"])
    return ce.binding_state(
        expected, finalization=finalization,
        target_binding=record["binding_digest"] if target is None else target, column=column,
        result_signed=signed,
    )


def test_binding_states_come_from_the_signed_status_not_from_the_payloads_shape():
    record = _record()
    assert _state(FINALIZATION_RESOLVED, record) == ce.BINDING_BOUND
    # the supervisor's own signed deadline terminal signs no child result: whatever the
    # child printed (nothing, a column, a damaged one) is not read
    tampered = json.loads(json.dumps(record))
    tampered["binding"]["main_promotion"] = "on"
    for column in (None, record, tampered, "not a record"):
        assert _state(FINALIZATION_DURABLE, column) == ce.BINDING_SUPERVISOR_TERMINAL
    # a signed child result whose column was deleted (or whose payload is gone) is missing
    assert _state(FINALIZATION_RESOLVED, None) == ce.BINDING_MISSING
    # a log whose result is not the one the status signed is never read for its column
    assert _state(FINALIZATION_RESOLVED, record, signed=False) == ce.BINDING_RESULT_NOT_SIGNED
    # no valid signed status (refused, INCOMPLETE, forged): never a terminal
    for column in (None, record):
        assert _state(FINALIZATION_UNVERIFIED, column) == ce.BINDING_STATUS_UNVERIFIED
    # the signed target names another binding (or none: a v1 target in a v7 run)
    for target in ("f" * 64, ""):
        assert _state(FINALIZATION_RESOLVED, record, target=target) == ce.BINDING_TARGET_OTHER
        assert _state(FINALIZATION_DURABLE, None, target=target) == ce.BINDING_TARGET_OTHER
    # the column of a signed child result
    assert _state(FINALIZATION_RESOLVED, tampered) == ce.BINDING_INVALID
    assert _state(FINALIZATION_RESOLVED, "not a record") == ce.BINDING_INVALID
    assert _state(FINALIZATION_RESOLVED, _record(state=eb.STATE_NOT_SUPPLIED)) == ce.BINDING_UNBOUND
    other = ce.ExpectedBinding(True, "f" * 64)
    assert ce.binding_state(
        other, finalization=FINALIZATION_RESOLVED, target_binding="f" * 64, column=record,
    ) == ce.BINDING_OTHER
    # before v7: nothing to check, whatever the pair looks like
    before = ce.ExpectedBinding(False)
    for finalization in (FINALIZATION_RESOLVED, FINALIZATION_DURABLE, FINALIZATION_UNVERIFIED):
        assert ce.binding_state(
            before, finalization=finalization, target_binding=None, column=None,
        ) == ce.BINDING_NOT_APPLICABLE
    assert ce.BINDING_OK_STATES == {
        ce.BINDING_BOUND, ce.BINDING_NOT_APPLICABLE, ce.BINDING_SUPERVISOR_TERMINAL,
    }


# --------------------------------------------------------------------------
# the log is read only as the result its status signed (resume, chain, report)


def test_a_result_is_the_signed_one_only_by_its_preimage_digest():
    from scripts.function_tracer_pcode.authority.decision import pair_status_authority as psa

    payload = {"final_outcome": "UNKNOWN", "concrete_execution_binding": _record(),
               "canonical_result_finalization_bundle": {"sealed": "elsewhere"}}
    digest = psa.result_payload_preimage_digest(payload)
    # the bundle is outside the preimage; any other field is not
    assert psa.result_payload_preimage_digest(
        dict(payload, canonical_result_finalization_bundle={"other": 1})) == digest
    assert psa.result_payload_preimage_digest(
        {k: v for k, v in payload.items() if k != "concrete_execution_binding"}) != digest
    assert psa.result_payload_preimage_digest("not a payload") is None


def test_the_report_integrity_flags_a_log_that_is_not_the_signed_result():
    from types import SimpleNamespace

    def facts(signed):
        return ce.PairFacts(
            key=("s", "f", "B1", "B2"), label="EQ", neq_core=False, outcome="UNKNOWN",
            conditional=None, left_sha256=None, right_sha256=None,
            payload_read=True, payload_final_outcome="UNKNOWN", payload_signed=signed,
        )

    for signed, ok in ((True, True), (None, True), (False, False)):
        report = ce.integrity(SimpleNamespace(facts={("s", "f", "B1", "B2"): facts(signed)}))
        assert report["ok"] is ok
        assert ("result_json_not_the_signed_result" in report["failures"]) is (not ok)
