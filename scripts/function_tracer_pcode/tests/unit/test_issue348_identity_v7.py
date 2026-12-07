# -*- coding: utf-8 -*-
"""Issue #348 (E6 PR-A): the concrete stage plan, the decision contract, the execution
binding, analysis config v7, pair target v2, and the reuse / admission rules.

Positive and negative controls are built by giving the pure functions their inputs;
nothing here adds a test path to production.
"""

from __future__ import annotations

import ast
from decimal import Decimal
import importlib
import json
from pathlib import Path

import pytest

from scripts.function_tracer_pcode.authority.contracts import authority_digest
from scripts.function_tracer_pcode.authority.decision import decision_contract as dc
from scripts.function_tracer_pcode.authority.decision import execution_binding as eb
from scripts.function_tracer_pcode.authority.decision import pair_target as pt
from scripts.function_tracer_pcode.concrete import stage_plan as sp
from scripts.function_tracer_pcode.reporting import execution_receipt as er
from scripts.function_tracer_pcode.reporting import runner_concrete_policy as rcp

PACKAGE = Path(__file__).resolve().parents[2]
VERSION = "12.0.1"


# --------------------------------------------------------------------------
# the stage plan


def _plan(**overrides):
    values = dict(stages=(sp.STAGE_WITNESS_REPLAY,), budget_seconds=60)
    values.update(overrides)
    return sp.build_stage_plan(**values)


def test_the_plan_has_one_canonical_spelling():
    assert _plan(budget_seconds=60).to_json() == _plan(budget_seconds=Decimal("60.00")).to_json()
    assert _plan(budget_seconds=60.0).digest == _plan(budget_seconds="60").digest
    # the plan without stages has one form whatever budget was asked for
    assert _plan(stages=(), budget_seconds=60).to_json() == _plan(stages=(), budget_seconds=0).to_json()
    assert _plan(stages=()).budget_seconds == "0"


@pytest.mark.parametrize("change", [
    dict(budget_seconds=30),
    dict(stages=()),
    dict(run_time_limit_seconds=10),
    dict(step_limit=100),
])
def test_every_plan_setting_changes_the_plan_digest(change):
    assert _plan(**change).digest != _plan().digest


def test_the_reserve_rule_names_the_values_it_applies():
    assert sp.RESERVE_RULE == "finalize-reserve-v1:floor=30:replay_factor=10"
    assert sp.reserve_seconds(1.5) == sp.FINALIZE_RESERVE_FLOOR_SECONDS + 15.0
    from scripts.function_tracer_pcode.authority.decision import concrete_producer

    # the producer reads the plan's rule, not a copy of it
    assert concrete_producer.finalize_reserve_seconds(1.5) == sp.reserve_seconds(1.5)
    assert concrete_producer.FINALIZE_RESERVE_FLOOR_SECONDS is sp.FINALIZE_RESERVE_FLOOR_SECONDS


def test_the_cli_options_read_the_plan_defaults():
    from scripts.function_tracer_pcode.checker.concrete_replay import (
        CONCRETE_STAGES,
        ConcreteReplayOptions,
        concrete_stage_plan,
    )

    options = ConcreteReplayOptions()
    assert CONCRETE_STAGES is sp.CONCRETE_STAGES
    assert concrete_stage_plan(options, 410.0) == _plan()
    # concrete execution runs only inside the analysis deadline: no deadline, no stage
    assert concrete_stage_plan(options, None) == _plan(stages=())
    assert concrete_stage_plan(None, 410.0) == _plan(stages=())


@pytest.mark.parametrize("mutate", [
    lambda p: p.update(schema="concrete-stage-plan-v0"),
    lambda p: p.update(stages=["fixed_input"]),
    lambda p: p.update(mode="verification"),
    lambda p: p.update(budget_seconds="60.0"),
    lambda p: p.update(budget_seconds="0"),
    lambda p: p.update(early_exit_rule="none"),
    lambda p: p.update(reserve_rule="finalize-reserve-v1:floor=0:replay_factor=10"),
    lambda p: p.update(input_generation_rules="fixed-v1"),
    lambda p: p.update(step_limit="300000"),
    lambda p: p.pop("mode"),
    lambda p: p.update(extra=1),
])
def test_the_plan_reader_refuses_anything_but_a_plan(mutate):
    payload = _plan().to_json()
    mutate(payload)
    with pytest.raises(sp.StagePlanError):
        sp.ConcreteStagePlan.from_json(payload)


def test_the_plan_reader_reads_back_a_plan():
    plan = _plan()
    assert sp.ConcreteStagePlan.from_json(json.loads(json.dumps(plan.to_json()))) == plan


# --------------------------------------------------------------------------
# the decision contract


SCANNED = [
    "concrete/*.py", "proof/concrete_*.py", "proof/ub/*.py", "ghidra/concrete_*.py",
    "authority/decision/concrete_*.py", "authority/decision/not_eq_*.py",
    "authority/decision/contradiction.py", "authority/decision/research_premises.py",
    "authority/decision/decision_contract.py", "authority/decision/execution_binding.py",
    "authority/decision/obligation_scope.py", "authority/domains/concrete_evidence.py",
]


def _constants_in(path: Path, module: str):
    """Module-level ``*_VERSION`` / ``*_SCHEMA`` string constants of one module."""
    found = set()
    for node in ast.parse(path.read_text(encoding="utf-8")).body:
        targets, value = [], None
        if isinstance(node, ast.Assign):
            targets = [t.id for t in node.targets if isinstance(t, ast.Name)]
            value = node.value
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
            targets, value = [node.target.id], node.value
        for name in targets:
            if (
                (name.endswith("_VERSION") or name.endswith("_SCHEMA"))
                and isinstance(value, ast.Constant) and isinstance(value.value, str)
            ):
                found.add((module, name))
    return found


def _scanned_constants():
    """The constants of the modules whose records a concrete NOT_EQ, its evidence or
    its identity carry."""
    found = set()
    for pattern in SCANNED:
        for path in sorted(PACKAGE.glob(pattern)):
            module = "scripts.function_tracer_pcode." + ".".join(
                path.relative_to(PACKAGE).with_suffix("").parts
            )
            found |= _constants_in(path, module)
    return found


def test_every_version_or_schema_constant_is_a_contract_component_or_exempt():
    registered = set(dc.REGISTERED_CONSTANTS.values())
    exempt = set(dc.EXEMPT_CONSTANTS)
    scanned = _scanned_constants()
    assert scanned, "the scan found no constant"
    missing = sorted(scanned - registered - exempt)
    assert missing == [], f"versions outside the execution identity: {missing}"
    # and the registry names only constants that exist
    for module, name in registered:
        assert isinstance(getattr(importlib.import_module(module), name), str)


def test_the_registration_check_detects_a_new_constant(tmp_path):
    """The scan is not tautological: a constant it does not know is reported."""
    probe = tmp_path / "probe.py"
    probe.write_text('PROBE_RULE_VERSION = "probe-v1"\nOTHER = "x"\n', encoding="utf-8")
    found = _constants_in(probe, "probe")
    assert found == {("probe", "PROBE_RULE_VERSION")}
    assert not found <= set(dc.REGISTERED_CONSTANTS.values()) | set(dc.EXEMPT_CONSTANTS)


@pytest.mark.parametrize("component", sorted(dc.REGISTERED_CONSTANTS))
def test_every_registered_version_changes_the_contract_digest(component, monkeypatch):
    module, name = dc.REGISTERED_CONSTANTS[component]
    before = dc.build_decision_contract(ghidra_version=VERSION)
    monkeypatch.setattr(importlib.import_module(module), name, "changed-v999")
    after = dc.build_decision_contract(ghidra_version=VERSION)
    assert after.component(component) == "changed-v999"
    assert after.digest != before.digest


@pytest.mark.parametrize("table", dc.TABLE_COMPONENTS)
def test_every_table_changes_the_contract_digest(table, monkeypatch):
    before = dc.build_decision_contract(ghidra_version=VERSION)
    monkeypatch.setitem(dc._TABLE_BUILDERS, table, lambda: "0" * 64)
    assert dc.build_decision_contract(ghidra_version=VERSION).digest != before.digest


def test_the_guard_registry_and_requirement_tables_are_read_from_their_owners(monkeypatch):
    from scripts.function_tracer_pcode.authority.decision import not_eq_contract

    before = dc.build_decision_contract(ghidra_version=VERSION)
    version = not_eq_contract.NOT_EQ_CONTRACT_VERSION
    monkeypatch.setitem(
        not_eq_contract.PROMOTION_REQUIRED_CONDITIONS, version,
        frozenset(list(not_eq_contract.PROMOTION_REQUIRED_CONDITIONS[version])[1:]),
    )
    after = dc.build_decision_contract(ghidra_version=VERSION)
    assert after.component("table.promotion_requirements") != before.component("table.promotion_requirements")
    assert after.digest != before.digest


def test_the_ghidra_version_and_the_binding_protocol_are_components():
    a = dc.build_decision_contract(ghidra_version=VERSION)
    b = dc.build_decision_contract(ghidra_version="12.0.2")
    assert a.digest != b.digest and a.premise_manifest_digest != b.premise_manifest_digest
    assert a.component("identity_binding_protocol") == "pair-binding-v1"
    assert a.component("input_validity_methods").endswith("M3=evaluation_only;M4=not_implemented")
    assert a.available and not dc.build_decision_contract(ghidra_version="unavailable").available


def test_the_contract_reader_recomputes_its_digest():
    contract = dc.build_decision_contract(ghidra_version=VERSION)
    payload = contract.to_json()
    assert dc.validate_contract_payload(payload).digest == contract.digest
    payload["components"]["premise_manifest"] = "0" * 64
    with pytest.raises(dc.DecisionContractError):
        dc.validate_contract_payload(payload)


@pytest.mark.parametrize("installed,running,expected", [
    (VERSION, VERSION, "MATCH"),
    (VERSION, "12.0.2", "MISMATCH"),
    (VERSION, "unavailable", "UNAVAILABLE"),
    ("unavailable", VERSION, "UNAVAILABLE"),
    (VERSION, None, "NOT_CHECKED"),
])
def test_the_running_ghidra_is_compared_with_the_installed_one(installed, running, expected):
    assert dc.ghidra_runtime_check(installed, running) == expected


def test_the_manifest_reads_the_installed_version_without_a_jvm(tmp_path, monkeypatch):
    """The manifest's Ghidra version is the installed one, read from its properties: it is
    the same before and after a JVM exists, so caching it cannot freeze ``unavailable``."""
    from scripts.function_tracer_pcode.authority.decision import research_premises
    from scripts.function_tracer_pcode.config import settings

    install = tmp_path / "ghidra"
    (install / "Ghidra").mkdir(parents=True)
    (install / "Ghidra" / "application.properties").write_text(
        "application.version=12.0.1-test\n", encoding="utf-8",
    )
    monkeypatch.setenv("GHIDRA_INSTALL_DIR", str(install))
    research_premises.production_research_premise_manifest.cache_clear()
    try:
        # no JVM in this process: the JVM read is unavailable, the installed one is not
        assert research_premises.jvm_ghidra_version() == "unavailable"
        manifest = research_premises.production_research_premise_manifest()
        assert dict(manifest.components)["pcode.ghidra"] == "12.0.1-test"
        assert settings.installed_ghidra_version() == "12.0.1-test"
    finally:
        research_premises.production_research_premise_manifest.cache_clear()


@pytest.mark.parametrize("content", ["", "application.version=\n", "application.name=Ghidra\n"])
def test_an_unreadable_installed_version_is_unavailable(tmp_path, monkeypatch, content):
    from scripts.function_tracer_pcode.config import settings

    install = tmp_path / "ghidra"
    (install / "Ghidra").mkdir(parents=True)
    (install / "Ghidra" / "application.properties").write_text(content, encoding="utf-8")
    monkeypatch.setenv("GHIDRA_INSTALL_DIR", str(install))
    assert settings.installed_ghidra_version() == "unavailable"


# --------------------------------------------------------------------------
# the execution binding


def _binding(plan=None, promotion="off", version=VERSION):
    return eb.build_execution_binding(
        plan=plan or _plan(), main_promotion=promotion,
        contract=dc.build_decision_contract(ghidra_version=version),
    )


def _record(binding=None, state=eb.STATE_BOUND, runtime="MATCH"):
    binding = binding or _binding()
    return eb.binding_record(
        binding, state=state, expected=binding.digest if state == eb.STATE_BOUND else None,
        ghidra_installed=VERSION, ghidra_runtime_check=runtime,
    )


def test_the_binding_names_plan_promotion_and_contract():
    base = _binding()
    assert _binding(plan=_plan(budget_seconds=30)).digest != base.digest
    assert _binding(promotion="on").digest != base.digest
    assert _binding(version="12.0.2").digest != base.digest


@pytest.mark.parametrize("expected,available,state", [
    (None, True, eb.STATE_NOT_SUPPLIED),
    ("same", True, eb.STATE_BOUND),
    ("0" * 64, True, eb.STATE_MISMATCH),
    ("same", False, eb.STATE_UNAVAILABLE),
])
def test_the_child_check(expected, available, state):
    binding = _binding()
    expected = binding.digest if expected == "same" else expected
    assert eb.expected_state(binding, contract_available=available, expected=expected) == state


def test_a_record_is_validated_against_its_own_digest_and_bound():
    record = _record()
    assert eb.validate_binding_record(record) is record
    assert eb.encoded_size(record) <= eb.EXECUTION_BINDING_RECORD_MAX_BYTES
    tampered = json.loads(json.dumps(record))
    tampered["binding"]["main_promotion"] = "on"
    with pytest.raises(eb.BindingRefused):
        eb.validate_binding_record(tampered)
    for state in (eb.STATE_MISMATCH, eb.STATE_UNAVAILABLE):
        bad = dict(record, state=state)
        with pytest.raises(eb.BindingRefused):
            eb.validate_binding_record(bad)
    with pytest.raises(eb.BindingRefused):
        eb.validate_binding_record(dict(record, expected_binding_digest="0" * 64))


def _v2_target(binding_digest):
    body = {
        "schema": pt.PAIR_EXECUTION_TARGET_SCHEMA_V2, "authority_kind": pt.PAIR_EXECUTION_TARGET_KIND,
        **{name: "x" for name in pt.PAIR_EXECUTION_TARGET_V1_FIELDS - {"schema", "authority_kind", "target_digest"}},
        "concrete_execution_binding_digest": binding_digest,
        "execution_environment_digest": "e" * 64,
    }
    return {**body, "target_digest": authority_digest(body)}


def test_the_classifier_signs_only_a_bound_record_of_its_target():
    record = _record()
    target = _v2_target(record["binding_digest"])
    for outcome in ("EQUIVALENT", "NOT_EQ", "UNKNOWN", "ERROR"):
        eb.verify_record_against_target({"concrete_execution_binding": record}, target, outcome=outcome)
    # no JVM was started: only a startup / import ERROR may carry it, never an analysis outcome
    not_checked = _record(runtime="NOT_CHECKED")
    eb.verify_record_against_target({"concrete_execution_binding": not_checked}, target, outcome="ERROR")
    for outcome in ("EQUIVALENT", "NOT_EQ", "UNKNOWN", "TIMEOUT"):
        with pytest.raises(eb.BindingRefused, match="never checked"):
            eb.verify_record_against_target(
                {"concrete_execution_binding": not_checked}, target, outcome=outcome,
            )
    refusals = [
        ({}, target),
        ({"concrete_execution_binding": None}, target),
        ({"concrete_execution_binding": _record(state=eb.STATE_NOT_SUPPLIED)}, target),
        ({"concrete_execution_binding": record}, _v2_target("f" * 64)),
        ({"concrete_execution_binding": _record(runtime="UNAVAILABLE")}, target),
        ({"concrete_execution_binding": record}, {k: v for k, v in target.items()
                                                  if k != "concrete_execution_binding_digest"}),
    ]
    for payload, candidate in refusals:
        with pytest.raises(eb.BindingRefused):
            eb.verify_record_against_target(payload, candidate, outcome="UNKNOWN")


# --------------------------------------------------------------------------
# the pair target


def test_v1_targets_stay_readable_and_only_v2_is_built():
    v2 = _v2_target("b" * 64)
    assert pt.validate_pair_execution_target(v2) is v2
    v1_body = {k: v for k, v in v2.items() if k in pt.PAIR_EXECUTION_TARGET_V1_FIELDS and k != "target_digest"}
    v1_body["schema"] = pt.PAIR_EXECUTION_TARGET_SCHEMA_V1
    v1 = {**v1_body, "target_digest": authority_digest(v1_body)}
    assert pt.validate_pair_execution_target(v1) is v1
    with pytest.raises(ValueError):
        pt.seal_pair_execution_target(v1_body)
    for broken in (
        {**v2, "schema": "eqbench-pair-execution-target-v3"},
        {**v2, "concrete_execution_binding_digest": "c" * 64},  # digest no longer matches
        {k: v for k, v in v2.items() if k != "execution_environment_digest"},
    ):
        with pytest.raises(ValueError):
            pt.validate_pair_execution_target(broken)


# --------------------------------------------------------------------------
# analysis config v7


def _identity(promotion="off", version=VERSION, plan=None):
    policy, _warning = rcp.resolve_runner_concrete_policy(
        stages="", budget="", analysis_timeout_enabled=True,
    )
    contract = dc.build_decision_contract(ghidra_version=version)
    identity = rcp.resolve_runner_concrete_identity(policy, promotion, contract=contract)
    return policy, identity


def _run_manifest(**overrides):
    policy, identity = _identity()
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
        "analysis_config_schema": er.ANALYSIS_CONFIG_V7_SCHEMA,
        **policy.manifest_fields(),
        rcp.KEY_MAIN_PROMOTION: "off",
        **identity.identity_fields(),
    }
    run.update(overrides)
    return run


def test_v7_carries_the_plan_promotion_and_contract():
    config = er.analysis_config_from_run(_run_manifest())
    assert set(config) == er.ANALYSIS_CONFIG_V7_FIELDS
    assert config["schema"] == er.ANALYSIS_CONFIG_V7_SCHEMA
    assert config["concrete_execution_mode"] == "production"
    assert config["concrete_main_promotion"] == "off"
    # v7 is never projected onto v6 (or anything older)
    assert er.normalize_semantic_analysis_config(config) == config


def test_the_binding_derived_from_the_config_is_the_one_the_children_get():
    _policy, identity = _identity()
    config = er.analysis_config_from_run(_run_manifest())
    assert er.concrete_execution_binding_digest(config) == identity.binding_digest
    assert identity.cli_args() == (
        "--concrete-main-promotion", "off", "--concrete-execution-binding", identity.binding_digest,
    )


@pytest.mark.parametrize("field,value", [
    ("concrete_main_promotion", "on"),
    ("concrete_decision_contract_digest", "1" * 64),
    ("research_premise_manifest_digest", "2" * 64),
])
def test_every_v7_identity_field_changes_the_config_digest(field, value):
    base = er.analysis_config_from_run(_run_manifest())
    changed = er.analysis_config_from_run(_run_manifest(**{field: value}))
    assert authority_digest(changed) != authority_digest(base)
    assert er.concrete_execution_binding_digest(changed) != er.concrete_execution_binding_digest(base)


def test_a_plan_setting_changes_the_config_through_the_plan_digest():
    base = er.analysis_config_from_run(_run_manifest())
    plan = sp.build_stage_plan(stages=(sp.STAGE_WITNESS_REPLAY,), budget_seconds=30)
    changed = er.analysis_config_from_run(_run_manifest(
        concrete_budget="30", concrete_budget_requested="30", concrete_stage_plan_digest=plan.digest,
    ))
    assert authority_digest(changed) != authority_digest(base)


@pytest.mark.parametrize("overrides", [
    dict(concrete_stage_plan_digest="3" * 64),            # not the digest of the plan fields
    dict(concrete_budget="30"),                           # the plan digest no longer matches
    dict(concrete_step_limit="300000.0"),
    dict(concrete_step_limit="0"),
    dict(concrete_execution_mode="verification"),          # not a mode of this code
    dict(concrete_early_exit_rule="none"),
    dict(concrete_reserve_rule="finalize-reserve-v0"),
    dict(concrete_input_generation_rules="fixed-v1"),
    dict(concrete_main_promotion="ON"),
    dict(concrete_decision_contract_digest="not-a-digest"),
    dict(analysis_config_schema="eqbench-analysis-config-v8"),
])
def test_an_inconsistent_or_unknown_v7_manifest_is_refused(overrides):
    with pytest.raises(ValueError):
        er.analysis_config_from_run(_run_manifest(**overrides))


@pytest.mark.parametrize("field", sorted(er.ANALYSIS_CONFIG_V7_ONLY_FIELDS))
def test_a_v7_manifest_missing_a_field_is_refused(field):
    run = _run_manifest()
    del run[field]
    with pytest.raises(ValueError):
        er.analysis_config_from_run(run)


def test_a_v7_run_never_reuses_across_identities_or_through_a_summary():
    v7 = er.analysis_config_from_run(_run_manifest())
    v6 = er.analysis_config_from_run({
        key: value for key, value in _run_manifest(analysis_config_schema=er.ANALYSIS_CONFIG_V6_SCHEMA).items()
        if key not in er.ANALYSIS_CONFIG_V7_ONLY_FIELDS
    })
    assert er.cross_identity_resume_is_permitted(v7) is False
    assert er.summary_reuse_permitted(v7) is False
    # an older REPRESENTATIVE run keeps its paths unchanged
    assert er.cross_identity_resume_is_permitted(v6) is True
    assert er.summary_reuse_permitted(v6) is True


@pytest.mark.parametrize("overrides,rerun,strict", [
    (dict(), False, False),
    (dict(), True, True),
    (dict(run_scope="FULL_NEQ"), False, True),
    (dict(analysis_config_schema=er.ANALYSIS_CONFIG_V6_SCHEMA), True, False),
])
def test_which_runs_need_the_strict_admission(overrides, rerun, strict):
    run = _run_manifest(**overrides)
    if run["analysis_config_schema"] == er.ANALYSIS_CONFIG_V6_SCHEMA:
        run = {key: value for key, value in run.items() if key not in er.ANALYSIS_CONFIG_V7_ONLY_FIELDS}
    config = er.analysis_config_from_run(run)
    assert er.strict_output_admission_required(config, rerun_manifest_given=rerun) is strict


def test_a_promotion_on_v7_run_needs_the_strict_admission():
    config = er.analysis_config_from_run(_run_manifest(
        concrete_main_promotion="on",
    ))
    assert er.strict_output_admission_required(config, rerun_manifest_given=False) is True


# --------------------------------------------------------------------------
# the environment digest and the admission


ENVIRONMENT = {
    "environment_fingerprint": "unrecorded", "python_version": "3.10.12",
    "ghidra_version": VERSION, "java_version": "openjdk 21", "z3_version": "Z3 4.16.0",
    "cgroup_memory_max": "max", "cgroup_cpu_max": "max 100000",
}


@pytest.mark.parametrize("key", sorted(ENVIRONMENT))
def test_every_environment_row_changes_the_environment_digest(key):
    from scripts.function_tracer_pcode.reporting.execution_identity import execution_environment_digest

    assert execution_environment_digest({**ENVIRONMENT, key: "other"}) != execution_environment_digest(ENVIRONMENT)
    with pytest.raises(ValueError):
        execution_environment_digest({k: v for k, v in ENVIRONMENT.items() if k != key})


def _write_manifest(path: Path, run):
    path.write_text("".join(f"{key}={value}\n" for key, value in run.items()), encoding="utf-8")


def _full_run(tmp_path, monkeypatch, **overrides):
    """A candidate FULL manifest of the current (patched) source digest."""
    monkeypatch.setattr(er, "source_tree_digest", lambda _root: "a" * 64)
    run = _run_manifest(run_scope="FULL_NEQ", run_kind="neq", **ENVIRONMENT)
    run.update(overrides)
    run["analysis_source_digest_start"] = "a" * 64
    run["execution_environment_digest"] = er.run_execution_environment_digest(run)
    run["analysis_config_digest"] = authority_digest(er.analysis_config_from_run(run))
    return run


def test_a_tree_of_another_environment_is_refused(tmp_path, monkeypatch):
    out = tmp_path / "out"
    out.mkdir()
    previous = _full_run(tmp_path, monkeypatch)
    _write_manifest(out / "run_manifest.txt", previous)
    current = _full_run(tmp_path, monkeypatch, z3_version="Z3 4.17.0")
    _write_manifest(tmp_path / "candidate.txt", current)
    kind, reason = er.full_scope_output_admission(
        out, candidate_manifest=tmp_path / "candidate.txt", repo_root=tmp_path,
    )
    assert kind == er.OUTPUT_ADMISSION_REFUSE and "another execution environment" in reason
    # the same environment resumes
    _write_manifest(tmp_path / "same.txt", previous)
    kind, _reason = er.full_scope_output_admission(
        out, candidate_manifest=tmp_path / "same.txt", repo_root=tmp_path,
    )
    assert kind == er.OUTPUT_ADMISSION_SAME_IDENTITY_RESUME


def test_a_manifest_whose_environment_digest_is_not_its_rows_is_refused(tmp_path, monkeypatch):
    out = tmp_path / "out"
    current = _full_run(tmp_path, monkeypatch)
    current["execution_environment_digest"] = "9" * 64
    _write_manifest(tmp_path / "candidate.txt", current)
    kind, reason = er.full_scope_output_admission(
        out, candidate_manifest=tmp_path / "candidate.txt", repo_root=tmp_path,
    )
    assert kind == er.OUTPUT_ADMISSION_REFUSE and "not the digest of its own environment rows" in reason


def test_a_representative_production_run_needs_no_admission(tmp_path, monkeypatch):
    run = _full_run(tmp_path, monkeypatch, run_scope="REPRESENTATIVE")
    run["analysis_config_digest"] = authority_digest(er.analysis_config_from_run(run))
    _write_manifest(tmp_path / "candidate.txt", run)
    kind, _reason = er.full_scope_output_admission(
        tmp_path / "out", candidate_manifest=tmp_path / "candidate.txt", repo_root=tmp_path,
    )
    assert kind == er.OUTPUT_ADMISSION_NOT_REQUIRED
    kind, _reason = er.full_scope_output_admission(
        tmp_path / "out", candidate_manifest=tmp_path / "candidate.txt", repo_root=tmp_path,
        rerun_manifest_given=True,
    )
    assert kind == er.OUTPUT_ADMISSION_FRESH


def test_a_v6_tree_is_not_resumed_by_a_v7_run(tmp_path, monkeypatch):
    out = tmp_path / "out"
    out.mkdir()
    v6 = {
        key: value for key, value in _full_run(tmp_path, monkeypatch).items()
        if key not in er.ANALYSIS_CONFIG_V7_ONLY_FIELDS
    }
    v6["analysis_config_schema"] = er.ANALYSIS_CONFIG_V6_SCHEMA
    v6["analysis_config_digest"] = authority_digest(er.analysis_config_from_run(v6))
    _write_manifest(out / "run_manifest.txt", v6)
    _write_manifest(tmp_path / "candidate.txt", _full_run(tmp_path, monkeypatch))
    kind, reason = er.full_scope_output_admission(
        out, candidate_manifest=tmp_path / "candidate.txt", repo_root=tmp_path,
    )
    assert kind == er.OUTPUT_ADMISSION_REFUSE and "another analysis config" in reason


# --------------------------------------------------------------------------
# the runner policy


def test_the_runner_prints_the_v7_fields_and_the_childs_arguments(capsys):
    assert rcp.main(["resolve", "--analysis-timeout-enabled", "1"]) == 0
    lines = capsys.readouterr().out.splitlines()
    keys = {line.split("=", 1)[0] for line in lines if not line.startswith("cli_arg=")}
    assert set(rcp.IDENTITY_KEYS) <= keys and rcp.KEY_MAIN_PROMOTION in keys
    args = [line.split("=", 1)[1] for line in lines if line.startswith("cli_arg=")]
    assert args[-4:-2] == ["--concrete-main-promotion", "off"]
    assert args[-2] == "--concrete-execution-binding"


def test_an_unreadable_contract_is_recorded_and_warned(capsys, monkeypatch):
    """The runner records that it could not read the contract; it does not decide the run:
    the pair children check their own binding and end without a result on a mismatch."""
    monkeypatch.setattr(dc, "production_decision_contract",
                        lambda: dc.build_decision_contract(ghidra_version="unavailable"))
    assert rcp.main(["resolve", "--analysis-timeout-enabled", "1"]) == 0
    captured = capsys.readouterr()
    assert "concrete_decision_contract_available=0" in captured.out
    assert "decision contract cannot be read here" in captured.err


def test_the_runner_still_refuses_promotion_on_and_says_why(capsys):
    assert rcp.main([
        "resolve", "--analysis-timeout-enabled", "1", "--main-promotion", "on",
    ]) == 1
    err = capsys.readouterr().err
    assert "refused before any pair runs" in err
    assert "v2.3 §3.2" in err and "approves" in err
    assert "not part of the run's execution identity" not in err


# --------------------------------------------------------------------------
# the chain verifier and the post-run audit: what a v7 run's pair targets must name


def test_a_v7_run_names_the_binding_and_environment_its_pair_targets_must_carry(tmp_path, monkeypatch):
    from scripts.function_tracer_pcode.reporting.execution_chain import expected_target_extension

    run = _full_run(tmp_path, monkeypatch)
    config = er.analysis_config_from_run(run)
    extension = expected_target_extension(config, run)
    assert extension == {
        "concrete_execution_binding_digest": er.concrete_execution_binding_digest(config),
        "execution_environment_digest": run["execution_environment_digest"],
    }
    # a run before v7 has no extension: its targets must be v1
    v6 = {k: v for k, v in run.items() if k not in er.ANALYSIS_CONFIG_V7_ONLY_FIELDS}
    v6["analysis_config_schema"] = er.ANALYSIS_CONFIG_V6_SCHEMA
    assert expected_target_extension(er.analysis_config_from_run(v6), v6) is None
    # a manifest whose environment digest is not its rows' is not a run identity
    with pytest.raises(ValueError):
        expected_target_extension(config, {**run, "execution_environment_digest": "9" * 64})


def test_the_report_classifies_each_results_binding_against_its_run():
    from scripts.function_tracer_pcode.reporting import concrete_evaluation as ce

    record = _record()
    expected = record["binding_digest"]
    assert ce.binding_state(record, None) == ce.BINDING_NOT_APPLICABLE        # a run before v7
    assert ce.binding_state(record, expected) == ce.BINDING_BOUND
    assert ce.binding_state(record, "0" * 64) == ce.BINDING_OTHER
    assert ce.binding_state(_record(state=eb.STATE_NOT_SUPPLIED), expected) == ce.BINDING_UNBOUND
    assert ce.binding_state({**record, "state": "BOUNDISH"}, expected) == ce.BINDING_INVALID
    # a child's result always names the column (``null`` included): absent from a child is missing
    assert ce.binding_state(None, expected) == ce.BINDING_MISSING
    # the supervisor's own TIMEOUT / ERROR result has no child output at all
    assert ce.binding_state(None, expected, named=False) == ce.BINDING_SUPERVISOR_TERMINAL
    assert ce.BINDING_OK_STATES == {ce.BINDING_BOUND, ce.BINDING_NOT_APPLICABLE, ce.BINDING_SUPERVISOR_TERMINAL}
