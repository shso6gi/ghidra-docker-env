# -*- coding: utf-8 -*-
"""The concrete decision contract descriptor (Issue #348, E6).

What a pair's concrete evidence, NOT_EQ contract record, promotion judgment and
contradiction record *mean* depends on a set of versioned rules: the research
premise manifest (P-code semantics, ABI models, FP contract, UB table, input
validity, observation claim, SMT UB constraints, allowed differences, input
domain), the guard registry (which obligations block which evidence), the
promotion requirement and coverage tables, the open-hazard table, and the
schemas and versions of the records themselves.  This module names every one of
them in **one** descriptor, so the execution identity binds them as a unit:

* components are ``(name, value)`` pairs; a value is a version constant, or the
  digest of a table, read from its owner (never copied here);
* ``digest`` is the digest of the sorted components; a change to any owner's
  version or table changes it;
* ``REGISTERED_CONSTANTS`` lists every version / schema constant the components
  read; ``tests/unit/test_issue348_decision_contract.py`` scans the concrete
  modules and fails on a version or schema constant that is neither registered
  nor exempted with a reason, so a new version cannot stay outside the identity.

The descriptor is built the same way by the runner (before any pair, without a
JVM) and by each pair child (before its analysis): the installed Ghidra version
is read from ``application.properties`` (``config.settings.installed_ghidra_version``).
The running JVM's version is only compared against it (``ghidra_runtime_check``).

``identity_binding_protocol`` names how far the binding of this descriptor to a
pair's result is verified: ``pair-binding-v1`` -- the child and the classifier
compare the binding with the signed pair target (Issue #348 PR-A).  PR-B, which
evaluates the NOT_EQ contract's identity condition from it, is a new protocol,
so results of the two are never reused for each other.

Nothing here is a decision input.
"""

from __future__ import annotations

from dataclasses import dataclass
import importlib
from typing import Any, Dict, Mapping, Optional, Tuple

from scripts.function_tracer_pcode.authority.contracts import authority_digest

DECISION_CONTRACT_SCHEMA = "concrete-decision-contract-v1"
IDENTITY_BINDING_PROTOCOL = "pair-binding-v1"

#: Input-validity methods and their production status (v2.2 D13, v2.3 D15):
#: M1 = run monitors, M2 = SMT UB constraints, M3 = reference builds (evaluation
#: only, never a production input), M4 = function classes (not implemented).
INPUT_VALIDITY_METHODS = "M1=run-monitors;M2=smt-ub-constraints;M3=evaluation_only;M4=not_implemented"

UNAVAILABLE = "unavailable"

#: Every version / schema constant the descriptor reads: component name ->
#: (module, constant).  The registration test requires every version or schema
#: constant of the concrete modules to appear here or in ``EXEMPT_CONSTANTS``.
REGISTERED_CONSTANTS: Mapping[str, Tuple[str, str]] = {
    "version.concrete.adapter": ("scripts.function_tracer_pcode.proof.concrete_counterexample", "CONCRETE_PROOF_ADAPTER_VERSION"),
    "version.concrete.evidence_schema": ("scripts.function_tracer_pcode.proof.concrete_evidence", "CONCRETE_EVIDENCE_SCHEMA"),
    "version.concrete.executor": ("scripts.function_tracer_pcode.ghidra.concrete_executor", "EXECUTOR_VERSION"),
    "version.concrete.input_candidate": ("scripts.function_tracer_pcode.concrete.input_candidate", "INPUT_CANDIDATE_VERSION"),
    "version.concrete.input_validity": ("scripts.function_tracer_pcode.concrete.input_validity", "INPUT_VALIDITY_VERSION"),
    "version.concrete.issuance": ("scripts.function_tracer_pcode.authority.domains.concrete_evidence", "CONCRETE_ISSUANCE_VERSION"),
    "version.concrete.observation_claim": ("scripts.function_tracer_pcode.concrete.observation_claim", "OBSERVATION_CLAIM_VERSION"),
    "version.concrete.producer": ("scripts.function_tracer_pcode.authority.decision.concrete_producer", "CONCRETE_PRODUCER_VERSION"),
    "version.concrete.replay_schema": ("scripts.function_tracer_pcode.concrete.replay", "REPLAY_SCHEMA"),
    "version.concrete.stage_plan_schema": ("scripts.function_tracer_pcode.concrete.stage_plan", "STAGE_PLAN_SCHEMA"),
    "version.concrete.trace_schema": ("scripts.function_tracer_pcode.concrete.recording", "TRACE_SCHEMA"),
    "version.concrete.ub_monitor_record_schema": ("scripts.function_tracer_pcode.concrete.ub_monitor", "UB_MONITOR_RECORD_SCHEMA"),
    "version.concrete.ub_monitor_table": ("scripts.function_tracer_pcode.concrete.ub_monitor", "UB_MONITOR_TABLE_VERSION"),
    "version.contract.not_eq": ("scripts.function_tracer_pcode.authority.decision.not_eq_contract", "NOT_EQ_CONTRACT_VERSION"),
    "version.contract.not_eq_column_schema": ("scripts.function_tracer_pcode.authority.decision.not_eq_contract", "NOT_EQ_CONTRACT_SCHEMA"),
    "version.contract.not_eq_record_schema": ("scripts.function_tracer_pcode.authority.decision.not_eq_contract", "NOT_EQ_CONTRACT_RECORD_SCHEMA"),
    "version.contract.promotion_authority_schema": ("scripts.function_tracer_pcode.authority.decision.not_eq_promotion", "PROMOTION_AUTHORITY_SCHEMA"),
    "version.contradiction.classifier": ("scripts.function_tracer_pcode.authority.decision.contradiction", "CONTRADICTION_CLASSIFIER_VERSION"),
    "version.contradiction.record_schema": ("scripts.function_tracer_pcode.authority.decision.contradiction", "CONTRADICTION_RECORD_SCHEMA"),
    "version.premise.allowed_differences": ("scripts.function_tracer_pcode.authority.decision.research_premises", "ALLOWED_DIFFERENCES_VERSION"),
    "version.premise.fp_comparison": ("scripts.function_tracer_pcode.authority.decision.research_premises", "FP_COMPARISON_CONTRACT_VERSION"),
    "version.premise.input_domain": ("scripts.function_tracer_pcode.authority.decision.research_premises", "INPUT_DOMAIN_VERSION"),
    "version.premise.manifest_schema": ("scripts.function_tracer_pcode.authority.decision.research_premises", "RESEARCH_PREMISE_MANIFEST_SCHEMA"),
    "version.premise.observed_behaviour": ("scripts.function_tracer_pcode.authority.decision.research_premises", "OBSERVED_BEHAVIOUR_VERSION"),
    "version.scope.obligation_scope_schema": ("scripts.function_tracer_pcode.authority.decision.obligation_scope", "OBLIGATION_SCOPE_SCHEMA"),
    "version.binding.schema": ("scripts.function_tracer_pcode.authority.decision.execution_binding", "EXECUTION_BINDING_SCHEMA"),
    "version.binding.record_schema": ("scripts.function_tracer_pcode.authority.decision.execution_binding", "EXECUTION_BINDING_RECORD_SCHEMA"),
    "version.ub.smt_constraint_binding": ("scripts.function_tracer_pcode.proof.ub.binding", "UB_CONSTRAINT_BINDING_VERSION"),
    "version.ub.smt_constraint_builder": ("scripts.function_tracer_pcode.proof.ub.constraints", "UB_CONSTRAINT_BUILDER_VERSION"),
}

#: Version / schema constants of the scanned modules that are deliberately not
#: components, each with the reason (the registration test reads this table).
EXEMPT_CONSTANTS: Mapping[Tuple[str, str], str] = {
    ("scripts.function_tracer_pcode.authority.decision.decision_contract", "DECISION_CONTRACT_SCHEMA"):
        "the descriptor's own schema is part of its digest preimage",
}

#: The table components: name -> builder (a digest of the owner's table).
TABLE_COMPONENTS: Tuple[str, ...] = (
    "table.guard_registry",
    "table.open_hazards",
    "table.promotion_requirements",
)


class DecisionContractError(ValueError):
    """The descriptor cannot be built or read (a component is missing or unknown)."""


def _constant(module: str, name: str) -> str:
    value = getattr(importlib.import_module(module), name)
    if type(value) is not str or not value:
        raise DecisionContractError(f"{module}.{name} is not a version string")
    return value


def _guard_registry_digest() -> str:
    from scripts.function_tracer_pcode.authority.decision.obligation_scope import (
        production_guard_registry,
    )

    return str(production_guard_registry().digest)


def _promotion_requirements_digest() -> str:
    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
        PROMOTION_REQUIRED_CONDITIONS,
        RESIDUAL_ASSUMPTION_COVERAGE_BY_VERSION,
    )

    return authority_digest({
        "required": {
            version: sorted(condition.value for condition in conditions)
            for version, conditions in sorted(PROMOTION_REQUIRED_CONDITIONS.items())
        },
        "coverage": {
            version: {
                kind: sorted(condition.value for condition in conditions)
                for kind, conditions in sorted(table.items())
            }
            for version, table in sorted(RESIDUAL_ASSUMPTION_COVERAGE_BY_VERSION.items())
        },
    })


def _open_hazards_digest() -> str:
    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import (
        HAZARD_ISSUES,
        OpenHazard,
    )

    return authority_digest({
        "hazards": sorted(member.value for member in OpenHazard),
        "issues": {hazard.value: issue for hazard, issue in sorted(HAZARD_ISSUES.items(), key=lambda item: item[0].value)},
    })


_TABLE_BUILDERS = {
    "table.guard_registry": _guard_registry_digest,
    "table.open_hazards": _open_hazards_digest,
    "table.promotion_requirements": _promotion_requirements_digest,
}


@dataclass(frozen=True)
class DecisionContract:
    """The descriptor: sorted components and their digest."""

    components: Tuple[Tuple[str, str], ...]
    digest: str

    def component(self, name: str) -> str:
        return dict(self.components)[name]

    @property
    def premise_manifest_digest(self) -> str:
        return self.component("premise_manifest")

    @property
    def available(self) -> bool:
        """Whether every component was read (an ``unavailable`` Ghidra version is not)."""
        return self.component("pcode.ghidra_installed") != UNAVAILABLE

    def to_json(self) -> Dict[str, Any]:
        return {
            "schema": DECISION_CONTRACT_SCHEMA,
            "components": {name: value for name, value in self.components},
            "digest": self.digest,
        }


def contract_digest(components: Mapping[str, str]) -> str:
    return authority_digest({
        "schema": DECISION_CONTRACT_SCHEMA,
        "components": [[str(name), str(value)] for name, value in sorted(components.items())],
    })


def build_decision_contract(*, ghidra_version: str) -> DecisionContract:
    """The descriptor for ``ghidra_version`` (the installed version, or ``unavailable``)."""

    from scripts.function_tracer_pcode.authority.decision.research_premises import (
        build_research_premise_manifest,
    )

    if type(ghidra_version) is not str or not ghidra_version:
        raise DecisionContractError("the descriptor names the Ghidra version (or 'unavailable')")
    components: Dict[str, str] = {
        name: _constant(module, constant)
        for name, (module, constant) in REGISTERED_CONSTANTS.items()
    }
    for name in TABLE_COMPONENTS:
        components[name] = _TABLE_BUILDERS[name]()
    components["premise_manifest"] = build_research_premise_manifest(ghidra_version=ghidra_version).digest
    components["pcode.ghidra_installed"] = ghidra_version
    components["input_validity_methods"] = INPUT_VALIDITY_METHODS
    components["identity_binding_protocol"] = IDENTITY_BINDING_PROTOCOL
    ordered = tuple(sorted(components.items()))
    return DecisionContract(ordered, contract_digest(dict(ordered)))


def production_decision_contract() -> DecisionContract:
    """The descriptor of this installation (no JVM needed)."""

    from scripts.function_tracer_pcode.config.settings import installed_ghidra_version

    return build_decision_contract(ghidra_version=installed_ghidra_version())


def component_names() -> Tuple[str, ...]:
    return tuple(name for name, _value in build_decision_contract(ghidra_version=UNAVAILABLE).components)


def validate_contract_payload(payload: Any) -> DecisionContract:
    """The strict reader: exact keys, exactly this code's component names, digest recomputed."""

    if not isinstance(payload, Mapping) or set(payload) != {"schema", "components", "digest"}:
        raise DecisionContractError("decision contract keys")
    if payload["schema"] != DECISION_CONTRACT_SCHEMA:
        raise DecisionContractError("unknown decision contract schema")
    components = payload["components"]
    if not isinstance(components, Mapping) or tuple(sorted(components)) != tuple(sorted(component_names())):
        raise DecisionContractError("decision contract components")
    if any(type(value) is not str or not value for value in components.values()):
        raise DecisionContractError("decision contract component values")
    if contract_digest(components) != payload["digest"]:
        raise DecisionContractError("decision contract digest")
    ordered = tuple(sorted(components.items()))
    return DecisionContract(ordered, payload["digest"])


# ---------------------------------------------------------------------------
# The running JVM against the installed version


GHIDRA_RUNTIME_MATCH = "MATCH"
GHIDRA_RUNTIME_MISMATCH = "MISMATCH"
GHIDRA_RUNTIME_UNAVAILABLE = "UNAVAILABLE"
GHIDRA_RUNTIME_NOT_CHECKED = "NOT_CHECKED"


def ghidra_runtime_check(installed: str, running: Optional[str]) -> str:
    """``MATCH`` only when both versions were read and are equal."""

    if running is None:
        return GHIDRA_RUNTIME_NOT_CHECKED
    if installed == UNAVAILABLE or running == UNAVAILABLE or not running:
        return GHIDRA_RUNTIME_UNAVAILABLE
    return GHIDRA_RUNTIME_MATCH if running == installed else GHIDRA_RUNTIME_MISMATCH


def _main(argv: Optional[list] = None) -> int:
    """``--print`` the descriptor as JSON; ``--check-runtime`` starts a JVM and
    exits 0 only when its version is the installed one (the runner's preflight)."""

    import argparse
    import json
    import sys

    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--print", action="store_true")
    parser.add_argument("--check-runtime", action="store_true")
    args = parser.parse_args(argv)
    contract = production_decision_contract()
    if args.print:
        print(json.dumps(contract.to_json(), sort_keys=True))
        return 0
    if args.check_runtime:
        from scripts.function_tracer_pcode.authority.decision.research_premises import jvm_ghidra_version
        from scripts.function_tracer_pcode.config.settings import (
            apply_runtime_environment,
            installed_ghidra_version,
        )
        from scripts.function_tracer_pcode.ghidra.pyghidra_support import (
            load_pyghidra,
            start_headless_pyghidra,
        )
        from pathlib import Path

        runtime = apply_runtime_environment()
        installed = installed_ghidra_version(runtime)
        start_headless_pyghidra(
            load_pyghidra(),
            install_dir=Path(runtime.ghidra_install_dir) if runtime.ghidra_install_dir else None,
        )
        running = jvm_ghidra_version()
        state = ghidra_runtime_check(installed, running)
        print(f"ghidra_installed={installed}\nghidra_running={running}\nghidra_runtime_check={state}")
        if state != GHIDRA_RUNTIME_MATCH:
            print(f"Error: the running Ghidra ({running}) is not the installed one ({installed})", file=sys.stderr)
            return 1
        return 0
    parser.error("one operation is required")
    return 2


__all__ = [
    "DECISION_CONTRACT_SCHEMA",
    "DecisionContract",
    "DecisionContractError",
    "EXEMPT_CONSTANTS",
    "GHIDRA_RUNTIME_MATCH",
    "GHIDRA_RUNTIME_MISMATCH",
    "GHIDRA_RUNTIME_NOT_CHECKED",
    "GHIDRA_RUNTIME_UNAVAILABLE",
    "IDENTITY_BINDING_PROTOCOL",
    "INPUT_VALIDITY_METHODS",
    "REGISTERED_CONSTANTS",
    "TABLE_COMPONENTS",
    "build_decision_contract",
    "component_names",
    "contract_digest",
    "ghidra_runtime_check",
    "production_decision_contract",
    "validate_contract_payload",
]


if __name__ == "__main__":
    raise SystemExit(_main())
