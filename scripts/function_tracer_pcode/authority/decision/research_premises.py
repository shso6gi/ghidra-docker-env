"""The research premise manifest (Issue #344, E5; plan v2 §3.3, v2 E5 §4.2).

The common premises every NOT_EQ of this research rests on -- the P-code
semantics, the ABI models, the floating-point comparison contract (D11), the
UB table and the input-validity rules, the observation contract, the SMT UB
constraint builder, the allowed differences and the input domain -- are not
proved per pair.  They are **named and versioned** here, and every NOT_EQ
contract record carries the manifest's digest, so two results are comparable
only under the same premises.

* A component is ``(name, version)``.  Code-owned components read the owner's
  version constant; premise statements without an owning module (the
  allowed-difference rule, the input domain, D11) are versioned here, and a
  change to the statement must change the version.
* The Ghidra version is the installed one, read from its
  ``application.properties`` without a JVM (``config.settings.installed_ghidra_version``,
  Issue #348), so the runner and every pair child read the same value before
  anything starts, and no read can be cached before the JVM exists.  The running
  JVM's version (``jvm_ghidra_version``) is only compared against it
  (``authority.decision.decision_contract``); a pair whose JVM differs produces
  no result.  ``unavailable`` without an installation (unit tests).
* The manifest is a component of the decision contract, which the execution
  identity (analysis config v7, the execution binding) carries (Issue #348).
  Nothing here is a decision input.

What belongs here and what does not (the responsibility split):

* here -- premises **common to every pair** of a run: versions of the semantics,
  the executor, the rules, and the **table** of ABI models (its digest and the
  ids it defines);
* not here -- facts of **one pair or one side**: the program, the language id,
  the compiler spec id and the ABI id a run used.  Those are facts of the E3
  evidence (``core.sides``, ``core.versions``) and of the conditional receipt's
  ``CONCRETE_PCODE_SEMANTICS`` premise; a NOT_EQ contract record carries them
  per side and checks them against this manifest (an ABI id the table does not
  define, or an evidence version the manifest does not name, is a mismatch).
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from typing import Any, Dict, Mapping, Optional, Sequence, Tuple

from scripts.function_tracer_pcode.authority.contracts import authority_digest

RESEARCH_PREMISE_MANIFEST_SCHEMA = "research-premise-manifest-v1"

#: Premise statements without an owning module (plan v2 §3.1, D9, D11).  Change
#: the version whenever the statement changes.
ALLOWED_DIFFERENCES_VERSION = "allowed-differences-v1"  # FP rounding/contraction, unspecified return bits, placement, NaN payload
INPUT_DOMAIN_VERSION = "input-domain-declared-type-minus-ub-v1"  # D9: per function, declared-type values without UB
FP_COMPARISON_CONTRACT_VERSION = "fp-comparison-d11-v1"  # D11: bit comparison, ±0 only when both sets are single, NaN never compared
OBSERVED_BEHAVIOUR_VERSION = "observed-return-value-v1"  # v2 §3.1: the return value of a normal return only


def jvm_ghidra_version() -> str:
    """The version of the Ghidra application running in this process's JVM
    (``unavailable`` without a started JVM).  Compared, never recorded as the
    manifest's component."""
    try:
        import jpype  # noqa: F401
    except ImportError:
        return UNAVAILABLE
    try:
        if not jpype.isJVMStarted():
            return UNAVAILABLE
        from scripts.function_tracer_pcode.ghidra.concrete_executor import PcodeEmulatorExecutor

        return str(PcodeEmulatorExecutor._ghidra_version())
    except (ImportError, AttributeError, RuntimeError):
        return UNAVAILABLE


def _abi_models() -> Tuple[Any, ...]:
    from scripts.function_tracer_pcode.concrete import abi

    return tuple(sorted(
        (value for value in vars(abi).values() if type(value) is abi.AbiModel),
        key=lambda model: model.abi_id.value,
    ))


def _abi_models_digest() -> str:
    return authority_digest([repr(model) for model in _abi_models()])


def _abi_model_ids() -> str:
    return ",".join(model.abi_id.value for model in _abi_models())


#: The manifest component each E3 evidence version (``core.versions``) must equal.
EVIDENCE_VERSION_COMPONENTS: Mapping[str, str] = {
    "adapter": "concrete.adapter",
    "executor": "pcode.executor",
    "ghidra": "pcode.ghidra",
    "input_candidate": "concrete.input_candidate",
    "input_validity": "ub.input_validity",
    "observation_claim": "observation.claim",
    "ub_monitor_table": "ub.monitor_table",
}

#: The value of a component the process could not read (e.g. no JVM).  A manifest
#: holding it is recorded but not consistent (the contract says so).
UNAVAILABLE = "unavailable"


@dataclass(frozen=True)
class ResearchPremiseManifest:
    """The named, versioned common premises and their digest."""

    components: Tuple[Tuple[str, str], ...]
    digest: str

    def to_json(self) -> Dict[str, Any]:
        return {
            "schema": RESEARCH_PREMISE_MANIFEST_SCHEMA,
            "components": {name: version for name, version in self.components},
            "digest": self.digest,
        }


def build_research_premise_manifest(*, ghidra_version: str) -> ResearchPremiseManifest:
    """The manifest for ``ghidra_version`` (pure but for the version constants it reads)."""

    from scripts.function_tracer_pcode.authority.decision.not_eq_contract import NOT_EQ_CONTRACT_VERSION
    from scripts.function_tracer_pcode.concrete.input_candidate import INPUT_CANDIDATE_VERSION
    from scripts.function_tracer_pcode.concrete.input_validity import INPUT_VALIDITY_VERSION
    from scripts.function_tracer_pcode.concrete.observation_claim import OBSERVATION_CLAIM_VERSION
    from scripts.function_tracer_pcode.concrete.ub_monitor import UB_MONITOR_TABLE_VERSION
    from scripts.function_tracer_pcode.ghidra.concrete_executor import EXECUTOR_VERSION
    from scripts.function_tracer_pcode.proof.concrete_counterexample import CONCRETE_PROOF_ADAPTER_VERSION
    from scripts.function_tracer_pcode.proof.ub.binding import UB_CONSTRAINT_BINDING_VERSION
    from scripts.function_tracer_pcode.proof.ub.constraints import UB_CONSTRAINT_BUILDER_VERSION

    if type(ghidra_version) is not str or not ghidra_version:
        raise TypeError("the manifest names the Ghidra version (or 'unavailable')")
    components = (
        ("abi.model_ids", _abi_model_ids()),
        ("abi.models", _abi_models_digest()),
        ("concrete.adapter", CONCRETE_PROOF_ADAPTER_VERSION),
        ("concrete.input_candidate", INPUT_CANDIDATE_VERSION),
        ("contract.not_eq", NOT_EQ_CONTRACT_VERSION),
        ("domain.allowed_differences", ALLOWED_DIFFERENCES_VERSION),
        ("domain.input", INPUT_DOMAIN_VERSION),
        ("observation.behaviour", OBSERVED_BEHAVIOUR_VERSION),
        ("observation.claim", OBSERVATION_CLAIM_VERSION),
        ("observation.fp_comparison", FP_COMPARISON_CONTRACT_VERSION),
        ("pcode.executor", EXECUTOR_VERSION),
        ("pcode.ghidra", ghidra_version),
        ("ub.input_validity", INPUT_VALIDITY_VERSION),
        ("ub.monitor_table", UB_MONITOR_TABLE_VERSION),
        ("ub.smt_constraint_binding", UB_CONSTRAINT_BINDING_VERSION),
        ("ub.smt_constraint_builder", UB_CONSTRAINT_BUILDER_VERSION),
    )
    return ResearchPremiseManifest(components, manifest_digest(components))


def manifest_digest(components: Sequence[Tuple[str, str]]) -> str:
    """The digest of a manifest's components (sorted by name)."""

    return authority_digest({
        "schema": RESEARCH_PREMISE_MANIFEST_SCHEMA,
        "components": [[str(name), str(version)] for name, version in sorted(components)],
    })


def validate_manifest_payload(payload: Any) -> Mapping[str, str]:
    """The strict reader of a serialized manifest: its components (``ValueError`` otherwise).

    Exact keys and schema, exactly the component names this code defines, string
    values, and the digest recomputed from the components (never taken as given).
    """

    if not isinstance(payload, Mapping) or set(payload) != {"schema", "components", "digest"}:
        raise ValueError("research premise manifest keys")
    if payload["schema"] != RESEARCH_PREMISE_MANIFEST_SCHEMA:
        raise ValueError("unknown research premise manifest schema")
    components = payload["components"]
    if not isinstance(components, Mapping) or tuple(sorted(components)) != tuple(sorted(manifest_component_names())):
        raise ValueError("research premise manifest components")
    if any(type(value) is not str or not value for value in components.values()):
        raise ValueError("research premise manifest component values")
    if manifest_digest(tuple(components.items())) != payload["digest"]:
        raise ValueError("research premise manifest digest")
    return dict(components)


def manifest_consistency(
    components: Mapping[str, str],
    *,
    evidence_versions: Optional[Mapping[str, Any]] = None,
    abi_ids: Sequence[Any] = (),
) -> Tuple[str, Tuple[str, ...]]:
    """Whether a record's premises are the manifest's: ``("consistent" | "unavailable" | "mismatch", refs)``.

    ``unavailable`` -- a component this process could not read;
    ``mismatch`` -- an evidence version that is not the manifest's component, or an
    ABI id the manifest's ABI table does not define (``refs`` name them).
    """

    unavailable = tuple(sorted(name for name, value in components.items() if value == UNAVAILABLE))
    if unavailable:
        return "unavailable", unavailable
    mismatched = []
    if evidence_versions is not None:
        for key, component in EVIDENCE_VERSION_COMPONENTS.items():
            if evidence_versions.get(key) != components.get(component):
                mismatched.append(component)
        unknown = sorted(set(evidence_versions) - set(EVIDENCE_VERSION_COMPONENTS))
        mismatched += [f"evidence.versions.{key}" for key in unknown]
    defined = set(str(components.get("abi.model_ids", "")).split(","))
    mismatched += [f"abi_id:{abi_id}" for abi_id in abi_ids if abi_id not in defined]
    if mismatched:
        return "mismatch", tuple(mismatched)
    return "consistent", ()


@lru_cache(maxsize=1)
def production_research_premise_manifest() -> ResearchPremiseManifest:
    """The manifest of this process: the installed Ghidra version (read without a
    JVM, so caching it cannot freeze an ``unavailable`` read before the JVM starts)."""

    from scripts.function_tracer_pcode.config.settings import installed_ghidra_version

    return build_research_premise_manifest(ghidra_version=installed_ghidra_version())


def manifest_component_names() -> Tuple[str, ...]:
    return tuple(name for name, _version in build_research_premise_manifest(ghidra_version="unavailable").components)


__all__ = [
    "ALLOWED_DIFFERENCES_VERSION",
    "EVIDENCE_VERSION_COMPONENTS",
    "FP_COMPARISON_CONTRACT_VERSION",
    "INPUT_DOMAIN_VERSION",
    "OBSERVED_BEHAVIOUR_VERSION",
    "RESEARCH_PREMISE_MANIFEST_SCHEMA",
    "UNAVAILABLE",
    "ResearchPremiseManifest",
    "build_research_premise_manifest",
    "jvm_ghidra_version",
    "manifest_consistency",
    "manifest_digest",
    "manifest_component_names",
    "production_research_premise_manifest",
    "validate_manifest_payload",
]

