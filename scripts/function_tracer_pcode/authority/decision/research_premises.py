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
* The Ghidra version is read from the running application once per process
  (``unavailable`` without a JVM: unit tests).
* The manifest is **recorded**, not yet bound into the execution identity: E6
  (identity v7) binds it.  Nothing here is a decision input.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from typing import Any, Dict, Tuple

from scripts.function_tracer_pcode.authority.contracts import authority_digest

RESEARCH_PREMISE_MANIFEST_SCHEMA = "research-premise-manifest-v1"

#: Premise statements without an owning module (plan v2 §3.1, D9, D11).  Change
#: the version whenever the statement changes.
ALLOWED_DIFFERENCES_VERSION = "allowed-differences-v1"  # FP rounding/contraction, unspecified return bits, placement, NaN payload
INPUT_DOMAIN_VERSION = "input-domain-declared-type-minus-ub-v1"  # D9: per function, declared-type values without UB
FP_COMPARISON_CONTRACT_VERSION = "fp-comparison-d11-v1"  # D11: bit comparison, ±0 only when both sets are single, NaN never compared
OBSERVED_BEHAVIOUR_VERSION = "observed-return-value-v1"  # v2 §3.1: the return value of a normal return only


def _ghidra_version() -> str:
    try:
        import jpype  # noqa: F401
    except ImportError:
        return "unavailable"
    try:
        if not jpype.isJVMStarted():
            return "unavailable"
        from scripts.function_tracer_pcode.ghidra.concrete_executor import PcodeEmulatorExecutor

        return str(PcodeEmulatorExecutor._ghidra_version())
    except (ImportError, AttributeError, RuntimeError):
        return "unavailable"


def _abi_models_digest() -> str:
    from scripts.function_tracer_pcode.concrete import abi

    models = sorted(
        (value for value in vars(abi).values() if type(value) is abi.AbiModel),
        key=lambda model: model.abi_id.value,
    )
    return authority_digest([repr(model) for model in models])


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
        ("abi.models", _abi_models_digest()),
        ("concrete.adapter", CONCRETE_PROOF_ADAPTER_VERSION),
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
    digest = authority_digest({
        "schema": RESEARCH_PREMISE_MANIFEST_SCHEMA,
        "components": [[name, version] for name, version in components],
    })
    return ResearchPremiseManifest(components, digest)


@lru_cache(maxsize=1)
def production_research_premise_manifest() -> ResearchPremiseManifest:
    """The manifest of this process (the Ghidra version is read once)."""

    return build_research_premise_manifest(ghidra_version=_ghidra_version())


def manifest_component_names() -> Tuple[str, ...]:
    return tuple(name for name, _version in build_research_premise_manifest(ghidra_version="unavailable").components)


__all__ = [
    "ALLOWED_DIFFERENCES_VERSION",
    "FP_COMPARISON_CONTRACT_VERSION",
    "INPUT_DOMAIN_VERSION",
    "OBSERVED_BEHAVIOUR_VERSION",
    "RESEARCH_PREMISE_MANIFEST_SCHEMA",
    "ResearchPremiseManifest",
    "build_research_premise_manifest",
    "manifest_component_names",
    "production_research_premise_manifest",
]

