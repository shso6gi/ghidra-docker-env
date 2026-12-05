# -*- coding: utf-8 -*-
"""Metamorphic replays of a recorded concrete pair (Issue #325 E4, the third verification layer).

A guard declaration says "a concrete difference does not rely on what this
obligation guarantees".  The static boundary test checks that no concrete
producer *creates* a handle of the guarded kind; that alone does not show the
absence of an indirect dependence (through a type hypothesis, a re-analysis, or
analysis state shared with the obligation's producer).  These replays show it
on the production path:

1. the recorded pair runs through the whole production path (``replay_recorded_pair``)
   with one **perturbation** applied in this child process -- a change to the
   upstream analysis or to the producer of a declared obligation, never to the
   concrete producer itself;
2. the analyses the concrete adapter received are captured at the production
   boundary (``checker.concrete_replay.open_concrete_subjects``), together with
   the facts the concrete proof reads of them (``concrete_side_facts``: input
   storage, return location, return class, entry, signature hypotheses);
3. the evidence is produced again on those analyses with the **pinned** input:
   the argument vector of the unperturbed run's confirmed difference
   (``ArgumentVectorCandidate``), so a different SMT witness cannot hide or fake
   a change.  The executors answer from the recording: a run the recording
   does not hold is reported as a missing access (a detected dependence).

The worker reports observations only; the parent test decides.  Monkeypatching
happens here, in test code, in the child process (no production injection point).

Usage (child process)::

    python3 -B -m scripts.function_tracer_pcode.tests.fixtures.pcode.concrete_metamorphic \\
        --case-dir <fixture> --case-id <id> --perturbation <name> [--pin <values json>] --output <report>

Positive controls show the replays can see a dependence: within one run, the
pinned input on a retry phase's base analysis (no signature hypothesis) and on
the final analysis (with it) differ in the reliance (``TYPE_HYPOTHESIS``); and an
analysis whose parameter storage changed upstream (``parameter_storage_shift``)
does not reproduce the evidence.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from dataclasses import replace
from pathlib import Path
from typing import Any, Callable, Dict, List, Mapping, Optional

REPO_ROOT = Path(__file__).resolve().parents[5]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.function_tracer_pcode.tests.fixtures.pcode.replay import (  # noqa: E402
    SimplePatcher,
    replay_recorded_pair,
)

METAMORPHIC_REPORT_SCHEMA = "concrete-metamorphic-report-v1"

#: The analysis-level SAT-unsafety facts the SAT-safety producer reads
#: (``FunctionReturnAnalysis.get_decisive_sat_unsafety_reasons``): each one, in
#: production, makes the symbolic counterexample unsafe for a different reason.
SAT_UNSAFETY_FACTS = (
    "unresolved_return_value",
    "symbolic_post_state_reads",
    "memory_read_alias_unresolved",
    "overlapping_unconditional_returns",
    "incomplete_control_flow",
    "unsupported_call_effect_summary",
    "indirect_control_flow_unresolved",
)


# ---------------------------------------------------------------- perturbations


def _none(patcher: SimplePatcher, capture: "Capture") -> None:
    """The unperturbed production path."""


def _sat_unsafety_facts(patcher: SimplePatcher, capture: "Capture") -> None:
    """SAT-safety (declared, ``SMT_MODEL_REALIZABILITY``): the SAT-safety producer
    collects every analysis-level SAT-unsafety fact for both sides
    (``CheckStrategy._collect_decisive_sat_unsafety_reasons``, the one place the
    strategies read them).  The obligation's producer sees a wider set of reasons
    why the symbolic counterexample may not be real; the analyses are not touched
    (the analysis class itself is not patched: its JSON audit forbids it)."""
    from scripts.function_tracer_pcode.proof.strategies.base import CheckStrategy

    original = CheckStrategy._collect_decisive_sat_unsafety_reasons

    def widened(self, analysis1, analysis2):
        reasons = list(original(self, analysis1, analysis2))
        for label in ("function1", "function2"):
            for reason in SAT_UNSAFETY_FACTS:
                if f"{label}:{reason}" not in reasons:
                    reasons.append(f"{label}:{reason}")
        return reasons

    patcher.setattr(CheckStrategy, "_collect_decisive_sat_unsafety_reasons", widened)


def _sat_replay_type(patcher: SimplePatcher, capture: "Capture") -> None:
    """SAT-safety (declared): every SAT-unsafety evidence ref resolves as a
    replay ref, so the SAT-safety producer emits ``counterexample_replay_unproven``
    rows instead of ``counterexample_analysis_safety_unproven`` (the blocker's
    resolution type changes; the AC11 declaration of the replay reason is what
    keeps such a row from blocking a concrete difference)."""
    from scripts.function_tracer_pcode.proof import sat_safety_resolution
    from scripts.function_tracer_pcode.proof.sat_safety_resolution import SatSafetyResolution

    patcher.setattr(sat_safety_resolution, "sat_safety_ref_resolution", lambda ref: SatSafetyResolution.REPLAY)


def _parameter_storage_shift(patcher: SimplePatcher, capture: "Capture") -> None:
    """Positive control (``PARAMETER_STORAGE``): the analysis handed to the concrete
    adapter records its first parameter one byte narrower (an upstream analysis
    that recovered a different storage).  The replay must see it."""

    def shift(analysis: Any) -> Any:
        parameters = [dict(item) for item in (getattr(analysis, "parameters", None) or ())]
        for item in parameters:
            size = item.get("size")
            if type(size) is int and size > 1:
                item["size"] = size - 1
                break
        return analysis.semantic_successor(parameters=parameters)

    capture.analysis_transform = shift


#: The loop-summary fallback reasons the pairwise comparator returns, by the
#: reason the loop domain maps them to (``authority.domains.loop_recurrence``).
LOOP_EXACT_FALLBACK = "counted_loop_summary_expression_proof_missing"
LOOP_STRUCTURE_FALLBACK = "loop_summary_shape_mismatch"


def _recurrence_proposal_altered(patcher: SimplePatcher, capture: "Capture") -> None:
    """Loop (declared, ``LOOP_SUMMARY_VALIDITY``): the structural recurrence
    summarizer proposes a **different closed form** -- every proposed return
    value is offset by one.  The proposal stays quarantined (nothing validates
    it), so ``recurrence_proposal_validation_unproven`` still names a proposal,
    now another one (another digest).  What the obligation guarantees -- that
    the proposed summary is the loop's value -- is false for the altered one;
    a concrete difference that relied on it would change."""
    from scripts.function_tracer_pcode.analysis.recurrence.summarizer import StructuralRecurrenceSummarizer
    from scripts.function_tracer_pcode.core.expression import Expression

    original = StructuralRecurrenceSummarizer.try_summarize_function

    def altered(self, function, high_function, analysis):
        summary = original(self, function, high_function, analysis)
        if summary is None:
            return None
        returns, note = summary
        shifted = []
        for item in returns:
            value = item.value
            size = int(getattr(value, "size", 0) or 4)
            offset = Expression.binary_op("INT_ADD", value, Expression.constant(1, size=size))
            offset.size = size
            shifted.append(replace(item, value=offset))
        capture.notes.append(f"recurrence_proposal_altered:{len(shifted)}")
        return shifted, note

    patcher.setattr(StructuralRecurrenceSummarizer, "try_summarize_function", altered)


def _loop_relation_retyped(target: str) -> Callable[[SimplePatcher, "Capture"], None]:
    def perturb(patcher: SimplePatcher, capture: "Capture") -> None:
        """Loop (``loop_exact_summary_relation_unproven`` declared,
        ``loop_summary_structure_correspondence_unproven`` not): the pairwise
        comparator of two loop summaries reports every unproven relation as one
        fallback reason, so the loop rows change type (exact relation vs
        structural correspondence).  The analyses are not touched."""
        from scripts.function_tracer_pcode.proof.strategies.pairwise import PairwiseStrategy

        original = PairwiseStrategy._loop_summary_safe_fallback_reason_for_values

        def retyped(self, left, right, **kwargs):
            reason = original(self, left, right, **kwargs)
            if reason is None:
                return None
            capture.notes.append(f"{reason}->{target}")
            return target

        patcher.setattr(PairwiseStrategy, "_loop_summary_safe_fallback_reason_for_values", retyped)

    return perturb


def _call_eligibility_widened(patcher: SimplePatcher, capture: "Capture") -> None:
    """Call-effect (``pure_call_semantics_unproven`` declared): every Phase 2 direct
    call obligation is ineligible for one more reason -- its callee is not a total,
    trap-free scalar function (``callee_not_total_trap_free_scalar_effect``, a
    ``pure_call_semantics_unproven`` code).  The producer of the call-semantics rows
    sees a callee it cannot model as a value function; the analyses are not touched."""
    from scripts.function_tracer_pcode.proof.call_effect import obligations

    original = obligations._phase2_direct_call_eligibility
    extra = "callee_not_total_trap_free_scalar_effect"

    def widened(obligation, left_by_id, right_by_id):
        eligibility = original(obligation, left_by_id, right_by_id)
        blockers = tuple(getattr(eligibility, "blockers", ()) or ())
        if extra in blockers:
            return eligibility
        capture.notes.append("call_eligibility_widened")
        return replace(eligibility, status="ineligible", blockers=blockers + (extra,))

    patcher.setattr(obligations, "_phase2_direct_call_eligibility", widened)


PERTURBATIONS: Mapping[str, Callable[[SimplePatcher, "Capture"], None]] = {
    "none": _none,
    "sat_unsafety_facts": _sat_unsafety_facts,
    "sat_replay_type": _sat_replay_type,
    "parameter_storage_shift": _parameter_storage_shift,
    "recurrence_proposal_altered": _recurrence_proposal_altered,
    "loop_relation_as_exact": _loop_relation_retyped(LOOP_EXACT_FALLBACK),
    "loop_relation_as_structure": _loop_relation_retyped(LOOP_STRUCTURE_FALLBACK),
    "call_eligibility_widened": _call_eligibility_widened,
}


# ---------------------------------------------------------------- capture


class Capture:
    """The production boundary between the analyses and the concrete proof."""

    def __init__(self) -> None:
        self.calls: List[Dict[str, Any]] = []
        self.phase_entries: List[Any] = []
        self.analysis_transform: Optional[Callable[[Any], Any]] = None
        #: what a perturbation did (that it reached its producer at all)
        self.notes: List[str] = []

    def install(self, patcher: SimplePatcher) -> None:
        from scripts.function_tracer_pcode.checker import concrete_replay
        from scripts.function_tracer_pcode.checker.phases.handler import PhaseHandler

        execute_phase = PhaseHandler.execute_phase
        phase_entries = self.phase_entries

        def recording_phase(handler, phase_spec, ctx, *args, **kwargs):
            # the analyses each phase starts from (a retry phase's base analysis)
            if getattr(ctx, "analysis1", None) is not None and getattr(ctx, "analysis2", None) is not None:
                phase_entries.append((phase_spec.phase_id.value, (ctx.analysis1, ctx.analysis2)))
            return execute_phase(handler, phase_spec, ctx, *args, **kwargs)

        patcher.setattr(PhaseHandler, "execute_phase", recording_phase)
        original = concrete_replay.open_concrete_subjects

        def capturing(programs, analyses, options, observation_inputs=None):
            if self.analysis_transform is not None:
                analyses = tuple(self.analysis_transform(analysis) for analysis in analyses)
            self.calls.append({
                "programs": programs, "analyses": tuple(analyses), "options": options,
                "observation_inputs": observation_inputs, "original": original,
            })
            return original(programs, analyses, options, observation_inputs)

        patcher.setattr(concrete_replay, "open_concrete_subjects", capturing)


def _digest(value: Any) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":"), default=repr)
    return hashlib.sha256(encoded.encode("utf-8")).hexdigest()


def analysis_surface(analyses: Any) -> List[Mapping[str, Any]]:
    """What the concrete proof reads of each side's analysis (``concrete_side_facts``),
    plus the entry and the signature hypotheses the facts' provenance names."""
    from scripts.function_tracer_pcode.checker.concrete_replay import _entry, concrete_side_facts
    from scripts.function_tracer_pcode.core.fact_reliance import FactSide

    surface = []
    for analysis, side in zip(analyses, (FactSide.LEFT, FactSide.RIGHT)):
        facts = concrete_side_facts(analysis, side, None)
        record = {
            "entry": _entry(analysis),
            "parameters": json.loads(json.dumps(list(facts.parameters.value), sort_keys=True, default=repr)),
            "return_location": json.loads(json.dumps(facts.return_location.value, sort_keys=True, default=repr)),
            "return_value_class": dict(facts.return_value_class.value),
            "signature_hypotheses": json.loads(json.dumps(
                list(getattr(analysis, "signature_hypotheses", None) or ()), sort_keys=True, default=repr,
            )),
        }
        record["digest"] = _digest(record)
        surface.append(record)
    return surface


def comparable_core(core: Mapping[str, Any]) -> Mapping[str, Any]:
    """The evidence core without the members a metamorphic comparison must not read:
    the observation's ``evidence_digest`` (#338, not a semantic identity) in the
    observation and in the observation premises."""
    core = json.loads(json.dumps(core))
    observation = core.get("observation")
    if isinstance(observation, dict):
        observation.pop("evidence_digest", None)
    for premise in core.get("premises") or ():
        payload = premise.get("payload") if isinstance(premise, dict) else None
        if isinstance(payload, dict):
            payload.pop("evidence_digest", None)
    return core


#: The members of the observation premise and the observation that record the
#: evidence level of an assumed element: they read the observation inputs (which
#: return-width proofs completed, Issue #327), not the runs.
OBSERVATION_RECORD_KIND = "CONCRETE_RETURN_OBSERVATION"


def evidence_parts(core: Mapping[str, Any]) -> Mapping[str, Any]:
    """The evidence split by what each part is a function of.

    * ``semantic``: the runs and what they rest on -- the input (bound images,
      values), the requests, the observed values and the compared range, the
      sides, determinism, input validity, the monitor record, the versions, the
      reliance closure, and every premise except the observation's.
    * ``observation``: the observation classification and its premise (their
      assumed elements' evidence levels also read the observation inputs).
    """
    core = comparable_core(core)
    premises = [item for item in core.get("premises") or () if isinstance(item, dict)]
    semantic = {key: value for key, value in core.items() if key not in ("observation", "premises")}
    semantic["premises"] = [item for item in premises if item.get("kind") != OBSERVATION_RECORD_KIND]
    observation = {
        "observation": core.get("observation"),
        "premises": [item for item in premises if item.get("kind") == OBSERVATION_RECORD_KIND],
    }
    return {
        "semantic": semantic, "semantic_digest": _digest(semantic),
        "observation": observation, "observation_digest": _digest(observation),
    }


def pinned_evidence(call: Mapping[str, Any], values: List[int], analyses: Any = None) -> Mapping[str, Any]:
    """Produce the evidence again with the pinned argument vector, on the captured
    analyses (or on ``analyses``: another analysis pair of the same run)."""
    from scripts.function_tracer_pcode.concrete.input_candidate import (
        ArgumentVectorCandidate,
        InputOrigin,
    )
    from scripts.function_tracer_pcode.proof.concrete_counterexample import produce_concrete_evidence

    options = call["options"]
    analyses = call["analyses"] if analyses is None else analyses
    try:
        subjects = call["original"](call["programs"], analyses, options, call["observation_inputs"])
        artifact = produce_concrete_evidence(
            (ArgumentVectorCandidate(InputOrigin.EVALUATION_HARNESS, tuple(values), {"metamorphic": "pinned"}),),
            subjects,
            budget_seconds=float(options.budget_seconds),
            step_limit=int(options.step_limit),
        )
    except Exception as exc:  # a run outside the recording, a refused side: a detected change
        return {"status": "failed", "error": f"{type(exc).__name__}: {exc}"[:500]}
    evidence = getattr(artifact, "evidence", None)
    if not artifact.decisive or evidence is None:
        return {
            "status": "not_confirmed",
            "plan": artifact.plan,
            "non_decisive_reasons": list(artifact.non_decisive_reasons),
            "replay_statuses": [replay.get("status") for replay in artifact.replays if isinstance(replay, Mapping)],
        }
    core = comparable_core(evidence.core)
    return {"status": "confirmed", "core": core, "core_digest": _digest(core), **evidence_parts(core)}


def _surface_key(surface: List[Mapping[str, Any]]) -> str:
    return "+".join(item["digest"] for item in surface)


def run(case_dir: Path, *, case_id: str, perturbation: str, pin: Optional[List[int]]) -> Dict[str, Any]:
    left = json.loads((case_dir / "left.json").read_text(encoding="utf-8"))
    right = json.loads((case_dir / "right.json").read_text(encoding="utf-8"))
    recording = json.loads((case_dir / "concrete.json").read_text(encoding="utf-8"))
    patcher = SimplePatcher()
    capture = Capture()
    PERTURBATIONS[perturbation](patcher, capture)
    capture.install(patcher)
    started = time.monotonic()
    outcome = replay_recorded_pair(
        left, right, case_id=f"{case_id}-mm-{perturbation}", monkeypatch=patcher,
        concrete_recording=recording,
    )
    payload = outcome.payload or {}
    column = payload.get("conditional_concrete_evidence")
    core = column.get("core") if isinstance(column, Mapping) else None
    last = capture.calls[-1] if capture.calls else None
    report: Dict[str, Any] = {
        "schema": METAMORPHIC_REPORT_SCHEMA,
        "case_id": case_id,
        "perturbation": perturbation,
        "seconds": None,
        "failure": None if outcome.failure is None else f"{type(outcome.failure).__name__}: {outcome.failure}"[:500],
        "missing_accesses": {
            side: [list(access.as_tuple()) for access in program.missing_accesses]
            for side, program in (("left", outcome.left), ("right", outcome.right))
        },
        "final_outcome": payload.get("final_outcome"),
        "conditional_outcome": payload.get("conditional_outcome"),
        "active_rows": [
            {key: row.get(key) for key in ("cause_id", "reason_id", "decision_effect")}
            for row in payload.get("c_active_base") or () if isinstance(row, Mapping)
        ],
        "conditional_obligation_scope": payload.get("conditional_obligation_scope"),
        "lane": (payload.get("diagnostics") or {}).get("conditional_lane"),
        "production_evidence": None if core is None else {
            "core": comparable_core(core), "input_values": list((core.get("difference") or {}).get("input", {}).get("values") or ()),
        },
        "adapter_calls": len(capture.calls),
        "perturbation_notes": sorted(set(capture.notes)),
        "perturbation_note_count": len(capture.notes),
        "analysis_surface": None if last is None else analysis_surface(last["analyses"]),
        "pinned": None,
    }
    report["observation_inputs_digest"] = None if last is None else _digest(last["observation_inputs"])
    report["phase_entries"] = []
    if pin is None and report["production_evidence"] is not None:
        # the unperturbed run pins its own confirmed input
        pin = report["production_evidence"]["input_values"]
    report["pin"] = pin
    if last is not None and pin is not None:
        report["pinned"] = pinned_evidence(last, pin)
        # every other analysis pair the run went through (a retry phase's base): the same
        # pinned input on it, so runs that ended on different analyses can be compared on
        # the analysis they share
        seen = {_surface_key(report["analysis_surface"])}
        for phase, analyses in capture.phase_entries:
            surface = analysis_surface(analyses)
            key = _surface_key(surface)
            if key in seen:
                continue
            seen.add(key)
            report["phase_entries"].append({
                "phase": phase, "analysis_surface": surface, "pinned": pinned_evidence(last, pin, analyses),
            })
    report["seconds"] = time.monotonic() - started
    return report


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case-dir", required=True)
    parser.add_argument("--case-id", required=True)
    parser.add_argument("--perturbation", required=True, choices=sorted(PERTURBATIONS))
    parser.add_argument("--pin", default=None,
                        help="the argument vector to pin (JSON list of ints; default: the run's own confirmed input)")
    parser.add_argument("--output", required=True)
    args = parser.parse_args(argv)
    pin = json.loads(args.pin) if args.pin else None
    report = run(Path(args.case_dir), case_id=args.case_id, perturbation=args.perturbation, pin=pin)
    Path(args.output).write_text(json.dumps(report, ensure_ascii=False, sort_keys=True), encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
