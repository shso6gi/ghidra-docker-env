"""Issue #344 (E5 PR-B, AC 15): the recorded concrete pairs through the production path with promotion on.

Every fixture under ``tests/fixtures/pcode_concrete`` is replayed twice -- off (as
recorded) and on -- by the production path (``replay_worker --concrete``: the
production connector, ``ReturnAnalyzer``, R before the decision, the promotion
judgment after the seal, the conditional lane, the canonical bundle built and
validated by its replay).  On, no pair is promoted; the decision, the conditional
column and the reasons are the off ones; and the refusal names exactly the
conditions this contract version cannot yet establish for the pair.  A pair with
no decisive concrete evidence is not judged at all.

Issue #348: the manifest's Ghidra component is the *installed* version (read from
``application.properties``, no JVM), so the replays run against a pinned installation
(``INSTALLED_GHIDRA``, the version the recorded evidence names): the result does not
depend on whether the host has Ghidra.  ``PREMISE_MANIFEST_CONSISTENT`` is then
established (the evidence's versions are the manifest's).

Issue #348 PR-B: the replays run under the binding a runner launches the pair with
(``--execution-binding runner``: the expected digest from ``runner_concrete_policy``, the
pair's own binding checked against it as the child checks it, and the recording's Ghidra
compared with the installed one).  ``PREMISE_MANIFEST_IN_IDENTITY`` is then established,
so it is the **only** condition that leaves the refusal: every pair is still REFUSED, for
every other condition it named before.  A replay without a binding names it again
(``NO_EXECUTION_BINDING``).  A control replays one pair with no installation, where the
component is ``unavailable``: consistency is refused, and a child would refuse the
binding, so it runs without one (fail closed on both).  Needs the z3 CLI,
like the recorded corpus (fails, never skips).
"""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
from pathlib import Path

import pytest

from scripts.function_tracer_pcode.tests.fixtures.pcode.replay_validation import run_replay_worker

pytestmark = pytest.mark.recorded_replay

FIXTURES = Path(__file__).resolve().parents[1] / "fixtures" / "pcode_concrete"
WORKER = "scripts.function_tracer_pcode.tests.fixtures.pcode.replay_worker"
BUDGET_SECONDS = 600

#: the installed Ghidra version the replays run against (the recorded evidence's version)
INSTALLED_GHIDRA = "12.0.1"

#: what every refusal of contract v1 names (no production means yet)
ALWAYS_MISSING = {
    "DECLARATIONS_ADMITTED_FOR_MAIN", "INPUT_SOURCE_VALID", "INPUT_SURFACE_VERIFIED",
    "OBSERVATION_VERIFIED_RANGE", "RELIANCE_FOUR_LAYERS",
}
#: what a refusal named before Issue #348 PR-B in addition (no binding to assess it from)
IDENTITY = "PREMISE_MANIFEST_IN_IDENTITY"


@pytest.fixture
def installed_ghidra(tmp_path, monkeypatch):
    """Pin the installation the replay worker reads (it inherits the environment)."""
    install = tmp_path / "ghidra"
    (install / "Ghidra").mkdir(parents=True)
    (install / "Ghidra" / "application.properties").write_text(
        f"application.version={INSTALLED_GHIDRA}\n", encoding="utf-8",
    )
    monkeypatch.setenv("GHIDRA_INSTALL_DIR", str(install))
    return install
#: case -> the judgment on (``None``: nothing judged) and the conditions it names beyond ALWAYS_MISSING
EXPECTED = {
    "barthe_f_N_B8_O_B1": None,
    "factorial_factorial_N_B11_O_B9": {"NO_OPEN_HAZARD"},
    "loop5_f_N_B1_O_B1": set(),
    "loopmult10_foo_N_B10_O_B10": {"NO_OPEN_HAZARD", "RELIANCE_CLOSED"},
    "loopmult10_foo_N_B1_O_B1": set(),
}


def _replay(case: str, setting: str, binding: str = "runner") -> dict:
    with tempfile.TemporaryDirectory(prefix="recorded-promotion-") as work:
        output = Path(work) / "report.json"
        returncode, stdout, stderr = run_replay_worker(
            [sys.executable, "-B", "-m", WORKER, "--case-dir", str(FIXTURES / case), "--case-id", case,
             "--variant", f"promotion-{setting}", "--output", str(output), "--concrete",
             "--main-promotion", setting, "--execution-binding", binding],
            case_id=case, variant=f"promotion-{setting}", budget_seconds=BUDGET_SECONDS,
        )
        assert returncode == 0 and output.is_file(), (stdout[-4000:], stderr[-4000:])
        return json.loads(output.read_text(encoding="utf-8"))


def test_the_fixture_set_is_the_recorded_one():
    assert sorted(path.name for path in FIXTURES.iterdir() if path.is_dir()) == sorted(EXPECTED)


@pytest.mark.parametrize("case", sorted(EXPECTED))
def test_promotion_on_promotes_no_recorded_pair_and_names_its_refusal(case, installed_ghidra):
    if shutil.which("z3") is None:
        raise AssertionError("the recorded promotion replay needs the z3 CLI on PATH")
    off, on = _replay(case, "off"), _replay(case, "on")
    assert off["failure"] is None and on["failure"] is None
    off_payload, on_payload = off["payload"], on["payload"]
    for key in ("final_outcome", "conditional_outcome", "is_equivalent"):
        assert on_payload.get(key) == off_payload.get(key), key
    assert [r.get("reason_id") for r in on_payload.get("unknown_reasons") or ()] == [
        r.get("reason_id") for r in off_payload.get("unknown_reasons") or ()
    ]
    assert on_payload["final_outcome"] == "UNKNOWN"
    assert "concrete_promotion" not in off_payload["diagnostics"]
    promotion = on_payload["diagnostics"]["concrete_promotion"]
    assert promotion["setting"] == "on" and promotion["failure"] is None
    expected = EXPECTED[case]
    if expected is None:
        assert promotion["judgment"] is None  # no decisive record in the stream: nothing to judge
        return
    judgment = promotion["judgment"]
    assert judgment["state"] == "REFUSED" and judgment["refusal"] == "CONDITIONS_UNESTABLISHED"
    assert set(judgment["missing"]) == ALWAYS_MISSING | expected
    assert IDENTITY not in judgment["missing"]
    # the canonical bundle carries the authority the replay derived again
    bundle = on_payload["canonical_result_finalization_bundle"]
    assert bundle["concrete_promotion_authority"]["authority_digest"] == promotion["authority_digest"]
    assert "concrete_promotion_authority" not in off_payload["canonical_result_finalization_bundle"]
    for record in (on_payload.get("not_eq_contract") or {}).get("records") or ():
        if record["inputs"]["family"] == "CONCRETE_COUNTEREXAMPLE":
            assert record["lane"] == "CONDITIONAL"
            assert record["promotion"]["judgment"] == "REFUSED"
            assert record["promotion"]["authority_digest"] == promotion["authority_digest"]
        identity = {item["condition"]: item for item in record["conditions"]}[IDENTITY]
        assert (identity["state"], identity["basis"]) == ("ESTABLISHED", "MANIFEST_BOUND_IN_IDENTITY")
        assert record["inputs"]["identity_binding"]["state"] == "BOUND"


def test_without_a_binding_the_identity_condition_is_named_again(installed_ghidra):
    """The same pair with no binding: P13 is unchecked and the refusal names it again."""
    if shutil.which("z3") is None:
        raise AssertionError("the recorded promotion replay needs the z3 CLI on PATH")
    case = "loopmult10_foo_N_B1_O_B1"
    judgment = _replay(case, "on", binding="none")["payload"]["diagnostics"]["concrete_promotion"]["judgment"]
    assert set(judgment["missing"]) == ALWAYS_MISSING | EXPECTED[case] | {IDENTITY}


def test_without_an_installation_the_manifest_is_not_consistent(tmp_path, monkeypatch):
    """Control: no installation -> the Ghidra component is ``unavailable`` -> refused too."""
    if shutil.which("z3") is None:
        raise AssertionError("the recorded promotion replay needs the z3 CLI on PATH")
    monkeypatch.setenv("GHIDRA_INSTALL_DIR", str(tmp_path / "no-ghidra"))
    case = "loopmult10_foo_N_B1_O_B1"
    judgment = _replay(case, "on", binding="none")["payload"]["diagnostics"]["concrete_promotion"]["judgment"]
    assert set(judgment["missing"]) == ALWAYS_MISSING | EXPECTED[case] | {"PREMISE_MANIFEST_CONSISTENT", IDENTITY}
