# ghidra-docker-env

Validation workspace for Ghidra/PyGhidra based semantic equivalence checks.

## Container workflow

All analysis runs inside the image defined by `Dockerfile`, driven through
`docker-compose.yml`. Use git for source, scripts, manifests, and test
definitions; do not sync local runtime caches or generated outputs.

One-time setup so files written into the bind mount stay owned by you:

```bash
printf 'DOCKER_UID=%s\nDOCKER_GID=%s\n' "$(id -u)" "$(id -g)" > .env
docker compose build
```

Rebuild the image after a `git pull` whenever `Dockerfile` or
`requirements-test.txt` changed. Then:

```bash
docker compose run --rm ghidra-dev                    # interactive shell in /workspace
docker compose run --rm ghidra-dev python3 -B -m pytest scripts/function_tracer_pcode/tests/unit -q
```

The image installs:

- Ghidra 12.0.1 under `/opt/ghidra` (zip verified by SHA-256)
- Temurin JDK 21 under `/usr/lib/jvm/temurin-21-jdk-amd64`
- clang plus the GNU arm64/mips64 cross toolchains used to build EqBench
- Python dependencies from `requirements-test.txt`, the `z3` CLI, and GNU `time`

Python package versions are pinned in `requirements-test.txt`. Apt packages,
the Adoptium repository, and the Ubuntu package index are still
time-dependent; rebuild the image from the same commit before comparing long
rerun results across machines.

## Host PyGhidra Environment

The preferred runtime is the container above. If Codex or another tool must run
PyGhidra directly on the host, create a local venv on each machine instead of
copying one from another PC:

```bash
bash scripts/setup_host_pyghidra_venv.sh
```

This creates `.venv-pyghidra` and a `.venv` symlink, installs
`requirements-test.txt`, and verifies Python imports for `pyghidra` and `z3`.
Host direct PyGhidra execution also needs Ghidra and Java available through
`GHIDRA_INSTALL_DIR` / `JAVA_HOME` or repo-local ignored directories. In the
current host setup, `.local-ghidra-extract/ghidra_12.0.1_PUBLIC` and
`.local-jdk` provide those runtime paths.

Do not git-manage `.venv`, `.venv-pyghidra`, `.local-ghidra*`, or
`.local-jdk`. Delete `.venv` / `.venv-pyghidra` only when you are ready to
recreate the host venv with the setup script, or when you only use the Dev
Container.

## Target binaries

The analysis target is EqBench (`targets/EqBench/`, git-ignored; clone or copy
the benchmark tree there). Upstream is <https://github.com/shrBadihi/EqBench>,
pinned at commit `3724fce5b287cc63165028444daf904f25b0158b` and distributed
under the MIT licence (`targets/EqBench/LICENSE.md`; a copy of the licence text
and of what the checked-in fixtures derive from it is in
`scripts/function_tracer_pcode/tests/fixtures/pcode/NOTICE.md`).
`eqbench_run_all_32jobs.sh` compiles every
`Eq/newV.c` / `Eq/new.c` sample into `Eq/source/` with
`scripts/eqbench/compile_all_arm_mips.sh` (arm64/mips64 x gcc/clang x O0-O3)
before running the matrix, so no manual build step is needed. Set
`EQBENCH_BUILD_POLICY=PREBUILT_ONLY` to reuse existing binaries only.

The checker's own input is exactly the two binaries passed to `--equiv`. It
never reads files that happen to sit next to them: the `newV.c` / `new.c`
sources copied into `Eq/source/` alongside the compiled binaries are inputs to
the benchmark evaluation oracle (`scripts/eqbench/function_diff_manifest.py`,
`reporting/benchmark_validation_gate.py`), never to the semantic judgement,
its provenance, or the signed execution identity.

### Recorded P-code fixtures (Issue #109)

`scripts/function_tracer_pcode/tests/fixtures/pcode/` holds recordings of what
real Ghidra returned for a pair of EqBench binaries, so the production
`check_from_binaries` path can be replayed in CI without Ghidra.

`cases.json` describes the eight-case corpus `tests/unit/test_recorded_pairs.py`
replays; `expected/` holds one regression expectation per case (and per variant
for the byte-identical pair, which is replayed with the identity fast path both
on and off from a single fast-path-**off** recording). Each replay runs in its
own process, the way production runs one pair per process, and `budget_seconds`
is applied as a real deadline: the worker's process group is killed when it
expires, so a hung replay fails fast instead of running into the job timeout.
Both that budget and the whole-corpus `corpus_budget_seconds` (1200 s, the
Issue #109 time criterion revised on 2026-09-17, measured as the **sum** of the
replay times and never as a parallel workflow's wall clock) are test-harness
failure conditions and never become a production UNKNOWN or TIMEOUT.
`ground_truth/` holds
*references* to the semantic relation, never the relation itself: the source of
truth is `scripts/eqbench/neq_ground_truth.tsv` (reviewed, with an independent
native execution witness) plus `function_diff_manifest`'s single-source rule for
Eq samples, and `scripts/eqbench/ground_truth_conditional_compatibility.json`
for whether a relation survives a conditional proof's premises. The EqBench
directory lane (`Eq` / `Neq`) is a dataset label, not a ground truth, and never
decides a soundness violation on its own. The checker reads none of these files.

Read the binaries from a **fresh writable working root**, never from the
canonical `targets/EqBench/` checkout: the runners write `Eq/source/` into
whatever root they are pointed at, so the canonical checkout stays read-only.
The recorder enforces this — it takes the working root explicitly and refuses a
binary that lies outside it, or a working root inside the canonical checkout.

```bash
W=tmp/eqbench-work/3724fce5
[[ ! -e "$W" ]] || { echo "working root exists: $W (rm -rf it first)" >&2; exit 1; }
mkdir -p "$W/benchmarks" && cp -a targets/EqBench/benchmarks/. "$W/benchmarks/"

docker compose run --rm ghidra-dev python3 -B -m scripts.function_tracer_pcode.tests.tools.record_pcode_fixture \
  --eqbench-root /workspace/$W/benchmarks \
  --left  /workspace/$W/benchmarks/bess/bessj0/Eq/source/newV-arm64-clang-O0 \
  --right /workspace/$W/benchmarks/bess/bessj0/Eq/source/newV-arm64-clang-O1 \
  --function snippet --binary-ids B1 B2 --fixture-id bessj0_snippet_B1_B2 \
  --output-dir scripts/function_tracer_pcode/tests/fixtures/pcode/bessj0_snippet_B1_B2 \
  --work-dir tmp/record-pcode
```

`binary.eqbench_relative_path` / `sha256` describe the file that was actually
read from the working root; `eqbench.upstream_url` / `commit` come from the
canonical read-only checkout. The two are separate facts and are recorded
separately.

Recording the same input twice is byte-identical (compare with
`--compare <dir-a> <dir-b>`, which only excludes the volatile
`recorded_at_utc` / `recording_dirty` header fields). The two values Ghidra
varies per import — an object's identity hash and the program's unique ID —
are recorded as surrogates that **preserve the equality and collision relation
of the observed raw values** while replacing the values themselves; the raw
numbers never enter the fixture. A legal `hashCode()` collision between two
unequal objects survives as a collision, and a recording stops outright if
Java-equal receivers report different hashes — a contract the fixture loader
re-checks with the same implementation.

Where the replays run:

| | runs | replays |
|---|---|---|
| `unit-fast` (every PR) | the ordinary suite plus the cheap corpus contracts in `tests/unit/test_recorded_corpus_contracts.py` | none -- `-m "not recorded_replay"` **deselects** them (it does not skip them) |
| `recorded-fast` (every PR, parallel with `unit-fast`) | `tests/unit/test_recorded_pairs.py` at its default `pr_gate` tier | the 7 replays `cases.json` marks `pr_gate: true` |
| `recorded-full` (weekly, plus `workflow_dispatch`) | one replay per matrix shard, then an aggregate job | all 9, `fail-fast: false` |

Both gates and the full matrix call the same `validate_replay`, so no case is
checked less anywhere; `wood` and `barthe2big` are outside the PR gate only
because they are ~92 % of the corpus wall clock. The aggregate job replays
nothing: it reads one record per shard -- written only after that replay passed
every check, so a missing record is a hard failure, never a skip -- and applies
the completeness and budget contract from
`tests/fixtures/pcode/corpus.py`, the same function the serial run uses.

```bash
# the whole corpus locally, then the same aggregate the matrix job runs
python3 -B -m pytest scripts/function_tracer_pcode/tests/unit/test_recorded_pairs.py   --recorded-tier=full --recorded-report-dir tmp/recorded-reports
python3 -B -m scripts.function_tracer_pcode.tests.tools.recorded_corpus_aggregate   --reports-dir tmp/recorded-reports
```

**A fixture replay is not a substitute for real-binary verification.** The
recording proxy is not a Java object, so Ghidra's `isinstance` / Java static-API
paths fall back to the object-API branches during recording as well as during
replay; the fixture reproduces that recorded run, not necessarily a proxy-free
CLI run. Keep running the fixed subset on real binaries for regression evidence --
by hand, or through the `eqbench-subset` workflow described under "Running the
subset in CI" below, which is a different workflow from `recorded-full` and
runs automatically once a week (plus on demand).
`scripts/function_tracer_pcode/tests/fixtures/pcode/SCHEMA.md` documents the
format, what is recorded, the identity surrogates, and the measured determinism.

## Generated outputs

These paths are intentionally not git-managed:

- `logs/`
- `tmp/`
- `output/`
- `.venv/`, `.venv-pyghidra/`
- `.local-ghidra/`, `.local-ghidra-extract/`, `.local-jdk/`
- `targets/EqBench/`

In the current host setup, keep `.venv`, `.venv-pyghidra`,
`.local-ghidra-extract/`, and `.local-jdk/` if you want Codex or other tools to
run PyGhidra outside the container. `.local-ghidra/` is not used unless it
contains a valid `ghidraRun`; it is safe to remove when only partial license or
support files are present.

Selected validation evidence under `artifacts/` (UNKNOWN taxonomy v2 receipts,
refactor contracts, audits) is git-managed because `validation/*.py` and unit
tests depend on it.

To inspect ignored local outputs without deleting them:

```bash
bash scripts/clean_local_generated.sh
```

To remove generated logs/tmp after they are no longer needed and remove the
unused `.local-ghidra/` cache if present:

```bash
CLEAN_LOCAL_GENERATED_CONFIRM=1 bash scripts/clean_local_generated.sh
```

Required host runtime caches are preserved by default. To remove them too:

```bash
CLEAN_LOCAL_GENERATED_CONFIRM=1 CLEAN_REQUIRED_HOST_RUNTIME=1 bash scripts/clean_local_generated.sh
```

## EqBench runs

Run everything below inside the container (`docker compose run --rm ghidra-dev <command>`
or from an interactive shell). Before a long run, require a clean tree and a
passing unit suite:

```bash
git status --short
python3 -B -m pytest scripts/function_tracer_pcode/tests/unit -q
bash -n eqbench_run_all_32jobs.sh neqbench_run_all_32jobs.sh
```

Default settings for benchmark runs on this host are `PARALLEL_JOBS=32` with
resource admission disabled (`EQBENCH_RESOURCE_ADMISSION=0`); the baseline trees
under `logs/EqBench/*_current` were produced with them. Both runners record the
effective values in `run_manifest.txt`.
Pair jobs are scheduled across functions by `scripts/eqbench/pair_scheduler.sh`,
so `PARALLEL_JOBS` pairs stay in flight even when one function contributes fewer
pairs; each function's `results_summary.txt` is still written as soon as its last
pair finishes, and the run prints the peak concurrency at the end.

Full Eq matrix (results under `logs/EqBench/all_eq_matrix_current`):

```bash
PARALLEL_JOBS=32 EQBENCH_RESOURCE_ADMISSION=0 ./eqbench_run_all_32jobs.sh
# representative subset / single sample
EQBENCH_SAMPLE_FILTER='REVE/barthe2big' ./eqbench_run_all_32jobs.sh
# validate configuration without running pairs
DRY_RUN=1 ./eqbench_run_all_32jobs.sh
```

Neq same-ISA closure (results under `logs/EqBench/all_neq_same_isa_closure_current`):

```bash
PARALLEL_JOBS=32 EQBENCH_RESOURCE_ADMISSION=0 ./neqbench_run_all_32jobs.sh
```

Re-run only the pairs that ended in ERROR in both trees:

```bash
./rerun_eqbench_errors.sh
```

All runners are configured through environment variables (`PARALLEL_JOBS`,
`OUTPUT_BASE_DIR`, `EQBENCH_RUN_SCOPE`, `EQBENCH_BUILD_POLICY`,
`SKIP_COMPLETED_RESULTS`, `ERROR_ONLY_RERUN`, timeouts); see the header of each
script for the full list and defaults.

### Private authority keyset

Each run signs its pair statuses with a private key kept outside the run tree, in
the keyset `<realpath(EQBENCH_PRIVATE_AUTHORITY_ROOT)>/<keyset id>` (the keyset id
is `sha256` of the canonical `OUTPUT_BASE_DIR`, or `EQBENCH_AUTHORITY_KEYSET_ID`
for the Eq runner); the public key is written to
`OUTPUT_BASE_DIR/pair-status-verification-key.json`.

- The keyset id must be a single path component of `[A-Za-z0-9._-]` other than
  `.` and `..`, and the keyset itself must not be a symlink.
- The keyset and `OUTPUT_BASE_DIR` must be disjoint: the keyset may be neither
  `OUTPUT_BASE_DIR`, nor inside it, nor contain it. This is judged on the
  composed keyset (not on the root and the id separately), both on canonical
  paths (`//`, `..`, relative paths and symlinks are resolved first) and on the
  inodes of existing ancestors (so an alias such as a bind mount is caught too).
  A run that violates it exits 1 before writing anything.
- The keys are created, re-exported and validated only by
  `validation_materialize_pair_status_keypair` in
  `scripts/validation_matrix_common.sh`: no private key → generate the pair;
  private key only (e.g. the run tree was deleted and is being re-run) → rewrite
  the public key from it; always → validate the pair. An existing private key is
  never rewritten, and a failure exits 1 with the reason instead of a traceback.
  The supervisor / worker HMAC keys are written only by
  `validation_materialize_process_key` (a missing or empty key is written
  atomically with `umask 077`; an existing key is never rewritten).
- Several runs can point at the same keyset (a shared override, a renamed output,
  another container). The keyset directory is therefore locked (`flock` on its
  inode) while its keys are read, written and validated, and only then. A run
  that finds the keyset held waits up to `VALIDATION_KEYSET_LOCK_WAIT_SECONDS`
  (default 120) and then exits 1 with "held by another run for too long" without
  touching the keyset.
- The key writers only write under the keyset whose lock this process acquired
  and still owns. Ownership is proven against the kernel (`/proc/self/fdinfo`),
  not against a shell variable, and the keys are written through the locked
  descriptor (`/dev/fd/<fd>/<name>`), not through the keyset path. Unlock closes
  only the descriptors of the lock it acquired. Misuse returns 2 and writes or
  closes nothing. A new runner only has to follow
  `resolve → lock → materialize → unlock` (see the comment block in
  `scripts/validation_matrix_common.sh`) and must not start background jobs
  inside it.
- Known limitations: a corrupted private key that is still 32 bytes long cannot
  be detected while the public key is missing, because any 32 bytes are a valid
  Ed25519 seed; the public key is then re-exported from it. To start over, remove
  both the run tree and its keyset directory. The lock is advisory: a process that
  writes the keys without these helpers (e.g. an old checkout) is not excluded.

### Identical binary / identical function fast path

A pair whose two inputs are the same bytes and whose two function names are the
same is decided from an identity proof instead of an analysis (Issue #15). The
fast path fires only when every one of these is observed:

* the two `--binary-ids` inputs have the same `sha256` content identity, and the
  two function names are equal;
* `Program.getExecutableSHA256()` of **each** side equals **that side's** input
  sha256 (two programs agreeing with each other but not with the inputs is not
  enough);
* exactly one function of that name exists in each program;
* entry point, body range, image base, language ID and compiler spec ID are equal
  on both sides.

The proof is an artifact bound to this execution (result occurrence, execution
identity digest, both binary IDs, content identity, function name, observation
contract ID). It is emitted as the existing `EQ_CLOSURE` decisive proof, so the
outcome still comes from the one canonical decision gate; if the artifact does
not match the session, nothing is emitted and the pair is saved as a canonical
`ERROR`, never as `EQUIVALENT`. No decompiler, analyzer or solver runs when the
fast path fires.

`--no-identical-fast-path` turns the early decision off (the default is on) while
keeping the identity observation, so an unmodified run can be used as an oracle.
The result JSON carries:

* `identical_fast_path_disposition` — `{applicable, applied, reason}` (plus
  `sha_mismatch_side` when a side's sha differs), present only for pairs whose
  two inputs share one content identity and one function name;
* `decisive_proof_provenance` — `{kind, proof_artifact_digest, artifact}`, present
  only when the fast path decided the pair;
* `identical_function_identity_evidence` — `{schema, left, right}`, the identity
  observed on each side, written only after both sides' sha were checked against
  the session inputs. This is what the soundness gate reads to confirm that one
  and the same function was compared; it is deliberately **not** stored in
  `function1_identity` / `function2_identity`, which stay the per-side key that
  distinguishes one result from another (two pairs that share a byte-identical
  binary must not collapse into one result in `root_blocker_summary`). On a pair
  the fast path decided there is no analysis to derive that key from, so it is
  the observed identity scoped by the side's binary ID
  (`identical_fast_path_function_identity_v1`).

Pairs that are not identical keep their previous result JSON unchanged.

Both matrix runners take `EQBENCH_IDENTICAL_FAST_PATH` (`1` by default; `0`
passes `--no-identical-fast-path` to every pair) and record the mode in
`run_manifest.txt` as `identical_fast_path=` next to
`analysis_config_schema=eqbench-analysis-config-v3`. The flag is part of the
typed analysis config, so an ON run and an OFF run have different
`analysis_config_digest` values and neither reuses the other's pair statuses.
A run recorded before this field existed names no schema and is read as the
previous (v2) config unchanged; the soundness gate reports its mode as
`legacy_unknown` and does not guess.

### Expression size budgets (Issue #22)

Each pair process builds one `BudgetPolicy` from these environment variables
(`config/settings.EXPRESSION_BUDGET_DEFAULTS` is the only place the defaults live):

| Variable | Default | Bounds |
|---|---|---|
| `FT_EXPRESSION_NODE_BUDGET` | 16,384 | distinct nodes one MULTIEQUAL expansion may build |
| `FT_EXPANSION_CASE_BUDGET` | 1,024 | cases one MULTIEQUAL expansion may build |
| `FT_RENDER_BYTES_BUDGET` | 4 MiB | SMT text rendered for the solver |
| `FT_SERIALIZATION_BYTES_BUDGET` | 64 MiB | JSON bytes of one analysis representation / the whole result |
| `FT_SERIALIZATION_NODE_BUDGET` | 65,536 | distinct expression nodes one serialization refers to |
| `FT_ENVELOPE_HEADROOM_BYTES` | 32 MiB | part of the result budget kept for fields written after the decision |

`off` / `none` / `unlimited` / `0` disables a budget (for investigation; output
preparation is still capped by the authority contract). An unreadable value or a
value below 1 falls back to the default. An inconsistent combination (for example a
serialization budget not larger than the headroom, or a headroom too small for the
output schema) stops the process at start-up with an error naming the variables,
so no pair runs with a guessed policy.

A pair that exceeds a budget before the decision ends as `UNKNOWN` with the registered
reason `expression_size_budget_exceeded` (a pair-terminal limitation, never
`EQUIVALENT` / `NOT_EQ`). A read that receives no work budget and exceeds the fixed read
bound (4,096 entries, `core/read_limits`) is `UNKNOWN` with `analysis_budget_exceeded`
(`FixedReadBoundExceeded`, not a deadline). A failure while writing the output after
the decision is a durable `ERROR` that keeps the superseded decision receipt. The
budgets are safety bounds against exponential growth: do not lower them to turn a
`TIMEOUT` into `UNKNOWN`.

### Analysis deadline (Issue #106)

Every pair the runners start gets a cooperative analysis deadline
(`--analysis-timeout`, counted from `check_from_binaries`). A pair that reaches it
starts no further analysis or solver query and ends as `UNKNOWN` with the registered
reason `analysis_budget_exceeded` (stop state `PAIR_TERMINAL_DEADLINE`), with the
stack at the trip saved next to the pair. `PAIR_PROCESS_TIMEOUT` stays what it was:
the supervisor's wall clock, the fallback for anything that does not stop by itself
(`TIMEOUT`, exit 3).

| Variable | Default | Meaning |
|---|---|---|
| `ANALYSIS_TIMEOUT` | full runs `410`, fixed subset `110s` (`eqbench_subset.json`) | seconds (`410` or `410s`); `0` turns the deadline off |
| `ANALYSIS_TIMEOUT_MARGIN` | full runs `190`, fixed subset `130s` | positive seconds kept between the deadline and `PAIR_PROCESS_TIMEOUT` |
| `PAIR_PROCESS_TIMEOUT` | full runs `600s`, fixed subset `240s` | unchanged; **never set or raised automatically** |

With the deadline on, `ANALYSIS_TIMEOUT + ANALYSIS_TIMEOUT_MARGIN <= PAIR_PROCESS_TIMEOUT`
must hold (equality is allowed). The Eq runner, the Neq runner, the subset runner and
the CI workflow all check it with the same rule (`reporting/runner_timeout_policy.py`)
before anything is compiled or scheduled, `DRY_RUN=1` included; a violation, another
unit (`5m`), a sign, an exponent, a zero margin, or a value the pair process would read
as `0` or infinity (the policy and the CLI share `core.deadline.parse_budget_seconds`)
stops the run with exit 1 and names the variables. An unset or empty variable takes the
profile's default (the fixed subset's comes from `eqbench_subset.json`). The margin
covers what a pair cut at the deadline still does before its child exits -- start-up
outside the deadline, the last stretch without a checkpoint, finalisation and output,
teardown -- plus the supervisor's stack-dump lead (SIGUSR1 before the deadline; the
SIGTERM kill-after grace comes after the deadline and is not part of it). It is measured
per profile on the supervisor's clock; the formula, the run lists and the numbers are in
`docs/profiling_timeout_pairs.md` (section 10), and
`python3 -B -m scripts.function_tracer_pcode.reporting.deadline_margin_summary <profile runs> --load-root <run> --pre-root <run> --margin <seconds> --profile-deadline <seconds> --pair-process-timeout <seconds> --machinery-commit <sha> [--population-manifest <subset json>]`
re-measures it. The verdict is `holds`, `violated` or `undetermined`
(`reporting/deadline_margin_acceptance.py`): a run that does not fit its pool, a TIMEOUT
whose kind is not established, a pair whose journal or interval is missing, or a pool
with no pair the deadline cut is `undetermined`, never a pass. "Not cut by the deadline"
is read only from the result's own `analysis_deadline` record or from a journal the
child sealed at exit (`journal_end`, no seq gap, no write failure); a readable journal
with a lost row is not evidence that no trip happened.

The effective values are recorded as `analysis_timeout` / `analysis_timeout_enabled` /
`analysis_timeout_margin` in each `run_manifest.txt` and in `subset_manifest.txt`, and
the deadline and margin are part of the analysis config identity
(`analysis_config_schema=eqbench-analysis-config-v4`, also kept in the publication
manifest's `analysis_config`), so runs with different deadlines never reuse each
other's pair statuses. `run_health_summary.txt` reports
`analysis_budget_unknown: N (deadline=a limitation=b unclassified=c); deadline_stopped_unknown=D`.
`N` is the reason count `unknown_by_reason["analysis_budget_exceeded"]` (one primary
reason per UNKNOWN result), split by stop state because the same reason id is also used
by the fixed read bound and the authority event contract. `D` counts every UNKNOWN pair
the deadline stopped, including those whose primary reason is another blocking reason.
A `TIMEOUT` is never part of `N` or `D`: it stays in `final_results`, and `timeout_kind`
tells the supervisor's wall-clock kill (`process_wall_clock`) apart from the checker's
own solver timeout (`child_solver_timeout`).

**Rollback:** `ANALYSIS_TIMEOUT=0` runs every pair without the deadline -- the pair
command is exactly the one before Issue #106 (no `--analysis-timeout` at all) -- and
such a run reads as the pre-deadline analysis config, so it can resume a tree written
before the deadline existed (`rerun_eqbench_errors.sh` passes `ANALYSIS_TIMEOUT` through
to both runners; use `ANALYSIS_TIMEOUT=0` to rerun the ERROR pairs of such a tree).

### Concrete execution setting (Issue #323)

The concrete replay of the solver's witnesses (Issue #18; conditional column only,
never the unconditional verdict) is set per run:

| Variable | Default | Meaning |
|---|---|---|
| `EQBENCH_CONCRETE_STAGES` | `witness_replay` | comma-separated stages from `concrete.stage_plan.CONCRETE_STAGES`; `none` turns concrete execution off |
| `EQBENCH_CONCRETE_BUDGET` | `60` | seconds of concrete execution per pair (never past the analysis deadline) |

The Eq, Neq and subset runners resolve both with one rule
(`reporting/runner_concrete_policy.py`, called after the deadline policy). Concrete
execution runs only inside the analysis deadline, so with `ANALYSIS_TIMEOUT=0` an
explicitly requested stage stops the run with exit 1 before anything is scheduled,
while the default degrades to no stage (`concrete_inactive_reason=no_analysis_deadline`,
with a warning). Every pair gets the CLI flags of the *effective* setting
(`--concrete-replay-budget N` or `--no-concrete-replay`). `run_manifest.txt` records the
requested and effective values (`concrete_stages_requested`, `concrete_budget_requested`,
`concrete_stages`, `concrete_budget`, `concrete_inactive_reason`); the effective stages and
budget are part of the analysis config identity, so runs with different concrete settings
never reuse each other's pair statuses. Each pair's result JSON carries the setting it
actually ran under in `diagnostics.concrete_execution_setting` (a diagnostic, never a
verdict input; ERROR results carry it too).

#### Execution identity v7 (Issue #348)

`analysis_config_schema=eqbench-analysis-config-v7` (never projected onto v6) binds, besides
the v6 stages and budget:

- the **concrete stage plan** (`concrete/stage_plan.py`, the single owner): stages in order,
  `concrete_execution_mode` (`production`: D3, the replay runs only when the main verdict
  would be UNKNOWN), `concrete_early_exit_rule`, `concrete_reserve_rule` (the reserve kept
  after the stages, #340 owns its values), `concrete_run_time_limit_seconds`,
  `concrete_step_limit`, `concrete_input_generation_rules`, and their
  `concrete_stage_plan_digest` (recomputed from the fields when read);
- `concrete_main_promotion` (the runners still refuse `on`);
- the **decision contract** (`authority/decision/decision_contract.py`):
  `concrete_decision_contract_digest` names every version and table a concrete NOT_EQ's
  evidence, contract record, promotion judgment and contradiction record depend on (the
  research premise manifest, `research_premise_manifest_digest`, with the installed Ghidra
  version read from `application.properties`; the guard registry; the requirement,
  coverage and open-hazard tables; the record schemas). A unit test scans the concrete
  modules and fails on a version constant the descriptor does not register.

The run manifest also records `execution_environment_digest` (tool versions, cgroup
limits, the evaluation wrapper's fingerprint). Every pair target
(`eqbench-pair-execution-target-v2`, `authority/decision/pair_target.py`) names the
**execution binding** derived from the v7 config (stage plan, promotion, contract) and the
environment digest. The binding is checked twice: the pair child rebuilds it from what it
actually parsed and its own descriptor before any analysis, and ends without a result (exit
78) on a mismatch, an unreadable descriptor or a JVM that is not the installed Ghidra; the
classifier reads the target once, signs that same object, and signs a resolved result only
when its `concrete_execution_binding` column (fixed bound, never truncated, on every result)
is `BOUND` to that target's binding and, for any outcome but a pre-JVM startup ERROR, its JVM
was checked (`MATCH`). A pair refused either way has no signed status, is INCOMPLETE, and is
rescheduled by a resume (the runner runs its supervisor in canonical-result mode, so a child
that ends without a valid result is never signed; only a deadline gives a signed TIMEOUT).
The evaluation report's `execution_bindings` reads each state from its own authority: the run
manifest's schema key (an unreadable v7 manifest is `manifest_invalid`), the signed status's
verified ending (`supervisor_terminal` only for a signed deadline terminal; a signed child
result without its column is `missing`; an unsigned status is `status_unverified`), the
signed target's binding (`target_other_binding`), then the column.

`PREMISE_MANIFEST_IN_IDENTITY` (P13) of the NOT_EQ contract (Issue #348 PR-B, protocol
`contract-binding-v2`): every contract record carries the binding fact of its result's own
binding column (protocol, state, binding / decision contract / premise manifest digests, the
running Ghidra's check), and P13 is `ESTABLISHED` only for a fact of this protocol that is
`BOUND`, matched the running Ghidra and names the column's own premise manifest. The
classifier signs a result only when every record's fact is its binding column's (already
joined to the target being signed); the report joins each fact again to the column, the
signed target, the config (binding, contract and manifest digests) and the signed result,
and the run manifest declares which trees carry it (`result_contract_identity_binding`).
Records of a tree written before PR-B keep `UNCHECKED` (`E6_IDENTITY_NOT_IMPLEMENTED`). The
promotion judgment (default off, refused by the runners) reads the same fact; every other
condition is unchanged, so promotion stays refused. A result with no binding at all (the CLI
by hand) records `UNCHECKED` (`NO_EXECUTION_BINDING`: no check could run); a fact that fails
a condition is `UNESTABLISHED` with that condition as its basis.

Compatibility: each protocol has its own rule, frozen in an append-only table
(`not_eq_contract.IDENTITY_ASSESSMENT_RULES`), and a record is assessed by the rule of the
protocol its fact names. A change of what establishes P13 is a new protocol with a new rule,
never an edit, so a written record is never re-interpreted by later code; a fact of an
unknown protocol is refused. Re-assessing an old record and reusing an old result are
separate: a new protocol changes the decision contract descriptor, hence the binding and the
pair target, so its results are never reused across protocols.

A v7 run reuses a pair only under its exact target: the source digest is always required
(no cross-checkout compatibility), and no function-summary or ERROR-only summary reuse. A
FULL run, and a v7 run with promotion on, another mode or a rerun manifest, is admitted only
into a fresh directory or a resume of the same identity (config, source and environment).
Trees of v6 and older stay readable by the reports and the chain verifier but are never
reused by a v7 run.

`python3 -B -m scripts.function_tracer_pcode.reporting.concrete_evaluation --baseline <OFF
tree> --treatment <ON tree> [--json R] [--pairs P.tsv] [--spared S.tsv] [--allow-difference NAME ...]`
compares two such runs: it first checks that they differ only in the concrete setting
(source digest, analysis config, environment, pair set, per-pair binary sha256,
completeness; exit 4 when not comparable, unless each difference is named), then that
every pair's own record matches its tree's manifest, that the pair status and the result
JSON agree, and that each pair's concrete records agree with one another under the evidence
producer's contract (Issue #336): a pair whose producer did not start (no input, no budget,
pair terminal, ...) or stopped is a recorded state, while a lane record that is not the
producer's artifact, a published artifact a lane that ran does not carry, or an evidence
column no issued record names is a contradiction (exit 5 otherwise), and reports main and conditional transitions, Eq
false `NOT_EQ`, Neq / Neq-Core / ground-truth detection, concrete differences (pairs,
function pairs, witnesses), confirmed pairs held at conditional `UNKNOWN` per remaining
reason, the active rows a confirmed difference was not blocked by (`spared`: judged
non-applicable under the guard declarations of `authority/decision/obligation_scope.py`,
Issue #325), why a replay established nothing, and the cost against the baseline. What
blocked or spared a difference is read from the pair's own `conditional_obligation_scope`
record and, when the record names the production guard registry, rebuilt with the
authority's rule; the record, the rebuild and the conditional verdict must agree (exit 5
otherwise). `--spared` writes the tracking table of every treatment conditional `NOT_EQ` a
declared row did not block: the spared causes and their guards, the reliance, the residual
assumptions, the input's origin, values and validity level, the observation's elements and
the runs, and the pair's `change` against the baseline (`new`: the baseline's conditional
column was `UNKNOWN`; `existing`: it was `NOT_EQ` already; `new_no_baseline_conditional` /
`baseline_missing`: no baseline verdict to move). The report's `spared_against_baseline`
splits the spared pairs by the same `change`, so new and existing `NOT_EQ` are never summed.
A conditional `NOT_EQ` is never counted as a `NOT_EQ`. The formal OFF / ON
procedure is in `eval/README.md`.

Every `NOT_EQ` (main or conditional, SMT or concrete) carries a `not_eq_contract` column
(Issue #344, `authority/decision/not_eq_contract.py`): the research premise manifest, and
per NOT_EQ evidence the contract version, the input-validity level V0..V2 with the state of
the means M1..M4 (an SMT counterexample's M2 is the UB constraints bound to its formula and
never reaches V1), the observation elements, the reliance and the declarations that spared
the evidence, the residual assumptions, the open-hazard table, and each contract condition as
`ESTABLISHED` / `UNESTABLISHED` / `UNCHECKED` / `NOT_APPLICABLE` with its basis. It is a
record written after the decision, never a decision input and never a promotion. The runner
declares the contract version its code writes in the run manifest before any pair runs
(`result_contract_not_eq`), and the report (schema v5) takes the section's state from that
declaration, not from whether some pair carries a column: `PRE_CONTRACT` (no declaration, no
column), `NO_NOT_EQ`, `COMPLETE`, or a failure (`ALL_MISSING`, `PARTIAL_MISSING`,
`MALFORMED`, `INCONSISTENT`, `UNDECLARED_COLUMNS`, `UNKNOWN_VERSION`; exit 5). It re-reads
every column with the strict reader and joins each record to the pair's own objects -- the
decision and conditional receipts, the obligation scopes, the decisive receipts, the completed
counterexample replays, the evidence column and the guard registry -- recomputing the sparing
declarations and the EQ side instead of reading them from the record.

Promotion of a concrete counterexample to the main verdict (Issue #344 PR-B,
`authority/decision/not_eq_promotion.py`) is **off** by default (`--concrete-main-promotion
off`). The runners refuse `EQBENCH_CONCRETE_MAIN_PROMOTION=on` before any pair runs (exit 1):
the setting is part of the execution identity (v7, Issue #348), but that is only a
precondition; an evaluation run with it on needs the plan v2.3 §3.2 start conditions and the
user's approval, and production promotion is E7. With it on (CLI / recorded replay / unit only), the record R left in the sealed
stream is judged after the seal and before the decision: it becomes a `CONCRETE_COUNTEREXAMPLE`
receipt only when every condition the contract version requires is `ESTABLISHED` (the one
requirement set, `PROMOTION_REQUIRED_CONDITIONS`), every residual assumption is covered by
conditions that version requires and that are established (the version's own table,
`RESIDUAL_ASSUMPTION_COVERAGE_BY_VERSION`; a requirement set that drops a covering condition
leaves the assumption uncovered), and the main contract record it would need can be built and
fits its bound (checked before the decision with fixed-width stand-ins for the digests that do
not exist yet); no current production input meets them, and a failure is a refusal. If a
promoted NOT_EQ's record still cannot be attached after the decision, the receipt is superseded
by a durable ERROR (`PROMOTED_CONCRETE_CONTRACT_UNATTACHED`). A promoted receipt is an adoption
candidate; the main lane's scope decides whether it is decisive (a row spared only by a
declaration admitted for the conditional lane blocks it). The canonical bundle carries the
judgment (`concrete_promotion_authority`, only on) and its replay derives it again; the R event
keeps no `decision_effect`. An EQ closure and a concrete NOT_EQ in one lane are classified
(`authority/decision/contradiction.py`: A ERROR, B1 the EQ stands, B2 / C UNKNOWN, any check not
evaluable or premise unregistered is C). A check is compatible only when it is shown from facts
of each side's own (the EQ proof's manifest and programs, the difference inside the bits the EQ
proof compares and the verified bits at the same location, no unshared premise); contract v1 has
no evaluator of the input relation or the EQ premises at the concrete input, so every production
pair is C. Off, the conditional lane records the class and keeps ERROR. The class is a typed
record, not a lifecycle reason: the `contradiction_records` column (one per lane, joined to that
lane's receipt, whose input commits to its digest) is what traces a B2 / C UNKNOWN without an
active cause, and the evaluation report re-reads it. `NO_EQ_SIDE_EVIDENCE` is required, so in
the main lane a promoted receipt never meets an EQ closure under contract v1.

### Measurement subset

`scripts/function_tracer_pcode/reporting/eqbench_subset.json` fixes a small
Eq + Neq subset (8 Eq sources and 10 Neq sources, one function and 8 pairs each) for comparing
checker behaviour before and after a change. `eqbench_run_subset.sh` runs it
with the settings stored in the manifest (`PARALLEL_JOBS=32`,
`EQBENCH_RESOURCE_ADMISSION=0`, `EQBENCH_BUILD_POLICY=PREBUILT_ONLY`,
`PAIR_PROCESS_TIMEOUT=240s`, `ANALYSIS_TIMEOUT=110s`, `ANALYSIS_TIMEOUT_MARGIN=130s`), running the Eq half and then the Neq half (each runner
already fills `PARALLEL_JOBS` slots on its own):

```bash
OUTPUT_BASE_DIR=logs/EqBench/subset_before ./eqbench_run_subset.sh   # e.g. on main
SUBSET_BEFORE=logs/EqBench/subset_before SUBSET_ISSUE=123 SUBSET_PR=151 \
    OUTPUT_BASE_DIR=logs/EqBench/subset_after ./eqbench_run_subset.sh   # on the topic branch
# SUBSET_SCOPE=eq|neq runs one half only; env overrides (PARALLEL_JOBS, ...) win over the manifest
```

Each run writes `eq/` and `neq/` result trees plus `subset_manifest.txt`
(manifest digest, settings, elapsed seconds, and the run's own provenance:
`git_commit`, `git_dirty`, `git_dirty_files_digest`, `start_time_utc`,
`end_time_utc`, `hostname`). `SUBSET_BEFORE` names the run this one is compared
against; it is checked before the first pair starts, and the transition report
of each half plus this run's soundness gate are then saved next to the results.
Note that the subset uses a 240 s pair timeout instead of the 600 s of full
runs, so TIMEOUT counts are not comparable with the full trees.

#### Running the subset in CI (weekly, or on demand)

`.github/workflows/eqbench-subset.yml` runs the same subset against real
binaries on a GitHub-hosted runner. It compiles EqBench, imports every binary
into Ghidra and runs the solvers — about **85 minutes** on a hosted runner. That
is the most expensive thing this repository can start on its own, so it runs
**once a week** rather than on every merge, and verifies whatever is on `main`
at that moment. The job budget is `timeout-minutes: 180`.

```yaml
on:
  schedule:
    - cron: "40 5 * * 4"   # Thursdays 05:40 UTC; cron is always UTC
  workflow_dispatch:       # manual escape hatch; never automatic
```

Nothing about the run itself changed with the cadence: the same subset, the
same per-pair timeout, the same soundness gate and the same per-half benchmark
validation gate. When a particular merge needs real-binary evidence sooner than
the next scheduled run, dispatch it by hand — `workflow_dispatch` takes a ref
and the six inputs below, and is not part of the weekly budget.

The other heavy workflow, `recorded-full`, is weekly too (Mondays 03:20 UTC);
the two are on different days so they never queue against each other. The cheap
gates in `unit.yml` (`unit-fast`, `recorded-fast`) are unchanged and still run
on every pull request — `unit.yml` is the only workflow that starts itself per
push or pull request.

with
`if: github.event_name == 'workflow_dispatch' || github.event_name == 'schedule'`
on the job: the two allowed events are named rather than excluded, so a trigger
added later without thinking about this policy leaves a visibly skipped job
rather than quietly running 85 minutes of work.

**Which commit a scheduled run verifies.** A `schedule` event fixes a commit
when it fires — `GITHUB_SHA`, the default branch's head at that moment — and
`actions/checkout` with no `ref:` checks out exactly that. A step asserts
`git rev-parse HEAD` equals `GITHUB_SHA` and nothing else; it never re-fetches
the branch, because a commit landing on `main` while the runner is being handed
out would then fail a run that is doing exactly what it should. The run is of
the commit the event named, and `ci_metadata.json` records it as
`analysed_commit`. A manual dispatch keeps the ref the operator chose, for the
same reason the checkout pins no ref of its own.

The policy that only `unit.yml` runs automatically per push or pull request,
and that every other workflow starts automatically only once a week, is held
by `tests/unit/test_ci_workflow_policy.py` against the workflow files
themselves.

| input | default | used for |
|---|---|---|
| `subset_scope` | `all` | which halves run *and* which halves are verified (`eq` / `neq` / `all`) |
| `pair_process_timeout` | `240s` | `PAIR_PROCESS_TIMEOUT` for both halves |
| `identical_fast_path` | `1` | Issue #15 fast path; `0` runs the oracle path |
| `analysis_timeout` | empty (the subset manifest's `110s`) | Issue #106 analysis deadline; `0` runs without it |
| `analysis_timeout_margin` | empty (the subset manifest's `130s`) | margin checked against `pair_process_timeout` |
| `eqbench_ref` | `3724fce5b287cc63165028444daf904f25b0158b` | the EqBench commit to check out |

Two of the manifest's own `run_settings` are overridden, because a hosted
runner is not the measurement host: `PARALLEL_JOBS` becomes `nproc` instead of
20, and the build policy becomes `REUSE_OR_COMPILE` instead of `PREBUILT_ONLY`,
since a fresh EqBench checkout has no binaries yet. Everything else
(`EQBENCH_RESOURCE_ADMISSION`, the sources and pair ids) comes from
`eqbench_subset.json` unchanged, and both values are recorded in
`subset_manifest.txt`.

A scheduled run carries no inputs at all, so **every setting is
normalised once**, in the first step, with `${VAR:-default}` — not with a GitHub
expression `||`, whose truthiness rules would quietly turn
`identical_fast_path=0` into `1`. No later step has a default of its own; the
normalised values, the raw ones and which of them the event actually carried
are saved as `normalized_inputs.json`. The analysis deadline is normalised the
same way and then resolved by the runners' own rule (`runner_timeout_policy
resolve`): an inconsistent `analysis_timeout` / `analysis_timeout_margin` /
`pair_process_timeout` fails this first step, and the *effective* values are what
every later step passes to the container and verifies.

**Canonical checkout and working copy are separate trees.** EqBench is cloned
to `$RUNNER_TEMP/eqbench-canonical`, *outside* the repository, and is only ever
read; the runners are pointed at a fresh `cp -a` copy in `tmp/eqbench-work`
(`EQBENCH_ROOT` for the Eq half, `NEQ_ROOT` for the Neq half — the two runners
name it differently). A working copy left over from an earlier run is a failure,
not something to reuse, and the job re-checks after the run that the canonical
checkout is still clean and still at the same commit.

Settings are passed to the container explicitly as `env KEY="$VALUE"`, and the
chain `workflow input -> shell env -> container env -> eqbench_run_subset.sh ->
child runner` is checked twice before any pair runs: a container round trip, and
a `DRY_RUN=1` pass whose per-half source census shows the absolute paths each
runner read (the Eq runner also writes its run manifest in that mode; the Neq
runner exits before its own manifest block — Issue #174 — so its settings are
read back from the real run instead).

Success is decided in one place, `scripts/eqbench/ci_subset.py`:

```bash
python3 -B -m scripts.eqbench.ci_subset verify \
    --run-dir logs/EqBench/ci_subset --scope all --profile full \
    --working-root /workspace/tmp/eqbench-work/benchmarks \
    --pair-process-timeout 240s --identical-fast-path 1 \
    --analysis-timeout 110 --analysis-timeout-margin 130 --runner-exit-status 0
```

- the subset runner exited 0 and `subset_manifest.txt` records `exit_status=0`,
  with `pr=none` and an `issue` that says what the run was made for;
- the **shared soundness gate** `soundness_gate.json` has
  `schema == "soundness-gate-v2"` and `passed == true`;
- every in-scope half's **benchmark validation gate** says `PASS` — a separate
  contract from the soundness gate, read from the half's own
  `benchmark_validation_gate.json` and `run_manifest.txt`, never from the
  soundness gate's file;
- each half ran against the working root, with the timeout and fast-path
  setting asked for;
- **the subset was actually executed** (see below);
- the artifacts that scope needs exist, including a binary manifest built
  **after** the run from the pair statuses (`scripts/eqbench/binary_manifest.py`
  `build`), so it names the binaries the pairs actually compared.

A scope only asks for its own halves: a `scope=eq` run has no `neq` tree, no
`neq_root` and no Neq gate, and none of them are required. A half the scope
*does* ask for and that is missing is a failure.

**Both gates are about the pairs that were judged, so on their own they are
content with a run that judged nothing.** With `pair_process_timeout=1s` all
144 pairs end `TIMEOUT`, and that is a passing soundness gate, two passing
benchmark gates and `exit_status=0` — a `TIMEOUT` violates nothing. So the
workload is checked too, per in-scope half:

- the half's `matrix-publication-manifest.json` is readable, is schema
  `eqbench-matrix-publication-manifest-v3`, is not a dry run, and lists no
  expected pair status twice (every comparison below is between sets, and a
  repeated entry would vanish into one);
- the `(sample, pair id)` identities it expected are exactly the ones
  `eqbench_subset.json` defines — the subset's own definition, so the expected
  set is never a count written into the checker. Several selected functions per
  sample cover the same identities and are fine;
- every expected `*.pair-status.json` is on disk, nothing else is, and each one
  reads back with a canonical outcome (a status with none is `INVALID`, which
  fails rather than dropping out of the counts);
- no pair was reused from an earlier run
  (`verified_skipped_pair_status_paths` and `total_skipped_pair_jobs` are 0) and
  `run_pair_failures` is 0;
- the binary manifest names exactly that half's subset samples;
- **at least one pair produced a result.** Which outcomes count is not a list
  kept here: the authority layer's `BATCH_RESUME_DISPOSITION_BY_OUTCOME` already
  says that `TIMEOUT` is a deadline backlog and `ERROR` an infrastructure
  failure, and those two are exactly the ones that say nothing about the pair.
  `UNKNOWN` is a result — it is the dominant one on this benchmark. A few
  `TIMEOUT` pairs are normal and pass; nothing but `TIMEOUT` / `ERROR` does not.

The verification ledger row is deliberately *not* a success condition: the
runner treats failing to write it as a diagnostic (`ledger_record_status`) and
not as a failed run, so the CI verdict does the same. The row is still
collected as evidence.

Everything collected is uploaded with `if: always()` as
`eqbench-subset-<run id>-<attempt>` (30 days): the normalised inputs, the
resolved EqBench commit, the run, subset and publication manifests, both
gates, the function diff manifests, every `*.pair-status.json` and its stage
journal, the health summaries, the half
console logs, up to 100 logs of pairs a gate flagged or that ended `ERROR` /
`TIMEOUT`, stack dumps, the verification ledger row, the binary manifests, the
verification reports and `ci_metadata.json`. Getting artifacts is not itself a
success condition — the verification step above is.

**The GitHub run id stays out of the measurement's provenance.** The workflow
never sets `SUBSET_PR` (the run records `pr=none`, and the verification
requires that): `SUBSET_PR` says which pull request a measurement belongs to,
and a CI execution is not one. The run id lives in `ci_metadata.json` and in
the artifact name.

Compare two runs with the outcome transition table (rows: before, columns:
after; `--fail-on-change` exits 2 on any difference, which is how determinism
is checked by running the subset twice):

```bash
python3 -m scripts.function_tracer_pcode.reporting.outcome_transition \
    --before logs/EqBench/subset_before/eq --after logs/EqBench/subset_after/eq --changed-only
python3 -m scripts.function_tracer_pcode.reporting.outcome_transition \
    --before logs/EqBench/subset_before/neq --after logs/EqBench/subset_after/neq --changed-only --json neq_transition.json
```

Four opt-in sections add the rest of the comparison. They are opt-in so the
command above keeps printing and serializing exactly what it did before, and
none of them can move `--fail-on-change` (which still means, and only means,
"an unconditional outcome changed or a pair is missing on one side"):

```bash
python3 -m scripts.function_tracer_pcode.reporting.outcome_transition \
    --before logs/EqBench/subset_before/eq --after logs/EqBench/subset_after/eq \
    --axes --reason-sets --manifest --runtime-metrics --changed-only
```

- `--reason-sets` compares the **final UNKNOWN reason-id set** of every pair
  (pair identity, canonical outcome and reason ids only — never a per-run
  digest). A pair whose result payload cannot be read on either side, or that
  exists on one side only, is `incomparable` and is counted separately: it is
  never counted as a match. This replaces the `compare_reason_sets.py` that
  used to be copied into each run directory by hand.
- `--manifest` checks each tree against its own
  `matrix-publication-manifest.json` (`expected_pair_status_paths` versus the
  pair statuses actually on disk). It is fail-closed: a missing or
  unexpectedly-schema'd manifest gives `unknown`, and a missing pair, an
  unexpected pair, or a pair the run only reused from an earlier run
  (`verified_skipped_pair_status_paths`) gives `partial`. Only a tree that
  expected some pairs and executed all of them is `complete`.
- `--runtime-metrics` reads `.runtime-metrics/<pair>.runtime.json` for the
  wall-clock delta. It is informational only — it never changes an exit code,
  it always states how much of each tree it could see, and a pair without a
  receipt is never read as zero seconds. (The Neq runner does not write these
  receipts, so its coverage is reported as incomplete rather than as "no
  change".)
- `--axes` adds the three axes below.

#### The three axes (EPIC #130) — do not fold them into one verdict

"the outcome changed", "the outcome is right" and "the gate passed" are three
different claims, so they are reported as three independent groups of counters:

| axis | values | source |
|---|---|---|
| **A. correctness** | `confirmed_consistent` / `confirmed_contradicted` / `unconfirmed` / `not_applicable` | The `Eq` label (one source on both sides) is its own ground truth. A `Neq` decision needs `semantic_ground_truth` from the tree's own `function_diff_manifest.json`; `source_relation` / `source_impact` are **not** a substitute for it. Anything else is `unconfirmed`; a non-decisive outcome is `not_applicable`. |
| **B. transition** | `capability_improvement` / `classification_change` / `regression` / `other` | A new decision is an improvement **only when axis A confirms it**. A new decision nothing can confirm is `other` with the note `decided_but_unconfirmed`, counted on its own. A decision a ground truth contradicts, and a decision that was lost, is a `regression` -- except that *losing* a contradicted decision is `other` with the note `lost_a_contradicted_decision`, since dropping a wrong answer is not a loss (nor, by itself, a gain). |
| **C. gate** | `violation` / `suspicious` / `ok` / `not_applicable` | `benchmark_validation_gate`'s own classification, grouped. A gate `ok` means "the gate found nothing to complain about", never "this decision is correct". |

Most `Neq` `NOT_EQ` results sit in axis A's `unconfirmed` bucket, because their
reviewed ground truth is `UNKNOWN`. They must never be counted as correct
decisions or as improvements. EPIC #130's fourth category,
*performance improvement*, is not an outcome transition: it needs per-pair wall
clock and is therefore reported by `--runtime-metrics` only, so that a run
without runtime receipts cannot silently report "no performance change".

Axis B can only see a reason-set change when `--reason-sets` is also on; the
report says so explicitly rather than letting a zero be read as "no reason
changed".

### Verification ledger

`reporting/verification_ledger.py` keeps one JSON line per verification run in
`logs/EqBench/verification_ledger.jsonl` (git-ignored), replacing the
hand-written `NOTES.md` that used to record which commit a run was made on,
what it was compared against and how far it got. `eqbench_run_subset.sh` calls
`record` itself at the end of a run.

```bash
python3 -m scripts.function_tracer_pcode.reporting.verification_ledger \
    record --run-dir logs/EqBench/subset_after --requested-scope subset \
    --before logs/EqBench/subset_before --issue 123 --pr 151
python3 -m scripts.function_tracer_pcode.reporting.verification_ledger list
```

**The ledger is a measurement aid, never an authority.** It only reads
artifacts other tools already wrote (pair statuses, the runner manifests, the
publication manifests, the gates); it cannot change a pair's outcome or a
receipt. The `record` call happens after every pair has been judged and after
the soundness and transition artifacts exist, and a failure to record is a
diagnostic — it leaves `ledger_record_status` in `subset_manifest.txt` and
never becomes the runner's exit status.

Three distinctions the schema exists to keep apart:

- **`requested_scope` vs `completed_scope`.** "A run exists" and "the range
  that was asked for was actually verified" are different facts.
  `requested_scope` (`subset` / `focused` / `full_eq` / `full_neq`) is supplied
  by the caller and never guessed from the results — and, being a request, it
  is **never treated as evidence** (see the full-scope rule below);
  `completed_scope` (`complete` / `partial` / `unknown`) comes from the
  `--manifest` rules above, applied to every result tree the run said it would
  produce and folded fail-closed (any `unknown` wins, then any `partial`). A
  run that expected no pairs is `unknown`, not `complete`. A run whose
  `subset_manifest.txt` says `scope=all` but whose `neq/` directory is absent
  is `unknown` too: the missing tree took its publication manifest with it, so
  the size of the gap is unknowable, and the tree is named in
  `coverage.trees_missing` so it cannot disappear from the counts. There is
  deliberately **no single `full_evaluation` boolean**.
- **`coverage`.** The counted evidence behind `completed_scope`:
  `pairs_expected`, `pairs_with_status`, `pairs_missing`, `pairs_unexpected`,
  `pairs_verified_skipped` (reused from an earlier run, not executed here) and
  `pairs_incomparable` (a status exists but no readable result payload, so the
  reason set cannot be checked). A pair nobody looked at is never counted as
  one that was checked.
- **`code_matches_head` / `stale_code`.** Computed by `list` against the
  *current* HEAD and never stored, because a stored answer would rot as HEAD
  moves. `yes` requires a recorded commit equal to the current HEAD, a run that
  was not dirty, and a working tree whose git state can be read right now;
  a different commit or a dirty run is `no`, and missing or unreadable
  provenance is `unknown`. Anything that is not `yes` is marked `stale_code`,
  which means **"this is not evidence about the code at HEAD"** — not "this run
  was invalid". A past run remains a perfectly good record of the commit it was
  made on.

- **A full verdict is built from a formally published artifact, never from the
  request.** `requested_scope` is a request, so it is not evidence of anything.
  `list` answers "has everything been evaluated at the current HEAD?" with
  `YES` for a scope only when a row satisfies *all* of:

  1. the run is a single whole-benchmark matrix tree — a subset run's `eq` /
     `neq` halves are by construction not one, whatever scope was requested;
  2. that tree carries a `matrix-publication-manifest.json` which satisfies the
     repository's publication artifact contract **in full**, as judged by the
     validator that owns it
     (`execution_receipt.validate_matrix_publication_manifest`) rather than by
     any second, weaker check — so the exact field set, the schema tag, the
     `run_scope`, its agreement with `analysis_config.run_scope`, the
     `analysis_config_digest` over that config, the `artifact_digest` over the
     body and the typed analysis config are all bound together;
  3. `run_manifest.txt` records a `run_scope` and it agrees with the published
     one;
  4. the **validated** analysis config shows no `sample_filter`, `pair_filter`
     or `max_samples` narrowing;
  5. the recorded scope matches the requested full scope;
  6. the tree's three artifacts are bound to **one execution** (below);
  7. the manifest's own **scope health** is `ok` (below);
  8. `completed_scope` is `complete`;
  9. `code_matches_head` is `yes`.

  **Execution binding.** A result directory gets reused, and its artifacts are
  written at different moments — `run_manifest.txt` early, the publication and
  the signed receipt at the end. A run interrupted after rewriting the manifest
  but before republishing therefore leaves one execution's publication beside
  another execution's manifest, and every individual check still passes: the
  ledger would read current provenance off the new manifest while the coverage
  came from the old run. So the tree's `validation-execution-receipt.json` must
  validate against its own `pair-status-verification-key.json`
  (`execution_receipt.validate_execution_receipt`), bind to the publication
  (same `execution_kind`, the receipt's `artifact_sha256` matching the
  publication file's actual SHA-256, and the same `analysis_config_digest` and
  source-tree digests — the shared
  `execution_receipt.matrix_execution_binding_mismatch` predicate, which the
  resume path uses too), and `run_manifest.txt` must repeat the same
  `analysis_config_digest` and `analysis_source_digest_start`/`_end`. Missing,
  malformed, unsigned or disagreeing all fail closed, and `list` prints which
  field disagreed.

  Those three digests are not execution-unique, though — the same source and
  config give the same values on every run — so a directory reused for a second
  run of the *same code* can still hold run A's publication beside run B's
  manifests and censuses and agree on all of them. The last step therefore
  rebuilds the publication from what is on the tree right now, with the builder
  that owns the canonical body
  (`execution_receipt.build_matrix_publication_manifest`), and requires it to
  equal the one that was stored. Any difference in completed/skipped samples,
  scheduled/reused pairs, failure counters, the expected or verified-skipped
  census, build receipts, binary accounting or the function census shows up as
  a different canonical body, and a tree that cannot be rebuilt at all fails
  closed too. The historical `all_eq_matrix_current` is a real example: its
  publication and its `run_manifest.txt` carry different digests and the
  manifest has no `analysis_source_digest_end`, because the directory was reused
  and the last run never finished.

  The receipt is used only to prove *which execution* the artifacts came from.
  Its `exit_status` is recorded as a diagnostic and is never a coverage
  condition, for the same reason as above: the runners fold benchmark gate
  failures into their exit code.

  **A well-formed artifact whose remaining census is complete is still not a
  full verification if the benchmark target shrank while the run was going.**
  An Eq function-census failure, for instance, records the divergence and lets
  the run continue, so `total_functions`, the pair count and the census are all
  rebuilt from the *reduced* function set and every self-consistency check
  passes — 99 functions × 120 pairs, all statuses present, `complete` — while a
  hundredth function was never evaluated. Scope health therefore reads the
  failure counters and the accounting the same validated manifest already
  carries, and requires all of: `function_census_failure_count`,
  `compile_failure_count`, `missing_binary_count` and `run_pair_failures` all
  zero; `dry_run` zero; `completed_samples + skipped_samples == target_sources`;
  `compiled_binary_count == expected_binary_count` (and non-zero);
  `total_scheduled_pair_jobs + total_skipped_pair_jobs == total_pair_jobs`. A
  field that cannot be read makes health `unknown`, never `ok`. The counter that
  decided a failure is named in `list`, so a `NO` can be traced to its number.

  `run_pair_failures` counts pair jobs that exited non-zero — a pair that
  failed canonical classification or a run-health check, i.e. one nobody could
  evaluate. A TIMEOUT or ERROR *outcome* does not bump it (the fixed subset
  carries five such pairs with `run_pair_failures=0`), so it is a coverage fact,
  not a verdict about results. The benchmark gate is deliberately **not** part
  of scope health: it lives in `benchmark_gate_failures`, which is not a
  publication-manifest field at all. A run that executed every pair and then
  failed the gate keeps its coverage fact and reports the gate failure on the C
  axis — the run's exit status is recorded as a diagnostic only, never as a
  scope condition, precisely because the runners fold gate failures into it.

  Nothing is inferred from a source that is absent: a missing manifest, a
  missing `run_scope`, a disagreement, or filters that cannot be read are each
  a recorded *reason for no* — never a field quietly dropped from the
  comparison. A subset run, a focused run, a narrowed run, a malformed artifact
  and a legacy artifact that predates the current schema therefore all answer
  `NO`, and `list` prints why. A stale full run stays a valid record of its own
  commit while answering `NO` for HEAD. Passing `--requested-scope full_eq` to
  a subset run changes nothing at all.

  A malformed publication manifest is a diagnostic, not a crash: `record` and
  `list` still work, that row simply establishes no full evidence and says why,
  and the other rows still print.

`list` names the last run *requesting* each full scope (labelling it as a
request, with its whole-benchmark evidence stated separately), then prints a
detail block for the latest run requesting each full scope, for the latest run
that actually *supports* each verdict when that is a different row, and for
every run recorded after the newest of them — each row once. `--limit` trims
the trailing verification runs and never the rows a verdict rests on. Then
comes the verdict. A ledger holding only subset rows can never print
"full verified": **subset verification is not full verification**, and a subset
row says nothing about the pairs outside the subset.

One narrowing knob is deliberately caught by a different rule: a rerun manifest
(`EQBENCH_RERUN_MANIFEST` / `NEQ_RERUN_MANIFEST`) shrinks
`expected_pair_status_paths` without appearing in the typed analysis config at
all, so a rerun of a handful of pairs can declare `FULL_EQBENCH` with empty
filters and still be `complete` against its own census. The ledger therefore
also requires the published census to cover the extent the same manifest
declares (`total_functions` × `expected_pairs_per_function`); a manifest that
contradicts itself is never evidence. The run manifest's own filter fields must
agree with the published config too — a source that is silent is a reason to
say no, not one fewer source to agree.

Each row prints `requested_scope`, `completed_scope`, `coverage`, the run
layout and declared run scope, `commit`, `dirty`, `manifest_sha256`,
`analysis_config_digest`, the whole-run timing with its source,
`code_matches_head` and any `stale_code` mark, so the conditions a run was
verified under can be retraced from the ledger alone. Where a value legitimately
differs between the halves of one run — an Eq half and a Neq half really do run
under different analysis configs — the row shows `differs` **followed by each
tree's own value**, which is a different thing from `unknown` (nobody recorded
one). The whole-run `start_time_utc` / `end_time_utc` / `hostname` come from
`subset_manifest.txt` for a subset run, because a subset legitimately starts
before its first half and ends after its last; each half's own clock is kept
under `timing.trees`.

The three axes are stored as three separate groups of counters, exactly as
`outcome_transition --axes` computes them, and are never folded into one
`PASS`. Rows also carry the run's provenance, timings, settings, outcome
counts, the persisted gate verdicts (a gate whose artifact is absent is
`unknown`, never `PASS`) and an `unresolved_variance` list to fill in by hand
when an indicator moved and a rerun did not settle whether it was the code or
run-to-run noise.

Check soundness against what is actually *verified* about each pair (exit 1 on
any violation, exit 2 when no pair status was found):

```bash
python3 -m scripts.function_tracer_pcode.reporting.soundness_gate \
    logs/EqBench/subset_after/eq logs/EqBench/subset_after/neq
```

The shared gate (`soundness-gate-v2`) fails on, and only on:

- a **verified** contradiction of a function-level reviewed relation: the
  pair's own `(sample, function)` is `CONFIRMED_EQ` in
  `function_diff_manifest.json` and was judged `NOT_EQ`, or `CONFIRMED_NOT_EQ`
  and judged `EQUIVALENT`. The lookup is done for `Eq` samples too — the
  dataset directory a sample sits in is not itself a reviewed relation;
- the same contradiction in the assumption-dependent column, but only when
  **every** premise of that pair's conditional receipt is recorded `verified`
  in `scripts/eqbench/ground_truth_conditional_compatibility.json` (the file is
  evaluation metadata; the checker never reads it, and no entry is `verified`
  today). An unverified, not-applicable or absent premise leaves the row an
  investigation;
- an identical-input pair whose identity evidence confirms the same function on
  both sides and that was judged `NOT_EQ` (any mode);
- with the fast path `on`, an applicable identical pair that was not accepted,
  or one whose disposition cannot be read (`unverifiable`);
- a configuration or integrity failure: a `eqbench-analysis-config-v3` manifest
  without a usable `identical_fast_path`, an `off` run whose results say the
  fast path was applied, a conditional column that does not hold together, a
  ground truth that is unreadable or that claims `CONFIRMED_*` without the
  evidence column, broken compatibility metadata.

Both things the gate calls *verified* have to carry their authority with them.
A reviewed relation comes from `scripts/eqbench/neq_ground_truth.tsv`, whose
evidence column is required (an `Eq` sample's relation carries
`eq_sample_single_source`); a `CONFIRMED_*` entry that reaches the gate without
evidence fails it rather than quietly becoming an investigation. A `verified`
compatibility entry must carry a real `evidence` (not `none`), a `verified_by`
and a `verified_at` UTC instant (`YYYY-MM-DDTHH:MM:SSZ`); the other statuses
must carry neither verifier field. A file the loader cannot fully understand —
an unknown field, a missing one, a duplicate key — is refused whole, so a
broken entry can never authorize a conditional violation.

A pair the runner killed at its deadline leaves no result JSON, so there is
nothing to observe: its identity is never reconstructed from the input sha
alone, it is reported as `same_function_unverified`, gate A stays silent about
it, and with the fast path `on` gate B fails closed on it (`unverifiable`).

A dataset-label mismatch, an unregistered function, an `UNKNOWN` verdict and an
unverified premise are counted and reported as investigations; they never fail
the gate. `UNKNOWN` / `TIMEOUT` / `ERROR` decide nothing and never violate
anything.

The shared gate says nothing about benchmark coverage, so both runners
separately end with the function-level
**benchmark validation gate** (`EQBENCH_BENCHMARK_GATE=0` disables it;
`EQBENCH_GROUND_TRUTH_FILE` points it at another reviewed annotation file, e.g.
an empty one for a synthetic benchmark root; a missing file fails the gate). It
builds `function_diff_manifest.json` from the actual `old.c`/`new.c` of the
benchmark tree (`scripts/eqbench/function_diff_manifest.py`: per function
`source_relation`, `source_impact`, `semantic_ground_truth`; `C-Desc.json` is
only audited, never trusted) and classifies every canonical pair outcome:

- hard violations (runner exits 1): `Eq` → `NOT_EQ`; `Neq` function annotated
  `CONFIRMED_NOT_EQ` in `scripts/eqbench/neq_ground_truth.tsv` → `EQUIVALENT`;
  annotated `CONFIRMED_EQ` → `NOT_EQ`; `Neq` `EQUIVALENT` the manifest cannot
  classify; an annotation that matches no function (the manifest build, and
  so the runner, fails closed);
- suspicious (counted only, `EQBENCH_BENCHMARK_GATE_FAIL_ON_SUSPICIOUS=1` to
  fail): `EQUIVALENT` on a source-impacted Neq function whose ground truth is
  still `UNKNOWN`, `NOT_EQ` on a source-identical Neq function.

A source change is never turned into a semantic verdict automatically; the
checker never reads the manifest or the annotation file. The gate writes
`benchmark_validation_gate.{json,txt}`, extends `run_health_summary.{json,txt}`
(`soundness_violations: eq_not_eq=… neq_equivalent=… neq_not_eq_on_confirmed_eq=… neq_equivalent_unmapped=…`)
and both artifacts are hashed into `validation-execution-receipt.json`. Offline:

```bash
python3 scripts/eqbench/function_diff_manifest.py \
    --benchmark-root targets/EqBench/benchmarks --output /tmp/function_diff_manifest.json
python3 -m scripts.function_tracer_pcode.reporting.benchmark_validation_gate \
    logs/EqBench/all_neq_same_isa_closure_current --manifest /tmp/function_diff_manifest.json
```

On `logs/EqBench/all_neq_same_isa_closure_current` (produced before the #13
fix) the benchmark validation gate fails on the 192 raytrace constructor pairs
whose reviewed ground truth is `CONFIRMED_NOT_EQ` and counts the 50
`CLEVER/UnchLoop foo` pairs as suspicious (source changed, equivalence not
confirmed at the binary level). The manifest's `observed_baseline`
section records what the checker produced at the recorded commit; it is
explicitly *not* ground truth — an EQUIVALENT/NOT_EQ there may be an accident
of an implementation defect — and must only be used to explain transitions.

### Comparing two runs on the same binaries

A before/after comparison only means something when both runs analysed the same
bytes. `scripts/eqbench/binary_manifest.py` answers that from the runs
themselves — it reads the sha256 each pair's signed execution target names, so
it describes the binaries that were compared rather than whatever is on disk
now:

```bash
python3 -m scripts.eqbench.binary_manifest build \
    --run-dir logs/EqBench/<run> --binary-root . --output logs/EqBench/<run>/binary_manifest.txt
python3 -m scripts.eqbench.binary_manifest compare \
    --before logs/EqBench/<before>/binary_manifest.txt \
    --after  logs/EqBench/<after>/binary_manifest.txt
```

`compare` succeeds only when the two manifests name the **same set of keys**
(`sample_identity`, `binary_id`, path) **and** the same digest for every key: a
binary that appeared, disappeared, moved or changed all fail the same way,
because any of them makes an outcome difference ambiguous. Only a full
lower-case sha256 counts as a digest, so two runs can never look equal because
neither carried a usable one. `--binary-root` asserts that the compared tree is
still there: every binary is re-hashed under it and a **missing** file fails
just like a changed one — omit the option when the working root is gone and you
only want the manifest. Run `compare` before using two runs as before/after of
each other.

`outcome_transition --reason-sets` says which pairs it could actually compare.
A pair without a readable result payload is `incomparable`, never a match, and
the report splits that bucket by **how the pair ended, as the pair-status
authority confirms it** — not by the canonical outcome and not by the
`supervisor_status` field on its own. `pair_status_finalization()` validates
the whole signed status (seal, field set, durable authority fields, authority
kinds, child-exit join) and answers with one of:

- `resolved` — the supervisor read the child's canonical result, so the run
  holds that pair's result. A missing payload here is a `payload_loss`: a real
  difference. This includes `canonical_outcome = ERROR`, which a resolved pair
  reports just as a durable failure does.
- `durable` — a validated `TIMEOUT` or `ERROR` finalization: the pair never
  reached a canonical result and owes no payload. Whether a killed child
  flushed one first is a matter of milliseconds and differs between runs of the
  same commit.
- `unverified` — anything the authority could not confirm: an unsigned or
  edited file, a missing verification key, an ending that contradicts the
  outcome, missing durable authority fields, a broken child-exit join. This
  counts as a loss. A file that merely *says* `TIMEOUT` is not a pair that
  timed out, and "we do not know how it ended" must not become "it owed
  nothing".

An oracle comparison therefore requires `changed`, `reason-set mismatch` and
`payload_loss` to all be 0; `incomparable` alone is not a defect.

Runs are made against a fresh writable copy of the benchmark tree, never against
the canonical `targets/EqBench` checkout (the runners write compiled binaries
into their input root):

```bash
W=tmp/eqbench-work/<eqbench commit>
[[ ! -e "$W" ]] || { echo "working root exists: $W" >&2; exit 1; }
mkdir -p "$W/benchmarks" && cp -a targets/EqBench/benchmarks/. "$W/benchmarks/"
export EQBENCH_ROOT="$PWD/$W/benchmarks" NEQ_ROOT="$PWD/$W/benchmarks"
```

## Branching

`main` is the integration branch. Start every piece of work from the latest
`main` (`git switch -c <topic> main`) and merge back when done; do not keep
long-lived side branches.
