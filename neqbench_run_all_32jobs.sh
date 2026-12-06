#!/usr/bin/env bash
# NeqBench primary NOT_EQ evaluation: changed/caller-closure functions and
# same-ISA pairs (8 x 8 ARM64 plus 8 x 8 MIPS64 = 128 pairs/function).

set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
source "$SCRIPT_DIR/scripts/validation_matrix_common.sh"
# 所有権の取得は cd の前に、実行された path（"$0"）のまま渡す（exec し直しても cwd は変わらない）。
validation_claim_process_ownership "$0" "$@" || { echo "Error: cannot claim the process ownership of this run" >&2; exit 1; }
cd "$SCRIPT_DIR"
source "$SCRIPT_DIR/scripts/eqbench/pair_scheduler.sh"

default_value() {
    local name="$1" value="$2"
    if [[ ! -v "$name" ]]; then printf -v "$name" '%s' "$value"; fi
}
if [[ -x "$SCRIPT_DIR/.venv-pyghidra/bin/python" ]]; then PYTHON_BIN="$SCRIPT_DIR/.venv-pyghidra/bin/python"; else default_value PYTHON_BIN python3; fi
default_value NEQ_ROOT "$SCRIPT_DIR/targets/EqBench/benchmarks"
default_value OUTPUT_BASE_DIR "$SCRIPT_DIR/logs/EqBench/all_neq_same_isa_closure_current"
default_value NEQ_RUN_SCOPE FULL_NEQ
default_value NEQ_BUILD_POLICY REUSE_OR_COMPILE
default_value NEQ_SAMPLE_FILTER ""
default_value NEQ_MAX_SAMPLES 0
default_value NEQ_PAIR_FILTER ""
default_value NEQ_RERUN_MANIFEST ""
default_value ERROR_RERUN_RUN_ID ""
default_value PARALLEL_JOBS 32
default_value EQBENCH_RESOURCE_ADMISSION 1
default_value EQBENCH_CPU_TOKENS "$(getconf _NPROCESSORS_ONLN 2>/dev/null || nproc 2>/dev/null || printf 1)"
default_value EQBENCH_PAIR_CPU_TOKENS 8
default_value EQBENCH_DEBUG 0
default_value SKIP_COMPLETED_RESULTS 1
default_value ERROR_ONLY_RERUN 0
# Issue #15: 0 passes --no-identical-fast-path, so byte-identical inputs go
# through the ordinary pipeline (the oracle).  Part of the analysis config
# identity, so an ON pair status is never reused for an OFF run.
default_value EQBENCH_IDENTICAL_FAST_PATH 1
default_value DRY_RUN 0
default_value EQUIV_TIMEOUT 10
default_value DECOMPILE_TIMEOUT 60
default_value PAIRWISE_TIMEOUT 5
default_value PAIRWISE_TIMEOUT_HARD 30
# Issue #131: 共通 dedup のケース数上限。既定は本番と同じ 16。
# 要求値と実効値を分けて持つ（規則は解析器側と 1 本化。Eq runner と同じ扱い）。
FT_EXPANDER_DEDUP_CASE_LIMIT_REQUESTED="${FT_EXPANDER_DEDUP_CASE_LIMIT-}"
FT_EXPANDER_DEDUP_CASE_LIMIT="$(validation_positive_int_setting \
    "$FT_EXPANDER_DEDUP_CASE_LIMIT_REQUESTED" 16)"
export FT_EXPANDER_DEDUP_CASE_LIMIT
# Issue #47 (PR-B): eligible external placeholder callee の束縛ゼロ解析再利用と、その
# shadow validation。既定は解析器と同じ（再利用 ON / shadow OFF）。shadow は回帰検査用で、
# 有効にすると従来解析も併走するため削減効果は測れない。
FT_CALLEE_UNBOUND_REUSE="${FT_CALLEE_UNBOUND_REUSE:-1}"
FT_CALLEE_UNBOUND_REUSE_SHADOW="${FT_CALLEE_UNBOUND_REUSE_SHADOW:-0}"
export FT_CALLEE_UNBOUND_REUSE FT_CALLEE_UNBOUND_REUSE_SHADOW
default_value PAIR_PROCESS_TIMEOUT 600s
default_value PAIR_PROCESS_KILL_AFTER 30s
# Issue #124 PR-124-C: deadline の何秒前に stack dump を要求するか（診断のみ）。
# deadline の総予算・起点・kill 手順はこの値で変わらない。
default_value PAIR_STACK_DUMP_LEAD 2s
default_value VALIDATION_SUMMARY_LEVEL compact
if [[ ! -v EQBENCH_TMPDIR ]]; then
    if [[ -d /workspace && -w /workspace ]]; then EQBENCH_TMPDIR=/workspace/tmp; else EQBENCH_TMPDIR="$SCRIPT_DIR/tmp"; fi
fi
default_value EQBENCH_PRIVATE_AUTHORITY_ROOT "$EQBENCH_TMPDIR/eqbench-private-authority-neq"
COMPILE_TEMPLATE="$SCRIPT_DIR/scripts/eqbench/compile_all_arm_mips.sh"
FUNCTION_LISTER="$SCRIPT_DIR/scripts/eqbench/list_c_functions.py"
FUNCTION_SELECTOR="$SCRIPT_DIR/scripts/eqbench/select_neq_functions.py"
EXPECTED_FULL_SOURCE_PAIRS=125

[[ "$NEQ_RUN_SCOPE" == FULL_NEQ || "$NEQ_RUN_SCOPE" == REPRESENTATIVE ]] || exit 1
[[ "$NEQ_BUILD_POLICY" == REUSE_OR_COMPILE || "$NEQ_BUILD_POLICY" == FRESH_ONLY ]] || exit 1
[[ "$NEQ_MAX_SAMPLES" =~ ^[0-9]+$ && "$PARALLEL_JOBS" =~ ^[1-9][0-9]*$ ]] || exit 1
[[ "$SKIP_COMPLETED_RESULTS" =~ ^[01]$ && "$ERROR_ONLY_RERUN" =~ ^[01]$ ]] || exit 1
[[ "$EQBENCH_IDENTICAL_FAST_PATH" =~ ^[01]$ ]] || { echo "EQBENCH_IDENTICAL_FAST_PATH must be 0 or 1" >&2; exit 1; }
[[ -f "$COMPILE_TEMPLATE" && -f "$FUNCTION_LISTER" && -f "$FUNCTION_SELECTOR" ]] || exit 1
NEQ_ROOT="$(realpath -m "$NEQ_ROOT")"
case "$NEQ_ROOT" in "$SCRIPT_DIR"/*) ;; *) echo "NEQ_ROOT must be inside repository" >&2; exit 1 ;; esac
[[ -d "$NEQ_ROOT" ]] || exit 1
# Issue #160: FULL_NEQ は凍結した census の全 pair を実行する。実行対象を絞る入力は
# pair を 1 つも始めずに拒否する（規則は Eq / Neq 共通の 1 箇所）。
validation_refuse_narrowed_full_scope "$NEQ_RUN_SCOPE" "$NEQ_MAX_SAMPLES" \
    "$NEQ_SAMPLE_FILTER" "$NEQ_PAIR_FILTER" "$NEQ_RERUN_MANIFEST" \
    "$ERROR_ONLY_RERUN" || exit 1
PAIR_PROCESS_TIMEOUT_SECONDS="$(printf '%s' "$PAIR_PROCESS_TIMEOUT" | sed 's/s$//')"
PAIR_PROCESS_KILL_AFTER_SECONDS="$(printf '%s' "$PAIR_PROCESS_KILL_AFTER" | sed 's/s$//')"
PAIR_STACK_DUMP_LEAD_SECONDS="$(printf '%s' "$PAIR_STACK_DUMP_LEAD" | sed 's/s$//')"
# Issue #106 PR-106-B: the analysis deadline handed to every pair, checked with the
# same rule as the Eq runner (reporting/runner_timeout_policy.py) before anything is
# compiled or scheduled, DRY_RUN included.  An inconsistent ANALYSIS_TIMEOUT /
# ANALYSIS_TIMEOUT_MARGIN / PAIR_PROCESS_TIMEOUT stops the run with exit 1;
# PAIR_PROCESS_TIMEOUT is never raised to make room.
validation_resolve_analysis_timeout_policy "$PYTHON_BIN" "" "$SCRIPT_DIR" || exit 1
# Issue #323 (C4): concrete-execution stages and budget (after the deadline; identity v6).
validation_resolve_concrete_policy "$PYTHON_BIN" "$SCRIPT_DIR" || exit 1

# Issue #160: admission で絞る前の要求値（runtime receipt と run manifest に残す）。
PARALLEL_JOBS_REQUESTED="$PARALLEL_JOBS"
RESOURCE_ADMISSION_JOBS="$EQBENCH_CPU_TOKENS"
if (( EQBENCH_RESOURCE_ADMISSION == 1 )); then
    RESOURCE_ADMISSION_JOBS=$((EQBENCH_CPU_TOKENS / EQBENCH_PAIR_CPU_TOKENS))
    (( RESOURCE_ADMISSION_JOBS > 0 )) || RESOURCE_ADMISSION_JOBS=1
    (( PARALLEL_JOBS <= RESOURCE_ADMISSION_JOBS )) || PARALLEL_JOBS="$RESOURCE_ADMISSION_JOBS"
fi

IDS="B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16"
SAME_ISA_GROUPS=("B1 B2 B3 B4 B5 B6 B7 B8" "B9 B10 B11 B12 B13 B14 B15 B16")
BINARY_ID_ARGS=()
for id in $IDS; do BINARY_ID_ARGS+=(--binary-id "$id"); done
binary_name() {
    local variant="$1" id="$2" arch compiler opt
    case "$id" in
        B1) arch=arm64; compiler=clang; opt=O0 ;; B2) arch=arm64; compiler=clang; opt=O1 ;;
        B3) arch=arm64; compiler=clang; opt=O2 ;; B4) arch=arm64; compiler=clang; opt=O3 ;;
        B5) arch=arm64; compiler=gcc; opt=O0 ;; B6) arch=arm64; compiler=gcc; opt=O1 ;;
        B7) arch=arm64; compiler=gcc; opt=O2 ;; B8) arch=arm64; compiler=gcc; opt=O3 ;;
        B9) arch=mips64; compiler=clang; opt=O0 ;; B10) arch=mips64; compiler=clang; opt=O1 ;;
        B11) arch=mips64; compiler=clang; opt=O2 ;; B12) arch=mips64; compiler=clang; opt=O3 ;;
        B13) arch=mips64; compiler=gcc; opt=O0 ;; B14) arch=mips64; compiler=gcc; opt=O1 ;;
        B15) arch=mips64; compiler=gcc; opt=O2 ;; B16) arch=mips64; compiler=gcc; opt=O3 ;;
        *) return 1 ;;
    esac
    printf '%s-%s-%s-%s' "$variant" "$arch" "$compiler" "$opt"
}
ANALYSIS_PAIR_IDS=()
for same_isa_group in "${SAME_ISA_GROUPS[@]}"; do
    for left_binary_id in $same_isa_group; do
        for right_binary_id in $same_isa_group; do
            ANALYSIS_PAIR_IDS+=("N_${left_binary_id}_O_${right_binary_id}")
        done
    done
done
declare -A ANALYSIS_PAIR_SET=()
for analysis_pair in "${ANALYSIS_PAIR_IDS[@]}"; do
    ANALYSIS_PAIR_SET["$analysis_pair"]=1
done
if [[ -n "$NEQ_PAIR_FILTER" ]]; then
    IFS=',' read -r -a requested_pairs <<< "$NEQ_PAIR_FILTER"
    for requested_pair in "${requested_pairs[@]}"; do
        [[ -n "${ANALYSIS_PAIR_SET[$requested_pair]:-}" ]] || {
            echo "NEQ_PAIR_FILTER contains a non-primary-matrix pair: $requested_pair" >&2
            exit 1
        }
    done
fi
pair_selected() { [[ -z "$NEQ_PAIR_FILTER" || ",$NEQ_PAIR_FILTER," == *",$1,"* ]]; }
declare -A NEQ_RERUN_TARGETS=()
ERROR_RERUN_MANIFEST_SHA256=""
if [[ -n "$NEQ_RERUN_MANIFEST" ]]; then
    [[ -s "$NEQ_RERUN_MANIFEST" ]] || {
        echo "NEQ_RERUN_MANIFEST is not a non-empty file" >&2
        exit 1
    }
    while IFS=$'\t' read -r lane sample function pair; do
        [[ "$lane" == "NEQ" && -n "$sample" && -n "$function" && -n "$pair" ]] || continue
        NEQ_RERUN_TARGETS["$sample|$function|$pair"]=1
    done < "$NEQ_RERUN_MANIFEST"
    (( ${#NEQ_RERUN_TARGETS[@]} > 0 )) || {
        echo "rerun manifest contains no NeqBench targets" >&2
        exit 1
    }
    ERROR_RERUN_MANIFEST_SHA256="$(sha256sum "$NEQ_RERUN_MANIFEST" | awk '{print $1}')"
    [[ -n "$ERROR_RERUN_RUN_ID" ]] || {
        echo "ERROR_RERUN_RUN_ID is required for a rerun manifest" >&2
        exit 1
    }
fi
rerun_target_selected() {
    local sample="$1" function="$2" pair="$3"
    [[ -z "$NEQ_RERUN_MANIFEST" ]] && return 0
    [[ -n "${NEQ_RERUN_TARGETS[$sample|$function|$pair]:-}" ]]
}
supervisor_projection_is_terminal() {
    "$PYTHON_BIN" -c \
        'import json,sys; p=json.load(open(sys.argv[1])); raise SystemExit(0 if p.get("status") in {"RESOLVED","TIMEOUT","ERROR"} else 1)' \
        "$1" 2>/dev/null
}
pair_count() {
    local count=0 pair
    for pair in "${ANALYSIS_PAIR_IDS[@]}"; do
        pair_selected "$pair" && count=$((count + 1))
    done
    printf '%s\n' "$count"
}
rerun_pair_count() {
    local sample="$1" function="$2" count=0 pair
    for pair in "${ANALYSIS_PAIR_IDS[@]}"; do
        pair_selected "$pair" || continue
        rerun_target_selected "$sample" "$function" "$pair" || continue
        count=$((count + 1))
    done
    printf '%s\n' "$count"
}

EXPECTED_PAIRS_PER_FUNCTION="$(pair_count)"

mkdir -p "$EQBENCH_TMPDIR"; chmod 1777 "$EQBENCH_TMPDIR" 2>/dev/null || true
probe="$(mktemp "$EQBENCH_TMPDIR/neqbench-tmp.XXXXXX")"; rm -f "$probe"
export TMPDIR="$EQBENCH_TMPDIR" TEMP="$EQBENCH_TMPDIR" TMP="$EQBENCH_TMPDIR"
RUN_TMP="$(mktemp -d "$EQBENCH_TMPDIR/neqbench-run.XXXXXX")"
cleanup() { [[ -d "$RUN_TMP" ]] && rm -rf -- "$RUN_TMP"; }
trap 'validation_handle_exit cleanup' EXIT
# 実行中の pair を（scheduler への登録の有無によらず）すべて止めて待ってから RUN_TMP を消す
# （validation_handle_stop_signal）。順序を逆にすると、store と child の TMPDIR を消された
# pair が分類まで進み、確定した結果に見える status を残しうる。
trap 'validation_handle_stop_signal 129 cleanup' HUP
trap 'validation_handle_stop_signal 130 cleanup' INT
trap 'validation_handle_stop_signal 143 cleanup' TERM

# Issue #160: FULL_NEQ では出力先の受理判定より前に出力先へ書かない。census は run の tmp に作り、
# 判定の後で出力先へ写す。
OUTPUT_BASE_DIR="$(realpath -m "$OUTPUT_BASE_DIR")"
if [[ -s "$OUTPUT_BASE_DIR/run_manifest.txt" ]] \
    && grep -q '^run_kind=neqbench_all_cross_matrix_current$' "$OUTPUT_BASE_DIR/run_manifest.txt"; then
    echo "Existing output uses the old 256-pair cross-ISA scope: $OUTPUT_BASE_DIR" >&2
    echo "Use a fresh OUTPUT_BASE_DIR for the same-ISA caller-closure evaluation." >&2
    exit 1
fi
# Issue #170: keyset（秘密鍵の置き場所）は共通の owner が組み立てて判定する（正規化した private
# root の直下の 1 component で、OUTPUT と分離している。`//`、`..`、相対 path、symlink の綴りでも
# 秘密鍵が OUTPUT に書かれない）。runner は root/id を自分で組み立てない。
KEYSET="$(printf '%s' "$OUTPUT_BASE_DIR" | sha256sum | awk '{print $1}')"
AUTHORITY_ROOT="$(validation_resolve_authority_keyset \
    "$EQBENCH_PRIVATE_AUTHORITY_ROOT" "$KEYSET" "$OUTPUT_BASE_DIR")" || exit 1
CENSUS="$RUN_TMP/neq_source_pairs.tsv"; : > "$CENSUS"
SOURCE_PAIR_COUNT=0
while IFS= read -r dir; do
    [[ -n "$dir" ]] || continue
    rel="$(printf '%s' "$dir" | sed "s#^$NEQ_ROOT/##")"
    if [[ -f "$dir/newV.c" && -f "$dir/oldV.c" ]]; then new=newV; old=oldV
    elif [[ -f "$dir/new.c" && -f "$dir/old.c" ]]; then new=new; old=old
    else echo "Incomplete Neq pair: $dir" >&2; exit 1; fi
    label="$rel/$new-$old"
    [[ -z "$NEQ_SAMPLE_FILTER" || "$label" =~ $NEQ_SAMPLE_FILTER ]] || continue
    SOURCE_PAIR_COUNT=$((SOURCE_PAIR_COUNT + 1))
    printf '%s\t%s\t%s\n' "$label" "$dir/$new.c" "$dir/$old.c" >> "$CENSUS"
    if (( NEQ_MAX_SAMPLES > 0 && SOURCE_PAIR_COUNT >= NEQ_MAX_SAMPLES )); then break; fi
done < <(find "$NEQ_ROOT" -type d -name Neq -print | sort)
(( SOURCE_PAIR_COUNT > 0 )) || exit 1
if [[ "$NEQ_RUN_SCOPE" == FULL_NEQ && "$SOURCE_PAIR_COUNT" != "$EXPECTED_FULL_SOURCE_PAIRS" ]]; then
    echo "FULL_NEQ source census must contain exactly $EXPECTED_FULL_SOURCE_PAIRS source pairs; got $SOURCE_PAIR_COUNT" >&2
    exit 1
fi
CENSUS_DIGEST="$(sha256sum "$CENSUS" | awk '{print $1}')"
PREFILTER_SOURCE_CENSUS_FILE="$RUN_TMP/prefilter_source_paths.txt"
cut -f1 "$CENSUS" > "$PREFILTER_SOURCE_CENSUS_FILE"
PREFILTER_SOURCE_CENSUS_DIGEST="$(sha256sum "$PREFILTER_SOURCE_CENSUS_FILE" | awk '{print $1}')"
ANALYSIS_SOURCE_DIGEST="$("$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.execution_identity --repo-root "$SCRIPT_DIR" --print-source-digest)"
# Issue #123: この run を出した作業ツリー・時刻・ホストを manifest に残す。
# analysis_config_digest は固定 key 集合からしか作られないので、これらの行を
# 足しても判定系 digest は変わらない。
RUN_START_TIME_UTC="$(validation_utc_timestamp)"
RUN_HOSTNAME="$(validation_run_hostname)"
RUN_GIT_STATE_LINES="$(validation_run_git_state_lines "$PYTHON_BIN" "$SCRIPT_DIR")"
# Issue #160: この run の id。各 runtime receipt に入り、consumer はこれで「この run が計測した
# pair」と「再利用した pair が以前の run から持ち越した計測」を区別する。
RUNTIME_RUN_ID="$(validation_new_runtime_run_id "$PYTHON_BIN")" || exit 1
# Issue #160: run manifest のうち関数選択より前に決まる行（analysis config を含む）を、出力先の外で
# 先に組み立てる。FULL_NEQ ではこれを出力先の受理判定にかけ、後で同じ file を manifest の先頭にする。
# ERROR_ONLY_RERUN is receipt-bound scheduling policy, not part of the
# semantic analysis-config digest used by reusable pair targets.
# 評価計画 v2 PR-B: 実行環境の行（tool の version、container の資源上限、wrapper の
# fingerprint）。analysis_config_digest には入らないが、実行の連鎖の検証器が execution 間で
# 一致を要求する。
EXECUTION_ENVIRONMENT_LINES="$(validation_execution_chain "$PYTHON_BIN" \
    environment-lines --repo-root "$SCRIPT_DIR")" || {
    echo "Error: could not record the execution environment" >&2
    exit 1
}
RUN_MANIFEST_HEAD="$RUN_TMP/run_manifest.head.txt"
cat > "$RUN_MANIFEST_HEAD" <<EOF
run_kind=neqbench_all_same_isa_function_closure_current
run_scope=$NEQ_RUN_SCOPE
build_policy=$NEQ_BUILD_POLICY
neq_root=$NEQ_ROOT
output_base_dir=$OUTPUT_BASE_DIR
parallel_jobs=$PARALLEL_JOBS
parallel_jobs_requested=$PARALLEL_JOBS_REQUESTED
resource_admission_jobs=$RESOURCE_ADMISSION_JOBS
validation_summary_level=$VALIDATION_SUMMARY_LEVEL
pair_process_timeout=$PAIR_PROCESS_TIMEOUT
pair_process_kill_after=$PAIR_PROCESS_KILL_AFTER
pair_stack_dump_lead=$PAIR_STACK_DUMP_LEAD
pair_process_timeout_seconds=$PAIR_PROCESS_TIMEOUT_SECONDS
pair_process_kill_after_seconds=$PAIR_PROCESS_KILL_AFTER_SECONDS
$ANALYSIS_TIMEOUT_MANIFEST_LINES
$CONCRETE_MANIFEST_LINES
equiv_timeout=$EQUIV_TIMEOUT
decompile_timeout=$DECOMPILE_TIMEOUT
pairwise_timeout=$PAIRWISE_TIMEOUT
pairwise_timeout_hard=$PAIRWISE_TIMEOUT_HARD
expander_dedup_case_limit_requested=$(validation_manifest_value "$FT_EXPANDER_DEDUP_CASE_LIMIT_REQUESTED")
expander_dedup_case_limit_effective=$FT_EXPANDER_DEDUP_CASE_LIMIT
callee_unbound_reuse=$FT_CALLEE_UNBOUND_REUSE
callee_unbound_reuse_shadow=$FT_CALLEE_UNBOUND_REUSE_SHADOW
skip_completed_results=$SKIP_COMPLETED_RESULTS
error_only_rerun=$ERROR_ONLY_RERUN
debug=$EQBENCH_DEBUG
analysis_config_schema=eqbench-analysis-config-v7
matrix_publication_schema=eqbench-matrix-publication-manifest-v4
identical_fast_path=$EQBENCH_IDENTICAL_FAST_PATH
max_samples=$NEQ_MAX_SAMPLES
sample_filter=$NEQ_SAMPLE_FILTER
pair_filter=$NEQ_PAIR_FILTER
dry_run=$DRY_RUN
prefilter_source_count=$SOURCE_PAIR_COUNT
prefilter_source_census_digest=$PREFILTER_SOURCE_CENSUS_DIGEST
target_sources=$SOURCE_PAIR_COUNT
expected_full_source_pairs=$EXPECTED_FULL_SOURCE_PAIRS
function_policy=changed_functions_plus_recursive_source_callers
compile_axes=arm64,mips64 x clang,gcc x O0,O1,O2,O3
new_binary_count=16
old_binary_count=16
same_isa_pair_policy=arm64_B1_B8_and_mips64_B9_B16
expected_same_isa_pairs_per_function=128
expected_arm64_pairs_per_function=64
expected_mips64_pairs_per_function=64
source_pair_count=$SOURCE_PAIR_COUNT
source_pair_census_digest=$CENSUS_DIGEST
runner_script_sha256=$(sha256sum "$SCRIPT_DIR/neqbench_run_all_32jobs.sh" | awk '{print $1}')
start_time_utc=$RUN_START_TIME_UTC
hostname=$RUN_HOSTNAME
$RUN_GIT_STATE_LINES
analysis_source_digest_start=$ANALYSIS_SOURCE_DIGEST
runtime_run_id=$RUNTIME_RUN_ID
$EXECUTION_ENVIRONMENT_LINES
EOF
CONFIG_DIGEST="$("$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.execution_receipt --run-manifest "$RUN_MANIFEST_HEAD" --print-analysis-config-digest)"
# Issue #348: the execution environment digest (appended to the head) and the binding the
# children get, checked against the v7 config
validation_bind_concrete_identity "$PYTHON_BIN" "$RUN_MANIFEST_HEAD" || exit 1
# Issue #160 / #348: FULL scope, and a v7 run that must resume only its own identity
# (promotion on, a non-production mode, a rerun manifest), are admitted before writing
{ cat "$RUN_MANIFEST_HEAD"; printf 'analysis_config_digest=%s\n' "$CONFIG_DIGEST"; } \
    > "$RUN_TMP/run_manifest.candidate.txt"
rerun_manifest_given=0
[[ -n "$NEQ_RERUN_MANIFEST" ]] && rerun_manifest_given=1
validation_admit_full_scope_output "$PYTHON_BIN" "$OUTPUT_BASE_DIR" \
    "$RUN_TMP/run_manifest.candidate.txt" "$rerun_manifest_given" || exit 1
mkdir -p "$OUTPUT_BASE_DIR"
cp "$CENSUS" "$OUTPUT_BASE_DIR/neq_source_pairs.tsv"
cp "$PREFILTER_SOURCE_CENSUS_FILE" "$OUTPUT_BASE_DIR/prefilter_source_paths.txt"

FUNCTION_SELECTION_CENSUS_FILE="$OUTPUT_BASE_DIR/neq_function_selection.tsv"
FUNCTION_SELECTION_FAILURES_FILE="$OUTPUT_BASE_DIR/function_selection_failures.txt"
: > "$FUNCTION_SELECTION_CENSUS_FILE"
: > "$FUNCTION_SELECTION_FAILURES_FILE"
printf 'sample\tall_functions\tchanged_functions\tcaller_closure_functions\tselected_functions\n' \
    > "$FUNCTION_SELECTION_CENSUS_FILE"
TOTAL_PLANNED_FUNCTIONS=0
TOTAL_PLANNED_PAIR_JOBS=0
FUNCTION_SELECTION_INDEX=0
while IFS="$(printf '\t')" read -r sample new_source old_source; do
    [[ -n "$sample" ]] || continue
    FUNCTION_SELECTION_INDEX=$((FUNCTION_SELECTION_INDEX + 1))
    selection_dir="$OUTPUT_BASE_DIR/$sample"
    mkdir -p "$selection_dir"
    if ! "$PYTHON_BIN" "$FUNCTION_SELECTOR" \
        --new-source "$new_source" --old-source "$old_source" \
        --all-output "$selection_dir/functions.all.txt" \
        --changed-output "$selection_dir/changed_functions.txt" \
        --caller-output "$selection_dir/caller_closure.txt" \
        --selected-output "$selection_dir/functions.txt" \
        > "$selection_dir/function-selection-summary.txt" \
        2> "$selection_dir/function-selection.error"; then
        printf '%s\n' "$sample" >> "$FUNCTION_SELECTION_FAILURES_FILE"
        echo "Function selection failed for $sample; see $selection_dir/function-selection.error" >&2
        exit 1
    fi
    all_function_count="$(wc -l < "$selection_dir/functions.all.txt")"
    changed_function_count="$(wc -l < "$selection_dir/changed_functions.txt")"
    caller_closure_count="$(wc -l < "$selection_dir/caller_closure.txt")"
    selected_function_count="$(wc -l < "$selection_dir/functions.txt")"
    printf '%s\t%s\t%s\t%s\t%s\n' \
        "$sample" "$all_function_count" "$changed_function_count" \
        "$caller_closure_count" "$selected_function_count" \
        >> "$FUNCTION_SELECTION_CENSUS_FILE"
    TOTAL_PLANNED_FUNCTIONS=$((TOTAL_PLANNED_FUNCTIONS + selected_function_count))
    TOTAL_PLANNED_PAIR_JOBS=$((TOTAL_PLANNED_PAIR_JOBS + selected_function_count * EXPECTED_PAIRS_PER_FUNCTION))
    printf '[SELECTION %s/%s] %s: all=%s changed=%s caller_closure=%s selected=%s\n' \
        "$FUNCTION_SELECTION_INDEX" "$SOURCE_PAIR_COUNT" "$sample" \
        "$all_function_count" "$changed_function_count" \
        "$caller_closure_count" "$selected_function_count"
done < "$CENSUS"
if [[ -n "$NEQ_RERUN_MANIFEST" ]]; then
    TOTAL_PLANNED_PAIR_JOBS=${#NEQ_RERUN_TARGETS[@]}
    TOTAL_PLANNED_FUNCTIONS="$(awk -F '\t' '$1 == "NEQ" {seen[$2 FS $3]=1} END {print length(seen)}' "$NEQ_RERUN_MANIFEST")"
fi
FUNCTION_SELECTION_CENSUS_DIGEST="$(sha256sum "$FUNCTION_SELECTION_CENSUS_FILE" | awk '{print $1}')"

if (( DRY_RUN == 1 )); then
    cp "$CENSUS" "$OUTPUT_BASE_DIR/dry_run_sources.txt"
    echo "selected_sources=$SOURCE_PAIR_COUNT"
    echo "selected_functions=$TOTAL_PLANNED_FUNCTIONS"
    echo "planned_pair_jobs=$TOTAL_PLANNED_PAIR_JOBS"
    echo "pairs_per_function=$EXPECTED_PAIRS_PER_FUNCTION"
    printf '%s\n' "$ANALYSIS_TIMEOUT_MANIFEST_LINES"
    printf '%s\n' "$CONCRETE_MANIFEST_LINES"
    exit 0
fi

SUPERVISOR_KEY_ID=eqbench-neq-supervisor-v1; WORKER_KEY_ID=eqbench-neq-worker-v1
SUPERVISOR_KEY="$AUTHORITY_ROOT/supervisor.key"; WORKER_KEY="$AUTHORITY_ROOT/worker.key"
PAIR_PRIVATE_KEY="$AUTHORITY_ROOT/pair-status-ed25519.key"; PAIR_PUBLIC_KEY="$OUTPUT_BASE_DIR/pair-status-verification-key.json"
# Issue #170: 鍵を読む・書く・検証する区間だけ keyset の lock を保持する（窓の中で `&` を使わない）。
validation_lock_authority_keyset "$AUTHORITY_ROOT" "$OUTPUT_BASE_DIR" || exit 1
existing_status="$(find "$OUTPUT_BASE_DIR" -type f -name '*.pair-status.json' -print -quit)"
if [[ -n "$existing_status" && ( ! -s "$SUPERVISOR_KEY" || ! -s "$WORKER_KEY" || ! -s "$PAIR_PRIVATE_KEY" || ! -s "$PAIR_PUBLIC_KEY" ) ]]; then
    echo "Existing Neq authority evidence has no complete retained keyset" >&2
    exit 1
fi
PROCESS_KEY_WRITTEN=0
[[ -s "$SUPERVISOR_KEY" && -s "$WORKER_KEY" ]] || PROCESS_KEY_WRITTEN=1
validation_materialize_process_key "$SUPERVISOR_KEY" || exit 1
validation_materialize_process_key "$WORKER_KEY" || exit 1
validation_materialize_pair_status_keypair "$PYTHON_BIN" "$PAIR_PRIVATE_KEY" "$PAIR_PUBLIC_KEY" || exit 1
validation_unlock_authority_keyset || exit 1
# HMAC 鍵を新しく書いた run は、以降の書き込みも umask 077 で行う（main と同じ）。
if (( PROCESS_KEY_WRITTEN == 1 )); then umask 077; fi

PROCESS_CLEANUP_FAILURES="$OUTPUT_BASE_DIR/process_authority_cleanup_failures.txt"; : > "$PROCESS_CLEANUP_FAILURES"
# Issue #124 PR-124-C: cleanup 前に確認した dump 退避状態（診断のみ。cleanup 失敗
# の file とは別。あちらは run を止める判定と receipt の hash に使われる）。
STACK_DUMP_ARTIFACT_STATE_FILE="$OUTPUT_BASE_DIR/stack_dump_artifact_state.tsv"; : > "$STACK_DUMP_ARTIFACT_STATE_FILE"
EXPECTED_STATUS="$OUTPUT_BASE_DIR/expected_pair_status_paths.txt"; : > "$EXPECTED_STATUS"
VERIFIED_SKIPPED_STATUS="$OUTPUT_BASE_DIR/verified_skipped_pair_status_paths.txt"; : > "$VERIFIED_SKIPPED_STATUS"
COMPILE_FAILURE_SAMPLES_FILE="$OUTPUT_BASE_DIR/compile_failure_samples.txt"; : > "$COMPILE_FAILURE_SAMPLES_FILE"
MISSING_BINARY_AXES_FILE="$OUTPUT_BASE_DIR/missing_binary_axes.txt"; : > "$MISSING_BINARY_AXES_FILE"
FUNCTION_CENSUS_FAILURES_FILE="$OUTPUT_BASE_DIR/function_census_failures.txt"; : > "$FUNCTION_CENSUS_FAILURES_FILE"
USED_BUILD_RECEIPTS_FILE="$OUTPUT_BASE_DIR/used_build_receipts.jsonl"; : > "$USED_BUILD_RECEIPTS_FILE"

write_source_manifest() {
    local out="$1" new_source="$2" old_source="$3" tmp="$1.tmp.$$"
    "$PYTHON_BIN" - "$tmp" "$out" "$SCRIPT_DIR" "$new_source" "$old_source" <<'PY'
import hashlib, json, os, sys
from pathlib import Path
tmp, out, repo, new_path, old_path = sys.argv[1:]
root = Path(repo).resolve()
def item(kind, raw):
    path = Path(raw).resolve(strict=True)
    return {"variant": kind, "path": path.relative_to(root).as_posix(), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
data = {"schema": "neq-source-pair-manifest-v1", "sources": [item("new", new_path), item("old", old_path)]}
with open(tmp, "w", encoding="utf-8") as f:
    json.dump(data, f, indent=2, sort_keys=True); f.write("\n"); f.flush(); os.fsync(f.fileno())
os.replace(tmp, out)
PY
}
record_missing_variant_axes() {
    local sample="$1" variant="$2" source_dir="$3" id name
    for id in $IDS; do
        name="$(binary_name "$variant" "$id")"
        if [[ ! -f "$source_dir/$name" ]]; then
            printf '%s/%s/%s\n' "$sample" "$variant" "$id" >> "$MISSING_BINARY_AXES_FILE"
            MISSING_BINARY_COUNT=$((MISSING_BINARY_COUNT + 1))
        fi
    done
}

prepare_variant() {
    local source="$1" variant="$2" source_dir="$3" sample="$4"
    local build_dir build_receipt_file receipt_json id name install_failed
    local require_fresh_args=()
    VARIANT_BUILD_RECEIPT_JSON=""
    VARIANT_BUILD_RESOLUTION=""
    build_receipt_file="$source_dir/.$variant.eqbench-build-receipt.json"
    if [[ "$NEQ_RUN_SCOPE" == FULL_NEQ ]]; then
        require_fresh_args+=(--require-fresh)
    fi

    if [[ "$NEQ_BUILD_POLICY" != FRESH_ONLY && -s "$build_receipt_file" ]]; then
        if receipt_json="$("$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.eqbench_build_receipt \
            --repo-root "$SCRIPT_DIR" --receipt "$build_receipt_file" --validate \
            "${require_fresh_args[@]}" "${BINARY_ID_ARGS[@]}" 2>/dev/null)"; then
            VARIANT_BUILD_RECEIPT_JSON="$receipt_json"
            VARIANT_BUILD_RESOLUTION=VERIFIED_RECEIPT_REUSE
            return 0
        fi
    fi

    if [[ "$NEQ_BUILD_POLICY" != FRESH_ONLY && "$NEQ_RUN_SCOPE" == REPRESENTATIVE ]]; then
        install_failed=0
        for id in $IDS; do
            name="$(binary_name "$variant" "$id")"
            [[ -f "$source_dir/$name" ]] || { install_failed=1; break; }
        done
        if (( install_failed == 0 )); then
            if receipt_json="$("$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.eqbench_build_receipt \
                --repo-root "$SCRIPT_DIR" --receipt "$build_receipt_file" --materialize \
                --provenance-kind ADOPTED_PREBUILT --sample-identity "$sample/$variant" \
                --source "$source" --compile-script "$COMPILE_TEMPLATE" \
                --binary-root "$source_dir" --target-binary-root "$source_dir" \
                "${BINARY_ID_ARGS[@]}")"; then
                VARIANT_BUILD_RECEIPT_JSON="$receipt_json"
                VARIANT_BUILD_RESOLUTION=ADOPTED_PREBUILT
                return 0
            fi
        fi
    fi

    build_dir="$RUN_TMP/build/$CURRENT_PAIR_INDEX/$variant"
    mkdir -p "$build_dir"
    cp "$source" "$build_dir/$variant.c"
    cp "$COMPILE_TEMPLATE" "$build_dir/compile_all.sh"
    chmod +x "$build_dir/compile_all.sh"
    if ! (cd "$build_dir" && ./compile_all.sh "$variant.c") > "$OUTPUT_SAMPLE/compile_$variant.log" 2>&1; then
        return 1
    fi
    for id in $IDS; do
        name="$(binary_name "$variant" "$id")"
        cp "$build_dir/$name" "$source_dir/.$name.new"
        mv -f "$source_dir/.$name.new" "$source_dir/$name"
    done
    if ! receipt_json="$("$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.eqbench_build_receipt \
        --repo-root "$SCRIPT_DIR" --receipt "$build_receipt_file" --materialize \
        --provenance-kind FRESH_COMPILE --sample-identity "$sample/$variant" \
        --source "$source" --compile-script "$COMPILE_TEMPLATE" \
        --binary-root "$build_dir" --target-binary-root "$source_dir" \
        "${BINARY_ID_ARGS[@]}")"; then
        return 1
    fi
    VARIANT_BUILD_RECEIPT_JSON="$receipt_json"
    VARIANT_BUILD_RESOLUTION=FRESH_COMPILE
}

pair_status_is_skippable_for_run_mode() {
    local log="$1" target="$2" status mode decision
    status="$(printf '%s' "$log" | sed 's/\.log$/.pair-status.json/')"
    [[ -s "$log" && -s "$status" ]] || return 1
    if [[ "$ERROR_ONLY_RERUN" == 1 ]]; then mode=ERROR_ONLY; else mode=NORMAL_RESUME; fi
    if decision="$("$PYTHON_BIN" -m scripts.function_tracer_pcode.authority.decision.pair_status_authority \
        --validate-pair-status "$status" \
        --pair-log "$log" \
        --public-key "$PAIR_PUBLIC_KEY" \
        --expected-pair-target "$target" \
        "${PAIR_STATUS_RESUME_COMPAT_ARGS[@]}" \
        --resume-skip-mode "$mode" 2>/dev/null)"; then
        [[ "$decision" == SKIP ]] && return 0
    fi
    # Issue #348: a v7 run reuses only a signed status of the exact target (above)
    if [[ "$ERROR_ONLY_RERUN" == 1 && "$SUMMARY_REUSE_PERMITTED" == 1 ]] \
        && [[ "$("$PYTHON_BIN" -m scripts.function_tracer_pcode.authority.decision.pair_status_authority \
            --legacy-pair-target-match "$status" --expected-pair-target "$target" \
            2>/dev/null)" == MATCH ]] \
        && legacy_outcome="$("$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.result_summary \
            --classify-log --allow-legacy-log "$log" 2>/dev/null)"; then
        case "$legacy_outcome" in
            EQ|NOT_EQ|UNKNOWN|TIMEOUT) return 0 ;;
        esac
    fi
    return 1
}
function_summary_all_pairs_reusable() {
    local function_dir="$1" expected="$2" summary="$1/results_summary.txt"
    [[ -s "$summary" && "$expected" -gt 0 ]] || return 1
    awk -F: -v expected="$expected" '
        /^[[:space:]]*Total pairs[[:space:]]*:/ { gsub(/[[:space:]]/, "", $2); total=$2 }
        /^[[:space:]]*Error[[:space:]]*:/ { gsub(/[[:space:]]/, "", $2); error=$2 }
        /^[[:space:]]*Incomplete[[:space:]]*:/ { gsub(/[[:space:]]/, "", $2); incomplete=$2 }
        END { exit !(total == expected && error == 0 && incomplete == 0) }
    ' "$summary" || return 1
    [[ "$(find "$function_dir" -maxdepth 1 -type f -name '*.log' | wc -l)" -eq "$expected" \
        && "$(find "$function_dir" -maxdepth 1 -type f -name '*.pair-status.json' | wc -l)" -eq "$expected" ]]
}

summary_pair_files_reusable() {
    local log="$1" status="$2"
    [[ -s "$log" && -s "$status" ]] || return 1
    "$PYTHON_BIN" -c 'import json, sys; value=json.load(open(sys.argv[1], encoding="utf-8")); sys.exit(0 if isinstance(value, dict) else 1)' \
        "$status" >/dev/null 2>&1
}
declare -A SUMMARY_ERROR_PAIRS=()
SUMMARY_ERROR_PAIRS_READY=0

load_error_only_summary_pairs() {
    local function_dir="$1" summary="$1/results_summary.txt" error_count
    SUMMARY_ERROR_PAIRS_READY=0
    SUMMARY_ERROR_PAIRS=()
    [[ -s "$summary" ]] || return 0
    error_count="$(awk -F: '
        /^[[:space:]]*Error[[:space:]]*:/ { gsub(/[[:space:]]/, "", $2); print $2; exit }
    ' "$summary")"
    [[ "$error_count" =~ ^[0-9]+$ ]] || return 0
    (( error_count > 0 )) || return 0
    local -a error_pairs=()
    mapfile -t error_pairs < <("$PYTHON_BIN" -m \
        scripts.function_tracer_pcode.reporting.result_summary \
        --error-pairs --matrix NEQ "$summary")
    if (( ${#error_pairs[@]} != error_count )); then
        echo "ERROR-only summary census mismatch: $summary (count=$error_count parsed=${#error_pairs[@]})" >&2
        return 1
    fi
    local pair
    for pair in "${error_pairs[@]}"; do SUMMARY_ERROR_PAIRS["$pair"]=1; done
    SUMMARY_ERROR_PAIRS_READY=1
}
progress_update() {
    local sample="$1" function="$2" left_id="$3" right_id="$4" status="$5"
    {
        flock -x 9
        local completed remaining
        completed="$(cat "$PROGRESS_COUNT_FILE")"
        completed=$((completed + 1))
        printf '%s\n' "$completed" > "$PROGRESS_COUNT_FILE"
        remaining=$((TOTAL_PLANNED_PAIR_JOBS - completed))
        printf '[PROGRESS] completed=%s/%s remaining=%s sample=%s function=%s pair=%s<->%s status=%s\n' \
            "$completed" "$TOTAL_PLANNED_PAIR_JOBS" "$remaining" \
            "$sample" "$function" "$left_id" "$right_id" "$status"
    } 9>"$PROGRESS_LOCK_FILE"
}
progress_skip_function() {
    local sample="$1" function="$2" count="$3"
    {
        flock -x 9
        local completed remaining
        completed="$(cat "$PROGRESS_COUNT_FILE")"
        completed=$((completed + count))
        printf '%s\n' "$completed" > "$PROGRESS_COUNT_FILE"
        remaining=$((TOTAL_PLANNED_PAIR_JOBS - completed))
        printf '[PROGRESS] completed=%s/%s remaining=%s sample=%s function=%s status=SUMMARY_SKIPPED count=%s\n' \
            "$completed" "$TOTAL_PLANNED_PAIR_JOBS" "$remaining" "$sample" "$function" "$count"
    } 9>"$PROGRESS_LOCK_FILE"
}
run_pair() {
    local sample_position="${11}" function_position="${12}" function_total="${13}"
    local sample="$1" function="$2" left_id="$3" right_id="$4" left="$5" right="$6" out="$7" count="$8" total="$9" target="${10}"
    local log="$out/$function"_"$left_id"_"$right_id.log"
    local pair_stem="$function"_"$left_id"_"$right_id" started_at finished_at
    local metrics_dir="$out/.runtime-metrics"
    # 実行境界（Issue #124 PR-124-B/C、#204、#160、評価計画 v2 PR-A）。前回 execution の
    # pair-status・journal・stack dump とその状態・分類失敗の record・runtime receipt を消し、
    # 消えたことを確かめてから解析を始める。確かめられなければ解析を始めない。
    if ! validation_open_pair_execution "$out" "$pair_stem"; then
        printf '[%s/%s] [%s %s/%s pair=%s/%s] %s <-> %s : BOUNDARY_FAILED (no analysis started)\n' \
            "$sample_position" "$SOURCE_PAIR_COUNT" "$sample" \
            "$function_position" "$function_total" "$count" "$total" "$left_id" "$right_id"
        return 1
    fi
    local journal_file="${log%.log}.stage.jsonl"
    local dump_artifact="$metrics_dir/$pair_stem.stack-dump.txt"
    local dump_status="$metrics_dir/$pair_stem.stack-dump.status.json"
    local classification_failure="$metrics_dir/$pair_stem.classification-failure.json"
    local pair_tmp
    pair_tmp="$(mktemp -d "$RUN_TMP/pair.XXXXXX")"
    started_at="$(date +%s.%N)"
    local nonce identity result_id source_fp stream exec_nonce checkpoint authority status_file detail ec=0
    nonce="$("$PYTHON_BIN" -c 'import secrets; print(secrets.token_hex(24))')"
    identity="$(PYTHONWARNINGS=ignore::RuntimeWarning "$PYTHON_BIN" -m scripts.function_tracer_pcode.authority.decision.production_cutover --print-production-execution-identity --binary1-path "$left" --binary2-path "$right" --binary1-id "$left_id" --binary2-id "$right_id" --function-name1 "$function" --function-name2 "$function" --result-entry-occurrence-nonce "$nonce")"
    IFS=$'\t' read -r result_id source_fp stream <<< "$identity"
    exec_nonce="$(printf '%s' "$result_id" | sed 's/^production-pilot-//')"; checkpoint="$RUN_TMP/process-authority"; authority="$checkpoint/$exec_nonce/supervisor-projection.json"; mkdir -p "$checkpoint"
    # 評価計画 v2 PR-B: この execution がこの nonce で pair を始めることを、解析より前に残す
    # （kill されても、署名済みの status をこの execution に結び付けられる）。残せなければ
    # 解析を始めない。
    if ! validation_execution_chain "$PYTHON_BIN" issue --root "$OUTPUT_BASE_DIR" \
        --run-id "$RUNTIME_RUN_ID" --execution-nonce "$exec_nonce" \
        --pair-status "$out/$pair_stem.pair-status.json" --target-file "$target"; then
        rm -rf "$pair_tmp"
        printf '[%s/%s] [%s %s/%s pair=%s/%s] %s <-> %s : ISSUE_FAILED (no analysis started)\n' \
            "$sample_position" "$SOURCE_PAIR_COUNT" "$sample" \
            "$function_position" "$function_total" "$count" "$total" "$left_id" "$right_id"
        return 1
    fi
    # Issue #160: receipt は pair-status と同じ execution_nonce で束縛する。値は引数で渡す。
    local -a receipt_args=(
        --metrics-dir "$metrics_dir" --stem "$pair_stem"
        --function-name "$function" --left-binary-id "$left_id"
        --right-binary-id "$right_id" --execution-nonce "$exec_nonce"
        --run-id "$RUNTIME_RUN_ID"
        --started-at-epoch "$started_at" --cpu-tokens "$EQBENCH_CPU_TOKENS"
        --pair-cpu-tokens "$EQBENCH_PAIR_CPU_TOKENS"
        --parallel-jobs-requested "$PARALLEL_JOBS_REQUESTED"
        --parallel-jobs-effective "$PARALLEL_JOBS"
    )
    validation_write_pair_runtime_receipt "$PYTHON_BIN" --state RUNNING "${receipt_args[@]}"
    # Issue #124 PR-124-B: journal は log の隣、stack dump の一時先は checkpoint
    # 配下（cleanup で消える）、journal に正本として渡す退避先は run dir 配下。
    # 退避そのものは supervisor 側の責務（PR-124-C）。
    local dump_tmp
    dump_tmp="$checkpoint/$exec_nonce/stack-dump.txt"
    local -a supervisor_cmd=("$PYTHON_BIN" -m scripts.function_tracer_pcode.authority.process.supervisor_command --checkpoint-root "$checkpoint" --authority-output "$authority" --working-directory "$SCRIPT_DIR" --execution-nonce "$exec_nonce" --result-occurrence-id "$result_id" --source-snapshot-fingerprint "$source_fp" --stream-id "$stream" --deadline-policy-digest "$(printf 'neq:%s:%s' "$PAIR_PROCESS_TIMEOUT_SECONDS" "$PAIR_PROCESS_KILL_AFTER_SECONDS" | sha256sum | awk '{print $1}')" --supervisor-signing-key-id "$SUPERVISOR_KEY_ID" --supervisor-signing-key-file "$SUPERVISOR_KEY" --worker-signing-key-id "$WORKER_KEY_ID" --worker-signing-key-file "$WORKER_KEY" --timeout-seconds "$PAIR_PROCESS_TIMEOUT_SECONDS" --kill-grace-seconds "$PAIR_PROCESS_KILL_AFTER_SECONDS" --allow-child-exit-resolution --stage-journal "$journal_file" --stack-dump-file "$dump_tmp" --stack-dump-artifact "$dump_artifact" --diagnostic-status-output "$dump_status" --stack-dump-lead-seconds "$PAIR_STACK_DUMP_LEAD_SECONDS" -- env TMPDIR="$pair_tmp" TEMP="$pair_tmp" TMP="$pair_tmp" UNKNOWN_TAXONOMY_V2_RESULT_ENTRY_OCCURRENCE_NONCE="$nonce" FT_EXPANDER_DEDUP_CASE_LIMIT="$FT_EXPANDER_DEDUP_CASE_LIMIT" FT_CALLEE_UNBOUND_REUSE="$FT_CALLEE_UNBOUND_REUSE" FT_CALLEE_UNBOUND_REUSE_SHADOW="$FT_CALLEE_UNBOUND_REUSE_SHADOW" "$PYTHON_BIN" -m scripts.function_tracer_pcode.cli.main --equiv "$left" "$right" --binary-ids "$left_id" "$right_id" -f "$function" --emit-result-json --equiv-timeout "$EQUIV_TIMEOUT" --timeout "$DECOMPILE_TIMEOUT" --pairwise-timeout "$PAIRWISE_TIMEOUT" --pairwise-timeout-hard "$PAIRWISE_TIMEOUT_HARD" --stage-journal "$journal_file" --stack-dump-file "$dump_tmp" --stack-dump-artifact "$dump_artifact")
    # Issue #106 PR-106-B: empty when ANALYSIS_TIMEOUT=0 (the pre-deadline argv).
    supervisor_cmd+=( ${ANALYSIS_TIMEOUT_CLI_ARGS[@]+"${ANALYSIS_TIMEOUT_CLI_ARGS[@]}"} )
    # Issue #323 (C4): the resolver always sets it (the off flag when no stage is
    # effective; a run whose resolver failed has already stopped with exit 1).
    supervisor_cmd+=( ${CONCRETE_CLI_ARGS[@]+"${CONCRETE_CLI_ARGS[@]}"} )
    if [[ "$EQBENCH_IDENTICAL_FAST_PATH" == "0" ]]; then supervisor_cmd+=( --no-identical-fast-path ); fi
    if [[ "$EQBENCH_DEBUG" == "1" ]]; then supervisor_cmd+=( -d ); fi
    # Issue #160: この execution の計測は supervisor の全呼び出し（初回と再開）。Eq と同じく呼び出しごとに
    # 別の usage file に GNU time で測り、集約は receipt writer に任せる（再開分で初回を上書きしない）。
    local -a usage_args=(--resource-usage "$pair_tmp/resource-usage.1.txt")
    "${VALIDATION_SUPERVISOR_TIME[@]}" -o "$pair_tmp/resource-usage.1.txt" \
        "${supervisor_cmd[@]}" > "$log" 2>&1 || ec=$?
    if ! supervisor_projection_is_terminal "$authority"; then
        echo "Supervisor recovery: resuming non-terminal projection before classification" >> "$log"
        usage_args+=(--resource-usage "$pair_tmp/resource-usage.2.txt")
        if "${VALIDATION_SUPERVISOR_TIME[@]}" -o "$pair_tmp/resource-usage.2.txt" \
            "${supervisor_cmd[@]}" >> "$log" 2>&1; then ec=0; else ec=$?; fi
    fi
    finished_at="$(date +%s.%N)"
    status_file="$out/$function"_"$left_id"_"$right_id.pair-status.json"
    "$PYTHON_BIN" -m scripts.function_tracer_pcode.authority.decision.canonical_result --classify-pair-log "$log" --supervisor-projection "$authority" --checkpoint-root "$checkpoint" --execution-nonce "$exec_nonce" --supervisor-signing-key-id "$SUPERVISOR_KEY_ID" --supervisor-signing-key-file "$SUPERVISOR_KEY" --worker-signing-key-id "$WORKER_KEY_ID" --worker-signing-key-file "$WORKER_KEY" --pair-status-signing-private-key-file "$PAIR_PRIVATE_KEY" --pair-status-verification-key-file "$PAIR_PUBLIC_KEY" --pair-execution-target-file "$target" --classification-diagnostic-log "$log" --classification-failure-output "$classification_failure" --pair-status-output "$status_file" || true
    # 結果を確定とするかは分類器の exit code ではなく、公開された status を
    # validation_resolve_pair_execution（署名・target・正規の終端・この execution の nonce）が
    # 決める。確定した結果（ERROR / TIMEOUT を含む）は再利用される確定結果で、未完了
    # （INCOMPLETE）とは区別する。pair job の exit code は validation_conclude_pair_job が
    # 決める（Issue #276: Eq と同じ規則）。
    local resolution status error_kind child_returncode resolution_ec=0 cleanup_ec=0 pair_ec
    resolution="$(validation_resolve_pair_execution "$PYTHON_BIN" "$status_file" "$target" \
        "$PAIR_PUBLIC_KEY" "$exec_nonce" "$classification_failure" 2>> "$log")" || resolution_ec=$?
    IFS=$'\t' read -r status error_kind child_returncode <<< "$resolution"
    if (( resolution_ec != 0 )) || [[ -z "$status" ]]; then
        status=INCOMPLETE
        [[ -n "${error_kind:-}" ]] || error_kind="PAIR_STATUS_AUTHORITY_INVALID"
        [[ -n "${child_returncode:-}" ]] || child_returncode="-"
    fi
    # Issue #124 PR-124-C: cleanup より前に dump 退避状態を確認して記録する。
    # cleanup 自体は従来どおり必ず実行し、失敗の扱いも変えない。
    validation_record_stack_dump_state "$STACK_DUMP_ARTIFACT_STATE_FILE" "$sample" "$function"_"$left_id"_"$right_id" "$dump_status" "$dump_artifact" "$log"
    "$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.process_authority_cleanup --tmp-root "$EQBENCH_TMPDIR" --run-tmpdir "$RUN_TMP" --checkpoint-root "$checkpoint" --execution-nonce "$exec_nonce" || { printf '%s\t%s\t%s\n' "$sample" "$function" "$exec_nonce" >> "$PROCESS_CLEANUP_FAILURES"; cleanup_ec=1; }
    validation_write_pair_runtime_receipt "$PYTHON_BIN" --state COMPLETED \
        "${receipt_args[@]}" "${usage_args[@]}" --finished-at-epoch "$finished_at" \
        --status "$status" --error-kind "$error_kind" --child-returncode "$child_returncode"
    # usage file は receipt を書くまで残す（pair_tmp は child の TMPDIR でもある）。
    rm -rf "$pair_tmp"
    progress_update "$sample" "$function" "$left_id" "$right_id" "$status"
    printf '[%s/%s] [%s %s/%s pair=%s/%s] %s <-> %s : %s\n' \
        "$sample_position" "$SOURCE_PAIR_COUNT" "$sample" \
        "$function_position" "$function_total" "$count" "$total" \
        "$left_id" "$right_id" "$status"
    # Issue #276: 確定した結果（ERROR を含む）は pair job の失敗ではない。未完了は 3、
    # cleanup の失敗は 1（2 本の runner で同じ owner）。
    validation_conclude_pair_job "$status" "$cleanup_ec" && pair_ec=0 || pair_ec=$?
    return "$pair_ec"
}
# Per-function summary, produced by the cross-function pair scheduler once
# every pair job of the function directory (the group key) has been reaped.
write_function_results_summary() {
    local function_dir="$1" function="$2"
    find "$function_dir" -maxdepth 1 -type f -name '*.log' -print0 > "$function_dir/.summary-log-paths.list0"
    "$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.result_summary --function-summary --canonical-only --function-name "$function" --summary-level compact --log-list0 "$function_dir/.summary-log-paths.list0" > "$function_dir/results_summary.txt" || true
}
pair_scheduler_init "$PARALLEL_JOBS" write_function_results_summary RUN_PAIR_FAILURES

RUN_MANIFEST="$OUTPUT_BASE_DIR/run_manifest.txt"
PREVIOUS_RUN_MANIFEST="$RUN_TMP/previous-run-manifest.txt"
if [[ -s "$RUN_MANIFEST" ]]; then cp "$RUN_MANIFEST" "$PREVIOUS_RUN_MANIFEST"; fi
RUN_MANIFEST_CANDIDATE="$RUN_TMP/run_manifest.candidate.txt"
{
    cat "$RUN_MANIFEST_HEAD"
    cat <<EOF
function_selection_census_file=$(basename "$FUNCTION_SELECTION_CENSUS_FILE")
function_selection_census_digest=$FUNCTION_SELECTION_CENSUS_DIGEST
planned_functions=$TOTAL_PLANNED_FUNCTIONS
planned_pair_jobs=$TOTAL_PLANNED_PAIR_JOBS
analysis_config_digest=$CONFIG_DIGEST
EOF
} > "$RUN_MANIFEST_CANDIDATE"
validation_install_file_atomically "$RUN_MANIFEST_CANDIDATE" "$RUN_MANIFEST" || {
    echo "Error: could not install run manifest: $RUN_MANIFEST" >&2
    exit 1
}
# 評価計画 v2 PR-B: この execution の開始の記録（.executions/<runtime_run_id>/、上書きしない）。
# pair を始める前に残せなければ、run を始めない。
validation_execution_chain "$PYTHON_BIN" start --root "$OUTPUT_BASE_DIR" \
    --run-id "$RUNTIME_RUN_ID" --manifest "$RUN_MANIFEST" || {
    chain_ec=$?
    echo "Error: could not record the start of this execution under $OUTPUT_BASE_DIR/.executions" >&2
    exit "$chain_ec"
}
# Issue #276: pair job の結論（確定した ERROR と未完了）を数える file（run の tmp）。
VALIDATION_PAIR_CONCLUSIONS_FILE="$RUN_TMP/pair-conclusions.txt"
: > "$VALIDATION_PAIR_CONCLUSIONS_FILE"
export VALIDATION_PAIR_CONCLUSIONS_FILE
PAIR_STATUS_RESUME_COMPAT_ARGS=()
SUMMARY_SHORTCUT_AUTHORIZED=0
if compatible_identity="$("$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.execution_receipt \
    --run-manifest "$RUN_MANIFEST" --resume-compatibility-root "$OUTPUT_BASE_DIR" \
    --current-source-digest "$ANALYSIS_SOURCE_DIGEST" \
    --print-compatible-analysis-config-digest 2>/dev/null)"; then
    IFS=$'\t' read -r compatible_config_digest compatible_source_digest <<< "$compatible_identity"
    PAIR_STATUS_RESUME_COMPAT_ARGS=(
        --compatible-analysis-config-digest "$compatible_config_digest"
        --compatible-analysis-source-digest "$compatible_source_digest"
    )
    if [[ "$compatible_source_digest" == "$ANALYSIS_SOURCE_DIGEST" ]]; then
        SUMMARY_SHORTCUT_AUTHORIZED=1
    fi
fi
if [[ -s "$PREVIOUS_RUN_MANIFEST" ]]; then
    if previous_manifest_identity="$("$PYTHON_BIN" -m \
        scripts.function_tracer_pcode.reporting.execution_receipt \
        --run-manifest "$RUN_MANIFEST" \
        --resume-compatibility-manifest "$PREVIOUS_RUN_MANIFEST" \
        --print-compatible-manifest-analysis-identity 2>/dev/null)"; then
        IFS=$'\t' read -r previous_config_digest previous_source_digest \
            <<< "$previous_manifest_identity"
        # A previous manifest is a compatibility hint for pair-level signed
        # validation when publication/receipt JSON is absent.  Do not replace
        # a stronger publication identity if one was already accepted.
        if (( ${#PAIR_STATUS_RESUME_COMPAT_ARGS[@]} == 0 )); then
            PAIR_STATUS_RESUME_COMPAT_ARGS=(
                --compatible-analysis-config-digest "$previous_config_digest"
                --compatible-analysis-source-digest "$previous_source_digest"
            )
        fi
        previous_source_end="$(awk -F= '$1 == "analysis_source_digest_end" { print $2 }' \
            "$PREVIOUS_RUN_MANIFEST")"
        if [[ "$previous_source_digest" == "$ANALYSIS_SOURCE_DIGEST" \
            && "$previous_source_end" == "$ANALYSIS_SOURCE_DIGEST" \
            && "$previous_config_digest" == "$CONFIG_DIGEST" ]]; then
            SUMMARY_SHORTCUT_AUTHORIZED=1
        fi
    fi
fi

PROGRESS_COUNT_FILE="$RUN_TMP/progress.completed"
PROGRESS_LOCK_FILE="$RUN_TMP/progress.lock"
printf '0\n' > "$PROGRESS_COUNT_FILE"
touch "$PROGRESS_LOCK_FILE"
printf '[PROGRESS] planned samples=%s functions=%s pair_jobs=%s pairs_per_function=%s remaining=%s\n' \
    "$SOURCE_PAIR_COUNT" "$TOTAL_PLANNED_FUNCTIONS" \
    "$TOTAL_PLANNED_PAIR_JOBS" "$EXPECTED_PAIRS_PER_FUNCTION" \
    "$TOTAL_PLANNED_PAIR_JOBS"

RUN_PAIR_FAILURES=0
RUN_COMPILE_FAILURES=0
FUNCTION_CENSUS_FAILURES=0
MISSING_BINARY_COUNT=0
EXPECTED_BINARY_COUNT=0
COMPILED_BINARY_COUNT=0
TOTAL_FUNCTIONS=0
COMPLETED_SAMPLES=0
SKIPPED_SAMPLES=0
TOTAL_PAIR_JOBS=0
TOTAL_SCHEDULED_PAIR_JOBS=0
TOTAL_SKIPPED_PAIR_JOBS=0
CURRENT_PAIR_INDEX=0
CURRENT_SAMPLE_INDEX=0
while IFS="$(printf '\t')" read -r sample new_source old_source; do
    [[ -n "$sample" ]] || continue
    CURRENT_SAMPLE_INDEX=$((CURRENT_SAMPLE_INDEX + 1))
    dir="$(dirname "$new_source")"; new="$(basename "$new_source" .c)"; old="$(basename "$old_source" .c)"
    source_dir="$dir/source"; OUTPUT_SAMPLE="$OUTPUT_BASE_DIR/$sample"; mkdir -p "$source_dir" "$OUTPUT_SAMPLE"
    cmp -s "$new_source" "$source_dir/$new.c" || cp "$new_source" "$source_dir/$new.c"
    cmp -s "$old_source" "$source_dir/$old.c" || cp "$old_source" "$source_dir/$old.c"
    cp "$COMPILE_TEMPLATE" "$source_dir/compile_all.sh"; chmod +x "$source_dir/compile_all.sh"
    manifest="$source_dir/.$new-$old.neq-source-pair-manifest.json"; write_source_manifest "$manifest" "$new_source" "$old_source"
    CURRENT_PAIR_INDEX=$((CURRENT_PAIR_INDEX + 1))
    "$PYTHON_BIN" "$FUNCTION_LISTER" "$new_source" | sort -u > "$RUN_TMP/new.functions"
    "$PYTHON_BIN" "$FUNCTION_LISTER" "$old_source" | sort -u > "$RUN_TMP/old.functions"
    if ! cmp -s "$RUN_TMP/new.functions" "$RUN_TMP/old.functions"; then
        diff -u "$RUN_TMP/new.functions" "$RUN_TMP/old.functions" > "$OUTPUT_SAMPLE/function-census.diff" || true
        printf '%s\n' "$sample" >> "$FUNCTION_CENSUS_FAILURES_FILE"
        FUNCTION_CENSUS_FAILURES=$((FUNCTION_CENSUS_FAILURES + 1))
        RUN_PAIR_FAILURES=$((RUN_PAIR_FAILURES + 1))
        continue
    fi
    functions_file="$OUTPUT_SAMPLE/functions.txt"
    function_total="$(wc -l < "$functions_file")"
    function_position=0
    EXPECTED_BINARY_COUNT=$((EXPECTED_BINARY_COUNT + 32))
    new_ready=1
    if ! prepare_variant "$new_source" "$new" "$source_dir" "$sample"; then
        new_ready=0
        printf '%s/%s\n' "$sample" "$new" >> "$COMPILE_FAILURE_SAMPLES_FILE"
        RUN_COMPILE_FAILURES=$((RUN_COMPILE_FAILURES + 1))
        record_missing_variant_axes "$sample" "$new" "$source_dir"
    else
        COMPILED_BINARY_COUNT=$((COMPILED_BINARY_COUNT + 16))
        printf '%s\n' "$VARIANT_BUILD_RECEIPT_JSON" >> "$USED_BUILD_RECEIPTS_FILE"
    fi
    old_ready=1
    if ! prepare_variant "$old_source" "$old" "$source_dir" "$sample"; then
        old_ready=0
        printf '%s/%s\n' "$sample" "$old" >> "$COMPILE_FAILURE_SAMPLES_FILE"
        RUN_COMPILE_FAILURES=$((RUN_COMPILE_FAILURES + 1))
        record_missing_variant_axes "$sample" "$old" "$source_dir"
    else
        COMPILED_BINARY_COUNT=$((COMPILED_BINARY_COUNT + 16))
        printf '%s\n' "$VARIANT_BUILD_RECEIPT_JSON" >> "$USED_BUILD_RECEIPTS_FILE"
    fi
    if (( new_ready == 0 || old_ready == 0 )); then
        RUN_PAIR_FAILURES=$((RUN_PAIR_FAILURES + 1))
        continue
    fi
    COMPLETED_SAMPLES=$((COMPLETED_SAMPLES + 1))
    while IFS= read -r function; do
        [[ -n "$function" ]] || continue
        function_position=$((function_position + 1))
        TOTAL_FUNCTIONS=$((TOTAL_FUNCTIONS + 1))
        function_dir="$OUTPUT_SAMPLE/$function"; mkdir -p "$function_dir"; total="$(rerun_pair_count "$sample" "$function")"; count=0
        # Issue #348: no summary-based reuse in a v7 run (SUMMARY_REUSE_PERMITTED=0)
        if [[ "$SUMMARY_REUSE_PERMITTED" == 1 ]] \
            && [[ ("$SUMMARY_SHORTCUT_AUTHORIZED" == 1 || "$ERROR_ONLY_RERUN" == 1) ]] \
            && [[ "$SKIP_COMPLETED_RESULTS" != 0 || "$ERROR_ONLY_RERUN" != 0 ]] \
            && function_summary_all_pairs_reusable "$function_dir" "$total"; then
            while IFS= read -r status_file; do
                printf '%s\n' "${status_file#$OUTPUT_BASE_DIR/}" >> "$EXPECTED_STATUS"
                printf '%s\n' "${status_file#$OUTPUT_BASE_DIR/}" >> "$VERIFIED_SKIPPED_STATUS"
            done < <(find "$function_dir" -maxdepth 1 -type f -name '*.pair-status.json' -print | sort)
            TOTAL_PAIR_JOBS=$((TOTAL_PAIR_JOBS + total))
            TOTAL_SKIPPED_PAIR_JOBS=$((TOTAL_SKIPPED_PAIR_JOBS + total))
            progress_skip_function "$sample" "$function" "$total"
            printf '[%s/%s] [%s %s/%s] summary shortcut: skipped %s/%s pairs\n' \
                "$CURRENT_SAMPLE_INDEX" "$SOURCE_PAIR_COUNT" "$sample" \
                "$function_position" "$function_total" "$total" "$total"
            continue
        fi
        SUMMARY_ERROR_PAIRS_READY=0
        SUMMARY_ERROR_PAIRS=()
        if [[ "$ERROR_ONLY_RERUN" == 1 && "$SUMMARY_REUSE_PERMITTED" == 1 ]] \
            && ! load_error_only_summary_pairs "$function_dir"; then
            RUN_PAIR_FAILURES=$((RUN_PAIR_FAILURES + 1))
            continue
        fi
        if (( SUMMARY_ERROR_PAIRS_READY )); then
            error_pair_list="$(printf '%s\n' "${!SUMMARY_ERROR_PAIRS[@]}" | sort | paste -sd, -)"
            printf '[%s] [%s] ERROR-only summary: selected %s/%s ERROR pair(s): %s\n' \
                "$sample" "$function" "${#SUMMARY_ERROR_PAIRS[@]}" "$total" "$error_pair_list"
        fi
        pair_scheduler_open_group "$function_dir" "$function"
        for pair in "${ANALYSIS_PAIR_IDS[@]}"; do
            pair_selected "$pair" || continue
            rerun_target_selected "$sample" "$function" "$pair" || continue
            left_id="${pair%%_O_*}"; right_id="O_${pair#*_O_}"
            left_binary_id="${left_id#N_}"; right_binary_id="${right_id#O_}"
            left="$source_dir/$(binary_name "$new" "$left_binary_id")"; right="$source_dir/$(binary_name "$old" "$right_binary_id")"; count=$((count + 1)); TOTAL_PAIR_JOBS=$((TOTAL_PAIR_JOBS + 1))
            log="$function_dir/$function"_"$pair.log"; status_file="$function_dir/$function"_"$pair.pair-status.json"
            summary_force_schedule=0
            if (( SUMMARY_ERROR_PAIRS_READY )) \
                && [[ -n "${SUMMARY_ERROR_PAIRS[$pair]:-}" ]]; then
                # The historical function summary is the ERROR-only
                # scheduling authority.  Do not let a stale/valid
                # terminal status or a different analysis digest hide
                # a pair explicitly classified as ERROR there.
                summary_force_schedule=1
            elif (( SUMMARY_ERROR_PAIRS_READY )); then
                if summary_pair_files_reusable "$log" "$status_file"; then
                    printf '%s\n' "${status_file#$OUTPUT_BASE_DIR/}" >> "$VERIFIED_SKIPPED_STATUS"
                    TOTAL_SKIPPED_PAIR_JOBS=$((TOTAL_SKIPPED_PAIR_JOBS + 1))
                    progress_update "$sample" "$function" "$left_id" "$right_id" "SKIPPED"
                    continue
                fi
                # A summary non-ERROR pair with a missing or malformed
                # artifact is incomplete and must be repaired.
                summary_force_schedule=1
            fi
            target="$RUN_TMP/$TOTAL_PAIR_JOBS.target.json"
            printf '%s\n' "$status_file" | sed "s#^$OUTPUT_BASE_DIR/##" >> "$EXPECTED_STATUS"
            "$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.execution_identity --repo-root "$SCRIPT_DIR" --build-pair-target --sample-identity "$sample" --output-sample-relative-path "$sample" --function-name "$function" --left-binary-id "$left_id" --right-binary-id "$right_id" --source-path "$manifest" --left-binary-path "$left" --right-binary-path "$right" --analysis-source-digest "$ANALYSIS_SOURCE_DIGEST" --analysis-config-digest "$CONFIG_DIGEST" --concrete-execution-binding-digest "$CONCRETE_EXECUTION_BINDING_DIGEST" --execution-environment-digest "$EXECUTION_ENVIRONMENT_DIGEST" > "$target"
            if (( ! summary_force_schedule )) \
                && [[ "$SKIP_COMPLETED_RESULTS" != 0 || "$ERROR_ONLY_RERUN" != 0 ]] \
                && pair_status_is_skippable_for_run_mode "$log" "$target"; then
                printf '%s\n' "${status_file#$OUTPUT_BASE_DIR/}" >> "$VERIFIED_SKIPPED_STATUS"
                TOTAL_SKIPPED_PAIR_JOBS=$((TOTAL_SKIPPED_PAIR_JOBS + 1))
                progress_update "$sample" "$function" "$left_id" "$right_id" "SKIPPED"
                continue
            fi
            pair_scheduler_wait_for_slot
            TOTAL_SCHEDULED_PAIR_JOBS=$((TOTAL_SCHEDULED_PAIR_JOBS + 1))
            pair_scheduler_launch_job "$function_dir" \
                run_pair "$sample" "$function" "$left_id" "$right_id" "$left" "$right" "$function_dir" "$count" "$total" "$target" \
                "$CURRENT_SAMPLE_INDEX" "$function_position" "$function_total"
        done
        # results_summary.txt is written by the scheduler's completion hook
        # once the last pair of this function has been reaped.
        pair_scheduler_close_group "$function_dir"
    done < "$functions_file"
done < "$CENSUS"
pair_scheduler_finalize
find "$OUTPUT_BASE_DIR" -type f -name '*.log' ! -name 'compile_*.log' ! -name 'run_stdout.log' -print0 > "$OUTPUT_BASE_DIR/.overall-summary-log-paths.list0"
"$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.result_summary \
    --overall-summary --canonical-only --summary-level "$VALIDATION_SUMMARY_LEVEL" \
    --health-summary-json "$OUTPUT_BASE_DIR/run_health_summary.json" \
    --health-summary-text "$OUTPUT_BASE_DIR/run_health_summary.txt" \
    --log-list0 "$OUTPUT_BASE_DIR/.overall-summary-log-paths.list0" \
    > "$OUTPUT_BASE_DIR/overall_summary.txt" || true
# Issue #104: benchmark validation gate (after the health summary, before the receipt).
validation_run_benchmark_gate "$OUTPUT_BASE_DIR" "$NEQ_ROOT" "$SCRIPT_DIR"
# Issue #124 PR-124-C: TIMEOUT 診断を run_health_summary へ merge（gate の直後）。
validation_run_timeout_hotspot_summary "$OUTPUT_BASE_DIR" "$SCRIPT_DIR"
if ! validation_append_file_atomically "$RUN_MANIFEST" <<EOF
completed_samples=$COMPLETED_SAMPLES
skipped_samples=$SKIPPED_SAMPLES
total_functions=$TOTAL_FUNCTIONS
total_pair_jobs=$TOTAL_PAIR_JOBS
total_scheduled_pair_jobs=$TOTAL_SCHEDULED_PAIR_JOBS
total_skipped_pair_jobs=$TOTAL_SKIPPED_PAIR_JOBS
progress_completed_pair_jobs=$(cat "$PROGRESS_COUNT_FILE")
expected_pairs_per_function=$EXPECTED_PAIRS_PER_FUNCTION
expected_binary_count=$EXPECTED_BINARY_COUNT
compiled_binary_count=$COMPILED_BINARY_COUNT
compile_failure_count=$RUN_COMPILE_FAILURES
missing_binary_count=$MISSING_BINARY_COUNT
function_census_failure_count=$FUNCTION_CENSUS_FAILURES
run_pair_failures=$RUN_PAIR_FAILURES
run_failures=$RUN_PAIR_FAILURES
decided_error_pair_jobs=$(validation_count_pair_conclusions "$VALIDATION_PAIR_CONCLUSIONS_FILE" ERROR)
incomplete_pair_jobs=$(validation_count_pair_conclusions "$VALIDATION_PAIR_CONCLUSIONS_FILE" INCOMPLETE)
benchmark_gate_status=$VALIDATION_BENCHMARK_GATE_STATUS
benchmark_gate_failures=$VALIDATION_BENCHMARK_GATE_FAILURES
analysis_source_digest_end=$("$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.execution_identity --repo-root "$SCRIPT_DIR" --print-source-digest)
end_time_utc=$(validation_utc_timestamp)
EOF
then
    echo "Error: could not complete run manifest: $RUN_MANIFEST" >&2
    exit 1
fi
exit_status=0
if (( RUN_PAIR_FAILURES > 0 || RUN_COMPILE_FAILURES > 0 || MISSING_BINARY_COUNT > 0 || FUNCTION_CENSUS_FAILURES > 0 || VALIDATION_BENCHMARK_GATE_FAILURES > 0 )); then
    exit_status=1
fi
"$PYTHON_BIN" -m scripts.function_tracer_pcode.reporting.execution_receipt --repo-root "$SCRIPT_DIR" --private-key "$PAIR_PRIVATE_KEY" --public-key "$PAIR_PUBLIC_KEY" --output "$OUTPUT_BASE_DIR/validation-execution-receipt.json" --matrix-root "$OUTPUT_BASE_DIR" --source-digest-start "$ANALYSIS_SOURCE_DIGEST" --analysis-config-digest "$CONFIG_DIGEST" --exit-status "$exit_status" -- "env" "NEQ_RUN_SCOPE=$NEQ_RUN_SCOPE" "NEQ_BUILD_POLICY=$NEQ_BUILD_POLICY" "ERROR_RERUN_MANIFEST_SHA256=$ERROR_RERUN_MANIFEST_SHA256" "ERROR_RERUN_RUN_ID=$ERROR_RERUN_RUN_ID" "SKIP_COMPLETED_RESULTS=$SKIP_COMPLETED_RESULTS" "ERROR_ONLY_RERUN=$ERROR_ONLY_RERUN" "EQBENCH_BENCHMARK_GATE=${EQBENCH_BENCHMARK_GATE:-1}" "EQBENCH_BENCHMARK_GATE_FAIL_ON_SUSPICIOUS=${EQBENCH_BENCHMARK_GATE_FAIL_ON_SUSPICIOUS:-0}" "EQBENCH_GROUND_TRUTH_FILE=${EQBENCH_GROUND_TRUTH_FILE:-}" "ANALYSIS_TIMEOUT=${ANALYSIS_TIMEOUT-}" "ANALYSIS_TIMEOUT_MARGIN=${ANALYSIS_TIMEOUT_MARGIN-}" "EQBENCH_CONCRETE_STAGES=${EQBENCH_CONCRETE_STAGES-}" "EQBENCH_CONCRETE_BUDGET=${EQBENCH_CONCRETE_BUDGET-}" "EQBENCH_CONCRETE_MAIN_PROMOTION=${EQBENCH_CONCRETE_MAIN_PROMOTION-}" "./neqbench_run_all_32jobs.sh"
# 評価計画 v2 PR-B: 正常に終えた execution の最終の記録を、その execution の記録に複製する。
validation_execution_chain "$PYTHON_BIN" seal --root "$OUTPUT_BASE_DIR" \
    --run-id "$RUNTIME_RUN_ID" || {
    chain_ec=$?
    echo "Error: could not seal this execution under $OUTPUT_BASE_DIR/.executions" >&2
    exit "$chain_ec"
}
echo "NeqBench same-ISA caller-closure matrix finished: $OUTPUT_BASE_DIR"
if (( VALIDATION_BENCHMARK_GATE_FAILURES > 0 )); then
    echo "Error: benchmark validation gate $VALIDATION_BENCHMARK_GATE_STATUS; see $OUTPUT_BASE_DIR/benchmark_validation_gate.txt" >&2
fi
echo "Peak concurrent pair jobs: $PAIR_SCHEDULER_PEAK_ACTIVE_JOBS (PARALLEL_JOBS=$PARALLEL_JOBS)"
exit "$exit_status"
