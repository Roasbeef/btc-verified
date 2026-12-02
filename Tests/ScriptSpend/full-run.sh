#!/usr/bin/env bash
# Run every row of the script-spend vectors against the Lean rule, with the
# 2,244 entries of script_assets_test.json split into parallel shards.
#
#   Tests/ScriptSpend/full-run.sh [SHARDS]      (default: 12 shards)
#
# Steps: (1) fetch the four pinned source files into
# Tests/fixtures/script-spend-sources if they are not cached there, and run
# generate.py on them every time; it refuses any file whose sha256 differs
# from its pin, writes script_assets_test.tsv and rewrites the embedded vector
# modules (a clean `git diff` afterwards shows the committed modules match the
# pinned files); (2) build the run's modules; (3) run
# `--no-assets` once (script_tests, tx_valid, tx_invalid and the
# CheckTransaction rows) and one `--assets-only --every SHARDS --rem R`
# process per shard; (4) add up the totals. Logs go to $LOGDIR (default: a
# fresh temporary directory). Exit status is 0 only when no row disagrees
# with Core and all 2,244 entries ran.
#
# Pins: Bitcoin Core tag v28.0 for the three JSON files under
# src/test/data/, and bitcoin-core/qa-assets commit b33d851 for
# unit_test_data/script_assets_test.json (sha256 in generate.py).

set -euo pipefail

CORE_TAG="v28.0"
QA_COMMIT="b33d85102d169b54d966ea315ad81a636680aefa"
ASSET_ENTRIES=2244

cd "$(dirname "$0")/../.."
SHARDS="${1:-12}"
LOGDIR="${LOGDIR:-$(mktemp -d "${TMPDIR:-/tmp}/btclean-full-run.XXXXXX")}"

# fetch OWNER/REPO REF PATH DEST: curl first, the GitHub CLI as a fallback.
fetch() {
  local repo="$1" ref="$2" path="$3" dest="$4"
  curl --silent --show-error --fail --location --max-time 300 \
    --output "$dest" "https://raw.githubusercontent.com/$repo/$ref/$path" ||
    gh api -H "Accept: application/vnd.github.raw" \
      "repos/$repo/contents/$path?ref=$ref" > "$dest"
}

# The four pinned source files are cached under Tests/fixtures/ (gitignored)
# and fetched only when missing. generate.py runs on every invocation, so the
# TSV the run reads is always rewritten from files whose sha256 it has just
# checked, never taken on trust from an earlier run.
SRC=Tests/fixtures/script-spend-sources
mkdir -p "$SRC"
for f in script_tests.json tx_valid.json tx_invalid.json; do
  [ -f "$SRC/$f" ] || fetch bitcoin/bitcoin "$CORE_TAG" "src/test/data/$f" "$SRC/$f"
done
[ -f "$SRC/script_assets_test.json" ] ||
  fetch bitcoin-core/qa-assets "$QA_COMMIT" unit_test_data/script_assets_test.json \
    "$SRC/script_assets_test.json"
python3 -I Tests/ScriptSpend/generate.py "$SRC"

lake build Tests.ScriptSpend.FullRun

run() { # run LOGFILE ARGS...
  local log="$1"; shift
  ( ulimit -s unlimited 2>/dev/null || ulimit -s hard 2>/dev/null || true
    lake env lean --tstack=4000000 --run Tests/ScriptSpend/FullRun.lean "$@" ) \
    > "$log" 2>&1
}

echo "commit $(git rev-parse --short HEAD), $SHARDS shards, logs in $LOGDIR"
START=$(date +%s)
run "$LOGDIR/embedded.log" --no-assets &
for ((r = 0; r < SHARDS; r++)); do
  run "$LOGDIR/shard-$r.log" --assets-only --every "$SHARDS" --rem "$r" &
done
wait
END=$(date +%s)

cat "$LOGDIR/embedded.log"
entries=0; checks=0; agree=0
for ((r = 0; r < SHARDS; r++)); do
  line="$(grep '^assets: ' "$LOGDIR/shard-$r.log" | tail -1 || true)"
  # "assets: E entries, C checks, A agree"
  read -r _ e _ c _ a _ <<< "$line"
  entries=$((entries + ${e:-0})); checks=$((checks + ${c:-0})); agree=$((agree + ${a:-0}))
done
echo "assets (all shards): $entries entries, $checks checks, $agree agree"
echo "wall time: $((END - START)) s"
grep -h MISMATCH "$LOGDIR"/*.log || true

if grep -q 'MISMATCH\|TEST ERROR' "$LOGDIR"/*.log \
    || ! grep -q 'same rows: true' "$LOGDIR/embedded.log" \
    || [ "$entries" -ne "$ASSET_ENTRIES" ] || [ "$checks" -ne "$agree" ]; then
  echo "FAILED"; exit 1
fi
echo "OK"
