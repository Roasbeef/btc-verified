#!/usr/bin/env python3
"""Differential run: fresh Bitcoin Core Taproot dumps through the Lean rule.

`script_assets_test.json` is one fixed dump of Bitcoin Core's
`test/functional/feature_taproot.py --dumptests`. This script makes new ones:
it runs that functional test under a given random seed against a built Core
tree, collects the spends it dumps (one JSON object per file under
`TEST_DUMP_DIR`, the schema of `script_assets_test.json`), writes them in the
tab-separated asset format of `generate.py`, and runs them through
`Tests/ScriptSpend/FullRun.lean --assets-only --assets FILE`, sharded with
`--every`/`--rem`. Each entry is checked as in `AssetTests.lean`: `success`
under the entry's flags (and under every flag when `final`), `failure` under
the entry's flags and under every flag.

Usage (from the repository root, after `lake build Tests.ScriptSpend.FullRun`):

    python3 -I Tests/ScriptSpend/core_diff.py --core CORE --seed SEED \\
        [--work DIR] [--jobs N] [--skip-dump]

CORE is a Bitcoin Core source tree configured and built in place with the
wallet (`src/bitcoind`, `test/config.ini`); v28.0 with autotools is the
reference. DIR (default: `$TMPDIR/btclean-core-diff`) receives `seed-SEED/`
with the dumps, the node's data directory, the TSV and one log per shard;
keep it outside the repository. `--skip-dump` reuses an existing
`seed-SEED/dumps`. The script prints the entry and check counts and every
disagreement, writes `seed-SEED/summary.json`, and exits 1 if any check
disagrees with Core or any shard fails to finish.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from generate import asset_line  # noqa: E402

KEYS = {"tx", "prevouts", "index", "flags", "comment", "final", "success", "failure"}
REQUIRED = {"tx", "prevouts", "index", "flags", "comment"}
TOTAL = re.compile(r"^assets: (\d+) entries, (\d+) checks, (\d+) agree$")


def dump(core, seed, run_dir):
    """Run feature_taproot.py --dumptests under the seed; return wall seconds."""
    dumps = os.path.join(run_dir, "dumps")
    if os.path.exists(dumps):
        sys.exit(f"{dumps} exists; remove it or pass --skip-dump")
    os.makedirs(dumps)
    env = dict(os.environ, TEST_DUMP_DIR=dumps)
    cmd = [sys.executable, os.path.join(core, "test", "functional", "feature_taproot.py"),
           "--dumptests", f"--randomseed={seed}", f"--tmpdir={os.path.join(run_dir, 'node')}"]
    start = time.time()
    with open(os.path.join(run_dir, "feature_taproot.log"), "w") as log:
        code = subprocess.call(cmd, env=env, stdout=log, stderr=subprocess.STDOUT)
    if code != 0:
        sys.exit(f"feature_taproot.py exited {code}; see {run_dir}/feature_taproot.log")
    return time.time() - start


def load_dumps(dumps):
    """Read every dump file, sorted by name (the SHA-1 of its content)."""
    entries = []
    for sub in sorted(os.listdir(dumps)):
        for name in sorted(os.listdir(os.path.join(dumps, sub))):
            text = open(os.path.join(dumps, sub, name), encoding="utf8").read()
            entry = json.loads(text.rstrip().rstrip(","))
            keys = set(entry)
            if not REQUIRED <= keys <= KEYS or not keys & {"success", "failure"}:
                sys.exit(f"{sub}/{name}: unexpected keys {sorted(keys)}")
            for side in ("success", "failure"):
                if side in entry and set(entry[side]) != {"scriptSig", "witness"}:
                    sys.exit(f"{sub}/{name}: unexpected {side} keys {sorted(entry[side])}")
            flags = entry["flags"].split(",")
            # The flag-extreme argument of AssetTests.lean needs WITNESS to imply P2SH.
            if "WITNESS" in flags and "P2SH" not in flags:
                sys.exit(f"{sub}/{name}: WITNESS without P2SH in {entry['flags']}")
            entries.append(entry)
    return entries


def run_lean(tsv, run_dir, jobs):
    """Run the shards in parallel; return (entries, checks, agree, mismatches, failures)."""
    procs = []
    for rem in range(jobs):
        log = open(os.path.join(run_dir, f"shard-{rem}.log"), "w")
        # Raise the stack as far as allowed: unlimited, else the hard limit.
        cmd = ("ulimit -s unlimited 2>/dev/null || ulimit -s \"$(ulimit -Hs)\"; "
               "exec lake env lean --tstack=4000000 --run "
               f"Tests/ScriptSpend/FullRun.lean --assets-only --assets '{tsv}' "
               f"--every {jobs} --rem {rem}")
        procs.append((rem, log, subprocess.Popen(["bash", "-c", cmd], stdout=log,
                                                  stderr=subprocess.STDOUT)))
    totals = [0, 0, 0]
    mismatches, failures = [], []
    for rem, log, proc in procs:
        code = proc.wait()
        log.close()
        lines = open(log.name).read().splitlines()
        mismatches += [line for line in lines if "MISMATCH" in line]
        match = TOTAL.match(lines[-1]) if lines else None
        if code != 0 or not match:
            failures.append(f"shard {rem} exited {code}; see {log.name}")
            continue
        for i in range(3):
            totals[i] += int(match.group(i + 1))
    return totals, mismatches, failures


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--core", required=True, help="built Bitcoin Core source tree")
    parser.add_argument("--seed", required=True, type=int, help="the framework's --randomseed")
    parser.add_argument("--work", default=os.path.join(tempfile.gettempdir(), "btclean-core-diff"))
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    parser.add_argument("--skip-dump", action="store_true")
    args = parser.parse_args()

    run_dir = os.path.abspath(os.path.join(args.work, f"seed-{args.seed}"))
    os.makedirs(run_dir, exist_ok=True)
    dump_seconds = None if args.skip_dump else dump(os.path.abspath(args.core), args.seed, run_dir)
    entries = load_dumps(os.path.join(run_dir, "dumps"))
    tsv = os.path.join(run_dir, "assets.tsv")
    with open(tsv, "w") as f:
        f.write("\n".join(asset_line(i, e) for i, e in enumerate(entries)) + "\n")
    print(f"seed {args.seed}: {len(entries)} dumped entries "
          f"({sum('success' in e for e in entries)} with success, "
          f"{sum('failure' in e for e in entries)} with failure, "
          f"{sum(bool(e.get('final')) for e in entries)} final)", flush=True)

    start = time.time()
    (count, checks, agree), mismatches, failures = run_lean(tsv, run_dir, args.jobs)
    lean_seconds = time.time() - start
    for line in mismatches + failures:
        print(line)
    print(f"seed {args.seed}: {count} entries, {checks} checks, {agree} agree "
          f"(lean {lean_seconds:.0f}s"
          + (f", dump {dump_seconds:.0f}s)" if dump_seconds is not None else ")"))
    summary = {"seed": args.seed, "dumped": len(entries), "entries": count, "checks": checks,
               "agree": agree, "mismatches": mismatches, "failures": failures,
               "dump_seconds": dump_seconds, "lean_seconds": lean_seconds}
    with open(os.path.join(run_dir, "summary.json"), "w") as f:
        json.dump(summary, f, indent=2)
    ok = not mismatches and not failures and count == len(entries) and agree == checks
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
