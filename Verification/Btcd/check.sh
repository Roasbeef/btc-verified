#!/bin/sh
# Replay the two toolchains against the same contract source.
set -eu
proof=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH='' cd -- "$proof/../.." && pwd)
perennial=$(CDPATH='' cd -- "${1:?supply the pinned Perennial checkout}" && pwd)
python3 "$proof/generate.py" "$perennial"
python3 "$proof/generate_sha256.py" "$perennial"
# With a checkout of the btcd fork, also regenerate the txscript and blockchain snapshots.
if [ -n "${2:-}" ]; then
    python3 "$proof/generate_txscript.py" "$perennial" "$2"
    python3 "$proof/generate_blockchain.py" "$perennial" "$2"
fi
(cd "$root" && lake build BtcLean.Impl.Btcd.Refinement)
cd "$perennial"
lake build Perennial.Proof.time.Time__sec Perennial.Spec.time.Unix Perennial.Golang.Theory.IfJoin
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/BtcLean/Impl/Btcd"
LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
lean -DwarningAsError=true --root="$root" -o "$out/BtcLean/Impl/Btcd/Finality.olean" "$root/BtcLean/Impl/Btcd/Finality.lean"
for module in BtcdGoose Unix Proof Audit; do
    lean -DwarningAsError=true --root="$proof" -o "$out/$module.olean" "$proof/$module.lean"
done
echo "Checked the Goose finality proof, Unix seconds, and their axiom dependencies."
