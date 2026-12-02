# Handoff notes

State of the work when the cloud session stopped. `master` holds everything
finished and built. Each `wip-handoff-*` branch holds one line of work as it
stood; where its last commit is titled `wip:`, that commit holds uncommitted
edits and was never built.

## Branches

| Branch | Contents | Where it stopped |
|---|---|---|
| `master` | all finished work, last built at `d549910` | |
| `wip-handoff-rest-assumps` | size bounds from `TxFits`, FIPS switch, `DoubleHashRaw`, termination inventory, ported onto `d549910` | final full `lake build GoProof` was running, then merge. Free list (`borrow`/`ret`) not started |
| `wip-handoff-sha256` | SHA-256 block function, digest object and `Sum256` from Go source, ported onto `d549910` | final full build was running, then merge. Next: wire into `ScriptCryptoResidual` and `SighashResidual`, prove the `_K` table initialisation, the tagged hash map |
| `wip-handoff-node-path` | concurrent validator proof committed; segwit implies P2SH (`Activation.lean`) in the wip commit | build of the activation stage was running; needs a port onto `d549910` |
| `wip-handoff-secp` | Schnorr key parse, signature parse and verify in progress | nothing new committed past `d549910`; see `secp/` here |
| `wip-handoff-ls-syntax` | clause compiler for scalar-state machines (`LeanScript/Machine/ScalarLeaf.lean`) in the wip commit | soundness proof in progress; Merkle-sum tree combinator not started; README table rewording pending (issue 18) |

## Files here

- `leanscript/joink2-leaf-wip.patch`: half-finished `JOINK_2` leaf proof (the `relink` and `checkPrev` lemmas compile).
- `secp/`: work-in-progress Lean files of the secp256k1 proofs (x-only key parse, Schnorr exploration).

## Setup on a new machine

- Lean 4.34.1 through elan (`lean-toolchain` pins it); `lake build` fetches mathlib and Perennial at the pinned revisions. The first build takes a few hours.
- Default libraries: `lake build`, `lake test`, `lake exe module-audit`. Go proofs: `lake build GoProof` (no `-j`; about 3,200 jobs).
- Go 1.26.11 (`GOTOOLCHAIN=go1.26.11`); `txscript` is a nested module.
- Fork: `roasbeef/btcd`, branch `script-verify` at `28648f33`. The generators under `Verification/Btcd/generate_*.py` pin the fork commit; `wip-handoff-rest-assumps` moves the pin to `28648f33`.
- Tracking issues: 10 (assumptions), 11 (LeanScript), 14 to 18.
