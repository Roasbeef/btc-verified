# Handoff notes

State of the work when the cloud session stopped. This branch only adds the
`handoff/` folder to an older `master`; use `master` for the code.

## Branches

`master` holds all finished work; `docs/next.md` there has the status and the list of what to do next. Every line of work that was in progress has been merged. The other `wip-handoff-*` branches are older snapshots, superseded by `master`, and can be deleted.

## Files here

- `leanscript/joink2-leaf-wip.patch`: half-finished `JOINK_2` leaf proof (the `relink` and `checkPrev` lemmas compile).
- `freelist/`: generator changes (`wip.diff`) and an uncompiled `FreeList.lean` for the wire free list (`borrow`, `ret`). Plan: add capacity ownership to `BorrowContract`/`ReturnContract`, prove `Borrow` and `Return` with Perennial's bag channel idiom, specialise `ExecHyps` to `HeapGS HasLC.hasLC`, drop both fields from `SighashResidual`.
- `secp/taproot_plan.txt`: plan for the two Taproot output key leaves, the last `scriptcrypto` leaves still assumed.

## Setup on a new machine

- Lean 4.34.1 through elan (`lean-toolchain` pins it); `lake build` fetches mathlib and Perennial at the pinned revisions. The first build takes a few hours.
- Default libraries: `lake build`, `lake test`, `lake exe module-audit`. Go proofs: `lake build GoProof` (no `-j`; about 3,200 jobs).
- Go 1.26.11 (`GOTOOLCHAIN=go1.26.11`); `txscript` is a nested module.
- Fork: `roasbeef/btcd`, branch `script-verify` at `28648f33`. The generators under `Verification/Btcd/generate_*.py` pin the fork commit.
- Tracking issues: 10 (assumptions), 11 (LeanScript), 14 to 18.
