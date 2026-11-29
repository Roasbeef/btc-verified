import EndToEnd
import Lean

/-!
  # Axiom audit for the single-kernel finality proof

  `Audit.lean` audits the Perennial-side theorems in the two-kernel replay.
  This module audits the composition that exists only in the single
  workspace, where the consensus rule and the Go triple are checked by one
  kernel. The allowlist is the repository's: `propext`, `Classical.choice`,
  `Quot.sound`. Perennial's Go semantics and the generated type layouts are
  typeclass parameters of each theorem, not axioms, so they appear in its type.

  The Script proofs are audited in `ScriptAudit.lean`: the finality snapshot
  `BtcdGoose.lean` (btcd v0.26.0) and the spend-path snapshot `TxscriptGoose`
  (the fork) both declare `wire/v2` and `chainhash/v2`, so no module imports
  both.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.wpIsFinalizedTransaction,
      ``Perennial.wpIsFinalizedTransaction_isLockTimeSatisfied] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
