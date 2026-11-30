import Txscript.Taproot.StdBytesCompare
import Lean

/-!
  # Axiom audit for the standard-library proofs of the Taproot code

  Checks the transitive axiom dependencies of the theorems below against the
  repository's allowlist: `propext`, `Classical.choice`, `Quot.sound`
  (`AGENTS.md`). The `FuncUnfold` and `TypeAssumptions` instances and the
  remaining contracts are parameters, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptTaproot.bytesCompareContract_proved,
      ``Perennial.TxscriptTaproot.TaprootVerifyContracts.ofSnapshotStd] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
