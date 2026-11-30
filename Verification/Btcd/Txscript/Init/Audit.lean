import Txscript.Init.LittleEndian
import Lean

/-!
  # Axiom audit for the package-state facts

  Checks the transitive axiom dependencies of the theorems below against the
  repository's allowlist: `propext`, `Classical.choice`, `Quot.sound`
  (`AGENTS.md`). The `FuncUnfold` and `TypeAssumptions` instances and the
  remaining contracts are parameters, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptInit.littleEndian_global,
      ``Perennial.TxscriptInit.littleEndianUint16Spec_of_ne_null,
      ``Perennial.TxscriptInit.littleEndianUint32Spec_of_ne_null] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
