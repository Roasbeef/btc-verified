import Txscript.Tokenizer.StdLittleEndian
import Lean

/-!
  # Axiom audit for the standard-library proofs of the tokenizer

  Checks the transitive axiom dependencies of the theorems below against the
  repository's allowlist: `propext`, `Classical.choice`, `Quot.sound`
  (`AGENTS.md`). The `FuncUnfold` and `TypeAssumptions` instances and the
  remaining contracts are parameters, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptTokenizer.toNat_or_shl,
      ``Perennial.TxscriptTokenizer.leToU16_2,
      ``Perennial.TxscriptTokenizer.leToU32_4,
      ``Perennial.TxscriptTokenizer.littleEndianUint16Spec_of_global,
      ``Perennial.TxscriptTokenizer.littleEndianUint32Spec_of_global] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
