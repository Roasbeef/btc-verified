import Txscript.Engine.Rearrange.Shuffle
import Txscript.Engine.Rearrange.Inspect
import Txscript.Engine.Rearrange.PickRoll
import Lean

/-!
  # Axiom audit for the rearrangement and inspection handlers

  Checks the transitive axiom dependencies of every handler theorem of
  `Rearrange/`, the `scriptNum.Int32` triples and the `liftStack` and
  `shuffle` equations against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`. Go semantics (type assumptions,
  `FuncUnfold`, `SliceInt32Semantics`) are hypotheses of each theorem, never
  axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.shuffle_dropN,
      ``Perennial.TxscriptEngine.shuffle_dupN,
      ``Perennial.TxscriptEngine.shuffle_overN,
      ``Perennial.TxscriptEngine.shuffle_swapN,
      ``Perennial.TxscriptEngine.shuffle_rotN,
      ``Perennial.TxscriptEngine.shuffle_nipN,
      ``Perennial.TxscriptEngine.refines_opcode2Drop,
      ``Perennial.TxscriptEngine.refines_opcode2Dup,
      ``Perennial.TxscriptEngine.refines_opcode3Dup,
      ``Perennial.TxscriptEngine.refines_opcode2Over,
      ``Perennial.TxscriptEngine.refines_opcode2Rot,
      ``Perennial.TxscriptEngine.refines_opcode2Swap,
      ``Perennial.TxscriptEngine.refines_opcodeNip,
      ``Perennial.TxscriptEngine.refines_opcodeOver,
      ``Perennial.TxscriptEngine.refines_opcodeRot,
      ``Perennial.TxscriptEngine.refines_opcodeSwap,
      ``Perennial.TxscriptEngine.refines_opcodeTuck,
      ``Perennial.TxscriptEngine.depth_eq_liftStack,
      ``Perennial.TxscriptEngine.size_eq_liftStack,
      ``Perennial.TxscriptEngine.refines_opcodeIfDup,
      ``Perennial.TxscriptEngine.refines_opcodeDepth,
      ``Perennial.TxscriptEngine.refines_opcodeSize,
      ``Perennial.TxscriptEngine.wpInt32,
      ``Perennial.TxscriptEngine.wpPtrInt32,
      ``Perennial.TxscriptEngine.pickOrRoll_eq_liftStack,
      ``Perennial.TxscriptEngine.refines_opcodePick,
      ``Perennial.TxscriptEngine.refines_opcodeRoll] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
