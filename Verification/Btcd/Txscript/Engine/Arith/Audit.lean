import Txscript.Engine.Arith.Unary
import Txscript.Engine.Arith.Binary
import Txscript.Engine.Arith.NumEqualVerify
import Txscript.Engine.Arith.Within
import Lean

/-!
  # Axiom audit for the numeric handlers

  Checks the transitive axiom dependencies of every numeric handler theorem
  (and the helper stack-function equations) against the repository's
  allowlist: `propext`, `Classical.choice`, `Quot.sound`. Go semantics (type
  assumptions, `FuncUnfold`, `SliceInt32Semantics`) are hypotheses of each
  theorem, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.refines_opcode1Sub,
      ``Perennial.TxscriptEngine.refines_opcodeNegate,
      ``Perennial.TxscriptEngine.refines_opcodeAbs,
      ``Perennial.TxscriptEngine.refines_opcodeNot,
      ``Perennial.TxscriptEngine.refines_opcode0NotEqual,
      ``Perennial.TxscriptEngine.refines_opcodeSub,
      ``Perennial.TxscriptEngine.refines_opcodeBoolAnd,
      ``Perennial.TxscriptEngine.refines_opcodeBoolOr,
      ``Perennial.TxscriptEngine.refines_opcodeNumEqual,
      ``Perennial.TxscriptEngine.refines_opcodeNumEqualVerify,
      ``Perennial.TxscriptEngine.refines_opcodeNumNotEqual,
      ``Perennial.TxscriptEngine.refines_opcodeLessThan,
      ``Perennial.TxscriptEngine.refines_opcodeGreaterThan,
      ``Perennial.TxscriptEngine.refines_opcodeLessThanOrEqual,
      ``Perennial.TxscriptEngine.refines_opcodeGreaterThanOrEqual,
      ``Perennial.TxscriptEngine.refines_opcodeMin,
      ``Perennial.TxscriptEngine.refines_opcodeMax,
      ``Perennial.TxscriptEngine.refines_opcodeWithin,
      ``Perennial.TxscriptEngine.execute_numEqual_false,
      ``Perennial.TxscriptEngine.execute_numEqual_true,
      ``Perennial.TxscriptEngine.within_eq_liftStack] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
