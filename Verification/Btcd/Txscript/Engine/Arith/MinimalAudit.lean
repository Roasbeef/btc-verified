import Txscript.Engine.Arith.UnaryMinimal
import Txscript.Engine.Arith.BinaryMinimal
import Txscript.Engine.Arith.NumEqualVerifyMinimal
import Txscript.Engine.Arith.WithinMinimal
import Lean

/-!
  # Axiom audit for the numeric handlers with MINIMALDATA on

  Checks the transitive axiom dependencies of every theorem in the
  `…Minimal` modules of this directory against the repository's allowlist:
  `propext`, `Classical.choice`, `Quot.sound`. Go semantics (type
  assumptions, `FuncUnfold`) are hypotheses of each theorem, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.stackHandler_opcode1Sub_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeAbs_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeNegate_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeNot_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcode0NotEqual_minimal,
      ``Perennial.TxscriptEngine.refines_opcode1Sub_minimal,
      ``Perennial.TxscriptEngine.refines_opcode1Sub_strict,
      ``Perennial.TxscriptEngine.refines_opcodeNegate_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeNegate_strict,
      ``Perennial.TxscriptEngine.refines_opcodeAbs_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeAbs_strict,
      ``Perennial.TxscriptEngine.refines_opcodeNot_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeNot_strict,
      ``Perennial.TxscriptEngine.refines_opcode0NotEqual_minimal,
      ``Perennial.TxscriptEngine.refines_opcode0NotEqual_strict,
      ``Perennial.TxscriptEngine.stackHandler_opcodeSub_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeLessThan_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeGreaterThan_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeLessThanOrEqual_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeGreaterThanOrEqual_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeNumEqual_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeNumNotEqual_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeBoolAnd_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeBoolOr_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeMin_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeMax_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeSub_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeSub_strict,
      ``Perennial.TxscriptEngine.refines_opcodeLessThan_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeLessThan_strict,
      ``Perennial.TxscriptEngine.refines_opcodeGreaterThan_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeGreaterThan_strict,
      ``Perennial.TxscriptEngine.refines_opcodeLessThanOrEqual_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeLessThanOrEqual_strict,
      ``Perennial.TxscriptEngine.refines_opcodeGreaterThanOrEqual_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeGreaterThanOrEqual_strict,
      ``Perennial.TxscriptEngine.refines_opcodeNumEqual_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeNumEqual_strict,
      ``Perennial.TxscriptEngine.refines_opcodeNumNotEqual_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeNumNotEqual_strict,
      ``Perennial.TxscriptEngine.refines_opcodeBoolAnd_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeBoolAnd_strict,
      ``Perennial.TxscriptEngine.refines_opcodeBoolOr_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeBoolOr_strict,
      ``Perennial.TxscriptEngine.refines_opcodeMin_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeMin_strict,
      ``Perennial.TxscriptEngine.refines_opcodeMax_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeMax_strict,
      ``Perennial.TxscriptEngine.binaryStackMinimal_ok_cons,
      ``Perennial.TxscriptEngine.numEqualVerifyStackMinimal_stricter,
      ``Perennial.TxscriptEngine.stackHandler_opcodeNumEqualVerify_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeNumEqualVerify_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeNumEqualVerify_strict,
      ``Perennial.TxscriptEngine.withinStackMinimal_error_short,
      ``Perennial.TxscriptEngine.withinStackMinimal_error_high,
      ``Perennial.TxscriptEngine.withinStackMinimal_error_low,
      ``Perennial.TxscriptEngine.withinStackMinimal_error_x,
      ``Perennial.TxscriptEngine.withinStackMinimal_ok,
      ``Perennial.TxscriptEngine.withinStackMinimal_stricter,
      ``Perennial.TxscriptEngine.stackHandler_opcodeWithin_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeWithin_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeWithin_strict] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
