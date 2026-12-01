import Txscript.Engine.FlagsMinimal
import Txscript.Engine.HandlerMinimal
import Txscript.Engine.LiftMinimal
import Txscript.Engine.NumericMinimal
import Txscript.Engine.NopMinimal
import Txscript.Engine.IfMinimal
import Lean

/-!
  # Axiom audit for the MINIMALDATA-on templates and numeric handlers

  Checks the transitive axiom dependencies of every theorem in
  `FlagsMinimal.lean`, `HandlerMinimal.lean`, `LiftMinimal.lean` and
  `NumericMinimal.lean` against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`. Go semantics (type assumptions,
  `FuncUnfold`) are hypotheses of each theorem, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.PolicyOff.toMinimal,
      ``Perennial.TxscriptEngine.PolicyOffMinimal.toPolicyOff,
      ``Perennial.TxscriptEngine.PolicyOff.toSigPolicyOff,
      ``Perennial.TxscriptEngine.policyOffMinimal_any,
      ``Perennial.TxscriptEngine.sigPolicyOff_sigClear,
      ``Perennial.TxscriptEngine.hasFlagBit_sigClear,
      ``Perennial.TxscriptEngine.flagsOf_sigClear,
      ``Perennial.TxscriptEngine.refines_opcodeNop_strict,
      ``Perennial.TxscriptEngine.IfModeAgrees.weak,
      ``Perennial.TxscriptEngine.refines_opcodeIf_strict,
      ``Perennial.TxscriptEngine.refines_opcodeNotIf_strict,
      ``Perennial.TxscriptEngine.handlerPost_strict,
      ``Perennial.TxscriptEngine.handlerPostStrict_ok,
      ``Perennial.TxscriptEngine.handlerPostStrict_error,
      ``Perennial.TxscriptEngine.handlerPostStrict_of_error,
      ``Perennial.TxscriptEngine.HandlerRefines.strict,
      ``Perennial.TxscriptEngine.HandlerRefinesStrict.or,
      ``Perennial.TxscriptEngine.HandlerRefinesStrict.mono,
      ``Perennial.TxscriptEngine.HandlerRefinesStrict.of_minimal,
      ``Perennial.TxscriptEngine.read_false_of_read_true,
      ``Perennial.TxscriptEngine.read_false_of_read,
      ``Perennial.TxscriptEngine.read_true_eq_of_isMinimal,
      ``Perennial.TxscriptEngine.abs_lt_of_read_four,
      ``Perennial.TxscriptEngine.readNumber_of_readNumberMinimal,
      ``Perennial.TxscriptEngine.readNumberMinimal_eq_of_isMinimal,
      ``Perennial.TxscriptEngine.StackStricter.refl,
      ``Perennial.TxscriptEngine.unaryStackMinimal_stricter,
      ``Perennial.TxscriptEngine.binaryStackMinimal_stricter,
      ``Perennial.TxscriptEngine.unaryStackMinimal_eq_of_isMinimal,
      ``Perennial.TxscriptEngine.binaryStackMinimal_eq_of_isMinimal,
      ``Perennial.TxscriptEngine.refines_of_stackHandler_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcode1Add_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeAdd_minimal,
      ``Perennial.TxscriptEngine.refines_opcode1Add_minimal,
      ``Perennial.TxscriptEngine.refines_opcode1Add_strict,
      ``Perennial.TxscriptEngine.refines_opcodeAdd_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeAdd_strict] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
