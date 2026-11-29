import Txscript.Engine.StackOps
import Txscript.Engine.Numeric
import Txscript.Engine.Trivial
import Txscript.Engine.Compare
import Txscript.Engine.Hash
import Txscript.Engine.Cond
import Txscript.Engine.If
import Txscript.Engine.CodeSep
import Lean

/-!
  # Axiom audit for the engine predicate and the first handlers

  Checks the transitive axiom dependencies of every handler theorem, the
  helper triples and the lifting lemmas against the repository's allowlist:
  `propext`, `Classical.choice`, `Quot.sound`. Go semantics (type
  assumptions, `FuncUnfold`, `SliceInt32Semantics`), the crypto contracts
  and `BytesEqualContract` are hypotheses of each theorem, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.CondRel.executing_iff,
      ``Perennial.TxscriptEngine.CondRel.push_exec, ``Perennial.TxscriptEngine.CondRel.push_skip,
      ``Perennial.TxscriptEngine.CondRel.toggle, ``Perennial.TxscriptEngine.CondRel.pop,
      ``Perennial.TxscriptEngine.EngineMode.sigVersion_eq_tapscript_iff,
      ``Perennial.TxscriptEngine.ownEngine_dstack, ``Perennial.TxscriptEngine.ownEngine_stacks,
      ``Perennial.TxscriptEngine.ownEngine_condStack, ``Perennial.TxscriptEngine.ownEngine_codeSep,
      ``Perennial.TxscriptEngine.ownEngine_mode, ``Perennial.TxscriptEngine.dispatch_eq,
      ``Perennial.TxscriptEngine.refines_of_stackHandler,
      ``Perennial.TxscriptEngine.refines_of_error,
      ``Perennial.TxscriptEngine.wpHasFlag, ``Perennial.TxscriptEngine.wpIsBranchExecuting,
      ``Perennial.TxscriptEngine.wpIsWitnessVersionActive,
      ``Perennial.TxscriptEngine.wpAbstractVerify, ``Perennial.TxscriptEngine.wpPopIfBool,
      ``Perennial.TxscriptEngine.refines_opcodeDup, ``Perennial.TxscriptEngine.refines_opcodeDrop,
      ``Perennial.TxscriptEngine.refines_opcodeToAltStack,
      ``Perennial.TxscriptEngine.refines_opcodeFromAltStack,
      ``Perennial.TxscriptEngine.refines_opcode1Add, ``Perennial.TxscriptEngine.refines_opcodeAdd,
      ``Perennial.TxscriptEngine.refines_opcodeEqual,
      ``Perennial.TxscriptEngine.refines_opcodeEqualVerify,
      ``Perennial.TxscriptEngine.refines_opcodeVerify,
      ``Perennial.TxscriptEngine.refines_opcodeSha256,
      ``Perennial.TxscriptEngine.refines_opcodeIf, ``Perennial.TxscriptEngine.refines_opcodeNotIf,
      ``Perennial.TxscriptEngine.refines_opcodeElse, ``Perennial.TxscriptEngine.refines_opcodeEndif,
      ``Perennial.TxscriptEngine.refines_opcodeNop, ``Perennial.TxscriptEngine.refines_opcodeReturn,
      ``Perennial.TxscriptEngine.refines_opcodeDisabled,
      ``Perennial.TxscriptEngine.refines_opcodeReserved,
      ``Perennial.TxscriptEngine.refines_opcodeInvalid,
      ``Perennial.TxscriptEngine.refines_opcodeCodeSeparator] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
