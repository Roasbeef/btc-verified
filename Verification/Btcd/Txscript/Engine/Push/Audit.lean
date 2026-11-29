import Txscript.Engine.Push.Data
import Txscript.Engine.Push.Hashes
import Txscript.Engine.Push.Cltv
import Txscript.Engine.Push.Csv
import Lean

/-!
  # Axiom audit for the push, hash and lock-time handlers

  Checks the transitive axiom dependencies of every handler theorem, the
  lifting lemmas and the helper triples of `Engine/Push/` against the
  repository's allowlist: `propext`, `Classical.choice`, `Quot.sound`. Go
  semantics (type assumptions, `FuncUnfold`, `SliceInt32Semantics`), the
  crypto contracts, the `LockTimeThreshold` value and the `LockTimeRep`
  interface are hypotheses of each theorem, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.refines_of_stackHandlerData,
      ``Perennial.TxscriptEngine.handlerRefines_of_on,
      ``Perennial.TxscriptEngine.ofByte_small_number, ``Perennial.TxscriptEngine.ofByte_pushData,
      ``Perennial.TxscriptEngine.refines_opcodeFalse,
      ``Perennial.TxscriptEngine.refines_opcodePushData,
      ``Perennial.TxscriptEngine.refines_opcode1Negate, ``Perennial.TxscriptEngine.refines_opcodeN,
      ``Perennial.TxscriptEngine.refines_opcodeRipemd160,
      ``Perennial.TxscriptEngine.refines_opcodeSha1,
      ``Perennial.TxscriptEngine.refines_opcodeHash160,
      ``Perennial.TxscriptEngine.refines_opcodeHash256,
      ``Perennial.TxscriptEngine.sint_W64_uint_toBitVec,
      ``Perennial.TxscriptEngine.ownEngine_lockTimeView,
      ``Perennial.TxscriptEngine.wpVerifyLockTime,
      ``Perennial.TxscriptEngine.sint_and_of_nonneg,
      ``Perennial.TxscriptEngine.and_bit31_eq_zero_iff,
      ``Perennial.TxscriptEngine.refines_opcodeCheckLockTimeVerify,
      ``Perennial.TxscriptEngine.refines_opcodeCheckSequenceVerify] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
