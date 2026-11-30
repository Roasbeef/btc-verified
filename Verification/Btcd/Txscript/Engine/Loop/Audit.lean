import Txscript.Engine.Loop.TableProved
import Txscript.Engine.Loop.ExecuteTable
import Txscript.Engine.Loop.Step
import Lean

/-!
  # Axiom audit for the per-opcode execution layer

  Checks the transitive axiom dependencies of the headline theorems of
  `Engine/Loop/` against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`, plus the natively checked `bv_decide`
  certificates that the repository's `Codec` laws (`BtcVerified.CompactSize`)
  record, which reach the signature handlers' statements through the Lean
  signature hashes, as in the `Sig/Go` audit. The Go semantics (type assumptions,
  `FuncUnfold`), the handler table and the contracts are hypotheses of each
  theorem, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.wpDispatchOpcode_range0,
      ``Perennial.TxscriptEngine.wpDispatchOpcode_range1,
      ``Perennial.TxscriptEngine.wpDispatchOpcode_range2,
      ``Perennial.TxscriptEngine.wpDispatchOpcode_range3,
      ``Perennial.TxscriptEngine.wpDispatchOpcode_range4,
      ``Perennial.TxscriptEngine.wpDispatchOpcode_range5,
      ``Perennial.TxscriptEngine.wpDispatchOpcode_range6,
      ``Perennial.TxscriptEngine.wpDispatchOpcode_range7,
      ``Perennial.TxscriptEngine.wpDispatchOpcode,
      ``Perennial.TxscriptEngine.byteRefines_of_handlerRefines,
      ``Perennial.TxscriptEngine.byteRefines_of_handlerRefinesOn,
      ``Perennial.TxscriptEngine.byteRefines_of_sigHandlerRefines,
      ``Perennial.TxscriptEngine.ByteRefines.or,
      ``Perennial.TxscriptEngine.ByteRefines.mono,
      ``Perennial.TxscriptEngine.refines_dispatchOpcode,
      ``Perennial.TxscriptEngine.ofByte_reserved,
      ``Perennial.TxscriptEngine.ofByte_nop,
      ``Perennial.TxscriptEngine.ofByte_disabled,
      ``Perennial.TxscriptEngine.ofByte_invalid,
      ``Perennial.TxscriptEngine.HandlerTable.byteRefines,
      ``Perennial.TxscriptEngine.refines_dispatchOpcode_table,
      ``Perennial.TxscriptEngine.handlerTable_of_proved,
      ``Perennial.TxscriptEngine.isOpcodeDisabled_table,
      ``Perennial.TxscriptEngine.wpIsOpcodeDisabled,
      ``Perennial.TxscriptEngine.wpIsOpcodeAlwaysIllegal,
      ``Perennial.TxscriptEngine.wpIsOpcodeConditional,
      ``Perennial.TxscriptEngine.isConditional_eq_goConditional,
      ``Perennial.TxscriptEngine.ofByte_of_goAlwaysIllegal,
      ``Perennial.TxscriptEngine.lt_of_isDisabled,
      ``Perennial.TxscriptEngine.lt_of_goAlwaysIllegal,
      ``Perennial.TxscriptEngine.runOpcode_verIf,
      ``Perennial.TxscriptEngine.dispatch_of_disabled,
      ``Perennial.TxscriptEngine.dispatch_of_verIf,
      ``Perennial.TxscriptEngine.dispatch_of_enabled,
      ``Perennial.TxscriptEngine.countOpcode_of_counted,
      ``Perennial.TxscriptEngine.countOpcode_of_uncounted,
      ``Perennial.TxscriptEngine.runOpcode_of_skipped,
      ``Perennial.TxscriptEngine.isPreTapscript_eq,
      ``Perennial.TxscriptEngine.ownStack_minimal,
      ``Perennial.TxscriptEngine.refines_executeOpcode,
      ``Perennial.TxscriptEngine.refines_executeOpcode_table,
      ``Perennial.TxscriptEngine.refines_step] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
