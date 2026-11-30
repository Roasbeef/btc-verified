import Txscript.Engine.Loop.PushCheckMinimal
import Txscript.Engine.Loop.RefinesMinimal
import Txscript.Engine.Loop.ExecuteMinimal
import Txscript.Engine.Loop.TableMinimal
import Txscript.Engine.Loop.TableProvedMinimal
import Txscript.Engine.Loop.ExecuteTableMinimal
import Lean

/-!
  # Axiom audit for the dispatch and `executeOpcode` layer with MINIMALDATA free

  Checks the transitive axiom dependencies of every theorem in the
  `…Minimal` modules of this directory against the repository's allowlist:
  `propext`, `Classical.choice`, `Quot.sound`, plus the natively checked
  LRAT certificates `bv_decide` records, as the signature audits allow. The
  handler, crypto, sighash and dependency contracts are hypotheses of each
  theorem, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.wpCheckMinimalDataPush,
      ``Perennial.TxscriptEngine.ByteRefines.strict,
      ``Perennial.TxscriptEngine.DispatchRefines.strict,
      ``Perennial.TxscriptEngine.byteRefinesStrict_of_handlerRefinesStrict,
      ``Perennial.TxscriptEngine.byteRefinesStrict_of_sigHandlerRefinesStrict,
      ``Perennial.TxscriptEngine.ByteRefinesStrict.or,
      ``Perennial.TxscriptEngine.ByteRefinesStrict.mono,
      ``Perennial.TxscriptEngine.refines_dispatchOpcode_strict,
      ``Perennial.TxscriptEngine.ownStack_minimal_field,
      ``Perennial.TxscriptEngine.refines_executeOpcode_minimal,
      ``Perennial.TxscriptEngine.HandlerTableMinimal.byteRefinesStrict,
      ``Perennial.TxscriptEngine.refines_dispatchOpcode_tableMinimal,
      ``Perennial.TxscriptEngine.handlerTableMinimal_of_proved,
      ``Perennial.TxscriptEngine.refines_executeOpcode_tableMinimal] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
