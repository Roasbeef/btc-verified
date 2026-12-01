import Txscript.Engine.Loop.StepMinimal
import Txscript.Engine.Loop.ExecLoopStateMinimal
import Txscript.Engine.Loop.ExecEndRuleMinimal
import Txscript.Engine.Loop.ExecStepEndMinimal
import Txscript.Engine.Loop.ExecMidMinimal
import Txscript.Engine.Loop.ExecWitnessBetweenMinimal
import Txscript.Engine.Loop.ExecWitnessCallMinimal
import Txscript.Engine.Loop.ExecWitnessJoinMinimal
import Txscript.Engine.Loop.ExecWitnessStepMinimal
import Txscript.Engine.Loop.ExecWitnessMidMinimal
import Txscript.Engine.Loop.ExecWitnessLoopMinimal
import Txscript.Engine.Loop.ExecTopMinimal
import Txscript.Engine.Loop.ExecWitnessTopMinimal
import Txscript.Engine.Loop.ExecWitnessTopMinimalIff
import Lean

/-!
  # Axiom audit for the loop and the top-level statement with MINIMALDATA free

  Checks the transitive axiom dependencies of every theorem of `StepMinimal`
  and of the `Exec…Minimal` modules of this directory against the
  repository's allowlist: `propext`, `Classical.choice`, `Quot.sound`, plus
  the natively checked LRAT certificates `bv_decide` records. The
  cryptographic, sighash, signature and Taproot contracts are hypotheses of
  each theorem (`ExecHyps`), never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.stepPostStrict_of_error,
      ``Perennial.TxscriptEngine.refines_step_strict,
      ``Perennial.TxscriptEngine.refines_step_inv_strict,
      ``Perennial.TxscriptEngine.refines_step_concrete_strict,
      ``Perennial.TxscriptEngine.Exec.Minimal.endPost_strict,
      ``Perennial.TxscriptEngine.Exec.Minimal.between_sig,
      ``Perennial.TxscriptEngine.Exec.Minimal.between_last,
      ``Perennial.TxscriptEngine.Exec.Minimal.between_pk_bip16,
      ``Perennial.TxscriptEngine.Exec.Minimal.refines_step_end,
      ``Perennial.TxscriptEngine.Exec.Minimal.StageRel.retok,
      ``Perennial.TxscriptEngine.Exec.Minimal.scriptIdx_nonneg,
      ``Perennial.TxscriptEngine.Exec.Minimal.constScriptCode_loop,
      ``Perennial.TxscriptEngine.Exec.Minimal.pos_next_loop,
      ``Perennial.TxscriptEngine.Exec.Minimal.posSmall_loop,
      ``Perennial.TxscriptEngine.Exec.Minimal.loopFacts_step,
      ``Perennial.TxscriptEngine.Exec.Minimal.dispatchCover_legacy,
      ``Perennial.TxscriptEngine.Exec.Minimal.between_sig_w,
      ``Perennial.TxscriptEngine.Exec.Minimal.between_pk_bip16_w,
      ``Perennial.TxscriptEngine.Exec.Minimal.between_witness_run,
      ``Perennial.TxscriptEngine.Exec.Minimal.between_witness_end,
      ``Perennial.TxscriptEngine.Exec.Minimal.native_stack,
      ``Perennial.TxscriptEngine.Exec.Minimal.nested_stack,
      ``Perennial.TxscriptEngine.Exec.Minimal.wpWitnessCall,
      ``Perennial.TxscriptEngine.Exec.Minimal.witness_join,
      ``Perennial.TxscriptEngine.Exec.Minimal.refines_step_end_witness,
      ``Perennial.TxscriptEngine.Exec.Minimal.tame_head,
      ``Perennial.TxscriptEngine.Exec.Minimal.dispatchCover_loop,
      ``Perennial.TxscriptEngine.Exec.Minimal.refines_step_mid_any,
      ``Perennial.TxscriptEngine.Exec.Minimal.refines_step_loop_any,
      ``Perennial.TxscriptEngine.Exec.Minimal.wpExecuteLoop_any,
      ``Perennial.TxscriptEngine.Exec.Minimal.wpExecute_any,
      ``Perennial.TxscriptEngine.Exec.Minimal.loopFacts_initial_any,
      ``Perennial.TxscriptEngine.Exec.Minimal.entries_of_frame,
      ``Perennial.TxscriptEngine.Exec.Minimal.hasFlagBit_cleanMode,
      ``Perennial.TxscriptEngine.Exec.Minimal.checkErrorB_cleanMode,
      ``Perennial.TxscriptEngine.Exec.Minimal.ownReady_of_started_any,
      ``Perennial.TxscriptEngine.Exec.Minimal.verdict_iff_any,
      ``Perennial.TxscriptEngine.Exec.Minimal.newEngine_execute_any,
      ``Perennial.TxscriptEngine.Exec.Minimal.newEngine_execute_any_scriptCheck,
      ``Perennial.TxscriptEngine.Exec.Minimal.newEngine_execute_any_minimal_iff] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
