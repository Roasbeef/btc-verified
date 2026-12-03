import Txscript.Engine.Loop.ExecTop
import Lean

/-!
  # Axiom audit for the script sequence, `Step`, `execute` and the top theorem

  Checks the transitive axiom dependencies of every theorem of the `Exec*`
  modules of this directory against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`, plus the natively checked `bv_decide`
  certificates that the repository's `Codec` laws record. The callee
  contracts (`Setup.GetStackContract`, the tokenizer width specs, the
  handler table, the fields of `ExecHyps`) are hypotheses of the theorems,
  never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``Perennial.TxscriptEngine.Exec.ExecHyps.opcodeTable,
      ``Perennial.TxscriptEngine.Exec.ExecHyps.crypto,
      ``Perennial.TxscriptEngine.Exec.ExecHyps.cryptoStd,
      ``Perennial.TxscriptEngine.Exec.ExecHyps.sha256K,
      ``Perennial.TxscriptEngine.Exec.ExecHyps.sighashStd_digest,
      ``Perennial.TxscriptEngine.Exec.ExecHyps.witnessGlobals,
      ``Perennial.TxscriptEngine.Exec.eval_eq_runScript,
      ``Perennial.TxscriptEngine.Exec.read_noData,
      ``Perennial.TxscriptEngine.Exec.step_pushNumber,
      ``Perennial.TxscriptEngine.Exec.runScript_witnessProgram,
      ``Perennial.TxscriptEngine.Exec.runScript_p2sh_nil,
      ``Perennial.TxscriptEngine.Exec.verifyLegacyStacks_of_runs,
      ``Perennial.TxscriptEngine.Exec.okB_map,
      ``Perennial.TxscriptEngine.Exec.runScript_sig_fits,
      ``Perennial.TxscriptEngine.Exec.buildOutcome_none,
      ``Perennial.TxscriptEngine.Exec.goVerify_eq,
      ``Perennial.TxscriptEngine.Exec.verdict_eq_sig,
      ``Perennial.TxscriptEngine.Exec.verdict_eq_pk,
      ``Perennial.TxscriptEngine.Exec.cont_sig_ok,
      ``Perennial.TxscriptEngine.Exec.cont_pk_bip16,
      ``Perennial.TxscriptEngine.Exec.cont_redeem_ok,
      ``Perennial.TxscriptEngine.Exec.finishClean_initial,
      ``Perennial.TxscriptEngine.Exec.wpCheckErrorCondition,
      ``Perennial.TxscriptEngine.Exec.run_of_next,
      ``Perennial.TxscriptEngine.Exec.remaining_of_done,
      ``Perennial.TxscriptEngine.Exec.ownExtras_reindex,
      ``Perennial.TxscriptEngine.Exec.ownExtras_scripts,
      ``Perennial.TxscriptEngine.Exec.ownExtras_saved,
      ``Perennial.TxscriptEngine.Exec.ownExtras_setScripts,
      ``Perennial.TxscriptEngine.Exec.ownExtras_must,
      ``Perennial.TxscriptEngine.Exec.w64_eq_of_sint,
      ``Perennial.TxscriptEngine.Exec.checkErrorB_legacy,
      ``Perennial.TxscriptEngine.Exec.run_nil_initial,
      ``Perennial.TxscriptEngine.Exec.sint_W64_small,
      ``Perennial.TxscriptEngine.Exec.runScript_of_run,
      ``Perennial.TxscriptEngine.Exec.sigVersion_legacy,
      ``Perennial.TxscriptEngine.Exec.between_sig,
      ``Perennial.TxscriptEngine.Exec.between_last,
      ``Perennial.TxscriptEngine.Exec.runScript_sig_count,
      ``Perennial.TxscriptEngine.Exec.between_pk_bip16,
      ``Perennial.TxscriptEngine.Exec.ownTokenizer_whole,
      ``Perennial.TxscriptEngine.Exec.cont_error,
      ``Perennial.TxscriptEngine.Exec.refines_step_end,
      ``Perennial.TxscriptEngine.Exec.applyShuffle_pos,
      ``Perennial.TxscriptEngine.Exec.verifyTop_pos,
      ``Perennial.TxscriptEngine.Exec.unary_pos,
      ``Perennial.TxscriptEngine.Exec.binary_pos,
      ``Perennial.TxscriptEngine.Exec.within_pos,
      ``Perennial.TxscriptEngine.Exec.pickOrRoll_pos,
      ``Perennial.TxscriptEngine.Exec.equal_pos,
      ``Perennial.TxscriptEngine.Exec.hashTop_pos,
      ``Perennial.TxscriptEngine.Exec.conditional_pos,
      ``Perennial.TxscriptEngine.Exec.checkSignature_pos,
      ``Perennial.TxscriptEngine.Exec.checkSig_pos,
      ``Perennial.TxscriptEngine.Exec.checkSigAdd_pos,
      ``Perennial.TxscriptEngine.Exec.checkMultiSig_pos,
      ``Perennial.TxscriptEngine.Exec.checkLockTimeVerify_pos,
      ``Perennial.TxscriptEngine.Exec.checkSequenceVerify_pos,
      ``Perennial.TxscriptEngine.Exec.execute_pos,
      ``Perennial.TxscriptEngine.Exec.dispatch_opcodePosition,
      ``Perennial.TxscriptEngine.Exec.step_opcodePosition,
      ``Perennial.TxscriptEngine.Exec.lastData_of_zero,
      ``Perennial.TxscriptEngine.Exec.ite_intro,
      ``Perennial.TxscriptEngine.Exec.failed_next,
      ``Perennial.TxscriptEngine.Exec.offset_position_next,
      ``Perennial.TxscriptEngine.Exec.remTok_next,
      ``Perennial.TxscriptEngine.Exec.StageRel.retok,
      ``Perennial.TxscriptEngine.Exec.scriptIdx_nonneg,
      ``Perennial.TxscriptEngine.Exec.execCover_loop,
      ``Perennial.TxscriptEngine.Exec.pos_next_loop,
      ``Perennial.TxscriptEngine.Exec.posSmall_loop,
      ``Perennial.TxscriptEngine.Exec.loopFacts_step,
      ``Perennial.TxscriptEngine.Exec.dispatchCover_legacy,
      ``Perennial.TxscriptEngine.Exec.refines_step_mid,
      ``Perennial.TxscriptEngine.Exec.next_of_loop,
      ``Perennial.TxscriptEngine.Exec.refines_step_loop,
      ``Perennial.TxscriptEngine.Exec.wpExecuteLoop,
      ``Perennial.TxscriptEngine.Exec.wpExecute,
      ``Perennial.TxscriptEngine.Exec.newEngineContext_eq,
      ``Perennial.TxscriptEngine.Exec.loopFacts_initial,
      ``Perennial.TxscriptEngine.Exec.ownReady_of_started,
      ``Perennial.TxscriptEngine.Exec.verdict_iff,
      ``Perennial.TxscriptEngine.Exec.newEngine_execute,
      ``Perennial.TxscriptEngine.Exec.newEngine_execute_scriptCheck] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
