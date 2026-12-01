import Txscript.Engine.Loop.ExecWitnessTop
import Lean

/-!
  # Axiom audit for the witness program theorems

  Checks the transitive axiom dependencies of every theorem of the
  `ExecWitness*` and `ExecNextRead` modules of this directory, and of the
  witness program `NewEngine` exports and top-level theorems, against the repository's
  allowlist: `propext`, `Classical.choice`, `Quot.sound`, plus the natively
  checked `bv_decide` certificates that the repository's `Codec` laws record.
  The callee contracts (`Setup.GetStackContract`, the tokenizer width specs,
  the contracts of `verifyWitnessProgram`'s callees) and the dispatch
  refinement are hypotheses of the theorems, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``Perennial.TxscriptEngine.Exec.encode_small,
      ``Perennial.TxscriptEngine.Exec.runScript_witnessProgram_bottom,
      ``Perennial.TxscriptEngine.Exec.buildOutcome_of_checks,
      ``Perennial.TxscriptEngine.Exec.native_of_checks,
      ``Perennial.TxscriptEngine.Exec.bip16_of_checks,
      ``Perennial.TxscriptEngine.Exec.nested_of_checks,
      ``Perennial.TxscriptEngine.Exec.outcome_ne_rejectStack,
      ``Perennial.TxscriptEngine.Exec.okB_runWitnessScript,
      ``Perennial.TxscriptEngine.Exec.outcome_accept,
      ``Perennial.TxscriptEngine.Exec.outcome_succeed,
      ``Perennial.TxscriptEngine.Exec.outcome_keepBottom,
      ``Perennial.TxscriptEngine.Exec.outcome_run_v0,
      ``Perennial.TxscriptEngine.Exec.outcome_run_tap,
      ``Perennial.TxscriptEngine.Exec.verdict_of_outcome,
      ``Perennial.TxscriptEngine.Exec.checkErrorB_must,
      ``Perennial.TxscriptEngine.Exec.checkErrorB_one,
      ``Perennial.TxscriptEngine.Exec.checkErrorB_top,
      ``Perennial.TxscriptEngine.Exec.sigVersion_base_of_idx,
      ``Perennial.TxscriptEngine.Exec.between_sig_w,
      ``Perennial.TxscriptEngine.Exec.between_pk_bip16_w,
      ``Perennial.TxscriptEngine.Exec.sigVersion_witnessV0,
      ``Perennial.TxscriptEngine.Exec.between_witness_run,
      ``Perennial.TxscriptEngine.Exec.between_witness_end,
      ``Perennial.TxscriptEngine.Exec.done_accept,
      ``Perennial.TxscriptEngine.Exec.done_keepBottom,
      ``Perennial.TxscriptEngine.Exec.done_succeed,
      ``Perennial.TxscriptEngine.Exec.map_toU8_ofU8,
      ``Perennial.TxscriptEngine.Exec.sint_ofNat_small,
      ``Perennial.TxscriptEngine.Exec.toNat_W64_small,
      ``Perennial.TxscriptEngine.Exec.version_le_of_witnessProgram?,
      ``Perennial.TxscriptEngine.Exec.verdict_call,
      ``Perennial.TxscriptEngine.Exec.native_stack,
      ``Perennial.TxscriptEngine.Exec.nested_stack,
      ``Perennial.TxscriptEngine.Exec.ownHashCache_built,
      ``Perennial.TxscriptEngine.Exec.wpWitnessCall,
      ``Perennial.TxscriptEngine.Exec.extrasChecker_run,
      ``Perennial.TxscriptEngine.Exec.extrasChecker_tap,
      ``Perennial.TxscriptEngine.Exec.ownCodeSep_W,
      ``Perennial.TxscriptEngine.Exec.ownScripts_len,
      ``Perennial.TxscriptEngine.Exec.witness_join,
      ``Perennial.TxscriptEngine.Exec.refines_step_end_witness,
      ``Perennial.TxscriptEngine.Exec.tame_of_closed,
      ``Perennial.TxscriptEngine.Exec.isPushOnly_cons,
      ``Perennial.TxscriptEngine.Exec.isPushOnly_reaches,
      ``Perennial.TxscriptEngine.Exec.tame_of_pushOnly,
      ``Perennial.TxscriptEngine.Exec.read_field0,
      ``Perennial.TxscriptEngine.Exec.read_direct,
      ``Perennial.TxscriptEngine.Exec.isPushOnly_of_witnessProgram,
      ``Perennial.TxscriptEngine.Exec.tame_of_p2sh,
      ``Perennial.TxscriptEngine.Exec.read_of_next,
      ``Perennial.TxscriptEngine.Exec.tame_head,
      ``Perennial.TxscriptEngine.Exec.dispatchCover_loop,
      ``Perennial.TxscriptEngine.Exec.refines_step_mid_any,
      ``Perennial.TxscriptEngine.Exec.refines_step_loop_any,
      ``Perennial.TxscriptEngine.Exec.wpExecuteLoop_any,
      ``Perennial.TxscriptEngine.Exec.wpExecute_any,
      ``Perennial.TxscriptEngine.Exec.tame_first,
      ``Perennial.TxscriptEngine.Exec.loopFacts_initial_any,
      ``Perennial.TxscriptEngine.Exec.ownReady_of_started_any,
      ``Perennial.TxscriptEngine.Exec.verdict_iff_any,
      ``Perennial.TxscriptEngine.Exec.ready_of_frame,
      ``Perennial.TxscriptEngine.Exec.newEngine_execute_any,
      ``Perennial.TxscriptEngine.Exec.newEngine_execute_any_scriptCheck,
      ``Perennial.TxscriptEngine.Exec.newEngine_execute_any_with,
      ``Perennial.TxscriptEngine.policyOf_eq_none,
      ``Perennial.TxscriptEngine.standardVerifyFlags_eq,
      ``Perennial.TxscriptEngine.verifyFlagsOf_standard,
      ``Perennial.TxscriptEngine.verifyScriptWith_policyOf,
      ``Perennial.TxscriptEngine.Setup.expectedEntries_signed,
      ``Perennial.TxscriptEngine.Setup.inputLookups_allResolve,
      ``Perennial.TxscriptEngine.Exec.length_le_goWitnessSize,
      ``Perennial.TxscriptEngine.Exec.any_zip_of_getElem,
      ``Perennial.TxscriptEngine.Exec.spendsTaproot_false,
      ``Perennial.TxscriptEngine.Exec.spendsTaproot_v1,
      ``Perennial.TxscriptEngine.Exec.recordedProgram_cases,
      ``Perennial.TxscriptEngine.Exec.recordedProgram_wp,
      ``Perennial.TxscriptEngine.Exec.kinds_of_coin,
      ``Perennial.TxscriptEngine.Exec.toNat_sint_lt,
      ``Perennial.TxscriptEngine.Exec.SpendVersions.kinds,
      ``Perennial.TxscriptEngine.Exec.length_le_encodeElems,
      ``Perennial.TxscriptEngine.Exec.encode_bytes_length,
      ``Perennial.TxscriptEngine.Exec.encodeElems_bytes_length,
      ``Perennial.TxscriptEngine.Exec.encode_witness_length,
      ``Perennial.TxscriptEngine.Exec.scriptSig_length_le_inputs,
      ``Perennial.TxscriptEngine.Exec.scriptSig_length_le_encode,
      ``Perennial.TxscriptEngine.Exec.goWitnessSize_le_encode,
      ``Perennial.TxscriptEngine.Exec.TxFits.scriptSig_lt,
      ``Perennial.TxscriptEngine.Exec.TxFits.scriptSig_at,
      ``Perennial.TxscriptEngine.Exec.TxFits.witness_lt] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
