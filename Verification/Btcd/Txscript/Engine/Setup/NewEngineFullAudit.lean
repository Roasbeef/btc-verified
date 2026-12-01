import Txscript.Engine.Setup.NewEngineFull
import Txscript.Engine.Setup.NewEngineInvalidFlags
import Lean

/-!
  # Axiom audit for the whole `NewEngine` triple

  Checks the transitive axiom dependencies of every theorem of
  `NewEngineFullRule.lean` and `NewEngineFull.lean` against the repository's
  allowlist: `propext`, `Classical.choice`, `Quot.sound`, plus the natively
  checked `bv_decide` certificates that the repository's `Codec` laws record.
  The callee contracts, the fetcher contract and the caller-side facts are
  hypotheses of `wpNewEngine`, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``Perennial.TxscriptEngine.Setup.inputWitness_of_witnesses,
      ``Perennial.TxscriptEngine.Setup.prevOutsAgree_inputLookups,
      ``Perennial.TxscriptEngine.Setup.prevOutsAgree_onlyLookup,
      ``Perennial.TxscriptEngine.Setup.allPrevOuts_eq_of_agree,
      ``Perennial.TxscriptEngine.Setup.verifyScript_error_of_scriptSize,
      ``Perennial.TxscriptEngine.Setup.verifyScript_error_of_unparsed,
      ``Perennial.TxscriptEngine.Setup.isPayToScriptHash_of_witnessProgram?,
      ``Perennial.TxscriptEngine.Setup.verifyScript_native,
      ``Perennial.TxscriptEngine.Setup.recordedProgram_eq_rule,
      ``Perennial.TxscriptEngine.Setup.program_length_of_witnessProgram?,
      ``Perennial.TxscriptEngine.Setup.program_length_of_recordedProgram,
      ``Perennial.TxscriptEngine.Setup.buildOutcome_of_recordedProgram,
      ``Perennial.TxscriptEngine.Setup.recordedProgram_rule,
      ``Perennial.TxscriptEngine.Setup.scriptCheck_eq_false_of_error,
      ``Perennial.TxscriptEngine.Setup.ownWitnessFields_open,
      ``Perennial.TxscriptEngine.Setup.wpNewEngine_policy,
      ``Perennial.TxscriptEngine.Setup.wpNewEngine,
      ``Perennial.TxscriptEngine.Setup.wpNewEngine_cleanStack_invalid,
      ``Perennial.TxscriptEngine.Setup.wpNewEngine_witness_noP2sh_invalid] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
