import Txscript.Engine.Setup.WitnessRule
import Txscript.Engine.Setup.WitnessFetch
import Txscript.Engine.Setup.WitnessStack
import Txscript.Engine.Setup.WitnessKeySpend
import Lean

/-!
  # Axiom audit for the `NewEngine` script checks and witness-program pieces

  Checks the transitive axiom dependencies of every theorem of
  `NewEngineRule.lean` and the `Witness*.lean` modules of `Engine/Setup/`
  against the repository's allowlist: `propext`, `Classical.choice`,
  `Quot.sound`, plus the natively checked `bv_decide` certificates that the
  repository's `Codec` laws record. The contracts of `WitnessContracts.lean`
  and the other assumed Go behaviour are hypotheses of the theorems, never
  axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``Perennial.TxscriptEngine.Setup.goIsScriptHash_eq,
      ``Perennial.TxscriptEngine.Setup.goPayToPubKeyHash_eq,
      ``Perennial.TxscriptEngine.Setup.goCanonicalPush_eq,
      ``Perennial.TxscriptEngine.Setup.goIsAnnexed_eq,
      ``Perennial.TxscriptEngine.Setup.read_of_le_75,
      ``Perennial.TxscriptEngine.Setup.read_zero,
      ``Perennial.TxscriptEngine.Setup.read_of_goIsSmallInt,
      ``Perennial.TxscriptEngine.Setup.goWitnessProgramInfo_eq,
      ``Perennial.TxscriptEngine.Setup.isPushOnly_eq_token,
      ``Perennial.TxscriptEngine.Setup.run_error_of_tokenize_none,
      ``Perennial.TxscriptEngine.Setup.eval_error_of_tokenize_none,
      ``Perennial.TxscriptEngine.Setup.verifyScript_error_of_legacy,
      ``Perennial.TxscriptEngine.Setup.verifyLegacyStacks_error,
      ``Perennial.TxscriptEngine.Setup.verifyScript_scriptSig_tooBig,
      ``Perennial.TxscriptEngine.Setup.verifyScript_scriptPubKey_tooBig,
      ``Perennial.TxscriptEngine.Setup.verifyScript_scriptSig_unparsed,
      ``Perennial.TxscriptEngine.Setup.verifyScript_scriptPubKey_unparsed,
      ``Perennial.TxscriptEngine.Setup.verifyScript_p2sh_notPushOnly,
      ``Perennial.TxscriptEngine.Setup.verifyScript_witnessMalleated,
      ``Perennial.TxscriptEngine.Setup.onlyLookup_length,
      ``Perennial.TxscriptEngine.Setup.onlyLookup_getElem?_self,
      ``Perennial.TxscriptEngine.Setup.wpFetchInputPrevOut,
      ``Perennial.TxscriptEngine.Setup.wpFetchInputPrevOut_nil,
      ``Perennial.TxscriptEngine.Setup.wpIsWitnessProgram,
      ``Perennial.TxscriptEngine.Setup.wpExtractWitnessProgramInfo,
      ``Perennial.TxscriptEngine.Setup.length_of_witnessProgram?,
      ``Perennial.TxscriptEngine.Setup.wpBuildWitnessProgram,
      ``Perennial.TxscriptEngine.Setup.isPushOnly_cons_of_read,
      ``Perennial.TxscriptEngine.Setup.isPushOnly_cons_of_read_none,
      ``Perennial.TxscriptEngine.Setup.lastPushFrom_cons_of_read,
      ``Perennial.TxscriptEngine.Setup.step_pushOnly,
      ``Perennial.TxscriptEngine.Setup.run_pushOnly,
      ``Perennial.TxscriptEngine.Setup.programOf_pushValue,
      ``Perennial.TxscriptEngine.Setup.lastPushFrom_programOf,
      ``Perennial.TxscriptEngine.Setup.top_witnessProgram?_eq_finalData,
      ``Perennial.TxscriptEngine.Setup.verifyPayToScriptHash_ok,
      ``Perennial.TxscriptEngine.Setup.verifyScript_of_legacy_ok,
      ``Perennial.TxscriptEngine.Setup.eval_of_verifyLegacyStacks,
      ``Perennial.TxscriptEngine.Setup.verifyScript_error_of_buildOutcome,
      ``Perennial.TxscriptEngine.Setup.wpSetStack,
      ``Perennial.TxscriptEngine.Setup.wpEngineSetStack,
      ``Perennial.TxscriptEngine.Setup.keySpendVerdict_eq,
      ``Perennial.TxscriptEngine.Setup.ownWitness_items,
      ``Perennial.TxscriptEngine.Setup.ownMsgTx_witness,
      ``Perennial.TxscriptEngine.Setup.wpVerifyTaprootKeySpend] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
