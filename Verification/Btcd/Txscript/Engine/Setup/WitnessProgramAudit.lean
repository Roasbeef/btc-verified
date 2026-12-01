import Txscript.Engine.Setup.WitnessProgram
import Txscript.Engine.Setup.WitnessProgramContractsProved
import Lean

/-!
  # Axiom audit for the `verifyWitnessProgram` triples

  Checks the transitive axiom dependencies of every theorem of the
  `WitnessProgram*.lean` modules of `Engine/Setup/` against the repository's
  allowlist: `propext`, `Classical.choice`, `Quot.sound`, plus the natively
  checked `bv_decide` certificates that the repository's `Codec` laws record.
  The contracts of `WitnessProgramContracts.lean` (proved in
  `WitnessProgramContractsProved.lean`, also audited here),
  `WitnessContracts.lean` and the other assumed Go behaviour are hypotheses
  of the theorems, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``Perennial.TxscriptEngine.Setup.scan_ne_malformed_of_tokenize,
      ``Perennial.TxscriptEngine.Setup.executeWitnessScript_of_checks,
      ``Perennial.TxscriptEngine.Setup.executeWitnessScript_error_of_eval,
      ``Perennial.TxscriptEngine.Setup.executeWitnessScript_error_of_elements,
      ``Perennial.TxscriptEngine.Setup.of_elementsOk,
      ``Perennial.TxscriptEngine.Setup.of_not_elementsOk,
      ``Perennial.TxscriptEngine.Setup.elementsOk_of_le,
      ``Perennial.TxscriptEngine.Setup.elementsOk_false_of_mem,
      ``Perennial.TxscriptEngine.Setup.verifyWitnessProgram_of_outcome,
      ``Perennial.TxscriptEngine.Setup.rejectStack_cases,
      ``Perennial.TxscriptEngine.Setup.goVarIntSize_eq,
      ``Perennial.TxscriptEngine.Setup.goWitnessSize_eq,
      ``Perennial.TxscriptEngine.Setup.set_replicate_append,
      ``Perennial.TxscriptEngine.Setup.varIntSerializeSizeContract_holds,
      ``Perennial.TxscriptEngine.Setup.getStackContract_holds,
      ``Perennial.TxscriptEngine.Setup.bigSepL_persist_of_mem,
      ``Perennial.TxscriptEngine.Setup.ownElements_of_witnessItems,
      ``Perennial.TxscriptEngine.Setup.ownElements_take,
      ``Perennial.TxscriptEngine.Setup.wpEngineGetStack,
      ``Perennial.TxscriptEngine.Setup.wpSerializeSize,
      ``Perennial.TxscriptEngine.Setup.wpWitnessProgramAcceptStack,
      ``Perennial.TxscriptEngine.Setup.wpIsPayToAnchorWitnessProgram,
      ``Perennial.TxscriptEngine.Setup.taprootExecutionCtx_fields,
      ``Perennial.TxscriptEngine.Setup.wpNewTaprootExecutionCtx,
      ``Perennial.TxscriptEngine.Setup.ownWitnessItems_len,
      ``Perennial.TxscriptEngine.Setup.ownElements_lookup,
      ``Perennial.TxscriptEngine.Setup.wpVerifyWitnessProgram_v0,
      ``Perennial.TxscriptEngine.Setup.getLast_map_toU8,
      ``Perennial.TxscriptEngine.Setup.wpVerifyWitnessProgram_other,
      ``Perennial.TxscriptEngine.Setup.reverse_cons_cons,
      ``Perennial.TxscriptEngine.Setup.length_le_goWitnessSize,
      ``Perennial.TxscriptEngine.Setup.mem_of_mem_stripAnnex,
      ``Perennial.TxscriptEngine.Setup.ownElements_wf,
      ``Perennial.TxscriptEngine.Setup.wpVerifyWitnessProgram_taproot_gen,
      ``Perennial.TxscriptEngine.Setup.wpVerifyWitnessProgram_taproot,
      ``Perennial.TxscriptEngine.Setup.wpVerifyWitnessProgram_taproot_any,
      ``Perennial.TxscriptEngine.Setup.ownKeySpendInputs_eq,
      ``Perennial.TxscriptEngine.Setup.ownKeySpendInputsWith_of_not,
      ``Perennial.TxscriptEngine.Setup.verifyWitnessProgramSpecAny_of_spec,
      ``Perennial.TxscriptEngine.Setup.wpVerifyWitnessProgram_any,
      ``Perennial.TxscriptEngine.Setup.witnessOutcome_rule,
      ``Perennial.TxscriptEngine.Setup.wpVerifyWitnessProgram] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
