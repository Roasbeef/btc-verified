import Txscript.Engine.Setup.Views
import Txscript.Engine.Setup.Tokenizer
import Txscript.Engine.Setup.Fetch
import Txscript.Engine.Setup.NewEngineFlags
import Lean

/-!
  # Axiom audit for the engine setup

  Checks the transitive axiom dependencies of every theorem and interface
  instance of `Engine/Setup/` against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`, plus the natively checked `bv_decide`
  certificates that the repository's `Codec` laws record, which reach
  statements mentioning Lean transactions. The fetcher contract
  (`FetcherSpec`) is a precondition, never an axiom.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.Setup.ownExtras_persistentPart,
      ``Perennial.TxscriptEngine.Setup.ownSigView_persistent,
      ``Perennial.TxscriptEngine.Setup.prevOutEntries_eq_allPrevOuts,
      ``Perennial.TxscriptEngine.Setup.prevOutEntry_of_resolved,
      ``Perennial.TxscriptEngine.Setup.lockLink_of_checker,
      ``Perennial.TxscriptEngine.Setup.sigViewLink_of_checker,
      ``Perennial.TxscriptEngine.Setup.lockTimeRep,
      ``Perennial.TxscriptEngine.Setup.sigRep,
      ``Perennial.TxscriptEngine.Setup.hashCacheRep,
      ``Perennial.TxscriptEngine.Setup.tapSigRep,
      ``Perennial.TxscriptEngine.Setup.tokenizerRep,
      ``Perennial.TxscriptEngine.Setup.ownTokenizerRep_of,
      ``Perennial.TxscriptEngine.Setup.exists_map_some_of_all,
      ``Perennial.TxscriptEngine.Setup.resolved_iff_allPrevOuts,
      ``Perennial.TxscriptEngine.Setup.wpPrevOutsResolved,
      ``Perennial.TxscriptEngine.Setup.fetchedEntry_nil_iff,
      ``Perennial.TxscriptEngine.Setup.wpFetchPrevOutput,
      ``Perennial.TxscriptEngine.Setup.wpFetchPrevOuts,
      ``Perennial.TxscriptEngine.Setup.wpFetchPrevOuts_nil,
      ``Perennial.TxscriptEngine.Setup.fetchedEntry_prevOutEntry,
      ``Perennial.TxscriptEngine.Setup.fetched_ownPrevOuts,
      ``Perennial.TxscriptEngine.Setup.fetched_resolved,
      ``Perennial.TxscriptEngine.Setup.stack_fields,
      ``Perennial.TxscriptEngine.Setup.Engine_fields,
      ``Perennial.TxscriptEngine.Setup.verifyScript_nil_nil,
      ``Perennial.TxscriptEngine.Setup.wpNewEngine_invalidIndex,
      ``Perennial.TxscriptEngine.Setup.wpNewEngine_emptyScripts,
      ``Perennial.TxscriptEngine.Setup.wpNewEngine_invalidFlags] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
