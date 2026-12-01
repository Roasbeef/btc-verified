import Txscript.Engine.Sig.Go.MultiSigRefines
import Txscript.Engine.Sig.Go.MultiSigWitnessV0Refines
import Txscript.Engine.Sig.Go.MultiSigTapscript
import Lean

/-!
  # Axiom audit for the `OP_CHECKMULTISIG` triples

  Checks the transitive axiom dependencies of every theorem of the `MultiSig*`
  modules of `Engine/Sig/Go/` against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`, plus the natively checked `bv_decide`
  certificates that the repository's `Codec` laws record (as in `Audit.lean`).
  The dependencies (`SigDeps`), the crypto and sighash contracts
  (`ScriptCryptoContracts`, `SighashContracts`) and
  the signature and hash cache views (`SigRep`, `HashCacheRep`) are
  parameters, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.Sig.ownSlice_len_keep,
      ``Perennial.TxscriptEngine.Sig.ownKeys_nil,
      ``Perennial.TxscriptEngine.Sig.ownKeys_snoc,
      ``Perennial.TxscriptEngine.Sig.ownKeys_length,
      ``Perennial.TxscriptEngine.Sig.ownKeys_lookup,
      ``Perennial.TxscriptEngine.Sig.ownInfos_cons,
      ``Perennial.TxscriptEngine.Sig.ownInfos_nil,
      ``Perennial.TxscriptEngine.Sig.ownInfos_snoc,
      ``Perennial.TxscriptEngine.Sig.ownInfos_length,
      ``Perennial.TxscriptEngine.Sig.ownInfos_acc,
      ``Perennial.TxscriptEngine.Sig.sint_succ,
      ``Perennial.TxscriptEngine.Sig.list_set_of_getElem?,
      ``Perennial.TxscriptEngine.Sig.multiSigPost_error,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckMultiSigLegacy,
      ``Perennial.TxscriptEngine.Sig.popByteArray_ok,
      ``Perennial.TxscriptEngine.Sig.popInt_ok,
      ``Perennial.TxscriptEngine.Sig.popN_ok,
      ``Perennial.TxscriptEngine.Sig.checkMultiSig_ok_shape,
      ``Perennial.TxscriptEngine.Sig.legacyEnv_facts,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckMultiSig_legacy,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckMultiSigVerify_legacy,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckMultiSigWitnessV0_any,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckMultiSigWitnessV0,
      ``Perennial.TxscriptEngine.Sig.witnessV0Env_facts,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckMultiSig_witnessV0,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckMultiSigVerify_witnessV0,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckMultiSig_tapscript,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckMultiSig_tapscript,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckMultiSigVerify_tapscript] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
