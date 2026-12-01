import Txscript.Engine.Sig.Go.RefinesCheckSig
import Txscript.Engine.Sig.Go.RefinesCheckSigWitnessV0
import Txscript.Engine.Sig.Go.DepsProved
import Txscript.Engine.Sig.Go.RefinesCheckSigLegacyProved
import Lean

/-!
  # Axiom audit for the signature-opcode triples

  Checks the transitive axiom dependencies of every triple and lemma of
  `Engine/Sig/Go/` against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`, plus the natively checked `bv_decide`
  certificates that the repository's `Codec` laws (`BtcLean.CompactSize`)
  record, which reach statements mentioning the Lean signature hashes, as in
  the sighash audit. The dependencies (`SigDeps`), the crypto contracts
  (`ScriptCryptoContracts`), the sighash contracts (`SighashContracts`) and
  the signature and hash cache views (`SigRep`, `HashCacheRep`) are parameters, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.Sig.isScriptErrorValue_ne_nil,
      ``Perennial.TxscriptEngine.Sig.ScriptErrRel.sigErrRel,
      ``Perennial.TxscriptEngine.Sig.wpCheckHashTypeEncoding,
      ``Perennial.TxscriptEngine.Sig.wpIsCompressedPubKey,
      ``Perennial.TxscriptEngine.Sig.wpCheckPubKeyEncoding,
      ``Perennial.TxscriptEngine.Sig.wpCheckSignatureEncoding,
      ``Perennial.TxscriptEngine.Sig.wpSubScript,
      ``Perennial.TxscriptEngine.Sig.wpTallysigOp,
      ``Perennial.TxscriptEngine.Sig.dropLast_slice,
      ``Perennial.TxscriptEngine.Sig.ecdsaSignatureParses_eq_lax,
      ``Perennial.TxscriptEngine.Sig.checkHashTypeEncoding_ne_ecdsa,
      ``Perennial.TxscriptEngine.Sig.checkSignatureEncoding_ne_ecdsa,
      ``Perennial.TxscriptEngine.Sig.checkPubKeyEncoding_ne_ecdsa,
      ``Perennial.TxscriptEngine.Sig.wpParseBaseSigAndPubkey,
      ``Perennial.TxscriptEngine.Sig.wpParseBaseSigVerifier,
      ``Perennial.TxscriptEngine.Sig.wpNewBaseSigVerifier,
      ``Perennial.TxscriptEngine.Sig.wpNewBaseSegwitSigVerifier,
      ``Perennial.TxscriptEngine.Sig.sigVerifier_base_acc,
      ``Perennial.TxscriptEngine.Sig.wpVerifySigCheckECDSA,
      ``Perennial.TxscriptEngine.Sig.wpCheckSignatureECDSA,
      ``Perennial.TxscriptEngine.Sig.wpBaseVerifySig,
      ``Perennial.TxscriptEngine.Sig.wpBaseVerify,
      ``Perennial.TxscriptEngine.Sig.wpVerifyBase,
      ``Perennial.TxscriptEngine.Sig.parseBase_error_of_policyOff,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckSigLegacy,
      ``Perennial.TxscriptEngine.Sig.selectVerifier_legacy,
      ``Perennial.TxscriptEngine.Sig.finishValid_ok,
      ``Perennial.TxscriptEngine.Sig.finishCheckSig_ok,
      ``Perennial.TxscriptEngine.Sig.checkSig_legacy_frame,
      ``Perennial.TxscriptEngine.Sig.checkSig_legacy_len,
      ``Perennial.TxscriptEngine.Sig.ownMsgTx_inputs_lt,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSig_legacy,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSigVerify_legacy,
      ``Perennial.TxscriptEngine.Sig.wpVerifySegwitV0,
      ``Perennial.TxscriptEngine.Sig.wpVerifyWitnessV0,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckSigWitnessV0,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckSigWitnessV0_any,
      ``Perennial.TxscriptEngine.Sig.buildsCache_of_allPrevOuts,
      ``Perennial.TxscriptEngine.Sig.sigVersion_witnessV0,
      ``Perennial.TxscriptEngine.Sig.scriptIdx_nonneg,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSig_witnessV0,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSigVerify_witnessV0,
      ``Perennial.TxscriptEngine.Sig.wpRemoveSignatureRO,
      ``Perennial.TxscriptEngine.Sig.wpCalcSignatureHashRO,
      ``Perennial.TxscriptEngine.Sig.wpBaseVerifyProved,
      ``Perennial.TxscriptEngine.Sig.wpVerifyBaseProved,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckSigLegacyProved,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSig_legacyProved,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSigVerify_legacyProved] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
