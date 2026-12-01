import Txscript.Engine.Sig.Go.TapscriptRefines
import Txscript.Engine.Sig.Go.CheckSigAddRefines
import Lean

/-!
  # Axiom audit for the tapscript signature-opcode triples

  Checks the transitive axiom dependencies of every triple and lemma of the
  tapscript modules of `Engine/Sig/Go/` (`Tapscript*.lean`,
  `CheckSigAdd*.lean`) against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`, plus the natively checked `bv_decide`
  certificates that the repository's `Codec` laws record, as in `Audit.lean`.
  The dependencies (`SigDeps`, `TapSigDeps`), the contracts
  (`ScriptCryptoContracts`, `SighashContracts`) and the extras' interfaces
  (`SigRep`, `TapSigRep`) are parameters, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.Sig.toU8_getD,
      ``Perennial.TxscriptEngine.Sig.wpParseTaprootSigAndPubKey,
      ``Perennial.TxscriptEngine.Sig.wpNewTaprootSigVerifier,
      ``Perennial.TxscriptEngine.Sig.wpNewBaseTapscriptSigVerifier,
      ``Perennial.TxscriptEngine.Sig.wpCheckTapscriptPubKeyEncoding,
      ``Perennial.TxscriptEngine.Sig.verify_tapscript,
      ``Perennial.TxscriptEngine.Sig.sigVerifier_taproot_acc,
      ``Perennial.TxscriptEngine.Sig.wpVerifySigCheckSchnorr,
      ``Perennial.TxscriptEngine.Sig.wpCheckSignatureSchnorr,
      ``Perennial.TxscriptEngine.Sig.wpTapVerifySig,
      ``Perennial.TxscriptEngine.Sig.wpVerifyTapscript,
      ``Perennial.TxscriptEngine.Sig.wpVerifyTapscript_any,
      ``Perennial.TxscriptEngine.Sig.wpVerifyTapscriptKind,
      ``Perennial.TxscriptEngine.Sig.wpVerifyTapscriptKind_any,
      ``Perennial.TxscriptEngine.Sig.wpVerifyUnknownKey,
      ``Perennial.TxscriptEngine.Sig.ownMode_tapFields,
      ``Perennial.TxscriptEngine.Sig.ownTapBudget_open,
      ``Perennial.TxscriptEngine.Sig.ownTapBudget_close,
      ``Perennial.TxscriptEngine.Sig.newBaseTapscript_ok_pk,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckSigTapscript,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckSigTapscript_any,
      ``Perennial.TxscriptEngine.Sig.checkSig_tap_frame,
      ``Perennial.TxscriptEngine.Sig.sigVersion_tapscript,
      ``Perennial.TxscriptEngine.Sig.ownCodeSep_tap_open,
      ``Perennial.TxscriptEngine.Sig.ownCodeSep_tap_close,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSig_tapscript,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSigVerify_tapscript,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckSigAdd,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckSigAdd_any,
      ``Perennial.TxscriptEngine.Sig.checkSigAdd_frame,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSigAdd,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckSigAdd_noTaproot,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSigAdd_noTaproot] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
