import Txscript.Engine.Sig.StackMinimal
import Txscript.Engine.Sig.EncodingMinimal
import Txscript.Engine.Sig.MultiSigMinimal
import Txscript.Engine.Sig.CheckSigAddMinimal
import Txscript.Engine.Sig.TapReadyMono
import Txscript.Engine.Sig.PolicyClear
import Lean

/-!
  # Axiom audit for the signature models with MINIMALDATA free

  Checks the transitive axiom dependencies of every theorem in the
  `…Minimal` modules, `TapReadyMono.lean` and `PolicyClear.lean` of this
  directory against the
  repository's allowlist:
  `propext`, `Classical.choice`, `Quot.sound`.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.Sig.Agrees.strict,
      ``Perennial.TxscriptEngine.Sig.AgreesStrict.eq_ok,
      ``Perennial.TxscriptEngine.Sig.AgreesStrict.eq_error,
      ``Perennial.TxscriptEngine.Sig.checkSignatureEncoding_of_policyOffMinimal,
      ``Perennial.TxscriptEngine.Sig.checkHashTypeEncoding_of_policyOffMinimal,
      ``Perennial.TxscriptEngine.Sig.checkPubKeyEncoding_of_policyOffMinimal,
      ``Perennial.TxscriptEngine.Sig.multiSigLoop_agrees_policyMinimal,
      ``Perennial.TxscriptEngine.Sig.checkMultiSig_agrees_minimal,
      ``Perennial.TxscriptEngine.Sig.checkSigAdd_agrees_minimal,
      ``Perennial.TxscriptEngine.Sig.verify_restrictTap,
      ``Perennial.TxscriptEngine.Sig.finishCheckSig_restrictTap,
      ``Perennial.TxscriptEngine.Sig.selectVerifier_tap_nonempty,
      ``Perennial.TxscriptEngine.Sig.checkSig_restrictTap,
      ``Perennial.TxscriptEngine.Sig.checkSigVerify_restrictTap,
      ``Perennial.TxscriptEngine.Sig.AgreesStrict.of_okMono,
      ``Perennial.TxscriptEngine.Sig.checkHashTypeEncoding_sigClear,
      ``Perennial.TxscriptEngine.Sig.checkPubKeyEncoding_sigClear,
      ``Perennial.TxscriptEngine.Sig.checkSignatureEncoding_sigClear,
      ``Perennial.TxscriptEngine.Sig.checkTapscriptPubKeyEncoding_clear,
      ``Perennial.TxscriptEngine.Sig.checkHashTypeEncoding_isScriptError,
      ``Perennial.TxscriptEngine.Sig.checkSignatureEncoding_isScriptError,
      ``Perennial.TxscriptEngine.Sig.checkPubKeyEncoding_isScriptError,
      ``Perennial.TxscriptEngine.Sig.parseBaseSigAndPubkey_clear,
      ``Perennial.TxscriptEngine.Sig.parseBaseSigAndPubkey_clear_error,
      ``Perennial.TxscriptEngine.Sig.selectVerifier_clear,
      ``Perennial.TxscriptEngine.Sig.finishValid_clear,
      ``Perennial.TxscriptEngine.Sig.finishCheckSig_clear,
      ``Perennial.TxscriptEngine.Sig.checkSig_clear,
      ``Perennial.TxscriptEngine.Sig.checkSigVerify_clear,
      ``Perennial.TxscriptEngine.Sig.checkSigAdd_clear,
      ``Perennial.TxscriptEngine.Sig.multiSigLoop_clear,
      ``Perennial.TxscriptEngine.Sig.removeSignatures_clear,
      ``Perennial.TxscriptEngine.Sig.checkMultiSig_clear,
      ``Perennial.TxscriptEngine.Sig.checkMultiSigVerify_clear,
      ``Perennial.TxscriptEngine.Sig.checkSig_agrees_any,
      ``Perennial.TxscriptEngine.Sig.checkMultiSig_agrees_any,
      ``Perennial.TxscriptEngine.Sig.checkSigAdd_agrees_any,
      ``Perennial.TxscriptEngine.Sig.checkSignatureEncoding_of_sigPolicyOff,
      ``Perennial.TxscriptEngine.Sig.checkHashTypeEncoding_of_sigPolicyOff,
      ``Perennial.TxscriptEngine.Sig.checkPubKeyEncoding_of_sigPolicyOff,
      ``Perennial.TxscriptEngine.Sig.checkSigAdd_restrictTap] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
