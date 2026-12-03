import Txscript.Engine.Sig.CheckSig
import Txscript.Engine.Sig.LinkOn
import Txscript.Engine.Sig.CheckSigAdd
import Txscript.Engine.Sig.MultiSig
import Txscript.Engine.Sig.SigRep
import Lean

/-!
  # Axiom audit for the signature-opcode Go-order models

  Checks the transitive axiom dependencies of the verdict theorems of
  `Engine/Sig/` and the lemmas they rest on against the repository's
  allowlist: `propext`, `Classical.choice`, `Quot.sound`. Only
  `sigLink_ofSpend` and `sigLink_ofSpend_of_ne_tapscript` mention the Lean
  signature hashes, whose `Codec` instances carry the repository's natively
  checked `bv_decide` certificates (`BtcLean.CompactSize`, on the
  `AGENTS.md` allowlist); they alone are allowed those, as in the sighash
  audit. The policy flags,
  the frame links, the mode correspondence and the checker link are
  hypotheses of each theorem, never axioms; the signature and hash caches are
  modelled away (`Ops.lean`).
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.Sig.and_0x80_ne_zero_iff,
      ``Perennial.TxscriptEngine.Sig.derShape_iff,
      ``Perennial.TxscriptEngine.Sig.checkSignatureEncoding_eq,
      ``Perennial.TxscriptEngine.Sig.checkSignatureEncoding_of_policyOff,
      ``Perennial.TxscriptEngine.Sig.checkHashTypeEncoding_of_policyOff,
      ``Perennial.TxscriptEngine.Sig.checkPubKeyEncoding_of_policyOff,
      ``Perennial.TxscriptEngine.Sig.popN_eq,
      ``Perennial.TxscriptEngine.Sig.clampInt32_of_abs_lt,
      ``Perennial.TxscriptEngine.Sig.abstractVerify_pushBool,
      ``Perennial.TxscriptEngine.Sig.subScript_eq_scriptCode,
      ``Perennial.TxscriptEngine.Sig.verifyEncoded_eq_and_parses,
      ``Perennial.TxscriptEngine.Sig.sigLink_ofSpend,
      ``Perennial.TxscriptEngine.Sig.sigLink_ofSpend_of_ne_tapscript,
      ``Perennial.TxscriptEngine.Sig.parseTaprootSigAndPubKey_zero_hashType,
      ``Perennial.TxscriptEngine.Sig.SigLink.on,
      ``Perennial.TxscriptEngine.Sig.SigLinkOn.exists_sigLink,
      ``Perennial.TxscriptEngine.Sig.checkSig_congr,
      ``Perennial.TxscriptEngine.Sig.checkSigAdd_congr,
      ``Perennial.TxscriptEngine.Sig.checkMultiSig_congr,
      ``Perennial.TxscriptEngine.Sig.checkSig_core,
      ``Perennial.TxscriptEngine.Sig.checkSig_agrees,
      ``Perennial.TxscriptEngine.Sig.removeSignatures_eq_foldl,
      ``Perennial.TxscriptEngine.Sig.multiSigLoop_agrees,
      ``Perennial.TxscriptEngine.Sig.checkMultiSig_agrees,
      ``Perennial.TxscriptEngine.Sig.checkSigAdd_agrees] do
    let axioms ← liftCoreM (collectAxioms name)
    let codec := [``Perennial.TxscriptEngine.Sig.sigLink_ofSpend,
      ``Perennial.TxscriptEngine.Sig.sigLink_ofSpend_of_ne_tapscript].contains name
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(codec && (ax.toString.splitOn "_native.bv_decide.ax").length > 1)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
