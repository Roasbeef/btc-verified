import Txscript.Engine.Sig.Go.MultiSigWitnessV0
import Txscript.Engine.Sig.EncodingMinimal

/-!
  # `opcodeCheckMultiSig` in a witness v0 script, MINIMALDATA free

  `wpOpcodeCheckMultiSigWitnessV0_any` (`MultiSigWitnessV0.lean`) is stated
  for every value of the data stack's minimal flag, under `PolicyOffMinimal`
  (`FlagsMinimal.lean`): the proof reads only the CONST_SCRIPTCODE, NULLFAIL,
  STRICTENC, LOW_S and WITNESS_PUBKEYTYPE bits.
  `wpOpcodeCheckMultiSigWitnessV0_minimal` is its corollary for fully
  resolved previous outputs when the hash cache is `nil`, where only the
  Go-order model's outcome remains.

  Checked claims:
  * `wpOpcodeCheckMultiSigWitnessV0_minimal`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts wpECDSASignatureParses)
open TxscriptSighash (ownPrevOuts allPrevOuts ownTxSigHashes hasV0Inputs isP2WPKHProgram
  witnessScriptCode SighashContracts)
open _root_.BtcLean.Script (ExecState)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [scriptcrypto.laxSignature.TypeAssumptions]
variable [FuncUnfold scriptcrypto.parseDERLax [] scriptcrypto.parseDERLax.impl]
variable [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
variable [FuncUnfold scriptcrypto.ScalarInRange [] scriptcrypto.ScalarInRange.impl]
variable [FuncUnfold scriptcrypto.normalizeS [] scriptcrypto.normalizeS.impl]
variable [FuncUnfold scriptcrypto.ECDSAVerify [] scriptcrypto.ECDSAVerify.impl]
variable [FuncUnfold scriptcrypto.ECDSASignatureParses [] scriptcrypto.ECDSASignatureParses.impl]
variable [txscript.v2.SigHashType.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.parsedSigInfo.TypeAssumptions] [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
variable [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions] [txscript.v2.sigVerifier.TypeAssumptions]
variable [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [FuncUnfold txscript.v2.parseBaseSigAndPubkey [] txscript.v2.parseBaseSigAndPubkey.impl]
variable [FuncUnfold txscript.v2.parseBaseSigVerifier [] txscript.v2.parseBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.newBaseSigVerifier [] txscript.v2.newBaseSigVerifier.impl]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [FuncUnfold txscript.v2.calcWitnessSignatureHashRaw []
  txscript.v2.calcWitnessSignatureHashRaw.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold txscript.v2.newTxSigHashes [] txscript.v2.newTxSigHashes.impl]
variable [FuncUnfold txscript.v2.IsPayToTaproot [] txscript.v2.IsPayToTaproot.impl]
variable [FuncUnfold txscript.v2.calcHashPrevOuts [] txscript.v2.calcHashPrevOuts.impl]
variable [FuncUnfold txscript.v2.calcHashSequence [] txscript.v2.calcHashSequence.impl]
variable [FuncUnfold txscript.v2.calcHashOutputs [] txscript.v2.calcHashOutputs.impl]
variable [FuncUnfold txscript.v2.calcHashInputAmounts [] txscript.v2.calcHashInputAmounts.impl]
variable [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
variable [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
variable [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

attribute [-instance] go.SliceSemantics.composite_literal_slice


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- **`opcodeCheckMultiSig` in a witness v0 script.** With no taproot context
and a version 0 witness program, under `PolicyOffMinimal`, with the last code
separator inside the running script and the script code from it on not a
P2WPKH program, an input index naming an input, a hash cache that is `nil` or
built for the represented transaction and spent outputs (one per input, some
counting as version 0), an operation count below `2 ^ 62` and a small data
stack, `opcodeCheckMultiSig` returns the Go-order model's outcome
`checkMultiSig ops (witnessV0Env m v) s` on the data stack and `numOps`
(`MultiSigPost`), and leaves the mode and `lastCodeSep` unchanged (module
header). -/
theorem wpOpcodeCheckMultiSigWitnessV0_minimal
    [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (D : SigDeps GF) (C : ScriptCryptoContracts GF)
    (K : SighashContracts GF) (ops : SigOps)
    (vm opp : Loc) (dataSl : GoSlice) (m : EngineMode) (s : ExecState) (v : SigView)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut) (lcs nops : w64)
    (htap : m.taprootCtx = null) (hprog : m.witnessProgram ≠ slice.nil)
    (hwv : m.witnessVersion = W64 0)
    (hpol : PolicyOffMinimal m.flags) (hsi : 0 ≤ sint.Z m.scriptIdx)
    (hlcs : sint.Z lcs = (SigEnv.lastCodeSep s : Int))
    (hlcs2 : SigEnv.lastCodeSep s ≤ v.scriptBytes.length)
    (hp2wpkh : isP2WPKHProgram (v.scriptBytes.drop (SigEnv.lastCodeSep s)) = false)
    (hnops : sint.Z nops = (s.opCount : Int)) (hopc : s.opCount < 2 ^ 62)
    (hidx : 0 ≤ sint.Z v.txIdx) (hidx2 : (sint.Z v.txIdx).toNat < tx.body.inputs.val.length)
    (outs : List (Option _root_.BtcLean.TxOut))
    (houts : v.hashCache = null → outs = allPrevOuts spent)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hv0in : hasV0Inputs tx.body spent = true)
    (hsmall : s.stack.length < 2 ^ 30)
    (hP : ∀ pk, ops.ecdsaPubKeyParses pk = (_root_.BtcLean.Secp256k1.parseSec1 pk).isSome)
    (hS : ops.ecdsaSignatureParses = laxSignatureParses)
    (hV : ∀ pk sig hash, ops.ecdsaVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false pk sig hash)
    (hW : ∀ code ht, ops.witnessV0Sighash code ht =
      some (_root_.BtcLean.Script.Sighash.witnessV0 code (UInt64.ofBitVec v.inputAmount) tx
        (sint.Z v.txIdx).toNat ht).bytes) :
    {{ (ownMode vm m ∗ ownDStack vm m s.stack ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        engineField go!"numOps" vm ↦ nops ∗
        ownSigView vm m v ∗ engineField go!"scripts" vm ↦ v.scripts ∗
        TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗
        ownPrevOuts v.prevOuts outs ∗ ownHashCache v.hashCache tx spent ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeCheckMultiSig [])) (Val #opp))
        (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err; ownMode vm m ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        engineField go!"scripts" vm ↦ v.scripts ∗
        MultiSigPost vm m (checkMultiSig ops (witnessV0Env m v) s) err }} := by
  iintro %Φ Hpre HΦ
  have hb := buildsCache_of_allPrevOuts (body := tx.body) hspent houts
  iapply (wpOpcodeCheckMultiSigWitnessV0_any D C K ops vm opp dataSl m s v tx spent lcs nops
    htap hprog hwv hpol hsi hlcs hlcs2 hp2wpkh hnops hopc hidx hidx2 outs
    (fun h => ⟨(hb h).1, (hb h).2.1⟩) hspent hv0in hsmall hP hS hV hW) $$ [$Hpre]
  inext
  iintro %err ⟨H1, H2, H3, Hpost⟩
  icases Hpost with (Hpost | ⟨%Hmiss, -⟩)
  · iapply HΦ; iframe
  · exact absurd (hb Hmiss.1).2.2 Hmiss.2.1

end

end Sig
end TxscriptEngine
end Perennial
