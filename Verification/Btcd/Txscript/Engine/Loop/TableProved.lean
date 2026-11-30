import Txscript.Engine.Loop.Table
import Txscript.Engine.Arith.Binary
import Txscript.Engine.Arith.NumEqualVerify
import Txscript.Engine.Arith.Unary
import Txscript.Engine.Arith.Within
import Txscript.Engine.CodeSep
import Txscript.Engine.Compare
import Txscript.Engine.Cond
import Txscript.Engine.Hash
import Txscript.Engine.If
import Txscript.Engine.Numeric
import Txscript.Engine.Push.Cltv
import Txscript.Engine.Push.Csv
import Txscript.Engine.Push.Data
import Txscript.Engine.Push.Hashes
import Txscript.Engine.Rearrange.Inspect
import Txscript.Engine.Rearrange.PickRoll
import Txscript.Engine.Rearrange.Shuffle
import Txscript.Engine.Sig.Go.CheckSigAddRefines
import Txscript.Engine.Sig.Go.MultiSigRefines
import Txscript.Engine.Sig.Go.RefinesCheckSig
import Txscript.Engine.Sig.Go.RefinesCheckSigWitnessV0
import Txscript.Engine.Sig.Go.TapscriptRefines
import Txscript.Engine.StackOps
import Txscript.Engine.Trivial

/-!
  # The handler table from the proved handler theorems

  `handlerTable_of_proved` builds `HandlerTable I X S` from the
  `refines_opcode…` theorems of `Engine/`, `Engine/Arith/`,
  `Engine/Rearrange/`, `Engine/Push/` and `Engine/Sig/Go/`. Each field is
  the theorem of the same handler, applied to the hypotheses that theorem
  takes: the byte-equality contract, the cryptographic contracts, the
  lock-time threshold value and `LockTimeRep`, the signature dependencies
  (`SigDeps`, `TapSigDeps`), the sighash contracts, `HashEqualsSemantics`,
  and the extras' `SigRep`, `HashCacheRep` and `TapSigRep`.

  Four fields have no proved theorem and are taken as hypotheses:
  `OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY` in witness v0 scripts and
  with a taproot context. The legacy `OP_CHECKSIG(VERIFY)` fields use the
  `SigDeps` forms (`refines_opcodeCheckSig_legacy`), not the
  `…_legacyProved` forms.

  Checked claims:
  * `handlerTable_of_proved`: the statement above. With
    `refines_dispatchOpcode_table` and `refines_executeOpcode_table` it gives
    the dispatch and `executeOpcode` refinements from the proved handler
    theorems and the four multisig hypotheses.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (ScriptCryptoContracts)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [hash.Hash.TypeAssumptions]
variable [FuncUnfold chainhash.v2.DoubleHashH [] chainhash.v2.DoubleHashH.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
variable [FuncUnfold txscript.v2.WithAnnex [] txscript.v2.WithAnnex.impl]
variable [FuncUnfold txscript.v2.WithBaseTapscriptVersion []
  txscript.v2.WithBaseTapscriptVersion.impl]
variable [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
variable [FuncUnfold txscript.v2.calcTaprootSignatureHashRaw []
  txscript.v2.calcTaprootSignatureHashRaw.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.defaultTaprootSighashOptions []
  txscript.v2.defaultTaprootSighashOptions.impl]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.ECDSASignatureParses []
  txscript.v2.internal.scriptcrypto.ECDSASignatureParses.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.ECDSAVerify []
  txscript.v2.internal.scriptcrypto.ECDSAVerify.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.Hash160 []
  txscript.v2.internal.scriptcrypto.Hash160.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.Hash256 []
  txscript.v2.internal.scriptcrypto.Hash256.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.ScalarBelowOrder []
  txscript.v2.internal.scriptcrypto.ScalarBelowOrder.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.ScalarInRange []
  txscript.v2.internal.scriptcrypto.ScalarInRange.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.Sha1 []
  txscript.v2.internal.scriptcrypto.Sha1.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.Sha256 []
  txscript.v2.internal.scriptcrypto.Sha256.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.normalizeS []
  txscript.v2.internal.scriptcrypto.normalizeS.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.parseDERLax []
  txscript.v2.internal.scriptcrypto.parseDERLax.impl]
variable [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
variable [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
variable [FuncUnfold txscript.v2.isValidTaprootSigHash [] txscript.v2.isValidTaprootSigHash.impl]
variable [FuncUnfold txscript.v2.newBaseSigVerifier [] txscript.v2.newBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.opcode0NotEqual [] txscript.v2.opcode0NotEqual.impl]
variable [FuncUnfold txscript.v2.opcode1Add [] txscript.v2.opcode1Add.impl]
variable [FuncUnfold txscript.v2.opcode1Negate [] txscript.v2.opcode1Negate.impl]
variable [FuncUnfold txscript.v2.opcode1Sub [] txscript.v2.opcode1Sub.impl]
variable [FuncUnfold txscript.v2.opcode2Drop [] txscript.v2.opcode2Drop.impl]
variable [FuncUnfold txscript.v2.opcode2Dup [] txscript.v2.opcode2Dup.impl]
variable [FuncUnfold txscript.v2.opcode2Over [] txscript.v2.opcode2Over.impl]
variable [FuncUnfold txscript.v2.opcode2Rot [] txscript.v2.opcode2Rot.impl]
variable [FuncUnfold txscript.v2.opcode2Swap [] txscript.v2.opcode2Swap.impl]
variable [FuncUnfold txscript.v2.opcode3Dup [] txscript.v2.opcode3Dup.impl]
variable [FuncUnfold txscript.v2.opcodeAbs [] txscript.v2.opcodeAbs.impl]
variable [FuncUnfold txscript.v2.opcodeAdd [] txscript.v2.opcodeAdd.impl]
variable [FuncUnfold txscript.v2.opcodeBoolAnd [] txscript.v2.opcodeBoolAnd.impl]
variable [FuncUnfold txscript.v2.opcodeBoolOr [] txscript.v2.opcodeBoolOr.impl]
variable [FuncUnfold txscript.v2.opcodeCheckLockTimeVerify []
  txscript.v2.opcodeCheckLockTimeVerify.impl]
variable [FuncUnfold txscript.v2.opcodeCheckSequenceVerify []
  txscript.v2.opcodeCheckSequenceVerify.impl]
variable [FuncUnfold txscript.v2.opcodeCodeSeparator [] txscript.v2.opcodeCodeSeparator.impl]
variable [FuncUnfold txscript.v2.opcodeDepth [] txscript.v2.opcodeDepth.impl]
variable [FuncUnfold txscript.v2.opcodeDisabled [] txscript.v2.opcodeDisabled.impl]
variable [FuncUnfold txscript.v2.opcodeDrop [] txscript.v2.opcodeDrop.impl]
variable [FuncUnfold txscript.v2.opcodeDup [] txscript.v2.opcodeDup.impl]
variable [FuncUnfold txscript.v2.opcodeElse [] txscript.v2.opcodeElse.impl]
variable [FuncUnfold txscript.v2.opcodeEndif [] txscript.v2.opcodeEndif.impl]
variable [FuncUnfold txscript.v2.opcodeEqual [] txscript.v2.opcodeEqual.impl]
variable [FuncUnfold txscript.v2.opcodeEqualVerify [] txscript.v2.opcodeEqualVerify.impl]
variable [FuncUnfold txscript.v2.opcodeFalse [] txscript.v2.opcodeFalse.impl]
variable [FuncUnfold txscript.v2.opcodeFromAltStack [] txscript.v2.opcodeFromAltStack.impl]
variable [FuncUnfold txscript.v2.opcodeGreaterThan [] txscript.v2.opcodeGreaterThan.impl]
variable [FuncUnfold txscript.v2.opcodeGreaterThanOrEqual []
  txscript.v2.opcodeGreaterThanOrEqual.impl]
variable [FuncUnfold txscript.v2.opcodeHash160 [] txscript.v2.opcodeHash160.impl]
variable [FuncUnfold txscript.v2.opcodeHash256 [] txscript.v2.opcodeHash256.impl]
variable [FuncUnfold txscript.v2.opcodeIf [] txscript.v2.opcodeIf.impl]
variable [FuncUnfold txscript.v2.opcodeIfDup [] txscript.v2.opcodeIfDup.impl]
variable [FuncUnfold txscript.v2.opcodeInvalid [] txscript.v2.opcodeInvalid.impl]
variable [FuncUnfold txscript.v2.opcodeLessThan [] txscript.v2.opcodeLessThan.impl]
variable [FuncUnfold txscript.v2.opcodeLessThanOrEqual [] txscript.v2.opcodeLessThanOrEqual.impl]
variable [FuncUnfold txscript.v2.opcodeMax [] txscript.v2.opcodeMax.impl]
variable [FuncUnfold txscript.v2.opcodeMin [] txscript.v2.opcodeMin.impl]
variable [FuncUnfold txscript.v2.opcodeN [] txscript.v2.opcodeN.impl]
variable [FuncUnfold txscript.v2.opcodeNegate [] txscript.v2.opcodeNegate.impl]
variable [FuncUnfold txscript.v2.opcodeNip [] txscript.v2.opcodeNip.impl]
variable [FuncUnfold txscript.v2.opcodeNop [] txscript.v2.opcodeNop.impl]
variable [FuncUnfold txscript.v2.opcodeNot [] txscript.v2.opcodeNot.impl]
variable [FuncUnfold txscript.v2.opcodeNotIf [] txscript.v2.opcodeNotIf.impl]
variable [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl]
variable [FuncUnfold txscript.v2.opcodeNumEqualVerify [] txscript.v2.opcodeNumEqualVerify.impl]
variable [FuncUnfold txscript.v2.opcodeNumNotEqual [] txscript.v2.opcodeNumNotEqual.impl]
variable [FuncUnfold txscript.v2.opcodeOver [] txscript.v2.opcodeOver.impl]
variable [FuncUnfold txscript.v2.opcodePick [] txscript.v2.opcodePick.impl]
variable [FuncUnfold txscript.v2.opcodePushData [] txscript.v2.opcodePushData.impl]
variable [FuncUnfold txscript.v2.opcodeReserved [] txscript.v2.opcodeReserved.impl]
variable [FuncUnfold txscript.v2.opcodeReturn [] txscript.v2.opcodeReturn.impl]
variable [FuncUnfold txscript.v2.opcodeRipemd160 [] txscript.v2.opcodeRipemd160.impl]
variable [FuncUnfold txscript.v2.opcodeRoll [] txscript.v2.opcodeRoll.impl]
variable [FuncUnfold txscript.v2.opcodeRot [] txscript.v2.opcodeRot.impl]
variable [FuncUnfold txscript.v2.opcodeSha1 [] txscript.v2.opcodeSha1.impl]
variable [FuncUnfold txscript.v2.opcodeSha256 [] txscript.v2.opcodeSha256.impl]
variable [FuncUnfold txscript.v2.opcodeSize [] txscript.v2.opcodeSize.impl]
variable [FuncUnfold txscript.v2.opcodeSub [] txscript.v2.opcodeSub.impl]
variable [FuncUnfold txscript.v2.opcodeSwap [] txscript.v2.opcodeSwap.impl]
variable [FuncUnfold txscript.v2.opcodeToAltStack [] txscript.v2.opcodeToAltStack.impl]
variable [FuncUnfold txscript.v2.opcodeTuck [] txscript.v2.opcodeTuck.impl]
variable [FuncUnfold txscript.v2.opcodeVerify [] txscript.v2.opcodeVerify.impl]
variable [FuncUnfold txscript.v2.opcodeWithin [] txscript.v2.opcodeWithin.impl]
variable [FuncUnfold txscript.v2.parseBaseSigAndPubkey [] txscript.v2.parseBaseSigAndPubkey.impl]
variable [FuncUnfold txscript.v2.parseBaseSigVerifier [] txscript.v2.parseBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.popIfBool [] txscript.v2.popIfBool.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.verifyLockTime [] txscript.v2.verifyLockTime.impl]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold wire.v2.WriteOutPoint [] wire.v2.WriteOutPoint.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [chainhash.v2.Hash.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.internal.scriptcrypto.laxSignature.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.parsedSigInfo.TypeAssumptions]
variable [txscript.v2.scriptNum.TypeAssumptions]
variable [txscript.v2.sigCheck.TypeAssumptions]
variable [txscript.v2.sigCheckKind.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.sigVerifier.TypeAssumptions]
variable [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions]
variable [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
variable [FuncUnfold txscript.v2.opcodeCheckSigVerify [] txscript.v2.opcodeCheckSigVerify.impl]
variable [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
variable [FuncUnfold txscript.v2.opcodeCheckMultiSigVerify []
  txscript.v2.opcodeCheckMultiSigVerify.impl]
variable [FuncUnfold txscript.v2.opcodeCheckSigAdd [] txscript.v2.opcodeCheckSigAdd.impl]
variable [FuncUnfold txscript.v2.newBaseSegwitSigVerifier []
  txscript.v2.newBaseSegwitSigVerifier.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold chainhash.v2.HashB [] chainhash.v2.HashB.impl]
variable [FuncUnfold txscript.v2.parseTaprootSigAndPubKey []
  txscript.v2.parseTaprootSigAndPubKey.impl]
variable [FuncUnfold txscript.v2.newTaprootSigVerifier [] txscript.v2.newTaprootSigVerifier.impl]
variable [FuncUnfold txscript.v2.newBaseTapscriptSigVerifier []
  txscript.v2.newBaseTapscriptSigVerifier.impl]
variable [FuncUnfold txscript.v2.removeSignature [] txscript.v2.removeSignature.impl]
variable [FuncUnfold txscript.v2.findAndDelete [] txscript.v2.findAndDelete.impl]
variable [FuncUnfold txscript.v2.scriptOpEnd [] txscript.v2.scriptOpEnd.impl]
variable [FuncUnfold txscript.v2.pushEncoding [] txscript.v2.pushEncoding.impl]
variable [FuncUnfold txscript.v2.calcSignatureHash [] txscript.v2.calcSignatureHash.impl]
variable [FuncUnfold txscript.v2.shallowCopyTx [] txscript.v2.shallowCopyTx.impl]
variable [FuncUnfold txscript.v2.removeOpcodeRaw [] txscript.v2.removeOpcodeRaw.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [FuncUnfold txscript.v2.calcWitnessSignatureHashRaw []
  txscript.v2.calcWitnessSignatureHashRaw.impl]
variable [FuncUnfold txscript.v2.newTxSigHashes [] txscript.v2.newTxSigHashes.impl]
variable [FuncUnfold txscript.v2.IsPayToTaproot [] txscript.v2.IsPayToTaproot.impl]
variable [FuncUnfold txscript.v2.calcHashPrevOuts [] txscript.v2.calcHashPrevOuts.impl]
variable [FuncUnfold txscript.v2.calcHashSequence [] txscript.v2.calcHashSequence.impl]
variable [FuncUnfold txscript.v2.calcHashOutputs [] txscript.v2.calcHashOutputs.impl]
variable [FuncUnfold txscript.v2.calcHashInputAmounts [] txscript.v2.calcHashInputAmounts.impl]
variable [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
variable [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- **The table from the proved theorems.** Given the hypotheses of the
handler theorems, and refinements of the multisig handlers in witness v0
scripts and with a taproot context, every field of the handler table
holds. -/
theorem handlerTable_of_proved
    (beq : BytesEqualContract (GF := GF)) (C : ScriptCryptoContracts GF)
    (hthreshold : txscript.v2.LockTimeThreshold = #(mkRat 500000000 1)) (L : LockTimeRep X)
    (heq : TxscriptSighash.HashEqualsSemantics) (D : Sig.SigDeps GF) (T : Sig.TapSigDeps GF D)
    (K : TxscriptSighash.SighashContracts GF) (S : SigRep X) (H : Sig.HashCacheRep S)
    (R : TapSigRep S)
    (msW : Sig.SigHandlerRefines I X (Sig.WitnessV0SigCover I S) (Sig.MultiSigPre I S)
      txscript.v2.opcodeCheckMultiSig (· = W8 0xae))
    (msT : HandlerRefines I X (fun F _ => F.mode.taprootCtx ≠ null)
      txscript.v2.opcodeCheckMultiSig (· = W8 0xae))
    (msvW : Sig.SigHandlerRefines I X (Sig.WitnessV0SigCover I S) (Sig.MultiSigPre I S)
      txscript.v2.opcodeCheckMultiSigVerify (· = W8 0xaf))
    (msvT : HandlerRefines I X (fun F _ => F.mode.taprootCtx ≠ null)
      txscript.v2.opcodeCheckMultiSigVerify (· = W8 0xaf)) :
    HandlerTable I X S where
  opFalse := refines_opcodeFalse I X
  pushData := refines_opcodePushData I X
  oneNegate := refines_opcode1Negate I X
  reserved := refines_opcodeReserved I X
  smallInt := refines_opcodeN I X
  nop := refines_opcodeNop I X
  opIf := refines_opcodeIf I X
  notIf := refines_opcodeNotIf I X
  opElse := refines_opcodeElse I X
  endIf := refines_opcodeEndif I X
  verify := refines_opcodeVerify I X
  opReturn := refines_opcodeReturn I X
  toAltStack := refines_opcodeToAltStack I X
  fromAltStack := refines_opcodeFromAltStack I X
  twoDrop := refines_opcode2Drop I X
  twoDup := refines_opcode2Dup I X
  threeDup := refines_opcode3Dup I X
  twoOver := refines_opcode2Over I X
  twoRot := refines_opcode2Rot I X
  twoSwap := refines_opcode2Swap I X
  ifDup := refines_opcodeIfDup I X
  depth := refines_opcodeDepth I X
  drop := refines_opcodeDrop I X
  dup := refines_opcodeDup I X
  nip := refines_opcodeNip I X
  over := refines_opcodeOver I X
  pick := refines_opcodePick I X
  roll := refines_opcodeRoll I X
  rot := refines_opcodeRot I X
  swap := refines_opcodeSwap I X
  tuck := refines_opcodeTuck I X
  disabled := refines_opcodeDisabled I X
  size := refines_opcodeSize I X
  equal := refines_opcodeEqual beq I X
  equalVerify := refines_opcodeEqualVerify beq I X
  oneAdd := refines_opcode1Add I X
  oneSub := refines_opcode1Sub I X
  negate := refines_opcodeNegate I X
  abs := refines_opcodeAbs I X
  opNot := refines_opcodeNot I X
  zeroNotEqual := refines_opcode0NotEqual I X
  add := refines_opcodeAdd I X
  sub := refines_opcodeSub I X
  boolAnd := refines_opcodeBoolAnd I X
  boolOr := refines_opcodeBoolOr I X
  numEqual := refines_opcodeNumEqual I X
  numEqualVerify := refines_opcodeNumEqualVerify I X
  numNotEqual := refines_opcodeNumNotEqual I X
  lessThan := refines_opcodeLessThan I X
  greaterThan := refines_opcodeGreaterThan I X
  lessThanOrEqual := refines_opcodeLessThanOrEqual I X
  greaterThanOrEqual := refines_opcodeGreaterThanOrEqual I X
  min := refines_opcodeMin I X
  max := refines_opcodeMax I X
  within := refines_opcodeWithin I X
  ripemd160 := refines_opcodeRipemd160 C I X
  sha1 := refines_opcodeSha1 C I X
  sha256 := refines_opcodeSha256 C I X
  hash160 := refines_opcodeHash160 C I X
  hash256 := refines_opcodeHash256 C I X
  codeSeparator := refines_opcodeCodeSeparator I X
  checkSigLegacy := Sig.refines_opcodeCheckSig_legacy I D C S
  checkSigWitnessV0 := Sig.refines_opcodeCheckSig_witnessV0 I heq D C K S H
  checkSigTapscript := Sig.refines_opcodeCheckSig_tapscript I D T C K S R
  checkSigVerifyLegacy := Sig.refines_opcodeCheckSigVerify_legacy I D C S
  checkSigVerifyWitnessV0 := Sig.refines_opcodeCheckSigVerify_witnessV0 I heq D C K S H
  checkSigVerifyTapscript := Sig.refines_opcodeCheckSigVerify_tapscript I D T C K S R
  checkMultiSigLegacy := Sig.refines_opcodeCheckMultiSig_legacy I D C S
  checkMultiSigWitnessV0 := msW
  checkMultiSigTapscript := msT
  checkMultiSigVerifyLegacy := Sig.refines_opcodeCheckMultiSigVerify_legacy I D C S
  checkMultiSigVerifyWitnessV0 := msvW
  checkMultiSigVerifyTapscript := msvT
  checkLockTimeVerify := refines_opcodeCheckLockTimeVerify hthreshold I X L
  checkSequenceVerify := refines_opcodeCheckSequenceVerify I X L
  checkSigAddTapscript := Sig.refines_opcodeCheckSigAdd I D T C K S R
  checkSigAddNoTaproot := Sig.refines_opcodeCheckSigAdd_noTaproot I
  invalid := refines_opcodeInvalid I X

end

end TxscriptEngine
end Perennial
