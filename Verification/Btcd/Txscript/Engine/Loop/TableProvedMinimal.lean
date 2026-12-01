import Txscript.Engine.Loop.TableMinimal
import Txscript.Engine.Loop.TableProved
import Txscript.Engine.NumericMinimal
import Txscript.Engine.Arith.UnaryMinimal
import Txscript.Engine.Arith.BinaryMinimal
import Txscript.Engine.Arith.NumEqualVerifyMinimal
import Txscript.Engine.Arith.WithinMinimal
import Txscript.Engine.Rearrange.PickRollMinimal
import Txscript.Engine.Push.CltvMinimal
import Txscript.Engine.Push.CsvMinimal
import Txscript.Engine.NopMinimal
import Txscript.Engine.Sig.Go.MultiSigRefinesMinimal
import Txscript.Engine.Sig.Go.MultiSigWitnessV0RefinesMinimal
import Txscript.Engine.Sig.Go.CheckSigAddRefinesMinimal

/-!
  # The minimal-data-free table from the proved handler theorems

  `handlerTableMinimal_of_proved` builds `HandlerTableMinimal I X S`
  (`TableMinimal.lean`) from the `…_strict` and `…_minimal` handler
  theorems: the numeric handlers and `OP_PICK`/`OP_ROLL` with no cover, the
  lock-time handlers under the discourage-NOPs cover only, and the legacy and
  witness v0 multisig handlers, `OP_CHECKSIGADD` in tapscript and the exact
  `OP_CHECKSIG(VERIFY)` theorems in the three script modes under
  `PolicyOffMinimal`. The hypotheses are those of the theorems used: the
  `LockTimeRep`, the
  signature dependencies, the cryptographic and sighash contracts, and the
  extras' `SigRep`, `HashCacheRep` and `TapSigRep`.

  Checked claims:
  * `handlerTableMinimal_of_proved`: the statement above. With
    `handlerTable_of_proved`, `refines_dispatchOpcode_tableMinimal` and
    `refines_executeOpcode_tableMinimal` it gives the accept-only dispatch
    and `executeOpcode` statements from the proved handler theorems.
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
variable [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
variable [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
variable [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- **The minimal-data-free table from the proved theorems.** Given the
hypotheses of the handler theorems, every field of `HandlerTableMinimal`
holds. -/
theorem handlerTableMinimal_of_proved (C : ScriptCryptoContracts GF)
    (L : LockTimeRep X)
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (D : Sig.SigDeps GF) (T : Sig.TapSigDeps GF D)
    (K : TxscriptSighash.SighashContracts GF) (S : SigRep X) (H : Sig.HashCacheRep S)
    (R : TapSigRep S) :
    HandlerTableMinimal I X S where
  nop := refines_opcodeNop_strict I X
  opIf := refines_opcodeIf_strict I X
  notIf := refines_opcodeNotIf_strict I X
  pick := refines_opcodePick_strict I X
  roll := refines_opcodeRoll_strict I X
  oneAdd := refines_opcode1Add_strict I X
  oneSub := refines_opcode1Sub_strict I X
  negate := refines_opcodeNegate_strict I X
  abs := refines_opcodeAbs_strict I X
  opNot := refines_opcodeNot_strict I X
  zeroNotEqual := refines_opcode0NotEqual_strict I X
  add := refines_opcodeAdd_strict I X
  sub := refines_opcodeSub_strict I X
  boolAnd := refines_opcodeBoolAnd_strict I X
  boolOr := refines_opcodeBoolOr_strict I X
  numEqual := refines_opcodeNumEqual_strict I X
  numEqualVerify := refines_opcodeNumEqualVerify_strict I X
  numNotEqual := refines_opcodeNumNotEqual_strict I X
  lessThan := refines_opcodeLessThan_strict I X
  greaterThan := refines_opcodeGreaterThan_strict I X
  lessThanOrEqual := refines_opcodeLessThanOrEqual_strict I X
  greaterThanOrEqual := refines_opcodeGreaterThanOrEqual_strict I X
  min := refines_opcodeMin_strict I X
  max := refines_opcodeMax_strict I X
  within := refines_opcodeWithin_strict I X
  checkSigLegacy := Sig.refines_opcodeCheckSig_legacy_minimal I D C S
  checkSigWitnessV0 := Sig.refines_opcodeCheckSig_witnessV0_minimal I D C K S H
  checkSigTapscript := Sig.refines_opcodeCheckSig_tapscript_minimal I D T C K S H R
  checkSigVerifyLegacy := Sig.refines_opcodeCheckSigVerify_legacy_minimal I D C S
  checkSigVerifyWitnessV0 := Sig.refines_opcodeCheckSigVerify_witnessV0_minimal I D C K S H
  checkSigVerifyTapscript := Sig.refines_opcodeCheckSigVerify_tapscript_minimal I D T C K S H R
  checkMultiSigLegacy := Sig.refines_opcodeCheckMultiSig_legacy_minimal I D C S
  checkMultiSigWitnessV0 := Sig.refines_opcodeCheckMultiSig_witnessV0_minimal I D C K S H
  checkMultiSigVerifyLegacy := Sig.refines_opcodeCheckMultiSigVerify_legacy_minimal I D C S
  checkMultiSigVerifyWitnessV0 :=
    Sig.refines_opcodeCheckMultiSigVerify_witnessV0_minimal I D C K S H
  checkSigAddTapscript := Sig.refines_opcodeCheckSigAdd_minimal I D T C K S H R
  checkLockTimeVerify := refines_opcodeCheckLockTimeVerify_strict I X L
  checkSequenceVerify := refines_opcodeCheckSequenceVerify_strict I X L

end

end TxscriptEngine
end Perennial
