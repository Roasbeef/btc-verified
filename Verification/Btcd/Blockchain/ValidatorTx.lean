import Blockchain.ValidateInput
import Blockchain.Validator
import Blockchain.Activation

/-!
  # The goroutine validator over a transaction's work items

  `wpValidateItemsConcurrent` instantiates `wpTxValidatorValidate` with
  `wpValidateInput`: for the work items of a transaction (`ItemRep`, as
  `txValidateItems` builds them, `wpTxValidateItems`) and a validator whose
  view, flags and signature cache are those of the per-input check,
  `v.Validate(items)` returns `nil` exactly when `scriptCheck` accepts every
  input of `idxs`. With `idxs = itemIndices tx` this is the result of the
  sequential `validateTxInputs` (`wpValidateTxInputs`).

  `wpValidateTxInputs_block` and `wpValidateItemsConcurrent_block` state the
  sequential and the goroutine check under the flag word `blockScriptFlags`
  returns for a block (`blockFlagWord` of its activation tests), with both
  flag conditions discharged: the policy bits by `policyOff_blockFlagWord`
  and the witness bit only with the P2SH bit by
  `Activation.witness_bip16_blockFlagWord_of_chain`, from the header rule
  and the two segwit facts of `Activation.lean`.

  Checked claims:
  * `wpValidateItemsConcurrent`: the statement above.
  * `wpValidateTxInputs_block`, `wpValidateItemsConcurrent_block`: the
    block-level forms.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptEngine TxscriptEngine.Exec

namespace BlockchainCheck

section
variable [GooseExts]
variable [GooseSemantics]
variable [GooseInterp]
variable [GoGlobalContext]

variable {GF : BundledGFunctors}
variable [hG : HeapGS HasLC.hasLC GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions]
variable [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions]
variable [io.Writer.TypeAssumptions]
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
variable [FuncUnfold txscript.v2.fetchPrevOuts [] txscript.v2.fetchPrevOuts.impl]
variable [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
variable [FuncUnfold txscript.v2.fetchInputPrevOut [] txscript.v2.fetchInputPrevOut.impl]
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
variable [txscript.v2.PrevOutputFetcher.TypeAssumptions]
variable [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [FuncUnfold txscript.v2.NewEngine [] txscript.v2.NewEngine.impl]
variable [FuncUnfold txscript.v2.IsPushOnlyScript [] txscript.v2.IsPushOnlyScript.impl]
variable [FuncUnfold txscript.v2.checkScriptParses [] txscript.v2.checkScriptParses.impl]
variable [txscript.v2.ScriptBuilder.TypeAssumptions]
variable [txscript.v2.ScriptBuilderOpt.TypeAssumptions]
variable [FuncUnfold txscript.v2.canonicalDataPushScript []
  txscript.v2.canonicalDataPushScript.impl]
variable [FuncUnfold txscript.v2.finalOpcodeData [] txscript.v2.finalOpcodeData.impl]
variable [FuncUnfold txscript.v2.IsWitnessProgram [] txscript.v2.IsWitnessProgram.impl]
variable [FuncUnfold txscript.v2.ExtractWitnessProgramInfo []
  txscript.v2.ExtractWitnessProgramInfo.impl]
variable [txscript.v2.StepInfo.TypeAssumptions]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]
variable [FuncUnfold txscript.v2.setStack [] txscript.v2.setStack.impl]
variable [FuncUnfold bytes.Equal [] bytes.Equal.impl]
variable [FuncUnfold txscript.v2.getStack [] txscript.v2.getStack.impl]
variable [FuncUnfold wire.v2.VarIntSerializeSize []
  wire.v2.VarIntSerializeSize.impl]
variable [FuncUnfold txscript.v2.isScriptHashScript [] txscript.v2.isScriptHashScript.impl]
variable [FuncUnfold txscript.v2.extractScriptHash [] txscript.v2.extractScriptHash.impl]
variable [FuncUnfold txscript.v2.isWitnessProgramScript [] txscript.v2.isWitnessProgramScript.impl]
variable [FuncUnfold txscript.v2.extractWitnessProgramInfo []
  txscript.v2.extractWitnessProgramInfo.impl]
variable [FuncUnfold txscript.v2.IsSmallInt [] txscript.v2.IsSmallInt.impl]
variable [FuncUnfold txscript.v2.AsSmallInt [] txscript.v2.AsSmallInt.impl]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [txscript.v2.controlBlockFields.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifyTaprootKeySpend [] txscript.v2.verifyTaprootKeySpend.impl]
variable [FuncUnfold txscript.v2.ScriptHasOpSuccess [] txscript.v2.ScriptHasOpSuccess.impl]
variable [FuncUnfold txscript.v2.newTaprootExecutionCtx [] txscript.v2.newTaprootExecutionCtx.impl]
variable [FuncUnfold txscript.v2.parseControlBlockFields []
  txscript.v2.parseControlBlockFields.impl]
variable [FuncUnfold txscript.v2.verifyTaprootLeafCommitmentFields []
  txscript.v2.verifyTaprootLeafCommitmentFields.impl]
variable [FuncUnfold txscript.v2.tapscriptRootHash [] txscript.v2.tapscriptRootHash.impl]
variable [FuncUnfold txscript.v2.tapLeafHash [] txscript.v2.tapLeafHash.impl]
variable [FuncUnfold txscript.v2.tapBranchHash [] txscript.v2.tapBranchHash.impl]
variable [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
variable [FuncUnfold txscript.v2.IsPayToAnchorWitnessProgram []
  txscript.v2.IsPayToAnchorWitnessProgram.impl]
variable [FuncUnfold txscript.v2.isAnnexedWitness [] txscript.v2.isAnnexedWitness.impl]
variable [FuncUnfold txscript.v2.extractAnnex [] txscript.v2.extractAnnex.impl]
variable [FuncUnfold txscript.v2.payToPubKeyHashScript [] txscript.v2.payToPubKeyHashScript.impl]

variable [errors.errorString.TypeAssumptions]
variable [FuncUnfold errors.asAssign [] errors.asAssign.impl]
variable [FuncUnfold errors.asWalk [] errors.asWalk.impl]
variable [FuncUnfold errors.As [] errors.As.impl]
variable [FuncUnfold txscript.v2.checkSignature [] txscript.v2.checkSignature.impl]
variable [FuncUnfold bytes.growSlice [] bytes.growSlice.impl]
variable [FuncUnfold bytes.Compare [] bytes.Compare.impl]
variable [FuncUnfold txscript.v2.isWitnessPubKeyHashScript []
  txscript.v2.isWitnessPubKeyHashScript.impl]
variable [FuncUnfold txscript.v2.extractWitnessPubKeyHash []
  txscript.v2.extractWitnessPubKeyHash.impl]
variable [FuncUnfold txscript.v2.isWitnessTaprootScript []
  txscript.v2.isWitnessTaprootScript.impl]
variable [FuncUnfold txscript.v2.extractWitnessV1KeyBytes []
  txscript.v2.extractWitnessV1KeyBytes.impl]
variable [FuncUnfold wire.v2.WriteVarIntBuf [] wire.v2.WriteVarIntBuf.impl]
variable [FuncUnfold wire.v2.WriteVarBytesBuf [] wire.v2.WriteVarBytesBuf.impl]
variable [FuncUnfold wire.v2.writeOutPointBuf [] wire.v2.writeOutPointBuf.impl]
variable [FuncUnfold wire.v2.WriteTxOutBuf [] wire.v2.WriteTxOutBuf.impl]
variable [FuncUnfold encoding.binary.Write [] encoding.binary.Write.impl]
variable [FuncUnfold encoding.binary.intDataSize [] encoding.binary.intDataSize.impl]
variable [FuncUnfold encoding.binary.encodeFast [] encoding.binary.encodeFast.impl]
variable [FuncUnfold wire.v2.writeTxInBuf [] wire.v2.writeTxInBuf.impl]
variable [wire.v2.MessageEncoding.TypeAssumptions]
variable [blockchain.txValidateItem.TypeAssumptions] [blockchain.UtxoViewpointFacts]
variable [blockchain.txoFlags.TypeAssumptions] [blockchain.UtxoEntry.TypeAssumptions]
variable [btcutil.v2.Tx.TypeAssumptions]
variable [blockchain.ErrorCode.TypeAssumptions] [blockchain.RuleError.TypeAssumptions]
variable [FuncUnfold blockchain.validateInput [] blockchain.validateInput.impl]

/-- The verdict of the item at position `k`: `scriptCheck` accepts its input. -/
def itemVerdict (idxs : List Nat) (flags : w32) (coins : List _root_.BtcLean.Coin)
    (tx : _root_.BtcLean.Tx) (k : Nat) : Prop :=
  ∀ j, idxs[k]? = some j → _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins j tx = true

/-- The persistent facts the per-input check reads: the items, the
transaction, the view and the sighash cache. -/
noncomputable def itemCtx [OutPointKeyContract] (its : List Loc) (idxs : List Nat) (m sh vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx)
    (coins : List _root_.BtcLean.Coin) : IProp GF :=
  iprop(([∗list] x ∈ its.zip idxs, ItemRep x.1 m sh (W64 (x.2 : Int))) ∗
    TxscriptSighash.ownMsgTx m tx ∗ ownUtxoView vp view ∗
    Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output))

instance itemCtx_persistent [OutPointKeyContract] (its : List Loc) (idxs : List Nat)
    (m sh vp : Loc) (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (tx : _root_.BtcLean.Tx) (coins : List _root_.BtcLean.Coin) :
    Persistent (itemCtx (GF := GF) its idxs m sh vp view tx coins) := by
  unfold itemCtx; infer_instance

-- The statement's instance context is large; elaborating the proof needs more.
set_option maxHeartbeats 1000000 in
variable [blockchain.txValidator.TypeAssumptions] in
/-- **The goroutine validator over a transaction's items** (module header). -/
theorem wpValidateItemsConcurrent [OutPointKeyContract] (H : ExecHyps GF) (B : ErrorBuilders GF)
    (NC : NumCPUSpec GF) (v : Loc) (tvl : blockchain.txValidator)
    (items : GoSlice) (its : List Loc) (idxs : List Nat) (m vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (coins : List _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx) (flags : w32)
    (sigCache sh : Loc) (γv γq γr : ChanNames)
    (hvp : tvl.utxoView' = vp) (hfl : tvl.flags' = flags) (hsc : tvl.sigCache' = sigCache)
    (hlen : its.length = idxs.length)
    (hidx : ∀ i ∈ idxs, i < 2 ^ 63 ∧ ∀ inp, tx.body.inputs.val[i]? = some inp →
      inp.prevout.vout ≠ 0xffffffff)
    (hcoins : CoinsOfView view tx coins)
    (hsiglen : ∀ inp ∈ tx.body.inputs.val, inp.scriptSig.code.val.length < 2 ^ 31)
    (hpol : PolicyOff flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hsize : ∀ i, Setup.goWitnessSize (tx.inputWitness i) + 50 < 2 ^ 30) :
    {{ (v ↦□ tvl ∗ items ↦*□ its ∗
        ([∗list] x ∈ its.zip idxs, ItemRep x.1 m sh (W64 (x.2 : Int))) ∗
        TxscriptSighash.ownMsgTx m tx ∗ ownUtxoView vp view ∗
        Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) ∗
        isChan tvl.validateChan' γv Loc ∗ ownChan γv Loc .Idle ∗
        isChan tvl.quitChan' γq Unit ∗ ownChan γq Unit .Idle ∗
        isChan tvl.resultChan' γr GoInterface ∗ ownChan γr GoInterface .Idle : IProp GF) }}
      (App (Val (v @!! go.GoType.PointerType blockchain.txValidator.ty @!! go!"Validate"))
        (Val #items))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔ ∀ i ∈ idxs,
        _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins i tx = true⌝ }} := by
  subst hvp hfl hsc
  have hval : ∀ (k : Nat) (p : Loc), its[k]? = some p →
      {{ itemCtx (GF := GF) its idxs m sh tvl.utxoView' view tx coins }}
        (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #p))
          (Val #tvl.utxoView')) (Val #tvl.flags')) (Val #tvl.sigCache'))
        {{ (e : GoInterface), RET #e;
          ⌜e = interface.nil ↔ itemVerdict idxs tvl.flags' coins tx k⌝ }} := by
    intro k p hk
    iintro %Φ' #Hctx HΦ'
    unfold itemCtx
    icases Hctx with ⟨#Hreps', #Htx', #Hvw', #Hhc'⟩
    have hkl : k < idxs.length := by
      have := (List.getElem?_eq_some_iff.1 hk).1; omega
    obtain ⟨j, hj⟩ : ∃ j, idxs[k]? = some j := ⟨_, List.getElem?_eq_getElem hkl⟩
    ihave #Hrep := BigSepL.bigSepL_lookup
      (Φ := fun _ x => (ItemRep (GF := GF) x.1 m sh (W64 (x.2 : Int))))
      (i := k) (x := (p, j)) (by simp [List.getElem?_zip_eq_some, hk, hj]) $$ Hreps'
    have hjmem : j ∈ idxs := List.mem_of_getElem? hj
    obtain ⟨hj63, hjskip⟩ := hidx j hjmem
    have hjn := sint_W64_toNat hj63
    iapply (wpValidateInput H B p m tvl.utxoView' view coins tx (W64 (j : Int)) tvl.flags'
      tvl.sigCache' sh hcoins (by rw [hjn]; exact hjskip)
      (fun inp h => hsiglen inp (List.mem_of_getElem? h)) hpol hwb (hsize _)) $$ [] [HΦ']
    · iframe #
    inext
    iintro %e %he
    iapply HΦ'
    ipureintro
    rw [hjn] at he
    rw [he]
    unfold itemVerdict
    constructor
    · intro h j' hj'
      rw [hj] at hj'; cases hj'; exact h
    · intro h; exact h j hj
  iintro %Φ ⟨#Hv, #Hits, #Hreps, #Htx, #Hvw, #Hhc, #Hcv, Hov, #Hcq, Hoq, #Hcr, Hor⟩ HΦ
  ihave #Hctx : itemCtx (GF := GF) its idxs m sh tvl.utxoView' view tx coins $$ []
  · unfold itemCtx
    iframe #
  wp_apply (wpTxValidatorValidate NC v tvl items its (itemVerdict idxs tvl.flags' coins tx)
    (itemCtx (GF := GF) its idxs m sh tvl.utxoView' view tx coins) γv γq γr hval)
    $$ [Hov Hoq Hor] as %e %he
  · iframe
    iframe #
  iapply HΦ
  ipureintro
  rw [he]
  unfold itemVerdict
  constructor
  · intro hall i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact hall k (by omega) _ (List.getElem?_eq_getElem hk)
  · intro hall k hk j hj
    exact hall j (List.mem_of_getElem? hj)



variable [FuncUnfold blockchain.txValidateItems [] blockchain.txValidateItems.impl]
  [FuncUnfold blockchain.validateItems [] blockchain.validateItems.impl]
  [FuncUnfold blockchain.validateTxInputs [] blockchain.validateTxInputs.impl] in
/-- **The per-transaction check under a block's flag word** (module header):
`wpValidateTxInputs` with the flag word `blockScriptFlags` returns for a block
with timestamp `time` after the parent at height `p`, the flag conditions
discharged: the policy bits by `policyOff_blockFlagWord`, the witness bit
only with P2SH by `Activation.witness_bip16_blockFlagWord_of_chain`. -/
theorem wpValidateTxInputs_block [OutPointKeyContract] (H : ExecHyps GF) (B : ErrorBuilders GF)
    (t m vp : Loc) (tv : btcutil.v2.Tx)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (coins : List _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx)
    (ts : List Int) (p : Nat) (time s : Int)
    (derSig cltv csv segwit taproot forced : Bool) (startedAt : Nat → Prop)
    (sigCache sh : Loc)
    (hp : p < ts.length)
    (hhdr : ∀ j (hj : j + 1 < ts.length), j < p → Activation.mtp ts j < ts[j + 1])
    (ht : Activation.mtp ts p < time)
    (hstate : Activation.SegwitStateFact segwit forced startedAt p)
    (hparams : Activation.SegwitParams ts forced startedAt s)
    (htv : tv.msgTx' = m)
    (hcoins : CoinsOfView view tx coins)
    (hsiglen : ∀ inp ∈ tx.body.inputs.val, inp.scriptSig.code.val.length < 2 ^ 31)
    (hsize : ∀ i, Setup.goWitnessSize (tx.inputWitness i) + 50 < 2 ^ 30) :
    {{ (t ↦□ tv ∗ TxscriptSighash.ownMsgTx m tx ∗ ownUtxoView vp view ∗
        Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) : IProp GF) }}
      (App (App (App (App (App (Val #(functions blockchain.validateTxInputs [])) (Val #t))
        (Val #sh)) (Val #vp))
        (Val #(blockFlagWord (decide (Activation.bip16Activation ≤ time)) derSig cltv csv segwit
          taproot))) (Val #sigCache))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔ ∀ i ∈ itemIndices tx,
        _root_.BtcLean.Script.scriptCheck
          (flagsOf (blockFlagWord (decide (Activation.bip16Activation ≤ time)) derSig cltv csv
            segwit taproot)) coins i tx = true⌝ }} :=
  wpValidateTxInputs H B t m vp tv view coins tx _ sigCache sh htv hcoins hsiglen
    (policyOff_blockFlagWord _ _ _ _ _ _)
    (Activation.witness_bip16_blockFlagWord_of_chain ts p time s derSig cltv csv segwit taproot
      forced startedAt hp hhdr ht hstate hparams) hsize

variable [blockchain.txValidator.TypeAssumptions] in
/-- `wpValidateItemsConcurrent` under the flag word `blockScriptFlags` returns
for a block with timestamp `time` after the parent at height `p`, with the
flag conditions discharged as in `wpValidateTxInputs_block`. -/
theorem wpValidateItemsConcurrent_block [OutPointKeyContract] (H : ExecHyps GF)
    (B : ErrorBuilders GF) (NC : NumCPUSpec GF) (v : Loc) (tvl : blockchain.txValidator)
    (items : GoSlice) (its : List Loc) (idxs : List Nat) (m vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (coins : List _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx)
    (ts : List Int) (p : Nat) (time s : Int)
    (derSig cltv csv segwit taproot forced : Bool) (startedAt : Nat → Prop)
    (sigCache sh : Loc) (γv γq γr : ChanNames)
    (hp : p < ts.length)
    (hhdr : ∀ j (hj : j + 1 < ts.length), j < p → Activation.mtp ts j < ts[j + 1])
    (ht : Activation.mtp ts p < time)
    (hstate : Activation.SegwitStateFact segwit forced startedAt p)
    (hparams : Activation.SegwitParams ts forced startedAt s)
    (hvp : tvl.utxoView' = vp)
    (hfl : tvl.flags' = blockFlagWord (decide (Activation.bip16Activation ≤ time)) derSig cltv
      csv segwit taproot)
    (hsc : tvl.sigCache' = sigCache)
    (hlen : its.length = idxs.length)
    (hidx : ∀ i ∈ idxs, i < 2 ^ 63 ∧ ∀ inp, tx.body.inputs.val[i]? = some inp →
      inp.prevout.vout ≠ 0xffffffff)
    (hcoins : CoinsOfView view tx coins)
    (hsiglen : ∀ inp ∈ tx.body.inputs.val, inp.scriptSig.code.val.length < 2 ^ 31)
    (hsize : ∀ i, Setup.goWitnessSize (tx.inputWitness i) + 50 < 2 ^ 30) :
    {{ (v ↦□ tvl ∗ items ↦*□ its ∗
        ([∗list] x ∈ its.zip idxs, ItemRep x.1 m sh (W64 (x.2 : Int))) ∗
        TxscriptSighash.ownMsgTx m tx ∗ ownUtxoView vp view ∗
        Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) ∗
        isChan tvl.validateChan' γv Loc ∗ ownChan γv Loc .Idle ∗
        isChan tvl.quitChan' γq Unit ∗ ownChan γq Unit .Idle ∗
        isChan tvl.resultChan' γr GoInterface ∗ ownChan γr GoInterface .Idle : IProp GF) }}
      (App (Val (v @!! go.GoType.PointerType blockchain.txValidator.ty @!! go!"Validate"))
        (Val #items))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔ ∀ i ∈ idxs,
        _root_.BtcLean.Script.scriptCheck
          (flagsOf (blockFlagWord (decide (Activation.bip16Activation ≤ time)) derSig cltv csv
            segwit taproot)) coins i tx = true⌝ }} :=
  wpValidateItemsConcurrent H B NC v tvl items its idxs m vp view coins tx _ sigCache sh
    γv γq γr hvp hfl hsc hlen hidx hcoins hsiglen (policyOff_blockFlagWord _ _ _ _ _ _)
    (Activation.witness_bip16_blockFlagWord_of_chain ts p time s derSig cltv csv segwit taproot
      forced startedAt hp hhdr ht hstate hparams) hsize

end

end BlockchainCheck
end Perennial
