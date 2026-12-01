import Blockchain.View
import Txscript.Engine.Loop.ExecWitnessTop

/-!
  # The node's per-input script check against `scriptCheck`

  The fork's block and transaction validators check each input with
  `validateInput(txVI, utxoView, flags, sigCache)` (`blockchain/scriptval.go`
  at fork commit `8971798`): it looks up the coin the item's input spends in
  the utxo view, creates a script engine with the coin's script and amount,
  the item's transaction, index and sighash cache, and the view as the
  previous-output fetcher, and executes it.

  ```go
  utxo := utxoView.LookupEntry(txVI.txIn.PreviousOutPoint)
  if utxo == nil { return missingInputError(txVI) }
  pkScript := utxo.PkScript()
  inputAmount := utxo.Amount()
  vm, err := txscript.NewEngine(pkScript, txVI.tx.MsgTx(), txVI.txInIndex, flags,
      sigCache, txVI.sigHashes, inputAmount, utxoView)
  if err != nil { return inputScriptError(ErrScriptMalformed, "parse", ...) }
  if err := vm.Execute(); err != nil {
      return inputScriptError(ErrScriptValidation, "validate", ...)
  }
  return nil
  ```

  `wpValidateInput` states that it returns `nil` exactly when the rule's
  `scriptCheck` accepts input `idx` of the transaction with the coins the
  view holds for its inputs. It applies `newEngine_execute_any_scriptCheck`
  and proves its caller facts from the item and the view:

  * the index is not negative and names an input, and the item's input is
    that input: `ItemRep` says the item is what the validators' item loops
    build, `for txInIdx, txIn := range tx.MsgTx().TxIn`, so `txInIndex` is a
    range index and `txIn` the slice element at it (`item_input`);
  * one spent output per input, and the fetcher's agreement with them: the
    coins are the view's coins of the inputs (`CoinsOfView`), and the
    fetcher is the view (`fetcherSpec_utxoView`, `fetcherAgrees_of_coins`);
  * the amount and script are the coin's: both are read from the entry
    `LookupEntry` returns, the one `FetchPrevOutput` reads (`entryRep`);
  * every previous output resolves (`allResolve_of_coins`);
  * the outpoint is not null: the item loops skip an input whose outpoint
    index is `math.MaxUint32` (`notNull_of_vout`).

  Its remaining assumptions are hypotheses: `ExecHyps`, the witness globals,
  the outpoint key contract (`View.lean`), `ErrorBuilders` (the two error
  builders return some `RuleError`: their bodies are in the snapshot, but
  they call `btcutil.Tx.Hash`, whose body is not translated, and format with
  `fmt.Sprintf`, for which no proof is attempted), the item's sighash cache
  (`ownHashCache`: `nil` or built for this transaction and these coins), the
  flag conditions (`PolicyOff`, witness only with P2SH), the item loops'
  skip of `MaxUint32` outpoint indices (`hskip`), and the two size bounds.

  Checked claims:
  * `notNull_of_vout`: an outpoint whose index is not `0xffffffff` is not
    null.
  * `wpTxMsgTx`: `tx.MsgTx()` returns the wrapper's `msgTx` field.
  * `item_input`: the item's input pointer is the transaction's input `idx`,
    whose outpoint the lookup reads.
  * `wpValidateInput`: the statement above.
  * `wpValidateInput_noCache`: the same for an item whose `sigHashes` is
    `nil`, without the cache precondition.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState isOpcodeTable)
open _root_.BtcLean.Script (Context ExecState SpendContext Token)
open TxscriptEngine TxscriptEngine.Exec

namespace BlockchainCheck

/-- An outpoint whose index is not `0xffffffff` is not the null outpoint. -/
theorem notNull_of_vout {op : _root_.BtcLean.OutPoint} (h : op.vout ≠ 0xffffffff) :
    TxscriptSighash.isNullOutPoint op = false := by
  simp [TxscriptSighash.isNullOutPoint, h]

section
variable [GooseExts]
variable [GooseSemantics]
variable [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC}
variable {GF : BundledGFunctors}
variable [hG : HeapGS hlc GF]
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
variable [blockchain.txValidateItem.TypeAssumptions] [blockchain.UtxoViewpointFacts]
variable [blockchain.txoFlags.TypeAssumptions] [blockchain.UtxoEntry.TypeAssumptions]
variable [btcutil.v2.Tx.TypeAssumptions]
variable [blockchain.ErrorCode.TypeAssumptions] [blockchain.RuleError.TypeAssumptions]
variable [FuncUnfold blockchain.validateInput [] blockchain.validateInput.impl]

omit [txscript.v2.Engine.TypeAssumptions] in
/-- `t.MsgTx()` returns the wrapper's `msgTx` field. -/
theorem wpTxMsgTx (t m : Loc) :
    {{ (structFieldRef btcutil.v2.Tx go!"msgTx" t ↦□ m : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType btcutil.v2.Tx.ty @!! go!"MsgTx")) (Val #()))
    {{ RET #m; True }} := by
  wp_start as #Hm
  wp_auto
  iapply HΦ; itrivial

omit [txscript.v2.Engine.TypeAssumptions] in
/-- The item's input is the transaction's input: if the `MsgTx` at `m`
represents `tx` and its input slice holds `p` at `i`, then `tx` has an input
`inp` at `i` and `p` points to a `TxIn` whose outpoint represents
`inp.prevout`. -/
theorem item_input (m : Loc) (tx : _root_.BtcLean.Tx) (mv : wire.v2.MsgTx) (ins : List Loc)
    (i : Nat) (p : Loc) (hel : ins[i]? = some p) :
    TxscriptSighash.ownMsgTx (GF := GF) m tx ⊢ m ↦□ mv -∗ mv.TxIn' ↦*□ ins -∗
      ∃ (inp : _root_.BtcLean.TxIn) (vi : wire.v2.TxIn),
        ⌜tx.body.inputs.val[i]? = some inp⌝ ∗ p ↦□ vi ∗
        ⌜TxscriptSighash.OutPointRel vi.PreviousOutPoint' inp.prevout⌝ := by
  iintro #Htx #Hm #Hins
  unfold TxscriptSighash.ownMsgTx
  icases Htx with ⟨%mv', %ins', %outs', #Hm', #Hins', #Houts', %Hlens, #Hinputs, #Houtputs⟩
  icombine Hm Hm' gives %Hmv
  subst Hmv
  ihave %Hins_eq := ownSlice_agree _ _ _ _ _ $$ Hins Hins'
  subst Hins_eq
  have hk : i < ins.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hel; cases hel
  obtain ⟨inp, hinp⟩ : ∃ inp, tx.body.inputs.val[i]? = some inp :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[i]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by rw [BtcLean.Tx.length_witnesses]; omega)⟩
  ihave Hinp := BigSepL.bigSepL_lookup
    (Φ := fun _ x => (TxscriptSighash.ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
    (i := i) (x := (p, inp, w))
    (by simp [List.getElem?_zip_eq_some, hel, hinp, hw]) $$ Hinputs
  unfold TxscriptSighash.ownTxIn
  icases Hinp with ⟨%vi, #Hp, -, -, %Hvi⟩
  iexists inp, vi
  isplitr
  · ipureintro; exact hinp
  isplitr
  · iexact Hp
  ipureintro; exact Hvi.1

/-- **The work item** (module header): the item at `it` is the one the item
loops build for input `idx` of the transaction at `m`, with the sighash cache
`sh`: its `txInIndex` is `idx`, a range index (not negative) of `m`'s input
slice, its `txIn` is the slice element at `idx`, its `tx` wraps `m`, and its
`sigHashes` is `sh`. Read-only. -/
noncomputable def ItemRep (it m sh : Loc) (idx : w64) : IProp GF :=
  iprop(∃ (v : blockchain.txValidateItem) (t : btcutil.v2.Tx) (mv : wire.v2.MsgTx)
      (ins : List Loc),
    it ↦□ v ∗ v.tx' ↦□ t ∗ m ↦□ mv ∗ mv.TxIn' ↦*□ ins ∗
    ⌜t.msgTx' = m ∧ v.txInIndex' = idx ∧ v.sigHashes' = sh ∧ 0 ≤ sint.Z idx ∧
      ins[(sint.Z idx).toNat]? = some v.txIn'⌝)

instance itemRep_persistent (it m sh : Loc) (idx : w64) :
    Persistent (ItemRep (GF := GF) it m sh idx) := by
  unfold ItemRep; infer_instance

variable (GF) in
/-- **The error builders** (module header): `missingInputError(txVI)` and
`inputScriptError(c, what, txVI, pkScript, err)` return some `RuleError`.
Their bodies format the description with `fmt.Sprintf` and the transaction
hash `btcutil.Tx.Hash`, whose body the snapshot does not translate. -/
structure ErrorBuilders : Prop where
  /-- `missingInputError` returns. -/
  missing : ∀ it : Loc,
    {{ (True : IProp GF) }}
      (App (Val #(functions blockchain.missingInputError [])) (Val #it))
    {{ (r : blockchain.RuleError), RET #r; True }}
  /-- `inputScriptError` returns. -/
  script : ∀ (c : blockchain.ErrorCode) (what : GoString) (it : Loc) (pk : GoSlice)
      (err : GoInterface),
    {{ (True : IProp GF) }}
      (App (App (App (App (App (Val #(functions blockchain.inputScriptError [])) (Val #c))
        (Val #what)) (Val #it)) (Val #pk)) (Val #err))
    {{ (r : blockchain.RuleError), RET #r; True }}

/-- **The per-input check against `scriptCheck`** (module header). For a work
item for input `idx` of the transaction at `m` with sighash cache `sh`, a
view holding the coins `coins` for the transaction's inputs, and flags with
the policy bits clear and the witness bit only with P2SH,
`validateInput(it, vp, flags, sigCache)` returns `nil` exactly when
`scriptCheck` accepts input `idx` with those coins. -/
theorem wpValidateInput [OutPointKeyContract] (H : ExecHyps GF) (B : ErrorBuilders GF)
    (it m vp tbl : Loc) (stagL stagB : GoSlice)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (coins : List _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx) (idx : w64) (flags : w32)
    (sigCache sh : Loc)
    (hcoins : CoinsOfView view tx coins)
    (hskip : ∀ inp, tx.body.inputs.val[(sint.Z idx).toNat]? = some inp →
      inp.prevout.vout ≠ 0xffffffff)
    (hsiglen : ∀ inp, tx.body.inputs.val[(sint.Z idx).toNat]? = some inp →
      inp.scriptSig.code.val.length < 2 ^ 31)
    (hpol : PolicyOff flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hsize : Setup.goWitnessSize (tx.inputWitness (sint.Z idx).toNat) + 50 < 2 ^ 30) :
    {{ (ItemRep it m sh idx ∗ TxscriptSighash.ownMsgTx m tx ∗ ownUtxoView vp view ∗
        Setup.ownWitnessGlobals tbl stagL stagB H.taproot H.deps H.tapDeps ∗
        Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) : IProp GF) }}
      (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #it))
        (Val #vp)) (Val #flags)) (Val #sigCache))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔
        _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins (sint.Z idx).toNat tx =
          true⌝ }} := by
  iintro %Φ ⟨#Hit, #Htx, #Hv, #Hglob, Hhc⟩ HΦ
  unfold ItemRep
  icases Hit with ⟨%v, %t, %mv, %ins, #Hi, #Ht, #Hm, #Hins, %Hrel⟩
  obtain ⟨htm, hidx, hsh, hpos, hel⟩ := Hrel
  -- The transaction's input `idx`, from the item's slice element.
  ihave ⟨%inp, %vi, %hinp, #Hp, %Hvi⟩ := item_input m tx mv ins _ v.txIn' hel $$ Htx Hm Hins
  ihave #Hprev := TxscriptSighash.TxIn_fields _ vi _ $$ Hp
  icases Hprev with ⟨#Hprev, -⟩
  ihave ⟨#Ftx, #Fin, #Ftxv, #Fsh⟩ := txValidateItem_fields it v _ $$ Hi
  obtain ⟨hcs, hcv⟩ := coin_of_coins hcoins hinp
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hcs
  have hview := hcv c hc
  wp_func_call
  wp_call
  wp_auto
  wp_apply (wpLookupEntry vp view vi.PreviousOutPoint' inp.prevout Hvi) $$ [] as %q #Hq
  · iexact Hv
  rw [hview]
  unfold entryRep
  icases Hq with ⟨%hqn, %e, #He, #Hs, %Ha⟩
  ihave ⟨#Fa, #Fs, #Fh, #Ff⟩ := UtxoEntry_fields q e _ $$ He
  rw [decide_eq_false hqn]
  wp_auto
  ihave ⟨#Tm, -⟩ := Tx_fields v.tx' t _ $$ Ht
  wp_apply (wpUtxoEntryPkScript q e.pkScript') $$ []
  · iexact Fs
  wp_apply (wpUtxoEntryAmount q e.amount') $$ []
  · iexact Fa
  wp_apply (wpTxMsgTx v.tx' t.msgTx') $$ []
  · iexact Tm
  rw [htm, hidx, hsh]
  ihave #Hf := fetcherSpec_utxoView vp view $$ Hv
  have hamount : e.amount' = (⟨coins.map _root_.BtcLean.Coin.output, (sint.Z idx).toNat, tx⟩ :
      SpendContext).amount.toBitVec := by
    simp [SpendContext.amount, List.getElem?_map, hc, Ha]
  wp_apply (newEngine_execute_any_scriptCheck H e.pkScript' m tbl stagL stagB coins tx idx flags
    sigCache sh e.amount' ⟨go.GoType.PointerType blockchain.UtxoViewpoint.ty, #vp⟩
    (viewLookup view) inp c (length_of_coins hcoins) hc (fetcherAgrees_of_coins hcoins) hpos hinp
    (hsiglen inp hinp) hamount hpol hwb
    (fun _ => ⟨Or.inr (allResolve_of_coins hcoins), by simp [viewLookup, hview]⟩)
    (notNull_of_vout (hskip inp hinp)) hsize) $$ [Hhc] as %vm %err Hpost
  · isplitr
    · iexact Htx
    isplitr
    · iexact Hs
    isplitr
    · iexact Hglob
    isplitr
    · iexact Hf
    iexact Hhc
  icases Hpost with (%Herr | ⟨%Hnil, Hwp⟩)
  · obtain ⟨hne, hsc⟩ := Herr
    cases err with
    | nil => exact absurd rfl hne
    | ok i =>
      wp_auto
      wp_apply (B.script _ _ it e.pkScript' (GoInterface.ok i)) $$ [] as %r -
      iapply HΦ
      ipureintro
      simp [interface.mkOk, hsc]
  · subst Hnil
    wp_auto
    wp_bind
    ihave Hw := wp_wand $$ Hwp
    iapply Hw
    iintro %r ⟨%ex, %hr, %hiff⟩
    subst hr
    wp_auto
    cases ex with
    | nil =>
      wp_auto
      iapply HΦ
      ipureintro
      simpa using hiff
    | ok i =>
      wp_auto
      wp_apply (B.script _ _ it e.pkScript' (GoInterface.ok i)) $$ [] as %r -
      iapply HΦ
      ipureintro
      have : ¬ (GoInterface.ok i = GoInterface.nil) := by simp
      simp only [interface.mkOk, reduceCtorEq, false_iff]
      intro h; exact this (hiff.mpr h)

/-- `wpValidateInput` for an item with no sighash cache (`sigHashes` `nil`, as
the item loops leave it when the witness flag is off or the transaction has
no witness): the cache precondition holds and is dropped. -/
theorem wpValidateInput_noCache [OutPointKeyContract] (H : ExecHyps GF) (B : ErrorBuilders GF)
    (it m vp tbl : Loc) (stagL stagB : GoSlice)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (coins : List _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx) (idx : w64) (flags : w32)
    (sigCache : Loc)
    (hcoins : CoinsOfView view tx coins)
    (hskip : ∀ inp, tx.body.inputs.val[(sint.Z idx).toNat]? = some inp →
      inp.prevout.vout ≠ 0xffffffff)
    (hsiglen : ∀ inp, tx.body.inputs.val[(sint.Z idx).toNat]? = some inp →
      inp.scriptSig.code.val.length < 2 ^ 31)
    (hpol : PolicyOff flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hsize : Setup.goWitnessSize (tx.inputWitness (sint.Z idx).toNat) + 50 < 2 ^ 30) :
    {{ (ItemRep it m null idx ∗ TxscriptSighash.ownMsgTx m tx ∗ ownUtxoView vp view ∗
        Setup.ownWitnessGlobals tbl stagL stagB H.taproot H.deps H.tapDeps : IProp GF) }}
      (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #it))
        (Val #vp)) (Val #flags)) (Val #sigCache))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔
        _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins (sint.Z idx).toNat tx =
          true⌝ }} := by
  iintro %Φ ⟨#Hit, #Htx, #Hv, #Hglob⟩ HΦ
  iapply (wpValidateInput H B it m vp tbl stagL stagB view coins tx idx flags sigCache null
    hcoins hskip hsiglen hpol hwb hsize) $$ [] HΦ
  isplitr
  · iexact Hit
  isplitr
  · iexact Htx
  isplitr
  · iexact Hv
  isplitr
  · iexact Hglob
  unfold Sig.ownHashCache
  simp only [↓reduceIte]
  itrivial

end

end BlockchainCheck
end Perennial
