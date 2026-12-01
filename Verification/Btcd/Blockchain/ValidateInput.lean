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
  * `itemIndicesBelow_succ`, `itemIndicesBelow_length`,
    `mem_itemIndicesBelow`, `sint_W64_toNat`, `ownMsgTx_inputs`: the
    indices the item loops give items, and the facts the loops read.
  * `wpTxValidateItems`: `txValidateItems(t, sh)` (fork commit `0692037`)
    returns one work item per index of `itemIndices tx`, in order, each
    meeting `ItemRep` for its index and `sh`; so `ItemRep` and `hskip` of
    `wpValidateInput` hold of every item the builder makes.
  * `wpValidateItems`: `validateItems` over such items returns `nil`
    exactly when `scriptCheck` accepts every one of their inputs.
  * `wpValidateTxInputs`: `validateTxInputs(t, sh, vp, flags, sigCache)`
    returns `nil` exactly when `scriptCheck` accepts every input of
    `itemIndices tx`, the inputs whose outpoint index is not `0xffffffff`.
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

/-- The inputs the item loops give a work item, in input order: those whose
outpoint index is not `0xffffffff`. -/
def itemIndices (tx : _root_.BtcLean.Tx) : List Nat :=
  (List.range tx.body.inputs.val.length).filter fun i =>
    match tx.body.inputs.val[i]? with
    | some inp => inp.prevout.vout != 0xffffffff
    | none => false

/-- The input indices below `n` the item loops give a work item. -/
def itemIndicesBelow (tx : _root_.BtcLean.Tx) (n : Nat) : List Nat :=
  (List.range n).filter fun i =>
    match tx.body.inputs.val[i]? with
    | some inp => inp.prevout.vout != 0xffffffff
    | none => false

/-- One more index: the indices below `n + 1` are those below `n`, then `n`
if input `n` gets an item. -/
theorem itemIndicesBelow_succ (tx : _root_.BtcLean.Tx) (n : Nat) :
    itemIndicesBelow tx (n + 1) = itemIndicesBelow tx n ++
      (match tx.body.inputs.val[n]? with
       | some inp => if inp.prevout.vout != 0xffffffff then [n] else []
       | none => []) := by
  unfold itemIndicesBelow
  rw [List.range_succ, List.filter_append]
  congr 1
  cases h : tx.body.inputs.val[n]? with
  | none => simp [h]
  | some inp => by_cases hv : (inp.prevout.vout != 0xffffffff) = true <;> simp [h, hv]

/-- The indices below the input count are `itemIndices`. -/
theorem itemIndicesBelow_length (tx : _root_.BtcLean.Tx) :
    itemIndicesBelow tx tx.body.inputs.val.length = itemIndices tx := rfl

/-- Every index the item loops give an item is an input whose outpoint index
is not `0xffffffff`. -/
theorem mem_itemIndicesBelow {tx : _root_.BtcLean.Tx} {n i : Nat}
    (h : i ∈ itemIndicesBelow tx n) : i < n ∧ ∀ inp, tx.body.inputs.val[i]? = some inp →
      inp.prevout.vout ≠ 0xffffffff := by
  unfold itemIndicesBelow at h
  rw [List.mem_filter, List.mem_range] at h
  refine ⟨h.1, fun inp hinp => ?_⟩
  have h2 := h.2
  rw [hinp] at h2
  simpa using h2

/-- The signed reading of the word of a natural number below `2 ^ 63` is
that number. -/
theorem sint_W64_toNat {i : Nat} (h : i < 2 ^ 63) : (sint.Z (W64 (i : Int))).toNat = i := by
  rw [TxscriptTokenizer.sint_W64 _ ⟨by omega, by omega⟩]
  omega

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
    (it m vp : Loc)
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
        Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) : IProp GF) }}
      (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #it))
        (Val #vp)) (Val #flags)) (Val #sigCache))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔
        _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins (sint.Z idx).toNat tx =
          true⌝ }} := by
  iintro %Φ ⟨#Hit, #Htx, #Hv, Hhc⟩ HΦ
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
  wp_apply (newEngine_execute_any_scriptCheck H e.pkScript' m coins tx idx flags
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
    (it m vp : Loc)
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
    {{ (ItemRep it m null idx ∗ TxscriptSighash.ownMsgTx m tx ∗ ownUtxoView vp view : IProp GF) }}
      (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #it))
        (Val #vp)) (Val #flags)) (Val #sigCache))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔
        _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins (sint.Z idx).toNat tx =
          true⌝ }} := by
  iintro %Φ ⟨#Hit, #Htx, #Hv⟩ HΦ
  iapply (wpValidateInput H B it m vp view coins tx idx flags sigCache null
    hcoins hskip hsiglen hpol hwb hsize) $$ [] HΦ
  isplitr
  · iexact Hit
  isplitr
  · iexact Htx
  isplitr
  · iexact Hv
  unfold Sig.ownHashCache
  simp only [↓reduceIte]
  itrivial

variable [FuncUnfold blockchain.validateItems [] blockchain.validateItems.impl] in
/-- **The item loop for any per-item specification.** Let `A` and `B` be
properties of input indices, and let `validateInput(p, vp, flags, sigCache)`,
for every item `p` for an index `j` of `idxs`, return an error `e` such that
`e = nil` implies `A j` and `B j` implies `e = nil`. Then, for items `its`
one per index of `idxs`, `validateItems(items, vp, flags, sigCache)` returns
an error that is `nil` only when `A` holds of every index of `idxs`, and that
is `nil` when `B` holds of every index of `idxs`. -/
theorem wpValidateItems_of [OutPointKeyContract] (items : GoSlice) (its : List Loc) (idxs : List Nat)
    (m vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (coins : List _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx) (flags : w32)
    (sigCache sh : Loc) (A B : Nat → Prop)
    (hlen : its.length = idxs.length)
    (hitem : ∀ (p : Loc) (j : Nat), j ∈ idxs →
      {{ (ItemRep p m sh (W64 (j : Int)) ∗ TxscriptSighash.ownMsgTx m tx ∗
          ownUtxoView vp view ∗
          Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) : IProp GF) }}
        (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #p))
          (Val #vp)) (Val #flags)) (Val #sigCache))
        {{ (e : GoInterface), RET #e; ⌜(e = interface.nil → A j) ∧
          (B j → e = interface.nil)⌝ }}) :
    {{ (items ↦*□ its ∗ ([∗list] x ∈ its.zip idxs, ItemRep x.1 m sh (W64 (x.2 : Int))) ∗
        TxscriptSighash.ownMsgTx m tx ∗ ownUtxoView vp view ∗
        Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) : IProp GF) }}
      (App (App (App (App (Val #(functions blockchain.validateItems [])) (Val #items))
        (Val #vp)) (Val #flags)) (Val #sigCache))
    {{ (e : GoInterface), RET #e; ⌜(e = interface.nil → ∀ i ∈ idxs, A i) ∧
        ((∀ i ∈ idxs, B i) → e = interface.nil)⌝ }} := by
  wp_start as ⟨#Hits, #Hreps, #Htx, #Hv, #Hhc⟩
  ihave %Hlen := ownSlice_len $$ Hits
  wp_auto
  ihave HI : iprop(∃ (n : w64) (cur : Loc),
      "i" ∷ i_ptr ↦ n ∗ "txVI" ∷ txVI_ptr ↦ cur ∗
      "res" ∷ «$res0_ptr» ↦ GoInterface.nil ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z items.len ∧
        ∀ k (j : Nat), k < (sint.Z n).toNat → idxs[k]? = some j → A j⌝)
      $$ [i txVI «$res0»]
  · iexists _, _
    iframe
    ipureintro
    refine ⟨by word, by word, fun k j hk => ?_⟩
    simp at hk
  wp_for HI
  by_cases live : sint.Z n < sint.Z items.len
  · rw [decide_eq_true live]
    simp only [ite_true]
    wp_auto
    have hk : (sint.Z n).toNat < its.length := by
      have e1 : sint.nat items.len = (sint.Z items.len).toNat := rfl
      omega
    obtain ⟨p, hp⟩ : ∃ p, its[(sint.Z n).toNat]? = some p :=
      ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨j, hj⟩ : ∃ j, idxs[(sint.Z n).toNat]? = some j :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index items (sint.Z n) its DFrac.discard p Hn.1 $$ [] as -
    · iframe Hits; ipureintro; exact hp
    ihave #Hrep := BigSepL.bigSepL_lookup
      (Φ := fun _ x => (ItemRep (GF := GF) x.1 m sh (W64 (x.2 : Int))))
      (i := (sint.Z n).toNat) (x := (p, j))
      (by simp [List.getElem?_zip_eq_some, hp, hj]) $$ Hreps
    have hjmem : j ∈ idxs := List.mem_of_getElem? hj
    wp_apply (hitem p j hjmem) $$ [] as %e %he
    · isplitr
      · iexact Hrep
      isplitr
      · iexact Htx
      isplitr
      · iexact Hv
      iexact Hhc
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    cases e with
    | nil =>
      wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      refine ⟨by word, by word, fun k j' hk hj' => ?_⟩
      rw [advance] at hk
      by_cases hkn : k < (sint.Z n).toNat
      · exact Hn.2.2 k j' hkn hj'
      · have : k = (sint.Z n).toNat := by omega
        subst this
        rw [hj] at hj'
        cases hj'
        exact he.1 rfl
    | ok ie =>
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      constructor
      · intro h; cases h
      · intro hall
        exact absurd (he.2 (hall j hjmem)) (by simp)
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    iapply HΦ
    ipureintro
    have hend : (sint.Z n).toNat = idxs.length := by
      have e1 : sint.nat items.len = (sint.Z items.len).toNat := rfl
      omega
    refine ⟨fun _ i hi => ?_, fun _ => rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact Hn.2.2 k _ (by omega) (List.getElem?_eq_getElem hk)

variable [FuncUnfold blockchain.validateItems [] blockchain.validateItems.impl] in
/-- **The sequential check of a list of items** (module header). For items
`its` of the transaction at `m`, one per index of `idxs`, each an input the
loops give an item, `validateItems(items, vp, flags, sigCache)` returns `nil`
exactly when `scriptCheck` accepts every input of `idxs`. -/
theorem wpValidateItems [OutPointKeyContract] (H : ExecHyps GF) (B : ErrorBuilders GF)
    (items : GoSlice) (its : List Loc) (idxs : List Nat)
    (m vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (coins : List _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx) (flags : w32)
    (sigCache sh : Loc)
    (hlen : its.length = idxs.length)
    (hidx : ∀ i ∈ idxs, i < 2 ^ 63 ∧ ∀ inp, tx.body.inputs.val[i]? = some inp →
      inp.prevout.vout ≠ 0xffffffff)
    (hcoins : CoinsOfView view tx coins)
    (hsiglen : ∀ inp ∈ tx.body.inputs.val, inp.scriptSig.code.val.length < 2 ^ 31)
    (hpol : PolicyOff flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hsize : ∀ i, Setup.goWitnessSize (tx.inputWitness i) + 50 < 2 ^ 30) :
    {{ (items ↦*□ its ∗ ([∗list] x ∈ its.zip idxs, ItemRep x.1 m sh (W64 (x.2 : Int))) ∗
        TxscriptSighash.ownMsgTx m tx ∗ ownUtxoView vp view ∗
        Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) : IProp GF) }}
      (App (App (App (App (Val #(functions blockchain.validateItems [])) (Val #items))
        (Val #vp)) (Val #flags)) (Val #sigCache))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔ ∀ i ∈ idxs,
        _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins i tx = true⌝ }} := by
  iintro %Φ Hpre HΦ
  iapply (wpValidateItems_of items its idxs m vp view coins tx flags sigCache sh
    (fun i => _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins i tx = true)
    (fun i => _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins i tx = true) hlen
    (fun p j hj => by
      obtain ⟨hj63, hjskip⟩ := hidx j hj
      have hjn := sint_W64_toNat hj63
      iintro %Ψ Hp HΨ
      iapply (wpValidateInput H B p m vp view coins tx (W64 (j : Int)) flags
        sigCache sh hcoins (by rw [hjn]; exact hjskip)
        (fun inp h => hsiglen inp (List.mem_of_getElem? h)) hpol hwb (hsize _)) $$ [Hp]
      · iexact Hp
      iintro %e %he
      iapply HΨ
      ipureintro
      rw [hjn] at he
      exact ⟨he.mp, he.mpr⟩)) $$ [Hpre]
  · iexact Hpre
  iintro %e %he
  iapply HΦ
  ipureintro
  exact ⟨he.1, he.2⟩

omit [txscript.v2.Engine.TypeAssumptions] in
/-- A represented transaction's `MsgTx` has an input slice with one pointer
per input. -/
theorem ownMsgTx_inputs (m : Loc) (tx : _root_.BtcLean.Tx) :
    TxscriptSighash.ownMsgTx (GF := GF) m tx ⊢ ∃ (mv : wire.v2.MsgTx) (ins : List Loc),
      m ↦□ mv ∗ mv.TxIn' ↦*□ ins ∗ ⌜ins.length = tx.body.inputs.val.length⌝ := by
  iintro #Htx
  unfold TxscriptSighash.ownMsgTx
  icases Htx with ⟨%mv, %ins, %outs, #Hm, #Hins, -, %Hlens, -, -⟩
  iexists mv, ins
  isplitr
  · iexact Hm
  isplitr
  · iexact Hins
  ipureintro; exact Hlens.2.2.1

variable [FuncUnfold blockchain.txValidateItems [] blockchain.txValidateItems.impl] in
/-- **The item builder** (module header). For the wrapper `t` of the
transaction at `m`, `txValidateItems(t, sh)` returns a slice holding one work
item per index of `itemIndices tx`, in order, each the item for that input
with the cache `sh` (`ItemRep`). -/
theorem wpTxValidateItems (t m sh : Loc) (tv : btcutil.v2.Tx) (tx : _root_.BtcLean.Tx)
    (htv : tv.msgTx' = m) :
    {{ (t ↦□ tv ∗ TxscriptSighash.ownMsgTx m tx : IProp GF) }}
      (App (App (Val #(functions blockchain.txValidateItems [])) (Val #t)) (Val #sh))
    {{ (sl : GoSlice), RET #sl; ∃ its : List Loc, sl ↦* its ∗
        ⌜its.length = (itemIndices tx).length⌝ ∗
        [∗list] x ∈ its.zip (itemIndices tx), ItemRep x.1 m sh (W64 (x.2 : Int)) }} := by
  wp_start as ⟨#Ht, #Htx⟩
  ihave ⟨#Tm, -⟩ := Tx_fields t tv _ $$ Ht
  rw [htv]
  ihave ⟨%mv, %ins, #Hm, #Hins, %Hlen⟩ := ownMsgTx_inputs m tx $$ Htx
  ihave ⟨-, #FIn, -, -⟩ := TxscriptSighash.MsgTx_fields m mv _ $$ Hm
  ihave %Hsl := ownSlice_len $$ Hins
  wp_auto
  wp_apply (wpTxMsgTx t m) $$ []
  · iexact Tm
  wp_apply (wp_slice_make3 (V := Loc) (W64 0) mv.TxIn'.len (by word)) as %sl ⟨Hsl0, Hcap0, -⟩
  ihave HI : iprop(∃ (n : w64) (a : Loc) (b : w64) (cur : GoSlice) (its : List Loc),
      "i" ∷ i_ptr ↦ n ∗ "txIn" ∷ txIn_ptr ↦ a ∗ "txInIdx" ∷ txInIdx_ptr ↦ b ∗
      "txValItems" ∷ txValItems_ptr ↦ cur ∗ "Hcur" ∷ cur ↦* its ∗
      "Hcap" ∷ ownSliceCap Loc cur (DFrac.own 1) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z mv.TxIn'.len ∧
        its.length = (itemIndicesBelow tx (sint.Z n).toNat).length⌝ ∗
      "#Hreps" ∷ [∗list] x ∈ its.zip (itemIndicesBelow tx (sint.Z n).toNat),
        ItemRep x.1 m sh (W64 (x.2 : Int))) $$ [i txIn txInIdx txValItems Hsl0 Hcap0]
  · iexists _, _, _, _, List.replicate 0 (zero_val Loc)
    iframe
    isplitr
    · ipureintro
      refine ⟨by word, by word, ?_⟩
      simp [itemIndicesBelow]
    simp only [named, List.replicate_zero, List.zip_nil_left]
    iapply BigSepL.bigSepL_nil.2; itrivial
  wp_for HI
  by_cases live : sint.Z n < sint.Z mv.TxIn'.len
  · simp only [decide_eq_true live, ite_true]
    wp_auto
    have hk : (sint.Z n).toNat < ins.length := by
      have e1 : sint.nat mv.TxIn'.len = (sint.Z mv.TxIn'.len).toNat := rfl
      omega
    obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z n).toNat]? = some p :=
      ⟨_, List.getElem?_eq_getElem hk⟩
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index mv.TxIn' (sint.Z n) ins DFrac.discard p Hn.1 $$ [] as -
    · iframe Hins; ipureintro; exact hp
    ihave ⟨%inp, %vi, %hinp, #Hp, %Hvi⟩ := item_input m tx mv ins _ p hp $$ Htx Hm Hins
    ihave ⟨#Hprev, -, -, -⟩ := TxscriptSighash.TxIn_fields p vi _ $$ Hp
    ihave ⟨-, #Hindex⟩ := TxscriptSighash.OutPoint_fields _ vi.PreviousOutPoint' _ $$ Hprev
    wp_auto
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    have hsucc : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by rw [advance]; omega
    have hk' : (sint.Z n).toNat < tx.body.inputs.val.length := by omega
    have hinp' : tx.body.inputs.val[(sint.Z n).toNat]? = some inp := hinp
    have hidx := itemIndicesBelow_succ tx (sint.Z n).toNat
    rw [hinp'] at hidx
    have hvout : vi.PreviousOutPoint'.Index' = inp.prevout.vout.toBitVec := Hvi.2
    by_cases hskip : inp.prevout.vout = 0xffffffff
    · have hEq : vi.PreviousOutPoint'.Index' = W32 4294967295 := by rw [hvout, hskip]; rfl
      rw [decide_eq_true hEq]
      wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, its
      iframe
      simp only [hskip] at hidx
      rw [hsucc, hidx]
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, List.append_nil]
      isplitr
      · ipureintro; exact ⟨by word, by word, Hn.2.2⟩
      iexact Hreps
    · have hNe : vi.PreviousOutPoint'.Index' ≠ W32 4294967295 := by
        rw [hvout]; intro h; apply hskip
        exact UInt32.toBitVec_inj.mp h
      rw [decide_eq_false hNe]
      wp_auto
      imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ «$r0» with #Hit
      wp_apply (wp_slice_literal (V := Loc) [«$r0_ptr»])
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_auto
      wp_apply wp_slice_append (V := Loc) cur _ _ _ _ $$ [Hcur Hcap Hsl1] as %s' ⟨Hs', Hcap', -⟩
      · iframe
      wp_for_post
      iframe
      iexists _, _, _, s', its ++ [«$r0_ptr»]
      iframe
      have hv : (inp.prevout.vout != 0xffffffff) = true := by simpa using hskip
      rw [hsucc, hidx]
      simp only [hv, ite_true]
      have hz : its.zip (itemIndicesBelow tx (sint.Z n).toNat ++ [(sint.Z n).toNat]) =
          its.zip (itemIndicesBelow tx (sint.Z n).toNat) := by
        have := List.zip_append (l₁ := its) (l₂ := itemIndicesBelow tx (sint.Z n).toNat)
          (r₁ := []) (r₂ := [(sint.Z n).toNat]) Hn.2.2
        simpa using this
      have hW : W64 (((sint.Z n).toNat : Nat) : Int) = n := by
        rw [Int.toNat_of_nonneg Hn.1]; word
      isplitr
      · ipureintro
        refine ⟨by word, by word, by simp [Hn.2.2]⟩
      iapply TxscriptSighash.bigSepL_zip_snoc (A := Loc) (B := Nat)
        (fun (a : Loc) (b : Nat) => ItemRep (GF := GF) a m sh (W64 (b : Int))) its
        (itemIndicesBelow tx (sint.Z n).toNat ++ [(sint.Z n).toNat]) «$r0_ptr» (sint.Z n).toNat
        (by simp [Hn.2.2]) $$ [] []
      · rw [hz]; iexact Hreps
      unfold ItemRep
      iexists { txInIndex' := n, txIn' := p, tx' := t, sigHashes' := sh }, tv, mv, ins
      rw [hW]
      isplitr
      · iexact Hit
      isplitr
      · iexact Ht
      isplitr
      · iexact Hm
      isplitr
      · iexact Hins
      ipureintro
      exact ⟨htv, rfl, rfl, Hn.1, hp⟩
  · simp only [decide_eq_false live, Bool.false_eq_true, ite_false]
    wp_auto
    iapply HΦ
    have hend : (sint.Z n).toNat = tx.body.inputs.val.length := by
      have e1 : sint.nat mv.TxIn'.len = (sint.Z mv.TxIn'.len).toNat := rfl
      omega
    rw [hend, itemIndicesBelow_length] at Hn
    rw [hend, itemIndicesBelow_length]
    iexists its
    iframe
    isplitr
    · ipureintro; exact Hn.2.2
    iexact Hreps

variable [FuncUnfold blockchain.txValidateItems [] blockchain.txValidateItems.impl]
  [FuncUnfold blockchain.validateItems [] blockchain.validateItems.impl]
  [FuncUnfold blockchain.validateTxInputs [] blockchain.validateTxInputs.impl] in
/-- **The per-transaction check for any per-item specification.** Let `A`
and `B` be properties of input indices, and let
`validateInput(p, vp, flags, sigCache)`, for every item `p` for an index `j`
of `itemIndices tx`, return an error `e` such that `e = nil` implies `A j`
and `B j` implies `e = nil`. Then for the wrapper `t` of the transaction at
`m`, `validateTxInputs(t, sh, vp, flags, sigCache)` returns an error that is
`nil` only when `A` holds of every index of `itemIndices tx`, and that is
`nil` when `B` does. -/
theorem wpValidateTxInputs_of [OutPointKeyContract]
    (t m vp : Loc) (tv : btcutil.v2.Tx)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (coins : List _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx) (flags : w32)
    (sigCache sh : Loc) (A B : Nat → Prop)
    (htv : tv.msgTx' = m)
    (hitem : ∀ (p : Loc) (j : Nat), j ∈ itemIndices tx →
      {{ (ItemRep p m sh (W64 (j : Int)) ∗ TxscriptSighash.ownMsgTx m tx ∗
          ownUtxoView vp view ∗
          Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) : IProp GF) }}
        (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #p))
          (Val #vp)) (Val #flags)) (Val #sigCache))
        {{ (e : GoInterface), RET #e; ⌜(e = interface.nil → A j) ∧
          (B j → e = interface.nil)⌝ }}) :
    {{ (t ↦□ tv ∗ TxscriptSighash.ownMsgTx m tx ∗ ownUtxoView vp view ∗
        Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) : IProp GF) }}
      (App (App (App (App (App (Val #(functions blockchain.validateTxInputs [])) (Val #t))
        (Val #sh)) (Val #vp)) (Val #flags)) (Val #sigCache))
    {{ (e : GoInterface), RET #e; ⌜(e = interface.nil → ∀ i ∈ itemIndices tx, A i) ∧
        ((∀ i ∈ itemIndices tx, B i) → e = interface.nil)⌝ }} := by
  wp_start as ⟨#Ht, #Htx, #Hv, #Hhc⟩
  wp_auto
  wp_apply (wpTxValidateItems t m sh tv tx htv) $$ [] as %sl ⟨%its, Hits, %Hlits, #Hreps⟩
  · isplitr
    · iexact Ht
    iexact Htx
  imod ownSlice_persist sl (DFrac.own 1) its $$ Hits with #Hits
  wp_apply (wpValidateItems_of sl its (itemIndices tx) m vp view coins tx flags
    sigCache sh A B Hlits hitem) $$ [] as %e %he
  · isplitr
    · iexact Hits
    isplitr
    · iexact Hreps
    isplitr
    · iexact Htx
    isplitr
    · iexact Hv
    iexact Hhc
  iapply HΦ
  ipureintro; exact he

omit [txscript.v2.Engine.TypeAssumptions] in
/-- Every index the item loops give an item is below `2 ^ 63`, for a
represented transaction, and names an input whose outpoint index is not
`0xffffffff`. -/
theorem itemIndices_facts (m : Loc) (tx : _root_.BtcLean.Tx) :
    TxscriptSighash.ownMsgTx (GF := GF) m tx ⊢
      ⌜∀ i ∈ itemIndices tx, i < 2 ^ 63 ∧ ∀ inp, tx.body.inputs.val[i]? = some inp →
        inp.prevout.vout ≠ 0xffffffff⌝ := by
  iintro #Htx
  ihave ⟨%mv, %ins, #Hm, #Hins, %Hlen⟩ := ownMsgTx_inputs m tx $$ Htx
  ihave %Hsl := ownSlice_len $$ Hins
  ipureintro
  have h63 : tx.body.inputs.val.length < 2 ^ 63 := by
    have e1 : sint.nat mv.TxIn'.len = (sint.Z mv.TxIn'.len).toNat := rfl
    have := Hsl.1
    have h2 : sint.Z mv.TxIn'.len < 2 ^ 63 := by
      have := BitVec.toInt_lt (x := mv.TxIn'.len); simpa [sint.Z] using this
    omega
  intro i hi
  rw [← itemIndicesBelow_length] at hi
  obtain ⟨hlt, hsk⟩ := mem_itemIndicesBelow hi
  exact ⟨by omega, hsk⟩

variable [FuncUnfold blockchain.txValidateItems [] blockchain.txValidateItems.impl]
  [FuncUnfold blockchain.validateItems [] blockchain.validateItems.impl]
  [FuncUnfold blockchain.validateTxInputs [] blockchain.validateTxInputs.impl] in
/-- **The per-transaction check** (module header). For the wrapper `t` of
the transaction at `m`, a view holding the coins `coins` for its inputs and
flags with the policy bits clear and the witness bit only with P2SH,
`validateTxInputs(t, sh, vp, flags, sigCache)` returns `nil` exactly when
`scriptCheck` accepts every input the item loops give an item, the inputs
whose outpoint index is not `0xffffffff`. -/
theorem wpValidateTxInputs [OutPointKeyContract] (H : ExecHyps GF) (B : ErrorBuilders GF)
    (t m vp : Loc) (tv : btcutil.v2.Tx)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (coins : List _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx) (flags : w32)
    (sigCache sh : Loc)
    (htv : tv.msgTx' = m)
    (hcoins : CoinsOfView view tx coins)
    (hsiglen : ∀ inp ∈ tx.body.inputs.val, inp.scriptSig.code.val.length < 2 ^ 31)
    (hpol : PolicyOff flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hsize : ∀ i, Setup.goWitnessSize (tx.inputWitness i) + 50 < 2 ^ 30) :
    {{ (t ↦□ tv ∗ TxscriptSighash.ownMsgTx m tx ∗ ownUtxoView vp view ∗
        Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) : IProp GF) }}
      (App (App (App (App (App (Val #(functions blockchain.validateTxInputs [])) (Val #t))
        (Val #sh)) (Val #vp)) (Val #flags)) (Val #sigCache))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔ ∀ i ∈ itemIndices tx,
        _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins i tx = true⌝ }} := by
  iintro %Φ ⟨#Ht, #Htx, #Hv, #Hhc⟩ HΦ
  ihave %hidx := itemIndices_facts m tx $$ Htx
  iapply (wpValidateTxInputs_of t m vp tv view coins tx flags sigCache sh
    (fun i => _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins i tx = true)
    (fun i => _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins i tx = true) htv
    (fun p j hj => by
      obtain ⟨hj63, hjskip⟩ := hidx j hj
      have hjn := sint_W64_toNat hj63
      iintro %Ψ Hp HΨ
      iapply (wpValidateInput H B p m vp view coins tx (W64 (j : Int)) flags
        sigCache sh hcoins (by rw [hjn]; exact hjskip)
        (fun inp h => hsiglen inp (List.mem_of_getElem? h)) hpol hwb (hsize _)) $$ [Hp]
      · iexact Hp
      iintro %e %he
      iapply HΨ
      ipureintro
      rw [hjn] at he
      exact ⟨he.mp, he.mpr⟩)) $$ []
  · isplitr
    · iexact Ht
    isplitr
    · iexact Htx
    isplitr
    · iexact Hv
    iexact Hhc
  iintro %e %he
  iapply HΦ
  ipureintro
  exact ⟨he.1, he.2⟩

end

end BlockchainCheck
end Perennial
