import Txscript.Engine.Loop.ExecWitnessTop
import Txscript.Engine.Loop.ExecTopMinimal
import Txscript.Engine.Loop.ExecWitnessLoopMinimal
import Txscript.Engine.Loop.TableProvedMinimal

/-!
  # The Go-source statement for every spend and every flag word

  `Exec.Minimal.newEngine_execute_any` is `newEngine_execute_any`
  (`ExecWitnessTop.lean`) for every flag word with the witness bit only with
  the P2SH bit: each of btcd's fourteen policy bits may be set. The policy
  bits only add failures in btcd, and the statement is accept-only against
  the consensus rule `verifyScript (flagsOf flags)`. For MINIMALDATA, the
  bit this section was first written for: the Lean rule models MINIMALDATA as
  off and has no minimal-push or minimal-number check, while btcd with the
  bit set rejects a non-minimal push (`checkMinimalDataPush`) or a
  non-minimal number operand (`MakeScriptNum(…, true, …)`). The statement is
  therefore accept-only: `NewEngine` returns an error only when
  `verifyScript` fails the spend, and `Execute` returns `nil` only when
  `verifyScript` accepts it. With every policy bit clear,
  `newEngine_execute_any` gives the exact statement
  (`newEngine_execute_any_minimal_iff`, `ExecWitnessTopMinimalIff.lean`).
  The loop's policy predicate `PolicyOffMinimal` names no bit any more
  (`policyOffMinimal_any`), so the theorem has no hypothesis on the policy
  bits.

  The proof is that of `newEngine_execute_any`, over the loop state of
  `ExecLoopStateMinimal.lean`: `NewEngine` under `PolicyOffMinimal`
  (`Setup.wpNewEngine`), the initial loop facts
  (`Exec.Minimal.loopFacts_initial_any`), the two handler tables
  (`handlerTable_of_proved`, `handlerTableMinimal_of_proved`) and the
  accept-only `Execute` (`Exec.Minimal.wpExecute_any`).

  The statement does not assume that the previous outputs resolve through
  the fetcher or that a hash cache is passed: since fork commit `713a2a4`
  the signature paths return `ErrMissingPrevOut` (or report an invalid
  signature) where an entry or the cache they read is missing, and every
  such return is a non-`nil` error, which the accept-only statement allows.
  The loop state records only one previous-output entry per spent output
  (`entries_of_frame`), the handler table is that of the triples without
  resolution, and `verifyWitnessProgram` is `wpVerifyWitnessProgram_any`.

  Checked claims:
  * `Exec.Minimal.entries_of_frame`: with a recorded program, `NewEngine`
    records one previous-output entry per spent output.
  * `Exec.Minimal.newEngine_execute_any`: under `ExecHyps`, the caller facts
    of `wpNewEngine`, the witness bit only with the P2SH bit, and
    `SpendKinds`, for any value of the policy bits, with previous outputs
    that need not resolve: `NewEngine` either returns a non-`nil` error, and `verifyScript` fails
    the spend or `NewEngine` makes a policy rejection the rule does not
    model (`Setup.NewEnginePolicyRejects`: CLEANSTACK without P2SH and
    WITNESS, or SIGPUSHONLY on a scriptSig that is not push-only), or
    returns `nil` and an engine on which `vm.Execute()` returns an error
    value that is `nil` only when `verifyScript` succeeds.
  * `Exec.Minimal.newEngine_execute_any_scriptCheck`: the same against
    `scriptCheck`, for coins matching the inputs.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState isOpcodeTable)
open _root_.BtcLean.Script (Context ExecState SpendContext Token)

namespace TxscriptEngine
namespace Exec
namespace Minimal

open Setup (ExtrasState extrasRep tokenizerRep)


/-- **The previous-output entries `NewEngine` records** (module header):
with a recorded program there is one entry per spent output, resolved or
not, for spent outputs one per input. -/
theorem entries_of_frame [GooseExts] {flags : BitVec 32} {sc : SpendContext}
    {sig : List UInt8} {pkBytes : List w8} {sigCache hashCache : Loc} {idx amount : w64}
    {lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut}
    {inp : _root_.BtcLean.TxIn} {F : EngineFrame TokenizerState ExtrasState}
    (hfr : Setup.NewEngineFrame flags sig pkBytes (!(sc.tx.inputWitness sc.index).isEmpty)
      sigCache hashCache idx amount lookup sc.tx inp F)
    (hspent : sc.spentOutputs.length = sc.tx.body.inputs.val.length) :
    (spendParamsOf flags sc sig (toU8 pkBytes)).wp ≠ none →
      F.extra.prevOutEntries.length = sc.spentOutputs.length := by
  intro hwn
  rw [hfr.prevOuts, hspent]
  revert hwn
  change Setup.recordedProgram flags sig (toU8 pkBytes)
    (!(sc.tx.inputWitness sc.index).isEmpty) ≠ none → _
  generalize Setup.recordedProgram flags sig (toU8 pkBytes)
    (!(sc.tx.inputWitness sc.index).isEmpty) = o
  intro hwn
  rcases o with _ | ⟨v, p⟩
  · exact absurd rfl hwn
  simp only [Setup.expectedEntries]
  split
  · exact Setup.onlyLookup_length _ _ _
  · simp [Setup.inputLookups]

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
variable [FuncUnfold txscript.v2.checkMinimalDataPush [] txscript.v2.checkMinimalDataPush.impl]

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

/-- **`NewEngine` then `Execute`, for every spend, MINIMALDATA free** (module
header). Under the hypotheses `H`, the caller facts of `wpNewEngine`, the
witness bit only with the P2SH bit, and `SpendKinds`, for any value of the
policy bits, with previous outputs that
need not resolve and a hash cache that may be `nil`: `NewEngine` either
returns a non-`nil` error, and then `verifyScript` fails the spend or the
flag word is rejected by a policy check (`Setup.NewEnginePolicyRejects`); or returns
`nil` and an engine `vm` on which `vm.Execute()` returns an error value that
is `nil` only when `verifyScript` succeeds. -/
theorem newEngine_execute_any (H : ExecHyps GF)
    (pk : GoSlice) (pkBytes : List w8) (m : Loc)
    (tx : _root_.BtcLean.Tx) (idx : w64) (flags : w32) (sigCache hashCache : Loc)
    (amount : w64) (ii : GoInterfaceOk)
    (lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (inp : _root_.BtcLean.TxIn) (spent : List _root_.BtcLean.TxOut)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hagree : Setup.FetcherAgrees lookup tx spent)
    (hpos : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hsiglen : inp.scriptSig.code.val.length < 2 ^ 31)
    (hamount : amount = (⟨spent, (sint.Z idx).toNat, tx⟩ : SpendContext).amount.toBitVec)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hkinds : SpendKinds (spendParamsOf flags ⟨spent, (sint.Z idx).toNat, tx⟩
      inp.scriptSig.code.val (toU8 pkBytes))) :
    {{ (TxscriptSighash.ownMsgTx m tx ∗ pk ↦*□ pkBytes ∗
        Setup.FetcherSpec ii lookup ∗ Sig.ownHashCache hashCache tx spent : IProp GF) }}
      (Setup.newEngineCall pk m idx flags sigCache hashCache amount (interface.ok ii))
    {{ (vm : Loc) (err : GoInterface), RET (PairV #vm #err);
        ⌜err ≠ interface.nil ∧ ((∃ e, _root_.BtcLean.Script.verifyScript (flagsOf flags)
          ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val (toU8 pkBytes)
          (tx.inputWitness (sint.Z idx).toNat) = .error e) ∨
          Setup.NewEnginePolicyRejects flags inp.scriptSig.code.val)⌝ ∨
        ⌜err = interface.nil⌝ ∗
          WP (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Execute"))
            (Val #())) {{ v, ∃ e : GoInterface, ⌜v = #e ∧ (e = interface.nil →
              _root_.BtcLean.Script.verifyScript (flagsOf flags)
                ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val (toU8 pkBytes)
                (tx.inputWitness (sint.Z idx).toNat) = .ok ())⌝ }} }} := by
  have le16 := H.deps.littleEndianUint16Spec
  have le32 := H.deps.littleEndianUint32Spec
  have hEqual := bytesEqualContract_proved (GF := GF)
  have hpol := policyOffMinimal_any flags
  let tbl := globalAddr txscript.v2.opcodeArray
  let stagL := H.state.tagLeaf
  let stagB := H.state.tagBranch
  iintro %Φ ⟨#Htx, #Hpk, #Hf, #Hhc⟩ HΦ
  ihave #Hglob := H.witnessGlobals
  ihave #Htbl := H.opcodeTable
  ihave #Hle := H.deps.littleEndian_global
  iapply (Setup.wpNewEngine_policy le16 le32 Setup.isScriptHashScriptContract_holds
    Setup.isWitnessProgramScriptContract_holds Setup.extractWitnessProgramInfoContract_holds
    hEqual H.crypto H.sighash pk pkBytes m tbl tx idx
    flags sigCache hashCache amount ii lookup H.deps.le inp spent hspent hagree hpos hinp
    hsiglen hamount hpol hwb) $$ [$Htx $Hpk $Htbl $Hf $Hhc $Hle]
  inext
  iintro %vm %err Hpost
  iapply HΦ
  icases Hpost with (%Herr | ⟨%Hnil, %F, %Hfr, Hst⟩)
  · ileft; ipureintro; exact Herr
  iright
  isplitl []
  · ipureintro; exact Hnil
  have T := handlerTable_of_proved (tokenizerRep GF)
    (extrasRep GF ⟨spent, (sint.Z idx).toNat, tx⟩)
    hEqual H.crypto (Setup.lockTimeRep _) H.deps H.tapDeps H.sighash
    (Setup.sigRep _) (Setup.hashCacheRep _) (Setup.tapSigRep _)
  have M := handlerTableMinimal_of_proved (tokenizerRep GF)
    (extrasRep GF ⟨spent, (sint.Z idx).toNat, tx⟩)
    H.crypto (Setup.lockTimeRep _) H.deps H.tapDeps H.sighash
    (Setup.sigRep _) (Setup.hashCacheRep _) (Setup.tapSigRep _)
  have hready := entries_of_frame (sc := ⟨spent, (sint.Z idx).toNat, tx⟩) Hfr hspent
  have hf := loopFacts_initial_any (sc := ⟨spent, (sint.Z idx).toNat, tx⟩) Hfr hpol hready
  ihave HR := ownReady_of_started_any (sc := ⟨spent, (sint.Z idx).toNat, tx⟩) vm tbl Hfr hf
    $$ [Hst Htbl]
  · isplitl [Hst]
    · iexact Hst
    · iexact Htbl
  have hgs := Setup.getStackContract_holds (GF := GF)
  have W := Setup.WitnessProgramDeps.ofSnapshot H.taproot le16 le32 hEqual hgs
    (Setup.varIntSerializeSizeContract_holds (GF := GF)) H.ops H.schnorrPubKey H.schnorrSig
  iapply (wpExecute_any le16 le32 hgs H.crypto H.sighash H.taproot H.deps H.tapDeps W _
    hkinds T M vm tbl stagL stagB) $$ [HR]
  · isplitl [HR]
    · iExactEq HR; rfl
    iexact Hglob
  inext
  iintro %e %He
  iexists e
  ipureintro
  exact ⟨rfl, fun h => (verdict_iff_any hf).1 (He h)⟩

/-- **The `scriptCheck` corollary, for every spend, MINIMALDATA free.** With
coins matching the inputs one for one, the spent outputs being the coins'
outputs and the scriptPubKey being coin `i`'s, under the hypotheses of
`Exec.Minimal.newEngine_execute_any`, with `SpendKinds` derived from the coin
(for an outpoint that is not coinbase-shaped): `NewEngine` either returns a
non-`nil` error, and then `scriptCheck` fails input `i` or
`Setup.NewEnginePolicyRejects` holds; or returns `nil` and
an engine on which `vm.Execute()` returns `nil` only when `scriptCheck`
accepts input `i`. -/
theorem newEngine_execute_any_scriptCheck (H : ExecHyps GF)
    (pk : GoSlice) (m : Loc) (coins : List _root_.BtcLean.Coin)
    (tx : _root_.BtcLean.Tx) (idx : w64) (flags : w32) (sigCache hashCache : Loc)
    (amount : w64) (ii : GoInterfaceOk)
    (lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (inp : _root_.BtcLean.TxIn) (coin : _root_.BtcLean.Coin)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hcoin : coins[(sint.Z idx).toNat]? = some coin)
    (hagree : Setup.FetcherAgrees lookup tx (coins.map _root_.BtcLean.Coin.output))
    (hpos : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hsiglen : inp.scriptSig.code.val.length < 2 ^ 31)
    (hamount : amount = (⟨coins.map _root_.BtcLean.Coin.output, (sint.Z idx).toNat, tx⟩ :
      SpendContext).amount.toBitVec)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hnn : TxscriptSighash.isNullOutPoint inp.prevout = false)
    (hsize : Setup.goWitnessSize (tx.inputWitness (sint.Z idx).toNat) + 50 < 2 ^ 30) :
    {{ (TxscriptSighash.ownMsgTx m tx ∗ pk ↦*□ ofU8 coin.output.scriptPubKey.code.val ∗
        Setup.FetcherSpec ii lookup ∗
        Sig.ownHashCache hashCache tx (coins.map _root_.BtcLean.Coin.output) : IProp GF) }}
      (Setup.newEngineCall pk m idx flags sigCache hashCache amount (interface.ok ii))
    {{ (vm : Loc) (err : GoInterface), RET (PairV #vm #err);
        ⌜err ≠ interface.nil ∧
          (_root_.BtcLean.Script.scriptCheck (flagsOf flags) coins (sint.Z idx).toNat tx =
            false ∨ Setup.NewEnginePolicyRejects flags inp.scriptSig.code.val)⌝ ∨
        ⌜err = interface.nil⌝ ∗
          WP (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Execute"))
            (Val #())) {{ v, ∃ e : GoInterface, ⌜v = #e ∧ (e = interface.nil →
              _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins (sint.Z idx).toNat tx =
                true)⌝ }} }} := by
  have hspent : (coins.map _root_.BtcLean.Coin.output).length =
      tx.body.inputs.val.length := by rw [List.length_map, hlen]
  have hsc := _root_.BtcLean.Script.scriptCheck_eq (flagsOf flags) hlen hinp hcoin
  have hpkU : toU8 (ofU8 coin.output.scriptPubKey.code.val) = coin.output.scriptPubKey.code.val :=
    TxscriptCrypto.toU8_ofU8 _
  have hk : SpendKinds (spendParamsOf flags
      ⟨coins.map _root_.BtcLean.Coin.output, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val
      coin.output.scriptPubKey.code.val) := by
    obtain ⟨hv0, hv1⟩ := kinds_of_coin flags
      ⟨coins.map _root_.BtcLean.Coin.output, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val
      inp coin.output hinp (by simp [hcoin]) hnn
    refine ⟨?_, hv0, hv1, hsize⟩
    change (sint.Z idx).toNat < 2 ^ 63
    have h1 : sint.Z idx = idx.toInt := rfl
    have h2 : idx.toInt < 2 ^ 63 := by simpa using BitVec.toInt_lt (x := idx)
    omega
  iintro %Φ Hpre HΦ
  iapply (newEngine_execute_any H pk (ofU8 coin.output.scriptPubKey.code.val) m
    tx idx flags sigCache hashCache amount ii lookup inp _ hspent hagree hpos hinp hsiglen hamount
    hwb (by rw [hpkU]; exact hk)) $$ [$Hpre]
  inext
  iintro %vm %err Hpost
  iapply HΦ
  rw [hpkU]
  icases Hpost with (%Herr | ⟨%Hnil, Hwp⟩)
  · ileft; ipureintro
    refine ⟨Herr.1, ?_⟩
    rcases Herr.2 with ⟨e, he⟩ | hspo
    · left
      rw [hsc, he]; rfl
    · exact Or.inr hspo
  iright
  isplitl []
  · ipureintro; exact Hnil
  ihave Hw := wp_wand $$ Hwp
  iapply Hw
  iintro %v %hv
  obtain ⟨e, hv1, hv2⟩ := hv
  iexists e
  ipureintro
  refine ⟨hv1, fun h => ?_⟩
  have h2 := hv2 h
  rw [hsc]
  revert h2
  cases _root_.BtcLean.Script.verifyScript (flagsOf flags)
    ⟨coins.map _root_.BtcLean.Coin.output, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness (sint.Z idx).toNat) <;>
    simp [_root_.BtcLean.Script.spendVerdict]


end

end Minimal
end Exec
end TxscriptEngine
end Perennial
