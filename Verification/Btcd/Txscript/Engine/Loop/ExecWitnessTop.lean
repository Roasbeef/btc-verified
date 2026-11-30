import Txscript.Engine.Loop.ExecTop
import Txscript.Engine.Loop.ExecWitnessLoop

/-!
  # `NewEngine` then `Execute` against `verifyScript`, for every spend

  `newEngine_execute_any` is the fork's script check for one input, end to
  end, for every spend: legacy, P2SH, native and nested witness v0 (P2WPKH,
  P2WSH), Taproot key path and script path, and witness versions without
  rules. `NewEngine` either returns a non-`nil` error, and then the Lean rule
  `verifyScript` fails the spend; or returns `nil` and an engine on which
  `vm.Execute()` returns `nil` exactly when `verifyScript` succeeds.
  `newEngine_execute_any_scriptCheck` restates it for the rule's
  `scriptCheck` with coins matching the inputs.

  The proof is that of `newEngine_execute` (`ExecTop.lean`) with
  `loopFacts_initial_any`, `ownReady_of_started_any`, `wpExecute_any`
  (`ExecWitnessLoop.lean`) and `verdict_iff_any`. Its assumptions:

  * `ExecHyps`, whose witness fields are the callee contracts of
    `verifyWitnessProgram` that are not proved from the snapshot (the Taproot
    verification contracts, `wire.VarIntSerializeSize`, the key path's parse
    checks);
  * the globals `verifyWitnessProgram` reads (`Setup.ownWitnessGlobals`);
  * the caller facts of `wpNewEngine`;
  * a recorded witness program reads as true (`castToBool`);
  * with a recorded program, the hash cache is passed or every previous
    output resolves through the fetcher, and the signed input's resolves;
  * `SpendKinds` of the spend (`ExecWitnessLoop.lean`).

  `ready_of_frame` derives the stage facts' readiness from `NewEngineFrame`
  and the resolution assumption.

  Checked claims:
  * `ready_of_frame`: the statement above.
  * `newEngine_execute_any`, `newEngine_execute_any_scriptCheck`: the
    statements above.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState isOpcodeTable)
open _root_.BtcVerified.Script (Context ExecState SpendContext Token)

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState extrasRep tokenizerRep)

/-- **The readiness of the first stage** (module header). For a frame with
`NewEngineFrame`'s facts over a fetcher agreeing with the spent outputs, when
with a recorded program the hash cache is passed or every previous output
resolves, and the signed input's resolves: with a recorded program the
engine's hash cache is not `nil` and the signed input's entry holds its spent
output. -/
theorem ready_of_frame [GooseExts] {flags : BitVec 32} {sc : SpendContext}
    {sig : List UInt8} {pkBytes : List w8} {sigCache hashCache : Loc} {idx amount : w64}
    {lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut}
    {inp : _root_.BtcVerified.TxIn} {F : EngineFrame TokenizerState ExtrasState}
    (hfr : Setup.NewEngineFrame flags sig pkBytes (!(sc.tx.inputWitness sc.index).isEmpty)
      sigCache hashCache idx amount lookup sc.tx inp F)
    (hk : (sint.Z idx).toNat = sc.index) (hagree : Setup.FetcherAgrees lookup sc.tx sc.spentOutputs)
    (hinp : sc.tx.body.inputs.val[sc.index]? = some inp)
    (hres : Setup.recordedProgram flags sig (toU8 pkBytes)
        (!(sc.tx.inputWitness sc.index).isEmpty) ≠ none →
      (hashCache ≠ null ∨ Setup.AllResolve lookup sc.tx) ∧ (lookup inp.prevout).isSome) :
    (spendParamsOf flags sc sig (toU8 pkBytes)).wp ≠ none →
      F.extra.sig.hashCache ≠ null ∧ ∀ o, sc.spentOutputs[sc.index]? = some o →
        F.extra.prevOutEntries[sc.index]? = some (some o) := by
  intro hwn
  obtain ⟨hcr, hlk⟩ := hres hwn
  refine ⟨?_, ?_⟩
  · by_cases hn : hashCache = null
    · rcases hcr with h | h
      · exact absurd hn h
      · exact hfr.cacheBuilt hwn hn h
    · rw [hfr.hashCache (Or.inr hn)]; exact hn
  · intro o ho
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hlk
    have hs := hagree sc.index inp o' hinp ho'
    rw [ho] at hs
    cases hs
    have hpo := hfr.prevOuts
    rw [hk] at hpo
    rw [hpo, Setup.expectedEntries_signed (Setup.recordedProgram flags sig (toU8 pkBytes)
      (!(sc.tx.inputWitness sc.index).isEmpty)) _ _ _ _ _ hwn hinp, ho']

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

/-- **`NewEngine` then `Execute`, for every spend** (module header). Under the
hypotheses `H`, the caller facts of `wpNewEngine`, a recorded program reading
as true, with a recorded program the cache passed or every previous output
resolving (and the signed input's resolving), and `SpendKinds`: `NewEngine`
either returns a non-`nil` error, and then `verifyScript` fails the spend; or
returns `nil` and an engine `vm` on which `vm.Execute()` returns an error
value that is `nil` exactly when `verifyScript` succeeds. -/
theorem newEngine_execute_any (H : ExecHyps GF)
    (pk : GoSlice) (pkBytes : List w8) (m tbl : Loc) (stagL stagB : GoSlice)
    (tx : _root_.BtcVerified.Tx) (idx : w64) (flags : w32) (sigCache hashCache : Loc)
    (amount : w64) (ii : GoInterfaceOk)
    (lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut)
    (inp : _root_.BtcVerified.TxIn) (spent : List _root_.BtcVerified.TxOut)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hagree : Setup.FetcherAgrees lookup tx spent)
    (hpos : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hsiglen : inp.scriptSig.code.val.length < 2 ^ 31)
    (hamount : amount = (⟨spent, (sint.Z idx).toNat, tx⟩ : SpendContext).amount.toBitVec)
    (hpol : PolicyOff flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hprog : ∀ v p, Setup.recordedProgram flags inp.scriptSig.code.val (toU8 pkBytes)
      (!(tx.inputWitness (sint.Z idx).toNat).isEmpty) = some (v, p) →
      (v = 0 ∨ (v = 1 ∧ p.length = 32 ∧ (hasFlagBit flags flagBip16 &&
        _root_.BtcVerified.Script.isPayToScriptHash (toU8 pkBytes)) = false)) →
        _root_.BtcVerified.Script.castToBool p = true)
    (hres : Setup.recordedProgram flags inp.scriptSig.code.val (toU8 pkBytes)
        (!(tx.inputWitness (sint.Z idx).toNat).isEmpty) ≠ none →
      (hashCache ≠ null ∨ Setup.AllResolve lookup tx) ∧ (lookup inp.prevout).isSome)
    (hkinds : SpendKinds (spendParamsOf flags ⟨spent, (sint.Z idx).toNat, tx⟩
      inp.scriptSig.code.val (toU8 pkBytes))) :
    {{ (TxscriptSighash.ownMsgTx m tx ∗ pk ↦*□ pkBytes ∗
        Setup.ownWitnessGlobals tbl stagL stagB H.taproot H.deps H.tapDeps ∗
        Setup.FetcherSpec ii lookup ∗ Sig.ownHashCache hashCache tx spent : IProp GF) }}
      (Setup.newEngineCall pk m idx flags sigCache hashCache amount (interface.ok ii))
    {{ (vm : Loc) (err : GoInterface), RET (PairV #vm #err);
        ⌜err ≠ interface.nil ∧ ∃ e, _root_.BtcVerified.Script.verifyScript (flagsOf flags)
          ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val (toU8 pkBytes)
          (tx.inputWitness (sint.Z idx).toNat) = .error e⌝ ∨
        ⌜err = interface.nil⌝ ∗
          WP (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Execute"))
            (Val #())) {{ v, ∃ e : GoInterface, ⌜v = #e ∧ (e = interface.nil ↔
              _root_.BtcVerified.Script.verifyScript (flagsOf flags)
                ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val (toU8 pkBytes)
                (tx.inputWitness (sint.Z idx).toNat) = .ok ())⌝ }} }} := by
  have le16 := H.deps.littleEndianUint16Spec
  have le32 := H.deps.littleEndianUint32Spec
  have hEqual := bytesEqualContract_proved (GF := GF)
  iintro %Φ ⟨#Htx, #Hpk, #Hglob, #Hf, #Hhc⟩ HΦ
  ihave #Htbl : (isOpcodeTable tbl : IProp GF) $$ []
  · unfold Setup.ownWitnessGlobals
    icases Hglob with ⟨#H1, -⟩
    iexact H1
  ihave #Hle := H.deps.littleEndian_global
  iapply (Setup.wpNewEngine le16 le32 Setup.isScriptHashScriptContract_holds
    Setup.isWitnessProgramScriptContract_holds Setup.extractWitnessProgramInfoContract_holds
    H.builder H.builderSpec hEqual H.hashEquals H.crypto H.sighash pk pkBytes m tbl tx idx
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
    hEqual H.crypto H.threshold (Setup.lockTimeRep _) H.hashEquals H.deps H.tapDeps H.sighash
    (Setup.sigRep _) (Setup.hashCacheRep _) (Setup.tapSigRep _)
  have hready := ready_of_frame (sc := ⟨spent, (sint.Z idx).toNat, tx⟩) Hfr rfl hagree hinp hres
  have hf := loopFacts_initial_any (sc := ⟨spent, (sint.Z idx).toNat, tx⟩) Hfr hpol hprog hready
  ihave HR := ownReady_of_started_any (sc := ⟨spent, (sint.Z idx).toNat, tx⟩) vm tbl Hfr hf
    $$ [Hst Htbl]
  · isplitl [Hst]
    · iexact Hst
    · iexact Htbl
  have W := Setup.WitnessProgramDeps.ofSnapshot H.taproot le16 le32 hEqual H.getStack
    H.varIntSize H.ops H.schnorrPubKey H.schnorrSig
  iapply (wpExecute_any le16 le32 H.getStack H.crypto H.sighash H.taproot H.deps H.tapDeps W _
    hkinds T vm tbl stagL stagB) $$ [HR]
  · isplitl [HR]
    · iExactEq HR; rfl
    iexact Hglob
  inext
  iintro %e %He
  iexists e
  ipureintro
  exact ⟨rfl, He.trans (verdict_iff_any hf)⟩

/-- **The `scriptCheck` corollary, for every spend.** With coins matching the inputs one for
one, the spent outputs being the coins' outputs and the scriptPubKey being
coin `i`'s, under the hypotheses of `newEngine_execute_any`: `NewEngine` either
returns a non-`nil` error, and then `scriptCheck` fails input `i`; or returns
`nil` and an engine on which `vm.Execute()` returns `nil` exactly when
`scriptCheck` accepts input `i`. -/
theorem newEngine_execute_any_scriptCheck (H : ExecHyps GF)
    (pk : GoSlice) (m tbl : Loc) (stagL stagB : GoSlice) (coins : List _root_.BtcVerified.Coin)
    (tx : _root_.BtcVerified.Tx) (idx : w64) (flags : w32) (sigCache hashCache : Loc)
    (amount : w64) (ii : GoInterfaceOk)
    (lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut)
    (inp : _root_.BtcVerified.TxIn) (coin : _root_.BtcVerified.Coin)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hcoin : coins[(sint.Z idx).toNat]? = some coin)
    (hagree : Setup.FetcherAgrees lookup tx (coins.map _root_.BtcVerified.Coin.output))
    (hpos : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hsiglen : inp.scriptSig.code.val.length < 2 ^ 31)
    (hamount : amount = (⟨coins.map _root_.BtcVerified.Coin.output, (sint.Z idx).toNat, tx⟩ :
      SpendContext).amount.toBitVec)
    (hpol : PolicyOff flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hprog : ∀ v p, Setup.recordedProgram flags inp.scriptSig.code.val
      coin.output.scriptPubKey.code.val (!(tx.inputWitness (sint.Z idx).toNat).isEmpty) =
        some (v, p) →
      (v = 0 ∨ (v = 1 ∧ p.length = 32 ∧ (hasFlagBit flags flagBip16 &&
        _root_.BtcVerified.Script.isPayToScriptHash coin.output.scriptPubKey.code.val) = false)) →
        _root_.BtcVerified.Script.castToBool p = true)
    (hres : Setup.recordedProgram flags inp.scriptSig.code.val
        coin.output.scriptPubKey.code.val (!(tx.inputWitness (sint.Z idx).toNat).isEmpty) ≠ none →
      (hashCache ≠ null ∨ Setup.AllResolve lookup tx) ∧ (lookup inp.prevout).isSome)
    (hkinds : SpendKinds (spendParamsOf flags
      ⟨coins.map _root_.BtcVerified.Coin.output, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val
      coin.output.scriptPubKey.code.val)) :
    {{ (TxscriptSighash.ownMsgTx m tx ∗ pk ↦*□ ofU8 coin.output.scriptPubKey.code.val ∗
        Setup.ownWitnessGlobals tbl stagL stagB H.taproot H.deps H.tapDeps ∗
        Setup.FetcherSpec ii lookup ∗
        Sig.ownHashCache hashCache tx (coins.map _root_.BtcVerified.Coin.output) : IProp GF) }}
      (Setup.newEngineCall pk m idx flags sigCache hashCache amount (interface.ok ii))
    {{ (vm : Loc) (err : GoInterface), RET (PairV #vm #err);
        ⌜err ≠ interface.nil ∧
          _root_.BtcVerified.Script.scriptCheck (flagsOf flags) coins (sint.Z idx).toNat tx =
            false⌝ ∨
        ⌜err = interface.nil⌝ ∗
          WP (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Execute"))
            (Val #())) {{ v, ∃ e : GoInterface, ⌜v = #e ∧ (e = interface.nil ↔
              _root_.BtcVerified.Script.scriptCheck (flagsOf flags) coins (sint.Z idx).toNat tx =
                true)⌝ }} }} := by
  have hspent : (coins.map _root_.BtcVerified.Coin.output).length =
      tx.body.inputs.val.length := by rw [List.length_map, hlen]
  have hsc := _root_.BtcVerified.Script.scriptCheck_eq (flagsOf flags) hlen hinp hcoin
  have hpkU : toU8 (ofU8 coin.output.scriptPubKey.code.val) = coin.output.scriptPubKey.code.val :=
    TxscriptCrypto.toU8_ofU8 _
  iintro %Φ Hpre HΦ
  iapply (newEngine_execute_any H pk (ofU8 coin.output.scriptPubKey.code.val) m tbl stagL stagB
    tx idx flags sigCache hashCache amount ii lookup inp _ hspent hagree hpos hinp hsiglen hamount
    hpol hwb (by rw [hpkU]; exact hprog) (by rw [hpkU]; exact hres)
    (by rw [hpkU]; exact hkinds)) $$ [$Hpre]
  inext
  iintro %vm %err Hpost
  iapply HΦ
  rw [hpkU]
  icases Hpost with (%Herr | ⟨%Hnil, Hwp⟩)
  · ileft; ipureintro
    refine ⟨Herr.1, ?_⟩
    rw [hsc]
    obtain ⟨e, he⟩ := Herr.2
    rw [he]; rfl
  iright
  isplitl []
  · ipureintro; exact Hnil
  ihave Hw := wp_wand $$ Hwp
  iapply Hw
  iintro %v %hv
  obtain ⟨e, hv1, hv2⟩ := hv
  iexists e
  ipureintro
  refine ⟨hv1, hv2.trans ?_⟩
  rw [hsc]
  cases _root_.BtcVerified.Script.verifyScript (flagsOf flags)
    ⟨coins.map _root_.BtcVerified.Coin.output, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness (sint.Z idx).toNat) <;>
    simp [_root_.BtcVerified.Script.spendVerdict]


end

end Exec
end TxscriptEngine
end Perennial
