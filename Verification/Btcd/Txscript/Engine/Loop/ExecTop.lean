import Txscript.Engine.Loop.ExecWitnessRule
import Txscript.Engine.Loop.ExecHyps
import Txscript.Engine.StdBytesEqual
import Txscript.Engine.Setup.WitnessContractsProved
import Txscript.Engine.Setup.WitnessProgramContractsProved

/-!
  # `NewEngine` then `Execute` against `verifyScript`, without a witness program

  `newEngine_execute` is the script check of the fork for one input, end to
  end, for a spend whose engine records no witness program
  (`recordedProgram … = none`, an explicit hypothesis so that the witness
  case can be added as a second branch): `NewEngine` either returns a
  non-`nil` error, and then the Lean rule `verifyScript` fails the spend; or
  returns `nil` and an engine on which `vm.Execute()` returns `nil` exactly
  when `verifyScript` succeeds. `newEngine_execute_scriptCheck` restates it
  for the rule's `scriptCheck` with coins matching the inputs.

  The proof: `wpNewEngine` (`Setup/NewEngineFull.lean`), then the initial
  loop state from its post (`loopFacts_initial`, `ownReady_of_started`),
  then `wpExecute` (`ExecLoop.lean`) with the handler table of
  `handlerTable_of_proved`, and the engine-order verdict against the rule
  (`goVerify_eq`, `ExecModel.lean`). The hypotheses are the caller facts of
  `wpNewEngine` and one `ExecHyps` value (`ExecHyps.lean`).

  Checked claims:
  * `newEngineContext_eq`: `NewEngine`'s context is the legacy context of the
    first script.
  * `tame_first`: with a recorded program the first script is `Tame`.
  * `loopFacts_initial_any`, `loopFacts_initial`: the loop facts of the
    engine `NewEngine` returns (for any spend, given the readiness of its
    hash cache and entries).
  * `ownReady_of_started_any`, `ownReady_of_started`: what `NewEngine`
    returns gives `ownReady`.
  * `verdict_iff_any`, `verdict_iff`: the engine-order verdict is true exactly when
    `verifyScript` succeeds.
  * `newEngine_execute`, `newEngine_execute_scriptCheck`: the statements
    above.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState isOpcodeTable)
open _root_.BtcLean.Script (Context ExecState SpendContext Token)
open _root_.BtcLean.Script.Interpreter (run)

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState extrasRep tokenizerRep ownElements)

/-- The spend parameters of the flag word `flags`, the spend `sc`, the
scriptSig `sig` and the scriptPubKey `pk`: the input's witness, the P2SH bit
`NewEngine` sets, and the program it records. -/
def spendParamsOf (flags : BitVec 32) (sc : SpendContext) (sig pk : List UInt8) :
    SpendParams where
  word := flags
  sc := sc
  sig := sig
  pk := pk
  witness := sc.tx.inputWitness sc.index
  bip16 := hasFlagBit flags flagBip16 && _root_.BtcLean.Script.isPayToScriptHash pk
  wp := Setup.recordedProgram flags sig pk (!(sc.tx.inputWitness sc.index).isEmpty)

/-- The first stage: the scriptPubKey's on an empty stack for an empty
scriptSig, the scriptSig's otherwise. -/
def firstStage (sig : List UInt8) : Stage := if sig = [] then .pk [] else .sig

/-- `NewEngine`'s context is the legacy context of the first script. -/
theorem newEngineContext_eq (flags : BitVec 32) (sc : SpendContext) (sig pk : List UInt8) :
    Setup.newEngineContext flags sc sig pk =
      (spendParamsOf flags sc sig pk).legacyCtx (Setup.firstScript sig pk) := rfl

/-- With a recorded program, the first script is `Tame`: a push-only scriptSig,
a P2SH scriptPubKey, or a witness program scriptPubKey. -/
theorem tame_first {flags : _root_.BtcLean.Script.Flags} {sig pk : List UInt8}
    {witness : List (List UInt8)} {bip16 : Bool} {wp : Option (Nat × List UInt8)}
    (hc : NewEngineChecks flags sig pk witness bip16 wp) (hwn : wp ≠ none) :
    Tame (Setup.firstScript sig pk) := by
  obtain ⟨⟨v, p⟩, hw⟩ := Option.ne_none_iff_exists'.mp hwn
  subst hw
  unfold Setup.firstScript
  split
  · rename_i hs
    cases hb : bip16
    · rw [hb] at hc
      exact tame_of_pushOnly (isPushOnly_of_witnessProgram (native_of_checks hc).1)
    · have := hc.bip16Eq
      rw [hb] at this
      simp only [Bool.true_eq, Bool.and_eq_true] at this
      exact tame_of_p2sh this.2
  · rename_i hs
    exact tame_of_pushOnly (hc.pushOnly (bip16_of_checks hc hs))

/-- **The loop facts of the engine `NewEngine` returns, for any spend.** For
a frame with `NewEngineFrame`'s facts and every policy bit clear, when, with
a recorded program, the hash cache is not `nil` and the signed input's entry
holds its spent output, the loop facts of the first stage hold in the rule's
initial state. -/
theorem loopFacts_initial_any [GooseExts] {flags : BitVec 32} {sc : SpendContext}
    {sig : List UInt8} {pkBytes : List w8} {sigCache hashCache : Loc} {idx amount : w64}
    {lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut}
    {inp : _root_.BtcLean.TxIn} {F : EngineFrame TokenizerState ExtrasState}
    (hfr : Setup.NewEngineFrame flags sig pkBytes (!(sc.tx.inputWitness sc.index).isEmpty)
      sigCache hashCache idx amount lookup sc.tx inp F)
    (hpol : PolicyOff flags)
    (hready : (spendParamsOf flags sc sig (toU8 pkBytes)).wp ≠ none →
      F.extra.sig.hashCache ≠ null ∧ ∀ o, sc.spentOutputs[sc.index]? = some o →
        F.extra.prevOutEntries[sc.index]? = some (some o)) :
    LoopFacts (spendParamsOf flags sc sig (toU8 pkBytes)) (firstStage sig) F
      (Setup.newEngineContext flags sc sig (toU8 pkBytes)) (ExecState.initial [] 0)
      [sig, toU8 pkBytes] [] 0 := by
  set P := spendParamsOf flags sc sig (toU8 pkBytes) with hP
  have hscr : toU8 F.tok.remaining = Setup.firstScript sig (toU8 pkBytes) := by
    rw [hfr.tok]
    simp only [TokenizerState.remaining, TokenizerState.init, List.drop_zero]
    exact TxscriptCrypto.toU8_ofU8 _
  have hfirst : (Token.tokenize (Setup.firstScript sig (toU8 pkBytes))).isSome = true ∧
      (Setup.firstScript sig (toU8 pkBytes)).length ≤ 10000 := by
    unfold Setup.firstScript
    split
    · exact ⟨hfr.pkChecked.2, hfr.pkChecked.1⟩
    · exact ⟨hfr.sigChecked.2, hfr.sigChecked.1⟩
  have hchecks : NewEngineChecks P.flags P.sig P.pk P.witness P.bip16 P.wp := by
    refine ⟨hfr.sigChecked.1, hfr.pkChecked.1, hfr.sigChecked.2, hfr.pkChecked.2, rfl,
      fun h => hfr.pushOnly (hfr.bip16.trans h), ?_⟩
    change (if hasFlagBit flags flagWitness then _ else _)
    cases hW : hasFlagBit flags flagWitness
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change Setup.recordedProgram _ _ _ _ = none
      unfold Setup.recordedProgram
      simp only [hW, Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      have := hfr.built hW
      rw [hfr.bip16] at this
      exact this
  have hfacts : StageFacts P F (Setup.newEngineContext flags sc sig (toU8 pkBytes))
      [sig, toU8 pkBytes] [] 0 (firstStage sig) := by
    have hidx := hfr.scriptIdx
    by_cases hs : sig = []
    · subst hs
      simp only [firstStage, ↓reduceIte] at hidx ⊢
      refine ⟨hidx, hfr.taprootCtx, rfl, ?_, rfl, rfl, ?_⟩
      · rw [newEngineContext_eq]; simp [Setup.firstScript, hP, spendParamsOf]
      · simp [hP, spendParamsOf, runScript, _root_.BtcLean.Script.Interpreter.run_nil,
          ExecState.initial, Except.map]
    · simp only [firstStage, hs, ↓reduceIte] at hidx ⊢
      refine ⟨hidx, hfr.taprootCtx, hs, rfl, ?_, rfl, rfl⟩
      rw [newEngineContext_eq]; simp [Setup.firstScript, hs, hP, spendParamsOf]
  have hrel : StageRel P (firstStage sig) F (Setup.newEngineContext flags sc sig (toU8 pkBytes))
      [sig, toU8 pkBytes] [] 0 :=
    ⟨hfr.flags, hfr.bip16, hfr.version, hfr.dstackMinimal.trans hpol.minimalData,
      hfr.astackMinimal.trans hpol.minimalData, hfr.witness,
      hchecks, rfl,
      (hpol flagCleanStack (by decide)), hpol, (fun _ => hfr.taprootCtx), hfacts,
      hready, (fun h => by unfold firstStage at h; split at h <;> cases h),
      (fun hwn _ => tame_first hchecks hwn), (fun h => absurd hfr.taprootCtx h)⟩
  refine
    { rel := hrel
      runEq := by rw [hscr]; rfl
      verdict := ?_
      inv := StepInv.initial (by simp) (by norm_num)
      pos := by rw [hfr.tok]; rfl
      posLe := Nat.zero_le _
      notFailed := by rw [hfr.tok]; rfl
      short := ?_
      tokenizes := hfirst.1
      viewScript := by rw [hfr.scriptBytes, TxscriptCrypto.toU8_ofU8]; rfl
      pending := ?_
      remTok := by rw [hscr]; exact hfirst.1
      codeInv := by rw [hscr]; exact CodeInv.initial _ rfl
      fits := fun hb => stateFits_of_facts hfacts hb }
  · rw [newEngineContext_eq]
    by_cases hs : sig = []
    · simp only [firstStage, Setup.firstScript, hs, ↓reduceIte]
      exact verdict_eq_pk P hs
    · simp only [firstStage, Setup.firstScript, hs, ↓reduceIte]
      exact verdict_eq_sig P
  · rw [hfr.tok]
    have h1 : (ofU8 (Setup.firstScript sig (toU8 pkBytes))).length =
        (Setup.firstScript sig (toU8 pkBytes)).length := by simp [TxscriptCrypto.ofU8]
    simp only [TokenizerState.init]
    omega
  · intro h
    apply hfr.nonempty
    rw [← hscr, h]
    rfl

/-- **The loop facts of the engine `NewEngine` returns.** For a frame with
`NewEngineFrame`'s facts, every policy bit clear and no recorded program, the
loop facts of the first stage hold in the rule's initial state. -/
theorem loopFacts_initial [GooseExts] {flags : BitVec 32} {sc : SpendContext}
    {sig : List UInt8} {pkBytes : List w8} {sigCache hashCache : Loc} {idx amount : w64}
    {lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut}
    {inp : _root_.BtcLean.TxIn} {F : EngineFrame TokenizerState ExtrasState}
    (hfr : Setup.NewEngineFrame flags sig pkBytes (!(sc.tx.inputWitness sc.index).isEmpty)
      sigCache hashCache idx amount lookup sc.tx inp F)
    (hpol : PolicyOff flags)
    (hnw : (spendParamsOf flags sc sig (toU8 pkBytes)).wp = none) :
    LoopFacts (spendParamsOf flags sc sig (toU8 pkBytes)) (firstStage sig) F
      (Setup.newEngineContext flags sc sig (toU8 pkBytes)) (ExecState.initial [] 0)
      [sig, toU8 pkBytes] [] 0 :=
  loopFacts_initial_any hfr hpol (fun h => absurd hnw h)

section
variable [GooseExts]
variable [GooseSemantics]
variable [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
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
variable [FuncUnfold chainhash.v2.DoubleHashRaw [] chainhash.v2.DoubleHashRaw.impl]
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
variable [FuncUnfold txscript.v2.isScriptHashScript [] txscript.v2.isScriptHashScript.impl]
variable [FuncUnfold txscript.v2.extractScriptHash [] txscript.v2.extractScriptHash.impl]
variable [FuncUnfold txscript.v2.isWitnessProgramScript [] txscript.v2.isWitnessProgramScript.impl]
variable [FuncUnfold txscript.v2.extractWitnessProgramInfo []
  txscript.v2.extractWitnessProgramInfo.impl]
variable [FuncUnfold txscript.v2.IsSmallInt [] txscript.v2.IsSmallInt.impl]
variable [FuncUnfold txscript.v2.AsSmallInt [] txscript.v2.AsSmallInt.impl]

/-- **What `NewEngine` returns gives `ownReady`, for any spend.** From
`ownStarted` for a frame with `NewEngineFrame`'s facts whose first stage has
the loop facts, and the opcode table, `ownReady` holds for the spend's
parameters. -/
theorem ownReady_of_started_any {flags : BitVec 32} {sc : SpendContext}
    {sig : List UInt8} {pkBytes : List w8} {sigCache hashCache : Loc} {idx amount : w64}
    {lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut}
    {inp : _root_.BtcLean.TxIn} {F : EngineFrame TokenizerState ExtrasState} (vm tbl : Loc)
    (hfr : Setup.NewEngineFrame flags sig pkBytes (!(sc.tx.inputWitness sc.index).isEmpty)
      sigCache hashCache idx amount lookup sc.tx inp F)
    (hf : LoopFacts (spendParamsOf flags sc sig (toU8 pkBytes)) (firstStage sig) F
      (Setup.newEngineContext flags sc sig (toU8 pkBytes)) (ExecState.initial [] 0)
      [sig, toU8 pkBytes] [] 0) :
    (Setup.ownStarted vm sc F (Setup.newEngineContext flags sc sig (toU8 pkBytes)) sig pkBytes ∗
      isOpcodeTable tbl : IProp GF) ⊢
      ownReady (spendParamsOf flags sc sig (toU8 pkBytes)) sc vm tbl := by
  unfold Setup.ownStarted
  rw [hfr.version]
  iintro ⟨⟨Hv, Hcb, Hw, Hcap, ⟨%s1, %s2, %hsl, #H1, #H2⟩, %hpure⟩, #Htbl⟩
  unfold ownReady
  isplitl [Hv]
  · iexact Hv
  isplitl [Hcb]
  · iexact Hcb
  iintro Hv Hcb
  ihave He := Hw $$ Hv Hcb
  unfold LoopState
  iexists F, Setup.newEngineContext flags sc sig (toU8 pkBytes), ExecState.initial [] 0,
    firstStage sig, [sig, toU8 pkBytes], [], 0
  isplitl [He]
  · iexact He
  isplitl [Hcap]
  · unfold ownLoopRes ownScripts
    rw [hsl, hpure.2]
    isplitl []
    · isplitl []
      · ipureintro; rfl
      simp only [List.zip_cons_cons, List.zip_nil_left]
      isplitl []
      · iexact H1
      isplitl []
      · iExactEq H2; simp only [TxscriptCrypto.ofU8_toU8]
      iapply BigSepL.bigSepL_nil.2; itrivial
    isplitl [Hcap]
    · iexact Hcap
    isplitl []
    · iexact Htbl
    isplitl []
    · iexists []
      isplitl []
      · unfold ownElements
        iexists []
        ihave Hn := ownSlice_nil (V := GoSlice) (GF := GF) DFrac.discard
        isplitl [Hn]
        · iexact Hn
        isplitl []
        · ipureintro; rfl
        simp only [List.zip_nil_left]
        iapply BigSepL.bigSepL_nil.2; itrivial
      ipureintro
      intro st0 hst _
      by_cases hs : sig = []
      · simp only [firstStage, hs, ↓reduceIte, Stage.pk.injEq] at hst
        subst hst; rfl
      · simp [firstStage, hs] at hst
    ipureintro; exact hpure.1
  ipureintro; exact hf

/-- **What `NewEngine` returns gives `ownReady`.** From `ownStarted` for a
frame with `NewEngineFrame`'s facts, every policy bit clear and no recorded
program, and the opcode table, `ownReady` holds for the spend's parameters. -/
theorem ownReady_of_started {flags : BitVec 32} {sc : SpendContext}
    {sig : List UInt8} {pkBytes : List w8} {sigCache hashCache : Loc} {idx amount : w64}
    {lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut}
    {inp : _root_.BtcLean.TxIn} {F : EngineFrame TokenizerState ExtrasState} (vm tbl : Loc)
    (hfr : Setup.NewEngineFrame flags sig pkBytes (!(sc.tx.inputWitness sc.index).isEmpty)
      sigCache hashCache idx amount lookup sc.tx inp F)
    (hpol : PolicyOff flags)
    (hnw : (spendParamsOf flags sc sig (toU8 pkBytes)).wp = none) :
    (Setup.ownStarted vm sc F (Setup.newEngineContext flags sc sig (toU8 pkBytes)) sig pkBytes ∗
      isOpcodeTable tbl : IProp GF) ⊢
      ownReady (spendParamsOf flags sc sig (toU8 pkBytes)) sc vm tbl :=
  ownReady_of_started_any vm tbl hfr (loopFacts_initial hfr hpol hnw)

/-- **The engine-order verdict against the rule, for any spend.** When the
first stage has the loop facts, the spend's engine-order verdict is true
exactly when `verifyScript` succeeds. -/
theorem verdict_iff_any {flags : BitVec 32} {sc : SpendContext}
    {sig : List UInt8} {pkBytes : List w8} {F : EngineFrame TokenizerState ExtrasState}
    (hf : LoopFacts (spendParamsOf flags sc sig (toU8 pkBytes)) (firstStage sig) F
      (Setup.newEngineContext flags sc sig (toU8 pkBytes)) (ExecState.initial [] 0)
      [sig, toU8 pkBytes] [] 0) :
    (spendParamsOf flags sc sig (toU8 pkBytes)).verdict = true ↔
      _root_.BtcLean.Script.verifyScript (flagsOf flags) sc sig (toU8 pkBytes)
        (sc.tx.inputWitness sc.index) = .ok () := by
  unfold SpendParams.verdict
  rw [goVerify_eq _ _ _ _ _ _ _ hf.rel.checks]
  change okB (_root_.BtcLean.Script.verifyScript (flagsOf flags) sc sig (toU8 pkBytes)
    (sc.tx.inputWitness sc.index)) = true ↔ _
  cases _root_.BtcLean.Script.verifyScript (flagsOf flags) sc sig (toU8 pkBytes)
    (sc.tx.inputWitness sc.index) <;> simp [okB]

/-- **The engine-order verdict against the rule.** For a frame with
`NewEngineFrame`'s facts and no recorded program, the spend's engine-order
verdict is true exactly when `verifyScript` succeeds. -/
theorem verdict_iff {flags : BitVec 32} {sc : SpendContext}
    {sig : List UInt8} {pkBytes : List w8} {sigCache hashCache : Loc} {idx amount : w64}
    {lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut}
    {inp : _root_.BtcLean.TxIn} {F : EngineFrame TokenizerState ExtrasState}
    (hfr : Setup.NewEngineFrame flags sig pkBytes (!(sc.tx.inputWitness sc.index).isEmpty)
      sigCache hashCache idx amount lookup sc.tx inp F)
    (hpol : PolicyOff flags)
    (hnw : (spendParamsOf flags sc sig (toU8 pkBytes)).wp = none) :
    (spendParamsOf flags sc sig (toU8 pkBytes)).verdict = true ↔
      _root_.BtcLean.Script.verifyScript (flagsOf flags) sc sig (toU8 pkBytes)
        (sc.tx.inputWitness sc.index) = .ok () := by
  have hf := loopFacts_initial hfr hpol hnw
  unfold SpendParams.verdict
  rw [goVerify_eq _ _ _ _ _ _ _ hf.rel.checks]
  change okB (_root_.BtcLean.Script.verifyScript (flagsOf flags) sc sig (toU8 pkBytes)
    (sc.tx.inputWitness sc.index)) = true ↔ _
  cases _root_.BtcLean.Script.verifyScript (flagsOf flags) sc sig (toU8 pkBytes)
    (sc.tx.inputWitness sc.index) <;> simp [okB]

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

/-- **`NewEngine` then `Execute`, without a witness program.** Under the
hypotheses `H` and the caller facts of `wpNewEngine`, for a spend whose engine
records no witness program: `NewEngine` either returns a non-`nil` error, and
then `verifyScript` fails the spend; or returns `nil` and an engine `vm` on
which `vm.Execute()` returns an error value that is `nil` exactly when
`verifyScript` succeeds. -/
theorem newEngine_execute (H : ExecHyps GF)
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
    (hpol : PolicyOff flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hnw : Setup.recordedProgram flags inp.scriptSig.code.val (toU8 pkBytes)
      (!(tx.inputWitness (sint.Z idx).toNat).isEmpty) = none) :
    {{ (TxscriptSighash.ownMsgTx m tx ∗ pk ↦*□ pkBytes ∗
        Setup.FetcherSpec ii lookup ∗ Sig.ownHashCache hashCache tx spent : IProp GF) }}
      (Setup.newEngineCall pk m idx flags sigCache hashCache amount (interface.ok ii))
    {{ (vm : Loc) (err : GoInterface), RET (PairV #vm #err);
        ⌜err ≠ interface.nil ∧ ∃ e, _root_.BtcLean.Script.verifyScript (flagsOf flags)
          ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val (toU8 pkBytes)
          (tx.inputWitness (sint.Z idx).toNat) = .error e⌝ ∨
        ⌜err = interface.nil⌝ ∗
          WP (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Execute"))
            (Val #())) {{ v, ∃ e : GoInterface, ⌜v = #e ∧ (e = interface.nil ↔
              _root_.BtcLean.Script.verifyScript (flagsOf flags)
                ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val (toU8 pkBytes)
                (tx.inputWitness (sint.Z idx).toNat) = .ok ())⌝ }} }} := by
  have le16 := H.deps.littleEndianUint16Spec
  have le32 := H.deps.littleEndianUint32Spec
  have hEqual := bytesEqualContract_proved (GF := GF)
  let tbl := globalAddr txscript.v2.opcodeArray
  iintro %Φ ⟨#Htx, #Hpk, #Hf, #Hhc⟩ HΦ
  ihave #Htbl := H.opcodeTable
  ihave #Hle := H.deps.littleEndian_global
  iapply (Setup.wpNewEngine le16 le32 Setup.isScriptHashScriptContract_holds
    Setup.isWitnessProgramScriptContract_holds Setup.extractWitnessProgramInfoContract_holds
    hEqual H.crypto H.sighash pk pkBytes m tbl tx idx
    flags sigCache hashCache amount ii lookup H.deps.le inp spent hspent hagree hpos hinp
    hsiglen hamount hpol.toMinimal hwb (hpol _ (by decide)) (hpol _ (by decide)))
    $$ [$Htx $Hpk $Htbl $Hf $Hhc $Hle]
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
  ihave HR := ownReady_of_started (sc := ⟨spent, (sint.Z idx).toNat, tx⟩) vm tbl Hfr hpol hnw
    $$ [Hst Htbl]
  · isplitl [Hst]
    · iexact Hst
    · iexact Htbl
  iapply (wpExecute le16 le32 (Setup.getStackContract_holds (GF := GF)) _ _ hnw T vm tbl) $$ [$HR]
  inext
  iintro %e %He
  iexists e
  ipureintro
  exact ⟨rfl, He.trans (verdict_iff (sc := ⟨spent, (sint.Z idx).toNat, tx⟩) Hfr hpol hnw)⟩

/-- **The `scriptCheck` corollary.** With coins matching the inputs one for
one, the spent outputs being the coins' outputs and the scriptPubKey being
coin `i`'s, under the hypotheses of `newEngine_execute`: `NewEngine` either
returns a non-`nil` error, and then `scriptCheck` fails input `i`; or returns
`nil` and an engine on which `vm.Execute()` returns `nil` exactly when
`scriptCheck` accepts input `i`. -/
theorem newEngine_execute_scriptCheck (H : ExecHyps GF)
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
    (hpol : PolicyOff flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hnw : Setup.recordedProgram flags inp.scriptSig.code.val
      coin.output.scriptPubKey.code.val (!(tx.inputWitness (sint.Z idx).toNat).isEmpty) = none) :
    {{ (TxscriptSighash.ownMsgTx m tx ∗ pk ↦*□ ofU8 coin.output.scriptPubKey.code.val ∗
        Setup.FetcherSpec ii lookup ∗
        Sig.ownHashCache hashCache tx (coins.map _root_.BtcLean.Coin.output) : IProp GF) }}
      (Setup.newEngineCall pk m idx flags sigCache hashCache amount (interface.ok ii))
    {{ (vm : Loc) (err : GoInterface), RET (PairV #vm #err);
        ⌜err ≠ interface.nil ∧
          _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins (sint.Z idx).toNat tx =
            false⌝ ∨
        ⌜err = interface.nil⌝ ∗
          WP (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Execute"))
            (Val #())) {{ v, ∃ e : GoInterface, ⌜v = #e ∧ (e = interface.nil ↔
              _root_.BtcLean.Script.scriptCheck (flagsOf flags) coins (sint.Z idx).toNat tx =
                true)⌝ }} }} := by
  have hspent : (coins.map _root_.BtcLean.Coin.output).length =
      tx.body.inputs.val.length := by rw [List.length_map, hlen]
  have hsc := _root_.BtcLean.Script.scriptCheck_eq (flagsOf flags) hlen hinp hcoin
  have hpkU : toU8 (ofU8 coin.output.scriptPubKey.code.val) = coin.output.scriptPubKey.code.val :=
    TxscriptCrypto.toU8_ofU8 _
  iintro %Φ Hpre HΦ
  iapply (newEngine_execute H pk (ofU8 coin.output.scriptPubKey.code.val) m tx idx flags
    sigCache hashCache amount ii lookup inp _ hspent hagree hpos hinp hsiglen hamount hpol hwb
    (by rw [hpkU]; exact hnw)) $$ [$Hpre]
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
  cases _root_.BtcLean.Script.verifyScript (flagsOf flags)
    ⟨coins.map _root_.BtcLean.Coin.output, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness (sint.Z idx).toNat) <;>
    simp [_root_.BtcLean.Script.spendVerdict]

end

end Exec
end TxscriptEngine
end Perennial
