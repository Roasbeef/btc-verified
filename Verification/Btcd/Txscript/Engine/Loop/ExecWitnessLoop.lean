import Txscript.Engine.Loop.ExecLoop
import Txscript.Engine.Loop.ExecWitnessMid
import Txscript.Engine.Loop.ExecWitnessStep

/-!
  # `Step`, `execute` and `Execute` for every spend

  The `_any` theorems generalise `refines_step_mid`, `refines_step_loop`,
  `wpExecuteLoop` and `wpExecute` (`ExecMid.lean`, `ExecLoop.lean`) from
  spends without a witness program to every spend: inside a script the
  dispatch precondition comes from `dispatchCover_loop`; at the end of a
  script `Step` is `refines_step_end` without a recorded program and
  `refines_step_end_witness` with one, whose readiness hypotheses come from
  the stage facts (`StageRel.ready`, `StageRel.widx`) and `SpendKinds`.

  `SpendKinds P` is what the witness theorems assume of the spend itself:
  with the spend context's index below `2 ^ 63`, a version 0 program has some
  input counting as version 0 for the hash cache, an unwrapped 32-byte
  version 1 program some input counting as version 1, and the witness's Go
  size is below `2 ^ 30 - 50`. A version 0 witness may hold more than 1,000
  items: the witness script then starts on an over-full stack, which
  `StepInv` admits up to `2 ^ 30 - 4` elements, and the first step's
  stack-size check applies as in the rule.

  Checked claims:
  * `refines_step_mid_any`, `refines_step_loop_any`, `wpExecuteLoop_any`,
    `wpExecute_any`: the statements above, from the loop state (and the
    globals `verifyWitnessProgram` reads).
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptTokenizer (TokenizerState ownTokenizer isOpcodeTable LittleEndianUint16Spec
  LittleEndianUint32Spec)
open _root_.BtcLean.Script (Context ExecState Opcode ScriptError Token SpendContext)
open _root_.BtcLean.Script.Interpreter (countOpcode dispatch step checkStackSize run)

attribute [-instance] go.SliceSemantics.composite_literal_slice

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState ownExtras extrasRep tokenizerRep ownElements)

/-- What the witness theorems assume of the spend itself (module header). -/
structure SpendKinds [GooseExts] (P : SpendParams) : Prop where
  /-- The input index is below `2 ^ 63`. -/
  index : P.sc.index < 2 ^ 63
  /-- A version 0 program: some input counts as version 0. -/
  v0 : ∀ v p, P.wp = some (v, p) → W64 (v : Int) = W64 0 →
    TxscriptSighash.hasV0Inputs P.sc.tx.body P.sc.spentOutputs = true
  /-- An unwrapped 32-byte version 1 program: some input counts as version 1. -/
  v1 : ∀ v p, P.wp = some (v, p) → W64 (v : Int) = W64 1 → p.length = 32 → P.bip16 = false →
    TxscriptSighash.hasV1Inputs P.sc.tx.body P.sc.spentOutputs = true
  /-- The witness's Go size is below `2 ^ 30 - 50`. -/
  size : Setup.goWitnessSize P.witness + 50 < 2 ^ 30

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [chainhash.v2.Hash.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [txscript.v2.controlBlockFields.TypeAssumptions]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]
variable [hash.Hash.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.calcTaprootSignatureHashRaw []
  txscript.v2.calcTaprootSignatureHashRaw.impl]
variable [FuncUnfold txscript.v2.defaultTaprootSighashOptions []
  txscript.v2.defaultTaprootSighashOptions.impl]
variable [FuncUnfold txscript.v2.isValidTaprootSigHash [] txscript.v2.isValidTaprootSigHash.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold wire.v2.WriteOutPoint [] wire.v2.WriteOutPoint.impl]
variable [FuncUnfold txscript.v2.WithAnnex [] txscript.v2.WithAnnex.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold chainhash.v2.HashB [] chainhash.v2.HashB.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.parseTaprootSigAndPubKey []
  txscript.v2.parseTaprootSigAndPubKey.impl]
variable [FuncUnfold txscript.v2.newTaprootSigVerifier [] txscript.v2.newTaprootSigVerifier.impl]
variable [FuncUnfold txscript.v2.verifyTaprootKeySpend [] txscript.v2.verifyTaprootKeySpend.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [FuncUnfold txscript.v2.checkScriptParses [] txscript.v2.checkScriptParses.impl]
variable [FuncUnfold txscript.v2.ScriptHasOpSuccess [] txscript.v2.ScriptHasOpSuccess.impl]
variable [FuncUnfold txscript.v2.setStack [] txscript.v2.setStack.impl]
variable [FuncUnfold txscript.v2.newTaprootExecutionCtx [] txscript.v2.newTaprootExecutionCtx.impl]
variable [FuncUnfold txscript.v2.parseControlBlockFields []
  txscript.v2.parseControlBlockFields.impl]
variable [FuncUnfold txscript.v2.verifyTaprootLeafCommitmentFields []
  txscript.v2.verifyTaprootLeafCommitmentFields.impl]
variable [FuncUnfold txscript.v2.tapscriptRootHash [] txscript.v2.tapscriptRootHash.impl]
variable [FuncUnfold txscript.v2.tapLeafHash [] txscript.v2.tapLeafHash.impl]
variable [FuncUnfold txscript.v2.tapBranchHash [] txscript.v2.tapBranchHash.impl]
variable [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
variable [FuncUnfold scriptcrypto.Sha256 [] scriptcrypto.Sha256.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
variable [FuncUnfold txscript.v2.IsPayToAnchorWitnessProgram []
  txscript.v2.IsPayToAnchorWitnessProgram.impl]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]
variable [txscript.v2.StepInfo.TypeAssumptions]

/-- **`Step` inside a script, for any spend** (module header). -/
theorem refines_step_mid_any (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (P : SpendParams) (hk : SpendKinds P)
    (T : HandlerTable (tokenizerRep GF) (extrasRep GF P.sc) (Setup.sigRep P.sc))
    (vm tbl : Loc) (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
    (stage : Stage) (BL stInit : List (List UInt8)) (wInit : Int)
    (hf : LoopFacts P stage F ctx s BL stInit wInit)
    (hnext : F.tok.next.1 = true)
    (hndone : (F.tok.next.2.failed ||
      decide (F.tok.next.2.script.length ≤ F.tok.next.2.offset)) = false) :
    {{ (ownEngine (tokenizerRep GF) (extrasRep GF P.sc) vm F ctx s ∗
        ownLoopRes P vm tbl stage F BL : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Step")) (Val #()))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
        EndPost P P.sc vm tbl done err }} := by
  have hidx := scriptIdx_nonneg hf
  iintro %Φ ⟨He, Hres⟩ HΦ
  icases (ownEngine_unfold (tokenizerRep GF) (extrasRep GF P.sc) vm F ctx s).1 $$ He with
    ⟨Hm, Hds, Has, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  ihave He : ownEngine (tokenizerRep GF) (extrasRep GF P.sc) vm F ctx s $$
      [Hm Hds Has Hc Hn Hcs Hb Ht Hx]
  · iapply (ownEngine_unfold (tokenizerRep GF) (extrasRep GF P.sc) vm F ctx s).2
    iframe
    ipureintro; exact Hrel
  have hscript : ctx.script = toU8 F.tok.script := Hrel.script
  iapply (refines_step_concrete le16 le32 P.sc vm F ctx s hnext hf.short
      (refines_dispatchOpcode_table T _) (execCover_loop hf) hf.inv (pos_next_loop hf hnext)
      (posSmall_loop hf hnext)
      (fun s1 hc => dispatchCover_loop P P.sc rfl hk.index hk.v0 F ctx s stage BL stInit wInit
        hf Hrel hnext hidx s1 hc)
      hndone) $$ [$He]
  inext
  iintro %done %err Hpost
  cases hst : step ctx ⟨UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2),
      toU8 F.tok.next.2.lastData⟩ F.tok.next.2.offset s with
  | error e =>
    simp only [StepPost]
    icases Hpost with ⟨%Herr, -⟩
    iapply HΦ
    unfold EndPost
    ileft
    ipureintro
    refine ⟨Herr, ?_⟩
    rw [hf.verdict, hf.runEq, run_of_next ctx F.tok s hscript hnext, hst]
    exact cont_error P stage e
  | ok s' =>
    simp only [StepPost]
    icases Hpost with ⟨%Hd, He⟩
    obtain ⟨rfl, rfl⟩ := Hd
    iapply HΦ
    unfold EndPost
    iright
    iright
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    unfold LoopState
    iexists { F with tok := F.tok.next.2 }, ctx, s', stage, BL, stInit, wInit
    isplitl [He]
    · iExactEq He; rfl
    isplitl [Hres]
    · iExactEq Hres; rfl
    ipureintro
    exact loopFacts_step hf hscript hnext hndone hst

/-- **One `Step` from the loop state, for any spend** (module header). -/
theorem refines_step_loop_any (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (hgs : Setup.GetStackContract (GF := GF))
    (C : ScriptCryptoContracts GF) (K : TxscriptSighash.SighashContracts GF)
    (Tv : TxscriptTaproot.TaprootVerifyContracts GF) (SD : Sig.SigDeps GF)
    (TSD : Sig.TapSigDeps GF SD) (W : Setup.WitnessProgramDeps Tv)
    (P : SpendParams) (hk : SpendKinds P)
    (T : HandlerTable (tokenizerRep GF) (extrasRep GF P.sc) (Setup.sigRep P.sc))
    (vm tbl : Loc) (stagL stagB : GoSlice) :
    {{ (LoopState P P.sc vm tbl ∗ Setup.ownWitnessGlobals tbl stagL stagB Tv SD TSD :
        IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Step")) (Val #()))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
        EndPost P P.sc vm tbl done err }} := by
  iintro %Φ ⟨HL, #Hglob⟩ HΦ
  unfold LoopState
  icases HL with ⟨%F, %ctx, %s, %stage, %BL, %stInit, %wInit, He, Hres, %hf⟩
  have hnext : F.tok.next.1 = true := next_of_loop F.tok hf.notFailed hf.pending hf.remTok
  icases (ownEngine_unfold (tokenizerRep GF) (extrasRep GF P.sc) vm F ctx s).1 $$ He with
    ⟨Hm, Hds, Has, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  ihave He : ownEngine (tokenizerRep GF) (extrasRep GF P.sc) vm F ctx s $$
      [Hm Hds Has Hc Hn Hcs Hb Ht Hx]
  · iapply (ownEngine_unfold (tokenizerRep GF) (extrasRep GF P.sc) vm F ctx s).2
    iframe
    ipureintro; exact Hrel
  cases hd : (F.tok.next.2.failed || decide (F.tok.next.2.script.length ≤ F.tok.next.2.offset))
  · iapply (refines_step_mid_any le16 le32 P hk T vm tbl F ctx s stage BL stInit wInit hf hnext
      hd) $$ [$He $Hres]
    iexact HΦ
  · by_cases hnw : P.wp = none
    · iapply (refines_step_end le16 le32 hgs P P.sc hnw vm tbl F ctx s stage BL stInit wInit hf
        hnext (refines_dispatchOpcode_table T _) (execCover_loop hf)
        (fun s1 hc => dispatchCover_legacy P P.sc F ctx s stage BL stInit wInit hf hnw Hrel
          hnext (scriptIdx_nonneg hf) s1 hc) hd) $$ [$He $Hres]
      iexact HΦ
    · obtain ⟨⟨pv, pp⟩, hw⟩ := Option.ne_none_iff_exists'.mp hnw
      obtain ⟨hhc, hprev⟩ := hf.rel.ready hnw
      obtain ⟨hin, hsp, -⟩ := Hrel.checker.2
      have hres : ∃ o, F.extra.prevOutEntries[P.sc.index]? = some (some o) :=
        ⟨_, hprev _ (List.getElem?_eq_getElem (by omega))⟩
      have hwm := hf.rel.witness
      rw [hw] at hwm
      obtain ⟨hwv, hbytes, -⟩ := hwm
      have hkey : Setup.keyPathInputs F.mode.witnessProgramBytes F.mode.witnessVersion
          F.mode.flags F.mode.bip16 → F.extra.sig.hashCache ≠ null ∧
            TxscriptSighash.hasV1Inputs P.sc.tx.body P.sc.spentOutputs = true := by
        rintro ⟨h1, h32, hb, -⟩
        refine ⟨hhc, hk.v1 pv pp hw (hwv.symm.trans h1) ?_ (hf.rel.bip16 ▸ hb)⟩
        rw [hbytes] at h32
        simpa [TxscriptCrypto.ofU8] using h32
      iapply (refines_step_end_witness le16 le32 hgs C K Tv SD TSD W P P.sc hw rfl hf.rel.policy
        hk.size hk.index vm tbl stagL stagB F ctx s stage BL stInit wInit hf hres hkey
        hf.rel.widx hnext (refines_dispatchOpcode_table T _) (execCover_loop hf)
        (fun s1 hc => dispatchCover_loop P P.sc rfl hk.index hk.v0 F ctx s stage BL stInit wInit
          hf Hrel hnext (scriptIdx_nonneg hf) s1 hc) hd) $$ [$He $Hres]
      · iexact Hglob
      iexact HΦ

/-- **`execute`, for any spend** (module header): from the loop state and the
globals, `vm.execute()` returns `nil` exactly when the spend's engine-order
verdict is true. -/
theorem wpExecuteLoop_any (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (hgs : Setup.GetStackContract (GF := GF))
    (C : ScriptCryptoContracts GF) (K : TxscriptSighash.SighashContracts GF)
    (Tv : TxscriptTaproot.TaprootVerifyContracts GF) (SD : Sig.SigDeps GF)
    (TSD : Sig.TapSigDeps GF SD) (W : Setup.WitnessProgramDeps Tv)
    (P : SpendParams) (hk : SpendKinds P)
    (T : HandlerTable (tokenizerRep GF) (extrasRep GF P.sc) (Setup.sigRep P.sc))
    (vm tbl : Loc) (stagL stagB : GoSlice) :
    {{ (LoopState P P.sc vm tbl ∗ Setup.ownWitnessGlobals tbl stagL stagB Tv SD TSD :
        IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!!
        go!"execute")) (Val #()))
    {{ (err : GoInterface), RET #err; ⌜err = interface.nil ↔ P.verdict = true⌝ }} := by
  wp_start as ⟨HL, #Hglob⟩
  wp_auto
  ihave IH : iprop(∃ d : Bool, "done" ∷ done_ptr ↦ d ∗
      "Hst" ∷ (if d then ownDone P vm else LoopState P P.sc vm tbl)) $$ [done HL]
  · iexists false
    isplitl [done]
    · iexact done
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iexact HL
  wp_for IH
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, _root_.decide_true]
    wp_auto
    wp_apply (refines_step_loop_any le16 le32 hgs C K Tv SD TSD W P hk T vm tbl stagL stagB)
      $$ [Hst] as %d' %err Hpost
    · iframe Hst
      iexact Hglob
    unfold EndPost
    icases Hpost with (%Hv | ⟨%Hd, Hdone⟩ | ⟨%Hd, HL⟩)
    · obtain ⟨Herr, Hv⟩ := Hv
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ
      ipureintro
      simp [Hv]
    · obtain ⟨rfl, rfl⟩ := Hd
      wp_auto
      wp_for_post
      iframe
      iexists true
      iframe
      simp only [↓reduceIte]
      iexact Hdone
    · obtain ⟨rfl, rfl⟩ := Hd
      wp_auto
      wp_for_post
      iframe
      iexists false
      iframe
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact HL
  · simp only [Bool.not_true, if_decide_false_eq_true, decide_true, ↓reduceIte]
    wp_auto
    unfold ownDone
    icases Hst with ⟨%m, %scr, %must, %st, Hm, Hscr, Hmust, Hd, %Hv⟩
    wp_apply (wpCheckErrorCondition vm m scr must true st Hv.2) $$ [$Hm $Hscr $Hmust $Hd]
      as %err ⟨-, -, -, -, %Herr⟩
    try wp_auto
    iapply HΦ
    ipureintro
    rw [Hv.1]
    exact Herr

/-- **`Execute`, for any spend** (module header): from `ownReady` and the
globals, `vm.Execute()` returns `nil` exactly when the spend's engine-order
verdict is true. -/
theorem wpExecute_any (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (hgs : Setup.GetStackContract (GF := GF))
    (C : ScriptCryptoContracts GF) (K : TxscriptSighash.SighashContracts GF)
    (Tv : TxscriptTaproot.TaprootVerifyContracts GF) (SD : Sig.SigDeps GF)
    (TSD : Sig.TapSigDeps GF SD) (W : Setup.WitnessProgramDeps Tv)
    (P : SpendParams) (hk : SpendKinds P)
    (T : HandlerTable (tokenizerRep GF) (extrasRep GF P.sc) (Setup.sigRep P.sc))
    (vm tbl : Loc) (stagL stagB : GoSlice) :
    {{ (ownReady P P.sc vm tbl ∗ Setup.ownWitnessGlobals tbl stagL stagB Tv SD TSD :
        IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Execute")) (Val #()))
    {{ (err : GoInterface), RET #err; ⌜err = interface.nil ↔ P.verdict = true⌝ }} := by
  wp_start as ⟨HR, #Hglob⟩
  unfold ownReady
  icases HR with ⟨Hv, Hcb, Hw⟩
  wp_auto
  ihave HL := Hw $$ Hv Hcb
  wp_apply (wpExecuteLoop_any le16 le32 hgs C K Tv SD TSD W P hk T vm tbl stagL stagB)
    $$ [HL] as %err %Herr
  · iframe HL
    iexact Hglob
  try wp_auto
  iapply HΦ
  ipureintro
  exact Herr

end

end Exec
end TxscriptEngine
end Perennial
