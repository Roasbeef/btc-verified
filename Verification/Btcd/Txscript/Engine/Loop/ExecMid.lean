import Txscript.Engine.Loop.ExecStepEnd
import Txscript.Engine.Loop.ExecPos
import Txscript.Engine.Loop.ExecNextRead
import Txscript.Engine.Setup.Views
import Txscript.Engine.Loop.SigCodePre

/-!
  # `Step` inside a script, in the loop state

  `refines_step_mid` is `refines_step_concrete` (`StepOfInv.lean`) in the
  loop state of a spend without a witness program, for a token that is not
  the last of its script: the dispatch refinement comes from a handler table,
  and its precondition (`DispatchCover`) from the loop facts
  (`dispatchCover_legacy`): no policy bit, no witness program and no taproot
  context, the minimal-data flags clear, the data of `OP_0` empty, and, for
  the signature opcodes, the legacy cover with the code separator inside the
  running script (`codeSepInScript_of_count`, `multiSigPre_of_count`). After
  the step the loop facts hold again for the advanced tokenizer
  (`run_of_next`, `StepInv.step`, `step_opcodePosition`).

  Checked claims:
  * `lastData_of_zero`: a token read with opcode `0` carries no data.
  * `failed_next`, `offset_position_next`, `remTok_next`: a `next` that reads
    a token leaves no error, advances the offset and the position, and leaves
    a tokenizing suffix tokenizing.
  * `ite_intro`: an `if` of propositions from its two branches.
  * `StageRel.retok`, `scriptIdx_nonneg`, `execCover_loop`, `pos_next_loop`,
    `posSmall_loop`: facts of the loop state used by `Step`.
  * `loopFacts_step`: the loop facts after a successful step inside a script.
  * `dispatchCover_legacy`: the dispatch precondition in the loop state.
  * `refines_step_mid`: the statement above.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState ownTokenizer isOpcodeTable LittleEndianUint16Spec
  LittleEndianUint32Spec)
open _root_.BtcLean.Script (Context ExecState Opcode ScriptError Token SpendContext)
open _root_.BtcLean.Script.Interpreter (countOpcode dispatch step checkStackSize run)

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState ownExtras extrasRep tokenizerRep)

/-- A token read with opcode `0` carries no data. -/
theorem lastData_of_zero (st : TokenizerState) (hn : st.next.1 = true)
    (hb : Setup.lastByteOf st.next.2 = 0) : st.next.2.lastData = [] := by
  unfold TokenizerState.next at hn hb ⊢
  cases hf : st.failed
  swap
  · simp [hf] at hn
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hn hb ⊢
  cases hr : st.remaining with
  | nil => simp [hr] at hn
  | cons op rest =>
    simp only [hr] at hn hb ⊢
    cases hread : Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) with
    | none => simp [hread] at hn
    | some p =>
      obtain ⟨tok, rest'⟩ := p
      simp only [hread, Setup.lastByteOf, Option.map_some, Option.getD_some] at hb ⊢
      subst hb
      have h0 : UInt8.ofBitVec (0 : w8) = 0 := rfl
      rw [h0] at hread
      unfold Token.read at hread
      have h2 : ((BtcLean.Serialize.decodeBitVecLE 0 (rest.map UInt8.ofBitVec)).bind
          fun x => some (({ opcode := 0, data := [] } : Token), x.2)) = some (tok, rest') := by
        simpa [Token.lengthFieldSize, Token.directPushLength] using hread
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [TokenizerState.lastData]

/-- An `if` of propositions holds when each branch does under its
condition. -/
theorem ite_intro {c : Prop} [Decidable c] {A B : Prop} (ha : c → A) (hb : ¬c → B) :
    if c then A else B := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha h
  · rw [ite_eq_right h]; exact hb h

/-- A `next` that reads a token leaves no sticky error. -/
theorem failed_next (st : TokenizerState) (hf : st.failed = false) (hn : st.next.1 = true) :
    st.next.2.failed = false := by
  unfold TokenizerState.next at hn ⊢
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hn ⊢
  cases hr : st.remaining with
  | nil => simp [hr] at hn
  | cons op rest =>
    simp only [hr] at hn ⊢
    cases hread : Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) with
    | none => simp [hread] at hn
    | some p => simp

/-- A `next` that reads a token moves the offset forward and the position by
one. -/
theorem offset_position_next (st : TokenizerState) (hf : st.failed = false)
    (hn : st.next.1 = true) :
    st.offset + 1 ≤ st.next.2.offset ∧ st.next.2.position = st.position + 1 ∧
      st.next.2.script = st.script := by
  unfold TokenizerState.next at hn ⊢
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hn ⊢
  cases hr : st.remaining with
  | nil => simp [hr] at hn
  | cons op rest =>
    simp only [hr] at hn ⊢
    cases hread : Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) with
    | none => simp [hread] at hn
    | some p =>
      obtain ⟨tok, rest'⟩ := p
      simp only [and_true]
      have hc := Token.read_consumes hread
      have hrem : (st.script.drop st.offset) = op :: rest := hr
      have h1 := congrArg List.length hrem
      have h2 := hc.2.2.2
      simp only [List.length_drop, List.length_cons, List.length_map] at h1 h2
      unfold Token.byteSize at h2
      omega

/-- After a `next` that reads a token, the bytes left of a tokenizing suffix
tokenize. -/
theorem remTok_next (st : TokenizerState) (hf : st.failed = false) (hn : st.next.1 = true)
    (ht : (Token.tokenize (toU8 st.remaining)).isSome = true) :
    (Token.tokenize (toU8 st.next.2.remaining)).isSome = true := by
  unfold TokenizerState.next at hn ⊢
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hn ⊢
  cases hr : st.remaining with
  | nil => simp [hr] at hn
  | cons op rest =>
    simp only [hr] at hn ⊢
    rw [hr] at ht
    cases hread : Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) with
    | none => simp [hread] at hn
    | some p =>
      obtain ⟨tok, rest'⟩ := p
      have hc := Token.read_consumes hread
      have ht2 : (Token.tokenize rest').isSome = true := by
        have : toU8 (op :: rest) = UInt8.ofBitVec op :: rest.map UInt8.ofBitVec := rfl
        rw [this, Token.tokenize_cons, hread] at ht
        simpa using ht
      have hrem : (st.script.drop st.offset) = op :: rest := hr
      have hlen : rest'.length ≤ rest.length := by
        have h2 := hc.2.2.2
        simp only [List.length_cons, List.length_map] at h2
        unfold Token.byteSize at h2; omega
      have hslen : st.script.length = st.offset + rest.length + 1 := by
        have := congrArg List.length hrem
        simp only [List.length_drop, List.length_cons] at this
        omega
      have hsuffix : toU8 (st.script.drop (st.script.length - rest'.length)) = rest' := by
        have h3 : rest' = (UInt8.ofBitVec op :: rest.map UInt8.ofBitVec).drop tok.byteSize :=
          hc.2.2.1
        have h4 : tok.byteSize + rest'.length = rest.length + 1 := by
          have := hc.2.2.2
          simp only [List.length_cons, List.length_map] at this
          exact this
        have h5 : st.script.length - rest'.length = st.offset + tok.byteSize := by omega
        rw [h5, ← List.drop_drop, hrem, h3]
        simp [toU8, List.map_drop]
      simp only [TokenizerState.remaining]
      rw [hsuffix]
      exact ht2

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]

/-- The stage relation does not read the tokenizer. -/
theorem StageRel.retok {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (h : StageRel P stage F ctx BL stInit wInit) (t : TokenizerState) :
    StageRel P stage { F with tok := t } ctx BL stInit wInit :=
  ⟨h.word, h.bip16, h.version, h.dmin, h.amin, h.witness, h.checks, h.witnessEq,
    h.cleanOff, h.policy, h.wpNone, by cases stage <;> exact h.facts, h.ready, h.widx, h.tame,
    h.tapVersion⟩

/-- In the loop state the script index is non-negative. -/
theorem scriptIdx_nonneg {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context} {s : ExecState}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (hf : LoopFacts P stage F ctx s BL stInit wInit) : 0 ≤ sint.Z F.mode.scriptIdx := by
  have h := hf.rel.facts
  cases stage with
  | sig =>
    rw [h.1, show (W64 0) = W64 ((0 : Nat) : Int) from rfl, sint_W64_small 0 (by omega)]
    omega
  | pk _ =>
    rw [h.1, show (W64 1) = W64 ((1 : Nat) : Int) from rfl, sint_W64_small 1 (by omega)]
    omega
  | redeem _ =>
    rw [h.1, show (W64 2) = W64 ((2 : Nat) : Int) from rfl, sint_W64_small 2 (by omega)]
    omega
  | witness => exact h.2.1

/-- In the loop state, MINIMALDATA and CONST_SCRIPTCODE are off. -/
theorem execCover_loop {P : SpendParams} {sc : SpendContext} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context} {s : ExecState}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (hf : LoopFacts P stage F ctx s BL stInit wInit) :
    ExecCover (tokenizerRep GF) (extrasRep GF sc) F :=
  ⟨hf.rel.dmin, by rw [hf.rel.word]; exact hf.rel.policy.constScriptCode⟩

/-- In the loop state, after a `next` that reads a token the tokenizer's
position is the rule's opcode position. -/
theorem pos_next_loop {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context} {s : ExecState}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (hf : LoopFacts P stage F ctx s BL stInit wInit) (hnext : F.tok.next.1 = true) :
    F.tok.next.2.position = (s.opcodePosition : Int) := by
  have h := (offset_position_next F.tok hf.notFailed hnext).2.1
  have := hf.pos
  omega

/-- In the loop state, when `next` reads a token the rule's opcode position
is below `2 ^ 31`. -/
theorem posSmall_loop {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context} {s : ExecState}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (hf : LoopFacts P stage F ctx s BL stInit wInit) (hnext : F.tok.next.1 = true) :
    s.opcodePosition < 2 ^ 31 := by
  have h1 := (offset_position_next F.tok hf.notFailed hnext).1
  have h2 := offset_next_le F.tok hnext
  have := hf.posLe
  have := hf.short
  omega

/-- **The loop facts after a step inside a script.** In the loop state, when
`next` reads a token after which the tokenizer is not done and the rule's
`step` on that token succeeds with `s'`, the loop facts hold of the advanced
frame and `s'`. -/
theorem loopFacts_step {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context} {s s' : ExecState}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (hf : LoopFacts P stage F ctx s BL stInit wInit) (hscript : ctx.script = toU8 F.tok.script)
    (hnext : F.tok.next.1 = true)
    (hndone : (F.tok.next.2.failed ||
      decide (F.tok.next.2.script.length ≤ F.tok.next.2.offset)) = false)
    (hs : step ctx ⟨UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2), toU8 F.tok.next.2.lastData⟩
      F.tok.next.2.offset s = .ok s') :
    LoopFacts P stage { F with tok := F.tok.next.2 } ctx s' BL stInit wInit := by
  have hfn := failed_next F.tok hf.notFailed hnext
  obtain ⟨hoff, hposn, hscr⟩ := offset_position_next F.tok hf.notFailed hnext
  have hlt : F.tok.next.2.offset < F.tok.next.2.script.length := by
    rw [hfn, Bool.false_or, decide_eq_false_iff_not] at hndone
    omega
  have hsp := step_opcodePosition hs
  have hpos := hf.pos
  have hle := hf.posLe
  refine
    { rel := hf.rel.retok _
      runEq := ?_
      verdict := hf.verdict
      inv := hf.inv.step ?_ hs
      pos := ?_
      posLe := ?_
      notFailed := hfn
      short := by simp only; rw [hscr]; exact hf.short
      tokenizes := hf.tokenizes
      viewScript := hf.viewScript
      pending := ?_
      remTok := remTok_next F.tok hf.notFailed hnext hf.remTok
      codeInv := by
        obtain ⟨tail, hrem, hrd, hoff⟩ := read_of_next ctx F.tok hscript hnext
        have h := hf.codeInv
        rw [hrem] at h
        rw [hoff] at hs
        exact CodeInv.step h hrd hs
      fits := fun hb => _root_.BtcLean.Script.Interpreter.step_fits (hf.fits hb) hs }
  · rw [hf.runEq, run_of_next ctx F.tok s hscript hnext, hs]
  · rw [hscript, TxscriptCrypto.length_toU8, ← hscr]
    omega
  · simp only
    rw [hposn, hsp]
    push_cast
    omega
  · simp only
    omega
  · simp only [TokenizerState.remaining]
    intro h
    rw [List.drop_eq_nil_iff] at h
    omega

set_option maxHeartbeats 4000000 in
-- one goal per `if` of `DispatchCover`
/-- **The dispatch precondition in the loop state.** For a spend without a
witness program, after counting the next token's opcode, `DispatchCover`
holds of the advanced frame. -/
theorem dispatchCover_legacy (P : SpendParams) (sc : SpendContext)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
    (stage : Stage) (BL stInit : List (List UInt8)) (wInit : Int)
    (hf : LoopFacts P stage F ctx s BL stInit wInit) (hnw : P.wp = none)
    (hrelF : FrameRel (tokenizerRep GF) (extrasRep GF sc) F ctx)
    (hnext : F.tok.next.1 = true) (hidx : 0 ≤ sint.Z F.mode.scriptIdx)
    (s1 : ExecState)
    (hc : countOpcode ctx (UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2)) s = .ok s1) :
    DispatchCover (tokenizerRep GF) (extrasRep GF sc) (Setup.sigRep sc)
      (Setup.lastByteOf F.tok.next.2).toNat { F with tok := F.tok.next.2 } ctx s1
      F.tok.next.2.lastData := by
  have htap : F.mode.taprootCtx = null := hf.rel.wpNone hnw
  have hwpn : F.mode.witnessProgram = slice.nil := by
    have := hf.rel.witness; rw [hnw] at this; exact this.1
  have hpol : PolicyOff F.mode.flags := by rw [hf.rel.word]; exact hf.rel.policy
  have hdmin : F.mode.dstackMinimal = false := hf.rel.dmin
  have hleg : Sig.LegacySigCover (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx :=
    ⟨htap, hwpn, hpol, hf.viewScript, hidx⟩
  have hcs : Sig.CodeSepInScript (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx s1 :=
    codeSepInScript_of_count hf.inv hc hf.viewScript
  have hms : Sig.MultiSigPre (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx s1 :=
    multiSigPre_of_count hf.inv hc hf.viewScript
  have hsv : ctx.sigVersion = .base := by
    rw [hrelF.sigVersion]; exact Sig.sigVersion_legacy htap hwpn
  have hlf : Sig.LegacyCodeFits (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx s1 :=
    legacyCodeFits_of_count hf.inv hf.codeInv hc hf.viewScript hf.tokenizes (hf.fits hsv).1
      (by rw [hrelF.script, TxscriptCrypto.length_toU8]; exact hf.short)
  have hcs' : Sig.LegacySigPre (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx s1 := And.intro hcs hlf
  have hms' : Sig.MultiSigLegacyPre (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx s1 := And.intro hms hlf
  have hif : IfModeAgrees F.mode := by
    unfold IfModeAgrees MinimalIfStrict
    simp [hwpn, htap]
  unfold DispatchCover
  simp only [ite_apply]
  repeat' refine ite_intro (fun hc => ?_) (fun hc => ?_)
  all_goals first
    | trivial
    | exact ⟨trivial, lastData_of_zero F.tok hnext (by
        apply BitVec.eq_of_toNat_eq; simpa using hc)⟩
    | exact hpol.discourageUpgradableNops
    | exact hdmin
    | exact hif
    | exact ⟨fun _ => hpol.discourageUpgradableNops, fun _ => hdmin⟩
    | exact Or.inl (Or.inl ⟨hleg, hcs'⟩)
    | exact Or.inl (Or.inl ⟨hleg, hms'⟩)
    | exact Or.inr htap

/-- **`Step` inside a script, in the loop state.** For a spend whose engine
recorded no witness program, in the loop state of a stage whose tokenizer
reads a token after which it is not done: with the tokenizer's width specs and
the handler table, `vm.Step()` returns a non-nil error only when the
engine-order verdict is false, and otherwise `(false, nil)` with the loop
state of the same stage. -/
theorem refines_step_mid (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (P : SpendParams) (sc : SpendContext)
    (hnw : P.wp = none) (T : HandlerTable (tokenizerRep GF) (extrasRep GF sc) (Setup.sigRep sc))
    (vm tbl : Loc) (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
    (stage : Stage) (BL stInit : List (List UInt8)) (wInit : Int)
    (hf : LoopFacts P stage F ctx s BL stInit wInit)
    (hnext : F.tok.next.1 = true)
    (hndone : (F.tok.next.2.failed ||
      decide (F.tok.next.2.script.length ≤ F.tok.next.2.offset)) = false) :
    {{ (ownEngine (tokenizerRep GF) (extrasRep GF sc) vm F ctx s ∗
        ownLoopRes P vm tbl stage F BL : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Step")) (Val #()))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
        EndPost P sc vm tbl done err }} := by
  have hidx := scriptIdx_nonneg hf
  iintro %Φ ⟨He, Hres⟩ HΦ
  icases (ownEngine_unfold (tokenizerRep GF) (extrasRep GF sc) vm F ctx s).1 $$ He with
    ⟨Hm, Hds, Has, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  ihave He : ownEngine (tokenizerRep GF) (extrasRep GF sc) vm F ctx s $$
      [Hm Hds Has Hc Hn Hcs Hb Ht Hx]
  · iapply (ownEngine_unfold (tokenizerRep GF) (extrasRep GF sc) vm F ctx s).2
    iframe
    ipureintro; exact Hrel
  have hscript : ctx.script = toU8 F.tok.script := Hrel.script
  iapply (refines_step_concrete le16 le32 sc vm F ctx s hnext hf.short
      (refines_dispatchOpcode_table T _) (execCover_loop hf) hf.inv (pos_next_loop hf hnext)
      (posSmall_loop hf hnext)
      (fun s1 hc => dispatchCover_legacy P sc F ctx s stage BL stInit wInit hf hnw Hrel hnext hidx
        s1 hc)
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

end

end Exec
end TxscriptEngine
end Perennial
