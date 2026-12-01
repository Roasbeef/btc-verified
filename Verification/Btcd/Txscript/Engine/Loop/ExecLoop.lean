import Txscript.Engine.Loop.ExecMid
import Txscript.Engine.Loop.ExecCheckError

/-!
  # `execute` and `Execute` for a spend without a witness program

  `refines_step_loop` is one `Step` from the loop state (`LoopState`): the
  loop facts say the tokenizer reads a token (`next_of_loop`), and
  `refines_step_end` or `refines_step_mid` covers it, by whether the
  tokenizer is done after it. `wpExecuteLoop` is `vm.execute()`: `Step` until
  it reports done or an error, with `LoopState` as the loop invariant, then
  `CheckErrorCondition(true)` (`wpCheckErrorCondition`) on what the last
  step leaves (`ownDone`). `wpExecute` is `vm.Execute()` from `ownReady`
  (the `version` field at 0, a `nil` step callback, and the loop state once
  both are given back): it reads the two fields, then runs `execute`. In
  each case the result is `nil` exactly when the spend's engine-order verdict
  (`SpendParams.verdict`) is true; as Iris triples these are
  partial-correctness statements.

  It assumes the `GetStack` contract, the tokenizer's width specs and the
  handler table (`HandlerTable`), and a spend whose engine recorded no
  witness program (`P.wp = none`).

  Snapshot bodies unfolded: `Engine.execute`, `Engine.Execute`; through their
  triples `Engine.Step`, `Engine.CheckErrorCondition`.

  Checked claims:
  * `next_of_loop`: in the loop state, `next` reads a token.
  * `refines_step_loop`, `wpExecuteLoop`, `wpExecute`: the statements above.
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

attribute [-instance] go.SliceSemantics.composite_literal_slice

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState ownExtras extrasRep tokenizerRep ownElements)

/-- A tokenizer with no error whose remaining bytes are not empty and
tokenize reads a token. -/
theorem next_of_loop (st : TokenizerState) (hf : st.failed = false) (hp : st.remaining ≠ [])
    (ht : (Token.tokenize (toU8 st.remaining)).isSome = true) : st.next.1 = true := by
  unfold TokenizerState.next
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  cases hr : st.remaining with
  | nil => exact absurd hr hp
  | cons op rest =>
    rw [hr] at ht
    have : toU8 (op :: rest) = UInt8.ofBitVec op :: rest.map UInt8.ofBitVec := rfl
    rw [this, Token.tokenize_cons] at ht
    cases hread : Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) with
    | none => simp [hread] at ht
    | some p => simp [hread]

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
variable [txscript.v2.StepInfo.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [FuncUnfold txscript.v2.checkScriptParses [] txscript.v2.checkScriptParses.impl]
variable [FuncUnfold txscript.v2.setStack [] txscript.v2.setStack.impl]

/-- **One `Step` from the loop state.** For a spend whose engine recorded no
witness program, with the `GetStack` contract, the tokenizer's width specs and
the handler table: from the loop state, `vm.Step()` returns a non-nil error
only when the engine-order verdict is false, `(true, nil)` with the verdict
being `CheckErrorCondition(true)`'s decision on the engine it leaves, or
`(false, nil)` with the loop state again. -/
theorem refines_step_loop (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (hgs : Setup.GetStackContract (GF := GF))
    (P : SpendParams) (sc : SpendContext) (hnw : P.wp = none)
    (T : HandlerTable (tokenizerRep GF) (extrasRep GF sc) (Setup.sigRep sc)) (vm tbl : Loc) :
    {{ (LoopState P sc vm tbl : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Step")) (Val #()))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
        EndPost P sc vm tbl done err }} := by
  iintro %Φ HL HΦ
  unfold LoopState
  icases HL with ⟨%F, %ctx, %s, %stage, %BL, %stInit, %wInit, He, Hres, %hf⟩
  have hnext : F.tok.next.1 = true := next_of_loop F.tok hf.notFailed hf.pending hf.remTok
  icases (ownEngine_unfold (tokenizerRep GF) (extrasRep GF sc) vm F ctx s).1 $$ He with
    ⟨Hm, Hds, Has, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  ihave He : ownEngine (tokenizerRep GF) (extrasRep GF sc) vm F ctx s $$
      [Hm Hds Has Hc Hn Hcs Hb Ht Hx]
  · iapply (ownEngine_unfold (tokenizerRep GF) (extrasRep GF sc) vm F ctx s).2
    iframe
    ipureintro; exact Hrel
  cases hd : (F.tok.next.2.failed || decide (F.tok.next.2.script.length ≤ F.tok.next.2.offset))
  · iapply (refines_step_mid le16 le32 P sc hnw T vm tbl F ctx s stage BL stInit wInit hf hnext
      hd) $$ [$He $Hres]
    iexact HΦ
  · iapply (refines_step_end le16 le32 hgs P sc hnw vm tbl F ctx s stage BL stInit wInit hf hnext
      (refines_dispatchOpcode_table T _) (execCover_loop hf)
      (fun s1 hc => dispatchCover_legacy P sc F ctx s stage BL stInit wInit hf hnw Hrel hnext
        (scriptIdx_nonneg hf) s1 hc) hd) $$ [$He $Hres]
    iexact HΦ

/-- **`execute`.** For a spend whose engine recorded no witness program, with
the `GetStack` contract, the tokenizer's width specs and the handler table:
from the loop state, `vm.execute()` returns `nil` exactly when the spend's
engine-order verdict is true. -/
theorem wpExecuteLoop (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (hgs : Setup.GetStackContract (GF := GF))
    (P : SpendParams) (sc : SpendContext) (hnw : P.wp = none)
    (T : HandlerTable (tokenizerRep GF) (extrasRep GF sc) (Setup.sigRep sc)) (vm tbl : Loc) :
    {{ (LoopState P sc vm tbl : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!!
        go!"execute")) (Val #()))
    {{ (err : GoInterface), RET #err; ⌜err = interface.nil ↔ P.verdict = true⌝ }} := by
  wp_start as HL
  wp_auto
  ihave IH : iprop(∃ d : Bool, "done" ∷ done_ptr ↦ d ∗
      "Hst" ∷ (if d then ownDone P vm else LoopState P sc vm tbl)) $$ [done HL]
  · iexists false
    isplitl [done]
    · iexact done
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iexact HL
  wp_for IH
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, _root_.decide_true]
    wp_auto
    wp_apply (refines_step_loop le16 le32 hgs P sc hnw T vm tbl) $$ [$Hst] as %d' %err Hpost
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

/-- What `Execute` reads before `execute` (module header): the `version`
field at 0 and a `nil` `stepCallback`, and the loop state once both are
given back. -/
noncomputable def ownReady (P : SpendParams) (sc : SpendContext) (vm tbl : Loc) : IProp GF :=
  iprop(structFieldRef txscript.v2.Engine go!"version" vm ↦ W16 0 ∗
    structFieldRef txscript.v2.Engine go!"stepCallback" vm ↦ func.nil ∗
    (structFieldRef txscript.v2.Engine go!"version" vm ↦ W16 0 -∗
      structFieldRef txscript.v2.Engine go!"stepCallback" vm ↦ func.nil -∗
      LoopState P sc vm tbl))

/-- **`Execute`.** For a spend whose engine recorded no witness program, with
the `GetStack` contract, the tokenizer's width specs and the handler table:
from `ownReady`, `vm.Execute()` returns `nil` exactly when the spend's
engine-order verdict is true. -/
theorem wpExecute (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (hgs : Setup.GetStackContract (GF := GF))
    (P : SpendParams) (sc : SpendContext) (hnw : P.wp = none)
    (T : HandlerTable (tokenizerRep GF) (extrasRep GF sc) (Setup.sigRep sc)) (vm tbl : Loc) :
    {{ (ownReady P sc vm tbl : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Execute")) (Val #()))
    {{ (err : GoInterface), RET #err; ⌜err = interface.nil ↔ P.verdict = true⌝ }} := by
  wp_start as HR
  unfold ownReady
  icases HR with ⟨Hv, Hcb, Hw⟩
  wp_auto
  ihave HL := Hw $$ Hv Hcb
  wp_apply (wpExecuteLoop le16 le32 hgs P sc hnw T vm tbl) $$ [$HL] as %err %Herr
  try wp_auto
  iapply HΦ
  ipureintro
  exact Herr

end

end Exec
end TxscriptEngine
end Perennial
