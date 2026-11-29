import Txscript.Tokenizer.Next

/-!
  # The `ScriptTokenizer` getters and `MakeScriptTokenizer`

  Each getter of `txscript/tokenizer.go` reads one field of the struct. Against
  `ownTokenizer` they return the matching component of the Lean state and leave
  the predicate intact. `MakeScriptTokenizer` builds the struct value; once it
  is stored in a variable (as the loop clients do), `ownTokenizer_init` turns
  the points-to into the predicate for `TokenizerState.init`, whose sticky
  error is set exactly for a non-zero script version.

  Checked claims:
  * `Err`, `Opcode`, `Data`, `ByteIndex`, `OpcodePosition` and `Script` return
    the error (nil iff no error recorded), the last opcode byte, the last
    payload, the offset, the ordinal and the script.
  * `MakeScriptTokenizer` returns the initial struct with an error that is nil
    iff the version is zero, and that struct represents `TokenizerState.init`.
-/

namespace Perennial.TxscriptTokenizer
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]

omit [txscript.v2.opcode.TypeAssumptions] in
/-- `Err` returns the sticky error, which is nil exactly when no parse error is
recorded, and changes nothing. -/
theorem wpErr (t : Loc) (st : TokenizerState) :
    {{ (ownTokenizer t st : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!! go!"Err"))
        (Val #()))
    {{ (err : GoInterface), RET #err; ownTokenizer t st ∗ ⌜err = interface.nil ↔
        st.failed = false⌝ }} := by
  wp_start as Hown
  unfold ownTokenizer
  icases Hown with ⟨%sl, %tbl, %op, %data, %err, #Htbl, Hs, #Hsl, Hver, Hoff, Hpos, Hop, Hdata,
      Herr, Hlast, %Hwf⟩
  wp_auto
  iapply HΦ
  isplitl
  · iexists sl, tbl, op, data, err
    iframe
    iframe Htbl Hsl
    ipureintro; exact Hwf
  · ipureintro; exact Hwf.1

/-- After a token with opcode byte `b`, `Opcode` returns `b` (read from the
opcode table entry) and changes nothing. -/
theorem wpOpcode (t : Loc) (st : TokenizerState) (b : w8) (d : List w8) (h : st.last = some (b,
    d)) :
    {{ (ownTokenizer t st : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!! go!"Opcode"))
        (Val #()))
    {{ RET #b; ownTokenizer t st }} := by
  wp_start as Hown
  unfold ownTokenizer
  icases Hown with ⟨%sl, %tbl, %op, %data, %err, #Htbl, Hs, #Hsl, Hver, Hoff, Hpos, Hop, Hdata,
      Herr, Hlast, %Hwf⟩
  rw [h]
  unfold ownLastToken
  icases Hlast with ⟨%Hop', #Hd⟩
  subst Hop'
  icases isOpcodeTable_entry tbl b $$ Htbl with ⟨%name, #Hglob, #Hval, #Hname, #Hlength⟩
  wp_auto
  iapply HΦ
  iexists sl, tbl, _, data, err
  iframe
  iframe Htbl Hsl
  isplitl []
  · isplitl []
    · ipureintro; rfl
    · iexact Hd
  · ipureintro; exact Hwf

omit [txscript.v2.opcode.TypeAssumptions] in
/-- `Data` returns a slice holding the last token's payload, read-only
(aliasing the script; nil before any token), and changes nothing. -/
theorem wpData (t : Loc) (st : TokenizerState) :
    {{ (ownTokenizer t st : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!! go!"Data"))
        (Val #()))
    {{ (d : GoSlice), RET #d; ownTokenizer t st ∗ d ↦*□ st.lastData }} := by
  wp_start as Hown
  unfold ownTokenizer
  icases Hown with ⟨%sl, %tbl, %op, %data, %err, #Htbl, Hs, #Hsl, Hver, Hoff, Hpos, Hop, Hdata,
      Herr, Hlast, %Hwf⟩
  wp_auto
  iapply HΦ
  cases hl : st.last with
  | none =>
    unfold ownLastToken
    icases Hlast with %Hnil
    obtain ⟨rfl, rfl⟩ := Hnil
    isplitl
    · iexists sl, tbl, null, slice.nil, err
      iframe
      iframe Htbl Hsl
      isplitl []
      · ipureintro; exact ⟨rfl, rfl⟩
      · ipureintro; exact Hwf
    · rw [show st.lastData = [] by simp [TokenizerState.lastData, hl]]
      iapply ownSlice_nil
  | some p =>
    obtain ⟨b, d⟩ := p
    unfold ownLastToken
    icases Hlast with ⟨%Hop', #Hd⟩
    isplitl
    · iexists sl, tbl, op, data, err
      iframe
      iframe Htbl Hsl
      isplitl []
      · isplitl []
        · ipureintro; exact Hop'
        · iexact Hd
      · ipureintro; exact Hwf
    · rw [show st.lastData = d by simp [TokenizerState.lastData, hl]]
      iexact Hd

omit [txscript.v2.opcode.TypeAssumptions] in
/-- `ByteIndex` returns the offset as an `int32` and changes nothing. -/
theorem wpByteIndex (t : Loc) (st : TokenizerState) :
    {{ (ownTokenizer t st : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!! go!"ByteIndex"))
        (Val #()))
    {{ RET #(W32 (st.offset : Int)); ownTokenizer t st }} := by
  wp_start as Hown
  unfold ownTokenizer
  icases Hown with ⟨%sl, %tbl, %op, %data, %err, #Htbl, Hs, #Hsl, Hver, Hoff, Hpos, Hop, Hdata,
      Herr, Hlast, %Hwf⟩
  wp_auto
  iapply HΦ
  iexists sl, tbl, op, data, err
  iframe
  iframe Htbl Hsl
  ipureintro; exact Hwf

omit [txscript.v2.opcode.TypeAssumptions] in
/-- `OpcodePosition` returns the opcode ordinal as an `int32` and changes
nothing. -/
theorem wpOpcodePosition (t : Loc) (st : TokenizerState) :
    {{ (ownTokenizer t st : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!!
        go!"OpcodePosition"))
        (Val #()))
    {{ RET #(W32 st.position); ownTokenizer t st }} := by
  wp_start as Hown
  unfold ownTokenizer
  icases Hown with ⟨%sl, %tbl, %op, %data, %err, #Htbl, Hs, #Hsl, Hver, Hoff, Hpos, Hop, Hdata,
      Herr, Hlast, %Hwf⟩
  wp_auto
  iapply HΦ
  iexists sl, tbl, op, data, err
  iframe
  iframe Htbl Hsl
  ipureintro; exact Hwf

omit [txscript.v2.opcode.TypeAssumptions] in
/-- `Script` returns a slice holding the whole script, read-only, and changes
nothing. -/
theorem wpScript (t : Loc) (st : TokenizerState) :
    {{ (ownTokenizer t st : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!! go!"Script"))
        (Val #()))
    {{ (s : GoSlice), RET #s; ownTokenizer t st ∗ s ↦*□ st.script }} := by
  wp_start as Hown
  unfold ownTokenizer
  icases Hown with ⟨%sl, %tbl, %op, %data, %err, #Htbl, Hs, #Hsl, Hver, Hoff, Hpos, Hop, Hdata,
      Herr, Hlast, %Hwf⟩
  wp_auto
  iapply HΦ
  isplitl
  · iexists sl, tbl, op, data, err
    iframe
    iframe Htbl Hsl
    ipureintro; exact Hwf
  · iexact Hsl

variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]

omit [txscript.v2.opcode.TypeAssumptions] in
/-- `MakeScriptTokenizer(version, script)` returns the struct with the script
slice, the version, offset zero, ordinal `-1`, no token, and an error that is
nil exactly when the version is zero. -/
theorem wpMakeScriptTokenizer (ver : w16) (sl : GoSlice) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions txscript.v2.MakeScriptTokenizer [])) (Val #ver)) (Val #sl))
    {{ (err : GoInterface), RET #(txscript.v2.ScriptTokenizer.mk sl ver 0 (W32 (-1)) null
          slice.nil err); ⌜err = interface.nil ↔ ver = W16 0⌝ }} := by
  wp_start as Htrue
  wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro
    simp
  · simp only [txscript.v2.ErrUnsupportedScriptVersion]
    wp_apply wpScriptError
    iapply HΦ
    ipureintro
    simp only [interface.mkOk, reduceCtorEq, false_iff]
    exact Hif

omit [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
  [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
  [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
  [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl] in
/-- A `ScriptTokenizer` struct holding what `MakeScriptTokenizer` returns, for a
read-only script `bs` shorter than `2 ^ 31` bytes and the fork's opcode table,
represents `TokenizerState.init version bs`. -/
theorem ownTokenizer_init (t tbl : Loc) (sl : GoSlice) (bs : List w8) (ver : w16)
    (err : GoInterface) (herr : err = interface.nil ↔ ver = W16 0) (hlen : bs.length < 2 ^ 31) :
    (isOpcodeTable tbl ∗ sl ↦*□ bs ∗
      t ↦ txscript.v2.ScriptTokenizer.mk sl ver 0 (W32 (-1)) null slice.nil err : IProp GF) ⊢
      ownTokenizer t (TokenizerState.init ver bs) := by
  iintro ⟨#Htbl, #Hsl, Ht⟩
  iStructNamed Ht
  unfold ownTokenizer
  iexists sl, tbl, null, slice.nil, err
  simp only [TokenizerState.init, Nat.cast_zero, show W32 (0 : Int) = (0 : w32) from rfl]
  iframe
  iframe Htbl Hsl
  isplitl []
  · simp only [ownLastToken]; ipureintro; simp
  · ipureintro
    refine ⟨?_, hlen, by simp, by simp, by simp, by simp⟩
    rw [herr]; simp

end
end Perennial.TxscriptTokenizer
