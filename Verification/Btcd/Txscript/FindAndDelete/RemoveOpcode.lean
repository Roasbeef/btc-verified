import Txscript.FindAndDelete.Delete
import Txscript.Tokenizer.Parses
import BtcVerified.Script.Sighash.Legacy

/-!
  # `removeOpcodeRaw` drops the `OP_CODESEPARATOR` tokens

  The fork's `removeOpcodeRaw(script, opcode)` (`txscript/script.go`) returns
  an empty script unchanged; otherwise it walks the script with a
  `ScriptTokenizer` and, at the first token whose opcode is `opcode`,
  allocates `result` (capacity `len(script)`) holding the bytes before it;
  later matching tokens are skipped and every other token after the first
  match is appended. It returns `script` itself when no token matched,
  `result` otherwise. The legacy sighash calls it with `OP_CODESEPARATOR`.

  The Lean rule is `Sighash.removeCodeSeparators`
  (`BtcVerified/Script/Sighash/Legacy.lean`): every token except
  `OP_CODESEPARATOR`, copied verbatim. `wpRemoveOpcodeRaw` proves the two
  equal for `opcode = OP_CODESEPARATOR` on every script that tokenizes
  (`Token.tokenize` succeeds), a named precondition: the loop is related to
  the rule token by token through the tokenizer triples (`wpNext`,
  `next_cases`), and the precondition makes the loop end exactly when the
  script is used up. The other precondition, a script shorter than `2 ^ 31`
  bytes, is the tokenizer representation's (`ownTokenizer`).

  The loop invariant: the tokenizer represents a state over the script with
  the error clear and a suffix that tokenizes; `prevOffset` is its offset;
  the bytes kept (`script[:offset]` while `result` is nil, `result`'s bytes
  after) followed by `removeCodeSeparators` of the suffix are
  `removeCodeSeparators` of the script; once `result` is allocated it is not
  nil and shorter than the offset. That `result` stays non-nil across an
  `append` that adds nothing (a first separator at offset 0) needs the
  capacity, hence `wp_slice_append_cap`.

  Ownership: the script is only read and is owned read-only. The result is
  stated by `ownFindAndDelete`: the script slice itself when nothing is
  removed, otherwise a fresh, fully owned slice, strictly shorter.

  Assumptions beyond the snapshot, all explicit: the opcode table
  (`isOpcodeTable`) and `LittleEndian.Uint16`/`Uint32`, as in the tokenizer
  triples.

  Checked claims:
  * `removeCodeSeparators_cons_some`: a token that reads is dropped when it
    is `OP_CODESEPARATOR` and copied whole otherwise.
  * `ne_nil_of`: a slice with nonzero capacity or positive length is not nil.
  * `wp_slice_append_cap`: `append` onto an owned byte slice, with the fact
    that the result keeps the capacity or is nonempty.
  * `wpRemoveOpcodeRaw`: on a script that tokenizes and is shorter than
    `2 ^ 31` bytes, the translated `removeOpcodeRaw(script, OP_CODESEPARATOR)`
    returns `removeCodeSeparators` of the script.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptFindAndDelete

open TxscriptCrypto _root_.BtcVerified.Script

/-- A token that reads is dropped when it is `OP_CODESEPARATOR` and copied
whole otherwise, before the rest is processed. -/
theorem removeCodeSeparators_cons_some {op : UInt8} {tail rest : List UInt8} {t : Token}
    (h : Token.read op tail = some (t, rest)) :
    Sighash.removeCodeSeparators (op :: tail) =
      (if op = Sighash.opCodeSeparator then [] else (op :: tail).take t.byteSize) ++
        Sighash.removeCodeSeparators rest := by
  rw [Sighash.removeCodeSeparators]
  split
  · rename_i hr; rw [hr] at h; cases h
  · rename_i t' rest' hr
    rw [hr] at h
    cases h
    rfl

/-- A slice with nonzero capacity or positive length is not the nil slice. -/
theorem ne_nil_of [GooseExts] (s : GoSlice) (h : s.cap ≠ 0 ∨ 0 < sint.Z s.len) : s ≠ slice.nil := by
  rintro rfl
  rcases h with h | h
  · exact h rfl
  · exact absurd h (by decide)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- `append(sl, sl2)` onto a fully owned byte slice appends the bytes, and the
result either keeps `sl`'s capacity or is nonempty. -/
theorem wp_slice_append_cap (sl : GoSlice) (vs : List w8) (sl2 : GoSlice) (vs' : List w8)
    (dq : DFrac) :
    {{ (sl ↦* vs ∗ ownSliceCap w8 sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val #(functions go.append [go.byte.SliceType])) (Val #sl)) (Val #sl2))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (vs ++ vs') ∗ ownSliceCap w8 s' (DFrac.own 1) ∗ sl2 ↦*{dq} vs' ∗
        ⌜s'.cap = sl.cap ∨ 0 < sint.Z s'.len⌝ }} := by
  wp_start_folded as ⟨Hs, Hcap, Hs2⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hlen2 := ownSlice_len _ _ _ $$ Hs2
  ihave %Hwf1 := ownSlice_wf _ _ _ $$ Hs
  by_cases hfit : sint.Z sl.len + sint.Z sl2.len ≤ sint.Z sl.cap
  · iapply wp_slice_append_fits sl sl2 _ ⟨Hlen.2, Hlen2.2⟩ hfit
    icases ownSliceCap_split (V := w8) (sl.len + sl2.len) sl $$ [Hcap] with ⟨%vs'', Hs_new, Hcap⟩
    · iframe Hcap; ipureintro; constructor <;> word
    ihave %Hlen3 := ownSlice_len _ _ _ $$ Hs_new
    wp_apply +noauto wp_slice_copy _ _ sl2 vs' dq $$ [Hs_new Hs2] with %n ⟨%Hn, Hs_new, Hs2⟩
    · iframe Hs_new Hs2
    have hd : vs''.length = vs'.length := by
      rw [Hlen3.1]; simp only [slice.slice]; word
    rw [hd, List.take_length, List.drop_of_length_le (l := vs'') (i := vs'.length) (by omega),
      List.append_nil]
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    imodintro
    iapply HΦ
    iframe Hs2
    isplitl [Hs Hs_new]
    · iapply ownSlice_combine sl.len sl _ vs vs' (W64 0) (sl.len + sl2.len)
        ⟨by word, by word, by word, by word⟩ $$ [Hs] Hs_new
      iapply (ownSlice_trivial_slice sl _ vs).1 $$ Hs
    · isplitl
      · iapply ownSliceCap_slice_change_first sl sl.len (W64 0) (sl.len + sl2.len) _
          ⟨by word, by word, by word, by word, by word⟩ $$ Hcap
      · ipureintro; left; simp only [slice.slice]; word
  · iapply wp_slice_append_grow sl sl2 _ ⟨Hlen.2, Hlen2.2⟩ (by omega)
    iintro %nsl %Hoverflow Hnew Hnew_cap
    ihave %Hsl_len := ownSlice_len _ _ _ $$ Hnew
    simp only [List.length_replicate] at Hsl_len
    wp_apply wp_slice_copy nsl _ sl vs (DFrac.own 1) $$ [Hnew Hs] with %n' ⟨%Hn', Hnew, _⟩
    · iframe Hnew Hs
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    icases (ownSlice_slice sl.len (sl.len + sl2.len) nsl _ _ ⟨by word, by word, by word⟩).1 $$ Hnew
      with ⟨Hnew1, Hnew2, _⟩
    wp_apply +noauto wp_slice_copy _ _ sl2 vs' dq $$ [Hnew2 Hs2] with %n'' ⟨%Hn'', Hnew2, Hs2⟩
    · iframe Hnew2 Hs2
    have hN : sint.nat (sl.len + sl2.len) = vs.length + vs'.length := by word
    have ha : (vs.take (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val w8)).length ++
        (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val w8)).drop vs.length).take
          (sint.nat sl.len) = vs := by
      rw [List.length_replicate,
        List.take_of_length_le (l := vs) (i := sint.nat (sl.len + sl2.len)) (by omega),
        show sint.nat sl.len = vs.length from Hlen.1.symm, List.take_left]
    have hb : (subslice (sint.nat sl.len) (sint.nat (sl.len + sl2.len))
        (vs.take (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val w8)).length ++
          (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val w8)).drop vs.length)).length =
        vs'.length := by
      simp only [subslice, List.length_drop, List.length_take, List.length_append,
        List.length_replicate]
      omega
    rw [ha, hb, List.take_length, List.drop_of_length_le (i := vs'.length) (by omega),
      List.append_nil]
    have hnl : nsl.len = sl.len + sl2.len := by word
    have hs : slice.slice nsl w8 (W64 0) (sl.len + sl2.len) = nsl := by
      rw [← hnl]; exact (slice_slice_trivial nsl).symm
    ihave H := ownSlice_combine sl.len nsl _ vs vs' (W64 0) (sl.len + sl2.len)
      ⟨by word, by word, by word, by word⟩ $$ Hnew1 Hnew2
    rw [hs]
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    imodintro
    iapply HΦ
    iframe Hs2 Hnew_cap H
    ipureintro
    right
    rw [hnl]
    word

variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]

/-- Given the fork's opcode table and a read-only script shorter than `2 ^ 31`
bytes that `Token.tokenize` reads whole, the translated
`removeOpcodeRaw(script, OP_CODESEPARATOR)` returns the Lean rule's
`removeCodeSeparators` of the script, owned as `ownFindAndDelete`: the script
slice itself when nothing is removed, otherwise a fresh slice. -/
theorem wpRemoveOpcodeRaw
    [FuncUnfold txscript.v2.removeOpcodeRaw [] txscript.v2.removeOpcodeRaw.impl]
    [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
    [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
    (le16 : TxscriptTokenizer.LittleEndianUint16Spec (GF := GF))
    (le32 : TxscriptTokenizer.LittleEndianUint32Spec (GF := GF)) (tbl : Loc) (sl : GoSlice)
    (script : List w8) (hlen : script.length < 2 ^ 31)
    (htok : (Token.tokenize (toU8 script)).isSome) :
    {{ (TxscriptTokenizer.isOpcodeTable tbl ∗ sl ↦*□ script : IProp GF) }}
      (App (App (Val #(functions txscript.v2.removeOpcodeRaw [])) (Val #sl)) (Val #(W8 0xab)))
    {{ (out : GoSlice), RET #out;
        ownFindAndDelete out sl script (Sighash.removeCodeSeparators (toU8 script)) }} := by
  wp_start as ⟨#Htbl, #Hs⟩
  ihave %Hlen := ownSlice_len $$ Hs
  wp_auto
  wp_if_destruct
  · have h0 : script = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1, Hif]; rfl)
    subst h0
    iapply HΦ
    unfold ownFindAndDelete
    ileft
    ipureintro
    exact ⟨rfl, by simp [Sighash.removeCodeSeparators, toU8]⟩
  have Hne : sl.len ≠ W64 0 := Hif
  have Hn : sint.Z sl.len = script.length := by
    rw [Hlen.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]; omega
  have Hpos : 0 < script.length := by
    rcases Nat.eq_zero_or_pos script.length with h | h
    · exact absurd (by apply BitVec.eq_of_toInt_eq; change sint.Z sl.len = 0; omega) Hif
    · exact h
  wp_apply TxscriptTokenizer.wpMakeScriptTokenizer as %err0 %Herr0
  ihave Htok := TxscriptTokenizer.ownTokenizer_init tokenizer_ptr tbl sl script (W16 0) err0 Herr0
    hlen $$ [$Htbl $Hs $tokenizer]
  ihave IH : iprop(∃ (st : TxscriptTokenizer.TokenizerState) (rs : GoSlice) (kept : List w8),
      "Htok" ∷ TxscriptTokenizer.ownTokenizer tokenizer_ptr st ∗
      "result" ∷ result_ptr ↦ rs ∗ "prevOffset" ∷ prevOffset_ptr ↦ W32 (st.offset : Int) ∗
      "Hres" ∷ (⌜rs = slice.nil ∧ kept = script.take st.offset⌝ ∨
        (rs ↦* kept ∗ ownSliceCap w8 rs (DFrac.own 1) ∗
          ⌜rs ≠ slice.nil ∧ kept.length < st.offset⌝)) ∗
      "%Hinv" ∷ ⌜st.script = script ∧ st.failed = false ∧ st.offset ≤ script.length ∧
        st.rest = (toU8 script).drop st.offset ∧ (Token.tokenize st.rest).isSome ∧
        toU8 kept ++ Sighash.removeCodeSeparators st.rest =
          Sighash.removeCodeSeparators (toU8 script)⌝)
    $$ [Htok result prevOffset]
  · iexists TxscriptTokenizer.TokenizerState.init (W16 0) script, slice.nil, []
    have hz : W32 ((TxscriptTokenizer.TokenizerState.init (W16 0) script).offset : Int) =
        zero_val w32 := rfl
    rw [hz]
    iframe
    isplitl []
    · ileft; ipureintro; simp [TxscriptTokenizer.TokenizerState.init]
    · ipureintro
      simp [TxscriptTokenizer.TokenizerState.init, TxscriptTokenizer.TokenizerState.rest,
        TxscriptTokenizer.TokenizerState.remaining, htok, toU8]
  wp_for IH
  obtain ⟨Hscript, Hf, Hoff, Hrest, Htk, Hrem⟩ := Hinv
  have hw := TxscriptTokenizer.wpNext (GF := GF) le16 le32 tokenizer_ptr st
  rcases TxscriptTokenizer.next_cases st with ⟨hf, hn⟩ | ⟨hf, hr, hn⟩ |
      ⟨hf, op, tail, tok, hr, hread, h1, hf2, hs2, -, hlast, hoff⟩ | ⟨hf, op, tail, hr, hread, hn⟩
  · rw [Hf] at hf; cases hf
  · rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    cleanup_bool_decide
    wp_auto
    have hrm : Sighash.removeCodeSeparators st.rest = [] := by
      rw [hr]; simp [Sighash.removeCodeSeparators]
    rw [hrm, List.append_nil] at Hrem
    have hend : script.length ≤ st.offset := by
      have := congrArg List.length Hrest
      rw [hr] at this
      simp [toU8] at this
      omega
    icases Hres with (%Hnil | ⟨Hr, Hcap, %Hnn⟩)
    · obtain ⟨rfl, Hk⟩ := Hnil
      try wp_auto
      iapply HΦ
      unfold ownFindAndDelete
      ileft
      ipureintro
      refine ⟨rfl, ?_⟩
      rw [← Hrem, Hk, List.take_of_length_le hend]
    · simp only [Hnn.1, decide_false]
      wp_auto
      iapply HΦ
      unfold ownFindAndDelete
      iright
      rw [← Hrem, ofU8_toU8]
      iframe
      ipureintro
      simp only [toU8, List.length_map]
      omega
  · rw [h1] at hw
    wp_apply hw $$ [$Htok] as Htok
    cleanup_bool_decide
    try simp only [eq_self_iff_true, _root_.decide_true, ↓reduceIte]
    wp_auto
    obtain ⟨-, -, hdrop, hsize⟩ := Token.read_consumes hread
    have hlenr : (op :: tail).length = script.length - st.offset := by
      rw [← hr, Hrest]; simp [toU8]
    have hbs : 1 ≤ tok.byteSize := by unfold Token.byteSize; omega
    have hoff' : st.next.2.offset ≤ script.length := by
      rw [hoff]; simp only [List.length_cons] at hsize hlenr; omega
    have hrest' : st.next.2.rest = (toU8 script).drop st.next.2.offset := by
      rw [hdrop, ← hr, Hrest, List.drop_drop, hoff]
    have htk' : (Token.tokenize st.next.2.rest).isSome := by
      rw [hr, Token.tokenize_cons, hread] at Htk
      simpa using Htk
    have hrem' := removeCodeSeparators_cons_some hread
    have htokb : toU8 ((script.drop st.offset).take tok.byteSize) =
        (op :: tail).take tok.byteSize := by
      rw [← hr, Hrest]; simp [toU8, List.map_take, List.map_drop]
    have ho31 : (st.offset : Int) < 2 ^ 31 := by omega
    have ho31' : (st.next.2.offset : Int) < 2 ^ 31 := by omega
    wp_apply TxscriptTokenizer.wpOpcode tokenizer_ptr st.next.2 op.toBitVec _ hlast $$ [$Htok]
      as Htok
    try wp_auto
    icases Hres with (%Hnil | ⟨Hr, Hcap, %Hnn⟩)
    · obtain ⟨rfl, Hk⟩ := Hnil
      wp_if_destruct
      · have hsep : op = Sighash.opCodeSeparator := UInt8.toBitVec_inj.mp (by rw [Hif]; rfl)
        try wp_auto
        wp_apply wp_slice_make3 (V := w8) (W64 0) sl.len ⟨by decide, Hlen.2⟩
          as %rs0 ⟨Hr0, Hcap0, %Hc0⟩
        try wp_auto
        have hpo : sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) = st.offset := by
          rw [TxscriptTokenizer.sint_W32 _ ⟨by omega, ho31⟩,
            TxscriptTokenizer.sint_W64 _ ⟨by omega, by omega⟩]
        ihave %Hwf := ownSlice_wf $$ Hs
        have Hb : 0 ≤ sint.Z (W64 0) ∧
            sint.Z (W64 0) ≤ sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) ∧
            sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) ≤ sint.Z sl.len :=
          ⟨by decide, by rw [hpo]; exact Int.natCast_nonneg _, by omega⟩
        simp only [show 0 ≤ sint.Z (W64 0) ∧
            sint.Z (W64 0) ≤ sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) ∧
            sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) ≤ sint.Z sl.cap from
          ⟨Hb.1, Hb.2.1, by omega⟩, _root_.and_self, ↓reduceIte]
        ihave #Hw := window_discard sl script _ _ Hb $$ Hs
        wp_apply wp_slice_append_cap rs0 _ _ _ DFrac.discard $$ [$Hr0 $Hcap0 $Hw]
          as %rs1 ⟨Hr1, Hcap1, -, %Hc1⟩
        rw [hpo, show sint.Z (W64 0) = 0 from rfl] at *
        simp only [List.replicate_zero, List.nil_append, Int.toNat_zero, List.drop_zero,
          Nat.sub_zero, Int.toNat_natCast] at *
        try wp_auto
        wp_apply TxscriptTokenizer.wpByteIndex tokenizer_ptr st.next.2 $$ [$Htok] as Htok
        try wp_auto
        wp_for_post
        iframe
        iexists st.next.2, rs1, script.take st.offset
        iframe
        isplitl [Hr1 Hcap1]
        · iright
          iframe
          ipureintro
          refine ⟨ne_nil_of _ (Hc1.elim (fun h => Or.inl (by rw [h, Hc0]; exact Hne)) Or.inr), ?_⟩
          simp only [List.length_take, hoff]; omega
        · ipureintro
          refine ⟨by rw [hs2, Hscript], hf2, hoff', hrest', htk', ?_⟩
          rw [hr, hrem'] at Hrem
          rw [Hk] at Hrem
          simp only [hsep, ↓reduceIte, List.nil_append] at Hrem
          exact Hrem
      · have hsep : op ≠ Sighash.opCodeSeparator := fun h => Hif (by rw [h]; rfl)
        try wp_auto
        wp_apply TxscriptTokenizer.wpByteIndex tokenizer_ptr st.next.2 $$ [$Htok] as Htok
        try wp_auto
        wp_for_post
        iframe
        iexists st.next.2, slice.nil, script.take st.next.2.offset
        iframe
        isplitl []
        · ileft; ipureintro; exact ⟨rfl, rfl⟩
        · ipureintro
          refine ⟨by rw [hs2, Hscript], hf2, hoff', hrest', htk', ?_⟩
          rw [hr, hrem'] at Hrem
          simp only [hsep, ↓reduceIte] at Hrem
          rw [Hk, ← htokb] at Hrem
          rw [hoff, List.take_add]
          simpa [toU8, List.map_append, List.append_assoc] using Hrem
    · wp_if_destruct
      · have hsep : op = Sighash.opCodeSeparator := UInt8.toBitVec_inj.mp (by rw [Hif]; rfl)
        try wp_auto
        simp only [Hnn.1, decide_false]
        try wp_auto
        wp_apply TxscriptTokenizer.wpByteIndex tokenizer_ptr st.next.2 $$ [$Htok] as Htok
        try wp_auto
        wp_for_post
        iframe
        iexists st.next.2, rs, kept
        iframe
        isplitl [Hr Hcap]
        · iright; iframe; ipureintro; exact ⟨Hnn.1, by omega⟩
        · ipureintro
          refine ⟨by rw [hs2, Hscript], hf2, hoff', hrest', htk', ?_⟩
          rw [hr, hrem'] at Hrem
          simp only [hsep, ↓reduceIte, List.nil_append] at Hrem
          exact Hrem
      · have hsep : op ≠ Sighash.opCodeSeparator := fun h => Hif (by rw [h]; rfl)
        try wp_auto
        simp only [Hnn.1, decide_false, Bool.not_false]
        try wp_auto
        wp_apply TxscriptTokenizer.wpByteIndex tokenizer_ptr st.next.2 $$ [$Htok] as Htok
        try wp_auto
        have hpo : sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) = st.offset := by
          rw [TxscriptTokenizer.sint_W32 _ ⟨by omega, ho31⟩,
            TxscriptTokenizer.sint_W64 _ ⟨by omega, by omega⟩]
        have hpo' : sint.Z (W64 (sint.Z (W32 (st.next.2.offset : Int)))) = st.next.2.offset := by
          rw [TxscriptTokenizer.sint_W32 _ ⟨by omega, ho31'⟩,
            TxscriptTokenizer.sint_W64 _ ⟨by omega, by omega⟩]
        ihave %Hwf := ownSlice_wf $$ Hs
        have Hb : 0 ≤ sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) ∧
            sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) ≤
              sint.Z (W64 (sint.Z (W32 (st.next.2.offset : Int)))) ∧
            sint.Z (W64 (sint.Z (W32 (st.next.2.offset : Int)))) ≤ sint.Z sl.len := by
          rw [hpo, hpo']; omega
        simp only [show 0 ≤ sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) ∧
            sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) ≤
              sint.Z (W64 (sint.Z (W32 (st.next.2.offset : Int)))) ∧
            sint.Z (W64 (sint.Z (W32 (st.next.2.offset : Int)))) ≤ sint.Z sl.cap from
          ⟨Hb.1, Hb.2.1, by omega⟩, _root_.and_self, ↓reduceIte]
        ihave #Hw := window_discard sl script _ _ Hb $$ Hs
        wp_apply wp_slice_append_cap rs kept _ _ DFrac.discard $$ [$Hr $Hcap $Hw]
          as %rs1 ⟨Hr1, Hcap1, -, -⟩
        ihave %Hl1 := ownSlice_len $$ Hr1
        rw [hpo, hpo'] at *
        simp only [Int.toNat_natCast] at *
        try wp_auto
        wp_apply TxscriptTokenizer.wpByteIndex tokenizer_ptr st.next.2 $$ [$Htok] as Htok
        try wp_auto
        wp_for_post
        iframe
        iexists st.next.2, rs1, kept ++ (script.drop st.offset).take (st.next.2.offset - st.offset)
        iframe
        isplitl [Hr1 Hcap1]
        · iright
          iframe
          ipureintro
          refine ⟨ne_nil_of _ (Or.inr ?_), ?_⟩
          · have : 0 < (kept ++
                (script.drop st.offset).take (st.next.2.offset - st.offset)).length := by
              simp only [List.length_append, List.length_take, List.length_drop]; omega
            have h2 := Hl1.1
            have : sint.nat rs1.len = (sint.Z rs1.len).toNat := rfl
            omega
          · simp only [List.length_append, List.length_take, List.length_drop]; omega
        · ipureintro
          refine ⟨by rw [hs2, Hscript], hf2, hoff', hrest', htk', ?_⟩
          rw [hr, hrem'] at Hrem
          simp only [hsep, ↓reduceIte] at Hrem
          rw [← htokb] at Hrem
          rw [hoff, Nat.add_sub_cancel_left]
          simpa [toU8, List.map_append, List.append_assoc] using Hrem
  · exfalso
    rw [hr, Token.tokenize_cons, hread] at Htk
    simp at Htk

end
end TxscriptFindAndDelete
end Perennial
