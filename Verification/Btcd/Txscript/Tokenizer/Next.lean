import Txscript.Tokenizer.State
import TxscriptScriptNum

/-!
  # `ScriptTokenizer.Next` reads one `Token.read` token

  The fork's `Next` (`txscript/tokenizer.go:62`) first asks `Done`: with the
  sticky error set or nothing left it returns false and changes nothing.
  Otherwise it counts one more opcode (`opcodePos++`), looks the next script
  byte up in the opcode table, and branches on the entry's `length`:

  * `length == 1`: no payload; the offset moves by one and `data` is nil;
  * `length > 1` (`OP_DATA_1` to `OP_DATA_75`): a payload of `length - 1`
    bytes, `script[offset+1 : offset+length]`, or a malformed-push error when
    the script is shorter;
  * `length < 0` (`OP_PUSHDATA1/2/4`): a little-endian length field of
    `-length` bytes, read with `script[0]`, `LittleEndian.Uint16` or
    `LittleEndian.Uint32`, then that many payload bytes; an error when the
    field or the payload is truncated, or when a four-byte length is negative
    as an `int32`.

  `TokenizerState.next` is the Lean side, with `Token.read` deciding the
  token. `wpNext` proves the two agree for every state the predicate
  represents, every opcode byte, and both outcomes. The table lookup goes
  through `opcodeLength_cases` (all 256 bytes, `Table.lean`), so each of Go's
  branches meets the matching `Token.read` characterisation. Payload slices
  alias the script, so `data` is owned read-only like the script itself.

  The `int32` offset arithmetic is exact because the predicate bounds the
  script below `2 ^ 31` bytes. The `PUSHDATA4` length is converted from
  `uint32` to `int32`, so a length of `2 ^ 31` or more becomes negative and is
  rejected by `dataLen < 0`; `Token.read` rejects the same lengths because
  they exceed the script. On these inputs the two agree: no finding.

  Since fork commit `c0e786e` the slice bounds are `int` conversions of the
  `int32` offset and length (`t.script[int(t.offset):]`, `data[:int(dataLen)]`),
  so Perennial's own slice rule steps every slice expression; the conversion
  keeps the signed value (`sint_W64_sint_w32`).

  Assumptions beyond the snapshot, all explicit: the opcode table
  (`isOpcodeTable`, inside `ownTokenizer`) and `LittleEndian.Uint16`/`Uint32`
  (`LittleEndianUint16Spec`, `LittleEndianUint32Spec`).

  Checked claims:
  * `TokenizerState.next` in its four cases: sticky error, empty suffix, a
    token read by `Token.read`, a truncated push.
  * `Done` returns whether the error is set or the offset reached the end.
  * `Next` returns `st.next.1` and leaves the tokenizer representing
    `st.next.2`.
-/

namespace Perennial.TxscriptTokenizer
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

open BtcVerified.Script in
/-- With the sticky error set, `next` returns false and keeps the state. -/
theorem next_of_failed (st : TokenizerState) (h : st.failed = true) : st.next = (false, st) := by
  simp [TokenizerState.next, h]

open BtcVerified.Script in
/-- With nothing left to read, `next` returns false and keeps the state. -/
theorem next_of_remaining_nil (st : TokenizerState) (h : st.remaining = []) :
    st.next = (false, st) := by
  unfold TokenizerState.next
  split <;> simp [h]

open BtcVerified.Script in
/-- Without the sticky error, when the suffix is `op :: rest` and `Token.read`
returns `(tok, rest')`, `next` returns true and moves the offset past the token
(to `offset + tok.byteSize`), counts the opcode and records `op` with the
token's payload. -/
theorem next_of_cons_some (st : TokenizerState) (op : w8) (rest : List w8) (tok : Token)
    (rest' : List UInt8) (hf : st.failed = false) (hr : st.remaining = op :: rest)
    (h : Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) = some (tok, rest')) :
    st.next = (true, { st with offset := st.offset + tok.byteSize,
                               position := st.position + 1,
                               last := some (op, tok.data.map UInt8.toBitVec) }) := by
  have count := (Token.read_consumes h).2.2.2
  have hlen : (st.remaining).length = st.script.length - st.offset := by
    simp [TokenizerState.remaining]
  rw [hr] at hlen
  simp only [List.length_cons, List.length_map] at count hlen
  unfold TokenizerState.next
  rw [hf, hr]
  simp only [Bool.false_eq_true, ↓reduceIte, h, Prod.mk.injEq, true_and]
  congr 1
  omega

open BtcVerified.Script in
/-- Without the sticky error, when the suffix is `op :: rest` and `Token.read`
fails, `next` returns false, counts the opcode and sets the sticky error,
keeping the offset and the last token. -/
theorem next_of_cons_none (st : TokenizerState) (op : w8) (rest : List w8)
    (hf : st.failed = false) (hr : st.remaining = op :: rest)
    (h : Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) = none) :
    st.next = (false, { st with position := st.position + 1, failed := true }) := by
  unfold TokenizerState.next
  rw [hf, hr]
  simp only [Bool.false_eq_true, ↓reduceIte, h]

/-- `next` at a nonempty suffix, phrased by the byte at the offset: a
successful `Token.read` of the bytes after it gives the new offset as the
script length minus the unread bytes. -/
theorem next_of_read_some (st : TokenizerState) (b : w8) (tok : BtcVerified.Script.Token)
    (tail : List UInt8) (hf : st.failed = false) (hb : st.script[st.offset]? = some b)
    (h : BtcVerified.Script.Token.read (UInt8.ofBitVec b)
      ((st.script.drop (st.offset + 1)).map UInt8.ofBitVec) = some (tok, tail)) :
    st.next = (true, { st with offset := st.script.length - tail.length,
                               position := st.position + 1,
                               last := some (b, tok.data.map UInt8.toBitVec) }) := by
  have hlt : st.offset < st.script.length := (List.getElem?_eq_some_iff.mp hb).1
  have hr : st.remaining = b :: st.script.drop (st.offset + 1) := by
    unfold TokenizerState.remaining
    rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.mp hb).2]
  unfold TokenizerState.next
  rw [hf, hr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [h]

/-- `next` at a nonempty suffix, phrased by the byte at the offset: a failed
`Token.read` sets the sticky error. -/
theorem next_of_read_none (st : TokenizerState) (b : w8) (hf : st.failed = false)
    (hb : st.script[st.offset]? = some b)
    (h : BtcVerified.Script.Token.read (UInt8.ofBitVec b)
      ((st.script.drop (st.offset + 1)).map UInt8.ofBitVec) = none) :
    st.next = (false, { st with position := st.position + 1, failed := true }) := by
  have hlt : st.offset < st.script.length := (List.getElem?_eq_some_iff.mp hb).1
  have hr : st.remaining = b :: st.script.drop (st.offset + 1) := by
    unfold TokenizerState.remaining
    rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.mp hb).2]
  unfold TokenizerState.next
  rw [hf, hr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [h]

/-- When `Done` holds (the error is set or the offset reached the end), `next`
returns false and keeps the state. -/
theorem next_of_done (st : TokenizerState)
    (h : (st.failed || decide (st.script.length ≤ st.offset)) = true) : st.next = (false, st) := by
  unfold TokenizerState.next
  by_cases hf : st.failed = true
  · simp [hf]
  · have hle : st.script.length ≤ st.offset := by simp_all
    have : st.remaining = [] := List.drop_eq_nil_of_le hle
    simp [hf, this]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]

omit [txscript.v2.opcode.TypeAssumptions] in
/-- `Done` on a represented tokenizer returns whether the sticky error is set
or the offset reached the end of the script, and changes nothing. -/
theorem wpDone (t : Loc) (st : TokenizerState) :
    {{ (ownTokenizer t st : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!! go!"Done"))
        (Val #()))
    {{ RET #(st.failed || decide (st.script.length ≤ st.offset)); ownTokenizer t st }} := by
  wp_start as Hown
  unfold ownTokenizer
  icases Hown with ⟨%sl, %tbl, %op, %data, %err, #Htbl, Hs, #Hsl, Hver, Hoff, Hpos, Hop, Hdata,
      Herr, Hlast, %Hwf⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  obtain ⟨Herr, Hbound, Hoff, Hp1, Hp2⟩ := Hwf
  cases err <;> wp_auto
  · have hf : st.failed = true := by
      cases h : st.failed
      · exact absurd (Herr.mpr h) (by simp)
      · rfl
    rw [hf, Bool.true_or]
    iapply HΦ
    iexists sl, tbl, op, data, _
    iframe
    iframe Htbl Hsl
    ipureintro
    exact ⟨Herr, Hbound, Hoff, Hp1, Hp2⟩
  · have hf : st.failed = false := Herr.mp rfl
    have key : decide (sint.Z (W32 (sint.Z sl.len)) ≤ sint.Z (W32 (st.offset : Int))) =
        (st.failed || decide (st.script.length ≤ st.offset)) := by
      rw [hf, Bool.false_or]
      congr 1
      apply propext
      have h1 : sint.Z (W32 (sint.Z sl.len)) = st.script.length := by word
      have h2 : sint.Z (W32 (st.offset : Int)) = st.offset := by word
      rw [h1, h2]
      omega
    rw [key]
    iapply HΦ
    iexists sl, tbl, op, data, _
    iframe
    iframe Htbl Hsl
    ipureintro
    exact ⟨Herr, Hbound, Hoff, Hp1, Hp2⟩

variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

-- The proof walks all five opcode classes of the translated `Next` in one declaration.
set_option maxHeartbeats 1600000 in
/-- `Next` on a represented tokenizer returns `st.next.1` and leaves it
representing `st.next.2`: unchanged when the error is set or nothing remains;
otherwise one `Token.read` token is consumed (true) or the sticky error is set
(false). Given the `LittleEndian` width specs for `OP_PUSHDATA2/4`. -/
theorem wpNext (le16 : LittleEndianUint16Spec (GF := GF)) (le32 : LittleEndianUint32Spec (GF := GF))
    (t : Loc) (st : TokenizerState) :
    {{ (ownTokenizer t st : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!! go!"Next"))
        (Val #()))
    {{ RET #(st.next.1); ownTokenizer t st.next.2 }} := by
  wp_start as Hown
  wp_auto
  wp_apply wpDone t st $$ [$Hown] as Hown
  cases hd : (st.failed || decide (st.script.length ≤ st.offset))
  swap
  · wp_auto
    rw [next_of_done st hd]
    iapply HΦ $$ Hown
  unfold ownTokenizer
  icases Hown with ⟨%sl, %tbl, %op, %data, %err, #Htbl, Hs, #Hsl, Hver, Hoff, Hpos, Hop, Hdata,
      Herr, Hlast, %Hwf⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  obtain ⟨Herr, Hbound, Hoff, Hp1, Hp2⟩ := Hwf
  have hf : st.failed = false := by
    cases h : st.failed
    · rfl
    · rw [h] at hd; simp at hd
  have hlt : st.offset < st.script.length := by simp at hd; omega
  have Hp3 := Hp2.2 hf
  have hpos : W32 st.position + W32 1 = W32 (st.position + 1) := by word
  obtain ⟨b, hb⟩ : ∃ b, st.script[st.offset]? = some b := ⟨_, List.getElem?_eq_getElem hlt⟩
  icases isOpcodeTable_entry tbl b $$ Htbl with ⟨%name, #Hglob, #Hval, #Hname, #Hlength⟩
  wp_auto
  have Hidx : sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) = st.offset := by word
  have Hib : 0 ≤ sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) ∧
      sint.Z (W64 (sint.Z (W32 (st.offset : Int)))) < sint.Z sl.len := by
    have HlenZ : (st.script.length : Int) = sint.Z sl.len := by word
    omega
  simp only [Hib, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index sl _ st.script DFrac.discard b Hib.1 $$ [Hsl] with Hsl0
  · iframe Hsl; ipureintro; rw [Hidx]; simpa using hb
  have Hb256 : sint.Z (W64 (uint.Z b)) = uint.Z b := by word
  have Hbr : 0 ≤ uint.Z b ∧ uint.Z b < 256 := ⟨by word, by word⟩
  simp only [Hb256, Hbr, _root_.and_self, ↓reduceIte]
  rcases opcodeLength_cases b.toNat b.isLt with ⟨hL, -⟩ | ⟨hL, h1, h2⟩ | ⟨h0, hL⟩ | ⟨h0, hL⟩ |
    ⟨h0, hL⟩
  · rw [hL]
    wp_auto
    have hread := read_of_opcodeLength_eq_one b ((st.script.drop (st.offset + 1))) hL
    rw [next_of_read_some st b _ _ hf hb hread]
    iapply HΦ
    iexists sl, tbl, _, _, err
    have hoff : W32 (st.offset : Int) + W32 1 =
        W32 ((st.script.length - ((st.script.drop (st.offset +
            1)).map UInt8.ofBitVec).length : Nat) : Int) := by
      simp only [List.length_map, List.length_drop]
      rw [show st.script.length - (st.script.length - (st.offset + 1)) = st.offset + 1 by omega]
      word
    simp only [← hoff, ← hpos, List.map_nil]
    iframe
    iframe Htbl
    isplitl []
    · simp only [ownLastToken]
      isplitl []
      · ipureintro; trivial
      · iapply ownSlice_nil
    · ipureintro
      simp only [TokenizerState.WellFormed, List.length_map, List.length_drop]
      refine ⟨Herr, Hbound, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · rw [hL]
    wp_auto
    wp_if_destruct
    · 
      exact absurd ((W64_inj ((b.toNat : Int) + 1) 1 ⟨by omega, by omega⟩ ⟨by omega,
          by omega⟩).mp (by simpa using Hif)) (by omega)
    have hS1 : sint.Z (W64 1) = 1 := rfl
    have hSL : sint.Z (W64 ((b.toNat : Int) + 1)) = b.toNat + 1 := sint_W64 _ ⟨by omega, by omega⟩
    simp only [hS1, hSL]
    wp_if_destruct
    swap
    · exfalso; simp at Hif; omega
    ihave %Hcap := ownSlice_wf $$ Hsl
    have HlenZ : (st.script.length : Int) = sint.Z sl.len := by word
    have HoffZ : sint.Z (W32 (st.offset : Int)) = st.offset := sint_W32 _ ⟨by omega, by omega⟩
    have Hsb : 0 ≤ sint.Z (W32 (st.offset : Int)) ∧ sint.Z (W32 (st.offset : Int)) ≤ sint.Z sl.len ∧
        sint.Z sl.len ≤ sint.Z sl.cap := ⟨by omega, by omega, Hcap.2⟩
    simp only [sint_W64_sint_w32, Hsb, _root_.and_self, ↓reduceIte]
    wp_auto
    simp only [HoffZ]
    have HremZ : sint.Z (sl.len - W64 (st.offset : Int)) = st.script.length - st.offset := by word
    simp only [HremZ]
    have hread := read_of_one_lt_opcodeLength b (st.script.drop (st.offset + 1)) (by omega)
    simp only [hL, show ((b.toNat : Int) + 1 - 1).toNat = b.toNat by omega,
      List.length_drop] at hread
    wp_if_destruct
    · -- The push runs past the end of the script.
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hread
      rw [next_of_read_none st b hf hb hread]
      wp_apply wpScriptError
      iapply HΦ
      iexists sl, tbl, op, data, _
      simp only [← hpos]
      iframe
      iframe Htbl
      ipureintro
      simp only [TokenizerState.WellFormed]
      refine ⟨⟨by simp [interface.mkOk], by simp⟩, Hbound, Hoff, by omega, by omega, by simp⟩
    · -- The push fits: take its payload, aliasing the script.
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hread
      rw [next_of_read_some st b _ _ hf hb hread]
      have Hdb : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z (W64 ((b.toNat : Int) + 1)) ∧
          sint.Z (W64 ((b.toNat : Int) + 1)) ≤ sint.Z (sl.cap - W64 (st.offset : Int)) := by
        refine ⟨by omega, by omega, ?_⟩
        rw [hSL]
        have : sint.Z (sl.cap - W64 (st.offset : Int)) = sint.Z sl.cap - st.offset := by word
        omega
      simp only [Hdb, _root_.and_self, ↓reduceIte]
      wp_auto
      have Hnest := slice_slice (V := w8) sl (W64 (st.offset : Int)) sl.len (W64 1)
        (W64 ((b.toNat : Int) + 1)) ⟨by rw [sint_W64 _ ⟨by omega, by omega⟩]; omega,
          by rw [sint_W64 _ ⟨by omega, by omega⟩]; omega⟩
      rw [Hnest]
      have Hlo : sint.Z (W64 (st.offset : Int) + W64 1) = st.offset + 1 := by word
      have Hhi : sint.Z (W64 (st.offset : Int) + W64 ((b.toNat : Int) + 1)) =
          st.offset + (b.toNat + 1) := by word
      ihave #Hpayload := ownSlice_slice_discard sl st.script (W64 (st.offset : Int) + W64 1)
        (W64 (st.offset : Int) + W64 ((b.toNat : Int) + 1))
        ⟨by omega, by omega, by omega⟩ $$ Hsl
      iapply HΦ
      iexists sl, tbl, _, _, err
      simp only [← hpos]
      have hoff : W32 (st.offset : Int) + W32 (sint.Z (W64 ((b.toNat : Int) + 1))) =
          W32 ((st.script.length - ((List.drop b.toNat (st.script.drop (st.offset + 1))).map
            UInt8.ofBitVec).length : Nat) : Int) := by
        rw [hSL]
        simp only [List.length_map, List.length_drop]
        rw [show st.script.length - (st.script.length - (st.offset + 1) - b.toNat) =
          st.offset + 1 + b.toNat by omega]
        word
      rw [← hoff]
      have hsub : subslice (sint.nat (W64 (st.offset : Int) + W64 1))
          (sint.nat (W64 (st.offset : Int) + W64 ((b.toNat : Int) + 1))) st.script =
          (st.script.drop (st.offset + 1)).take b.toNat := by
        have e1 : sint.nat (W64 (st.offset : Int) + W64 1) = st.offset + 1 := by
          word
        have e2 : sint.nat (W64 (st.offset : Int) + W64 ((b.toNat : Int) + 1)) =
            st.offset + 1 + b.toNat := by
          word
        rw [e1, e2, subslice, List.drop_take]
        congr 1; omega
      rw [hsub]
      simp only [List.map_map, Function.comp_def, List.map_id']
      iframe
      iframe Htbl
      isplitl []
      · simp only [ownLastToken]
        isplitl []
        · ipureintro; trivial
        · iexact Hpayload
      · ipureintro
        simp only [TokenizerState.WellFormed, List.length_map, List.length_drop]
        refine ⟨Herr, Hbound, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · rw [hL]
    wp_auto
    ihave %Hcap := ownSlice_wf $$ Hsl
    have HlenZ : (st.script.length : Int) = sint.Z sl.len := by word
    -- The low bound `int(t.offset) + 1`, an `int`.
    have Hlow : W64 (sint.Z (W32 (st.offset : Int))) + W64 1 = W64 ((st.offset : Int) + 1) := by
      rw [sint_W32 _ ⟨by omega, by omega⟩]; word
    have Hoff1 : sint.Z (W64 ((st.offset : Int) + 1)) = st.offset + 1 :=
      sint_W64 _ ⟨by omega, by omega⟩
    have Hsb : 0 ≤ sint.Z (W64 ((st.offset : Int) + 1)) ∧
        sint.Z (W64 ((st.offset : Int) + 1)) ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap :=
      ⟨by omega, by omega, Hcap.2⟩
    simp only [Hlow, Hsb, _root_.and_self, ↓reduceIte]
    wp_auto
    have HremZ : sint.Z (sl.len - W64 ((st.offset : Int) + 1)) = st.script.length - (st.offset +
        1) := by
      word
    have hneg : sint.Z (-W64 (-1)) = 1 := rfl
    simp only [HremZ, hneg]
    have hread := read_of_opcodeLength_neg b (st.script.drop (st.offset + 1)) (by omega)
    simp only [hL, show (-(-1 : Int)).toNat = 1 from rfl, List.length_drop] at hread
    wp_if_destruct
    · -- No length byte.
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hread
      rw [next_of_read_none st b hf hb hread]
      wp_apply wpScriptError
      iapply HΦ
      iexists sl, tbl, op, data, _
      simp only [← hpos]
      iframe
      iframe Htbl
      ipureintro
      simp only [TokenizerState.WellFormed]
      refine ⟨⟨by simp [interface.mkOk], by simp⟩, Hbound, Hoff, by omega, by omega, by simp⟩
    · -- The length byte is present.
      have hsl : sl.len = W64 (st.script.length : Int) := by word
      have hcast : ((st.offset : Int) + 1) = ((st.offset + 1 : Nat) : Int) := by push_cast; rfl
      rw [hsl, hcast]
      ihave #Hrest := ownSlice_slice_nat sl st.script (st.offset + 1) st.script.length
        ⟨by omega, le_refl _⟩ Hlen (by omega) $$ Hsl
      rw [List.take_of_length_le (i := st.script.length - (st.offset + 1))
        (l := st.script.drop (st.offset + 1)) (by simp)]
      obtain ⟨a, ha⟩ : ∃ a, (st.script.drop (st.offset + 1))[0]? = some a :=
        ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
      have Hi0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) <
          sint.Z (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int)) := by
        refine ⟨by decide, ?_⟩
        have : sint.Z (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int)) =
            st.script.length - (st.offset + 1) := by word
        rw [this]; simp; omega
      simp only [Hi0, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index _ _ _ DFrac.discard a Hi0.1 $$ [Hrest] with Hrest0
      · iframe Hrest; ipureintro; simpa using ha
      have hm1 : sint.Z (-W64 (-1)) = 1 := rfl
      have hrem : sint.Z (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int)) =
          st.script.length - (st.offset + 1) := by word
      have hcap1 : sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int)) =
          sint.Z sl.cap - (st.offset + 1) := by
        word
      have Hs2 : 0 ≤ sint.Z (-W64 (-1)) ∧
          sint.Z (-W64 (-1)) ≤ sint.Z (W64 (st.script.length : Int) - W64 ((st.offset +
              1 : Nat) : Int)) ∧
          sint.Z (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int)) ≤
            sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int)) := by
        rw [hm1, hrem, hcap1]; omega
      simp only [Hs2, _root_.and_self, ↓reduceIte]
      wp_auto
      have hrest_eq : st.script.drop (st.offset + 1) = a :: st.script.drop (st.offset + 2) := by
        have h1 : st.offset + 1 < st.script.length := by omega
        rw [List.drop_eq_getElem_cons h1]
        congr
        have := List.getElem?_eq_getElem (l := st.script.drop (st.offset + 1)) (i :=
            0) (by simp; omega)
        simp only [List.getElem_drop, Nat.add_zero] at this
        rw [ha] at this
        exact (Option.some.inj this).symm
      have hcomb : LittleEndian.combine ((st.script.drop (st.offset + 1)).take 1) = a.toNat := by
        rw [hrest_eq]; simp [LittleEndian.combine]
      have hlen2 : sint.Z (W32 (sint.Z (W64 (st.script.length : Int) - W64 ((st.offset +
          1 : Nat) : Int) -
          -W64 (-1)))) = st.script.length - (st.offset + 2) := by word
      have ha32 : sint.Z (W32 (uint.Z a)) = a.toNat := by word
      simp only [hlen2, ha32]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hcomb] at hread
      try simp only [List.length_drop] at hread
      wp_if_destruct
      · -- The declared payload runs past the end of the script.
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hread
        rw [next_of_read_none st b hf hb hread]
        wp_apply wpScriptError
        iapply HΦ
        iexists sl, tbl, op, data, _
        simp only [← hpos]
        iframe
        iframe Htbl
        ipureintro
        simp only [TokenizerState.WellFormed]
        refine ⟨⟨by simp [interface.mkOk], by simp⟩, Hbound, Hoff, by omega, by omega, by simp⟩
      · wp_if_destruct
        · exfalso; revert Hif; word
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hread
        rw [next_of_read_some st b _ _ hf hb hread]
        have hnest1 := slice_slice (V := w8) sl (W64 ((st.offset + 1 : Nat) : Int))
          (W64 (st.script.length : Int)) (-W64 (-1))
          (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int)) ⟨by word, by word⟩
        rw [hnest1]
        have hz : sint.Z (W32 (uint.Z a)) = a.toNat := by word
        have hcap2 : sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int) - -W64 (-1)) =
            sint.Z sl.cap - (st.offset + 2) := by word
        have Hd : sint.Z (W32 (uint.Z a)) ≤
            sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int) - -W64 (-1)) := by omega
        have hw0 : sint.Z (W64 0) = 0 := rfl
        have Hd2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W32 (uint.Z a)) := by omega
        simp only [sint_W64_sint_w32, Hd, Hd2, _root_.and_self, ↓reduceIte]
        wp_auto
        have hdslice : slice.slice (slice.slice sl w8 (W64 ((st.offset + 1 : Nat) : Int) +
            -W64 (-1))
              (W64 ((st.offset + 1 : Nat) : Int) +
                (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int))))
              w8 (W64 0) (W64 (sint.Z (W32 (uint.Z a)))) =
            slice.slice sl w8 (W64 ((st.offset + 2 : Nat) : Int))
              (W64 ((st.offset + 2 + a.toNat : Nat) : Int)) := by
          rw [slice_slice _ _ _ _ _ ⟨by word, by word⟩]
          congr 1 <;> word
        rw [hdslice]
        ihave #Hpayload := ownSlice_slice_nat sl st.script (st.offset + 2) (st.offset + 2 + a.toNat)
          ⟨by omega, by omega⟩ Hlen (by omega) $$ Hsl
        iapply HΦ
        iexists sl, tbl, _, _, err
        simp only [← hpos, List.drop_drop, List.map_map, Function.comp_def,           List.map_id', List.length_map, List.length_drop]
        have hoff : W32 (st.offset : Int) + (W32 1 + W32 (sint.Z (-W64 (-1))) + W32 (uint.Z a)) =
            W32 ((st.script.length - (st.script.length - (st.offset + 1 + 1 +
                a.toNat)) : Nat) : Int) := by
          rw [show st.script.length - (st.script.length - (st.offset + 1 + 1 + a.toNat)) =
            st.offset + 2 + a.toNat by omega]
          word
        rw [← hoff, show st.offset + 1 + 1 = st.offset + 2 by omega,
          show st.offset + 2 + a.toNat - (st.offset + 2) = a.toNat by omega]
        iframe
        iframe Htbl
        isplitl []
        · simp only [ownLastToken]
          isplitl []
          · ipureintro; trivial
          · iexact Hpayload
        · ipureintro
          simp only [TokenizerState.WellFormed]
          refine ⟨Herr, Hbound, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · rw [hL]
    wp_auto
    ihave %Hcap := ownSlice_wf $$ Hsl
    have HlenZ : (st.script.length : Int) = sint.Z sl.len := by word
    -- The low bound `int(t.offset) + 1`, an `int`.
    have Hlow : W64 (sint.Z (W32 (st.offset : Int))) + W64 1 = W64 ((st.offset : Int) + 1) := by
      rw [sint_W32 _ ⟨by omega, by omega⟩]; word
    have Hoff1 : sint.Z (W64 ((st.offset : Int) + 1)) = st.offset + 1 :=
      sint_W64 _ ⟨by omega, by omega⟩
    have Hsb : 0 ≤ sint.Z (W64 ((st.offset : Int) + 1)) ∧
        sint.Z (W64 ((st.offset : Int) + 1)) ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap :=
      ⟨by omega, by omega, Hcap.2⟩
    simp only [Hlow, Hsb, _root_.and_self, ↓reduceIte]
    wp_auto
    have HremZ : sint.Z (sl.len - W64 ((st.offset : Int) + 1)) = st.script.length - (st.offset +
        1) := by
      word
    have hneg : sint.Z (-W64 (-2)) = 2 := rfl
    simp only [HremZ, hneg]
    have hread := read_of_opcodeLength_neg b (st.script.drop (st.offset + 1)) (by omega)
    simp only [hL, show (-(-2 : Int)).toNat = 2 from rfl, List.length_drop] at hread
    wp_if_destruct
    · -- The length field is truncated.
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hread
      rw [next_of_read_none st b hf hb hread]
      wp_apply wpScriptError
      iapply HΦ
      iexists sl, tbl, op, data, _
      simp only [← hpos]
      iframe
      iframe Htbl
      ipureintro
      simp only [TokenizerState.WellFormed]
      refine ⟨⟨by simp [interface.mkOk], by simp⟩, Hbound, Hoff, by omega, by omega, by simp⟩
    · -- The length field is present.
      have hsl : sl.len = W64 (st.script.length : Int) := by word
      have hcast : ((st.offset : Int) + 1) = ((st.offset + 1 : Nat) : Int) := by push_cast; rfl
      rw [hsl, hcast]
      ihave #Hrest := ownSlice_slice_nat sl st.script (st.offset + 1) st.script.length
        ⟨by omega, le_refl _⟩ Hlen (by omega) $$ Hsl
      rw [List.take_of_length_le (i := st.script.length - (st.offset + 1))
        (l := st.script.drop (st.offset + 1)) (by simp)]
      have hcap1 : sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int)) =
          sint.Z sl.cap - (st.offset + 1) := by word
      have Hs2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 2) ∧
          sint.Z (W64 2) ≤ sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int)) := by
        rw [hcap1]; refine ⟨by decide, by decide, ?_⟩
        rw [show sint.Z (W64 2) = 2 from rfl]; omega
      simp only [Hs2, _root_.and_self, ↓reduceIte]
      have hfield : slice.slice (slice.slice sl w8 (W64 ((st.offset + 1 : Nat) : Int))
          (W64 (st.script.length : Int))) w8 (W64 0) (W64 2) =
          slice.slice sl w8 (W64 ((st.offset + 1 : Nat) : Int)) (W64 ((st.offset + 1 +
              2 : Nat) : Int)) := by
        rw [slice_slice _ _ _ _ _ ⟨by word, by word⟩]
        congr 1 <;> word
      rw [hfield]
      ihave #Hfield := ownSlice_slice_nat sl st.script (st.offset + 1) (st.offset + 1 + 2)
        ⟨by omega, by omega⟩ Hlen (by omega) $$ Hsl
      wp_auto
      wp_apply le16 _ ((st.script.drop (st.offset + 1)).take (st.offset + 1 + 2 - (st.offset + 1)))
        DFrac.discard (by simp; omega) $$ [$Hfield] as Hfield2
      rw [show st.offset + 1 + 2 - (st.offset + 1) = 2 by omega]
      have hnb := LittleEndian.combine_bound ((st.script.drop (st.offset + 1)).take 2)
      have htl : ((st.script.drop (st.offset + 1)).take 2).length = 2 := by simp; omega
      rw [htl] at hnb
      generalize hn : LittleEndian.combine ((st.script.drop (st.offset + 1)).take 2) =
          n at hnb hread
      have hD : uint.Z (BitVec.ofNat 16 n) = (n : Int) := by
        simp only [uint.Z, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by simpa using hnb)]
      rw [hD]
      have hm1 : sint.Z (-W64 (-2)) = 2 := rfl
      have hrem : sint.Z (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int)) =
          st.script.length - (st.offset + 1) := by word
      have Hs3 : 0 ≤ sint.Z (-W64 (-2)) ∧
          sint.Z (-W64 (-2)) ≤ sint.Z (W64 (st.script.length : Int) - W64 ((st.offset +
              1 : Nat) : Int)) ∧
          sint.Z (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int)) ≤
            sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int)) := by
        rw [hm1, hrem, hcap1]; omega
      simp only [Hs3, _root_.and_self, ↓reduceIte]
      wp_auto
      have hlen2 : sint.Z (W32 (sint.Z (W64 (st.script.length : Int) - W64 ((st.offset +
          1 : Nat) : Int) -
          -W64 (-2)))) = st.script.length - (st.offset + 3) := by word
      have hn32 : sint.Z (W32 (n : Int)) = n := sint_W32 _ ⟨by omega, by simp at hnb; omega⟩
      simp only [hlen2, hn32]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hread
      try simp only [List.length_drop] at hread
      wp_if_destruct
      · -- The declared payload runs past the end of the script.
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hread
        rw [next_of_read_none st b hf hb hread]
        wp_apply wpScriptError
        iapply HΦ
        iexists sl, tbl, op, data, _
        simp only [← hpos]
        iframe
        iframe Htbl
        ipureintro
        simp only [TokenizerState.WellFormed]
        refine ⟨⟨by simp [interface.mkOk], by simp⟩, Hbound, Hoff, by omega, by omega, by simp⟩
      · wp_if_destruct
        · exfalso; revert Hif; word
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hread
        rw [next_of_read_some st b _ _ hf hb hread]
        have hnest1 := slice_slice (V := w8) sl (W64 ((st.offset + 1 : Nat) : Int))
          (W64 (st.script.length : Int)) (-W64 (-2))
          (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int)) ⟨by word, by word⟩
        rw [hnest1]
        have hcap2 : sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int) - -W64 (-2)) =
            sint.Z sl.cap - (st.offset + 3) := by word
        have Hd : sint.Z (W32 (n : Int)) ≤
            sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int) - -W64 (-2)) := by omega
        have hw0 : sint.Z (W64 0) = 0 := rfl
        have Hd2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W32 (n : Int)) := by omega
        simp only [sint_W64_sint_w32, Hd, Hd2, _root_.and_self, ↓reduceIte]
        wp_auto
        have hdslice : slice.slice (slice.slice sl w8 (W64 ((st.offset + 1 : Nat) : Int) +
            -W64 (-2))
              (W64 ((st.offset + 1 : Nat) : Int) +
                (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int))))
              w8 (W64 0) (W64 (sint.Z (W32 (n : Int)))) =
            slice.slice sl w8 (W64 ((st.offset + 3 : Nat) : Int))
              (W64 ((st.offset + 3 + n : Nat) : Int)) := by
          rw [slice_slice _ _ _ _ _ ⟨by word, by word⟩]
          congr 1 <;> word
        rw [hdslice]
        ihave #Hpayload := ownSlice_slice_nat sl st.script (st.offset + 3) (st.offset + 3 + n)
          ⟨by omega, by omega⟩ Hlen (by omega) $$ Hsl
        iapply HΦ
        iexists sl, tbl, _, _, err
        simp only [← hpos, List.drop_drop, List.map_map, Function.comp_def,           List.map_id', List.length_map, List.length_drop]
        have hoff : W32 (st.offset : Int) + (W32 1 + W32 (sint.Z (-W64 (-2))) + W32 (n : Int)) =
            W32 ((st.script.length - (st.script.length - (st.offset + 1 + 2 + n)) : Nat) : Int) :=
                by
          rw [show st.script.length - (st.script.length - (st.offset + 1 + 2 + n)) =
            st.offset + 3 + n by omega]
          word
        rw [← hoff, show st.offset + 1 + 2 = st.offset + 3 by omega,
          show st.offset + 3 + n - (st.offset + 3) = n by omega]
        iframe
        iframe Htbl
        isplitl []
        · simp only [ownLastToken]
          isplitl []
          · ipureintro; trivial
          · iexact Hpayload
        · ipureintro
          simp only [TokenizerState.WellFormed]
          refine ⟨Herr, Hbound, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · rw [hL]
    wp_auto
    ihave %Hcap := ownSlice_wf $$ Hsl
    have HlenZ : (st.script.length : Int) = sint.Z sl.len := by word
    -- The low bound `int(t.offset) + 1`, an `int`.
    have Hlow : W64 (sint.Z (W32 (st.offset : Int))) + W64 1 = W64 ((st.offset : Int) + 1) := by
      rw [sint_W32 _ ⟨by omega, by omega⟩]; word
    have Hoff1 : sint.Z (W64 ((st.offset : Int) + 1)) = st.offset + 1 :=
      sint_W64 _ ⟨by omega, by omega⟩
    have Hsb : 0 ≤ sint.Z (W64 ((st.offset : Int) + 1)) ∧
        sint.Z (W64 ((st.offset : Int) + 1)) ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap :=
      ⟨by omega, by omega, Hcap.2⟩
    simp only [Hlow, Hsb, _root_.and_self, ↓reduceIte]
    wp_auto
    have HremZ : sint.Z (sl.len - W64 ((st.offset : Int) + 1)) = st.script.length - (st.offset +
        1) := by
      word
    have hneg : sint.Z (-W64 (-4)) = 4 := rfl
    simp only [HremZ, hneg]
    have hread := read_of_opcodeLength_neg b (st.script.drop (st.offset + 1)) (by omega)
    simp only [hL, show (-(-4 : Int)).toNat = 4 from rfl, List.length_drop] at hread
    wp_if_destruct
    · -- The length field is truncated.
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hread
      rw [next_of_read_none st b hf hb hread]
      wp_apply wpScriptError
      iapply HΦ
      iexists sl, tbl, op, data, _
      simp only [← hpos]
      iframe
      iframe Htbl
      ipureintro
      simp only [TokenizerState.WellFormed]
      refine ⟨⟨by simp [interface.mkOk], by simp⟩, Hbound, Hoff, by omega, by omega, by simp⟩
    · -- The length field is present.
      have hsl : sl.len = W64 (st.script.length : Int) := by word
      have hcast : ((st.offset : Int) + 1) = ((st.offset + 1 : Nat) : Int) := by push_cast; rfl
      rw [hsl, hcast]
      ihave #Hrest := ownSlice_slice_nat sl st.script (st.offset + 1) st.script.length
        ⟨by omega, le_refl _⟩ Hlen (by omega) $$ Hsl
      rw [List.take_of_length_le (i := st.script.length - (st.offset + 1))
        (l := st.script.drop (st.offset + 1)) (by simp)]
      have hcap1 : sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int)) =
          sint.Z sl.cap - (st.offset + 1) := by word
      have Hs2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 4) ∧
          sint.Z (W64 4) ≤ sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int)) := by
        rw [hcap1]; refine ⟨by decide, by decide, ?_⟩
        rw [show sint.Z (W64 4) = 4 from rfl]; omega
      simp only [Hs2, _root_.and_self, ↓reduceIte]
      have hfield : slice.slice (slice.slice sl w8 (W64 ((st.offset + 1 : Nat) : Int))
          (W64 (st.script.length : Int))) w8 (W64 0) (W64 4) =
          slice.slice sl w8 (W64 ((st.offset + 1 : Nat) : Int)) (W64 ((st.offset + 1 +
              4 : Nat) : Int)) := by
        rw [slice_slice _ _ _ _ _ ⟨by word, by word⟩]
        congr 1 <;> word
      rw [hfield]
      ihave #Hfield := ownSlice_slice_nat sl st.script (st.offset + 1) (st.offset + 1 + 4)
        ⟨by omega, by omega⟩ Hlen (by omega) $$ Hsl
      wp_auto
      wp_apply le32 _ ((st.script.drop (st.offset + 1)).take (st.offset + 1 + 4 - (st.offset + 1)))
        DFrac.discard (by simp; omega) $$ [$Hfield] as Hfield2
      rw [show st.offset + 1 + 4 - (st.offset + 1) = 4 by omega]
      have hnb := LittleEndian.combine_bound ((st.script.drop (st.offset + 1)).take 4)
      have htl : ((st.script.drop (st.offset + 1)).take 4).length = 4 := by simp; omega
      rw [htl] at hnb
      generalize hn : LittleEndian.combine ((st.script.drop (st.offset + 1)).take 4) =
          n at hnb hread
      have hD : BitVec.ofNat 32 n = W32 (n : Int) := by simp [W32]
      rw [hD]
      have hm1 : sint.Z (-W64 (-4)) = 4 := rfl
      have hrem : sint.Z (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int)) =
          st.script.length - (st.offset + 1) := by word
      have Hs3 : 0 ≤ sint.Z (-W64 (-4)) ∧
          sint.Z (-W64 (-4)) ≤ sint.Z (W64 (st.script.length : Int) - W64 ((st.offset +
              1 : Nat) : Int)) ∧
          sint.Z (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int)) ≤
            sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int)) := by
        rw [hm1, hrem, hcap1]; omega
      simp only [Hs3, _root_.and_self, ↓reduceIte]
      wp_auto
      have hlen2 : sint.Z (W32 (sint.Z (W64 (st.script.length : Int) - W64 ((st.offset +
          1 : Nat) : Int) -
          -W64 (-4)))) = st.script.length - (st.offset + 5) := by word
      have hnb' : n < 2 ^ 32 := by simpa using hnb
      have hlo : n < 2 ^ 31 → sint.Z (W32 (n : Int)) = n := fun h =>
        sint_W32 _ ⟨by omega, by omega⟩
      have hhi : 2 ^ 31 ≤ n → sint.Z (W32 (n : Int)) < 0 := by
        intro h
        simp only [sint.Z, W32, BitVec.toInt_ofInt, Int.bmod]
        split <;> omega
      simp only [hlen2]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hread
      try simp only [List.length_drop] at hread
      have hfail : ¬ (n ≤ st.script.length - (st.offset + 1) - 4) →
          st.next = (false, { st with position := st.position + 1, failed := true }) := by
        intro hgt
        rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at hread
        exact next_of_read_none st b hf hb hread
      wp_if_destruct
      · -- The declared payload runs past the end of the script (or the length is negative
        -- as an `int32`, which also exceeds the script).
        have hgt : ¬ (n ≤ st.script.length - (st.offset + 1) - 4) := by
          by_cases h : n < 2 ^ 31
          · have := hlo h; omega
          · have := hhi (by omega); omega
        rw [hfail hgt]
        wp_apply wpScriptError
        iapply HΦ
        iexists sl, tbl, op, data, _
        simp only [← hpos]
        iframe
        iframe Htbl
        ipureintro
        simp only [TokenizerState.WellFormed]
        refine ⟨⟨by simp [interface.mkOk], by simp⟩, Hbound, Hoff, by omega, by omega, by simp⟩
      · wp_if_destruct
        · -- A length field of `2 ^ 31` or more is negative as an `int32`.
          have hneg32 : sint.Z (W32 (n : Int)) < 0 := by simpa using Hif
          have hgt : ¬ (n ≤ st.script.length - (st.offset + 1) - 4) := by
            by_cases h : n < 2 ^ 31
            · have := hlo h; omega
            · have := hhi (by omega); omega
          rw [hfail hgt]
          wp_apply wpScriptError
          iapply HΦ
          iexists sl, tbl, op, data, _
          simp only [← hpos]
          iframe
          iframe Htbl
          ipureintro
          simp only [TokenizerState.WellFormed]
          refine ⟨⟨by simp [interface.mkOk], by simp⟩, Hbound, Hoff, by omega, by omega, by simp⟩
        have hsmall : n < 2 ^ 31 := by
          by_contra h
          have := hhi (by omega)
          exact Hif (by rw [show sint.Z (W32 0) = 0 from rfl]; omega)
        have hn32 := hlo hsmall
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hread
        rw [next_of_read_some st b _ _ hf hb hread]
        have hnest1 := slice_slice (V := w8) sl (W64 ((st.offset + 1 : Nat) : Int))
          (W64 (st.script.length : Int)) (-W64 (-4))
          (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int)) ⟨by word, by word⟩
        rw [hnest1]
        have hcap2 : sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int) - -W64 (-4)) =
            sint.Z sl.cap - (st.offset + 5) := by word
        have Hd : sint.Z (W32 (n : Int)) ≤
            sint.Z (sl.cap - W64 ((st.offset + 1 : Nat) : Int) - -W64 (-4)) := by omega
        have hw0 : sint.Z (W64 0) = 0 := rfl
        have Hd2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W32 (n : Int)) := by omega
        simp only [sint_W64_sint_w32, Hd, Hd2, _root_.and_self, ↓reduceIte]
        wp_auto
        have hdslice : slice.slice (slice.slice sl w8 (W64 ((st.offset + 1 : Nat) : Int) +
            -W64 (-4))
              (W64 ((st.offset + 1 : Nat) : Int) +
                (W64 (st.script.length : Int) - W64 ((st.offset + 1 : Nat) : Int))))
              w8 (W64 0) (W64 (sint.Z (W32 (n : Int)))) =
            slice.slice sl w8 (W64 ((st.offset + 5 : Nat) : Int))
              (W64 ((st.offset + 5 + n : Nat) : Int)) := by
          rw [slice_slice _ _ _ _ _ ⟨by word, by word⟩]
          congr 1 <;> word
        rw [hdslice]
        ihave #Hpayload := ownSlice_slice_nat sl st.script (st.offset + 5) (st.offset + 5 + n)
          ⟨by omega, by omega⟩ Hlen (by omega) $$ Hsl
        iapply HΦ
        iexists sl, tbl, _, _, err
        simp only [← hpos, List.drop_drop, List.map_map, Function.comp_def,           List.map_id', List.length_map, List.length_drop]
        have hoff : W32 (st.offset : Int) + (W32 1 + W32 (sint.Z (-W64 (-4))) + W32 (n : Int)) =
            W32 ((st.script.length - (st.script.length - (st.offset + 1 + 4 + n)) : Nat) : Int) :=
                by
          rw [show st.script.length - (st.script.length - (st.offset + 1 + 4 + n)) =
            st.offset + 5 + n by omega]
          word
        rw [← hoff, show st.offset + 1 + 4 = st.offset + 5 by omega,
          show st.offset + 5 + n - (st.offset + 5) = n by omega]
        iframe
        iframe Htbl
        isplitl []
        · simp only [ownLastToken]
          isplitl []
          · ipureintro; trivial
          · iexact Hpayload
        · ipureintro
          simp only [TokenizerState.WellFormed]
          refine ⟨Herr, Hbound, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega

end
end Perennial.TxscriptTokenizer
