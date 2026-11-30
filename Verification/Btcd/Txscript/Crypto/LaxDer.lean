import Txscript.Crypto.NormalizeS
import Txscript.Crypto.ScalarRange
import Txscript.Crypto.LaxDerSpec
import TxscriptGooseProof

/-!
  # `parseDERLax` is Core's lax DER parser

  The fork's `parseDERLax` (`txscript/internal/scriptcrypto/ecdsalax.go`,
  commit d423ffd) is a clause-by-clause Go port of Bitcoin Core's
  `ecdsa_signature_parse_der_lax`. `Der.parseLax` (`BtcVerified`) is an
  independent functional transcription of the same C function. This module
  proves that the translated Go returns exactly `Der.parseLax`, for every
  input slice: a parse failure is `parsed = false` with zero `r` and `s`, and
  a parse `(r, s)` (including the overflow pair `(0, 0)`) is `parsed = true`
  with `r` and `s` as 32 big-endian bytes (`laxSignatureOf`). The parser is
  therefore no longer a trusted leaf.

  The proof follows the Go statement by statement over the index `pos`.
  Each early `return` is matched with the clause of `Der.parseLax` that
  fails, restated on the suffix `input.drop pos` in `LaxDerSpec.lean`. The
  intermediate facts are equations `Der.parseLax input = K (input.drop pos)`
  for the rest `K` of the parse (`afterSeq`, `readThen`), which the next
  clause refines. Branches that rejoin (short or long length forms, the
  loops with `&&` conditions, the overflow tests) are joined with Perennial's
  `wp_join`, whose join assertion carries either the new position and
  values or the fact that the parse failed and the zero result was stored.

  Loop invariants and termination measures, with `n` the loop's counter:
  * zero-skipping loops (the long-form length digits of `r` and `s`, and the
    contents of `r` and `s`): `pos` has advanced over zero bytes only and
    `pos + n` is constant; the measure is the remaining count `n`, which
    decreases by one on each backedge;
  * length-reading loops: the accumulator is the big-endian value of the
    window read so far, `pos + n` constant, at most three bytes (so below
    `2 ^ 24`, and `rlen << 8` does not overflow); measure `n`;
  * copy loops: the 32-byte field holds `32 - len` zero bytes, the first `i`
    bytes of the integer's significant window and `len - i` zero bytes; the
    counter `i` runs from 0 to `len ≤ 32` (measure `len - i`).

  At the end, the fields are `bytesOfNat 32` of the significant windows
  (`replicate_append_eq_bytesOfNat`), the overflow flag is the negation of
  `laxScalar`'s test (`laxValues_eq_of_digits`), and `ScalarBelowOrder` on
  those 32 bytes is the comparison of the value with `n`.

  Checked claims:
  * `wpParseDERLax`: given read access to a slice holding `input` and the
    initialized `groupOrder`, the translated `parseDERLax` returns
    `laxSignatureOf (Der.parseLax input)` and gives the slice back.
  * `laxSignatureOf_none`: a failed parse is the zero `laxSignature`.
  * `and_128_eq_zero_iff`, `sint_shiftLeft_8_add`: the word facts the Go
    arithmetic needs (the length byte's sign bit, `(r << 8) + b`).
  * `natOfBytes_window_step`, `natOfBytes_window_lt`: reading a window one
    byte further, and its bound.
  * `array_of_slice`, `slice_arrayIndexRef_zero`: a full 32-byte slice of an
    array is the array.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptCrypto

open _root_.BtcVerified _root_.BtcVerified.Secp256k1 _root_.BtcVerified.Btcd.ScriptCrypto

/-- The fork's `laxSignature` value for a lax parse result (`laxSignatureBytes`
as Go bytes). -/
noncomputable def laxSignatureOf [GooseExts] (o : Option (Nat × Nat)) :
    scriptcrypto.laxSignature :=
  scriptcrypto.laxSignature.mk (array.mk 32 (ofU8 (laxSignatureBytes o).1))
    (array.mk 32 (ofU8 (laxSignatureBytes o).2.1)) (laxSignatureBytes o).2.2

/-- A failed parse is the zero `laxSignature`. -/
theorem laxSignatureOf_none [GooseExts] :
    laxSignatureOf none = (zero_val scriptcrypto.laxSignature) := rfl

/-- A Go byte read at `k` is the Lean byte read at `k`. -/
theorem getElem?_toU8 {l : List w8} {k : Nat} {x : w8} (h : l[k]? = some x) :
    (toU8 l)[k]? = some (UInt8.ofBitVec x) := by
  rw [List.getElem?_map, h]; rfl

/-- The sign bit of a byte widened to `int`. -/
theorem and_128_eq_zero_iff (x : w8) :
    (W64 (uint.Z x) &&& W64 128 = W64 0) ↔ x.toNat < 128 := by
  revert x; decide

/-- `(r << 8) + int(y)` in Go's `int` for `0 ≤ r < 2 ^ 24`: `256 r + y`. -/
theorem sint_shiftLeft_8_add (r : w64) (y : w8) (h0 : 0 ≤ sint.Z r) (h : sint.Z r < 2 ^ 24) :
    sint.Z (r <<< W64 8 + W64 (uint.Z y)) = sint.Z r * 256 + uint.Z y := by
  have h1 : r <<< W64 8 = r * W64 256 := by
    rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq_mul_twoPow]; rfl
  have := y.isLt
  have hy : uint.Z y = (y.toNat : Int) := rfl
  rw [h1]
  word

/-- One more byte of the window starting at `P3`, read big-endian. -/
theorem natOfBytes_window_step {L : List UInt8} {P3 P4 : Nat} (hP : P3 ≤ P4) {b : UInt8}
    (hb : L[P4]? = some b) :
    natOfBytes ((L.drop P3).take (P4 + 1 - P3)) =
      natOfBytes ((L.drop P3).take (P4 - P3)) * 256 + b.toNat := by
  have hL : P4 < L.length := (List.getElem?_eq_some_iff.mp hb).1
  rw [show P4 + 1 - P3 = (P4 - P3) + 1 by omega, natOfBytes_window_succ (by omega)]
  have : L[P3 + (P4 - P3)] = b := by
    have key : ∀ i (hi : i < L.length), i = P4 → L[i] = b := by
      intro i hi he; subst he
      rw [List.getElem?_eq_getElem hi] at hb; exact Option.some.inj hb
    exact key _ _ (by omega)
  rw [this]

/-- A window of `k` bytes reads below `256 ^ k`. -/
theorem natOfBytes_window_lt {L : List UInt8} {P k : Nat} (h : P + k ≤ L.length) :
    natOfBytes ((L.drop P).take k) < 256 ^ k := by
  have := natOfBytes_lt ((L.drop P).take k)
  rwa [length_window h] at this

/-- The range check on the 32-byte encoding of a value below `256 ^ 32` is
the range check on the value. -/
theorem scalarBelowOrder_bytesOfNat {x : Nat} (hx : x < 256 ^ 32) :
    scalarBelowOrder (bytesOfNat 32 x) = decide (x < groupOrder) := by
  simp [scalarBelowOrder, natOfBytes_bytesOfNat hx]

-- The end of `parseDERLax` when the parse is the zero pair: reassemble the
-- struct and return it. It names the proof's hypotheses, hence no hygiene.
set_option hygiene false in
local macro "lax_zero_finish" : tactic => `(tactic| (
  ihave result : result_ptr ↦ (scriptcrypto.laxSignature.mk (zero_val (GoArray w8 32))
      (zero_val (GoArray w8 32)) true) $$ [r sf parsed]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_auto
  rw [Hk3, ite_eq_right Hc, Hzero]
  iapply HΦ $$ Hs))

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [scriptcrypto.laxSignature.TypeAssumptions]

omit [GooseSemantics] [scriptcrypto.laxSignature.TypeAssumptions] in
/-- The full slice `a[:]` of a 32-byte array at `l`. -/
theorem slice_arrayIndexRef_zero (l : Loc) :
    slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 32 - W64 0) (W64 32 - W64 0) =
      slice.mk l (W64 32) (W64 32) := by
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl

omit [scriptcrypto.laxSignature.TypeAssumptions] in
/-- A full 32-byte slice over `l` is the array at `l` (the converse of
`slice_array` at this length). -/
theorem array_of_slice (l : Loc) (vs : List w8) :
    (slice.mk l (W64 32) (W64 32) ↦* vs : IProp GF) ⊢
      typedPointsto (GF := GF) l (array.mk 32 vs : GoArray w8 32) (DFrac.own 1) := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (⟨%h, -⟩ | ⟨H, -⟩)
  · exfalso
    have := congrArg (fun s : GoSlice => s.len) h
    simp only [slice.nil] at this
    exact absurd this (by decide)
  · iExactEq H
    rfl

-- One straight-line proof of a 260-line Go function with eight loops: the
-- elaboration of the whole term exceeds the default heartbeat budget.
set_option maxHeartbeats 0 in
-- `irename` below names an inaccessible Iris hypothesis; the unused-tactic
-- linter cannot see that change and reports it as doing nothing.
set_option linter.unusedTactic false in
/-- Given read access to a slice holding `input` and the package variable
`groupOrder` holding the bytes of `n`, the translated `parseDERLax` returns
Core's lax parse of the bytes, `laxSignatureOf (Der.parseLax input)` (not
parsed with zero values on failure; parsed with `r` and `s` as 32
big-endian bytes otherwise), and gives the slice back. -/
theorem wpParseDERLax [FuncUnfold scriptcrypto.parseDERLax [] scriptcrypto.parseDERLax.impl]
    [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
    (sl : GoSlice) (input : List w8) (dq : DFrac) :
    {{ (sl ↦*{dq} input ∗ globalAddr scriptcrypto.groupOrder ↦□
        (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (Val #(functions scriptcrypto.parseDERLax [])) (Val #sl))
    {{ RET #(laxSignatureOf (Der.parseLax (toU8 input))); sl ↦*{dq} input }} := by
  wp_start as ⟨Hs, #Hg⟩
  ihave %Hlen := ownSlice_len $$ Hs
  have HL : (toU8 input).length = input.length := length_toU8 _
  have HlenZ : sint.Z sl.len = (input.length : Int) := by
    rw [Hlen.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]; omega
  wp_auto
  -- The sequence tag.
  wp_if_destruct
  · have H : Der.parseLax (toU8 input) = none :=
      parseLax_eq_none_of_length (by rw [HL]; word)
    rw [H, laxSignatureOf_none]
    iapply HΦ $$ Hs
  have Hpos0 : 0 < input.length := by
    have : sint.Z sl.len ≠ 0 := fun h => Hif (by word)
    omega
  obtain ⟨x0, Hx0⟩ : ∃ y, input[0]? = some y := ⟨_, List.getElem?_eq_getElem Hpos0⟩
  have Hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := ⟨by decide, by word⟩
  simp only [Hb0, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index sl (sint.Z (W64 0)) input dq x0 (by decide) $$ [Hs] with Hs
  · iframe; ipureintro; exact Hx0
  wp_if_destruct
  · have Hk0 := parseLax_eq_of_eq (L := toU8 input) (by rw [getElem?_toU8 Hx0]; rfl)
    -- The sequence length.
    wp_if_destruct
    · have H : Der.parseLax (toU8 input) = none := by
        rw [Hk0, skipSequenceLength_eq_none_of_le (by rw [HL]; word)]
      rw [H, laxSignatureOf_none]
      iapply HΦ $$ Hs
    have Hpos1 : 1 < input.length := by
      have : sint.Z sl.len ≠ 1 := fun h => Hif (by word)
      omega
    obtain ⟨x1, Hx1⟩ : ∃ y, input[1]? = some y := ⟨_, List.getElem?_eq_getElem Hpos1⟩
    have Hb1 : 0 ≤ sint.Z (W64 0 + W64 1) ∧ sint.Z (W64 0 + W64 1) < sint.Z sl.len :=
      ⟨by decide, by word⟩
    simp only [Hb1, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z (W64 0 + W64 1)) input dq x1 (by decide) $$ [Hs]
      with Hs
    · iframe; ipureintro; exact Hx1
    try wp_auto
    wp_join (Q := fun v => iprop(
        (⌜v = executeVal⌝ ∗ ∃ (p lb : w64), pos_ptr ↦ p ∗ lenbyte_ptr ↦ lb ∗
          sl ↦*{dq} input ∗ «$res0_ptr» ↦ zero_val scriptcrypto.laxSignature ∗
          result_ptr ↦ zero_val scriptcrypto.laxSignature ∗ input_ptr ↦ sl ∗
          inputlen_ptr ↦ sl.len ∗
          ⌜0 ≤ sint.Z p ∧ sint.Z p ≤ input.length ∧
            Der.parseLax (toU8 input) = afterSeq ((toU8 input).drop (sint.Z p).toNat)⌝) ∨
        (⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ zero_val scriptcrypto.laxSignature ∗
          sl ↦*{dq} input ∗ ⌜Der.parseLax (toU8 input) = none⌝))) at next with [-HΦ]
    · have Hx1lt := x1.isLt
      have Hx1z : uint.Z x1 = (x1.toNat : Int) := rfl
      have Hx1u : (toU8 input)[1]? = some (UInt8.ofBitVec x1) := getElem?_toU8 Hx1
      wp_if_destruct
      · -- Short form.
        have Hshort : x1.toNat < 128 := (and_128_eq_zero_iff x1).mp Hif
        ileft
        wp_join_done
        iexists _, _
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        rw [Hk0, skipSequenceLength_short Hx1u Hshort,
            show (sint.Z (W64 0 + W64 1 + W64 1)).toNat = 1 + 1 by decide]
      · -- Long form: skip `lenbyte - 0x80` more bytes.
        have Hlong : 128 ≤ x1.toNat := by
          have := (and_128_eq_zero_iff x1).not.mp Hif; omega
        try wp_auto
        wp_if_destruct
        · have H : Der.parseLax (toU8 input) = none := by
            rw [Hk0, skipSequenceLength_long_none Hx1u Hlong
              (by rw [HL]; change _ < x1.toNat - 128; word)]
          iright
          isplitr
          · ipureintro; trivial
          iframe
          ipureintro; exact H
        · try wp_auto
          ileft
          wp_join_done
          iexists _, _
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          have Hd : (sint.Z (W64 0 + W64 1 + W64 1 + (W64 (uint.Z x1) - W64 128))).toNat =
              1 + 1 + (x1.toNat - 0x80) := by word
          rw [Hk0, skipSequenceLength_long Hx1u Hlong (by rw [HL]; change x1.toNat - 128 ≤ _; word),
            Hd]
          rfl
    iintro HQ
    icases HQ with (⟨%Hv, %p, %lb, pos, lenbyte, Hs, res0, result, input, inputlen, %Hp⟩ |
      ⟨%Hv, res0, Hs, %Hn⟩)
    rotate_left
    · subst Hv
      wp_auto
      rw [Hn, laxSignatureOf_none]
      iapply HΦ $$ Hs
    subst Hv
    clear Hif Hb1 Hk0
    obtain ⟨Hp0, HpL, Hk⟩ := Hp
    rw [afterSeq_eq_readThen] at Hk
    wp_auto
    -- The `r` integer: its tag.
    wp_if_destruct
    · have H : Der.parseLax (toU8 input) = none := by
        rw [Hk, readThen_eq_none (readInteger_eq_none_of_le (by rw [HL]; word))]
      rw [H, laxSignatureOf_none]
      iapply HΦ $$ Hs
    have HpLt : sint.Z p < input.length := by
      have : sint.Z p ≠ sint.Z sl.len := fun h => Hif (by word)
      omega
    obtain ⟨xt, Hxt⟩ : ∃ y, input[(sint.Z p).toNat]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hbt : 0 ≤ sint.Z p ∧ sint.Z p < sint.Z sl.len := ⟨Hp0, by omega⟩
    simp only [Hbt, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z p) input dq xt Hp0 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hxt
    wp_if_destruct
    swap
    · have H : Der.parseLax (toU8 input) = none := by
        rw [Hk, readThen_eq_none (readInteger_eq_none_of_ne (getElem?_toU8 Hxt)
          (fun h => Hif (congrArg UInt8.toBitVec h)))]
      rw [H, laxSignatureOf_none]
      iapply HΦ $$ Hs
    have Hxtu : (toU8 input)[(sint.Z p).toNat]? = some 0x02 := by rw [getElem?_toU8 Hxt]; rfl
    -- Its length byte.
    wp_if_destruct
    · have H : Der.parseLax (toU8 input) = none := by
        rw [Hk, readThen_eq_none (readInteger_eq_none_of_length Hxtu
          (readIntegerLength_eq_none_of_le (by rw [HL]; word)))]
      rw [H, laxSignatureOf_none]
      iapply HΦ $$ Hs
    have Hp1 : sint.Z (p + W64 1) = sint.Z p + 1 := by word
    have Hp1L : sint.Z p + 1 < input.length := by
      have : sint.Z (p + W64 1) ≠ sint.Z sl.len := fun h => Hif (by word)
      omega
    obtain ⟨xl, Hxl⟩ : ∃ y, input[(sint.Z (p + W64 1)).toNat]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hbl : 0 ≤ sint.Z (p + W64 1) ∧ sint.Z (p + W64 1) < sint.Z sl.len := ⟨by omega, by omega⟩
    simp only [Hbl, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z (p + W64 1)) input dq xl Hbl.1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hxl
    have Hxlu : (toU8 input)[(sint.Z p).toNat + 1]? = some (UInt8.ofBitVec xl) := by
      rw [← getElem?_toU8 Hxl]; congr 1; omega
    have Hxllt := xl.isLt
    have Hxlz : uint.Z xl = (xl.toNat : Int) := rfl
    try wp_auto
    -- The length field, short or long form: `rlen` and the position after it.
    wp_join (Q := fun v => iprop(
        (⌜v = executeVal⌝ ∗ ∃ (p2 lb2 rl : w64), pos_ptr ↦ p2 ∗ lenbyte_ptr ↦ lb2 ∗
          rlen_ptr ↦ rl ∗
          sl ↦*{dq} input ∗ «$res0_ptr» ↦ zero_val scriptcrypto.laxSignature ∗
          result_ptr ↦ zero_val scriptcrypto.laxSignature ∗ input_ptr ↦ sl ∗
          inputlen_ptr ↦ sl.len ∗
          ⌜sint.Z p + 2 ≤ sint.Z p2 ∧ sint.Z p2 ≤ input.length ∧ 0 ≤ sint.Z rl ∧
            sint.Z rl < 2 ^ 24 ∧
            Der.readIntegerLength ((toU8 input).drop ((sint.Z p).toNat + 1)) =
              some ((sint.Z rl).toNat, (toU8 input).drop (sint.Z p2).toNat)⌝) ∨
        (⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ zero_val scriptcrypto.laxSignature ∗
          sl ↦*{dq} input ∗ ⌜Der.parseLax (toU8 input) = none⌝))) at next with [-HΦ]
    · wp_if_destruct
      · -- Short form: the byte is the length.
        have Hshort : xl.toNat < 128 := (and_128_eq_zero_iff xl).mp Hif
        try wp_auto
        ileft
        wp_join_done
        iexists _, _, _
        iframe
        ipureintro
        refine ⟨by word, by word, by word, by word, ?_⟩
        rw [readIntegerLength_short Hxlu Hshort]
        congr 2
        · change xl.toNat = _; word
        · congr 1; word
      · -- Long form.
        have Hlong : 128 ≤ xl.toNat := by
          have := (and_128_eq_zero_iff xl).not.mp Hif; omega
        try wp_auto
        wp_if_destruct
        · have H : Der.parseLax (toU8 input) = none := by
            rw [Hk, readThen_eq_none (readInteger_eq_none_of_length Hxtu
              (readIntegerLength_long_none Hxlu Hlong
                (by rw [HL]; change _ < xl.toNat - 128; word)))]
          iright
          isplitr
          · ipureintro; trivial
          iframe
          ipureintro; exact H
        have Hc : sint.Z (W64 (uint.Z xl) - W64 128) = ((xl.toNat - 128 : Nat) : Int) := by word
        have HcL : sint.Z p + 2 + ((xl.toNat - 128 : Nat) : Int) ≤ input.length := by
          have : sint.Z (p + W64 1 + W64 1) = sint.Z p + 2 := by word
          have : sint.Z (sl.len - (p + W64 1 + W64 1)) = input.length - (sint.Z p + 2) := by word
          omega
        -- Skip the length digits' leading zeros.
        wp_join iprop(∃ (p3 lb3 : w64), pos_ptr ↦ p3 ∗ lenbyte_ptr ↦ lb3 ∗ sl ↦*{dq} input ∗
            input_ptr ↦ sl ∗
            ⌜sint.Z p + 2 ≤ sint.Z p3 ∧
              sint.Z p3 + sint.Z lb3 = sint.Z p + 2 + ((xl.toNat - 128 : Nat) : Int) ∧
              0 ≤ sint.Z lb3 ∧
              (∀ j : Nat, (sint.Z p).toNat + 2 ≤ j → j < (sint.Z p3).toNat →
                input[j]? = some (W8 0)) ∧
              (sint.Z lb3 = 0 ∨ ∃ y, input[(sint.Z p3).toNat]? = some y ∧ y ≠ W8 0)⌝) at next
          with [pos lenbyte Hs input] as ⟨%p3, %lb3, pos, lenbyte, Hs, input, %Hz⟩
        · ihave IH : iprop(∃ (p3 lb3 : w64),
              "pos" ∷ pos_ptr ↦ p3 ∗ "lenbyte" ∷ lenbyte_ptr ↦ lb3 ∗ "Hs" ∷ sl ↦*{dq} input ∗
              "input" ∷ input_ptr ↦ sl ∗
              "%Hz" ∷ ⌜sint.Z p + 2 ≤ sint.Z p3 ∧
                sint.Z p3 + sint.Z lb3 = sint.Z p + 2 + ((xl.toNat - 128 : Nat) : Int) ∧
                0 ≤ sint.Z lb3 ∧
                (∀ j : Nat, (sint.Z p).toNat + 2 ≤ j → j < (sint.Z p3).toNat →
                  input[j]? = some (W8 0))⌝) $$ [pos lenbyte Hs input]
          · iexists _, _
            iframe
            ipureintro
            refine ⟨by word, by word, by omega, ?_⟩
            intro j hj hj'
            have : (sint.Z (p + W64 1 + W64 1)).toNat = (sint.Z p).toNat + 2 := by word
            omega
          wp_for IH
          wp_if_destruct
          · have Hb3 : 0 ≤ sint.Z p3 ∧ sint.Z p3 < sint.Z sl.len := by
              obtain ⟨h1, h2, h3, -⟩ := Hz
              constructor <;> word
            obtain ⟨y, Hy⟩ : ∃ y, input[(sint.Z p3).toNat]? = some y :=
              ⟨_, List.getElem?_eq_getElem (by omega)⟩
            simp only [Hb3, _root_.and_self, ↓reduceIte]
            wp_apply wp_load_slice_index sl (sint.Z p3) input dq y Hb3.1 $$ [Hs] with Hs
            · iframe; ipureintro; exact Hy
            wp_if_destruct
            · -- A zero digit: skip it.
              try wp_auto
              wp_for_post
              iframe
              iexists _, _
              iframe
              ipureintro
              obtain ⟨h1, h2, h3, h4⟩ := Hz
              refine ⟨by word, by word, by word, ?_⟩
              intro j hj hj'
              by_cases hlt : j < (sint.Z p3).toNat
              · exact h4 j hj hlt
              · have : j = (sint.Z p3).toNat := by word
                subst this
                have Hy0 : y = W8 0 := by simpa only [intoVal_eq_iff, decide_eq_true_eq] using Hif
                rw [Hy, Hy0]
            · -- A nonzero digit: stop.
              have Hy0 : y ≠ W8 0 := by intro h; subst h; exact Hif (by simp)
              try wp_auto
              simp only [Hy0, decide_false, Bool.false_eq_true, ↓reduceIte]
              wp_join_done
              iexists _, _
              iframe
              ipureintro
              obtain ⟨h1, h2, h3, h4⟩ := Hz
              exact ⟨h1, h2, h3, h4, Or.inr ⟨y, Hy, Hy0⟩⟩
          · -- No digits left.
            try wp_auto
            wp_join_done
            iexists _, _
            iframe
            ipureintro
            obtain ⟨h1, h2, h3, h4⟩ := Hz
            exact ⟨h1, h2, h3, h4, Or.inl (by word)⟩
        obtain ⟨Hz1, Hz2, Hz3, Hz4, Hz5⟩ := Hz
        -- The length's digits without leading zeros are the window `[p3, p3 + lb3)`.
        have Hdig : (((toU8 input).drop ((sint.Z p).toNat + 1 + 1)).take
              ((UInt8.ofBitVec xl).toNat - 0x80)).dropWhile (· == 0) =
            ((toU8 input).drop (sint.Z p3).toNat).take (sint.Z lb3).toNat := by
          rw [dropWhile_window_of_zeros (pos := (sint.Z p3).toNat) (lb := (sint.Z lb3).toNat)
            (by omega) (by change _ = _ + (xl.toNat - 128); omega)
            (fun j hj hj' => getElem?_toU8 (Hz4 j (by omega) hj'))]
          apply dropWhile_window_of_exit
          rcases Hz5 with h | ⟨y, hy, hne⟩
          · left; omega
          · right; exact ⟨_, getElem?_toU8 hy, fun h => hne (congrArg UInt8.toBitVec h)⟩
        have HdigLen : ((((toU8 input).drop ((sint.Z p).toNat + 1 + 1)).take
              ((UInt8.ofBitVec xl).toNat - 0x80)).dropWhile (· == 0)).length =
                  (sint.Z lb3).toNat := by
          rw [Hdig, length_window (by rw [HL]; omega)]
        have HrlLong := readIntegerLength_long Hxlu Hlong
          (by rw [HL]; change xl.toNat - 128 ≤ _; omega)
        try wp_auto
        wp_if_destruct
        · -- Four or more significant length bytes.
          have H : Der.parseLax (toU8 input) = none := by
            rw [Hk, readThen_eq_none (readInteger_eq_none_of_length Hxtu (by
              rw [HrlLong, HdigLen, ite_eq_right (by word)]))]
          iright
          isplitr
          · ipureintro; trivial
          iframe
          ipureintro; exact H
        have Hlb3 : sint.Z lb3 < 4 := by
          have : sint.Z (W64 4) = 4 := rfl
          omega
        -- Read the significant length bytes big-endian.
        ihave IH : iprop(∃ (p4 lb4 rl4 : w64),
            "pos" ∷ pos_ptr ↦ p4 ∗ "lenbyte" ∷ lenbyte_ptr ↦ lb4 ∗ "rlen" ∷ rlen_ptr ↦ rl4 ∗
            "Hs" ∷ sl ↦*{dq} input ∗ "input" ∷ input_ptr ↦ sl ∗
            "%Ha" ∷ ⌜sint.Z p3 ≤ sint.Z p4 ∧ sint.Z p4 + sint.Z lb4 = sint.Z p3 + sint.Z lb3 ∧
              0 ≤ sint.Z lb4 ∧
              sint.Z rl4 = (natOfBytes (((toU8 input).drop (sint.Z p3).toNat).take
                ((sint.Z p4).toNat - (sint.Z p3).toNat)) : Int)⌝) $$ [pos lenbyte rlen Hs input]
        · iexists _, _, _
          iframe
          ipureintro
          refine ⟨le_rfl, rfl, Hz3, ?_⟩
          simp [natOfBytes]
        wp_for IH
        wp_if_destruct
        · obtain ⟨Ha1, Ha2, Ha3, Ha4⟩ := Ha
          have Hb4 : 0 ≤ sint.Z p4 ∧ sint.Z p4 < sint.Z sl.len := by constructor <;> word
          obtain ⟨y, Hy⟩ : ∃ y, input[(sint.Z p4).toNat]? = some y :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          simp only [Hb4, _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index sl (sint.Z p4) input dq y Hb4.1 $$ [Hs] with Hs
          · iframe; ipureintro; exact Hy
          try wp_auto
          have Hk4 : (sint.Z p4).toNat - (sint.Z p3).toNat ≤ 3 := by omega
          have Hrl4 : sint.Z rl4 < 2 ^ 24 := by
            have := natOfBytes_window_lt (L := toU8 input) (P := (sint.Z p3).toNat)
              (k := (sint.Z p4).toNat - (sint.Z p3).toNat) (by rw [HL]; omega)
            have : (256 : Nat) ^ ((sint.Z p4).toNat - (sint.Z p3).toNat) ≤ 256 ^ 3 :=
              Nat.pow_le_pow_right (by norm_num) Hk4
            omega
          have Hrl0 : 0 ≤ sint.Z rl4 := by omega
          wp_for_post
          iframe
          iexists _, _, _
          iframe
          ipureintro
          refine ⟨by word, by word, by word, ?_⟩
          rw [sint_shiftLeft_8_add rl4 y Hrl0 Hrl4, Ha4,
            show (sint.Z (p4 + W64 1)).toNat = (sint.Z p4).toNat + 1 by word,
            natOfBytes_window_step (by omega) (getElem?_toU8 Hy)]
          push_cast
          rfl
        · -- All length bytes read.
          obtain ⟨Ha1, Ha2, Ha3, Ha4⟩ := Ha
          have Hlb4 : sint.Z lb4 = 0 := by
            have : sint.Z (W64 0) = 0 := rfl
            omega
          have Hp4 : (sint.Z p4).toNat - (sint.Z p3).toNat = (sint.Z lb3).toNat := by omega
          rw [Hp4] at Ha4
          have Hrl4 : sint.Z rl4 < 2 ^ 24 := by
            have := natOfBytes_window_lt (L := toU8 input) (P := (sint.Z p3).toNat)
              (k := (sint.Z lb3).toNat) (by rw [HL]; omega)
            have : (256 : Nat) ^ (sint.Z lb3).toNat ≤ 256 ^ 3 :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          ileft
          wp_join_done
          iexists _, _, _
          iframe
          ipureintro
          refine ⟨by omega, by omega, by omega, Hrl4, ?_⟩
          rw [HrlLong, HdigLen, ite_eq_left (by omega), Hdig,
            show (sint.Z rl4).toNat = natOfBytes (((toU8 input).drop (sint.Z p3).toNat).take
              (sint.Z lb3).toNat) by omega,
            show (sint.Z p4).toNat = (sint.Z p).toNat + 1 + 1 + ((UInt8.ofBitVec xl).toNat - 128) by
              change _ = _ + (xl.toNat - 128); omega]
    iintro HQ
    icases HQ with (⟨%Hv, %p2, %lb2, %rl, pos, lenbyte, rlen, Hs, res0, result, input, inputlen,
      %Hq⟩ | ⟨%Hv, res0, Hs, %Hn⟩)
    rotate_left
    · subst Hv
      wp_auto
      rw [Hn, laxSignatureOf_none]
      iapply HΦ $$ Hs
    subst Hv
    obtain ⟨Hq1, Hq2, Hq3, Hq4, Hq5⟩ := Hq
    have Hrt := readThen_of_length (G := afterR) Hxtu Hq5
    wp_auto
    -- The content of `r` must be present.
    wp_if_destruct
    · have H : Der.parseLax (toU8 input) = none := by
        rw [Hk, Hrt, ite_eq_right (by rw [HL]; word)]
      rw [H, laxSignatureOf_none]
      iapply HΦ $$ Hs
    have Hrin : (sint.Z rl).toNat ≤ (toU8 input).length - (sint.Z p2).toNat := by
      rw [HL]; word
    rw [ite_eq_left Hrin] at Hrt
    have Hk2 : Der.parseLax (toU8 input) =
        afterR (((toU8 input).drop (sint.Z p2).toNat).take (sint.Z rl).toNat)
          ((toU8 input).drop (sint.Z (p2 + rl)).toNat) := by
      rw [Hk, Hrt, show (sint.Z (p2 + rl)).toNat = (sint.Z p2).toNat + (sint.Z rl).toNat by word]
    try wp_auto
    obtain ⟨rB, HrB⟩ : ∃ rB, rB = ((toU8 input).drop (sint.Z p2).toNat).take (sint.Z rl).toNat :=
      ⟨_, rfl⟩
    rw [← HrB] at Hk2
    have Hp2rl : sint.Z (p2 + rl) = sint.Z p2 + sint.Z rl := by word
    obtain ⟨q, hq⟩ : ∃ q, q = p2 + rl := ⟨_, rfl⟩
    rw [← hq]
    rw [← hq] at Hk2 Hp2rl
    have Hp0 : 0 ≤ sint.Z q := by omega
    have HpL : sint.Z q ≤ input.length := by
      have := Hrin; rw [HL] at this; omega
    replace Hk : Der.parseLax (toU8 input) = readThen
        (fun sBytes _ => some (Der.laxValues rB sBytes)) ((toU8 input).drop (sint.Z q).toNat) := by
      rw [Hk2, afterR_eq_readThen]
    -- The `s` integer: its tag.
    wp_if_destruct
    · have H : Der.parseLax (toU8 input) = none := by
        rw [Hk, readThen_eq_none (readInteger_eq_none_of_le (by rw [HL]; word))]
      rw [H, laxSignatureOf_none]
      iapply HΦ $$ Hs
    have HpLt : sint.Z q < input.length := by
      have : sint.Z q ≠ sint.Z sl.len := fun h => Hif (by word)
      omega
    obtain ⟨xt, Hxt⟩ : ∃ y, input[(sint.Z q).toNat]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hbt : 0 ≤ sint.Z q ∧ sint.Z q < sint.Z sl.len := ⟨Hp0, by omega⟩
    simp only [Hbt, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z q) input dq xt Hp0 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hxt
    wp_if_destruct
    swap
    · have H : Der.parseLax (toU8 input) = none := by
        rw [Hk, readThen_eq_none (readInteger_eq_none_of_ne (getElem?_toU8 Hxt)
          (fun h => Hif (congrArg UInt8.toBitVec h)))]
      rw [H, laxSignatureOf_none]
      iapply HΦ $$ Hs
    have Hxtu : (toU8 input)[(sint.Z q).toNat]? = some 0x02 := by rw [getElem?_toU8 Hxt]; rfl
    -- Its length byte.
    wp_if_destruct
    · have H : Der.parseLax (toU8 input) = none := by
        rw [Hk, readThen_eq_none (readInteger_eq_none_of_length Hxtu
          (readIntegerLength_eq_none_of_le (by rw [HL]; word)))]
      rw [H, laxSignatureOf_none]
      iapply HΦ $$ Hs
    have Hp1 : sint.Z (q + W64 1) = sint.Z q + 1 := by word
    have Hp1L : sint.Z q + 1 < input.length := by
      have : sint.Z (q + W64 1) ≠ sint.Z sl.len := fun h => Hif (by word)
      omega
    obtain ⟨xl, Hxl⟩ : ∃ y, input[(sint.Z (q + W64 1)).toNat]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hbl : 0 ≤ sint.Z (q + W64 1) ∧ sint.Z (q + W64 1) < sint.Z sl.len := ⟨by omega, by omega⟩
    simp only [Hbl, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z (q + W64 1)) input dq xl Hbl.1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hxl
    have Hxlu : (toU8 input)[(sint.Z q).toNat + 1]? = some (UInt8.ofBitVec xl) := by
      rw [← getElem?_toU8 Hxl]; congr 1; omega
    have Hxllt := xl.isLt
    have Hxlz : uint.Z xl = (xl.toNat : Int) := rfl
    try wp_auto
    -- The length field, short or long form: `rlen` and the position after it.
    wp_join (Q := fun v => iprop(
        (⌜v = executeVal⌝ ∗ ∃ (p2s lb2 rls : w64), pos_ptr ↦ p2s ∗ lenbyte_ptr ↦ lb2 ∗
          slen_ptr ↦ rls ∗ rpos_ptr ↦ p2 ∗ rlen_ptr ↦ rl ∗
          sl ↦*{dq} input ∗ «$res0_ptr» ↦ zero_val scriptcrypto.laxSignature ∗
          result_ptr ↦ zero_val scriptcrypto.laxSignature ∗ input_ptr ↦ sl ∗
          inputlen_ptr ↦ sl.len ∗
          ⌜sint.Z q + 2 ≤ sint.Z p2s ∧ sint.Z p2s ≤ input.length ∧ 0 ≤ sint.Z rls ∧
            sint.Z rls < 2 ^ 24 ∧
            Der.readIntegerLength ((toU8 input).drop ((sint.Z q).toNat + 1)) =
              some ((sint.Z rls).toNat, (toU8 input).drop (sint.Z p2s).toNat)⌝) ∨
        (⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ zero_val scriptcrypto.laxSignature ∗
          sl ↦*{dq} input ∗ ⌜Der.parseLax (toU8 input) = none⌝))) at next with [-HΦ]
    · wp_if_destruct
      · -- Short form: the byte is the length.
        have Hshort : xl.toNat < 128 := (and_128_eq_zero_iff xl).mp Hif
        try wp_auto
        ileft
        wp_join_done
        iexists _, _, _
        iframe
        ipureintro
        refine ⟨by word, by word, by word, by word, ?_⟩
        rw [readIntegerLength_short Hxlu Hshort]
        congr 2
        · change xl.toNat = _; word
        · congr 1; word
      · -- Long form.
        have Hlong : 128 ≤ xl.toNat := by
          have := (and_128_eq_zero_iff xl).not.mp Hif; omega
        try wp_auto
        wp_if_destruct
        · have H : Der.parseLax (toU8 input) = none := by
            rw [Hk, readThen_eq_none (readInteger_eq_none_of_length Hxtu
              (readIntegerLength_long_none Hxlu Hlong
                (by rw [HL]; change _ < xl.toNat - 128; word)))]
          iright
          isplitr
          · ipureintro; trivial
          iframe
          ipureintro; exact H
        have Hc : sint.Z (W64 (uint.Z xl) - W64 128) = ((xl.toNat - 128 : Nat) : Int) := by word
        have HcL : sint.Z q + 2 + ((xl.toNat - 128 : Nat) : Int) ≤ input.length := by
          have : sint.Z (q + W64 1 + W64 1) = sint.Z q + 2 := by word
          have : sint.Z (sl.len - (q + W64 1 + W64 1)) = input.length - (sint.Z q + 2) := by word
          omega
        -- Skip the length digits' leading zeros.
        wp_join iprop(∃ (p3 lb3 : w64), pos_ptr ↦ p3 ∗ lenbyte_ptr ↦ lb3 ∗ sl ↦*{dq} input ∗
            input_ptr ↦ sl ∗
            ⌜sint.Z q + 2 ≤ sint.Z p3 ∧
              sint.Z p3 + sint.Z lb3 = sint.Z q + 2 + ((xl.toNat - 128 : Nat) : Int) ∧
              0 ≤ sint.Z lb3 ∧
              (∀ j : Nat, (sint.Z q).toNat + 2 ≤ j → j < (sint.Z p3).toNat →
                input[j]? = some (W8 0)) ∧
              (sint.Z lb3 = 0 ∨ ∃ y, input[(sint.Z p3).toNat]? = some y ∧ y ≠ W8 0)⌝) at next
          with [pos lenbyte Hs input] as ⟨%p3, %lb3, pos, lenbyte, Hs, input, %Hz⟩
        · ihave IH : iprop(∃ (p3 lb3 : w64),
              "pos" ∷ pos_ptr ↦ p3 ∗ "lenbyte" ∷ lenbyte_ptr ↦ lb3 ∗ "Hs" ∷ sl ↦*{dq} input ∗
              "input" ∷ input_ptr ↦ sl ∗
              "%Hz" ∷ ⌜sint.Z q + 2 ≤ sint.Z p3 ∧
                sint.Z p3 + sint.Z lb3 = sint.Z q + 2 + ((xl.toNat - 128 : Nat) : Int) ∧
                0 ≤ sint.Z lb3 ∧
                (∀ j : Nat, (sint.Z q).toNat + 2 ≤ j → j < (sint.Z p3).toNat →
                  input[j]? = some (W8 0))⌝) $$ [pos lenbyte Hs input]
          · iexists _, _
            iframe
            ipureintro
            refine ⟨by word, by word, by omega, ?_⟩
            intro j hj hj'
            have : (sint.Z (q + W64 1 + W64 1)).toNat = (sint.Z q).toNat + 2 := by word
            omega
          wp_for IH
          wp_if_destruct
          · have Hb3 : 0 ≤ sint.Z p3 ∧ sint.Z p3 < sint.Z sl.len := by
              obtain ⟨h1, h2, h3, -⟩ := Hz
              constructor <;> word
            obtain ⟨y, Hy⟩ : ∃ y, input[(sint.Z p3).toNat]? = some y :=
              ⟨_, List.getElem?_eq_getElem (by omega)⟩
            simp only [Hb3, _root_.and_self, ↓reduceIte]
            wp_apply wp_load_slice_index sl (sint.Z p3) input dq y Hb3.1 $$ [Hs] with Hs
            · iframe; ipureintro; exact Hy
            wp_if_destruct
            · -- A zero digit: skip it.
              try wp_auto
              wp_for_post
              iframe
              iexists _, _
              iframe
              ipureintro
              obtain ⟨h1, h2, h3, h4⟩ := Hz
              refine ⟨by word, by word, by word, ?_⟩
              intro j hj hj'
              by_cases hlt : j < (sint.Z p3).toNat
              · exact h4 j hj hlt
              · have : j = (sint.Z p3).toNat := by word
                subst this
                have Hy0 : y = W8 0 := by simpa only [intoVal_eq_iff, decide_eq_true_eq] using Hif
                rw [Hy, Hy0]
            · -- A nonzero digit: stop.
              have Hy0 : y ≠ W8 0 := by intro h; subst h; exact Hif (by simp)
              try wp_auto
              simp only [Hy0, decide_false, Bool.false_eq_true, ↓reduceIte]
              wp_join_done
              iexists _, _
              iframe
              ipureintro
              obtain ⟨h1, h2, h3, h4⟩ := Hz
              exact ⟨h1, h2, h3, h4, Or.inr ⟨y, Hy, Hy0⟩⟩
          · -- No digits left.
            try wp_auto
            wp_join_done
            iexists _, _
            iframe
            ipureintro
            obtain ⟨h1, h2, h3, h4⟩ := Hz
            exact ⟨h1, h2, h3, h4, Or.inl (by word)⟩
        obtain ⟨Hz1, Hz2, Hz3, Hz4, Hz5⟩ := Hz
        -- The length's digits without leading zeros are the window `[p3, p3 + lb3)`.
        have Hdig : (((toU8 input).drop ((sint.Z q).toNat + 1 + 1)).take
              ((UInt8.ofBitVec xl).toNat - 0x80)).dropWhile (· == 0) =
            ((toU8 input).drop (sint.Z p3).toNat).take (sint.Z lb3).toNat := by
          rw [dropWhile_window_of_zeros (pos := (sint.Z p3).toNat) (lb := (sint.Z lb3).toNat)
            (by omega) (by change _ = _ + (xl.toNat - 128); omega)
            (fun j hj hj' => getElem?_toU8 (Hz4 j (by omega) hj'))]
          apply dropWhile_window_of_exit
          rcases Hz5 with h | ⟨y, hy, hne⟩
          · left; omega
          · right; exact ⟨_, getElem?_toU8 hy, fun h => hne (congrArg UInt8.toBitVec h)⟩
        have HdigLen : ((((toU8 input).drop ((sint.Z q).toNat + 1 + 1)).take
              ((UInt8.ofBitVec xl).toNat - 0x80)).dropWhile (· == 0)).length =
                  (sint.Z lb3).toNat := by
          rw [Hdig, length_window (by rw [HL]; omega)]
        have HrlLong := readIntegerLength_long Hxlu Hlong
          (by rw [HL]; change xl.toNat - 128 ≤ _; omega)
        try wp_auto
        wp_if_destruct
        · -- Four or more significant length bytes.
          have H : Der.parseLax (toU8 input) = none := by
            rw [Hk, readThen_eq_none (readInteger_eq_none_of_length Hxtu (by
              rw [HrlLong, HdigLen, ite_eq_right (by word)]))]
          iright
          isplitr
          · ipureintro; trivial
          iframe
          ipureintro; exact H
        have Hlb3 : sint.Z lb3 < 4 := by
          have : sint.Z (W64 4) = 4 := rfl
          omega
        -- Read the significant length bytes big-endian.
        ihave IH : iprop(∃ (p4 lb4 rl4 : w64),
            "pos" ∷ pos_ptr ↦ p4 ∗ "lenbyte" ∷ lenbyte_ptr ↦ lb4 ∗ "slen" ∷ slen_ptr ↦ rl4 ∗
            "Hs" ∷ sl ↦*{dq} input ∗ "input" ∷ input_ptr ↦ sl ∗
            "%Ha" ∷ ⌜sint.Z p3 ≤ sint.Z p4 ∧ sint.Z p4 + sint.Z lb4 = sint.Z p3 + sint.Z lb3 ∧
              0 ≤ sint.Z lb4 ∧
              sint.Z rl4 = (natOfBytes (((toU8 input).drop (sint.Z p3).toNat).take
                ((sint.Z p4).toNat - (sint.Z p3).toNat)) : Int)⌝) $$ [pos lenbyte slen Hs input]
        · iexists _, _, _
          iframe
          ipureintro
          refine ⟨le_rfl, rfl, Hz3, ?_⟩
          simp [natOfBytes]
        wp_for IH
        wp_if_destruct
        · obtain ⟨Ha1, Ha2, Ha3, Ha4⟩ := Ha
          have Hb4 : 0 ≤ sint.Z p4 ∧ sint.Z p4 < sint.Z sl.len := by constructor <;> word
          obtain ⟨y, Hy⟩ : ∃ y, input[(sint.Z p4).toNat]? = some y :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          simp only [Hb4, _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index sl (sint.Z p4) input dq y Hb4.1 $$ [Hs] with Hs
          · iframe; ipureintro; exact Hy
          try wp_auto
          have Hk4 : (sint.Z p4).toNat - (sint.Z p3).toNat ≤ 3 := by omega
          have Hrl4 : sint.Z rl4 < 2 ^ 24 := by
            have := natOfBytes_window_lt (L := toU8 input) (P := (sint.Z p3).toNat)
              (k := (sint.Z p4).toNat - (sint.Z p3).toNat) (by rw [HL]; omega)
            have : (256 : Nat) ^ ((sint.Z p4).toNat - (sint.Z p3).toNat) ≤ 256 ^ 3 :=
              Nat.pow_le_pow_right (by norm_num) Hk4
            omega
          have Hrl0 : 0 ≤ sint.Z rl4 := by omega
          wp_for_post
          iframe
          iexists _, _, _
          iframe
          ipureintro
          refine ⟨by word, by word, by word, ?_⟩
          rw [sint_shiftLeft_8_add rl4 y Hrl0 Hrl4, Ha4,
            show (sint.Z (p4 + W64 1)).toNat = (sint.Z p4).toNat + 1 by word,
            natOfBytes_window_step (by omega) (getElem?_toU8 Hy)]
          push_cast
          rfl
        · -- All length bytes read.
          obtain ⟨Ha1, Ha2, Ha3, Ha4⟩ := Ha
          have Hlb4 : sint.Z lb4 = 0 := by
            have : sint.Z (W64 0) = 0 := rfl
            omega
          have Hp4 : (sint.Z p4).toNat - (sint.Z p3).toNat = (sint.Z lb3).toNat := by omega
          rw [Hp4] at Ha4
          have Hrl4 : sint.Z rl4 < 2 ^ 24 := by
            have := natOfBytes_window_lt (L := toU8 input) (P := (sint.Z p3).toNat)
              (k := (sint.Z lb3).toNat) (by rw [HL]; omega)
            have : (256 : Nat) ^ (sint.Z lb3).toNat ≤ 256 ^ 3 :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          ileft
          wp_join_done
          iexists _, _, _
          iframe
          ipureintro
          refine ⟨by omega, by omega, by omega, Hrl4, ?_⟩
          rw [HrlLong, HdigLen, ite_eq_left (by omega), Hdig,
            show (sint.Z rl4).toNat = natOfBytes (((toU8 input).drop (sint.Z p3).toNat).take
              (sint.Z lb3).toNat) by omega,
            show (sint.Z p4).toNat = (sint.Z q).toNat + 1 + 1 + ((UInt8.ofBitVec xl).toNat - 128) by
              change _ = _ + (xl.toNat - 128); omega]
    iintro HQ
    icases HQ with (⟨%Hv, %p2s, %lb2, %rls, pos, lenbyte, slen, rpos, rlen, Hs, res0, result, input,
      inputlen, %Hq⟩ | ⟨%Hv, res0, Hs, %Hn⟩)
    rotate_left
    · subst Hv
      wp_auto
      rw [Hn, laxSignatureOf_none]
      iapply HΦ $$ Hs
    subst Hv
    obtain ⟨Hq1, Hq2, Hq3, Hq4, Hq5⟩ := Hq
    have Hrt := readThen_of_length (G := fun sBytes _ => some (Der.laxValues rB sBytes))
      Hxtu Hq5
    try wp_auto
    -- The content of `s` must be present.
    wp_if_destruct
    · have H : Der.parseLax (toU8 input) = none := by
        rw [Hk, Hrt, ite_eq_right (by rw [HL]; word)]
      rw [H, laxSignatureOf_none]
      iapply HΦ $$ Hs
    have Hsin : (sint.Z rls).toNat ≤ (toU8 input).length - (sint.Z p2s).toNat := by
      rw [HL]; word
    rw [ite_eq_left Hsin] at Hrt
    have Hk3 : Der.parseLax (toU8 input) = some (Der.laxValues rB
        (((toU8 input).drop (sint.Z p2s).toNat).take (sint.Z rls).toNat)) := by
      rw [Hk, Hrt]
    try wp_auto
    have HrL : sint.Z p2 + sint.Z rl ≤ input.length := by
      have := Hrin; rw [HL] at this; omega
    have HsL : sint.Z p2s + sint.Z rls ≤ input.length := by
      have := Hsin; rw [HL] at this; omega
    -- Skip the leading zeros of `r`.
    wp_join iprop(∃ (p3 lb3 : w64), rpos_ptr ↦ p3 ∗ rlen_ptr ↦ lb3 ∗ sl ↦*{dq} input ∗
        input_ptr ↦ sl ∗
        ⌜sint.Z p2 ≤ sint.Z p3 ∧
          sint.Z p3 + sint.Z lb3 = sint.Z p2 + sint.Z rl ∧
          0 ≤ sint.Z lb3 ∧
          (∀ j : Nat, (sint.Z p2).toNat ≤ j → j < (sint.Z p3).toNat →
            input[j]? = some (W8 0)) ∧
          (sint.Z lb3 = 0 ∨ ∃ y, input[(sint.Z p3).toNat]? = some y ∧ y ≠ W8 0)⌝) at next
      with [rpos rlen Hs input] as ⟨%p3r, %lb3r, rpos, rlen, Hs, input, %Hzr⟩
    · ihave IH : iprop(∃ (p3 lb3 : w64),
          "rpos" ∷ rpos_ptr ↦ p3 ∗ "rlen" ∷ rlen_ptr ↦ lb3 ∗ "Hs" ∷ sl ↦*{dq} input ∗
          "input" ∷ input_ptr ↦ sl ∗
          "%Hz" ∷ ⌜sint.Z p2 ≤ sint.Z p3 ∧
            sint.Z p3 + sint.Z lb3 = sint.Z p2 + sint.Z rl ∧
            0 ≤ sint.Z lb3 ∧
            (∀ j : Nat, (sint.Z p2).toNat ≤ j → j < (sint.Z p3).toNat →
              input[j]? = some (W8 0))⌝) $$ [rpos rlen Hs input]
      · iexists _, _
        iframe
        ipureintro
        refine ⟨le_rfl, rfl, by omega, ?_⟩
        intro j hj hj'
        omega
      wp_for IH
      wp_if_destruct
      · have Hb3 : 0 ≤ sint.Z p3 ∧ sint.Z p3 < sint.Z sl.len := by
          obtain ⟨h1, h2, h3, -⟩ := Hz
          constructor <;> word
        obtain ⟨y, Hy⟩ : ∃ y, input[(sint.Z p3).toNat]? = some y :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        simp only [Hb3, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl (sint.Z p3) input dq y Hb3.1 $$ [Hs] with Hs
        · iframe; ipureintro; exact Hy
        wp_if_destruct
        · -- A zero digit: skip it.
          try wp_auto
          wp_for_post
          iframe
          iexists _, _
          iframe
          ipureintro
          obtain ⟨h1, h2, h3, h4⟩ := Hz
          refine ⟨by word, by word, by word, ?_⟩
          intro j hj hj'
          by_cases hlt : j < (sint.Z p3).toNat
          · exact h4 j hj hlt
          · have : j = (sint.Z p3).toNat := by word
            subst this
            have Hy0 : y = W8 0 := by simpa only [intoVal_eq_iff, decide_eq_true_eq] using Hif
            rw [Hy, Hy0]
        · -- A nonzero digit: stop.
          have Hy0 : y ≠ W8 0 := by intro h; subst h; exact Hif (by simp)
          try wp_auto
          simp only [Hy0, decide_false, Bool.false_eq_true, ↓reduceIte]
          wp_join_done
          iexists _, _
          iframe
          ipureintro
          obtain ⟨h1, h2, h3, h4⟩ := Hz
          exact ⟨h1, h2, h3, h4, Or.inr ⟨y, Hy, Hy0⟩⟩
      · -- No digits left.
        try wp_auto
        wp_join_done
        iexists _, _
        iframe
        ipureintro
        obtain ⟨h1, h2, h3, h4⟩ := Hz
        exact ⟨h1, h2, h3, h4, Or.inl (by word)⟩
    obtain ⟨Hr1, Hr2, Hr3, Hr4, Hr5⟩ := Hzr
    have HdR : rB.dropWhile (· == 0) =
        ((toU8 input).drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat := by
      rw [HrB, dropWhile_window_of_zeros (pos := (sint.Z p3r).toNat) (lb := (sint.Z lb3r).toNat)
        (by omega) (by omega) (fun j hj hj' => getElem?_toU8 (Hr4 j hj hj'))]
      apply dropWhile_window_of_exit
      rcases Hr5 with h | ⟨y, hy, hne⟩
      · left; omega
      · right; exact ⟨_, getElem?_toU8 hy, fun h => hne (congrArg UInt8.toBitVec h)⟩
    try wp_auto
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ result
    iStructNamed result
    have Hz32 : (zero_val scriptcrypto.laxSignature).r' =
        (array.mk 32 (List.replicate 32 (W8 0)) : GoArray w8 32) := rfl
    rw [Hz32]
    -- Copy the significant bytes of `r` into `result.r`, unless there are more than 32.
    wp_join iprop(∃ (ov : Bool) (ra : List w8), overflow_ptr ↦ ov ∗
        structFieldRef scriptcrypto.laxSignature go!"r" result_ptr ↦
            (array.mk 32 ra : GoArray w8 32) ∗
        rpos_ptr ↦ p3r ∗ rlen_ptr ↦ lb3r ∗ sl ↦*{dq} input ∗ input_ptr ↦ sl ∗
        ⌜ra.length = 32 ∧ ov = decide (32 < sint.Z lb3r) ∧
          (sint.Z lb3r ≤ 32 → toU8 ra = List.replicate (32 - (sint.Z lb3r).toNat) 0 ++
            ((toU8 input).drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat)⌝) at next
      with [overflow r rpos rlen Hs input] as ⟨%ovr, %ra, overflow, r, rpos, rlen, Hs, input, %Hra⟩
    · wp_if_destruct
      · try wp_auto
        wp_join_done
        iexists _, _
        iframe
        ipureintro
        refine ⟨by simp, ?_, fun h => absurd h (by word)⟩
        have : sint.Z (W64 32) = 32 := rfl
        exact (decide_eq_true (by omega)).symm
      · have Hn32 : sint.Z lb3r ≤ 32 := by
          have : sint.Z (W64 32) = 32 := rfl
          omega
        have HwL : ((input.drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat).length =
            (sint.Z lb3r).toNat := length_window (by omega)
        try wp_auto
        ihave IH : iprop(∃ (k : w64),
            "i" ∷ i_ptr ↦ k ∗
            "r" ∷ structFieldRef scriptcrypto.laxSignature go!"r" result_ptr ↦
              (array.mk 32 (List.replicate (32 - (sint.Z lb3r).toNat) (W8 0) ++
                ((input.drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat).take (sint.Z k).toNat ++
                List.replicate ((sint.Z lb3r).toNat - (sint.Z k).toNat) (W8 0)) : GoArray w8 32) ∗
            "rpos" ∷ rpos_ptr ↦ p3r ∗ "rlen" ∷ rlen_ptr ↦ lb3r ∗
            "Hs" ∷ sl ↦*{dq} input ∗ "input" ∷ input_ptr ↦ sl ∗
            "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z lb3r⌝) $$ [i r rpos rlen Hs input]
        · iexists _
          iframe
          isplitl
          · iExactEq r
            congr 2
            rw [show (sint.Z (W64 0)).toNat = 0 from rfl, List.take_zero, List.append_nil,
              Nat.sub_zero, ← List.replicate_add]
            congr 1; omega
          · ipureintro
            have : sint.Z (W64 0) = 0 := rfl
            exact ⟨by omega, by omega⟩
        wp_for IH
        wp_if_destruct
        · have HK : (sint.Z k).toNat < (sint.Z lb3r).toNat := by omega
          obtain ⟨y, Hy⟩ : ∃ y, input[(sint.Z (p3r + k)).toNat]? = some y :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
          have Hbi : 0 ≤ sint.Z (p3r + k) ∧ sint.Z (p3r + k) < sint.Z sl.len := by
            constructor <;> word
          simp only [Hbi, _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index sl (sint.Z (p3r + k)) input dq y Hbi.1 $$ [Hs] with Hs
          · iframe; ipureintro; exact Hy
          try wp_auto
          have Hwy : ((input.drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat)[(sint.Z k).toNat]'
              (by omega) = y := by
            have h := List.getElem?_eq_getElem (l := (input.drop (sint.Z p3r).toNat).take
              (sint.Z lb3r).toNat) (show (sint.Z k).toNat < _ by omega)
            rw [List.getElem?_take, ite_eq_left HK, List.getElem?_drop,
              show (sint.Z p3r).toNat + (sint.Z k).toNat = (sint.Z (p3r + k)).toNat by word,
                  Hy] at h
            exact (Option.some.inj h).symm
          have Hidx : (sint.Z (W64 32 - lb3r + k)).toNat =
              (32 - (sint.Z lb3r).toNat) + (sint.Z k).toNat := by word
          have Hbi2 : 0 ≤ sint.Z (W64 32 - lb3r + k) ∧ sint.Z (W64 32 - lb3r + k) < 32 := by
            constructor <;> word
          obtain ⟨o, Ho⟩ : ∃ o, (List.replicate (32 - (sint.Z lb3r).toNat) (W8 0) ++
              ((input.drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat).take (sint.Z k).toNat ++
              List.replicate ((sint.Z lb3r).toNat - (sint.Z k).toNat) (W8 0))[
                (sint.Z (W64 32 - lb3r + k)).toNat]? = some o :=
            ⟨_, List.getElem?_eq_getElem (by rw [Hidx]; simp; omega)⟩
          icases array_acc (V := w8) _ (sint.Z (W64 32 - lb3r + k)) (DFrac.own 1) 32 _ o Hbi2.1 Ho
            $$ r with ⟨Hok, Hclose⟩
          simp only [Hbi2, _root_.and_self, ↓reduceIte]
          wp_auto
          ihave r := Hclose $$ %_ Hok
          wp_for_post
          iframe
          iexists _
          iframe
          isplitl
          · iExactEq r
            congr 2
            rw [Hidx, ← Hwy, copy_step (W8 0) _ HwL HK,
              show (sint.Z (k + W64 1)).toNat = (sint.Z k).toNat + 1 by word]
          · ipureintro; exact ⟨by word, by word⟩
        · have HKn : (sint.Z k).toNat = (sint.Z lb3r).toNat := by omega
          rw [HKn, List.take_of_length_le (by omega), Nat.sub_self, List.replicate_zero,
            List.append_nil]
          wp_join_done
          iexists _, _
          iframe
          ipureintro
          refine ⟨by simp; omega, (decide_eq_false (by omega)).symm, fun _ => ?_⟩
          simp only [toU8, List.map_append, List.map_replicate, List.map_take, List.map_drop]
          rfl
    · obtain ⟨Hra1, Hra2, Hra3⟩ := Hra
      -- Skip the leading zeros of `s`.
      wp_join iprop(∃ (p3 lb3 : w64), spos_ptr ↦ p3 ∗ slen_ptr ↦ lb3 ∗ sl ↦*{dq} input ∗
          input_ptr ↦ sl ∗
          ⌜sint.Z p2s ≤ sint.Z p3 ∧
            sint.Z p3 + sint.Z lb3 = sint.Z p2s + sint.Z rls ∧
            0 ≤ sint.Z lb3 ∧
            (∀ j : Nat, (sint.Z p2s).toNat ≤ j → j < (sint.Z p3).toNat →
              input[j]? = some (W8 0)) ∧
            (sint.Z lb3 = 0 ∨ ∃ y, input[(sint.Z p3).toNat]? = some y ∧ y ≠ W8 0)⌝) at next
        with [spos slen Hs input] as ⟨%p3s, %lb3s, spos, slen, Hs, input, %Hzs⟩
      · ihave IH : iprop(∃ (p3 lb3 : w64),
            "spos" ∷ spos_ptr ↦ p3 ∗ "slen" ∷ slen_ptr ↦ lb3 ∗ "Hs" ∷ sl ↦*{dq} input ∗
            "input" ∷ input_ptr ↦ sl ∗
            "%Hz" ∷ ⌜sint.Z p2s ≤ sint.Z p3 ∧
              sint.Z p3 + sint.Z lb3 = sint.Z p2s + sint.Z rls ∧
              0 ≤ sint.Z lb3 ∧
              (∀ j : Nat, (sint.Z p2s).toNat ≤ j → j < (sint.Z p3).toNat →
                input[j]? = some (W8 0))⌝) $$ [spos slen Hs input]
        · iexists _, _
          iframe
          ipureintro
          refine ⟨le_rfl, rfl, by omega, ?_⟩
          intro j hj hj'
          omega
        wp_for IH
        wp_if_destruct
        · have Hb3 : 0 ≤ sint.Z p3 ∧ sint.Z p3 < sint.Z sl.len := by
            obtain ⟨h1, h2, h3, -⟩ := Hz
            constructor <;> word
          obtain ⟨y, Hy⟩ : ∃ y, input[(sint.Z p3).toNat]? = some y :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          simp only [Hb3, _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index sl (sint.Z p3) input dq y Hb3.1 $$ [Hs] with Hs
          · iframe; ipureintro; exact Hy
          wp_if_destruct
          · -- A zero digit: skip it.
            try wp_auto
            wp_for_post
            iframe
            iexists _, _
            iframe
            ipureintro
            obtain ⟨h1, h2, h3, h4⟩ := Hz
            refine ⟨by word, by word, by word, ?_⟩
            intro j hj hj'
            by_cases hlt : j < (sint.Z p3).toNat
            · exact h4 j hj hlt
            · have : j = (sint.Z p3).toNat := by word
              subst this
              have Hy0 : y = W8 0 := by simpa only [intoVal_eq_iff, decide_eq_true_eq] using Hif
              rw [Hy, Hy0]
          · -- A nonzero digit: stop.
            have Hy0 : y ≠ W8 0 := by intro h; subst h; exact Hif (by simp)
            try wp_auto
            simp only [Hy0, decide_false, Bool.false_eq_true, ↓reduceIte]
            wp_join_done
            iexists _, _
            iframe
            ipureintro
            obtain ⟨h1, h2, h3, h4⟩ := Hz
            exact ⟨h1, h2, h3, h4, Or.inr ⟨y, Hy, Hy0⟩⟩
        · -- No digits left.
          try wp_auto
          wp_join_done
          iexists _, _
          iframe
          ipureintro
          obtain ⟨h1, h2, h3, h4⟩ := Hz
          exact ⟨h1, h2, h3, h4, Or.inl (by word)⟩
      obtain ⟨Hs1, Hs2, Hs3, Hs4, Hs5⟩ := Hzs
      have HdS : (((toU8 input).drop (sint.Z p2s).toNat).take (sint.Z rls).toNat).dropWhile
          (· == 0) = ((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat := by
        rw [dropWhile_window_of_zeros (pos := (sint.Z p3s).toNat) (lb := (sint.Z lb3s).toNat)
          (by omega) (by omega) (fun j hj hj' => getElem?_toU8 (Hs4 j hj hj'))]
        apply dropWhile_window_of_exit
        rcases Hs5 with h | ⟨y, hy, hne⟩
        · left; omega
        · right; exact ⟨_, getElem?_toU8 hy, fun h => hne (congrArg UInt8.toBitVec h)⟩
      try wp_auto
      have Hz32s : (zero_val scriptcrypto.laxSignature).s' =
          (array.mk 32 (List.replicate 32 (W8 0)) : GoArray w8 32) := rfl
      rw [Hz32s]
      irename s => sf
      -- Copy the significant bytes of `s` into `result.s`, unless there are more than 32.
      wp_join iprop(∃ (ov : Bool) (sa : List w8), overflow_ptr ↦ ov ∗
          structFieldRef scriptcrypto.laxSignature go!"s" result_ptr ↦
              (array.mk 32 sa : GoArray w8 32) ∗
          spos_ptr ↦ p3s ∗ slen_ptr ↦ lb3s ∗ sl ↦*{dq} input ∗ input_ptr ↦ sl ∗
          ⌜sa.length = 32 ∧ (ov = true ↔ (ovr = true ∨ 32 < sint.Z lb3s)) ∧
            (sint.Z lb3s ≤ 32 → toU8 sa = List.replicate (32 - (sint.Z lb3s).toNat) 0 ++
              ((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat)⌝) at next
        with [overflow sf spos slen Hs input] as ⟨%ovs, %sa, overflow, sf, spos, slen, Hs,
            input, %Hsa⟩
      · wp_if_destruct
        · try wp_auto
          wp_join_done
          iexists _, _
          iframe
          ipureintro
          refine ⟨by simp, ?_, fun h => absurd h (by word)⟩
          exact iff_of_true rfl (Or.inr (by have : sint.Z (W64 32) = 32 := rfl; omega))
        · have Hn32 : sint.Z lb3s ≤ 32 := by
            have : sint.Z (W64 32) = 32 := rfl
            omega
          have HwL : ((input.drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat).length =
              (sint.Z lb3s).toNat := length_window (by omega)
          try wp_auto
          ihave IH : iprop(∃ (k : w64),
              "i" ∷ i_ptr ↦ k ∗
              "sf" ∷ structFieldRef scriptcrypto.laxSignature go!"s" result_ptr ↦
                (array.mk 32 (List.replicate (32 - (sint.Z lb3s).toNat) (W8 0) ++
                  ((input.drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat).take
                      (sint.Z k).toNat ++
                  List.replicate ((sint.Z lb3s).toNat - (sint.Z k).toNat) (W8 0)) : GoArray w8 32) ∗
              "spos" ∷ spos_ptr ↦ p3s ∗ "slen" ∷ slen_ptr ↦ lb3s ∗
              "Hs" ∷ sl ↦*{dq} input ∗ "input" ∷ input_ptr ↦ sl ∗
              "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z lb3s⌝) $$ [i sf spos slen Hs input]
          · iexists _
            iframe
            isplitl
            · iExactEq sf
              congr 2
              rw [show (sint.Z (W64 0)).toNat = 0 from rfl, List.take_zero, List.append_nil,
                Nat.sub_zero, ← List.replicate_add]
              congr 1; omega
            · ipureintro
              have : sint.Z (W64 0) = 0 := rfl
              exact ⟨by omega, by omega⟩
          wp_for IH
          wp_if_destruct
          · have HK : (sint.Z k).toNat < (sint.Z lb3s).toNat := by omega
            obtain ⟨y, Hy⟩ : ∃ y, input[(sint.Z (p3s + k)).toNat]? = some y :=
              ⟨_, List.getElem?_eq_getElem (by word)⟩
            have Hbi : 0 ≤ sint.Z (p3s + k) ∧ sint.Z (p3s + k) < sint.Z sl.len := by
              constructor <;> word
            simp only [Hbi, _root_.and_self, ↓reduceIte]
            wp_apply wp_load_slice_index sl (sint.Z (p3s + k)) input dq y Hbi.1 $$ [Hs] with Hs
            · iframe; ipureintro; exact Hy
            try wp_auto
            have Hwy : ((input.drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat)[(sint.Z k).toNat]'
                (by omega) = y := by
              have h := List.getElem?_eq_getElem (l := (input.drop (sint.Z p3s).toNat).take
                (sint.Z lb3s).toNat) (show (sint.Z k).toNat < _ by omega)
              rw [List.getElem?_take, ite_eq_left HK, List.getElem?_drop,
                show (sint.Z p3s).toNat + (sint.Z k).toNat = (sint.Z (p3s + k)).toNat by word,
                    Hy] at h
              exact (Option.some.inj h).symm
            have Hidx : (sint.Z (W64 32 - lb3s + k)).toNat =
                (32 - (sint.Z lb3s).toNat) + (sint.Z k).toNat := by word
            have Hbi2 : 0 ≤ sint.Z (W64 32 - lb3s + k) ∧ sint.Z (W64 32 - lb3s + k) < 32 := by
              constructor <;> word
            obtain ⟨o, Ho⟩ : ∃ o, (List.replicate (32 - (sint.Z lb3s).toNat) (W8 0) ++
                ((input.drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat).take (sint.Z k).toNat ++
                List.replicate ((sint.Z lb3s).toNat - (sint.Z k).toNat) (W8 0))[
                  (sint.Z (W64 32 - lb3s + k)).toNat]? = some o :=
              ⟨_, List.getElem?_eq_getElem (by rw [Hidx]; simp; omega)⟩
            icases array_acc (V := w8) _ (sint.Z (W64 32 - lb3s + k)) (DFrac.own 1) 32 _ o Hbi2.1 Ho
              $$ sf with ⟨Hok, Hclose⟩
            simp only [Hbi2, _root_.and_self, ↓reduceIte]
            wp_auto
            ihave sf := Hclose $$ %_ Hok
            wp_for_post
            iframe
            iexists _
            iframe
            isplitl
            · iExactEq sf
              congr 2
              rw [Hidx, ← Hwy, copy_step (W8 0) _ HwL HK,
                show (sint.Z (k + W64 1)).toNat = (sint.Z k).toNat + 1 by word]
            · ipureintro; exact ⟨by word, by word⟩
          · have HKn : (sint.Z k).toNat = (sint.Z lb3s).toNat := by omega
            rw [HKn, List.take_of_length_le (by omega), Nat.sub_self, List.replicate_zero,
              List.append_nil]
            wp_join_done
            iexists _, _
            iframe
            ipureintro
            refine ⟨by simp; omega, (or_iff_left (by omega)).symm, fun _ => ?_⟩
            simp only [toU8, List.map_append, List.map_replicate, List.map_take, List.map_drop]
            rfl
      · obtain ⟨Hsa1, Hsa2, Hsa3⟩ := Hsa
        -- The value of the parse, from the two leading-zero-free windows.
        have Hval := laxValues_eq_of_digits HdR HdS
        rw [Hval] at Hk3
        have HdRlen : (((toU8 input).drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat).length =
            (sint.Z lb3r).toNat := length_window (by rw [HL]; omega)
        have HdSlen : (((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat).length =
            (sint.Z lb3s).toNat := length_window (by rw [HL]; omega)
        have Hzero : laxSignatureOf (some (0, 0)) =
            scriptcrypto.laxSignature.mk (zero_val (GoArray w8 32)) (zero_val (GoArray w8 32))
              true := rfl
        cases ovs
        · -- Neither integer has more than 32 significant bytes: range-check both.
          have Hr32 : sint.Z lb3r ≤ 32 := by
            have := Hsa2.not.mp (by simp); have := Hra2; simp_all
          have Hs32 : sint.Z lb3s ≤ 32 := by
            have := Hsa2.not.mp (by simp); omega
          have HraV := Hra3 Hr32
          have HsaV := Hsa3 Hs32
          have HrE := replicate_append_eq_bytesOfNat
            (d := ((toU8 input).drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat) (by omega)
          rw [HdRlen] at HrE
          rw [HrE] at HraV
          have HsE := replicate_append_eq_bytesOfNat
            (d := ((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat) (by omega)
          rw [HdSlen] at HsE
          rw [HsE] at HsaV
          have HvR := natOfBytes_window_lt (L := toU8 input) (P := (sint.Z p3r).toNat)
            (k := (sint.Z lb3r).toNat) (by rw [HL]; omega)
          have HvS := natOfBytes_window_lt (L := toU8 input) (P := (sint.Z p3s).toNat)
            (k := (sint.Z lb3s).toNat) (by rw [HL]; omega)
          have HvR' : natOfBytes (((toU8 input).drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat) <
              256 ^ 32 := lt_of_lt_of_le HvR (Nat.pow_le_pow_right (by norm_num) (by omega))
          have HvS' : natOfBytes (((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat) <
              256 ^ 32 := lt_of_lt_of_le HvS (Nat.pow_le_pow_right (by norm_num) (by omega))
          try wp_auto
          ihave Hrsl := slice_array (GF := GF) _ _ (array.mk 32 ra) (by simp [Hra1]) $$ r
          rw [slice_arrayIndexRef_zero]
          wp_apply wpScalarBelowOrder _ ra (DFrac.own 1) $$ [Hrsl Hg] as Hrsl
          · iframe; iexact Hg
          ihave r := array_of_slice _ _ $$ Hrsl
          rw [HraV, scalarBelowOrder_bytesOfNat HvR']
          by_cases hR : natOfBytes (((toU8 input).drop (sint.Z p3r).toNat).take
              (sint.Z lb3r).toNat) <
              groupOrder
          · simp only [hR, decide_true]
            try wp_auto
            ihave Hssl := slice_array (GF := GF) _ _ (array.mk 32 sa) (by simp [Hsa1]) $$ sf
            rw [slice_arrayIndexRef_zero]
            wp_apply wpScalarBelowOrder _ sa (DFrac.own 1) $$ [Hssl Hg] as Hssl
            · iframe; iexact Hg
            ihave sf := array_of_slice _ _ $$ Hssl
            rw [HsaV, scalarBelowOrder_bytesOfNat HvS']
            by_cases hS : natOfBytes (((toU8 input).drop (sint.Z p3s).toNat).take
                (sint.Z lb3s).toNat) < groupOrder
            · -- Both in range: the parse is the two values.
              simp only [hS, decide_true]
              try wp_auto
              ihave result : result_ptr ↦ (scriptcrypto.laxSignature.mk (array.mk 32 ra)
                  (array.mk 32 sa) true) $$ [r sf parsed]
              · iapply typedPointsto_combine _ _ _ Hnn
                simp only [TypedPointsto.typedPointstoDef]
                iframe
              wp_auto
              have Hc : (((toU8 input).drop (sint.Z p3r).toNat).take
                  (sint.Z lb3r).toNat).length ≤ 32 ∧
                  (((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat).length ≤ 32 ∧
                  natOfBytes (((toU8 input).drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat) <
                    groupOrder ∧
                  natOfBytes (((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat) <
                    groupOrder := ⟨by omega, by omega, hR, hS⟩
              have Hres : laxSignatureOf (Der.parseLax (toU8 input)) =
                  scriptcrypto.laxSignature.mk (array.mk 32 ra) (array.mk 32 sa) true := by
                rw [Hk3, ite_eq_left Hc]
                simp only [laxSignatureOf, laxSignatureBytes]
                rw [← HraV, ← HsaV, ofU8_toU8, ofU8_toU8]
              rw [Hres]
              iapply HΦ $$ Hs
            · have Hc : ¬ ((((toU8 input).drop (sint.Z p3r).toNat).take
                  (sint.Z lb3r).toNat).length ≤ 32 ∧
                  (((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat).length ≤ 32 ∧
                  natOfBytes (((toU8 input).drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat) <
                    groupOrder ∧
                  natOfBytes (((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat) <
                    groupOrder) := fun h => hS h.2.2.2
              simp only [hS, decide_false]
              try wp_auto
              lax_zero_finish
          · have Hc : ¬ ((((toU8 input).drop (sint.Z p3r).toNat).take
              (sint.Z lb3r).toNat).length ≤ 32 ∧
                (((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat).length ≤ 32 ∧
                natOfBytes (((toU8 input).drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat) <
                  groupOrder ∧
                natOfBytes (((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat) <
                  groupOrder) := fun h => hR h.2.2.1
            simp only [hR, decide_false]
            try wp_auto
            lax_zero_finish
        · -- More than 32 significant bytes: the pair is `(0, 0)`.
          have Hc : ¬ ((((toU8 input).drop (sint.Z p3r).toNat).take
              (sint.Z lb3r).toNat).length ≤ 32 ∧
              (((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat).length ≤ 32 ∧
              natOfBytes (((toU8 input).drop (sint.Z p3r).toNat).take (sint.Z lb3r).toNat) <
                groupOrder ∧
              natOfBytes (((toU8 input).drop (sint.Z p3s).toNat).take (sint.Z lb3s).toNat) <
                groupOrder) := by
            rw [HdRlen, HdSlen]
            intro h
            rcases Hsa2.mp rfl with h1 | h1
            · rw [Hra2] at h1; simp only [decide_eq_true_eq] at h1; omega
            · omega
          try wp_auto
          lax_zero_finish
  · have H : Der.parseLax (toU8 input) = none :=
      parseLax_eq_none_of_ne (getElem?_toU8 Hx0) (fun h => Hif (congrArg UInt8.toBitVec h))
    rw [H, laxSignatureOf_none]
    iapply HΦ $$ Hs

end
end TxscriptCrypto
end Perennial
