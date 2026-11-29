import Txscript.Stack.Peek
import BtcVerified.Script.Interpreter.Operations

/-!
  # Pushing Booleans and numbers

  `PushBool` pushes `fromBool(val)`: a fresh `[]byte{1}` for true and the nil
  slice for false, the interpreter's `encodeBool`. `PushInt` pushes
  `val.Bytes()`, the fork's minimal Script number encoding of an `int64`.

  `Bytes` returns nil for zero; otherwise it negates a negative value, appends
  the low byte and shifts right by eight while the value is positive, and
  then either appends a sign byte (`0x80` or `0x00`) when the top byte's high
  bit is set, or sets that bit for a negative value. The loop invariant: the
  bytes so far followed by the magnitude bytes of what is left of the value
  are the magnitude bytes of `|n|`; the termination measure is the remaining
  value, which a backedge replaces by its quotient by 256. After the loop the
  bytes are `magnitudeBytes |n|`, and the sign handling is the case split of
  `ScriptNum.encode`.

  `Bytes` panics on `math.MinInt64`: `-n` overflows to itself, the loop does
  not run, and `result[len(result)-1]` indexes an empty slice. `ScriptNum.encode`
  is total, so the triples assume `n ≠ -2 ^ 63`; Script arithmetic stays far
  below that bound.

  Checked claims:
  * `fromBool b` returns a slice holding `boolBytes b`, which maps to
    `encodeBool b`.
  * `PushBool b` pushes `boolBytes b`.
  * One iteration of the encoding loop: the low byte of a positive value,
    then the magnitude of the value shifted right by eight, is the value's
    magnitude.
  * `encode` splits on the magnitude's top byte.
  * `Bytes` on `n ≠ -2 ^ 63` returns a slice holding bytes that map to
    `ScriptNum.encode n`; `PushInt n` pushes those bytes.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

/-- The bytes `fromBool` returns: `[0x01]` for true, none for false. -/
def boolBytes (b : Bool) : List w8 := if b then [W8 1] else []

/-- As interpreter bytes, `boolBytes` is the interpreter's `encodeBool`. -/
theorem boolBytes_map (b : Bool) :
    (boolBytes b).map UInt8.ofBitVec = _root_.BtcVerified.Script.Interpreter.encodeBool b := by
  cases b <;> rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]

attribute [-instance] go.SliceSemantics.composite_literal_slice

omit [txscript.v2.stack.TypeAssumptions] in
/-- `fromBool b` returns a read-only slice holding `boolBytes b`. -/
theorem wpFromBool (b : Bool) :
    {{ (True : IProp GF) }}
      (App (Val #(functions txscript.v2.fromBool [])) (Val #b))
    {{ (sl : GoSlice), RET #sl; sl ↦*□ boolBytes b }} := by
  wp_start as -
  cases b <;> simp only [boolBytes, Bool.false_eq_true, ↓reduceIte]
  · wp_auto
    iapply HΦ
    iapply ownSlice_nil
  · wp_auto
    wp_apply wp_slice_literal [W8 1]
    isplitr
    · ipureintro; rfl
    iintro %single ⟨Hsingle, -⟩
    imod ownSlice_persist $$ Hsingle with #Hsingle
    wp_auto
    iapply HΦ
    iexact Hsingle

/-- `PushBool b` on a represented stack pushes `boolBytes b`. -/
theorem wpPushBool (s : Loc) (minimal : Bool) (items : List (List w8)) (b : Bool) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"PushBool"))
        (Val #b))
    {{ RET #(); ownStack s minimal (boolBytes b :: items) }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpFromBool b as %sl #Hsl
  wp_apply wpPushByteArray s minimal items sl (boolBytes b) $$ [$Hstack $Hsl] as Hstack
  iapply HΦ $$ Hstack

end
end Perennial

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
namespace TxscriptBytes
open _root_.BtcVerified.Script.ScriptNum

/-- An `int64` byte value converted to a Go byte, as a Script byte. -/
theorem ofBitVec_W8 (x : Int) (h : 0 ≤ x) : UInt8.ofBitVec (W8 x) = UInt8.ofNat x.toNat := by
  apply UInt8.toBitVec_inj.mp
  change BitVec.ofInt 8 x = BitVec.ofNat 8 x.toNat
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h]

/-- One iteration of `Bytes`'s encoding loop on a positive `c`: the byte
`c & 0xff` followed by the magnitude of `c >> 8` is the magnitude of `c`. -/
theorem magnitudeBytes_step (c : w64) (hc : 0 < sint.Z c) :
    0 ≤ sint.Z (BitVec.sshiftRight' c (W64 8)) ∧
    UInt8.ofBitVec (W8 (sint.Z (c &&& W64 255))) ::
        magnitudeBytes (sint.Z (BitVec.sshiftRight' c (W64 8))).toNat =
      magnitudeBytes (sint.Z c).toNat := by
  have hc0 : 0 < c.toInt := hc
  have hlt := c.isLt
  have hmsb : c.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    have := BitVec.toInt_eq_toNat_cond c
    split_ifs at this with h
    · exact h
    · omega
  have hc' : c.toInt = c.toNat := BitVec.toInt_eq_toNat_of_msb hmsb
  have h1 : sint.Z (BitVec.sshiftRight' c (W64 8)) = sint.Z c / 256 := by
    change (c.sshiftRight' (W64 8)).toInt = c.toInt / 256
    have hshift : c.sshiftRight' (W64 8) = c >>> 8 := by
      rw [BitVec.sshiftRight', show (W64 8).toNat = 8 from rfl,
        BitVec.sshiftRight_eq_of_msb_false hmsb]
    rw [hshift, BitVec.toInt_eq_toNat_of_msb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      hc']
    · push_cast; rfl
    · rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
  have h2 : sint.Z (c &&& W64 255) = sint.Z c % 256 := by
    change (c &&& W64 255).toInt = c.toInt % 256
    have hand : (c &&& W64 255).toNat = c.toNat % 256 := by
      rw [BitVec.toNat_and, show (W64 255).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [BitVec.toInt_eq_toNat_of_msb, hand, hc']
    · push_cast; rfl
    · rw [BitVec.msb_eq_false_iff_two_mul_lt, hand]
      omega
  refine ⟨by rw [h1]; omega, ?_⟩
  rw [h1, h2, ofBitVec_W8 _ (by omega),
    magnitudeBytes_of_ne_zero (n := (sint.Z c).toNat) (by omega)]
  congr 2 <;> omega

/-- `encode` in terms of the magnitude's top byte: a top byte below `0x80`
carries the sign itself, otherwise a sign byte follows. -/
theorem encode_of_magnitudeBytes (n : Int) (low : List UInt8) (top : UInt8)
    (h : magnitudeBytes n.natAbs = low ++ [top]) :
    encode n = if top.toNat < 128 then low ++ [if n < 0 then top + 0x80 else top]
      else low ++ [top, if n < 0 then 0x80 else 0] := by
  unfold encode
  rw [h, List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp only [List.reverse_reverse]

/-- Setting the sign bit of a byte below `0x80` adds `0x80`. -/
theorem ofBitVec_or_128 (t : BitVec 8) (h : t &&& 128 = 0) :
    UInt8.ofBitVec (t ||| W8 128) = UInt8.ofBitVec t + 0x80 := by
  rw [show (W8 128 : BitVec 8) = 128 from rfl]
  apply UInt8.toBitVec_inj.mp
  change t ||| 128 = t + 128
  rw [BitVec.add_eq_or_of_and_eq_zero t 128 h]

end TxscriptBytes

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.scriptNum.TypeAssumptions]

attribute [-instance] go.SliceSemantics.composite_literal_slice

omit [txscript.v2.stack.TypeAssumptions] in
/-- For `n ≠ -2 ^ 63`, the translated `scriptNum.Bytes` on `n` returns a fully
owned slice whose bytes map to `ScriptNum.encode n`. -/
theorem wpBytes (n : w64) (notMin : sint.Z n ≠ -2 ^ 63) :
    {{ (True : IProp GF) }}
      (App (Val #(methods txscript.v2.scriptNum.ty go!"Bytes" #n))
        (Val #()))
    {{ (sl : GoSlice), RET #sl; ∃ bs : List w8, sl ↦* bs ∗
        ⌜bs.map UInt8.ofBitVec = _root_.BtcVerified.Script.ScriptNum.encode (sint.Z n)⌝ }} := by
  wp_start as -
  wp_auto
  wp_if_destruct
  · iapply HΦ
    iexists []
    isplitl
    · iapply ownSlice_nil
    · ipureintro
      rw [show sint.Z (W64 0) = 0 from rfl]
      simp [_root_.BtcVerified.Script.ScriptNum.encode]
  have Hne : sint.Z n ≠ 0 := fun h => Hif (by word)
  -- The magnitude `a` the loop encodes, as an `int64` word.
  have Hb : -2 ^ 63 ≤ sint.Z n ∧ sint.Z n < 2 ^ 63 := by constructor <;> word
  wp_if_destruct
  · -- Negative: the loop encodes `-n`, which does not overflow.
    have Hneg : sint.Z n < 0 := by
      have : sint.Z (W64 0) = 0 := rfl
      omega
    have Hnegn : sint.Z (-n) = -sint.Z n := by word
    wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 9) ⟨by decide, by decide⟩
      as %sl ⟨Hsl, Hcap, -⟩
    ihave IH : iprop(∃ (c : w64) (bs : List w8) (rs : GoSlice),
        "n" ∷ n_ptr ↦ c ∗ "result" ∷ result_ptr ↦ rs ∗ "Hsl" ∷ rs ↦* bs ∗
        "Hcap" ∷ ownSliceCap w8 rs (DFrac.own 1) ∗
        "%Hc" ∷ ⌜0 ≤ sint.Z c ∧ bs.map UInt8.ofBitVec ++
          _root_.BtcVerified.Script.ScriptNum.magnitudeBytes (sint.Z c).toNat =
          _root_.BtcVerified.Script.ScriptNum.magnitudeBytes (sint.Z n).natAbs⌝)
      $$ [n result Hsl Hcap]
    · iexists -n, [], sl
      iframe
      ipureintro
      have h0 : sint.Z (W64 0) = 0 := rfl
      exact ⟨by omega, by simp; congr 1; omega⟩
    wp_for IH
    try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false]
    wp_if_destruct
    · wp_apply wp_slice_literal [W8 (sint.Z (c &&& W64 255))]
      isplitr
      · ipureintro; rfl
      iintro %single ⟨Hsingle, -⟩
      wp_auto
      wp_apply wp_slice_append (V := w8) (t := go.byte) rs bs _ [W8 (sint.Z (c &&& W64 255))]
        (DFrac.own 1) $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
      wp_for_post
      iframe
      iexists _, _, grown
      iframe
      ipureintro
      have Hpos : 0 < sint.Z c := by
        have : sint.Z (W64 0) = 0 := rfl
        omega
      obtain ⟨Hnn, Hstep⟩ := TxscriptBytes.magnitudeBytes_step c Hpos
      refine ⟨Hnn, ?_⟩
      rw [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append, Hstep]
      exact Hc.2
    · have Hc0 : sint.Z c = 0 := by
        have : sint.Z (W64 0) = 0 := rfl
        omega
      have Hmag : bs.map UInt8.ofBitVec =
          _root_.BtcVerified.Script.ScriptNum.magnitudeBytes (sint.Z n).natAbs := by
        rw [← Hc.2, Hc0]; simp
      have Hnonempty : bs ≠ [] := by
        intro h
        rw [h, List.map_nil, eq_comm,
          _root_.BtcVerified.Script.ScriptNum.magnitudeBytes_of_ne_zero (by omega)] at Hmag
        cases Hmag
      ihave %Hlen := ownSlice_len $$ Hsl
      have HlenZ : (bs.length : Int) = sint.Z rs.len := by
        rw [Hlen.1, show sint.nat rs.len = (sint.Z rs.len).toNat from rfl]; omega
      have Hpos : 0 < bs.length := List.length_pos_iff.mpr Hnonempty
      have Hidx : sint.Z (rs.len - W64 1) = (bs.length : Int) - 1 := by
        rw [HlenZ]; word
      have Hb1 : 0 ≤ sint.Z (rs.len - W64 1) ∧ sint.Z (rs.len - W64 1) < sint.Z rs.len := by
        omega
      simp only [Hb1, _root_.and_self, ↓reduceIte]
      have Hlast : bs[(sint.Z (rs.len - W64 1)).toNat]? = some (bs.getLast Hnonempty) := by
        rw [Hidx, List.getLast_eq_getElem]
        rw [show ((bs.length : Int) - 1).toNat = bs.length - 1 by omega]
        exact List.getElem?_eq_getElem _
      wp_apply wp_load_slice_index rs _ bs (DFrac.own 1) (bs.getLast Hnonempty) Hb1.1
        $$ [Hsl] with Hsl
      · iframe; ipureintro; exact Hlast
      -- The magnitude's top byte decides whether a sign byte follows.
      have Hsplit := List.dropLast_concat_getLast Hnonempty
      have Henc := TxscriptBytes.encode_of_magnitudeBytes (sint.Z n)
        (bs.dropLast.map UInt8.ofBitVec) (UInt8.ofBitVec (bs.getLast Hnonempty))
        (by rw [← Hmag, ← List.map_singleton, ← List.map_append, Hsplit])
      have Htop := _root_.BtcVerified.Script.ScriptNum.and_128_eq_zero_iff (bs.getLast Hnonempty)
      wp_if_destruct
      · have Hlow : (UInt8.ofBitVec (bs.getLast Hnonempty)).toNat < 128 := by
          rw [UInt8.toNat_ofBitVec]; rw [← Htop]; simpa using Hif
        simp only [Hb1, _root_.and_self, ↓reduceIte]
        wp_auto
        simp only [Hb1, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index rs _ bs (DFrac.own 1) (bs.getLast Hnonempty) Hb1.1
          $$ [Hsl] with Hsl
        · iframe; ipureintro; exact Hlast
        wp_apply wp_store_slice_index rs _ bs (bs.getLast Hnonempty ||| W8 128) $$ [Hsl] with Hsl
        · iframe; ipureintro; exact ⟨Hb1.1, by omega⟩
        iapply HΦ
        iexists _
        iframe
        ipureintro
        rw [Henc]
        simp only [Hlow, Hneg, ↓reduceIte]
        have Hand : bs.getLast Hnonempty &&& 128 = 0 := Htop.mpr (by simpa using Hlow)
        rw [Hidx, show ((bs.length : Int) - 1).toNat = bs.dropLast.length by
          simp only [List.length_dropLast]; omega]
        generalize bs.getLast Hnonempty = top at Hsplit Hand ⊢
        conv => lhs; rw [← Hsplit]
        rw [List.dropLast_concat, List.set_append_right _ _ (le_refl _), Nat.sub_self,
          List.set_cons_zero,
          List.map_append, List.map_singleton, TxscriptBytes.ofBitVec_or_128 _ Hand]
      · have Hhigh : ¬ (UInt8.ofBitVec (bs.getLast Hnonempty)).toNat < 128 := by
          rw [UInt8.toNat_ofBitVec]; rw [← Htop]; simpa using Hif
        wp_apply wp_slice_literal [W8 128]
        isplitr
        · ipureintro; rfl
        iintro %single ⟨Hsingle, -⟩
        wp_auto
        wp_apply wp_slice_append (V := w8) (t := go.byte) rs bs _ [W8 128]
          (DFrac.own 1) $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, -, -⟩
        iapply HΦ
        iexists bs ++ [W8 128]
        iframe
        ipureintro
        rw [Henc]
        simp only [Hhigh, Hneg, ↓reduceIte]
        conv => lhs; rw [← Hsplit]
        simp
  · -- Non-negative: the loop encodes `n` itself.
    wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 9) ⟨by decide, by decide⟩
      as %sl ⟨Hsl, Hcap, -⟩
    ihave IH : iprop(∃ (c : w64) (bs : List w8) (rs : GoSlice),
        "n" ∷ n_ptr ↦ c ∗ "result" ∷ result_ptr ↦ rs ∗ "Hsl" ∷ rs ↦* bs ∗
        "Hcap" ∷ ownSliceCap w8 rs (DFrac.own 1) ∗
        "%Hc" ∷ ⌜0 ≤ sint.Z c ∧ bs.map UInt8.ofBitVec ++
          _root_.BtcVerified.Script.ScriptNum.magnitudeBytes (sint.Z c).toNat =
          _root_.BtcVerified.Script.ScriptNum.magnitudeBytes (sint.Z n).natAbs⌝)
      $$ [n result Hsl Hcap]
    · iexists n, [], sl
      iframe
      ipureintro
      have h0 : sint.Z (W64 0) = 0 := rfl
      exact ⟨by omega, by simp; congr 1; omega⟩
    wp_for IH
    try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false]
    wp_if_destruct
    · wp_apply wp_slice_literal [W8 (sint.Z (c &&& W64 255))]
      isplitr
      · ipureintro; rfl
      iintro %single ⟨Hsingle, -⟩
      wp_auto
      wp_apply wp_slice_append (V := w8) (t := go.byte) rs bs _ [W8 (sint.Z (c &&& W64 255))]
        (DFrac.own 1) $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
      wp_for_post
      iframe
      iexists _, _, grown
      iframe
      ipureintro
      have Hpos : 0 < sint.Z c := by
        have : sint.Z (W64 0) = 0 := rfl
        omega
      obtain ⟨Hnn, Hstep⟩ := TxscriptBytes.magnitudeBytes_step c Hpos
      refine ⟨Hnn, ?_⟩
      rw [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append, Hstep]
      exact Hc.2
    · have Hc0 : sint.Z c = 0 := by
        have : sint.Z (W64 0) = 0 := rfl
        omega
      have Hmag : bs.map UInt8.ofBitVec =
          _root_.BtcVerified.Script.ScriptNum.magnitudeBytes (sint.Z n).natAbs := by
        rw [← Hc.2, Hc0]; simp
      have Hnonempty : bs ≠ [] := by
        intro h
        rw [h, List.map_nil, eq_comm,
          _root_.BtcVerified.Script.ScriptNum.magnitudeBytes_of_ne_zero (by omega)] at Hmag
        cases Hmag
      ihave %Hlen := ownSlice_len $$ Hsl
      have HlenZ : (bs.length : Int) = sint.Z rs.len := by
        rw [Hlen.1, show sint.nat rs.len = (sint.Z rs.len).toNat from rfl]; omega
      have Hpos : 0 < bs.length := List.length_pos_iff.mpr Hnonempty
      have Hidx : sint.Z (rs.len - W64 1) = (bs.length : Int) - 1 := by
        rw [HlenZ]; word
      have Hb1 : 0 ≤ sint.Z (rs.len - W64 1) ∧ sint.Z (rs.len - W64 1) < sint.Z rs.len := by
        omega
      simp only [Hb1, _root_.and_self, ↓reduceIte]
      have Hlast : bs[(sint.Z (rs.len - W64 1)).toNat]? = some (bs.getLast Hnonempty) := by
        rw [Hidx, List.getLast_eq_getElem]
        rw [show ((bs.length : Int) - 1).toNat = bs.length - 1 by omega]
        exact List.getElem?_eq_getElem _
      wp_apply wp_load_slice_index rs _ bs (DFrac.own 1) (bs.getLast Hnonempty) Hb1.1
        $$ [Hsl] with Hsl
      · iframe; ipureintro; exact Hlast
      -- The magnitude's top byte decides whether a sign byte follows.
      have Hsplit := List.dropLast_concat_getLast Hnonempty
      have Henc := TxscriptBytes.encode_of_magnitudeBytes (sint.Z n)
        (bs.dropLast.map UInt8.ofBitVec) (UInt8.ofBitVec (bs.getLast Hnonempty))
        (by rw [← Hmag, ← List.map_singleton, ← List.map_append, Hsplit])
      have Htop := _root_.BtcVerified.Script.ScriptNum.and_128_eq_zero_iff (bs.getLast Hnonempty)
      have Hnonneg : ¬ sint.Z n < 0 := by
        have : sint.Z (W64 0) = 0 := rfl
        omega
      wp_if_destruct
      · have Hlow : (UInt8.ofBitVec (bs.getLast Hnonempty)).toNat < 128 := by
          rw [UInt8.toNat_ofBitVec]; rw [← Htop]; simpa using Hif
        iapply HΦ
        iexists bs
        iframe
        ipureintro
        rw [Henc]
        simp only [Hlow, Hnonneg, ↓reduceIte]
        conv => lhs; rw [← Hsplit]
        simp
      · have Hhigh : ¬ (UInt8.ofBitVec (bs.getLast Hnonempty)).toNat < 128 := by
          rw [UInt8.toNat_ofBitVec]; rw [← Htop]; simpa using Hif
        wp_apply wp_slice_literal [W8 0]
        isplitr
        · ipureintro; rfl
        iintro %single ⟨Hsingle, -⟩
        wp_auto
        wp_apply wp_slice_append (V := w8) (t := go.byte) rs bs _ [W8 0]
          (DFrac.own 1) $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, -, -⟩
        iapply HΦ
        iexists bs ++ [W8 0]
        iframe
        ipureintro
        rw [Henc]
        simp only [Hhigh, Hnonneg, ↓reduceIte]
        conv => lhs; rw [← Hsplit]
        simp

/-- `int64` is not an interface type. Perennial has this instance for the
`go.Named` constructor but not for the predeclared name `go.int64`, which type
class search does not unfold; resolving a method of a named integer type such
as `scriptNum` needs it. -/
instance notInterface_int64 : go.NotInterface go.int64 := ⟨by unfold go.int64; trivial⟩

omit [txscript.v2.stack.TypeAssumptions] in
/-- `Bytes` called through a pointer `p ↦ n` (as `PushInt` does for its
parameter) returns what `wpBytes` says and gives back `p ↦ n`. -/
theorem wpPtrBytes (p : Loc) (n : w64) (notMin : sint.Z n ≠ -2 ^ 63) :
    {{ (p ↦ n : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType txscript.v2.scriptNum.ty) go!"Bytes" #p))
        (Val #()))
    {{ (sl : GoSlice), RET #sl; p ↦ n ∗ ∃ bs : List w8, sl ↦* bs ∗
        ⌜bs.map UInt8.ofBitVec = _root_.BtcVerified.Script.ScriptNum.encode (sint.Z n)⌝ }} := by
  wp_start as Hp
  wp_auto
  wp_apply wpBytes n notMin as %sl Hsl
  iapply HΦ
  iframe

/-- For `n ≠ -2 ^ 63`, `PushInt n` on a represented stack pushes bytes that map
to `ScriptNum.encode n`. -/
theorem wpPushInt (s : Loc) (minimal : Bool) (items : List (List w8)) (n : w64)
    (notMin : sint.Z n ≠ -2 ^ 63) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"PushInt"))
        (Val #n))
    {{ RET #(); ∃ bs : List w8,
        ⌜bs.map UInt8.ofBitVec = _root_.BtcVerified.Script.ScriptNum.encode (sint.Z n)⌝ ∗
        ownStack s minimal (bs :: items) }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpPtrBytes val_ptr n notMin $$ [$val] as %sl ⟨-, %bs, Hsl, %Hbs⟩
  imod ownSlice_persist $$ Hsl with #Hsl
  wp_apply wpPushByteArray s minimal items sl bs $$ [$Hstack $Hsl] as Hstack
  iapply HΦ
  iexists bs
  iframe
  ipureintro; exact Hbs
end
end Perennial
