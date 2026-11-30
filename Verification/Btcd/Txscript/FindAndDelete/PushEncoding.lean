import Txscript.FindAndDelete.Spec
import TxscriptGooseProof
import Perennial.Golang.Theory

/-!
  # `pushEncoding` is the Lean rule's canonical push

  The fork's `pushEncoding(data)` (`txscript/findanddelete.go`) allocates
  `make([]byte, 0, k+n)` for the header width `k` of `n = len(data)`, appends
  the header (`byte(n)`, or `OP_PUSHDATA1/2/4` with `byte(n >> 8j)` for the
  length's little-endian bytes) and then the data. The Lean rule's
  `pushEncoding` (`BtcVerified/Script/Interpreter/FindAndDelete.lean`) writes
  the same header with `UInt8.ofNat (n / 256 ^ j)`; `ofU8_pushEncoding` puts it
  in Go bytes, and `sint_sshiftRight` identifies Go's arithmetic shift of the
  nonnegative length with that division.

  The data slice is only read, so it is owned read-only (`↦*□`). The result
  is a fresh allocation: the triple returns it fully owned, with its capacity,
  so a caller may append to it. The `make` capacity `5 + n` must not overflow,
  which is the precondition `data.length + 5 < 2 ^ 63`; every slice the
  interpreter holds is far below it.

  Checked claims:
  * `sint_sshiftRight`: a nonnegative word shifted right by `k` is its value
    divided by `2 ^ k`.
  * `ofU8_pushEncoding`: the Go bytes of the Lean `pushEncoding` are the
    header for the length, then the data.
  * `wpPushEncoding`: the translated `pushEncoding` returns a fresh slice
    holding `pushEncoding` of the data.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptFindAndDelete

open TxscriptCrypto _root_.BtcVerified.Script

/-- A nonnegative word shifted arithmetically right by `k` is its value
divided by `2 ^ k`. -/
theorem sint_sshiftRight (x s : w64) (k : Nat) (hs : s.toNat = k)
    (hx : 0 ≤ sint.Z x) : sint.Z (BitVec.sshiftRight' x s) = sint.Z x / 2 ^ k := by
  have hx0 : 0 ≤ x.toInt := hx
  have hmsb : x.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    have := BitVec.toInt_eq_toNat_cond x
    split_ifs at this with h
    · exact h
    · omega
  have hx' : x.toInt = x.toNat := BitVec.toInt_eq_toNat_of_msb hmsb
  have hlt : 2 * x.toNat < 2 ^ 64 := (BitVec.msb_eq_false_iff_two_mul_lt).mp hmsb
  change (x.sshiftRight' s).toInt = x.toInt / 2 ^ k
  have hshift : x.sshiftRight' s = x >>> k := by
    rw [BitVec.sshiftRight', hs, BitVec.sshiftRight_eq_of_msb_false hmsb]
  rw [hshift, BitVec.toInt_eq_toNat_of_msb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    hx']
  · push_cast; rfl
  · rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := Nat.div_le_self x.toNat (2 ^ k)
    omega

/-- The Go bytes of `pushEncoding`: the header for the data's length, then the data. -/
theorem ofU8_pushEncoding (data : List w8) : ofU8 (pushEncoding (toU8 data)) =
    (if data.length < 0x4c then [W8 data.length]
     else if data.length ≤ 0xff then [W8 0x4c, W8 data.length]
     else if data.length ≤ 0xffff then [W8 0x4d, W8 data.length, W8 (data.length / 0x100 : Nat)]
     else [W8 0x4e, W8 data.length, W8 (data.length / 0x100 : Nat),
       W8 (data.length / 0x10000 : Nat), W8 (data.length / 0x1000000 : Nat)]) ++ data := by
  have e : ∀ n : Nat, UInt8.toBitVec (UInt8.ofNat n) = W8 (n : Int) := by
    intro n; rw [W8, BitVec.ofInt_natCast]; rfl
  unfold pushEncoding
  simp only [toU8, List.length_map]
  split_ifs <;> simp [ofU8, e, List.map_map, Function.comp_def]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- For data of fewer than `2 ^ 63 - 5` bytes held read-only, the translated
`pushEncoding(data)` returns a fresh, fully owned slice with its capacity,
holding the Lean rule's `pushEncoding` of the data. -/
theorem wpPushEncoding [FuncUnfold txscript.v2.pushEncoding [] txscript.v2.pushEncoding.impl]
    (sl : GoSlice) (data : List w8) (hlen : data.length + 5 < 2 ^ 63) :
    {{ (sl ↦*□ data : IProp GF) }}
      (App (Val #(functions txscript.v2.pushEncoding [])) (Val #sl))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (pushEncoding (toU8 data)) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as #Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have Hn : sint.Z sl.len = data.length := by
    rw [Hlen.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]; omega
  have l76 : sint.Z (W64 76) = 76 := rfl
  have l255 : sint.Z (W64 255) = 255 := rfl
  have l65535 : sint.Z (W64 65535) = 65535 := rfl
  have eshift : ∀ k : Nat, ∀ s : w64, s.toNat = k →
      W8 (sint.Z (BitVec.sshiftRight' sl.len s)) = W8 ((data.length / 2 ^ k : Nat) : Int) := by
    intro k s hs
    rw [sint_sshiftRight _ _ k hs Hlen.2, Hn]
    push_cast; rfl
  have e8 := eshift 8 (W64 8) rfl
  have e16 := eshift 16 (W64 16) rfl
  have e24 := eshift 24 (W64 24) rfl
  wp_auto
  wp_if_destruct
  · have Hz : sint.Z (W64 1 + sl.len) = 1 + sint.Z sl.len := by word
    wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 1 + sl.len) ⟨by word, by word⟩
      as %o ⟨Ho, Hcap, -⟩
    wp_apply wp_slice_literal [W8 (sint.Z sl.len)]
    isplitr
    · ipureintro; rfl
    iintro %single ⟨Hsingle, -⟩
    try wp_auto
    wp_apply wp_slice_append (V := w8) (t := go.byte) o _ _ _
      (DFrac.own 1) $$ [$Ho $Hcap $Hsingle] as %o2 ⟨Ho, Hcap, -⟩
    try wp_auto
    wp_apply wp_slice_append (V := w8) (t := go.byte) o2 _ sl data DFrac.discard
      $$ [$Ho $Hcap $Hs] as %o3 ⟨Ho, Hcap, -⟩
    try wp_auto
    iapply HΦ
    rw [ofU8_pushEncoding]
    simp only [show data.length < 76 by omega, ↓reduceIte, Hn]
    iframe
  · wp_if_destruct
    · wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 2 + sl.len) ⟨by word, by word⟩
        as %o ⟨Ho, Hcap, -⟩
      wp_apply wp_slice_literal [W8 76, W8 (sint.Z sl.len)]
      isplitr
      · ipureintro; rfl
      iintro %single ⟨Hsingle, -⟩
      try wp_auto
      wp_apply wp_slice_append (V := w8) (t := go.byte) o _ _ _
        (DFrac.own 1) $$ [$Ho $Hcap $Hsingle] as %o2 ⟨Ho, Hcap, -⟩
      try wp_auto
      wp_apply wp_slice_append (V := w8) (t := go.byte) o2 _ sl data DFrac.discard
        $$ [$Ho $Hcap $Hs] as %o3 ⟨Ho, Hcap, -⟩
      try wp_auto
      iapply HΦ
      rw [ofU8_pushEncoding]
      simp only [show ¬ data.length < 76 by omega, show data.length ≤ 255 by omega, ↓reduceIte,
        Hn]
      iframe
    · wp_if_destruct
      · wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 3 + sl.len) ⟨by word, by word⟩
          as %o ⟨Ho, Hcap, -⟩
        wp_apply wp_slice_literal [W8 77, W8 (sint.Z sl.len),
          W8 (sint.Z (BitVec.sshiftRight' sl.len (W64 8)))]
        isplitr
        · ipureintro; rfl
        iintro %single ⟨Hsingle, -⟩
        try wp_auto
        wp_apply wp_slice_append (V := w8) (t := go.byte) o _ _ _
          (DFrac.own 1) $$ [$Ho $Hcap $Hsingle] as %o2 ⟨Ho, Hcap, -⟩
        try wp_auto
        wp_apply wp_slice_append (V := w8) (t := go.byte) o2 _ sl data DFrac.discard
          $$ [$Ho $Hcap $Hs] as %o3 ⟨Ho, Hcap, -⟩
        try wp_auto
        iapply HΦ
        rw [ofU8_pushEncoding]
        simp only [show ¬ data.length < 76 by omega, show ¬ data.length ≤ 255 by omega,
          show data.length ≤ 65535 by omega, ↓reduceIte, e8, Hn]
        iframe
      · wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 5 + sl.len) ⟨by word, by word⟩
          as %o ⟨Ho, Hcap, -⟩
        wp_apply wp_slice_literal [W8 78, W8 (sint.Z sl.len),
          W8 (sint.Z (BitVec.sshiftRight' sl.len (W64 8))),
          W8 (sint.Z (BitVec.sshiftRight' sl.len (W64 16))),
          W8 (sint.Z (BitVec.sshiftRight' sl.len (W64 24)))]
        isplitr
        · ipureintro; rfl
        iintro %single ⟨Hsingle, -⟩
        try wp_auto
        wp_apply wp_slice_append (V := w8) (t := go.byte) o _ _ _
          (DFrac.own 1) $$ [$Ho $Hcap $Hsingle] as %o2 ⟨Ho, Hcap, -⟩
        try wp_auto
        wp_apply wp_slice_append (V := w8) (t := go.byte) o2 _ sl data DFrac.discard
          $$ [$Ho $Hcap $Hs] as %o3 ⟨Ho, Hcap, -⟩
        try wp_auto
        iapply HΦ
        rw [ofU8_pushEncoding]
        simp only [show ¬ data.length < 76 by omega, show ¬ data.length ≤ 255 by omega,
          show ¬ data.length ≤ 65535 by omega, ↓reduceIte, e8, e16, e24, Hn]
        iframe


end
end TxscriptFindAndDelete
end Perennial
