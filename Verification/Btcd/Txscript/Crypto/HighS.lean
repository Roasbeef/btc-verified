import Txscript.Crypto.Contracts

/-!
  # The engine's `isHighS` compares `s` with `⌊n / 2⌋`

  `isHighS(s)` (fork `engine.go`) decides the BIP62 low-S rule: whether the
  big-endian integer `s` exceeds `⌊n / 2⌋`, for an `s` of any length. It
  strips leading zero bytes by reslicing, answers true for more than 32
  significant bytes and false for fewer, and otherwise compares the 32 bytes
  with the package array `halfOrder` from the most significant byte.

  The input is owned read-only (`↦*□`), as the engine owns stack items, so
  the reslices `s[1:]` keep persistent ownership of their suffixes. The
  zero-stripping loop's invariant: the current slice holds `b.drop k` and
  `b.take k` is all zeros, so the value is unchanged
  (`natOfBytes_drop_of_zero_prefix`). Its two exits (empty slice, or a
  nonzero first byte) share the rest of the proof (`highSRest`). The length
  cases use `halfOrder_lt_of_length` and `le_halfOrder_of_length`; the
  32-byte comparison loop is `ScalarBelowOrder`'s, with the roles of the two
  strings exchanged. The triple requires `halfOrder` initialized with
  `halfOrderBytes` (`halfOrderBytes_eq` checks the literal).

  Checked claims:
  * `wpIsHighS`: given read-only ownership of a slice holding `b` and the
    initialized `halfOrder`, the translated `isHighS` returns whether
    `⌊n / 2⌋ < natOfBytes b`.
  * `halfOrderBytes_eq`, `natOfBytes_halfOrderBytes`: the engine's literal is
    the 32-byte encoding of `⌊n / 2⌋`.
  * `natOfBytes_drop_of_zero_prefix`, `halfOrder_lt_of_length`,
    `le_halfOrder_of_length`: leading zeros do not change the value; more
    than 32 significant bytes exceed `⌊n / 2⌋`, fewer than 32 do not.
-/

namespace BtcVerified.Btcd.ScriptCrypto

open BtcVerified.Secp256k1

/-- `⌊n / 2⌋` as 32 big-endian bytes (the engine's `halfOrder` array). -/
def halfOrderBytes : List UInt8 := bytesOfNat 32 (groupOrder / 2)

/-- `halfOrderBytes` is the engine's array literal `halfOrder`, byte for byte. -/
theorem halfOrderBytes_eq : halfOrderBytes =
    [0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
     0x5d, 0x57, 0x6e, 0x73, 0x57, 0xa4, 0x50, 0x1d, 0xdf, 0xe9, 0x2f, 0x46, 0x68, 0x1b, 0x20,
     0xa0] := by decide

/-- `halfOrderBytes` has 32 bytes. -/
theorem halfOrderBytes_length : halfOrderBytes.length = 32 := bytesOfNat_length _ _

/-- `halfOrderBytes` reads as `⌊n / 2⌋`. -/
theorem natOfBytes_halfOrderBytes : natOfBytes halfOrderBytes = groupOrder / 2 :=
  natOfBytes_bytesOfNat (by decide)

/-- A string of zero bytes reads as zero. -/
theorem natOfBytes_eq_zero_of_forall {b : List UInt8} (h : ∀ x ∈ b, x = 0) :
    natOfBytes b = 0 := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    rw [Der.natOfBytes_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp

/-- Dropping a prefix of zero bytes keeps the big-endian value. -/
theorem natOfBytes_drop_of_zero_prefix {b : List UInt8} {k : Nat}
    (h : ∀ x ∈ b.take k, x = 0) : natOfBytes (b.drop k) = natOfBytes b := by
  conv => rhs; rw [← List.take_append_drop k b]
  rw [natOfBytes_append, natOfBytes_eq_zero_of_forall h, zero_mul, zero_add]

/-- A string with a nonzero first byte and more than 32 bytes reads above
`⌊n / 2⌋`. -/
theorem halfOrder_lt_of_length {c : List UInt8} (hc : ∀ x ∈ c.head?, x ≠ 0)
    (hlen : 32 < c.length) : groupOrder / 2 < natOfBytes c := by
  match c, hc with
  | x :: rest, hc =>
    have hx : x ≠ 0 := hc x rfl
    have hle := Der.le_natOfBytes_cons hx rest
    have : 256 ^ 32 ≤ 256 ^ rest.length :=
      Nat.pow_le_pow_right (by norm_num) (by simp at hlen; omega)
    have hn : groupOrder / 2 < 256 ^ 32 := by decide
    omega

/-- A string of fewer than 32 bytes reads at most `⌊n / 2⌋`. -/
theorem le_halfOrder_of_length {c : List UInt8} (hlen : c.length < 32) :
    natOfBytes c ≤ groupOrder / 2 := by
  have h := natOfBytes_lt c
  have : 256 ^ c.length ≤ 256 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn : 256 ^ 31 ≤ groupOrder / 2 := by decide
  omega

end BtcVerified.Btcd.ScriptCrypto

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptCrypto

open _root_.BtcVerified _root_.BtcVerified.Secp256k1 _root_.BtcVerified.Btcd.ScriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

-- The proof of `isHighS` after its zero-stripping loop, shared by the loop's
-- two exits. It names the exits' hypotheses, hence no hygiene.
set_option hygiene false in
local macro "highSRest" : tactic => `(tactic| (
  have Hval : natOfBytes (toU8 (b.drop k)) = natOfBytes (toU8 b) := by
    rw [show toU8 (b.drop k) = (toU8 b).drop k from List.map_drop ..]
    apply natOfBytes_drop_of_zero_prefix
    intro x hx
    rw [show (toU8 b).take k = toU8 (b.take k) from (List.map_take ..).symm] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [Hk.2 y hy]; rfl
  have HlenU : (toU8 (b.drop k)).length = sint.nat cur.len := by rw [length_toU8, Hlen.1]
  try wp_auto
  wp_if_destruct
  · rw [← Hval, decide_eq_true (halfOrder_lt_of_length Hstrip (by rw [HlenU]; word))]
    iapply HΦ; itrivial
  wp_if_destruct
  · rw [← Hval,
      decide_eq_false (Nat.not_lt.mpr (le_halfOrder_of_length (by rw [HlenU]; word)))]
    iapply HΦ; itrivial
  -- Unreachable from the empty-slice exit: its length is both 0 and 32.
  first | (exfalso; word) | skip
  all_goals
    have H32 : (b.drop k).length = 32 := by rw [Hlen.1]; word
    have HcurLen : sint.Z cur.len = 32 := by word
    ihave IH : iprop(∃ (n : w64),
        "i" ∷ i_ptr ↦ n ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ 32⌝ ∗
        "%Heq" ∷ ⌜∀ (j : Nat), j < (sint.Z n).toNat →
          (b.drop k)[j]? = (ofU8 halfOrderBytes)[j]?⌝) $$ [i]
    · iexists _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      intro j hj
      simp at hj
    wp_for IH
    wp_if_destruct
    · have Hlt : (sint.Z n).toNat < 32 := by word
      obtain ⟨x, Hx⟩ : ∃ x, (b.drop k)[(sint.Z n).toNat]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y, Hy⟩ : ∃ y, (ofU8 halfOrderBytes)[(sint.Z n).toNat]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by simp [halfOrderBytes_length]; omega)⟩
      icases array_acc (V := w8) (globalAddr txscript.v2.halfOrder) (sint.Z n) DFrac.discard 32
        (array.mk 32 (ofU8 halfOrderBytes)) y Hn.1 Hy $$ Hg with ⟨#Hy, -⟩
      have HboundI : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z cur.len :=
        ⟨Hn.1, by rw [HcurLen]; word⟩
      have HboundH : 0 ≤ sint.Z n ∧ sint.Z n < 32 := ⟨Hn.1, by word⟩
      simp only [HboundI.1, HboundI.2, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index cur (sint.Z n) (b.drop k) DFrac.discard x Hn.1 $$ [] with -
      · isplit
        · iexact Hcur
        · ipureintro; exact Hx
      try simp only [HboundH.1, HboundH.2, _root_.and_self, ↓reduceIte]
      wp_auto
      wp_if_destruct
      · -- Equal bytes: one more byte of agreement.
        wp_for_post
        iframe
        iexists _
        iframe
        ipureintro
        refine ⟨⟨by word, by word⟩, ?_⟩
        intro j hj
        by_cases earlier : j < (sint.Z n).toNat
        · exact Heq j earlier
        · have : j = (sint.Z n).toNat := by word
          subst this
          rw [Hx, Hy, Hif]
      · -- The first differing byte decides.
        simp only [HboundI.1, HboundI.2, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index cur (sint.Z n) (b.drop k) DFrac.discard x Hn.1 $$ [] with -
        · isplit
          · iexact Hcur
          · ipureintro; exact Hx
        try simp only [HboundH.1, HboundH.2, _root_.and_self, ↓reduceIte]
        wp_auto
        wp_for_post
        have Hh : halfOrderBytes = toU8 (ofU8 halfOrderBytes) := (toU8_ofU8 _).symm
        have Hcmp := natOfBytes_lt_iff_of_getElem? (b := halfOrderBytes) (g := toU8 (b.drop k))
          (i := (sint.Z n).toNat) (x := UInt8.ofBitVec y) (y := UInt8.ofBitVec x)
          (by rw [length_toU8, H32, halfOrderBytes_length])
          (fun j hj => by
            have h := congrArg (Option.map UInt8.ofBitVec) (Heq j hj)
            simpa [toU8, ofU8, List.getElem?_map, Function.comp_def] using h.symm)
          (by rw [Hh, List.getElem?_map, Hy]; rfl)
          (by rw [List.getElem?_map, Hx]; rfl)
          (fun h => Hif (congrArg UInt8.toBitVec h).symm)
        have Hiff : groupOrder / 2 < natOfBytes (toU8 b) ↔ uint.Z y < uint.Z x := by
          rw [← Hval, ← natOfBytes_halfOrderBytes, Hcmp, UInt8.lt_iff_toNat_lt]
          change y.toNat < x.toNat ↔ _
          constructor <;> intro h <;> word
        rw [decide_eq_decide.mpr Hiff]
        iapply HΦ; itrivial
    · -- Every byte agrees: the value is `⌊n / 2⌋` itself, not above it.
      have Hcb : b.drop k = ofU8 halfOrderBytes := by
        apply List.ext_getElem?
        intro j
        by_cases hj : j < 32
        · exact Heq j (by word)
        · rw [List.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by simp [halfOrderBytes_length]; omega)]
      rw [← Hval, Hcb, toU8_ofU8, natOfBytes_halfOrderBytes,
        decide_eq_false (lt_irrefl _)]
      iapply HΦ; itrivial))

/-- Given read-only ownership of a slice holding `b` and the package variable
`halfOrder` holding the bytes of `⌊n / 2⌋`, the translated `isHighS` returns
whether the big-endian value of `b` exceeds `⌊n / 2⌋`. -/
theorem wpIsHighS [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
    (s : GoSlice) (b : List w8) :
    {{ (s ↦*□ b ∗ globalAddr txscript.v2.halfOrder ↦□
        (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (Val #(functions txscript.v2.isHighS [])) (Val #s))
    {{ RET #(decide (groupOrder / 2 < natOfBytes (toU8 b))); True }} := by
  wp_start as ⟨#Hs, #Hg⟩
  wp_auto
  ihave IH : iprop(∃ (cur : GoSlice) (k : Nat),
      "s" ∷ s_ptr ↦ cur ∗
      "#Hcur" ∷ cur ↦*□ b.drop k ∗
      "%Hk" ∷ ⌜k ≤ b.length ∧ ∀ x ∈ b.take k, x = 0⌝) $$ [s]
  · iexists s, 0
    simp only [List.drop_zero]
    iframe
    isplit
    · iexact Hs
    · ipureintro; simp
  wp_for IH
  ihave %Hlen := ownSlice_len $$ Hcur
  ihave %Hwf := ownSlice_wf $$ Hcur
  wp_if_destruct
  · obtain ⟨c, Hc⟩ : ∃ c, (b.drop k)[0]? = some c :=
      ⟨_, List.getElem?_eq_getElem (by rw [Hlen.1]; word)⟩
    have Hbound : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z cur.len :=
      ⟨by decide, by word⟩
    simp only [Hbound, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index cur (sint.Z (W64 0)) (b.drop k) DFrac.discard c (by decide) $$ []
      with Hcur'
    · isplit
      · iexact Hcur
      · ipureintro; exact Hc
    by_cases hz : c = W8 0
    · -- A leading zero byte: drop it and continue.
      rw [hz] at Hc
      simp only [hz, decide_true, ↓reduceIte]
      wp_auto
      have Hb1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z cur.len ∧
          sint.Z cur.len ≤ sint.Z cur.len := ⟨by decide, by word, le_refl _⟩
      simp only [Hb1, _root_.and_self, ↓reduceIte, Hwf.2]
      wp_auto
      wp_for_post
      icases (ownSlice_split_all (V := w8) (W64 1) cur DFrac.discard (b.drop k)
        ⟨by decide, by word⟩).1 $$ Hcur with ⟨-, #Hrest⟩
      iframe
      iexists _, k + 1
      iframe
      rw [List.drop_drop, show sint.nat (W64 1) = 1 from rfl, Nat.add_comm]
      isplit
      · iexact Hrest
      · ipureintro
        have hlt : k < b.length := by
          have := (List.getElem?_eq_some_iff.mp Hc).1
          simp at this; omega
        have hbk : b[k]? = some (W8 0) := by
          rw [← Hc, List.getElem?_drop]; simp
        refine ⟨by omega, fun x hx => ?_⟩
        rw [show 1 + k = k + 1 by omega, List.take_add_one, List.mem_append, hbk] at hx
        rcases hx with hx | hx
        · exact Hk.2 x hx
        · simp only [Option.toList_some, List.mem_singleton] at hx
          rw [hx]; rfl
    · simp only [show decide (c = W8 0) = false from decide_eq_false hz]
      rw [show decide ((#false : val) = #true) = false from decide_eq_false false_neq_true]
      simp only [Bool.false_eq_true, decide_true, ↓reduceIte]
      have Hstrip : ∀ x ∈ (toU8 (b.drop k)).head?, x ≠ 0 := by
        intro x hx
        rw [List.head?_map, List.head?_eq_getElem?, Hc] at hx
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
        rw [← hx]
        intro h; exact hz (congrArg UInt8.toBitVec h)
      highSRest
  · have Hstrip : ∀ x ∈ (toU8 (b.drop k)).head?, x ≠ 0 := by
      have : b.drop k = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1]; word)
      simp [this]
    highSRest

end
end TxscriptCrypto
end Perennial
