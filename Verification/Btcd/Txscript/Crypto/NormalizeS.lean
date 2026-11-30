import Txscript.Crypto.HighS

/-!
  # `normalizeS` is low-S normalisation

  The fork's `normalizeS(s)` (`ecdsalax.go`, commit d423ffd) is
  `secp256k1_ecdsa_signature_normalize` on a 32-byte `s` below `n`. Its first
  loop compares `s` with the package array `halfOrder` (the bytes of
  `⌊n / 2⌋`) from the most significant byte and breaks at the first
  difference, setting `high` to whether `s`'s byte is the larger; if no byte
  differs, `s = ⌊n / 2⌋` and `high` stays false. Unless `high`, `s` is
  returned. Otherwise the second loop computes `n - s` by big-endian byte
  subtraction with borrow, from byte 31 down to byte 0, against the package
  array `groupOrder`.

  Loop invariants. The comparison loop's: the bytes before the counter agree
  with `halfOrder`; its counter runs from 0 to 32. The subtraction loop's,
  with `m` bytes left to process (counter `m - 1`, from 31 down to -1, so
  `m` decreases on each backedge): the low `32 - m` bytes satisfy
  `n_low + borrow ⋅ 256 ^ (32 - m) = s_low + out_low`, where `x_low` is the
  value of the last `32 - m` bytes. At `m = 0` the borrow must be 0, since
  `s < n` and `out < 256 ^ 32`, so `out` is the encoding of `n - s`.

  Checked claims:
  * `wpNormalizeS`: for a 32-byte `s` below `n` and the initialized
    `halfOrder` and `groupOrder`, the translated `normalizeS` returns the
    32-byte encoding of `Ecdsa.normalizeS (natOfBytes s)`.
  * `borrow_step`: one step of byte subtraction with borrow keeps the
    invariant.
-/

namespace BtcVerified.Btcd.ScriptCrypto

open BtcVerified.Secp256k1

/-- Setting a list's element to the value it holds leaves the list unchanged. -/
theorem _root_.List.set_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : l.set i x = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hi

/-- One byte of subtraction with borrow: if `g ⋅ P + Gl + b' ⋅ 256 ⋅ P` and the
lower parts satisfy `Gl + b ⋅ P = Sl + Ol`, and the digit `d` satisfies
`g + 256 b' = s + b + d`, then the parts with this byte prepended satisfy the
same relation with borrow `b'`. -/
theorem borrow_step (g s b b' d P Gl Sl Ol : Nat) (hd : g + 256 * b' = s + b + d)
    (hlow : Gl + b * P = Sl + Ol) :
    (g * P + Gl) + b' * (256 * P) = (s * P + Sl) + (d * P + Ol) := by
  have : (g + 256 * b') * P = (s + b + d) * P := by rw [hd]
  nlinarith

/-- One step of the subtraction loop at byte `k`: if the low `31 - k` bytes
satisfy `n_low + b ⋅ 256 ^ (31 - k) = s_low + out_low` and the new byte `d`
and new borrow `b'` satisfy `n[k] + 256 b' = s[k] + b + d`, then with
`out[k] := d` the low `32 - k` bytes satisfy the same relation with borrow
`b'`. -/
theorem subtract_step {G S O : List UInt8} {k : Nat} (hk : k < 32) (hG : G.length = 32)
    (hS : S.length = 32) (hO : O.length = 32) {b b' : Nat} {d : UInt8}
    (hd : (G[k]'(by omega)).toNat + 256 * b' = (S[k]'(by omega)).toNat + b + d.toNat)
    (hinv : natOfBytes (G.drop (k + 1)) + b * 256 ^ (32 - (k + 1)) =
      natOfBytes (S.drop (k + 1)) + natOfBytes (O.drop (k + 1))) :
    natOfBytes (G.drop k) + b' * 256 ^ (32 - k) =
      natOfBytes (S.drop k) + natOfBytes ((O.set k d).drop k) := by
  rw [List.drop_eq_getElem_cons (show k < G.length by omega),
    List.drop_eq_getElem_cons (show k < S.length by omega),
    List.drop_eq_getElem_cons (show k < (O.set k d).length by simp; omega),
    List.getElem_set_self, List.drop_set_of_lt (by omega : k < k + 1),
    Der.natOfBytes_cons, Der.natOfBytes_cons, Der.natOfBytes_cons]
  simp only [List.length_drop, hG, hS, hO]
  rw [show 32 - k = (32 - (k + 1)) + 1 by omega, pow_succ, mul_comm _ 256]
  exact borrow_step _ _ _ _ _ _ _ _ _ hd hinv

end BtcVerified.Btcd.ScriptCrypto

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptCrypto

open _root_.BtcVerified _root_.BtcVerified.Secp256k1 _root_.BtcVerified.Btcd.ScriptCrypto

/-- A byte of a Lean string read through its Go conversion: if `ofU8 L` holds
`g` at `k`, then `L[k]` has `g`'s value. -/
theorem toNat_getElem_of_ofU8 {L : List UInt8} {k : Nat} {g : w8} (h : (ofU8 L)[k]? = some g)
    (hk : k < L.length) : (L[k]'hk).toNat = g.toNat := by
  rw [List.getElem?_map, List.getElem?_eq_getElem hk] at h
  have h' := Option.some.inj h
  rw [← h']; rfl

/-- A byte of a Go string read through its Lean conversion: if `l` holds `x`
at `k`, then `(toU8 l)[k]` has `x`'s value. -/
theorem toNat_getElem_toU8 {l : List w8} {k : Nat} {x : w8} (h : l[k]? = some x)
    (hk : k < (toU8 l).length) : ((toU8 l)[k]'hk).toNat = x.toNat := by
  have hk' : k < l.length := by simpa using hk
  rw [List.getElem?_eq_getElem hk'] at h
  have h' := Option.some.inj h
  simp only [toU8, List.getElem_map, h']; rfl

/-- The pure step of `normalizeS`'s subtraction loop at counter `i ≥ 0`:
with the bytes `g` of `n` and `x` of `s` at `i`, the old borrow `b` and a new
byte `c` and borrow `b'` with `g + 256 b' = x + b + c`, the invariant at `i`
gives the invariant at `i - 1` with `out[i] := c`. -/
theorem normalizeS_step (sarr outL : List w8) (i : w64) (b b' : Nat) (g x c : w8)
    (Hb : 0 ≤ sint.Z i ∧ sint.Z i < 32) (Hs : sarr.length = 32) (Hol : outL.length = 32)
    (Hg : (ofU8 groupOrderBytes)[(sint.Z i).toNat]? = some g)
    (Hx : sarr[(sint.Z i).toNat]? = some x)
    (Hb' : b' ≤ 1) (hd : g.toNat + 256 * b' = x.toNat + b + c.toNat)
    (Heq : natOfBytes (groupOrderBytes.drop (sint.Z i + 1).toNat) +
        b * 256 ^ (32 - (sint.Z i + 1).toNat) =
      natOfBytes ((toU8 sarr).drop (sint.Z i + 1).toNat) +
        natOfBytes ((toU8 outL).drop (sint.Z i + 1).toNat)) :
    -1 ≤ sint.Z (i - W64 1) ∧ sint.Z (i - W64 1) ≤ 31 ∧
      (outL.set (sint.Z i).toNat c).length = 32 ∧ b' ≤ 1 ∧
      natOfBytes (groupOrderBytes.drop (sint.Z (i - W64 1) + 1).toNat) +
          b' * 256 ^ (32 - (sint.Z (i - W64 1) + 1).toNat) =
        natOfBytes ((toU8 sarr).drop (sint.Z (i - W64 1) + 1).toNat) +
          natOfBytes ((toU8 (outL.set (sint.Z i).toNat c)).drop
            (sint.Z (i - W64 1) + 1).toNat) := by
  have Hm : (sint.Z (i - W64 1) + 1).toNat = (sint.Z i).toNat := by word
  have Hm1 : (sint.Z i + 1).toNat = (sint.Z i).toNat + 1 := by word
  have Hk : (sint.Z i).toNat < 32 := by word
  refine ⟨by word, by word, by simp [Hol], Hb', ?_⟩
  rw [Hm, show toU8 (outL.set (sint.Z i).toNat c) =
    (toU8 outL).set (sint.Z i).toNat (UInt8.ofBitVec c) from List.map_set ..]
  rw [Hm1] at Heq
  refine subtract_step Hk groupOrderBytes_length (by rw [length_toU8, Hs])
    (by rw [length_toU8, Hol]) ?_ Heq
  rw [toNat_getElem_of_ofU8 Hg, toNat_getElem_toU8 Hx]
  exact hd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- For a 32-byte `s` below `n`, given the package variables `halfOrder` and
`groupOrder` holding the bytes of `⌊n / 2⌋` and `n`, the translated
`normalizeS` returns the 32-byte encoding of the low-S normalisation of `s`:
`n - s` when `s > ⌊n / 2⌋`, and `s` otherwise. -/
theorem wpNormalizeS [FuncUnfold scriptcrypto.normalizeS [] scriptcrypto.normalizeS.impl]
    (s : GoArray w8 32) (hlen : s.arr.length = 32) (hs : natOfBytes (toU8 s.arr) < groupOrder) :
    {{ (globalAddr scriptcrypto.halfOrder ↦□
          (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) ∗
        globalAddr scriptcrypto.groupOrder ↦□
          (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (Val #(functions scriptcrypto.normalizeS [])) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (bytesOfNat 32 (Ecdsa.normalizeS (natOfBytes (toU8 s.arr))))) :
          GoArray w8 32); True }} := by
  wp_start as ⟨#Hh, #Hg⟩
  wp_auto
  -- The comparison loop leaves `high = (⌊n / 2⌋ < s)`.
  wp_join iprop(∃ (hb : Bool), high_ptr ↦ hb ∗ s_ptr ↦ s ∗
      ⌜hb = decide (groupOrder / 2 < natOfBytes (toU8 s.arr))⌝) at next
    with [high i s] as ⟨%hb, high, s, %Hhb⟩
  · ihave IH : iprop(∃ (n : w64),
        "i" ∷ i_ptr ↦ n ∗
        "high" ∷ high_ptr ↦ false ∗
        "s" ∷ s_ptr ↦ s ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ 32 ∧ ∀ (j : Nat), j < (sint.Z n).toNat →
          s.arr[j]? = (ofU8 halfOrderBytes)[j]?⌝) $$ [i high s]
    · iexists _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      intro j hj
      simp at hj
    wp_for IH
    wp_if_destruct
    · have Hb : 0 ≤ sint.Z n ∧ sint.Z n < 32 := ⟨Hn.1, by word⟩
      obtain ⟨x, Hx⟩ : ∃ x, s.arr[(sint.Z n).toNat]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlen]; word)⟩
      obtain ⟨y, Hy⟩ : ∃ y, (ofU8 halfOrderBytes)[(sint.Z n).toNat]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by simp only [List.length_map, halfOrderBytes_length]; word)⟩
      icases array_acc (V := w8) (globalAddr scriptcrypto.halfOrder) (sint.Z n) DFrac.discard 32
        (array.mk 32 (ofU8 halfOrderBytes)) y Hn.1 Hy $$ Hh with ⟨#Hy, -⟩
      icases array_acc (V := w8) s_ptr (sint.Z n) (DFrac.own 1) 32 s x Hn.1 Hx $$ s
        with ⟨Hx, Hsclose⟩
      simp only [Hb, _root_.and_self, ↓reduceIte]
      wp_auto
      simp only [Hb, _root_.and_self, ↓reduceIte]
      wp_auto
      wp_if_destruct
      · -- Equal bytes: one more byte of agreement.
        ihave s := Hsclose $$ Hx
        rw [List.set_of_getElem? Hx]
        wp_for_post
        iframe
        iexists _
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        intro j hj
        by_cases earlier : j < (sint.Z n).toNat
        · exact Hn.2.2 j earlier
        · have : j = (sint.Z n).toNat := by word
          subst this
          rw [Hx, Hy, Hif]
      · -- The first differing byte decides; `break`.
        simp only [Hb, _root_.and_self, ↓reduceIte]
        wp_auto
        simp only [Hb, _root_.and_self, ↓reduceIte]
        wp_auto
        ihave s := Hsclose $$ Hx
        rw [List.set_of_getElem? Hx]
        wp_for_post
        wp_join_done
        iexists _
        iframe
        ipureintro
        have Hh' : halfOrderBytes = toU8 (ofU8 halfOrderBytes) := (toU8_ofU8 _).symm
        have Hcmp := natOfBytes_lt_iff_of_getElem? (b := halfOrderBytes) (g := toU8 s.arr)
          (i := (sint.Z n).toNat) (x := UInt8.ofBitVec y) (y := UInt8.ofBitVec x)
          (by rw [length_toU8, hlen, halfOrderBytes_length])
          (fun j hj => by
            have h := congrArg (Option.map UInt8.ofBitVec) (Hn.2.2 j hj)
            simpa [toU8, ofU8, List.getElem?_map, Function.comp_def] using h.symm)
          (by rw [Hh', List.getElem?_map, Hy]; rfl)
          (by rw [List.getElem?_map, Hx]; rfl)
          (fun h => Hif (congrArg UInt8.toBitVec h).symm)
        rw [← natOfBytes_halfOrderBytes]
        symm
        apply decide_eq_decide.mpr
        rw [Hcmp, UInt8.lt_iff_toNat_lt]
        change y.toNat < x.toNat ↔ _
        constructor <;> intro h <;> word
    · -- Every byte agrees: `s` is `⌊n / 2⌋` itself, not above it.
      wp_join_done
      iexists false
      iframe
      ipureintro
      have Hsh : s.arr = ofU8 halfOrderBytes := by
        apply List.ext_getElem?
        intro j
        by_cases hj : j < 32
        · exact Hn.2.2 j (by word)
        · rw [List.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by simp [halfOrderBytes_length]; omega)]
      rw [Hsh, toU8_ofU8, natOfBytes_halfOrderBytes, decide_eq_false (lt_irrefl _)]
  have HS32 : (toU8 s.arr).length = 32 := by rw [length_toU8, hlen]
  rcases hb with _ | _
  · -- Not high: `s` is returned unchanged.
    wp_auto
    have Hnh : ¬ groupOrder / 2 < natOfBytes (toU8 s.arr) := by simpa using Hhb.symm
    have Hres : (array.mk 32 (ofU8 (bytesOfNat 32 (Ecdsa.normalizeS (natOfBytes (toU8 s.arr))))) :
        GoArray w8 32) = s := by
      have h := bytesOfNat_natOfBytes (toU8 s.arr)
      rw [HS32] at h
      rw [Ecdsa.normalizeS, ite_eq_right Hnh, h, ofU8_toU8]
    rw [Hres]
    iapply HΦ; itrivial
  · -- High: `n - s` by subtraction with borrow.
    have Hhigh : groupOrder / 2 < natOfBytes (toU8 s.arr) := by simpa using Hhb.symm
    wp_auto
    have Hz : (zero_val (GoArray w8 32)) = array.mk 32 (List.replicate 32 (W8 0)) := rfl
    rw [Hz]
    -- Loop invariant, with `m = i + 1` bytes left: the low `32 - m` bytes of
    -- `n`, with the borrow, equal those of `s` plus those of `out`.
    ihave IH : iprop(∃ (i : w64) (b : Int) (outL : List w8),
        "i" ∷ i_ptr ↦ i ∗
        "borrow" ∷ borrow_ptr ↦ W64 b ∗
        "out" ∷ out_ptr ↦ (array.mk 32 outL : GoArray w8 32) ∗
        "s" ∷ s_ptr ↦ s ∗
        "%Hi" ∷ ⌜-1 ≤ sint.Z i ∧ sint.Z i ≤ 31 ∧ outL.length = 32 ∧ 0 ≤ b ∧ b ≤ 1 ∧
          natOfBytes (groupOrderBytes.drop (sint.Z i + 1).toNat) +
              b.toNat * 256 ^ (32 - (sint.Z i + 1).toNat) =
            natOfBytes ((toU8 s.arr).drop (sint.Z i + 1).toNat) +
              natOfBytes ((toU8 outL).drop (sint.Z i + 1).toNat)⌝) $$ [i borrow out s]
    · iexists _, 0, _
      iframe
      ipureintro
      refine ⟨by word, by word, by simp, le_rfl, by omega, ?_⟩
      have h32 : (sint.Z (W64 31) + 1).toNat = 32 := by decide
      rw [h32, List.drop_of_length_le (by simp [groupOrderBytes_length]),
        List.drop_of_length_le (by rw [HS32]), List.drop_of_length_le (by simp)]
      rfl
    wp_for IH
    wp_if_destruct
    · have Hb : 0 ≤ sint.Z i ∧ sint.Z i < 32 := ⟨by word, by word⟩
      obtain ⟨-, -, Hol, Hb0, Hb1, Heq⟩ := Hi
      have Hk : (sint.Z i).toNat < 32 := by word
      obtain ⟨g, Hg⟩ : ∃ g, (ofU8 groupOrderBytes)[(sint.Z i).toNat]? = some g :=
        ⟨_, List.getElem?_eq_getElem (by simp [groupOrderBytes_length]; omega)⟩
      obtain ⟨x, Hx⟩ : ∃ x, s.arr[(sint.Z i).toNat]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨o, Ho⟩ : ∃ o, outL[(sint.Z i).toNat]? = some o :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      icases array_acc (V := w8) (globalAddr scriptcrypto.groupOrder) (sint.Z i) DFrac.discard 32
        (array.mk 32 (ofU8 groupOrderBytes)) g Hb.1 Hg $$ Hg with ⟨#Hgk, -⟩
      icases array_acc (V := w8) s_ptr (sint.Z i) (DFrac.own 1) 32 s x Hb.1 Hx $$ s
        with ⟨Hxk, Hsclose⟩
      simp only [Hb, _root_.and_self, ↓reduceIte]
      wp_auto
      simp only [Hb, _root_.and_self, ↓reduceIte]
      wp_auto
      ihave s := Hsclose $$ Hxk
      rw [List.set_of_getElem? Hx]
      icases array_acc (V := w8) out_ptr (sint.Z i) (DFrac.own 1) 32 (array.mk 32 outL) o Hb.1 Ho
        $$ out with ⟨Hok, Hoclose⟩
      wp_if_destruct
      · simp only [Hb, _root_.and_self, ↓reduceIte]
        wp_auto
        ihave out := Hoclose $$ %_ Hok
        wp_for_post
        iframe
        iexists _, 1, _
        iframe
        ipureintro
        refine (fun h => ⟨h.1, h.2.1, h.2.2.1, by omega, by omega, h.2.2.2.2⟩)
          (normalizeS_step s.arr outL i b.toNat 1 g x _ Hb hlen Hol Hg Hx le_rfl ?_ Heq)
        have := g.isLt; have := x.isLt
        have Hgz : uint.Z g = (g.toNat : Int) := rfl
        have Hxz : uint.Z x = (x.toNat : Int) := rfl
        word
      · simp only [Hb, _root_.and_self, ↓reduceIte]
        wp_auto
        ihave out := Hoclose $$ %_ Hok
        wp_for_post
        iframe
        iexists _, 0, _
        iframe
        ipureintro
        refine (fun h => ⟨h.1, h.2.1, h.2.2.1, le_rfl, by omega, h.2.2.2.2⟩)
          (normalizeS_step s.arr outL i b.toNat 0 g x _ Hb hlen Hol Hg Hx (by omega) ?_ Heq)
        have := g.isLt; have := x.isLt
        have Hgz : uint.Z g = (g.toNat : Int) := rfl
        have Hxz : uint.Z x = (x.toNat : Int) := rfl
        word
    · -- `i = -1`: all 32 bytes done, and the final borrow is 0.
      obtain ⟨-, -, Hol, Hb0, Hb1, Heq⟩ := Hi
      have Hm : (sint.Z i + 1).toNat = 0 := by word
      rw [Hm] at Heq
      simp only [List.drop_zero, natOfBytes_groupOrderBytes, Nat.sub_zero] at Heq
      have Hout := natOfBytes_lt (toU8 outL)
      rw [length_toU8, Hol] at Hout
      have Hn : groupOrder < 256 ^ 32 := by decide
      have Hval : natOfBytes (toU8 outL) = groupOrder - natOfBytes (toU8 s.arr) := by
        rcases Int.lt_or_le b 1 with h | h
        · obtain rfl : b = 0 := by omega
          simp only [Int.toNat_zero, zero_mul, add_zero] at Heq
          omega
        · obtain rfl : b = 1 := by omega
          simp only [Int.toNat_one, one_mul] at Heq
          omega
      have Hres : (array.mk 32 (ofU8 (bytesOfNat 32 (Ecdsa.normalizeS (natOfBytes (toU8 s.arr))))) :
          GoArray w8 32) = array.mk 32 outL := by
        have h := bytesOfNat_natOfBytes (toU8 outL)
        rw [length_toU8, Hol] at h
        rw [Ecdsa.normalizeS, ite_eq_left Hhigh, ← Hval, h, ofU8_toU8]
      rw [Hres]
      iapply HΦ; itrivial

end
end TxscriptCrypto
end Perennial
