import Txscript.Crypto.Scalar
import Txscript.Crypto.HighS

/-!
  # `ScalarInRange` is the 32-byte range check `[1, n - 1]`

  The fork's `ScalarInRange(b)` (`ecdsalax.go`, commit d423ffd) returns false
  unless `ScalarBelowOrder(b)` holds (32 bytes, below `n`), then scans `b` for
  a nonzero byte: the first one returns true, and a scan that finds none
  returns false. It is the range check Core's `secp256k1_ecdsa_verify`
  applies to `r` and `s`, and its body is in the snapshot.

  The scan's invariant: every byte before the counter is zero. Its counter
  runs from 0 up to `len(b)` (32 here), so the measure `len(b) - i` decreases
  on every backedge. A nonzero byte makes the value at least 1
  (`one_le_natOfBytes_of_getElem?`); an all-zero string reads as 0
  (`natOfBytes_eq_zero_of_forall`).

  Checked claims:
  * `wpScalarInRange`: given read access to a slice holding `b` and the
    initialized `groupOrder`, the translated `ScalarInRange` returns
    `scalarInRange b` (`length = 32 ∧ 1 ≤ natOfBytes b < n`) and gives the
    slice back.
  * `one_le_natOfBytes_of_getElem?`: a byte string with a nonzero byte reads
    as at least 1.
-/

namespace BtcVerified.Btcd.ScriptCrypto

open BtcVerified.Secp256k1

/-- A byte string with a nonzero byte anywhere reads as at least 1. -/
theorem one_le_natOfBytes_of_getElem? {b : List UInt8} {i : Nat} {x : UInt8}
    (hx : b[i]? = some x) (hne : x ≠ 0) : 1 ≤ natOfBytes b := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hb : b = b.take i ++ b[i] :: b.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [hb, natOfBytes_append, Der.natOfBytes_cons]
  have h1 : 1 ≤ b[i].toNat := by
    rcases Nat.eq_zero_or_pos b[i].toNat with h | h
    · exact absurd (UInt8.toNat_inj.mp (by simpa using h)) hne
    · exact h
  have h2 : 1 ≤ 256 ^ (b.drop (i + 1)).length := Nat.one_le_pow _ _ (by norm_num)
  have := Nat.mul_le_mul h1 h2
  omega

end BtcVerified.Btcd.ScriptCrypto

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptCrypto

open _root_.BtcVerified _root_.BtcVerified.Secp256k1 _root_.BtcVerified.Btcd.ScriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- Given read access to a slice holding `b` and the package variable
`groupOrder` holding the bytes of `n`, the translated `ScalarInRange` returns
whether `b` is 32 bytes reading as a number in `[1, n - 1]`, and gives the
slice back. -/
theorem wpScalarInRange
    [FuncUnfold scriptcrypto.ScalarInRange [] scriptcrypto.ScalarInRange.impl]
    [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
    (s : GoSlice) (b : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} b ∗ globalAddr scriptcrypto.groupOrder ↦□
        (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (Val #(functions scriptcrypto.ScalarInRange [])) (Val #s))
    {{ RET #(scalarInRange (toU8 b)); s ↦*{dq} b }} := by
  wp_start as ⟨Hs, #Hg⟩
  ihave %Hlen := ownSlice_len $$ Hs
  wp_auto
  wp_apply wpScalarBelowOrder s b dq $$ [Hs Hg] as Hs
  · iframe; iexact Hg
  cases Hbelow : scalarBelowOrder (toU8 b)
  · -- Out of range: not 32 bytes, or at least `n`.
    wp_auto
    have Hf : scalarInRange (toU8 b) = false := by
      have h : ¬ ((toU8 b).length = 32 ∧ natOfBytes (toU8 b) < groupOrder) := by
        rw [← scalarBelowOrder_eq]; simpa using Hbelow
      rw [Bool.eq_false_iff]; intro h'
      exact h ⟨((scalarInRange_eq _).mp h').1, ((scalarInRange_eq _).mp h').2.2⟩
    rw [Hf]
    iapply HΦ $$ Hs
  · wp_auto
    have Hbelow' : (toU8 b).length = 32 ∧ natOfBytes (toU8 b) < groupOrder := by
      rw [← scalarBelowOrder_eq]; exact Hbelow
    -- Loop invariant: the bytes before the counter are zero.
    ihave IH : iprop(∃ (k : w64),
        "i" ∷ i_ptr ↦ k ∗
        "Hs" ∷ s ↦*{dq} b ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.len ∧
          ∀ (j : Nat), j < (sint.Z k).toNat → b[j]? = some (0 : w8)⌝) $$ [i Hs]
    · iexists _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      intro j hj
      simp at hj
    wp_for IH
    wp_if_destruct
    · have Hlt : (sint.Z k).toNat < b.length := by rw [Hlen.1]; word
      obtain ⟨x, Hx⟩ : ∃ x, b[(sint.Z k).toNat]? = some x :=
        ⟨_, List.getElem?_eq_getElem Hlt⟩
      have Hbound : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z s.len := ⟨Hk.1, by word⟩
      simp only [Hbound, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index s (sint.Z k) b dq x Hk.1 $$ [Hs] with Hs
      · iframe; ipureintro; exact Hx
      wp_if_destruct
      · -- A zero byte: one more zero before the counter.
        wp_for_post
        iframe
        iexists _
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        intro j hj
        by_cases earlier : j < (sint.Z k).toNat
        · exact Hk.2.2 j earlier
        · have : j = (sint.Z k).toNat := by word
          subst this
          exact Hx
      · -- A nonzero byte: the value is at least 1.
        wp_for_post
        have Hone : 1 ≤ natOfBytes (toU8 b) := by
          refine one_le_natOfBytes_of_getElem? (i := (sint.Z k).toNat)
            (x := UInt8.ofBitVec x) (by rw [List.getElem?_map, Hx]; rfl) ?_
          intro h; apply Hif; exact congrArg UInt8.toBitVec h
        have Ht : scalarInRange (toU8 b) = true :=
          (scalarInRange_eq _).mpr ⟨Hbelow'.1, Hone, Hbelow'.2⟩
        rw [Ht]
        iapply HΦ $$ Hs
    · -- Every byte is zero: the value is 0.
      have Hall : ∀ y ∈ toU8 b, y = 0 := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hj' : j < b.length := by simpa using hj
        have := Hk.2.2 j (by rw [Hlen.1] at hj'; word)
        have h2 : b[j] = 0 := by
          rw [List.getElem?_eq_getElem hj'] at this; exact Option.some.inj this
        simp only [toU8, List.getElem_map, h2]; rfl
      have Hzero := natOfBytes_eq_zero_of_forall Hall
      have Hf : scalarInRange (toU8 b) = false := by
        rw [Bool.eq_false_iff]; intro h'
        have := ((scalarInRange_eq _).mp h').2.1
        omega
      rw [Hf]
      iapply HΦ $$ Hs

end
end TxscriptCrypto
end Perennial
