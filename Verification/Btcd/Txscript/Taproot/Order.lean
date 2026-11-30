import Txscript.Taproot.Contracts

/-!
  # Go's byte-string order is the Lean rule's `bytesLe`

  `tapBranchHash` swaps its two children when `bytes.Compare(l, r) > 0`.
  `bytes.Compare` is Go's lexicographic order on unsigned bytes
  (`GoStringLt`, through `compareResult`); the Lean rule orders the children
  with `Taproot.bytesLe`. This file relates the two.

  Checked claims:
  * `bytesLe_toU8_iff`: `bytesLe` of two Go byte strings holds exactly when
    the first is below the second in Go's order or equal to it.
  * `compareResult_pos_iff`: `bytes.Compare`'s result is positive (as a
    signed word) exactly when `bytesLe` of the two fails.
-/

namespace Perennial

namespace TxscriptTaproot

open TxscriptCrypto _root_.BtcVerified

/-- `bytesLe` of two Go byte strings holds exactly when the first is below
the second in Go's lexicographic order, or equal to it. -/
theorem bytesLe_toU8_iff [GooseExts] : ∀ (a b : List w8),
    Script.Taproot.bytesLe (toU8 a) (toU8 b) = true ↔ go.GoStringLt a b ∨ a = b
  | [], [] => by simp [Script.Taproot.bytesLe]
  | [], y :: ys => by
    simp only [toU8, List.map_nil, List.map_cons, Script.Taproot.bytesLe, true_iff]
    exact Or.inl (go.goStringLt_nil_cons y ys)
  | x :: xs, [] => by
    simp only [toU8, List.map_nil, List.map_cons, Script.Taproot.bytesLe,
      Bool.false_eq_true, false_iff, not_or]
    exact ⟨go.goStringLt_not_nil _, List.cons_ne_nil _ _⟩
  | x :: xs, y :: ys => by
    have ih := bytesLe_toU8_iff xs ys
    simp only [toU8] at ih
    simp only [toU8, List.map_cons, Script.Taproot.bytesLe, go.goStringLt_cons_iff,
      List.cons.injEq]
    have hlt : (UInt8.ofBitVec x < UInt8.ofBitVec y) ↔ uint.Z x < uint.Z y := by
      rw [UInt8.lt_iff_toNat_lt]
      simp only [uint.Z, UInt8.toNat_ofBitVec]
      omega
    have heq : (UInt8.ofBitVec x = UInt8.ofBitVec y) ↔ x = y := by
      constructor
      · intro h; exact congrArg UInt8.toBitVec h
      · intro h; rw [h]
    by_cases h1 : uint.Z x < uint.Z y
    · have : UInt8.ofBitVec x < UInt8.ofBitVec y := hlt.2 h1
      simp [this, h1]
    · have : ¬ UInt8.ofBitVec x < UInt8.ofBitVec y := fun h => h1 (hlt.1 h)
      simp only [this, ite_false, h1, false_or]
      by_cases h2 : x = y
      · subst h2
        simp only [ite_true, true_and]
        rw [ih]
      · have : ¬ UInt8.ofBitVec x = UInt8.ofBitVec y := fun h => h2 (heq.1 h)
        simp [this, h2]

/-- `bytes.Compare`'s result is a positive signed word exactly when the first
byte string is not lexicographically at most the second (`bytesLe`). -/
theorem compareResult_pos_iff [GooseExts] (a b : List w8) :
    sint.Z (W64 0) < sint.Z (compareResult a b) ↔
      Script.Taproot.bytesLe (toU8 a) (toU8 b) = false := by
  have h := bytesLe_toU8_iff a b
  unfold compareResult
  by_cases hlt : go.GoStringLt a b
  · have : Script.Taproot.bytesLe (toU8 a) (toU8 b) = true := h.2 (Or.inl hlt)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), this]
    decide
  · by_cases heq : a = b
    · have : Script.Taproot.bytesLe (toU8 a) (toU8 b) = true := h.2 (Or.inr heq)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), ite_eq_left_of_eq_true _ _ (eq_true heq),
        this]
      decide
    · have : Script.Taproot.bytesLe (toU8 a) (toU8 b) = false := by
        cases hb : Script.Taproot.bytesLe (toU8 a) (toU8 b)
        · rfl
        · rcases h.1 hb with h' | h'
          · exact absurd h' hlt
          · exact absurd h' heq
      rw [ite_eq_right_of_eq_false _ _ (eq_false hlt),
        ite_eq_right_of_eq_false _ _ (eq_false heq), this]
      decide

end TxscriptTaproot
end Perennial
