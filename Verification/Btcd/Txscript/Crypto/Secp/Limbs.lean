import Txscript.Crypto.Secp.Repr

/-!
  # Limb arithmetic for `FieldVal` and `ModNScalar`

  Pure facts about `limbsNat`, the number a list of `uint32` limbs denotes in
  base `2^w`, used by the proofs of the field and scalar operations.

  Checked claims:
  * `limbsNat_eq_zero_iff`: limbs denote zero exactly when every limb is zero.
  * `limbsNat_lt`: limbs below `2^w` denote a number below `2^(w·length)`.
  * `limbsNat_inj`: limbs below `2^w` are determined by the number they denote
    (so a normalized field value is its canonical representation).
  * `limbsNat_mod_two`: for `w > 0`, the parity is the parity of the low limb.
  * `fvNat_eq_iff_limbs`: two normalized field values denote the same number
    exactly when their limbs are equal.
-/

namespace Perennial
namespace TxscriptSecp

open github_com.decred.dcrd.dcrec

/-- Limbs denote zero exactly when they are all zero. -/
theorem limbsNat_eq_zero_iff (w : Nat) (l : List w32) :
    limbsNat w l = 0 ↔ ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => simp [limbsNat]
  | cons a l ih =>
    simp only [limbsNat, List.mem_cons, forall_eq_or_imp, ← ih]
    have h2 : 0 < 2 ^ w := Nat.pow_pos (by decide)
    constructor
    · intro h
      have ha : a.toNat = 0 := by omega
      refine ⟨BitVec.eq_of_toNat_eq (by simpa using ha), ?_⟩
      rcases Nat.mul_eq_zero.mp (by omega : 2 ^ w * limbsNat w l = 0) with h' | h'
      · omega
      · exact h'
    · rintro ⟨rfl, h⟩
      simp [h]

/-- Limbs each below `2^w` denote a number below `2^(w·length)`. -/
theorem limbsNat_lt {w : Nat} {l : List w32} (h : ∀ a ∈ l, a.toNat < 2 ^ w) :
    limbsNat w l < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp [limbsNat]
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have hl := ih h.2
    simp only [limbsNat, List.length_cons, Nat.mul_succ, Nat.pow_add]
    have : 2 ^ w * limbsNat w l + 2 ^ w ≤ 2 ^ w * 2 ^ (w * l.length) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
    rw [Nat.mul_comm (2 ^ (w * l.length))]
    omega

/-- Limbs each below `2^w`, of the same length, are determined by the number
they denote. -/
theorem limbsNat_inj {w : Nat} {a b : List w32} (hlen : a.length = b.length)
    (ha : ∀ x ∈ a, x.toNat < 2 ^ w) (hb : ∀ x ∈ b, x.toNat < 2 ^ w)
    (h : limbsNat w a = limbsNat w b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at hlen
    | cons y b =>
      simp only [List.mem_cons, forall_eq_or_imp] at ha hb
      simp only [limbsNat] at h
      have hx : x.toNat = y.toNat := by
        have := congrArg (· % 2 ^ w) h
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha.1,
          Nat.mod_eq_of_lt hb.1] at this
        exact this
      have hpos : 0 < 2 ^ w := Nat.pow_pos (by decide)
      have hr : limbsNat w a = limbsNat w b := by
        have : 2 ^ w * limbsNat w a = 2 ^ w * limbsNat w b := by omega
        exact Nat.eq_of_mul_eq_mul_left hpos this
      rw [BitVec.eq_of_toNat_eq hx, ih (by simpa using hlen) ha.2 hb.2 hr]

/-- For `w > 0`, the parity of the number is the parity of the low limb. -/
theorem limbsNat_mod_two {w : Nat} (hw : 0 < w) (a : w32) (l : List w32) :
    limbsNat w (a :: l) % 2 = a.toNat % 2 := by
  simp only [limbsNat]
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]

section
variable [GooseExts]

/-- The limbs of a value of magnitude 1 are below `2^26`. -/
theorem limbs_lt_of_mag_one {v : secp256k1.v4.FieldVal} (h : FvMag 1 v) :
    ∀ a ∈ v.n'.arr, a.toNat < 2 ^ 26 := by
  intro a ha
  rw [← List.take_append_drop 9 v.n'.arr, List.mem_append] at ha
  rcases ha with ha | ha
  · have := h.2.1 a ha; omega
  · have := h.2.2 a ha; omega

/-- Two normalized field values denote the same number exactly when their
limbs are equal. -/
theorem fvNat_eq_iff_limbs {v w : secp256k1.v4.FieldVal} (hv : FvNorm v) (hw : FvNorm w) :
    fvNat v = fvNat w ↔ v.n'.arr = w.n'.arr := by
  constructor
  · intro h
    exact limbsNat_inj (by rw [hv.1.1, hw.1.1]) (limbs_lt_of_mag_one hv.1)
      (limbs_lt_of_mag_one hw.1) h
  · intro h; simp only [fvNat, h]

end

end TxscriptSecp
end Perennial
