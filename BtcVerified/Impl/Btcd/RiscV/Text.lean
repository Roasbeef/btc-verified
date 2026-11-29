import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # Instruction fetch from a linked region

  Each symbol supplies its own entry and bytes to the shared RV64 machine.

  Checked claims:
  * Every mapped in-range read agrees with the supplied bytes.
  * A decode of those bytes gives a step from the corresponding machine PC.
-/

namespace BtcVerified.Impl.Btcd.RiscV.Text

/-- The memory byte at each symbol offset is its pinned ELF byte. -/
def Mapped (entry : Word) (image : Array (BitVec 8)) (m : Memory) : Prop :=
  ∀ i, i < image.size → m (entry + BitVec.ofNat 64 i) = image[i]!

/-- A store disjoint from every text byte preserves a mapped code region. -/
theorem Mapped.afterStore {entry a : Word} {image : Array (BitVec 8)} {m : Memory}
    (hm : Mapped entry image m) (width : Nat) (v : Word)
    (apart : ∀ i, i < image.size → width ≤ (entry + BitVec.ofNat 64 i - a).toNat) :
    Mapped entry image (storeLE width m a v) := by
  intro i hi
  exact (ite_eq_right (Nat.not_lt.mpr (apart i hi))).trans (hm i hi)

/-- The reference memory for reading the symbol bytes at virtual addresses. -/
def text (entry : Word) (image : Array (BitVec 8)) (a : Word) : BitVec 8 :=
  image[(a - entry).toNat]?.getD 0

/-- An in-range offset fits in 64 bits and selects its mapped text byte. -/
private theorem textByte {entry : Word} {image : Array (BitVec 8)} (fits : image.size ≤ 2 ^ 64)
    (i : Nat) (h : i < image.size) :
    text entry image (entry + BitVec.ofNat 64 i) = image[i]! := by
  have bound : i < 2 ^ 64 := by omega
  unfold text
  rw [BitVec.add_comm entry, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  simp [h]

/-- Every read contained within mapped text equals a read from the pinned image. -/
theorem readText {entry : Word} {image : Array (BitVec 8)} (fits : image.size ≤ 2 ^ 64)
    {m : Memory} (hm : Mapped entry image m) (off n : Nat) (h : off + n ≤ image.size) :
    readLE m (entry + BitVec.ofNat 64 off) n =
      readLE (text entry image) (entry + BitVec.ofNat 64 off) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hj : off + n < image.size := by omega
    simp only [readLE, ih (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, hm _ hj,
      textByte (entry := entry) fits _ hj]

/-- Execute from a PC at a known symbol offset using the memory-fetching step. -/
theorem decodedStep {entry : Word} {image : Array (BitVec 8)} (fits : image.size ≤ 2 ^ 64)
    (off n : Nat) (op : Instruction)
    (hbound : off + n ≤ image.size) (hlen : n = 2 ∨ n = 4)
    (hwidth : (if (readLE (text entry image) (entry + BitVec.ofNat 64 off) 2).toNat % 4 = 3
      then 4 else 2) = n)
    (hdecode : (if n = 4 then decode32 else decode16)
      (readLE (text entry image) (entry + BitVec.ofNat 64 off) n).toNat = some op)
    (r : Nat → Word) (m : Memory) (hm : Mapped entry image m) :
    step ⟨entry + BitVec.ofNat 64 off, r, m⟩ =
      some (execute op n ⟨entry + BitVec.ofNat 64 off, r, m⟩) := by
  simp only [step, readText fits hm off 2 (by omega)]
  split <;> rename_i hc
  · simp only [hc, ite_true] at hwidth
    subst n
    rw [readText fits hm off 4 hbound]
    simp_all
  · simp only [hc, ite_false] at hwidth
    subst n
    simp_all

end BtcVerified.Impl.Btcd.RiscV.Text
