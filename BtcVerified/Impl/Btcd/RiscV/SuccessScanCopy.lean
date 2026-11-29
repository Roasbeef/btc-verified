import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Impl.Btcd.RiscV.SuccessScanImage
import BtcVerified.Impl.Btcd.RiscV.TokenizerImage

/-!
  # Copying the constructed tokenizer into the scanner's stack frame

  ScriptHasOpSuccess stores Go's aggregate result registers in a temporary
  object, leaving the struct padding untouched. Eleven pairs of loads and stores
  copy its 88 bytes to the receiver for the first call to Next.

  Checked claims:
  * Each field of the local receiver has the corresponding Go register value
    truncated to the field's width.
  * The call enters Next with this receiver, the scanner's stack and goroutine,
    and a link to the instruction following the call.
  * The two 88-byte stack areas contain all writes on this path.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan

set_option maxRecDepth 8192

private abbrev Slots := List (Nat × Nat × Nat)

private def slots : Slots :=
  [(216, 8, 19), (208, 8, 18), (200, 8, 9), (192, 8, 8), (184, 8, 17), (176, 8, 16),
   (168, 4, 15), (164, 4, 14), (160, 2, 13), (152, 8, 12), (144, 8, 11), (136, 8, 10)]

private def save (r : Nat → Word) (m : Memory) : Slots → Memory
  | [] => m
  | (off, size, regno) :: xs =>
    storeLE size (save r m xs) (r 2 + BitVec.ofNat 64 off) (r regno)

private def copy (m : Memory) (dst src : Word) : Nat → Memory
  | 0 => m
  | i + 1 => store64 (copy m dst src i) (dst + BitVec.ofNat 64 (8 * i))
      (readLE m (src + BitVec.ofNat 64 (8 * i)) 8)

/-- The scanner stores the result registers and copies eleven words, including
the original padding bytes from the temporary stack object. -/
def copyMemory (r : Nat → Word) (m : Memory) : Memory :=
  copy (save r m slots) (r 2 + 48) (r 2 + 136) 11

private theorem copyMapped {a : Word} {img : Array (BitVec 8)} (m : Memory) (dst src : Word)
    (mapped : Text.Mapped a img m) (safe : DisjointRead dst 88 a img.size)
    (n : Nat) (hn : n ≤ 11) : Text.Mapped a img (copy m dst src n) := by
  induction n with
  | zero => exact mapped
  | succ i ih => exact (ih (by omega)).afterStore 8 _ (safe.storeField (8 * i) 8 (by omega))

private theorem copyRead (m : Memory) (dst src a : Word) (width : Nat)
    (safe : DisjointRead dst 88 a width) (n : Nat) (hn : n ≤ 11) :
    readLE (copy m dst src n) a width = readLE m a width := by
  induction n with
  | zero => rfl
  | succ i ih => exact ((safe.storeField (8 * i) 8 (by omega)).read_store _ _).trans (ih (by omega))

private theorem localSafe {sp a : Word} {width : Nat} (safe : DisjointRead (sp + 48) 176 a width)
    (off size : Nat) (lo : 48 ≤ off) (hi : off + size ≤ 224) :
    DisjointRead (sp + BitVec.ofNat 64 off) size a width := by
  have field := safe.storeField (off - 48) size (by omega)
  rw [BitVec.add_assoc, show (48 : Word) + BitVec.ofNat 64 (off - 48) = BitVec.ofNat 64 off by
    rw [show (48 : Word) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add, Nat.add_sub_of_le lo]]
    at field
  exact field

private theorem saveMapped {a : Word} {img : Array (BitVec 8)} (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped a img m) (safe : DisjointRead (r 2 + 48) 176 a img.size) (xs : Slots)
    (fit : ∀ x ∈ xs, 48 ≤ x.1 ∧ x.1 + x.2.1 ≤ 224) : Text.Mapped a img (save r m xs) := by
  induction xs with
  | nil => exact mapped
  | cons x xs ih =>
    obtain ⟨off, size, regno⟩ := x
    obtain ⟨lo, hi⟩ := fit _ (.head _)
    exact (ih (fun y hy => fit y (.tail _ hy))).afterStore size (r regno)
      (localSafe safe off size lo hi)

private theorem saveRead (r : Nat → Word) (m : Memory) (a : Word) (width : Nat)
    (safe : DisjointRead (r 2 + 48) 176 a width) (xs : Slots)
    (fit : ∀ x ∈ xs, 48 ≤ x.1 ∧ x.1 + x.2.1 ≤ 224) : readLE (save r m xs) a width =
      readLE m a width := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨off, size, regno⟩ := x
    obtain ⟨lo, hi⟩ := fit _ (.head _)
    exact ((localSafe safe off size lo hi).read_store _ (r regno)).trans
      (ih (fun y hy => fit y (.tail _ hy)))

private theorem slotsFit : ∀ x ∈ slots, 48 ≤ x.1 ∧ x.1 + x.2.1 ≤ 224 := by simp [slots]

private theorem localPart {sp a : Word} {width : Nat} (safe : DisjointRead (sp + 48) 176 a width) :
    DisjointRead (sp + 48) 88 a width := fun i hi => le_trans (by decide) (safe i hi)

/-- Every text mapping outside the temporary and receiver survives the copy. -/
theorem mapped_copyMemory (r : Nat → Word) (m : Memory) {a : Word} {img : Array (BitVec 8)}
    (mapped : Text.Mapped a img m) (safe : DisjointRead (r 2 + 48) 176 a img.size) :
    Text.Mapped a img (copyMemory r m) :=
  copyMapped _ _ _ (saveMapped r m mapped safe slots slotsFit) (localPart safe) 11 (by decide)

/-- Reads outside the two adjacent 88-byte objects retain their original values. -/
theorem read_copyMemory (r : Nat → Word) (m : Memory) (a : Word) (n : Nat)
    (safe : DisjointRead (r 2 + 48) 176 a n) : readLE (copyMemory r m) a n = readLE m a n :=
  (copyRead _ _ _ a n (localPart safe) 11 (by decide)).trans (saveRead r m a n safe slots slotsFit)

private theorem byte_of_read (m : Memory) (a : Word) (i : Fin 8) :
    ((readLE m a 8) >>> (8 * i.val)).truncate 8 = m (a + BitVec.ofNat 64 i.val) := by
  obtain ⟨i, hi⟩ := i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases i <;> interval_cases j <;> simp [readLE]

private theorem copyByte (m : Memory) (dst src : Word) (n w : Nat) (b : Fin 8)
    (wn : w < n) (hn : n ≤ 11) : copy m dst src n (dst + BitVec.ofNat 64 (8 * w + b.val)) =
      m (src + BitVec.ofNat 64 (8 * w + b.val)) := by
  induction n with
  | zero => omega
  | succ i ih =>
    unfold copy store64 storeLE
    rw [show dst + BitVec.ofNat 64 (8 * w + b.val) - (dst + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (8 * w + b.val) - BitVec.ofNat 64 (8 * i) by
      rw [← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel]]
    by_cases newest : w = i
    · subst w
      rw [show BitVec.ofNat 64 (8 * i + b.val) - BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 b.val by
        rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]]
      have bound : (BitVec.ofNat 64 b.val).toNat = b.val :=
        Nat.mod_eq_of_lt (by have := b.isLt; omega)
      rw [bound, ite_eq_left b.isLt, byte_of_read m _ b, BitVec.add_assoc]
      rw [BitVec.ofNat_add]
    · have disjoint : ∀ (i w : Fin 11) (b : Fin 8), w.val < i.val →
          8 ≤ (BitVec.ofNat 64 (8 * w.val + b.val) - BitVec.ofNat 64 (8 * i.val)).toNat := by decide
      rw [ite_eq_right
        (Nat.not_lt.mpr (disjoint ⟨i, by omega⟩ ⟨w, by omega⟩ b (show w < i by omega)))]
      exact ih (by omega) (by omega)

private theorem localRead (m : Memory) (dst src : Word) (off width : Nat)
    (fits : off + width ≤ 88) :
    readLE (copy m dst src 11) (dst + BitVec.ofNat 64 off) width =
      readLE m (src + BitVec.ofNat 64 off) width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    have idx : 8 * ((off + n) / 8) + ((off + n) % 8) = off + n := by omega
    have same := copyByte m dst src 11 ((off + n) / 8) ⟨(off + n) % 8, by omega⟩
      (by omega) (by decide)
    simp only [idx] at same
    rw [readLE, readLE, ih (by omega), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, same]

private def savedField (r : Nat → Word) (m : Memory) (xs : Slots) (pos width : Nat) : Word :=
  readLE (save r m xs) (r 2 + BitVec.ofNat 64 pos) width

private theorem skipField (r : Nat → Word) (m : Memory) (xs : Slots) (pos off n width k : Nat)
    (away : ∀ b : Fin width,
      n ≤ (BitVec.ofNat 64 pos + BitVec.ofNat 64 b - BitVec.ofNat 64 off).toNat) :
    savedField r m ((off, n, k) :: xs) pos width = savedField r m xs pos width :=
  (DisjointRead.atOffsets (r 2) away).read_store _ _

private theorem fullField (r : Nat → Word) (m : Memory) (xs : Slots) (pos k : Nat) :
    savedField r m ((pos, 8, k) :: xs) pos 8 = r k := readLE_store64 _ _ _

private theorem narrowFields (m : Memory) (a v : Word) :
    readLE (storeLE 2 m a v) a 2 = (v.truncate 16).zeroExtend 64 ∧
    readLE (storeLE 4 m a v) a 4 = (v.truncate 32).zeroExtend 64 := by
  have addr (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  constructor <;>
    simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> interval_cases i <;> simp

private theorem halfField (r : Nat → Word) (m : Memory) (xs : Slots) (pos k : Nat) :
    savedField r m ((pos, 2, k) :: xs) pos 2 = ((r k).truncate 16).zeroExtend 64 :=
  (narrowFields _ _ _).1

private theorem intField (r : Nat → Word) (m : Memory) (xs : Slots) (pos k : Nat) :
    savedField r m ((pos, 4, k) :: xs) pos 4 = ((r k).truncate 32).zeroExtend 64 :=
  (narrowFields _ _ _).2

/-- The fields of the stack-resident tokenizer correspond to the result registers
of the Go constructor. The two padding gaps have no semantic field. -/
structure CopiedFields (m : Memory) (tok : Word) (r : Nat → Word) : Prop where
  /-- The script slice points at the returned backing pointer. -/
  pointer : readLE m tok 8 = r 10
  /-- The slice length is the returned length. -/
  length : readLE m (tok + 8) 8 = r 11
  /-- The slice capacity is the returned capacity. -/
  capacity : readLE m (tok + 16) 8 = r 12
  /-- The version occupies two bytes. -/
  version : readLE m (tok + 24) 2 = ((r 13).truncate 16).zeroExtend 64
  /-- The byte cursor occupies four bytes. -/
  cursor : readLE m (tok + 28) 4 = ((r 14).truncate 32).zeroExtend 64
  /-- The opcode ordinal occupies four bytes. -/
  ordinal : readLE m (tok + 32) 4 = ((r 15).truncate 32).zeroExtend 64
  /-- The opcode pointer is the returned pointer. -/
  opcode : readLE m (tok + 40) 8 = r 16
  /-- The pushed-data slice has the returned backing pointer. -/
  dataPointer : readLE m (tok + 48) 8 = r 17
  /-- The pushed-data length is the returned length. -/
  dataLength : readLE m (tok + 56) 8 = r 8
  /-- The pushed-data capacity is the returned capacity. -/
  dataCapacity : readLE m (tok + 64) 8 = r 9
  /-- The error interface has the returned type word. -/
  errorType : readLE m (tok + 72) 8 = r 18
  /-- The error interface has the returned data word. -/
  errorData : readLE m (tok + 80) 8 = r 19

/-- Each receiver field recovers the constructor register value at its Go width,
for any register values and any initial stack bytes. -/
theorem copied_fields (r : Nat → Word) (m : Memory) :
    CopiedFields (copyMemory r m) (r 2 + 48) r := by
  have agree (off width : Nat) (fit : off + width ≤ 88) :
      readLE (copyMemory r m) (r 2 + 48 + BitVec.ofNat 64 off) width =
        savedField r m slots (136 + off) width := by
    rw [copyMemory, localRead _ _ _ off width fit, savedField, BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  constructor
  · apply Eq.trans (by simpa using agree 0 8 (by decide))
    simp (disch := decide) only [slots, skipField, fullField]
  · apply Eq.trans (by simpa using agree 8 8 (by decide))
    simp (disch := decide) only [slots, skipField, fullField]
  · apply Eq.trans (by simpa using agree 16 8 (by decide))
    simp (disch := decide) only [slots, skipField, fullField]
  · apply Eq.trans (by simpa using agree 24 2 (by decide))
    simp (disch := decide) only [slots, skipField, halfField]
  · apply Eq.trans (by simpa using agree 28 4 (by decide))
    simp (disch := decide) only [slots, skipField, intField]
  · apply Eq.trans (by simpa using agree 32 4 (by decide))
    simp (disch := decide) only [slots, skipField, intField]
  · apply Eq.trans (by simpa using agree 40 8 (by decide))
    simp (disch := decide) only [slots, skipField, fullField]
  · apply Eq.trans (by simpa using agree 48 8 (by decide))
    simp (disch := decide) only [slots, skipField, fullField]
  · apply Eq.trans (by simpa using agree 56 8 (by decide))
    simp (disch := decide) only [slots, skipField, fullField]
  · apply Eq.trans (by simpa using agree 64 8 (by decide))
    simp (disch := decide) only [slots, skipField, fullField]
  · apply Eq.trans (by simpa using agree 72 8 (by decide))
    simp (disch := decide) only [slots, skipField, fullField]
  · apply Eq.trans (by simpa using agree 80 8 (by decide))
    simp only [slots, fullField]

private def copyRegs (r : Nat → Word) (m : Memory) (src : Word) : Nat → Nat → Word
  | 0 => r
  | i + 1 => put (copyRegs r m src i) 5 (readLE m (src + BitVec.ofNat 64 (8 * i)) 8)

private theorem copyRegs_same (r : Nat → Word) (m : Memory) (src : Word) (n j : Nat)
    (other : j ≠ 5) : copyRegs r m src n j = r j := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [copyRegs, put_apply, other] using ih

private theorem copySteps (r : Nat → Word) (m : Memory) (dst src : Word)
    (dest : r 10 = dst) (source : r 6 = src) (separate : DisjointRead dst 88 src 88)
    (mapped : Text.Mapped entry image m) (safe : DisjointRead dst 88 entry image.size)
    (n : Nat) (hn : n ≤ 11) :
    Reaches ⟨entry + 86, r, m⟩ ⟨entry + BitVec.ofNat 64 (86 + 8 * n),
      copyRegs r m src n, copy m dst src n⟩ := by
  let parcel (start i size : Nat) :=
    (readLE (Text.text entry image) (entry + BitVec.ofNat 64 (start + 8 * i)) size).toNat
  have cert : ∀ i : Fin 11, parcel 86 i 2 % 4 = 3 ∧
      decode32 (parcel 86 i 4) = some (.load 5 6 8 (BitVec.ofNat 64 (8 * i))) ∧
      parcel 90 i 2 % 4 = 3 ∧
      decode32 (parcel 90 i 4) = some (.sd 10 5 (BitVec.ofNat 64 (8 * i))) :=
    by decide +kernel
  induction n with
  | zero => exact .refl
  | succ i ih =>
    obtain ⟨w1, dec1, w2, dec2⟩ := cert ⟨i, by omega⟩
    have size : image.size = 254 := by decide
    have code := copyMapped m dst src mapped safe i (by omega)
    have load := Text.decodedStep (entry := entry) (image := image) (by decide) (86 + 8 * i) 4
      (.load 5 6 8 (BitVec.ofNat 64 (8 * i))) (by omega) (by decide) (ite_eq_left w1) dec1
      (copyRegs r m src i) _ code
    have store := Text.decodedStep (entry := entry) (image := image) (by decide) (90 + 8 * i) 4
      (.sd 10 5 (BitVec.ofNat 64 (8 * i))) (by omega) (by decide) (ite_eq_left w2) dec2
      (copyRegs r m src (i + 1)) _ code
    have pc1 : entry + BitVec.ofNat 64 (86 + 8 * i) + BitVec.ofNat 64 4 =
        entry + BitVec.ofNat 64 (90 + 8 * i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have pc2 : entry + BitVec.ofNat 64 (90 + 8 * i) + BitVec.ofNat 64 4 =
        entry + BitVec.ofNat 64 (86 + 8 * (i + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have srcReg := (copyRegs_same r m src i 6 (by decide)).trans source
    have dstReg := (copyRegs_same r m src i 10 (by decide)).trans dest
    have fresh := copyRead m dst src (src + BitVec.ofNat 64 (8 * i)) 8
      (separate.field (8 * i) 8 (by omega)) i (by omega)
    suffices mid :
        step ⟨entry + BitVec.ofNat 64 (86 + 8 * i), copyRegs r m src i, copy m dst src i⟩ =
        some ⟨entry + BitVec.ofNat 64 (90 + 8 * i), copyRegs r m src (i + 1), copy m dst src i⟩ by
      apply ((ih (by omega)).tail mid).tail
      simpa (config := { decide := true }) only [execute, reg, pc2, dstReg, copyRegs,
        put_apply, State.pc, State.mem, State.regs, ↓reduceIte, copy] using store
    simpa (config := { decide := true }) only [execute, reg, pc1, srcReg, fresh, copyRegs,
      State.pc, State.mem, State.regs, ↓reduceIte] using load

/-- Starting at the constructor's return PC, the scanner copies its returned
aggregate and calls the linked Next method with the stack-resident receiver.
The link identifies the next instruction in the scanner. -/
theorem calls_next (r : Nat → Word) (m : Memory) (mapped : Text.Mapped entry image m)
    (safe : DisjointRead (r 2 + 48) 176 entry image.size) :
    Arrives ⟨entry + 54, r, m⟩ (fun s => s.pc = Tokenizer.entry ∧ s.regs 1 = entry + 184 ∧
      s.regs 2 = r 2 ∧ s.regs 10 = r 2 + 48 ∧ s.regs 27 = r 27 ∧ s.mem = copyMemory r m) := by
  symbol_step (entry, image, mapped) 54 2 (.sd 2 10 136)
  have code1 := mapped.afterStore 8 (r 10) (localSafe safe 136 8 (by decide) (by decide))
  symbol_step (entry, image, code1) 56 2 (.sd 2 11 144)
  have code2 := code1.afterStore 8 (r 11) (localSafe safe 144 8 (by decide) (by decide))
  symbol_step (entry, image, code2) 58 2 (.sd 2 12 152)
  have code3 := code2.afterStore 8 (r 12) (localSafe safe 152 8 (by decide) (by decide))
  symbol_step (entry, image, code3) 60 4 (.sh 2 13 160)
  have code4 := code3.afterStore 2 (r 13) (localSafe safe 160 2 (by decide) (by decide))
  symbol_step (entry, image, code4) 64 2 (.sw 2 14 164)
  have code5 := code4.afterStore 4 (r 14) (localSafe safe 164 4 (by decide) (by decide))
  symbol_step (entry, image, code5) 66 2 (.sw 2 15 168)
  have code6 := code5.afterStore 4 (r 15) (localSafe safe 168 4 (by decide) (by decide))
  symbol_step (entry, image, code6) 68 2 (.sd 2 16 176)
  have code7 := code6.afterStore 8 (r 16) (localSafe safe 176 8 (by decide) (by decide))
  symbol_step (entry, image, code7) 70 2 (.sd 2 17 184)
  have code8 := code7.afterStore 8 (r 17) (localSafe safe 184 8 (by decide) (by decide))
  symbol_step (entry, image, code8) 72 2 (.sd 2 8 192)
  have code9 := code8.afterStore 8 (r 8) (localSafe safe 192 8 (by decide) (by decide))
  symbol_step (entry, image, code9) 74 2 (.sd 2 9 200)
  have code10 := code9.afterStore 8 (r 9) (localSafe safe 200 8 (by decide) (by decide))
  symbol_step (entry, image, code10) 76 2 (.sd 2 18 208)
  have code11 := code10.afterStore 8 (r 18) (localSafe safe 208 8 (by decide) (by decide))
  symbol_step (entry, image, code11) 78 2 (.sd 2 19 216)
  have code12 := code11.afterStore 8 (r 19) (localSafe safe 216 8 (by decide) (by decide))
  symbol_step (entry, image, code12) 80 2 (.addi 10 2 48)
  symbol_step (entry, image, code12) 82 4 (.addi 6 2 136)
  let regs := put (put r 10 (r 2 + 48)) 6 (r 2 + 136)
  let staged := save r m slots
  have code : Text.Mapped entry image staged := saveMapped r m mapped safe slots slotsFit
  have separate : DisjointRead (r 2 + 48) 88 (r 2 + 136) 88 :=
    DisjointRead.atOffsets (r 2) (by decide)
  apply Arrives.prepend (copySteps regs staged _ _ rfl rfl separate code (localPart safe)
    11 (by decide))
  let doneRegs := copyRegs regs staged (r 2 + 136) 11
  have doneCode := mapped_copyMemory r m mapped safe
  change Arrives ⟨entry + 174, doneRegs, copyMemory r m⟩ _
  symbol_step (entry, image, doneCode) 174 4 (.jal 0 6)
  symbol_step (entry, image, doneCode) 180 4 (.jal 1 30596)
  refine ⟨_, .refl, rfl, rfl, ?_, ?_, ?_, rfl⟩ <;>
    simp [doneRegs, regs, put_apply, copyRegs_same]

end BtcVerified.Impl.Btcd.RiscV.SuccessScan
