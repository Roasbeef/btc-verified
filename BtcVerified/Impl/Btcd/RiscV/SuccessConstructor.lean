import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Impl.Btcd.RiscV.SuccessTokenizerImage

/-!
  # The linked version-zero tokenizer constructor

  MakeScriptTokenizer clears an 88-byte result area twice, fills its fields,
  and returns the value in Go ABI registers. Version zero takes the branch
  that initializes a nil error without calling the formatting routines.

  Checked claims:
  * With version zero and sufficient stack, the constructor returns the original
    script slice, zero version and cursor, initial opcode ordinal −1, nil opcode,
    nil data slice and nil error interface.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.Constructor

set_option maxRecDepth 8192

/-- The constructor saves its link at the base of a 176-byte stack frame. -/
def frame (sp : Word) : Word := sp + (-176)

private abbrev Writes := List (Nat × Nat × Word)

private def applyWrites (base : Word) (m : Memory) : Writes → Memory
  | [] => m
  | (off, size, value) :: older =>
    storeLE size (applyWrites base m older) (base + BitVec.ofNat 64 off) value

private def clears : Nat → Writes
  | 0 => []
  | n + 1 => (48 + 8 * n, 8, 0) :: clears n

private def spills (r : Nat → Word) : Writes := [(192, 8, r 11), (0, 8, r 1)]

private def fields (r : Nat → Word) : Writes :=
  [(80, 4, -1), (128, 8, 0), (120, 8, 0), (64, 8, r 13), (56, 8, r 12),
   (48, 8, r 11), (72, 2, 0)]

/-- The call writes the saved link, its incoming script pointer and the tokenizer
result area on the stack. Every byte outside these stores retains its entry value. -/
def resultMemory (r : Nat → Word) (m : Memory) : Memory :=
  applyWrites (frame (r 2)) m (fields r ++ clears 11 ++ clears 11 ++ spills r)

private theorem readWrites (base : Word) (m : Memory) (xs : Writes) (a : Word) (n : Nat)
    (safe : ∀ x ∈ xs, DisjointRead (base + BitVec.ofNat 64 x.1) x.2.1 a n) :
    readLE (applyWrites base m xs) a n = readLE m a n := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨off, size, value⟩ := x
    exact ((safe _ (.head _)).read_store _ value).trans (ih (fun y hy => safe y (.tail _ hy)))

/-- Any read outside the saved link, tokenizer result area and incoming pointer
spill sees exactly the caller's entry bytes after the constructor returns. -/
theorem read_resultMemory (r : Nat → Word) (m : Memory) (a : Word) (n : Nat)
    (link : Apart (frame (r 2)) a n) (result : DisjointRead (frame (r 2) + 48) 88 a n)
    (argument : Apart (frame (r 2) + 192) a n) : readLE (resultMemory r m) a n = readLE m a n := by
  apply readWrites
  intro x hx
  have area (off width : Nat) (fits : off + width ≤ 88) :
      DisjointRead (frame (r 2) + BitVec.ofNat 64 (48 + off)) width a n := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact result.storeField off width fits
  have cover : ∀ x ∈ fields r ++ clears 11 ++ clears 11 ++ spills r,
      x.1 = 0 ∧ x.2.1 = 8 ∨ x.1 = 192 ∧ x.2.1 = 8 ∨
        (48 ≤ x.1 ∧ x.1 + x.2.1 ≤ 136) := by
    simp [fields, clears, spills]
  rcases cover x hx with ⟨h, w⟩ | ⟨h, w⟩ | ⟨start, bound⟩
  · simpa [h, w] using link
  · simpa [h, w] using argument
  · simpa only [Nat.add_sub_of_le start] using area (x.1 - 48) x.2.1 (by omega)

private theorem mappedWrites (base : Word) (m : Memory) (xs : Writes)
    (mapped : Text.Mapped entry image m) (safe : DisjointRead base 200 entry image.size)
    (fit : ∀ x ∈ xs, x.1 + x.2.1 ≤ 200) :
    Text.Mapped entry image (applyWrites base m xs) := by
  induction xs with
  | nil => exact mapped
  | cons x xs ih =>
    obtain ⟨off, size, value⟩ := x
    exact (ih (fun y hy => fit y (.tail _ hy))).afterStore size value
      (safe.storeField off size (fit _ (.head _)))

private theorem fitsClears (n : Nat) (bound : n ≤ 11) (x : Nat × Nat × Word) (hx : x ∈ clears n) :
    x.1 + x.2.1 ≤ 200 := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    simp only [clears, List.mem_cons] at hx
    rcases hx with rfl | hx
    · dsimp
      omega
    · exact ih (by omega) hx

private theorem clearSteps (r : Nat → Word) (m : Memory) (base : Word)
    (dest : r 5 = base + 48) (mapped : Text.Mapped entry image m)
    (safe : DisjointRead base 200 entry image.size) (second : Bool) (n : Nat) (bound : n ≤ 11) :
    let start : Nat := if second then 216 else 54
    Reaches ⟨entry + BitVec.ofNat 64 start, r, m⟩
      ⟨entry + BitVec.ofNat 64 (start + 4 * n), r, applyWrites base m (clears n)⟩ := by
  let start : Nat := if second then 216 else 54
  change Reaches ⟨entry + BitVec.ofNat 64 start, r, m⟩ _
  let parcel (beginAt i size : Nat) :=
    (readLE (Text.text entry image) (entry + BitVec.ofNat 64 (beginAt + 4 * i)) size).toNat
  have cert : ∀ (b : Bool) (i : Fin 11), let k := if b then 216 else 54
      parcel k i 2 % 4 = 3 ∧ decode32 (parcel k i 4) = some (.sd 5 0 (BitVec.ofNat 64 (8*i))) :=
    by decide +kernel
  induction n with
  | zero => exact .refl
  | succ i ih =>
    obtain ⟨long, decoded⟩ := cert second ⟨i, by omega⟩
    have limit : start ≤ 216 := by cases second <;> decide
    have sz : image.size = 312 := by decide
    have op := Text.decodedStep (entry := entry) (image := image) (by decide)
      (start + 4*i) 4 (.sd 5 0 (BitVec.ofNat 64 (8*i))) (by omega) (by decide)
      (ite_eq_left long) decoded r _ (mappedWrites base m _ mapped safe (fitsClears i (by omega)))
    apply (ih (by omega)).tail
    have pc : entry + BitVec.ofNat 64 (start + 4*i) + BitVec.ofNat 64 4 =
        entry + BitVec.ofNat 64 (start + 4*(i+1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    have addr : base + 48 + BitVec.ofNat 64 (8*i) = base + BitVec.ofNat 64 (48+8*i) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
      rfl
    simpa (config := { decide := true }) only [execute, reg, State.pc, State.regs, State.mem,
      ↓reduceIte, pc, dest, addr, clears, applyWrites] using op

private def fieldRead (base : Word) (m : Memory) (atByte width : Nat) : Word :=
  readLE m (base + BitVec.ofNat 64 atByte) width

private theorem skipWrite (base : Word) (m : Memory) (xs : Writes) (off n pos width : Nat)
    (v : Word) (apart : ∀ i : Fin width,
      n ≤ (BitVec.ofNat 64 pos + BitVec.ofNat 64 i - BitVec.ofNat 64 off).toNat) :
    fieldRead base (applyWrites base m ((off, n, v) :: xs)) pos width =
      fieldRead base (applyWrites base m xs) pos width :=
  (DisjointRead.atOffsets base apart).read_store _ v

private theorem loadWord (base : Word) (m : Memory) (xs : Writes) (pos : Nat) (v : Word) :
    fieldRead base (applyWrites base m ((pos, 8, v) :: xs)) pos 8 = v :=
  readLE_store64 _ _ _

private theorem readZeros (m : Memory) (a : Word) (n : Nat)
    (zero : ∀ j, j < n → m (a + BitVec.ofNat 64 j) = 0) : readLE m a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [readLE, ih (fun j hj => zero j (by omega)), zero n (by omega)]; simp

private theorem loadZero (base : Word) (m : Memory) (xs : Writes) (off n pos width : Nat)
    (inside : ∀ i : Fin width,
      (BitVec.ofNat 64 pos + BitVec.ofNat 64 i - BitVec.ofNat 64 off).toNat < n) :
    fieldRead base (applyWrites base m ((off, n, 0) :: xs)) pos width = 0 := by
  apply readZeros
  intro j hj
  unfold applyWrites storeLE
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel,
    ite_eq_left (inside ⟨j, hj⟩)]
  simp

private theorem reads_result (r : Nat → Word) (m : Memory) :
    let load := fieldRead (frame (r 2)) (resultMemory r m)
    load 0 8 = r 1 ∧ load 48 8 = r 11 ∧ load 56 8 = r 12 ∧ load 72 2 = 0 ∧
      load 76 4 = 0 ∧ load 88 8 = 0 ∧ load 96 8 = 0 ∧ load 104 8 = 0 ∧ load 112 8 = 0 := by
  dsimp only
  simp (disch := decide) only [resultMemory, fields, clears, spills, List.cons_append,
    List.nil_append, loadWord, loadZero, skipWrite, and_self]

/-- At return the constructor places the initialized tokenizer in Go's aggregate
result registers, restores its caller's stack and link, and preserves g. -/
def Returned (r : Nat → Word) (m : Memory) (s : State) : Prop :=
  s.pc = r 1 ∧ s.regs 1 = r 1 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧
  s.regs 10 = r 11 ∧ s.regs 11 = r 12 ∧ s.regs 12 = r 13 ∧
  s.regs 13 = 0 ∧ s.regs 14 = 0 ∧ s.regs 15 = -1 ∧ s.regs 16 = 0 ∧
  s.regs 17 = 0 ∧ s.regs 8 = 0 ∧ s.regs 9 = 0 ∧ s.regs 18 = 0 ∧ s.regs 19 = 0 ∧
  s.mem = resultMemory r m

/-- From its ABI entry with version register zero and sufficient stack, the linked
constructor returns the original slice and all initialized tokenizer fields. Its
byte cursor is zero, its opcode ordinal is −1, and its opcode, data and error are nil. -/
theorem returns_initialized (r : Nat → Word) (m : Memory) (mapped : Text.Mapped entry image m)
    (version : r 10 = 0) (stack : (readLE m (r 27 + 16) 8).toNat < (r 2 + (-48)).toNat)
    (safe : DisjointRead (frame (r 2)) 200 entry image.size) (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨entry, r, m⟩ (Returned r m) := by
  let base := frame (r 2)
  have spillSafe : Apart base entry image.size := by simpa using safe.storeField 0 8 (by decide)
  have c1 := mapped.afterStore 8 (r 1) spillSafe
  have c2 := c1.afterStore 8 (r 11) (safe.storeField 192 8 (by decide))
  let m1 := applyWrites base m (spills r)
  have cSpill : Text.Mapped entry image m1 := by
    simpa [m1, applyWrites, spills, base] using c2
  symbol_step (entry, image, mapped) 0 4 (.load 6 27 8 16)
  symbol_step (entry, image, mapped) 4 4 (.addi 7 2 (-48))
  symbol_step (entry, image, mapped) 8 4 (.bltu 6 7 32)
  rw [ite_eq_left (decide_eq_true stack)]
  symbol_step (entry, image, mapped) 40 4 (.sd 2 1 (-176))
  symbol_step (entry, image, c1) 44 2 (.addi 2 2 (-176))
  symbol_step (entry, image, c1) 46 2 (.sd 2 1 0)
  change Finishes ⟨_, _, store64 (store64 m base (r 1)) base (r 1)⟩ _
  rw [store64_twice]
  symbol_step (entry, image, c1) 48 2 (.sd 2 11 192)
  symbol_step (entry, image, c2) 50 4 (.addi 5 2 48)
  have spillEq : store64 (store64 m base (r 1)) (base + 192) (r 11) = m1 := by
    simp [m1, applyWrites, spills]
  change Finishes ⟨_, _, store64 (store64 m base (r 1)) (base + 192) (r 11)⟩ _
  rw [spillEq]
  apply Finishes.prepend (clearSteps _ m1 base rfl cSpill safe false 11 (by decide))
  let m2 := applyWrites base m1 (clears 11)
  have c3 := mappedWrites base m1 _ cSpill safe (fitsClears 11 (by decide))
  symbol_step (entry, image, c3) 98 4 (.slli 6 10 48)
  rw [version]
  symbol_step (entry, image, c3) 102 4 (.srli 6 6 48)
  symbol_step (entry, image, c3) 106 4 (.bne 6 0 12)
  symbol_step (entry, image, c3) 110 2 (.addi 6 0 0)
  symbol_step (entry, image, c3) 112 2 (.addi 7 0 0)
  symbol_step (entry, image, c3) 114 4 (.jal 0 102)
  apply Finishes.prepend (clearSteps _ m2 base rfl c3 safe true 11 (by decide))
  have c4 := mappedWrites base m2 _ c3 safe (fitsClears 11 (by decide))
  symbol_step (entry, image, c4) 260 4 (.sh 2 10 72)
  rw [version]
  have c5 := c4.afterStore 2 0 (safe.storeField 72 2 (by decide))
  symbol_step (entry, image, c5) 264 2 (.sd 2 11 48)
  have c6 := c5.afterStore 8 (r 11) (safe.storeField 48 8 (by decide))
  symbol_step (entry, image, c6) 266 2 (.sd 2 12 56)
  have c7 := c6.afterStore 8 (r 12) (safe.storeField 56 8 (by decide))
  symbol_step (entry, image, c7) 268 2 (.sd 2 13 64)
  have c8 := c7.afterStore 8 (r 13) (safe.storeField 64 8 (by decide))
  symbol_step (entry, image, c8) 270 2 (.sd 2 6 120)
  have c9 := c8.afterStore 8 0 (safe.storeField 120 8 (by decide))
  symbol_step (entry, image, c9) 272 2 (.sd 2 7 128)
  have c10 := c9.afterStore 8 0 (safe.storeField 128 8 (by decide))
  symbol_step (entry, image, c10) 274 2 (.addi 15 0 (-1))
  symbol_step (entry, image, c10) 276 2 (.sw 2 15 80)
  change Finishes ⟨entry + 278, _, resultMemory r m⟩ _
  have code : Text.Mapped entry image (resultMemory r m) :=
    c10.afterStore 4 (-1) (safe.storeField 80 4 (by decide))
  obtain ⟨link, ptr, len, ver, cur, op, data, count, cap⟩ := reads_result r m
  unfold fieldRead frame at link ptr len ver cur op data count cap
  symbol_step (entry, image, code) 278 2 (.load 10 2 8 48)
  rw [show readLE _ (r 2 + (-176) + 48) 8 = r 11 from ptr]
  symbol_step (entry, image, code) 280 2 (.load 11 2 8 56)
  rw [show readLE _ (r 2 + (-176) + 56) 8 = r 12 from len]
  symbol_step (entry, image, code) 282 4 (.load 5 2 2 72)
  rw [show readLE _ (r 2 + (-176) + 72) 2 = 0 from ver]
  symbol_step (entry, image, code) 286 2 (.lw 14 2 76)
  rw [show readLE _ (r 2 + (-176) + 76) 4 = 0 from cur]
  symbol_step (entry, image, code) 288 2 (.load 16 2 8 88)
  rw [show readLE _ (r 2 + (-176) + 88) 8 = 0 from op]
  symbol_step (entry, image, code) 290 2 (.load 17 2 8 96)
  rw [show readLE _ (r 2 + (-176) + 96) 8 = 0 from data]
  symbol_step (entry, image, code) 292 2 (.load 8 2 8 104)
  rw [show readLE _ (r 2 + (-176) + 104) 8 = 0 from count]
  symbol_step (entry, image, code) 294 2 (.load 9 2 8 112)
  rw [show readLE _ (r 2 + (-176) + 112) 8 = 0 from cap]
  symbol_step (entry, image, code) 296 2 (.add 12 0 13)
  symbol_step (entry, image, code) 298 2 (.add 13 0 5)
  symbol_step (entry, image, code) 300 2 (.add 18 0 6)
  symbol_step (entry, image, code) 302 2 (.add 19 0 7)
  symbol_step (entry, image, code) 304 2 (.load 1 2 8 0)
  have saved : readLE (resultMemory r m) (r 2 + (-176)) 8 = r 1 := by simpa using link
  rw [saved]
  symbol_step (entry, image, code) 306 2 (.addi 2 2 176)
  rw [show r 2 + (-176) + 176 = r 2 by rw [BitVec.add_assoc]; exact BitVec.add_zero _]
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    308 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ code)
    ((Text.readText (by decide) code 308 4 (by decide)).trans (by decide))
  simpa [Returned, execute, reg, put_apply, aligned]

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.Constructor
