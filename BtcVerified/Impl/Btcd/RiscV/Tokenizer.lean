import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Impl.Btcd.RiscV.TokenizerImage

/-!
  # Entry and stopping paths of the linked btcd tokenizer

  The Go method receives its receiver in x10 and its goroutine in x27.
  On the path with sufficient stack, its two return-address stores target
  the same stack word. Existing errors and exhaustion return before the
  opcode counter or any other tokenizer field changes.

  Checked claims:
  * For a represented cursor and length, the stopping predicate means a prior
    error or an empty remaining suffix. A healthy nonempty suffix reaches the
    linked opcode-reading block before the tokenizer has been changed.
  * Before table lookup, the live path increments the 32-bit opcode ordinal
    once, including its initial transition from all ones to zero.
  * On the sufficient-stack path, a prior error or an exhausted signed
    cursor leads to a finite false return, restoring the caller's stack
    pointer and return address and changing memory only at the frame spill.
-/

namespace BtcVerified.Impl.Btcd.RiscV.Tokenizer

set_option maxRecDepth 8192

/-- Address at which the 168-byte frame stores the caller's return PC. -/
def frame (sp : Word) : Word := sp + (-168)

/-- Go's signed 32-bit view of a word, as used for the tokenizer's cursor and length. -/
def signed32 (v : Word) : Int := (v.truncate 32).toInt

/-- The error interface is non-nil or the signed cursor has reached the signed slice length. -/
def Stopped (m : Memory) (tok : Word) : Prop :=
  readLE m (tok + 72) 8 ≠ 0 ∨
  signed32 (readLE m (tok + 8) 8) ≤ signed32 (readLE m (tok + 28) 4)

/-- If the signed Go fields represent the list length and cursor, the machine stops
exactly when the error interface is non-nil or the script suffix is empty. -/
theorem stopped_iff_error_or_empty (m : Memory) (tok : Word) (bytes : List UInt8) (pos : Nat)
    (length : signed32 (readLE m (tok + 8) 8) = (bytes.length : Int))
    (cursor : signed32 (readLE m (tok + 28) 4) = (pos : Int)) :
    Stopped m tok ↔ readLE m (tok + 72) 8 ≠ 0 ∨ bytes.drop pos = [] := by
  simp only [Stopped, length, cursor, List.drop_eq_nil_iff, Int.ofNat_le]

/-- The observable result of a stopped call, including the only permitted memory change. -/
def ReturnedFalse (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 10 = 0 ∧ t.mem = store64 m (frame (r 2)) (r 1) ∧
  ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 10 → t.regs i = r i

/-- The selected block starts at its linked offset. The tokenizer receiver and every
register outside the stack pointer adjustment and three scratch registers survive.
Memory contains precisely the saved return address. -/
def AtBlock (r : Nat → Word) (m : Memory) (off : Nat) (s : State) : Prop :=
  s.pc = entry + BitVec.ofNat 64 off ∧ s.mem = store64 m (frame (r 2)) (r 1) ∧
  s.regs 2 = frame (r 2) ∧ ∀ i, i ≠ 2 → i ≠ 5 → i ≠ 6 → i ≠ 7 → s.regs i = r i

private theorem restoreSP (sp : Word) : frame sp + 168 = sp := by
  unfold frame
  rw [BitVec.add_assoc]
  exact BitVec.add_zero sp

/-- Retire one checked instruction from the linked tokenizer image. -/
scoped macro "token_step" off:num n:num op:term : tactic =>
  `(tactic| symbol_step (entry, image, (by assumption)) $off $n $op)

private theorem returnFalse (r cur : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image (store64 m (frame (r 2)) (r 1)))
    (sp : cur 2 = frame (r 2)) (ra : r 1 &&& ~~~1 = r 1)
    (kept : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 10 →
      cur i = r i) :
    Finishes ⟨entry + 56, cur, store64 m (frame (r 2)) (r 1)⟩ (ReturnedFalse r m) := by
  token_step 56 2 (.addi 10 0 0)
  token_step 58 2 (.load 1 2 8 0)
  rw [sp, readLE_store64]
  token_step 60 4 (.addi 2 2 168)
  rw [sp, restoreSP]
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    64 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ mapped)
    ((Text.readText (by decide) mapped 64 4 (by decide)).trans (by decide))
  unfold ReturnedFalse
  refine ⟨?_, rfl, rfl, ?_⟩
  · simpa [execute, reg, put_apply] using ra
  · intro i h5 h6 h7 h10
    by_cases h1 : i = 1
    · subst i
      rfl
    by_cases h2 : i = 2
    · subst i
      rfl
    simpa [execute, put, h1, h2, h10] using kept i h1 h2 h5 h6 h7 h10

/-- From the actual function entry, the tokenizer reaches its stopping block on a
prior error or exhaustion. It reaches the opcode block when the error word is zero
and the signed cursor is below the signed length. Both paths preserve the receiver. -/
theorem reaches_stopping_or_opcode (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2 + (-40)).toNat)
    (code : Apart (frame (r 2)) entry image.size)
    (object : Apart (frame (r 2)) (r 10) 88) :
    Arrives ⟨entry, r, m⟩ (fun s =>
      (Stopped m (r 10) ∧ AtBlock r m 56 s) ∨ (¬Stopped m (r 10) ∧ AtBlock r m 68 s)) := by
  have saved := mapped.afterStore 8 (r 1) code
  have err := read_after_spill m (r 2 + (-168)) (r 10 + 72) (r 1) 8 (object.field 72 8 (by decide))
  have cursor := read_after_spill m (r 2 + (-168)) (r 10 + 28) (r 1) 4
    (object.field 28 4 (by decide))
  have len := read_after_spill m (r 2 + (-168)) (r 10 + 8) (r 1) 8 (object.field 8 8 (by decide))
  token_step 0 4 (.load 6 27 8 16)
  token_step 4 4 (.addi 7 2 (-40))
  token_step 8 4 (.bltu 6 7 16)
  rw [ite_eq_left (decide_eq_true stack)]
  token_step 24 4 (.sd 2 1 (-168))
  token_step 28 4 (.addi 2 2 (-168))
  token_step 32 2 (.sd 2 1 0)
  rw [store64_twice]
  token_step 34 4 (.load 5 10 8 72)
  rw [err]
  token_step 38 4 (.bne 5 0 18)
  by_cases nonnil : readLE m (r 10 + 72) 8 ≠ 0
  · rw [ite_eq_left (bne_iff_ne.mpr nonnil)]
    refine ⟨_, .refl, Or.inl ⟨Or.inl nonnil, rfl, rfl, rfl, ?_⟩⟩
    intro i h2 h5 h6 h7
    simp [put_apply, h2, h5, h6, h7]
  · rw [ite_eq_right (fun h => nonnil (bne_iff_ne.mp h))]
    token_step 42 4 (.lw 5 10 28)
    rw [cursor]
    token_step 46 4 (.load 6 10 8 8)
    rw [len]
    token_step 50 2 (.addiw 6 6 0)
    token_step 52 4 (.blt 5 6 16)
    simp only [decide_eq_true_eq, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
    by_cases more : signed32 (readLE m (r 10 + 28) 4) < signed32 (readLE m (r 10 + 8) 8)
    · unfold signed32 at more
      rw [ite_eq_left more]
      have live : ¬Stopped m (r 10) := fun stopped =>
        (Int.not_le.mpr more) (stopped.resolve_left nonnil)
      refine ⟨_, .refl, Or.inr ⟨live, rfl, rfl, rfl, ?_⟩⟩
      intro i h2 h5 h6 h7
      simp [put_apply, h2, h5, h6, h7]
    · unfold signed32 at more
      rw [ite_eq_right more]
      refine ⟨_, .refl, Or.inl ⟨Or.inr (Int.le_of_not_gt more), rfl, rfl, rfl, ?_⟩⟩
      intro i h2 h5 h6 h7
      simp [put_apply, h2, h5, h6, h7]

/-- A tokenizer with a recorded error or an exhausted cursor returns false after
a finite machine execution on the sufficient-stack path. The call restores the
return address and stack pointer and changes memory only at its return-address slot. -/
theorem returns_false_of_stopped (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2 + (-40)).toNat)
    (code : Apart (frame (r 2)) entry image.size)
    (object : Apart (frame (r 2)) (r 10) 88)
    (ra : r 1 &&& ~~~1 = r 1) (done : Stopped m (r 10)) :
    Finishes ⟨entry, r, m⟩ (ReturnedFalse r m) := by
  obtain ⟨⟨pc, regs, mem⟩, path, selected⟩ :=
    reaches_stopping_or_opcode r m mapped stack code object
  rcases selected with ⟨_, h⟩ | ⟨active, _⟩
  · obtain ⟨rfl, rfl, sp, kept⟩ := h
    have saved := mapped.afterStore 8 (r 1) code
    obtain ⟨before, after, tail, ret⟩ := returnFalse r regs m saved sp ra
      (fun i _ h2 h5 h6 h7 _ => kept i h2 h5 h6 h7)
    exact ⟨before, after, path.trans tail, ret⟩
  · exact (active done).elim

private theorem successor_low (v : BitVec 32) :
    ((v.signExtend 64 + 1).truncate 32) = v + 1 := by
  rw [BitVec.truncate, BitVec.setWidth_add _ _ (by decide)]
  have same : (v.signExtend 64).setWidth 32 = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
      (by omega : i < 64), decide_true, Bool.true_and, ite_true]
  rw [same]
  rfl

/-- Before the opcode table lookup, a live token attempt increments the represented
32-bit ordinal once. Its exact memory writes are the frame spill and the ordinal.
The byte cursor and all other tokenizer fields still contain their entry bytes. -/
theorem advances_ordinal_before_lookup (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2 + (-40)).toNat)
    (code : Apart (frame (r 2)) entry image.size)
    (object : Apart (frame (r 2)) (r 10) 88) (live : ¬Stopped m (r 10)) :
    let prev := (readLE m (r 10 + 32) 4).truncate 32
    Arrives ⟨entry, r, m⟩ (fun s =>
      s.pc = entry + 78 ∧
      s.mem = storeLE 4 (store64 m (frame (r 2)) (r 1)) (r 10 + 32) (prev.signExtend 64 + 1) ∧
      (readLE s.mem (r 10 + 32) 4).truncate 32 = prev + 1 ∧
      s.regs 2 = frame (r 2) ∧
      ∀ i, i ≠ 2 → i ≠ 5 → i ≠ 6 → i ≠ 7 → s.regs i = r i) := by
  dsimp only
  obtain ⟨⟨pc, regs, mem⟩, firstSteps, selected⟩ :=
    reaches_stopping_or_opcode r m mapped stack code object
  rcases selected with ⟨stopped, _⟩ | ⟨_, current⟩
  · exact (live stopped).elim
  obtain ⟨rfl, rfl, sp, kept⟩ := current
  have saved := mapped.afterStore 8 (r 1) code
  have tok : regs 10 = r 10 := kept 10 (by decide) (by decide) (by decide) (by decide)
  have ord := read_after_spill m (frame (r 2)) (r 10 + 32) (r 1) 4
    (object.field 32 4 (by decide))
  apply Arrives.prepend firstSteps
  token_step 68 4 (.lw 5 10 32)
  rw [tok, ord]
  token_step 72 2 (.addi 5 5 1)
  token_step 74 4 (.sw 10 5 32)
  rw [tok]
  refine ⟨_, .refl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [readLE_store32, successor_low]
  · exact sp
  · intro i h2 h5 h6 h7
    simpa [put_apply, h5] using kept i h2 h5 h6 h7

end BtcVerified.Impl.Btcd.RiscV.Tokenizer
