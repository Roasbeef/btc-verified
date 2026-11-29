import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Impl.Btcd.RiscV.SuccessAssignThunkImage
import BtcVerified.Impl.Btcd.RiscV.SuccessMapInitImage
import BtcVerified.Impl.Btcd.RiscV.SuccessMapKeysImage
import BtcVerified.Impl.Btcd.RiscV.SuccessMapTargets
import BtcVerified.Impl.Btcd.RiscV.TokenizerOneByte

/-!
  # The linked success-opcode map initializer

  Go allocates a map and calls runtime.mapassign once per byte of its
  file-backed key literal. At the assignment return PC, an LB into x0 reads
  the returned value address and discards the byte. The initializer reloads
  the loop index and map pointer from its own frame.

  Checked claims:
  * Every index from zero through 86 reaches runtime.mapassign with the
    linked map type and the mapped key byte at that index.
  * From the assignment return PC, indices 0 through 85 branch to the next iteration.
    Index 86 enters the publication block.
  * With Go's write barrier disabled, publication stores the map pointer in
    the package variable, restores the stack and link, and retires RET.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapInit

set_option maxRecDepth 8192

private theorem throughThunk (r : Nat → Word) (m : Memory)
    (thunk : Text.Mapped AssignThunk.entry AssignThunk.image m) :
    Reaches ⟨AssignThunk.entry, r, m⟩
      ⟨assignEntry, put r 31 (AssignThunk.entry + (-2297856)), m⟩ := by
  suffices h : Arrives ⟨AssignThunk.entry, r, m⟩
      (· = ⟨assignEntry, put r 31 (AssignThunk.entry + (-2297856)), m⟩) by
    obtain ⟨_, path, rfl⟩ := h
    exact path
  symbol_step (AssignThunk.entry, AssignThunk.image, thunk) 0 4 (.auipc 31 (-2297856))
  symbol_step (AssignThunk.entry, AssignThunk.image, thunk) 4 4 (.jalr 0 31 0x4c8)
  exact ⟨_, .refl, rfl⟩

private theorem assignCall (r : Nat → Word) (m : Memory)
    (code : Text.Mapped entry image m) (bridge : Text.Mapped AssignThunk.entry AssignThunk.image m)
    (codeSafe : Apart (r 2 + 32) entry image.size)
    (bridgeSafe : Apart (r 2 + 32) AssignThunk.entry AssignThunk.image.size) :
    Arrives ⟨entry + 50, r, m⟩ (fun s => s.pc = assignEntry ∧ s.regs 1 = entry + 78 ∧
      s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧ s.regs 10 = mapType ∧ s.regs 11 = r 10 ∧
      s.regs 12 = MapKeys.entry + r 5 ∧ s.mem = store64 m (r 2 + 32) (r 5)) := by
  have written := code.afterStore 8 (r 5) codeSafe
  have thunk := bridge.afterStore 8 (r 5) bridgeSafe
  symbol_step (entry, image, code) 50 2 (.sd 2 5 32)
  symbol_step (entry, image, written) 52 4 (.auipc 6 0x3ae000)
  symbol_step (entry, image, written) 56 4 (.addi 6 6 0x4ec)
  symbol_step (entry, image, written) 60 4 (.add 12 6 5)
  symbol_step (entry, image, written) 64 2 (.add 11 0 10)
  symbol_step (entry, image, written) 66 4 (.auipc 10 0x207000)
  symbol_step (entry, image, written) 70 4 (.addi 10 10 0x14e)
  symbol_step (entry, image, written) 74 4 (.jal 1 (-476818))
  exact ⟨_, throughThunk _ _ thunk, rfl, rfl, rfl, rfl, rfl, BitVec.zero_add _, rfl, rfl⟩

/-- After the allocator returns, the initializer saves the returned map and
enters its first assignment iteration with index zero and loop bound 87. -/
theorem starts_at_zero (r : Nat → Word) (m : Memory) (code : Text.Mapped entry image m)
    (safe : Apart (r 2 + 40) entry image.size) :
    Arrives ⟨entry + 42, r, m⟩ (fun s => s.pc = entry + 50 ∧ s.regs 5 = 0 ∧
      s.regs 6 = 87 ∧ s.regs 10 = r 10 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧
      s.mem = store64 m (r 2 + 40) (r 10) ∧ readLE s.mem (r 2 + 40) 8 = r 10) := by
  have written := code.afterStore 8 (r 10) safe
  symbol_step (entry, image, code) 42 2 (.sd 2 10 40)
  symbol_step (entry, image, written) 44 2 (.addi 5 0 0)
  symbol_step (entry, image, written) 46 4 (.jal 0 42)
  symbol_step (entry, image, written) 88 4 (.addi 6 0 87)
  symbol_step (entry, image, written) 92 4 (.blt 5 6 (-42))
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, readLE_store64 ..⟩

/-- An iteration passes the live map and the linked key byte at its index to
runtime.mapassign. Its single memory write saves the index at sp + 32, and
the assignment link points to the instruction after the initializer's call. -/
theorem calls_assign (r : Nat → Word) (m : Memory) (i : Fin 87)
    (index : r 5 = BitVec.ofNat 64 i.val) (code : Text.Mapped entry image m)
    (bridge : Text.Mapped AssignThunk.entry AssignThunk.image m)
    (keys : Text.Mapped MapKeys.entry MapKeys.bytes m)
    (codeSafe : Apart (r 2 + 32) entry image.size)
    (bridgeSafe : Apart (r 2 + 32) AssignThunk.entry AssignThunk.image.size)
    (keysSafe : Apart (r 2 + 32) MapKeys.entry MapKeys.bytes.size) :
    let idx := BitVec.ofNat 64 i.val
    Arrives ⟨entry + 50, r, m⟩ (fun s => s.pc = assignEntry ∧ s.regs 1 = entry + 78 ∧
      s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧ s.regs 10 = mapType ∧ s.regs 11 = r 10 ∧
      s.regs 12 = MapKeys.entry + idx ∧ s.mem (s.regs 12) = MapKeys.bytes[i.val]! ∧
      s.mem = store64 m (r 2 + 32) idx) := by
  obtain ⟨s, path, pc, ra, sp, g, typ, table, key, mem⟩ :=
    assignCall r m code bridge codeSafe bridgeSafe
  rw [index] at key mem
  have saved := keys.afterStore 8 (BitVec.ofNat 64 i.val) keysSafe
  exact ⟨s, path, pc, ra, sp, g, typ, table, key, by rw [mem, key]; exact saved i.val i.isLt, mem⟩

/-- From runtime.mapassign's return point, the initializer loads the saved map
pointer and increments its saved index. It jumps to the next iteration unless
the completed index is 86, in which case it falls through to publication. -/
theorem advances_after_assign (r : Nat → Word) (m : Memory) (i : Fin 87) (table : Word)
    (code : Text.Mapped entry image m) (index : readLE m (r 2 + 32) 8 = BitVec.ofNat 64 i.val)
    (savedMap : readLE m (r 2 + 40) 8 = table) :
    Arrives ⟨entry + 78, r, m⟩ (fun s =>
      s.pc = (if i.val = 86 then entry + 96 else entry + 50) ∧
      s.regs 5 = BitVec.ofNat 64 (i.val + 1) ∧ s.regs 6 = 87 ∧ s.regs 10 = table ∧
      s.mem = m ∧ ∀ j, j ≠ 5 → j ≠ 6 → j ≠ 10 → s.regs j = r j) := by
  symbol_step (entry, image, code) 78 4 (.lb 0 10 0)
  symbol_step (entry, image, code) 82 2 (.load 5 2 8 32)
  rw [index]
  symbol_step (entry, image, code) 84 2 (.addi 5 5 1)
  symbol_step (entry, image, code) 86 2 (.load 10 2 8 40)
  rw [savedMap]
  symbol_step (entry, image, code) 88 4 (.addi 6 0 87)
  symbol_step (entry, image, code) 92 4 (.blt 5 6 (-42))
  refine ⟨_, .refl, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · have branch : ∀ j : Fin 87,
        (if (BitVec.ofNat 64 j.val + 1).toInt < (87 : Word).toInt then entry + 92 + (-42)
          else entry + 92 + 4) = (if j.val = 86 then entry + 96 else entry + 50) := by decide
    simpa only [decide_eq_true_eq] using! branch i
  · rw [BitVec.ofNat_add]
    rfl
  · intro j h5 h6 h10
    simp [put_apply, h5, h6, h10]

/-- If the write barrier is off, the publication block stores the map pointer
in the linked package variable, restores the caller's stack and return address,
and performs no other memory write. -/
theorem publishes_without_barrier (r : Nat → Word) (m : Memory) (ra : Word)
    (code : Text.Mapped entry image m) (off : readLE m Tokenizer.barrierFlag 4 = 0)
    (link : readLE m (r 2) 8 = ra) (aligned : ra &&& ~~~1 = ra)
    (codeSafe : Apart mapSlot entry image.size) (linkSafe : Apart mapSlot (r 2) 8) :
    Finishes ⟨entry + 96, r, m⟩ (fun s => s.pc = ra ∧ s.regs 1 = ra ∧
      s.regs 2 = r 2 + 48 ∧ s.regs 27 = r 27 ∧ s.mem = store64 m mapSlot (r 10) ∧
      readLE s.mem mapSlot 8 = r 10) := by
  have written := code.afterStore 8 (r 10) codeSafe
  symbol_step (entry, image, code) 96 4 (.auipc 5 0x85a000)
  symbol_step (entry, image, code) 100 4 (.load 5 5 4 (-0x4e0))
  rw [show entry + 96#64 + 0x85a000 + (-0x4e0) = Tokenizer.barrierFlag by decide, off]
  symbol_step (entry, image, code) 104 4 (.beq 5 0 24)
  symbol_step (entry, image, code) 128 4 (.auipc 31 0x835000)
  symbol_step (entry, image, code) 132 4 (.sd 31 10 (-0x280))
  change Finishes ⟨entry + 136, _, store64 m mapSlot (r 10)⟩ _
  symbol_step (entry, image, written) 136 2 (.load 1 2 8 0)
  rw [linkSafe.read_store m (r 10), link]
  symbol_step (entry, image, written) 138 2 (.addi 2 2 48)
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    140 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ written)
    ((Text.readText (by decide) written 140 4 (by decide)).trans (by decide))
  exact ⟨by simpa [execute, reg, put_apply] using aligned, rfl, rfl, rfl, rfl, readLE_store64 ..⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapInit
