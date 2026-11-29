import BtcVerified.Impl.Btcd.RiscV.SuccessScan
import BtcVerified.Impl.Btcd.RiscV.SuccessMapThunkImage
import BtcVerified.Impl.Btcd.RiscV.SuccessMapTargets

/-!
  # From the current Script token to Go's map lookup

  When Next returns true, the scanner reads the opcode byte from the current
  tokenizer record and passes a copy of the byte on its stack to runtime.mapaccess2.
  The map pointer comes from the live txscript package variable.

  Checked claims:
  * The linked scanner and trampoline reach the runtime lookup with the key
    readable in its one-byte slot, the map pointer, the linked type address,
    and the return PC of the scanner's membership test.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan

set_option maxRecDepth 8192

private theorem throughThunk (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped MapThunk.entry MapThunk.image m) :
    Reaches ⟨MapThunk.entry, r, m⟩
      ⟨mapEntry, put r 31 (MapThunk.entry + (-2519040)), m⟩ := by
  suffices h : Arrives ⟨MapThunk.entry, r, m⟩
      (· = ⟨mapEntry, put r 31 (MapThunk.entry + (-2519040)), m⟩) by
    obtain ⟨_, path, rfl⟩ := h
    exact path
  symbol_step (MapThunk.entry, MapThunk.image, mapped) 0 4 (.auipc 31 (-2519040))
  symbol_step (MapThunk.entry, MapThunk.image, mapped) 4 4 (.jalr 0 31 (-1624))
  exact ⟨_, .refl, rfl⟩

private theorem callLookup (r : Nat → Word) (m : Memory)
    (code : Text.Mapped entry image m) (bridge : Text.Mapped MapThunk.entry MapThunk.image m) :
    Arrives ⟨entry + 202, r, m⟩ (fun s =>
      s.pc = mapEntry ∧ s.regs 1 = entry + 226 ∧ s.regs 2 = r 2 ∧ s.regs 10 = 0x4c9920 ∧
      s.regs 11 = readLE m mapSlot 8 ∧ s.regs 12 = r 2 + 47 ∧ s.mem = m ∧ s.regs 27 = r 27) := by
  symbol_step (entry, image, code) 202 4 (.auipc 11 0x829000)
  symbol_step (entry, image, code) 206 4 (.load 11 11 8 94)
  symbol_step (entry, image, code) 210 4 (.auipc 10 0x1fb000)
  symbol_step (entry, image, code) 214 4 (.addi 10 10 998)
  symbol_step (entry, image, code) 218 4 (.addi 12 2 47)
  symbol_step (entry, image, code) 222 4 (.jal 1 (-301918))
  exact ⟨_, throughThunk _ _ bridge, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After a successful Next, the scanner calls the linked map lookup with the
current record's first byte as the key, the live map pointer and its type address.
Its only write saves that byte at sp + 47 and the goroutine pointer is preserved. -/
theorem calls_map_with_opcode_preserves_g (r : Nat → Word) (m : Memory) (record : Word)
    (mapped : Text.Mapped entry image m) (thunk : Text.Mapped MapThunk.entry MapThunk.image m)
    (advanced : r 10 &&& 255 ≠ 0) (current : readLE m (r 2 + 88) 8 = record)
    (safeText : DisjointRead (r 2 + 47) 1 entry image.size)
    (safeThunk : DisjointRead (r 2 + 47) 1 MapThunk.entry MapThunk.image.size)
    (safeMap : DisjointRead (r 2 + 47) 1 mapSlot 8) :
    let key := r 2 + 47
    let op := m record
    Arrives ⟨entry + 184, r, m⟩ (fun s =>
      s.pc = mapEntry ∧ s.regs 1 = entry + 226 ∧ s.regs 2 = r 2 ∧
      s.regs 10 = 0x4c9920 ∧ s.regs 11 = readLE m mapSlot 8 ∧ s.regs 12 = key ∧
      s.mem = storeLE 1 m key (op.zeroExtend 64) ∧ s.mem key = op ∧ s.regs 27 = r 27) := by
  have code := mapped.afterStore 1 ((m record).zeroExtend 64) safeText
  have bridge := thunk.afterStore 1 ((m record).zeroExtend 64) safeThunk
  symbol_step (entry, image, mapped) 184 4 (.andi 5 10 255)
  symbol_step (entry, image, mapped) 188 4 (.beq 5 0 56)
  rw [ite_eq_right (fun h => advanced (eq_of_beq h))]
  symbol_step (entry, image, mapped) 192 2 (.load 5 2 8 88)
  rw [current]
  symbol_step (entry, image, mapped) 194 4 (.load 5 5 1 0)
  rw [readByte]
  symbol_step (entry, image, mapped) 198 4 (.sb 2 5 47)
  obtain ⟨s, path, pc, link, sp, typ, table, key, mem, g⟩ := callLookup _ _ code bridge
  refine ⟨s, path, pc, link, sp, typ, table.trans (safeMap.read_store _ _), key, mem, ?_, g⟩
  rw [mem]
  simp [storeLE]

/-- After a successful Next, the scanner calls the linked map lookup with the
current record's first byte as the key, the live map pointer and its type address.
Its only write saves that byte at sp + 47. -/
theorem calls_map_with_opcode (r : Nat → Word) (m : Memory) (record : Word)
    (mapped : Text.Mapped entry image m) (thunk : Text.Mapped MapThunk.entry MapThunk.image m)
    (advanced : r 10 &&& 255 ≠ 0) (current : readLE m (r 2 + 88) 8 = record)
    (safeText : DisjointRead (r 2 + 47) 1 entry image.size)
    (safeThunk : DisjointRead (r 2 + 47) 1 MapThunk.entry MapThunk.image.size)
    (safeMap : DisjointRead (r 2 + 47) 1 mapSlot 8) :
    let key := r 2 + 47
    let op := m record
    Arrives ⟨entry + 184, r, m⟩ (fun s =>
      s.pc = mapEntry ∧ s.regs 1 = entry + 226 ∧ s.regs 2 = r 2 ∧
      s.regs 10 = 0x4c9920 ∧ s.regs 11 = readLE m mapSlot 8 ∧ s.regs 12 = key ∧
      s.mem = storeLE 1 m key (op.zeroExtend 64) ∧ s.mem key = op) := by
  obtain ⟨s, path, pc, link, stack, typ, table, key, mem, byte, _⟩ :=
    calls_map_with_opcode_preserves_g r m record mapped thunk advanced current safeText safeThunk
      safeMap
  exact ⟨s, path, pc, link, stack, typ, table, key, mem, byte⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan
