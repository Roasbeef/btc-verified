import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Impl.Btcd.RiscV.SuccessByteHash
import BtcVerified.Impl.Btcd.RiscV.SuccessHash8Image
import BtcVerified.Impl.Btcd.RiscV.SuccessHashThunkImage

/-!
  # The linked one-byte Go map hasher

  The map type's hasher calls runtime.memhash8 with a pointer to the opcode
  byte in x10 and the map seed in x11. On sufficient stack, the wrapper sets
  the length to one and calls runtime.memhash, which jumps to memhashFallback.

  Checked claims:
  * The wrapper retires its own RET with the specified hash in x10, using the
    entry byte, seed and two live runtime key words.
  * The stack pointer, goroutine and caller's link survive. The only write
    saves the return address at the base of the 32-byte wrapper frame.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.Hash8

set_option maxRecDepth 8192

/-- Base of the 32-byte frame used by runtime.memhash8. -/
def frame (sp : Word) : Word := sp + (-32)

private def fallbackRegs (r : Nat → Word) (m : Memory) : Nat → Word :=
  put (put (put (put r 6 (readLE m (r 27 + 16) 8)) 2 (frame (r 2))) 12 1) 1 (entry + 38)

private theorem reaches_fallback (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (thunk : Text.Mapped HashThunk.entry HashThunk.image m)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (textSafe : Apart (frame (r 2)) entry image.size)
    (thunkSafe : Apart (frame (r 2)) HashThunk.entry HashThunk.image.size) :
    Reaches ⟨entry, r, m⟩
      ⟨ByteHash.entry, fallbackRegs r m, store64 m (frame (r 2)) (r 1)⟩ := by
  let spilled := store64 m (frame (r 2)) (r 1)
  have code := mapped.afterStore 8 (r 1) textSafe
  have abi := thunk.afterStore 8 (r 1) thunkSafe
  suffices h : Arrives ⟨entry, r, m⟩ (fun s => s = ⟨ByteHash.entry, fallbackRegs r m, spilled⟩) by
    obtain ⟨_, path, rfl⟩ := h
    exact path
  symbol_step (entry, image, mapped) 0 4 (.load 6 27 8 16)
  symbol_step (entry, image, mapped) 4 4 (.bltu 6 2 20)
  rw [ite_eq_left (decide_eq_true room)]
  symbol_step (entry, image, mapped) 24 4 (.sd 2 1 (-32))
  symbol_step (entry, image, code) 28 2 (.addi 2 2 (-32))
  symbol_step (entry, image, code) 30 2 (.sd 2 1 0)
  change Arrives ⟨_, _, store64 spilled (frame (r 2)) (r 1)⟩ _
  rw [show store64 spilled (frame (r 2)) (r 1) = spilled from store64_twice ..]
  symbol_step (entry, image, code) 32 2 (.addi 12 0 1)
  symbol_step (entry, image, code) 34 4 (.jal 1 0x5f08e)
  change Arrives ⟨HashThunk.entry, _, spilled⟩ _
  symbol_step (HashThunk.entry, HashThunk.image, abi) 0 4 (.jal 0 (-0x5b108))
  refine ⟨_, .refl, ?_⟩
  apply congrArg (fun regs => (⟨ByteHash.entry, regs, spilled⟩ : State))
  funext i
  simp (config := { contextual := true }) [put, fallbackRegs, frame, entry]

/-- The linked wrapper, thunk and fallback hash one byte with the map seed
and the two live key words in entry memory. The wrapper returns the hash to
its aligned caller, restoring the stack, link and goroutine. Its only memory
effect is the saved return address at the base of its frame. -/
theorem returns_hash (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (thunk : Text.Mapped HashThunk.entry HashThunk.image m)
    (fallback : Text.Mapped ByteHash.entry ByteHash.image m)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (textSafe : Apart (frame (r 2)) entry image.size)
    (thunkSafe : Apart (frame (r 2)) HashThunk.entry HashThunk.image.size)
    (fallbackSafe : Apart (frame (r 2)) ByteHash.entry ByteHash.image.size)
    (byteSafe : Apart (frame (r 2)) (r 10) 1)
    (keySafe : Apart (frame (r 2)) hashKey 16)
    (constantSafe : Apart (frame (r 2)) hashConstantAddr 8)
    (constant : readLE m hashConstantAddr 8 = hashConstant) (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨entry, r, m⟩ (fun s => s.pc = r 1 ∧ s.regs 1 = r 1 ∧ s.regs 2 = r 2 ∧
      s.regs 27 = r 27 ∧ s.regs 10 = ByteHash.hash (m (r 10)) (r 11)
        (readLE m hashKey 8) (readLE m (hashKey + 8) 8) ∧
      s.mem = store64 m (frame (r 2)) (r 1) ∧ readLE s.mem (frame (r 2)) 8 = r 1) := by
  let spilled := store64 m (frame (r 2)) (r 1)
  have code := mapped.afterStore 8 (r 1) textSafe
  have body := fallback.afterStore 8 (r 1) fallbackSafe
  have fixed := (constantSafe.read_store m (r 1)).trans constant
  have byte := byteSafe.read_store m (r 1)
  rw [readByte, readByte] at byte
  have byteEq : spilled (r 10) = m (r 10) := by simpa using congrArg (BitVec.truncate 8) byte
  have key0 : readLE spilled hashKey 8 = readLE m hashKey 8 :=
    DisjointRead.read_store (fun i hi => keySafe i (by omega)) _ _
  have key1 := (keySafe.field 8 8 (by decide)).read_store m (r 1)
  apply Finishes.prepend (reaches_fallback r m mapped thunk room textSafe thunkSafe)
  let args := fallbackRegs r m
  have linkAligned : args 1 &&& ~~~1 = args 1 := by
    change (entry + 38) &&& ~~~1 = entry + 38
    decide
  obtain ⟨_, ⟨pc, regs, mem⟩, path, _, stepRet, hpc, _, stack, g, hash, hm⟩ :=
    ByteHash.returns_byte_hash args spilled body rfl fixed linkAligned
  change pc = entry + 38 at hpc
  change regs 2 = frame (r 2) at stack
  change regs 27 = r 27 at g
  change regs 10 = ByteHash.hash (spilled (r 10)) (r 11)
    (readLE spilled hashKey 8) (readLE spilled (hashKey + 8) 8) at hash
  change mem = spilled at hm
  subst pc mem
  rw [byteEq, key0, show readLE spilled (hashKey + 8) 8 = _ from key1] at hash
  apply Finishes.prepend (path.tail stepRet)
  symbol_step (entry, image, code) 38 2 (.load 1 2 8 0)
  rw [stack, show readLE spilled (frame (r 2)) 8 = r 1 from readLE_store64 ..]
  symbol_step (entry, image, code) 40 2 (.addi 2 2 32)
  rw [stack, show frame (r 2) + 32 = r 2 by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _]
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    42 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ code)
    ((Text.readText (by decide) code 42 4 (by decide)).trans (by decide))
  exact ⟨by simpa [execute, reg, put] using aligned, rfl, rfl, g, hash, rfl, readLE_store64 ..⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.Hash8
