import BtcVerified.Impl.Btcd.RiscV.SuccessTypedCopy
import BtcVerified.Impl.Btcd.RiscV.SuccessRuntimeTypedCopyImage

/-!
  # Linked one-byte typed-copy prefix

  This leaf executes the linked `runtime.typedmemmove` body after the map
  wrapper has called it. For distinct source and destination pointers with
  the Go write barrier disabled, the function loads the key type's byte size
  and calls `runtime.memmove`. It stops before the copy or return.

  Checked claims:
  * The linked body takes its non-aliasing, disabled-barrier branch.
  * The body calls `runtime.memmove` with destination, source and one-byte
    length, an exact return PC and one 40-byte-frame return-address spill.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.RuntimeTypedCopy

set_option maxRecDepth 8192

/-- Linked address of the Go write-barrier flag read by typedmemmove. -/
def barrierFlag : Word := 0xb1c310

/-- Linked entry of the byte-copy implementation. -/
def memmoveEntry : Word := 0x81c60

/-- The frame holds one return address; the first two stores target the same eight bytes. -/
def frameMemory (m : Memory) (sp ra : Word) : Memory :=
  store64 m (sp + (-40)) ra

/-- A distinct, one-byte copy on the disabled write-barrier path. -/
structure Input (r : Nat → Word) (m : Memory) : Prop where
  /-- The complete linked typed-copy symbol is mapped. -/
  code : Text.Mapped entry image m
  /-- The return-address spill does not change fetched instructions. -/
  codeSafe : DisjointRead (r 2 + (-40)) 8 entry image.size
  /-- The source and destination pointers differ. -/
  distinct : r 11 ≠ r 12
  /-- The global write-barrier flag is disabled. -/
  barrierOff : readLE m barrierFlag 1 = 0
  /-- The key type has one byte of payload. -/
  keySize : readLE m (r 10) 8 = 1
  /-- The frame spill does not alter the flag. -/
  flagSafe : DisjointRead (r 2 + (-40)) 8 barrierFlag 1
  /-- The frame spill does not alter the type's size word. -/
  typeSafe : DisjointRead (r 2 + (-40)) 8 (r 10) 8

/-- On the one-byte disabled-barrier path, the linked typed-copy function
reaches the byte copier with intact source and destination, size one, and
the exact frame spill. -/
theorem calls_one_byte_memmove (r : Nat → Word) (m : Memory) (v : Input r m) :
    Arrives ⟨entry, r, m⟩ (fun s =>
      s.pc = memmoveEntry ∧ s.regs 1 = entry + 72 ∧
      s.regs 2 = r 2 + (-40) ∧ s.regs 5 = 1 ∧
      s.regs 10 = r 11 ∧ s.regs 11 = r 12 ∧ s.regs 12 = 1 ∧
      s.regs 27 = r 27 ∧ s.mem = frameMemory m (r 2) (r 1)) := by
  let out := frameMemory m (r 2) (r 1)
  have codeOut : Text.Mapped entry image out :=
    v.code.afterStore 8 (r 1) v.codeSafe
  have flagOut : readLE out barrierFlag 1 = 0 := by
    exact (v.flagSafe.read_store m (r 1)).trans v.barrierOff
  have sizeOut : readLE out (r 10) 8 = 1 := by
    exact (v.typeSafe.read_store m (r 1)).trans v.keySize
  symbol_step (entry, image, v.code) 0 4 (.sd 2 1 (-40))
  symbol_step (entry, image, codeOut) 4 4 (.addi 2 2 (-40))
  symbol_step (entry, image, codeOut) 8 2 (.sd 2 1 0)
  change Arrives ⟨_, _, store64 (store64 m (r 2 + (-40)) (r 1)) (r 2 + (-40)) (r 1)⟩ _
  rw [store64_twice]
  symbol_step (entry, image, codeOut) 10 4 (.beq 11 12 72)
  rw [ite_eq_right (fun h => v.distinct (eq_of_beq h))]
  symbol_step (entry, image, codeOut) 14 4 (.auipc 5 0xaa2000)
  symbol_step (entry, image, codeOut) 18 4 (.load 5 5 1 (-0x626))
  rw [show entry + 14#64 + 0xaa2000 + (-0x626) = barrierFlag by decide, flagOut]
  symbol_step (entry, image, codeOut) 22 4 (.beq 5 0 36)
  symbol_step (entry, image, codeOut) 58 4 (.load 5 10 8 0)
  rw [sizeOut]
  symbol_step (entry, image, codeOut) 62 2 (.add 10 0 11)
  symbol_step (entry, image, codeOut) 64 2 (.add 11 0 12)
  symbol_step (entry, image, codeOut) 66 2 (.add 12 0 5)
  symbol_step (entry, image, codeOut) 68 4 (.jal 1 0x72f4)
  refine ⟨_, .refl, ?_⟩
  simp (config := { decide := true }) only [put_apply, ↓reduceIte,
    BitVec.zero_add, BitVec.ofNat_eq_ofNat]
  simp [out]

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.RuntimeTypedCopy
