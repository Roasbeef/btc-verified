import BtcVerified.Impl.Btcd.RiscV.SuccessAssignFirstCopyCall
import BtcVerified.Impl.Btcd.RiscV.SuccessTypedCopyImage

/-!
  # Entering the runtime typed copy

  This leaf follows the authenticated `internal/runtime/maps.typedmemmove`
  wrapper on its normal-stack path. It stops at the first instruction of
  `runtime.typedmemmove`, before that callee or the byte copy is assumed.

  Checked claims:
  * The linked wrapper checks the live goroutine stack guard.
  * With stack space available, it creates its exact frame and calls the
    linked runtime typed-copy implementation with all three arguments intact.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.TypedCopy

set_option maxRecDepth 65536

/-- Entry of the linked runtime typed-copy implementation. -/
def runtimeTypedMemMove : Word := 0x7a928

/-- Memory after the wrapper saves its return address in the new frame. -/
def callMemory (m : Memory) (sp returnAddress : Word) : Memory :=
  store64 m (sp + (-32)) returnAddress

/-- The normal-stack wrapper inputs and separation facts. -/
structure Input (r : Nat → Word) (m : Memory) : Prop where
  /-- The authenticated wrapper bytes are mapped. -/
  code : Text.Mapped entry image m
  /-- The goroutine stack guard is readable. -/
  guard : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat
  /-- The return-address spill does not overwrite the wrapper. -/
  codeSafe : DisjointRead (r 2 + (-32)) 8 entry image.size

/-- On the normal-stack path, the linked maps wrapper reaches
`runtime.typedmemmove` with its arguments intact and its exact frame spill. -/
theorem calls_runtime_typed_copy (r : Nat → Word) (m : Memory) (v : Input r m) :
    Arrives ⟨entry, r, m⟩ (fun s =>
      s.pc = runtimeTypedMemMove ∧ s.regs 1 = entry + 40 ∧
      s.regs 2 = r 2 + (-32) ∧ s.regs 6 = readLE m (r 27 + 16) 8 ∧
      s.regs 10 = r 10 ∧ s.regs 11 = r 11 ∧ s.regs 12 = r 12 ∧
      s.regs 27 = r 27 ∧ s.mem = callMemory m (r 2) (r 1)) := by
  let out := callMemory m (r 2) (r 1)
  have codeOut : Text.Mapped entry image out :=
    v.code.afterStore 8 (r 1) v.codeSafe
  symbol_step (entry, image, v.code) 0 4 (.load 6 27 8 16)
  symbol_step (entry, image, v.code) 4 4 (.bltu 6 2 24)
  rw [ite_eq_left (decide_eq_true v.guard)]
  symbol_step (entry, image, v.code) 28 4 (.sd 2 1 (-32))
  symbol_step (entry, image, codeOut) 32 2 (.addi 2 2 (-32))
  symbol_step (entry, image, codeOut) 34 2 (.sd 2 1 0)
  have outEq : out = store64 m (r 2 + (-32)) (r 1) := rfl
  rw [outEq, store64_twice]
  symbol_step (entry, image, codeOut) 36 4 (.jal 1 (-236))
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.TypedCopy
