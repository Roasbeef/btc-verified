import BtcVerified.Impl.Btcd.RiscV.SystemStackImage
import BtcVerified.Impl.Btcd.RiscV.SystemStackSaveImage
import BtcVerified.Impl.Btcd.RiscV.FlushTargets
import BtcVerified.Impl.Btcd.RiscV.Heap

/-!
  # Go system-stack dispatch for the write-barrier callback

  The runtime takes the function value from the caller's stack. On the signal
  or scheduler goroutine, it tail-calls the function on that same stack. From
  m.curg it first calls a helper to save the current goroutine's scheduler state.

  Checked claims:
  * Both same-stack paths enter the linked flush callback with its function
    value in x26 and the caller's stack pointer and return address intact.
  * The current user goroutine reaches gosave_systemstack_switch with the link
    pointing at the instruction after the call and the active frame still on
    the user stack. All three paths write only the saved return address.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SystemStack

set_option maxRecDepth 8192

/-- Address where the system-stack entry spills the return address. -/
def frame (sp : Word) : Word := sp + (-8)

/-- The entry bytes contain the flush function value, g.m, and the machine's
signal and scheduler goroutine pointers. The spill preserves the loaded fields
and the system-stack instructions. -/
structure Call (r : Nat → Word) (m : Memory) (machine signal g0 : Word) : Prop where
  /-- The system-stack text is mapped at the linked entry. -/
  code : Text.Mapped entry image m
  /-- The return-address spill preserves the text. -/
  textSafe : Apart (frame (r 2)) entry image.size
  /-- The caller passes the flush closure in its first argument slot. -/
  argument : readLE m (r 2 + 8) 8 = WriteBarrier.Flush.callbackDescriptor
  /-- The goroutine points to this Go machine. -/
  machinePtr : readLE m (r 27 + 48) 8 = machine
  /-- The machine pointer survives the return-address spill. -/
  machineSafe : Apart (frame (r 2)) (r 27 + 48) 8
  /-- The machine points to its signal goroutine. -/
  signalPtr : readLE m (machine + 72) 8 = signal
  /-- The signal goroutine pointer survives the spill. -/
  signalSafe : Apart (frame (r 2)) (machine + 72) 8
  /-- The first word of the machine points to its scheduler goroutine. -/
  schedulerPtr : readLE m machine 8 = g0
  /-- The scheduler goroutine pointer survives the spill. -/
  schedulerSafe : Apart (frame (r 2)) machine 8

/-- Register values at the stack dispatch, with the selected goroutine in x6. -/
def dispatchRegs (r : Nat → Word) (machine selected : Word) : Nat → Word :=
  put (put (put (put r 2 (frame (r 2))) 26 WriteBarrier.Flush.callbackDescriptor) 5 machine)
    6 selected

private theorem classify (r : Nat → Word) (m : Memory) (machine signal g0 : Word)
    (call : Call r m machine signal g0) :
    let direct := r 27 = signal ∨ r 27 = g0
    Reaches ⟨entry, r, m⟩ ⟨if direct then entry + 102 else entry + 30,
      dispatchRegs r machine (if direct then r 27 else g0), store64 m (frame (r 2)) (r 1)⟩ := by
  let direct := r 27 = signal ∨ r 27 = g0
  suffices arrived : Arrives ⟨entry, r, m⟩ (fun s => s =
      ⟨if direct then entry + 102 else entry + 30, dispatchRegs r machine
        (if direct then r 27 else g0), store64 m (frame (r 2)) (r 1)⟩) by
    obtain ⟨_, path, rfl⟩ := arrived
    exact path
  have code := call.code.afterStore 8 (r 1) call.textSafe
  have argSafe : Apart (frame (r 2)) (r 2 + 8) 8 :=
    DisjointRead.atOffsets (r 2) (dst := -8) (src := 8) (by decide)
  have arg := (argSafe.read_store _ (r 1)).trans call.argument
  have loadM := (call.machineSafe.read_store _ (r 1)).trans call.machinePtr
  have loadSignal := (call.signalSafe.read_store _ (r 1)).trans call.signalPtr
  have loadG0 := (call.schedulerSafe.read_store _ (r 1)).trans call.schedulerPtr
  symbol_step (entry, image, call.code) 0 4 (.sd 2 1 (-8))
  symbol_step (entry, image, code) 4 2 (.addi 2 2 (-8))
  symbol_step (entry, image, code) 6 2 (.sd 2 1 0)
  change Arrives ⟨_, _, store64 (store64 m (frame (r 2)) (r 1)) (frame (r 2)) (r 1)⟩ _
  rw [store64_twice]
  symbol_step (entry, image, code) 8 2 (.load 26 2 8 16)
  rw [show r 2 + (-8) + 16 = r 2 + 8 from BitVec.add_assoc .., arg]
  symbol_step (entry, image, code) 10 4 (.load 5 27 8 48)
  rw [loadM]
  symbol_step (entry, image, code) 14 4 (.load 6 5 8 72)
  rw [loadSignal]
  symbol_step (entry, image, code) 18 4 (.beq 27 6 84)
  simp only [beq_iff_eq]
  by_cases sig : r 27 = signal
  · simp only [ite_eq_left sig, ite_eq_left (show direct from Or.inl sig)]
    exact ⟨_, .refl, by rw [sig]; rfl⟩
  · rw [ite_eq_right sig]
    symbol_step (entry, image, code) 22 4 (.load 6 5 8 0)
    rw [loadG0]
    symbol_step (entry, image, code) 26 4 (.beq 27 6 76)
    simp only [beq_iff_eq]
    by_cases sched : r 27 = g0
    · simp only [ite_eq_left sched, ite_eq_left (show direct from Or.inr sched)]
      refine ⟨_, .refl, ?_⟩
      rw [sched]
      congr 1
      funext i
      simp (config := { contextual := true }) [dispatchRegs, frame, put]
    · have user : ¬direct := fun h => h.elim sig sched
      simp only [ite_eq_right sched, ite_eq_right user]
      refine ⟨_, .refl, ?_⟩
      congr 1
      funext i
      simp (config := { contextual := true }) [dispatchRegs, frame, put]

/-- From either the signal or scheduler goroutine the linked code tail-calls
the flush callback with the original stack pointer and return address, the
closure descriptor in x26, the machine in x5, and the callback PC in x6. -/
theorem reaches_callback_on_system_stack (r : Nat → Word) (m : Memory) (machine signal g0 : Word)
    (call : Call r m machine signal g0) (direct : r 27 = signal ∨ r 27 = g0)
    (descriptor : readLE m WriteBarrier.Flush.callbackDescriptor 8 =
      WriteBarrier.Flush.callbackEntry)
    (descriptorSafe : Apart (frame (r 2)) WriteBarrier.Flush.callbackDescriptor 8) :
    Arrives ⟨entry, r, m⟩ (fun s => s.pc = WriteBarrier.Flush.callbackEntry ∧
      s.regs = put (put (put r 26 WriteBarrier.Flush.callbackDescriptor) 5 machine)
        6 WriteBarrier.Flush.callbackEntry ∧ s.mem = store64 m (frame (r 2)) (r 1)) := by
  have path := classify r m machine signal g0 call
  simp only [ite_eq_left direct] at path
  apply Arrives.prepend path
  have code := call.code.afterStore 8 (r 1) call.textSafe
  have callback := (descriptorSafe.read_store _ (r 1)).trans descriptor
  symbol_step (entry, image, code) 102 4 (.load 6 26 8 0)
  change Arrives ⟨_, put _ 6 (readLE _ WriteBarrier.Flush.callbackDescriptor 8), _⟩ _
  rw [callback]
  symbol_step (entry, image, code) 106 2 (.addi 2 2 8)
  symbol_step (entry, image, code) 108 4 (.jalr 0 6 0)
  refine ⟨_, .refl, rfl, ?_, rfl⟩
  funext i
  simp (config := { contextual := true }) [dispatchRegs, frame, put, BitVec.add_assoc]

/-- On the current user goroutine the linked code reaches the scheduler-save
helper with the link at +54. The frame contains the original return address,
x6 holds g0, x7 holds g, and the stack pointer remains at the spilled word. -/
theorem reaches_save_on_user_stack (r : Nat → Word) (m : Memory) (machine signal g0 : Word)
    (call : Call r m machine signal g0) (notSignal : r 27 ≠ signal) (notScheduler : r 27 ≠ g0)
    (current : readLE m (machine + 184) 8 = r 27)
    (currentSafe : Apart (frame (r 2)) (machine + 184) 8) :
    Arrives ⟨entry, r, m⟩ (fun s => s.pc = Save.entry ∧
      s.regs = put (put (dispatchRegs r machine g0) 7 (r 27)) 1 (entry + 54) ∧
      s.mem = store64 m (frame (r 2)) (r 1)) := by
  have path := classify r m machine signal g0 call
  have user : ¬(r 27 = signal ∨ r 27 = g0) := fun h => h.elim notSignal notScheduler
  simp only [ite_eq_right user] at path
  apply Arrives.prepend path
  have code := call.code.afterStore 8 (r 1) call.textSafe
  have cur := (currentSafe.read_store _ (r 1)).trans current
  symbol_step (entry, image, code) 30 4 (.load 7 5 8 184)
  change Arrives ⟨_, put _ 7 (readLE _ (machine + 184) 8), _⟩ _
  rw [cur]
  symbol_step (entry, image, code) 34 4 (.beq 27 7 16)
  change Arrives ⟨if (r 27 == r 27) then _ else _, _, _⟩ _
  rw [beq_self_eq_true, ite_eq_left rfl]
  symbol_step (entry, image, code) 50 4 (.jal 1 (-514))
  exact ⟨_, .refl, rfl, rfl, rfl⟩

end BtcVerified.Impl.Btcd.RiscV.SystemStack
