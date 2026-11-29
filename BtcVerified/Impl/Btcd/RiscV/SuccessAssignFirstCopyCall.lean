import BtcVerified.Impl.Btcd.RiscV.SuccessAssignSlot

/-!
  # Reaching the lane-zero insertion key copy

  This leaf composes vacancy selection with lane-zero destination formation.
  It starts at the empty-group vacancy search and stops at the first
  `typedmemmove` entry, before any copy or insertion result is assumed.

  Checked claims:
  * A selected empty group with available growth reaches its key-copy call.
  * The call receives the linked key type, selected inline slot, and original
    key pointer, with exactly the two destination-formation stack writes.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignFirstCopyCall

/-- The single fixture representation needed by both composed leaves. -/
structure Input (r : Nat → Word) (m : Memory)
    (table selected key : Word) : Prop where
  /-- The empty group has a first vacancy and available table growth. -/
  vacancy : AssignVacancy.Input r m table selected
  /-- The hash path preserved the original key pointer in x9. -/
  keyReg : r 9 = key
  /-- The hash path preserved the linked map type in x11. -/
  typeReg : r 11 = mapType
  /-- The later stack writes lie outside the linked assignment image. -/
  codeSafe : DisjointRead (r 2) 168 MapAssign.entry MapAssign.image.size
  /-- The linked map type uses two-byte inline slots and direct keys. -/
  layout : readLE m (mapType + 88) 8 = ProbeData.slotSize ∧
    readLE m (mapType + 104) 4 = ProbeData.typeFlags ∧
    readLE m (mapType + 48) 8 = ProbeData.keyType
  /-- The type fields lie outside the assignment frame. -/
  safe : ∀ a n, (a, n) ∈ [(mapType + 88, 8), (mapType + 104, 4),
      (mapType + 48, 8)] → DisjointRead (r 2) 168 a n

/-- Vacancy selection followed by lane-zero destination formation reaches the
first linked `typedmemmove` call. Memory contains exactly the lane-zero spill
at `sp + 80` and destination spill at `sp + 104`. -/
theorem reaches_first_key_copy (r : Nat → Word) (m : Memory)
    (table selected key : Word) (v : Input r m table selected key) :
    Arrives ⟨MapAssign.entry + 604, r, m⟩ (fun s =>
      s.pc = AssignSlot.typedMemMove ∧ s.regs 1 = MapAssign.entry + 976 ∧
      s.regs 2 = r 2 ∧ s.regs 10 = ProbeData.keyType ∧
      s.regs 11 = 8 + selected ∧ s.regs 12 = key ∧ s.regs 14 = 0 ∧
      s.regs 16 = selected ∧ s.regs 27 = r 27 ∧
      s.mem = AssignSlot.callMemory m (r 2) (8 + selected)) := by
  obtain ⟨⟨pc, regs, mem⟩, first, pcEq, stack, _, _, keyKeep, typeKeep, _, lane,
      group, _, _, _, goroutine, memEq⟩ :=
    AssignVacancy.reaches_growth_available r m table selected v.vacancy
  dsimp only at pcEq stack keyKeep typeKeep lane group goroutine memEq
  subst pc mem
  have slotInput : AssignSlot.Input regs m selected key := {
    code := v.vacancy.code
    codeSafe := stack ▸ v.codeSafe
    registers := ⟨keyKeep.trans v.keyReg, typeKeep.trans v.typeReg, lane, group⟩
    savedGroup := by
      rw [stack]
      exact v.vacancy.savedGroup
    layout := v.layout
    safe := by
      intro a n ha
      exact stack ▸ v.safe a n ha
  }
  obtain ⟨state, second, pc, link, sp, keyType, destination, keyArg, laneZero,
      selectedGroup, g, memory⟩ :=
    AssignSlot.calls_first_key_copy regs m selected key slotInput
  refine ⟨state, first.trans second, pc, link, sp.trans stack, keyType,
    destination, keyArg, laneZero, selectedGroup, g.trans goroutine, ?_⟩
  rw [memory, stack]

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignFirstCopyCall
