import BtcVerified.Impl.Btcd.RiscV.SuccessAssignVacancy

/-!
  # Calling the lane-zero map key copy

  With lane zero selected and table growth capacity available, the linked
  assignment forms the inline key address and calls the runtime's typed copy.
  This leaf stops at the callee entry and assumes no copy or insertion result.

  Checked claims:
  * The direct one-byte-key path selects the first inline slot at group + 8.
  * The lane-zero copy call receives the linked key type, destination, and
    original key pointer.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignSlot

set_option maxRecDepth 8192

/-- Linked entry of `internal/runtime/maps.typedmemmove`. -/
def typedMemMove : Word := 0x7a9f0

/-- The two stack writes made while forming the lane-zero key address. -/
def callMemory (m : Memory) (sp destination : Word) : Memory :=
  store64 (store64 m (sp + 80) 0) (sp + 104) destination

/-- Fixture-real state and type fields at `runtime.mapassign +820`. -/
structure Input (r : Nat → Word) (m : Memory) (selected key : Word) : Prop where
  /-- The linked assignment symbol is mapped. -/
  code : Text.Mapped MapAssign.entry MapAssign.image m
  /-- The two new stack writes lie outside the linked symbol. -/
  codeSafe : DisjointRead (r 2) 168 MapAssign.entry MapAssign.image.size
  /-- The vacancy leaf and earlier hash path leave these registers intact. -/
  registers : r 9 = key ∧ r 11 = mapType ∧ r 14 = 0 ∧ r 16 = selected
  /-- The frame retains the selected group address. -/
  savedGroup : readLE m (r 2 + 144) 8 = selected
  /-- The linked map type uses two-byte inline slots and direct keys. -/
  layout : readLE m (mapType + 88) 8 = ProbeData.slotSize ∧
    readLE m (mapType + 104) 4 = ProbeData.typeFlags ∧
    readLE m (mapType + 48) 8 = ProbeData.keyType
  /-- The type fields lie outside the assignment frame. -/
  safe : ∀ a n, (a, n) ∈ [(mapType + 88, 8), (mapType + 104, 4),
      (mapType + 48, 8)] → DisjointRead (r 2) 168 a n

/-- From the available-growth branch, the actual linked instructions form
`selected + 8` for lane zero and transfer to `typedmemmove`. The final memory
contains only the lane and destination spills made by this suffix. -/
theorem calls_first_key_copy (r : Nat → Word) (m : Memory) (selected key : Word)
    (v : Input r m selected key) :
    Arrives ⟨MapAssign.entry + 820, r, m⟩ (fun s =>
      s.pc = typedMemMove ∧ s.regs 1 = MapAssign.entry + 976 ∧
      s.regs 2 = r 2 ∧ s.regs 10 = ProbeData.keyType ∧
      s.regs 11 = 8 + selected ∧ s.regs 12 = key ∧ s.regs 14 = 0 ∧
      s.regs 16 = selected ∧ s.regs 27 = r 27 ∧
      s.mem = callMemory m (r 2) (8 + selected)) := by
  let m1 := store64 m (r 2 + 80) 0
  let out := store64 m1 (r 2 + 104) (8 + selected)
  have c1 := v.code.afterStore 8 0 (v.codeSafe.storeField 80 8 (by decide))
  have c2 := c1.afterStore 8 (8 + selected) (v.codeSafe.storeField 104 8 (by decide))
  have slotSafe := v.safe (mapType + 88) 8 (by simp)
  have flagsSafe := v.safe (mapType + 104) 4 (by simp)
  have keyTypeSafe := v.safe (mapType + 48) 8 (by simp)
  have groupSafe : DisjointRead (r 2 + 80) 8 (r 2 + 144) 8 := by
    exact DisjointRead.atOffsets (r 2) (dst := 80) (src := 144)
      (width := 8) (count := 8) (by decide)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 820 4 (.jal 0 62)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 882 2 (.sd 2 14 80)
  rw [v.registers.2.2.1]
  change Arrives ⟨_, _, m1⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c1) 884 4 (.load 6 11 8 88)
  rw [v.registers.2.1]
  erw [(slotSafe.storeField 80 8 (by decide)).read_store m _, v.layout.1]
  symbol_step (MapAssign.entry, MapAssign.image, c1) 888 4 (.mul 6 14 6)
  rw [v.registers.2.2.1]
  rw [show (0 : Word) * ProbeData.slotSize = 0 by decide]
  symbol_step (MapAssign.entry, MapAssign.image, c1) 892 2 (.load 7 2 8 144)
  erw [groupSafe.read_store m 0, v.savedGroup]
  symbol_step (MapAssign.entry, MapAssign.image, c1) 894 2 (.addi 6 6 8)
  symbol_step (MapAssign.entry, MapAssign.image, c1) 896 4 (.load 13 11 4 104)
  rw [v.registers.2.1]
  erw [(flagsSafe.storeField 80 8 (by decide)).read_store m _, v.layout.2.1]
  symbol_step (MapAssign.entry, MapAssign.image, c1) 900 2 (.addi 0 0 0)
  symbol_step (MapAssign.entry, MapAssign.image, c1) 902 2 (.add 6 6 7)
  symbol_step (MapAssign.entry, MapAssign.image, c1) 904 2 (.sd 2 6 104)
  change Arrives ⟨_, _, out⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c2) 906 4 (.andi 7 13 4)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 910 4 (.beq 7 0 56)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 966 2 (.load 10 11 8 48)
  rw [v.registers.2.1]
  erw [(keyTypeSafe.storeField 104 8 (by decide)).read_store m1 _,
    (keyTypeSafe.storeField 80 8 (by decide)).read_store m _, v.layout.2.2]
  symbol_step (MapAssign.entry, MapAssign.image, c2) 968 2 (.add 11 0 6)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 970 2 (.add 12 0 9)
  rw [v.registers.1]
  symbol_step (MapAssign.entry, MapAssign.image, c2) 972 4 (.jal 1 0x5d014)
  exact ⟨_, .refl, rfl, rfl, rfl, rfl,
    by simp (config := { decide := true }) [put_apply],
    by simp (config := { decide := true }) [put_apply],
    v.registers.2.2.1, v.registers.2.2.2, rfl, rfl⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignSlot
