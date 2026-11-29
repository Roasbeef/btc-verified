import BtcVerified.Impl.Btcd.RiscV.SuccessAssignEmptyGroup

/-!
  # Selecting the first vacant map slot

  The linked assignment resumes after an empty group produced no occupied-key
  candidates. It derives the empty-lane mask, selects lane zero through Go's
  de Bruijn table, and checks that the preallocated table still has growth
  capacity.

  Checked claims:
  * An all-empty control word selects its first lane.
  * The fixture's nonzero growth count reaches the direct insertion path.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignVacancy

set_option maxRecDepth 8192

/-- The isolated low empty-control bit. -/
def firstEmptyBit : Word := ProbeData.highBits &&& (0 - ProbeData.highBits)

/-- The de Bruijn index used for the first empty lane. -/
def firstEmptyIndex : Word := (firstEmptyBit * ProbeData.deBruijn) >>> 58

/-- Fixture-real state and bytes at `runtime.mapassign +604`. -/
structure Input (r : Nat → Word) (m : Memory) (table selected : Word) : Prop where
  /-- The linked assignment symbol is mapped. -/
  code : Text.Mapped MapAssign.entry MapAssign.image m
  /-- The preceding leaf left the table and empty-probe registers intact. -/
  registers : r 5 = table ∧ r 13 = 0 ∧ r 16 = 0 ∧
    r 18 = ProbeData.highBits
  /-- The frame retains the selected group address. -/
  savedGroup : readLE m (r 2 + 144) 8 = selected
  /-- The selected group's controls are all empty. -/
  controls : readLE m selected 8 = ProbeData.highBits
  /-- The linked de Bruijn multiplier has its ELF value. -/
  deBruijn : readLE m ProbeData.deBruijnAddr 8 = ProbeData.deBruijn
  /-- The linked trailing-zero table is mapped. -/
  trailing : Text.Mapped ProbeData.tableAddr ProbeData.table m
  /-- The selected table reports 112 available growth slots. -/
  growthLeft : readLE m (table + 4) 2 = 112

private theorem firstLane (m : Memory)
    (mapped : Text.Mapped ProbeData.tableAddr ProbeData.table m) :
    readLE m (firstEmptyIndex + ProbeData.tableAddr) 1 >>> 3 = 0 := by
  have cert : firstEmptyIndex.toNat < ProbeData.table.size ∧
      ProbeData.table[firstEmptyIndex.toNat]!.zeroExtend 64 >>> 3 = 0 := by
    decide
  have hit := mapped _ cert.1
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hit
  rw [readByte, BitVec.add_comm firstEmptyIndex, hit]
  exact cert.2

/-- From the empty-candidate branch, the actual linked instructions isolate
the first empty control lane, resolve lane zero, and take the nonzero
`growthLeft` branch to +820. Memory is unchanged. -/
theorem reaches_growth_available (r : Nat → Word) (m : Memory) (table selected : Word)
    (v : Input r m table selected) :
    Arrives ⟨MapAssign.entry + 604, r, m⟩ (fun s =>
      s.pc = MapAssign.entry + 820 ∧ s.regs 2 = r 2 ∧ s.regs 5 = table ∧
      s.regs 6 = 112 ∧ s.regs 9 = r 9 ∧ s.regs 11 = r 11 ∧
      s.regs 13 = ProbeData.tableAddr ∧
      s.regs 14 = 0 ∧ s.regs 16 = selected ∧ s.regs 18 = ProbeData.highBits ∧
      s.regs 21 = ProbeData.highBits ∧ s.regs 22 = ProbeData.highBits ∧
      s.regs 27 = r 27 ∧ s.mem = m) := by
  have tableEq := v.registers.1
  subst table
  have isolated : ProbeData.highBits &&& (0 - ProbeData.highBits) = firstEmptyBit := rfl
  have available : ProbeData.highBits &&& ((ProbeData.highBits <<< 6) ^^^ (-1)) =
      ProbeData.highBits := by decide
  have isolatedHigh : firstEmptyBit &&& ProbeData.highBits = firstEmptyBit := by decide
  have deBruijnRead :
      readLE m (MapAssign.entry + 774#64 + 0x647000 + 10) 8 = ProbeData.deBruijn := by
    have address : MapAssign.entry + 774#64 + 0x647000 + 10 =
        ProbeData.deBruijnAddr := by decide
    rw [address]
    exact v.deBruijn
  have tableAddress : MapAssign.entry + 790#64 + 0xa77000 + 0x1ba =
      ProbeData.tableAddr := by decide
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 604 2 (.load 16 2 8 144)
  erw [v.savedGroup]
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 606 4 (.load 19 16 8 0)
  erw [v.controls]
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 610 4 (.slli 21 19 6)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 614 4 (.xori 21 21 (-1))
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 618 4 (.band 21 19 21)
  rw [available]
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 622 2 (.addi 0 0 0)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 624 4 (.band 22 21 18)
  rw [v.registers.2.2.2]
  rw [BitVec.and_self]
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 628 4 (.bne 22 0 114)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 742 4 (.beq 13 0 20)
  rw [v.registers.2.1]
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 762 4 (.sub 6 0 22)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 766 4 (.band 6 21 6)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 770 4 (.band 6 6 18)
  rw [v.registers.2.2.2, isolated, isolatedHigh]
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 774 4 (.auipc 7 0x647000)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 778 4 (.load 7 7 8 10)
  rw [deBruijnRead]
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 782 4 (.mul 6 6 7)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 786 4 (.srli 6 6 58)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 790 4 (.auipc 13 0xa77000)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 794 4 (.addi 13 13 0x1ba)
  rw [tableAddress]
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 798 2 (.add 6 6 13)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 800 4 (.load 6 6 1 0)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 804 2 (.addi 0 0 0)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 806 2 (.addi 0 0 0)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 808 4 (.srli 14 6 3)
  rw [show (firstEmptyBit * ProbeData.deBruijn) >>> 58 = firstEmptyIndex from rfl]
  rw [firstLane m v.trailing]
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 812 4 (.load 6 5 2 4)
  erw [v.growthLeft]
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 816 4 (.beq 6 0 (-584))
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    v.registers.2.2.2, rfl, rfl, rfl, rfl⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignVacancy
