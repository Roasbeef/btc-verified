import BtcVerified.Impl.Btcd.RiscV.SuccessAssignTableEntry
import BtcVerified.Impl.Btcd.RiscV.SuccessProbeData
import Std.Tactic.BVDecide

/-!
  # Probing an empty preallocated map group

  Starting after the sole directory entry has selected its table, the linked
  assignment computes the first group address and its tag-candidate mask. For
  an all-empty control word, the candidate mask is zero and execution takes
  the branch that begins the vacancy search.

  Checked claims:
  * A 16-group, 128-slot table selects the group indexed by hash bits 7–10.
  * An all-empty control word produces no occupied-key candidate.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignEmptyGroup

set_option maxRecDepth 16384

/-- Group selected by the 16-group fixture table. -/
def group (groups hash : Word) : Word :=
  (15 &&& (hash >>> 7)) * ProbeData.groupSize + groups

/-- The eight exact stack writes made before the empty-candidate branch. -/
def probeMemory (m : Memory) (sp table hash selected : Word) : Memory :=
  let m := store64 m (sp + 120) table
  let m := store64 m (sp + 72) 15
  let m := store64 m (sp + 40) (hash &&& 127)
  let m := store64 m (sp + 56) 0
  let m := store64 m (sp + 48) (15 &&& (hash >>> 7))
  let m := store64 m (sp + 152) 0
  let m := store64 m (sp + 96) 0
  store64 m (sp + 144) selected

/-- Fixture-real bytes read while selecting and testing the empty group. -/
structure Input (r : Nat → Word) (m : Memory) (table groups key : Word) : Prop where
  /-- The preceding directory-selection leaf left the table in x5. -/
  tableReg : r 5 = table
  /-- The linked assignment symbol is mapped. -/
  code : Text.Mapped MapAssign.entry MapAssign.image m
  /-- Every stack write is outside the linked symbol. -/
  codeSafe : DisjointRead (r 2) 168 MapAssign.entry MapAssign.image.size
  /-- The frame retains the linked map type and original key pointer. -/
  arguments : readLE m (r 2 + 176) 8 = mapType ∧ readLE m (r 2 + 192) 8 = key
  /-- The 128-slot table has 16 groups and points at their backing array. -/
  tableHeader : readLE m (table + 24) 8 = 15 ∧ readLE m (table + 16) 8 = groups
  /-- The map type records the fixture's 24-byte group stride. -/
  stride : readLE m (mapType + 80) 8 = ProbeData.groupSize
  /-- Every control byte in the selected group is empty. -/
  controls : readLE m (group groups (r 10)) 8 = ProbeData.highBits
  /-- The three linked word-at-a-time probing constants have their ELF values. -/
  constants : readLE m ProbeData.onesAddr 8 = ProbeData.ones ∧
    readLE m ProbeData.negOnesAddr 8 = ProbeData.negOnes ∧
    readLE m ProbeData.highBitsAddr 8 = ProbeData.highBits
  /-- All heap and read-only data lie outside the 168-byte assignment frame. -/
  safe : ∀ a n, (a, n) ∈ [(r 2 + 176, 8), (r 2 + 192, 8), (table + 24, 8),
      (table + 16, 8), (mapType + 80, 8), (group groups (r 10), 8),
      (ProbeData.onesAddr, 8), (ProbeData.negOnesAddr, 8),
      (ProbeData.highBitsAddr, 8)] → DisjointRead (r 2) 168 a n

private theorem noCandidate (tag : Word) :
    let different := ProbeData.highBits ^^^ (ProbeData.ones * (tag &&& 127))
    ProbeData.highBits &&& ((different ^^^ (-1)) &&&
      (different + ProbeData.negOnes)) = 0 := by
  simp only [ProbeData.highBits, ProbeData.ones, ProbeData.negOnes]
  bv_decide

/-- From `runtime.mapassign +282`, the linked instructions select the first
group, observe its all-empty controls, compute a zero occupied-key candidate
mask, and take the branch to the vacancy-search entry at +604. -/
theorem reaches_empty_vacancy_search (r : Nat → Word) (m : Memory)
    (table groups key : Word) (v : Input r m table groups key) :
    let selected := group groups (r 10)
    Arrives ⟨MapAssign.entry + 282, r, m⟩ (fun s =>
      s.pc = MapAssign.entry + 604 ∧ s.regs 2 = r 2 ∧ s.regs 5 = table ∧
      s.regs 6 = 15 ∧ s.regs 7 = 15 &&& (r 10 >>> 7) ∧
      s.regs 8 = r 10 &&& 127 ∧ s.regs 9 = key ∧ s.regs 10 = r 10 ∧
      s.regs 11 = mapType ∧ s.regs 13 = 0 ∧ s.regs 16 = 0 ∧
      s.regs 18 = ProbeData.highBits ∧
      s.regs 27 = r 27 ∧ s.mem = probeMemory m (r 2) table (r 10) selected) := by
  have tableEq := v.tableReg
  subst table
  let selected := group groups (r 10)
  let m1 := store64 m (r 2 + 120) (r 5)
  let m2 := store64 m1 (r 2 + 72) 15
  let m3 := store64 m2 (r 2 + 40) (r 10 &&& 127)
  let m4 := store64 m3 (r 2 + 56) 0
  let m5 := store64 m4 (r 2 + 48) (15 &&& (r 10 >>> 7))
  let m6 := store64 m5 (r 2 + 152) 0
  let m7 := store64 m6 (r 2 + 96) 0
  let out := store64 m7 (r 2 + 144) selected
  have c1 := v.code.afterStore 8 (r 5) (v.codeSafe.storeField 120 8 (by decide))
  have c2 := c1.afterStore 8 15 (v.codeSafe.storeField 72 8 (by decide))
  have c3 := c2.afterStore 8 (r 10 &&& 127) (v.codeSafe.storeField 40 8 (by decide))
  have c4 := c3.afterStore 8 0 (v.codeSafe.storeField 56 8 (by decide))
  have c5 := c4.afterStore 8 (15 &&& (r 10 >>> 7))
    (v.codeSafe.storeField 48 8 (by decide))
  have c6 := c5.afterStore 8 0 (v.codeSafe.storeField 152 8 (by decide))
  have c7 := c6.afterStore 8 0 (v.codeSafe.storeField 96 8 (by decide))
  have c8 := c7.afterStore 8 selected (v.codeSafe.storeField 144 8 (by decide))
  have maskSafe := v.safe (r 5 + 24) 8 (by simp)
  have groupsSafe := v.safe (r 5 + 16) 8 (by simp)
  have typeSafe := v.safe (r 2 + 176) 8 (by simp)
  have keySafe := v.safe (r 2 + 192) 8 (by simp)
  have strideSafe := v.safe (mapType + 80) 8 (by simp)
  have ctrlSafe := v.safe selected 8 (by simp [selected])
  have onesSafe := v.safe ProbeData.onesAddr 8 (by simp)
  have negSafe := v.safe ProbeData.negOnesAddr 8 (by simp)
  have highSafe := v.safe ProbeData.highBitsAddr 8 (by simp)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 282 2 (.sd 2 5 120)
  change Arrives ⟨_, _, m1⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c1) 284 4 (.load 6 5 8 24)
  erw [(maskSafe.storeField 120 8 (by decide)).read_store m (r 5), v.tableHeader.1]
  symbol_step (MapAssign.entry, MapAssign.image, c1) 288 2 (.sd 2 6 72)
  change Arrives ⟨_, _, m2⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c2) 290 4 (.srli 7 10 7)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 294 2 (.addi 0 0 0)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 296 2 (.addi 0 0 0)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 298 4 (.band 7 6 7)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 302 4 (.andi 8 10 127)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 306 2 (.sd 2 8 40)
  change Arrives ⟨_, _, m3⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c3) 308 2 (.load 11 2 8 176)
  erw [(typeSafe.storeField 40 8 (by decide)).read_store m2 _,
    (typeSafe.storeField 72 8 (by decide)).read_store m1 _,
    (typeSafe.storeField 120 8 (by decide)).read_store m _, v.arguments.1]
  symbol_step (MapAssign.entry, MapAssign.image, c3) 310 2 (.load 9 2 8 192)
  erw [(keySafe.storeField 40 8 (by decide)).read_store m2 _,
    (keySafe.storeField 72 8 (by decide)).read_store m1 _,
    (keySafe.storeField 120 8 (by decide)).read_store m _, v.arguments.2]
  symbol_step (MapAssign.entry, MapAssign.image, c3) 312 2 (.addi 13 0 0)
  symbol_step (MapAssign.entry, MapAssign.image, c3) 314 2 (.addi 14 0 0)
  symbol_step (MapAssign.entry, MapAssign.image, c3) 316 2 (.addi 15 0 0)
  symbol_step (MapAssign.entry, MapAssign.image, c3) 318 4 (.jal 0 18)
  symbol_step (MapAssign.entry, MapAssign.image, c3) 336 2 (.sd 2 15 56)
  change Arrives ⟨_, _, m4⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c4) 338 2 (.sd 2 7 48)
  change Arrives ⟨_, _, m5⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c5) 340 2 (.sd 2 13 152)
  change Arrives ⟨_, _, m6⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c6) 342 2 (.sd 2 14 96)
  change Arrives ⟨_, _, m7⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c7) 344 4 (.load 16 11 8 80)
  erw [(strideSafe.storeField 96 8 (by decide)).read_store m6 _,
    (strideSafe.storeField 152 8 (by decide)).read_store m5 _,
    (strideSafe.storeField 48 8 (by decide)).read_store m4 _,
    (strideSafe.storeField 56 8 (by decide)).read_store m3 _,
    (strideSafe.storeField 40 8 (by decide)).read_store m2 _,
    (strideSafe.storeField 72 8 (by decide)).read_store m1 _,
    (strideSafe.storeField 120 8 (by decide)).read_store m _, v.stride]
  symbol_step (MapAssign.entry, MapAssign.image, c7) 348 4 (.mul 16 7 16)
  symbol_step (MapAssign.entry, MapAssign.image, c7) 352 4 (.load 17 5 8 16)
  erw [(groupsSafe.storeField 96 8 (by decide)).read_store m6 _,
    (groupsSafe.storeField 152 8 (by decide)).read_store m5 _,
    (groupsSafe.storeField 48 8 (by decide)).read_store m4 _,
    (groupsSafe.storeField 56 8 (by decide)).read_store m3 _,
    (groupsSafe.storeField 40 8 (by decide)).read_store m2 _,
    (groupsSafe.storeField 72 8 (by decide)).read_store m1 _,
    (groupsSafe.storeField 120 8 (by decide)).read_store m _, v.tableHeader.2]
  symbol_step (MapAssign.entry, MapAssign.image, c7) 356 2 (.add 16 16 17)
  symbol_step (MapAssign.entry, MapAssign.image, c7) 358 4 (.auipc 17 0x647000)
  symbol_step (MapAssign.entry, MapAssign.image, c7) 362 4 (.load 17 17 8 0x6b2)
  erw [(onesSafe.storeField 96 8 (by decide)).read_store m6 _,
    (onesSafe.storeField 152 8 (by decide)).read_store m5 _,
    (onesSafe.storeField 48 8 (by decide)).read_store m4 _,
    (onesSafe.storeField 56 8 (by decide)).read_store m3 _,
    (onesSafe.storeField 40 8 (by decide)).read_store m2 _,
    (onesSafe.storeField 72 8 (by decide)).read_store m1 _,
    (onesSafe.storeField 120 8 (by decide)).read_store m _]
  rw [v.constants.1]
  symbol_step (MapAssign.entry, MapAssign.image, c7) 366 4 (.mul 18 17 8)
  symbol_step (MapAssign.entry, MapAssign.image, c7) 370 2 (.sd 2 16 144)
  change Arrives ⟨_, _, out⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c8) 372 4 (.load 16 16 8 0)
  erw [(ctrlSafe.storeField 144 8 (by decide)).read_store m7 _,
    (ctrlSafe.storeField 96 8 (by decide)).read_store m6 _,
    (ctrlSafe.storeField 152 8 (by decide)).read_store m5 _,
    (ctrlSafe.storeField 48 8 (by decide)).read_store m4 _,
    (ctrlSafe.storeField 56 8 (by decide)).read_store m3 _,
    (ctrlSafe.storeField 40 8 (by decide)).read_store m2 _,
    (ctrlSafe.storeField 72 8 (by decide)).read_store m1 _,
    (ctrlSafe.storeField 120 8 (by decide)).read_store m _, v.controls]
  symbol_step (MapAssign.entry, MapAssign.image, c8) 376 4 (.bxor 19 16 18)
  symbol_step (MapAssign.entry, MapAssign.image, c8) 380 4 (.auipc 20 0x647000)
  symbol_step (MapAssign.entry, MapAssign.image, c8) 384 4 (.load 20 20 8 0x72c)
  erw [(negSafe.storeField 144 8 (by decide)).read_store m7 _,
    (negSafe.storeField 96 8 (by decide)).read_store m6 _,
    (negSafe.storeField 152 8 (by decide)).read_store m5 _,
    (negSafe.storeField 48 8 (by decide)).read_store m4 _,
    (negSafe.storeField 56 8 (by decide)).read_store m3 _,
    (negSafe.storeField 40 8 (by decide)).read_store m2 _,
    (negSafe.storeField 72 8 (by decide)).read_store m1 _,
    (negSafe.storeField 120 8 (by decide)).read_store m _]
  rw [v.constants.2.1]
  symbol_step (MapAssign.entry, MapAssign.image, c8) 388 2 (.add 19 19 20)
  symbol_step (MapAssign.entry, MapAssign.image, c8) 390 4 (.bxor 16 16 18)
  symbol_step (MapAssign.entry, MapAssign.image, c8) 394 4 (.xori 16 16 (-1))
  symbol_step (MapAssign.entry, MapAssign.image, c8) 398 4 (.band 16 16 19)
  symbol_step (MapAssign.entry, MapAssign.image, c8) 402 2 (.addi 0 0 0)
  symbol_step (MapAssign.entry, MapAssign.image, c8) 404 4 (.auipc 18 0x647000)
  symbol_step (MapAssign.entry, MapAssign.image, c8) 408 4 (.load 18 18 8 (-0x104))
  erw [(highSafe.storeField 144 8 (by decide)).read_store m7 _,
    (highSafe.storeField 96 8 (by decide)).read_store m6 _,
    (highSafe.storeField 152 8 (by decide)).read_store m5 _,
    (highSafe.storeField 48 8 (by decide)).read_store m4 _,
    (highSafe.storeField 56 8 (by decide)).read_store m3 _,
    (highSafe.storeField 40 8 (by decide)).read_store m2 _,
    (highSafe.storeField 72 8 (by decide)).read_store m1 _,
    (highSafe.storeField 120 8 (by decide)).read_store m _]
  rw [v.constants.2.2]
  symbol_step (MapAssign.entry, MapAssign.image, c8) 412 4 (.band 16 18 16)
  rw [noCandidate]
  symbol_step (MapAssign.entry, MapAssign.image, c8) 416 4 (.jal 0 62)
  symbol_step (MapAssign.entry, MapAssign.image, c8) 478 4 (.beq 16 0 126)
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignEmptyGroup
