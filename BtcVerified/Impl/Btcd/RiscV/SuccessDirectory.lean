import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Impl.Btcd.RiscV.SuccessMapTargets

/-!
  # From the opcode hash to its first Go map group

  A one-entry directory always selects slot zero. Longer directories select a
  table with the high bits of the hash. The low seven bits filter the keys.

  Checked claims:
  * The linked lookup selects the directory index for every nonzero directory length.
  * The first group probe receives the table, masked group index, tag and saved key.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.Directory

set_option maxRecDepth 8192

/-- The directory index uses the high bits of the hash when the map has multiple entries. -/
def index (m : Memory) (owner hash : Word) : Word :=
  if readLE m (owner + 24) 8 = 1 then 0 else hash >>> ((readLE m (owner + 33) 1) &&& 63).toNat

/-- The directory stores a table pointer in each eight-byte slot. -/
def tableAt (m : Memory) (owner i : Word) : Word :=
  readLE m (readLE m (owner + 16) 8 + (i <<< 3)) 8

/-- The lookup spills the selected table, its group mask and the seven-bit tag. -/
def probeMemory (m : Memory) (sp table mask tag : Word) : Memory :=
  store64 (store64 (store64 m (sp + 88) table) (sp + 72) mask) (sp + 40) tag

private theorem choose (r : Nat → Word) (m : Memory) (owner : Word)
    (code : Text.Mapped MapLookup.entry MapLookup.image m)
    (saved : readLE m (r 2 + 120) 8 = owner) (ordinary : readLE m (owner + 24) 8 ≠ 0) :
    Arrives ⟨MapLookup.entry + 102, r, m⟩ (fun s => s.pc = MapLookup.entry + 136 ∧
      s.regs 5 = owner ∧ s.regs 6 = index m owner (r 10) ∧ s.regs 10 = r 10 ∧
      s.regs 2 = r 2 ∧ s.regs 1 = r 1 ∧ s.regs 27 = r 27 ∧ s.mem = m) := by
  symbol_step (MapLookup.entry, MapLookup.image, code) 102 2 (.load 5 2 8 120)
  erw [saved]
  symbol_step (MapLookup.entry, MapLookup.image, code) 104 4 (.load 6 5 8 24)
  symbol_step (MapLookup.entry, MapLookup.image, code) 108 4 (.beq 6 0 76)
  rw [ite_eq_right (fun h => ordinary (eq_of_beq h))]
  symbol_step (MapLookup.entry, MapLookup.image, code) 112 2 (.addi 6 6 (-1))
  symbol_step (MapLookup.entry, MapLookup.image, code) 114 4 (.bne 6 0 10)
  by_cases one : readLE m (owner + 24) 8 = 1
  · erw [one]
    simp only [show ((1 : Word) + (-1) != 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    symbol_step (MapLookup.entry, MapLookup.image, code) 118 2 (.addi 6 0 0)
    symbol_step (MapLookup.entry, MapLookup.image, code) 120 4 (.jal 0 16)
    exact ⟨_, .refl, rfl, rfl, (ite_eq_left one).symm, rfl, rfl, rfl, rfl, rfl⟩
  · have nz : readLE m (owner + 24) 8 + (-1) ≠ 0 := by
      intro h
      apply one
      have h' := congrArg (· + (1 : Word)) h
      simpa [BitVec.add_assoc] using h'
    rw [ite_eq_left (bne_iff_ne.mpr nz)]
    symbol_step (MapLookup.entry, MapLookup.image, code) 124 4 (.load 6 5 1 33)
    symbol_step (MapLookup.entry, MapLookup.image, code) 128 4 (.andi 6 6 63)
    symbol_step (MapLookup.entry, MapLookup.image, code) 132 4 (.srl 6 10 6)
    refine ⟨_, .refl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
    unfold index
    rw [ite_eq_right one]
    simp (config := { decide := true }) only [put_apply, ↓reduceIte, BitVec.and_assoc]
    rfl

private theorem start (r : Nat → Word) (m : Memory)
    (code : Text.Mapped MapLookup.entry MapLookup.image m)
    (codeSafe : DisjointRead (r 2) 104 MapLookup.entry MapLookup.image.size)
    (maskSafe : Apart (r 2 + 88) (tableAt m (r 5) (r 6) + 24) 8) :
    let table := tableAt m (r 5) (r 6)
    let mask := readLE m (table + 24) 8
    let tag := r 10 &&& 127
    Arrives ⟨MapLookup.entry + 136, r, m⟩ (fun s => s.pc = MapLookup.entry + 308 ∧
      s.regs 5 = table ∧ s.regs 6 = mask ∧ s.regs 7 = mask &&& (r 10 >>> 7) ∧
      s.regs 8 = tag ∧ s.regs 9 = readLE m (r 2 + 112) 8 ∧
      s.regs 10 = readLE m (r 2 + 128) 8 ∧ s.regs 11 = 0 ∧ s.regs 2 = r 2 ∧
      s.regs 1 = r 1 ∧ s.regs 27 = r 27 ∧ s.mem = probeMemory m (r 2) table mask tag) := by
  let table := tableAt m (r 5) (r 6)
  let mask := readLE m (table + 24) 8
  let tag := r 10 &&& 127
  have c1 := code.afterStore 8 table (codeSafe.storeField 88 8 (by decide))
  have c2 := c1.afterStore 8 mask (codeSafe.storeField 72 8 (by decide))
  have c3 := c2.afterStore 8 tag (codeSafe.storeField 40 8 (by decide))
  symbol_step (MapLookup.entry, MapLookup.image, code) 136 4 (.load 5 5 8 16)
  symbol_step (MapLookup.entry, MapLookup.image, code) 140 2 (.slli 6 6 3)
  symbol_step (MapLookup.entry, MapLookup.image, code) 142 2 (.add 5 5 6)
  symbol_step (MapLookup.entry, MapLookup.image, code) 144 4 (.load 5 5 8 0)
  symbol_step (MapLookup.entry, MapLookup.image, code) 148 2 (.sd 2 5 88)
  symbol_step (MapLookup.entry, MapLookup.image, c1) 150 4 (.load 6 5 8 24)
  erw [show readLE _ (table + 24) 8 = mask from maskSafe.read_store m table]
  symbol_step (MapLookup.entry, MapLookup.image, c1) 154 2 (.sd 2 6 72)
  symbol_step (MapLookup.entry, MapLookup.image, c2) 156 4 (.srli 7 10 7)
  symbol_step (MapLookup.entry, MapLookup.image, c2) 160 2 (.addi 0 0 0)
  symbol_step (MapLookup.entry, MapLookup.image, c2) 162 2 (.addi 0 0 0)
  symbol_step (MapLookup.entry, MapLookup.image, c2) 164 4 (.band 7 6 7)
  symbol_step (MapLookup.entry, MapLookup.image, c2) 168 4 (.andi 8 10 127)
  symbol_step (MapLookup.entry, MapLookup.image, c2) 172 2 (.sd 2 8 40)
  symbol_step (MapLookup.entry, MapLookup.image, c3) 174 2 (.load 9 2 8 112)
  symbol_step (MapLookup.entry, MapLookup.image, c3) 176 2 (.load 10 2 8 128)
  symbol_step (MapLookup.entry, MapLookup.image, c3) 178 2 (.addi 11 0 0)
  symbol_step (MapLookup.entry, MapLookup.image, c3) 180 4 (.jal 0 128)
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp (config := { decide := true }) (disch := decide) only
      [put_apply, ↓reduceIte, DisjointRead.read_field]

/-- For every nonzero directory length, the hash return reaches the first probe with the
selected table, group index, tag, saved key and type. The lookup preserves the caller's
link, stack and goroutine and writes three words in its frame. -/
theorem starts_first_probe (r : Nat → Word) (m : Memory) (owner : Word)
    (code : Text.Mapped MapLookup.entry MapLookup.image m)
    (saved : readLE m (r 2 + 120) 8 = owner) (ordinary : readLE m (owner + 24) 8 ≠ 0)
    (codeSafe : DisjointRead (r 2) 104 MapLookup.entry MapLookup.image.size)
    (maskSafe : Apart (r 2 + 88) (tableAt m owner (index m owner (r 10)) + 24) 8) :
    let table := tableAt m owner (index m owner (r 10))
    let mask := readLE m (table + 24) 8
    let tag := r 10 &&& 127
    Arrives ⟨MapLookup.entry + 102, r, m⟩ (fun s => s.pc = MapLookup.entry + 308 ∧
      s.regs 5 = table ∧ s.regs 6 = mask ∧ s.regs 7 = mask &&& (r 10 >>> 7) ∧
      s.regs 8 = tag ∧ s.regs 9 = readLE m (r 2 + 112) 8 ∧
      s.regs 10 = readLE m (r 2 + 128) 8 ∧ s.regs 11 = 0 ∧ s.regs 2 = r 2 ∧
      s.regs 1 = r 1 ∧ s.regs 27 = r 27 ∧ s.mem = probeMemory m (r 2) table mask tag) := by
  obtain ⟨⟨pc, regs, mem⟩, path, hpc, howner, hi, hash, sp, link, g, hm⟩ :=
    choose r m owner code saved ordinary
  dsimp only at hpc howner hi hash sp link g hm
  subst pc mem
  apply Arrives.prepend path
  simpa only [howner, hi, hash, sp, link, g] using
    start regs m code (sp ▸ codeSafe) (by simpa only [sp, howner, hi] using maskSafe)

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.Directory
