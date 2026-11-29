import BtcVerified.Impl.Btcd.RiscV.SuccessAssignHashReturn

/-!
  # Selecting the preallocated map table

  This leaf follows the authenticated `runtime.mapassign` bytes after
  `runtime.memhash8` returns. It toggles the writing byte and selects the sole
  table in a represented, preallocated 128-slot map.

  Checked claims:
  * The hash continuation toggles the idle map's writing byte.
  * A one-entry, nonnil directory selects its table without allocation.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignTableEntry

set_option maxRecDepth 8192

/-- Memory after saving the hash and toggling the map's writing byte. -/
def selectedMemory (m : Memory) (sp owner hash : Word) : Memory :=
  storeLE 1 (store64 m (sp + 88) hash) (owner + 34) 1

/-- The reads on the preallocated-table path are separate from both writes. -/
structure Input (r : Nat → Word) (m : Memory) (owner directory table : Word) : Prop where
  /-- The authenticated assignment symbol is mapped. -/
  code : Text.Mapped MapAssign.entry MapAssign.image m
  /-- The hash spill is outside the assignment symbol. -/
  codeFrame : DisjointRead (r 2) 168 MapAssign.entry MapAssign.image.size
  /-- The writing byte is outside the assignment symbol. -/
  codeFlag : DisjointRead (owner + 34) 1 MapAssign.entry MapAssign.image.size
  /-- The frame contains the saved map argument. -/
  savedMap : readLE m (r 2 + 184) 8 = owner
  /-- The idle map has an allocated one-entry directory. -/
  mapHeader : readLE m (owner + 34) 1 = 0 ∧ readLE m (owner + 16) 8 = directory ∧
    readLE m (owner + 24) 8 = 1
  /-- The pre-toggle writing-byte read is outside the stack frame. -/
  writingFrame : DisjointRead (r 2) 168 (owner + 34) 1
  /-- The sole directory entry contains the preallocated table. -/
  directoryEntry : readLE m directory 8 = table
  /-- The allocated directory pointer is nonnil. -/
  directoryNonnil : directory ≠ 0
  /-- Each live read is outside the frame and writing-byte stores. -/
  safe : ∀ a n, (a, n) ∈ [(r 2 + 184, 8), (owner + 16, 8), (owner + 24, 8),
      (directory, 8)] →
    DisjointRead (r 2) 168 a n ∧ DisjointRead (owner + 34) 1 a n

private theorem read_selected (r : Nat → Word) (m : Memory) (owner a : Word) (n : Nat)
    (frameSafe : DisjointRead (r 2) 168 a n) (flagSafe : DisjointRead (owner + 34) 1 a n) :
    readLE (selectedMemory m (r 2) owner (r 10)) a n = readLE m a n := by
  exact (flagSafe.read_store _ _).trans
    ((frameSafe.storeField 88 8 (by decide)).read_store _ _)

/-- Starting at `runtime.mapassign +96`, the actual linked instructions save
the hash, set the writing byte, and load the table from the map's sole
directory entry. No allocation or insertion result is assumed. -/
theorem selects_first_table (r : Nat → Word) (m : Memory)
    (owner directory table : Word) (v : Input r m owner directory table) :
    Arrives ⟨MapAssign.entry + 96, r, m⟩ (fun s =>
      s.pc = MapAssign.entry + 282 ∧ s.regs 2 = r 2 ∧ s.regs 5 = table ∧
      s.regs 10 = r 10 ∧ s.regs 12 = owner ∧ s.regs 27 = r 27 ∧
      s.mem = selectedMemory m (r 2) owner (r 10)) := by
  let m1 := store64 m (r 2 + 88) (r 10)
  let out := selectedMemory m (r 2) owner (r 10)
  have c1 := v.code.afterStore 8 (r 10) (v.codeFrame.storeField 88 8 (by decide))
  have c2 : Text.Mapped MapAssign.entry MapAssign.image out :=
    c1.afterStore 1 1 v.codeFlag
  have mapSafe := v.safe (r 2 + 184) 8 (by simp)
  have flagSafe := v.writingFrame
  have dirSafe := v.safe (owner + 16) 8 (by simp)
  have lenSafe := v.safe (owner + 24) 8 (by simp)
  have entrySafe := v.safe directory 8 (by simp)
  symbol_step (MapAssign.entry, MapAssign.image, v.code) 96 2 (.sd 2 10 88)
  change Arrives ⟨_, _, m1⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c1) 98 2 (.load 12 2 8 184)
  erw [(mapSafe.1.storeField 88 8 (by decide)).read_store m (r 10), v.savedMap]
  symbol_step (MapAssign.entry, MapAssign.image, c1) 100 4 (.load 5 12 1 34)
  erw [(flagSafe.storeField 88 8 (by decide)).read_store m (r 10), v.mapHeader.1]
  symbol_step (MapAssign.entry, MapAssign.image, c1) 104 4 (.xori 5 5 1)
  symbol_step (MapAssign.entry, MapAssign.image, c1) 108 4 (.sb 12 5 34)
  change Arrives ⟨_, _, out⟩ _
  symbol_step (MapAssign.entry, MapAssign.image, c2) 112 4 (.load 5 12 8 16)
  erw [read_selected r m owner _ _ dirSafe.1 dirSafe.2, v.mapHeader.2.1]
  symbol_step (MapAssign.entry, MapAssign.image, c2) 116 4 (.bne 5 0 16)
  rw [ite_eq_left (bne_iff_ne.mpr v.directoryNonnil)]
  symbol_step (MapAssign.entry, MapAssign.image, c2) 132 4 (.load 5 12 8 24)
  erw [read_selected r m owner _ _ lenSafe.1 lenSafe.2, v.mapHeader.2.2]
  symbol_step (MapAssign.entry, MapAssign.image, c2) 136 4 (.bne 5 0 26)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 162 4 (.jal 0 80)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 242 4 (.load 5 12 8 24)
  erw [read_selected r m owner _ _ lenSafe.1 lenSafe.2, v.mapHeader.2.2]
  symbol_step (MapAssign.entry, MapAssign.image, c2) 246 2 (.addi 5 5 (-1))
  symbol_step (MapAssign.entry, MapAssign.image, c2) 248 4 (.bne 5 0 10)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 252 2 (.addi 5 0 0)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 254 4 (.jal 0 16)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 270 4 (.load 6 12 8 16)
  erw [read_selected r m owner _ _ dirSafe.1 dirSafe.2, v.mapHeader.2.1]
  symbol_step (MapAssign.entry, MapAssign.image, c2) 274 2 (.slli 5 5 3)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 276 2 (.add 5 5 6)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 278 4 (.load 5 5 8 0)
  simp only [show (0 : Word) <<< 3 = 0 by decide]
  rw [show (0 : Word) + directory = directory from BitVec.zero_add _]
  erw [read_selected r m owner _ _ entrySafe.1 entrySafe.2, v.directoryEntry]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignTableEntry
