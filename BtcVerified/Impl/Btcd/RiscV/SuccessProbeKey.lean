import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Impl.Btcd.RiscV.SuccessMapTargets
import BtcVerified.Impl.Btcd.RiscV.SuccessProbeData
import BtcVerified.Impl.Btcd.RiscV.SuccessEqual8Image
import Std.Tactic.BVDecide

/-!
  # Checking a candidate byte key in the linked Go map lookup

  For map[byte]struct{}, each two-byte slot starts with the key. The lookup
  uses the low candidate bit to select a slot and calls runtime.memequal8
  through the equality function in the linked key type.

  Checked claims:
  * The eight possible low lane bits select their respective inline keys.
  * The equality helper compares the actual bytes at both argument pointers.
  * Equal keys return the element pointer and true. Unequal keys clear the
    least set candidate bit and return to the candidate loop.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeKey

set_option maxRecDepth 8192

/-- High bit of the control byte for the selected lane. -/
def laneBit (i : Fin 8) : Word := (1 : Word) <<< (8 * i.val + 7)

/-- Address of the inline key in the linked two-byte slot. -/
def slot (group : Word) (i : Fin 8) : Word :=
  ProbeData.slotSize * BitVec.ofNat 64 i.val + 8 + group

/-- The remaining candidate bits after rejecting the lowest one. -/
def remaining (mask : Word) : Word := mask &&& (mask + (-1))

/-- Every nonzero mask confined to the control-byte high bits has a lowest
set bit in one of the eight slots. -/
theorem exists_lowest_lane (mask : Word) (nonzero : mask ≠ 0)
    (lanes : mask &&& ProbeData.highBits = mask) :
    ∃ i : Fin 8, (0 - mask) &&& mask = laneBit i := by
  let low := (0 - mask) &&& mask
  have cases : low = laneBit 0 ∨ low = laneBit 1 ∨ low = laneBit 2 ∨ low = laneBit 3 ∨
      low = laneBit 4 ∨ low = laneBit 5 ∨ low = laneBit 6 ∨ low = laneBit 7 := by
    change low = 0x80 ∨ low = 0x8000 ∨ low = 0x800000 ∨ low = 0x80000000 ∨
      low = 0x8000000000 ∨ low = 0x800000000000 ∨ low = 0x80000000000000 ∨
      low = 0x8000000000000000
    unfold low
    rw [BitVec.sub_eq_add_neg, show 0 + -mask = -mask from BitVec.zero_add _,
      BitVec.neg_eq_not_add mask]
    unfold ProbeData.highBits at lanes
    bv_decide
  rcases cases with h | h | h | h | h | h | h | h
  all_goals exact ⟨_, h⟩

/-- Rejecting a candidate toggles exactly the lowest set bit of the mask. -/
theorem remaining_eq_clear (mask : Word) :
    remaining mask = mask ^^^ ((0 - mask) &&& mask) := by
  unfold remaining
  rw [BitVec.sub_eq_add_neg, show 0 + -mask = -mask from BitVec.zero_add _,
      BitVec.neg_eq_not_add mask]
  bv_decide

/-- Each rejection strictly decreases every nonzero candidate mask. -/
theorem remaining_lt (mask : Word) (nonzero : mask ≠ 0) :
    (remaining mask).toNat < mask.toNat := by
  change (mask &&& (mask + (-1))) < mask
  bv_decide

/-- Rejecting a candidate preserves the restriction to control-byte high bits. -/
theorem remaining_high_bits (mask : Word) (lanes : mask &&& ProbeData.highBits = mask) :
    remaining mask &&& ProbeData.highBits = remaining mask := by
  unfold remaining
  rw [BitVec.and_assoc, BitVec.and_comm (mask + (-1)) ProbeData.highBits, ← BitVec.and_assoc, lanes]

/-- The candidate loop saves its mask and the address of the inline key. -/
def candidateMemory (r : Nat → Word) (m : Memory) (key : Word) : Memory :=
  store64 (store64 m (r 2 + 64) (r 12)) (r 2 + 80) key

private def index (i : Fin 8) : Word := (ProbeData.deBruijn * laneBit i) >>> 58

private theorem lane_lookup (i : Fin 8) (m : Memory)
    (table : Text.Mapped ProbeData.tableAddr ProbeData.table m) :
    (readLE m (index i + ProbeData.tableAddr) 1 >>> 3) = BitVec.ofNat 64 i.val := by
  have cert : ∀ j : Fin 8, (index j).toNat < ProbeData.table.size ∧
      (ProbeData.table[(index j).toNat]!.zeroExtend 64 >>> 3) = BitVec.ofNat 64 j.val := by decide
  have hit := table _ (cert i).1
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hit
  rw [readByte, BitVec.add_comm (index i), hit]
  exact (cert i).2

private theorem compare_bytes (a b : BitVec 8) :
    (if (a.zeroExtend 64 - b.zeroExtend 64).toNat < (1 : Word).toNat then (1 : Word) else 0) =
      (if a = b then 1 else 0) := by
  have eq : a.zeroExtend 64 - b.zeroExtend 64 = 0 ↔ a = b := by bv_decide
  change (if _ < 1 then _ else _) = _
  have zero (w : Word) : w.toNat = 0 ↔ w = 0 :=
    ⟨fun h => BitVec.eq_of_toNat_eq (y := 0) h, fun h => h ▸ rfl⟩
  simp only [Nat.lt_one_iff, zero, eq]

/-- The linked equality function retires its RET with one exactly when the two
pointed-to bytes agree. It preserves the stack pointer, goroutine and memory. -/
theorem returns_byte_equality (r : Nat → Word) (m : Memory)
    (code : Text.Mapped Equal8.entry Equal8.image m) (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨Equal8.entry, r, m⟩ (fun s => s.pc = r 1 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧
      s.regs 10 = (if m (r 10) = m (r 11) then 1 else 0) ∧ s.mem = m) := by
  symbol_step (Equal8.entry, Equal8.image, code) 0 4 (.load 5 10 1 0)
  symbol_step (Equal8.entry, Equal8.image, code) 4 4 (.load 6 11 1 0)
  symbol_step (Equal8.entry, Equal8.image, code) 8 4 (.sub 5 5 6)
  symbol_step (Equal8.entry, Equal8.image, code) 12 4 (.sltiu 10 5 1)
  apply retireReturn (Text.decodedStep (entry := Equal8.entry) (image := Equal8.image) (by decide)
    16 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ code)
    ((Text.readText (by decide) code 16 4 (by decide)).trans (by decide))
  refine ⟨by simpa [execute, reg, put] using aligned, rfl, rfl, ?_, rfl⟩
  change (if (readLE m (r 10) 1 - readLE m (r 11) 1).toNat < _ then _ else _) = _
  rw [readByte, readByte]
  exact compare_bytes ..

/-- On a retry the lookup reloads the table pointer, group mask, group offset,
hash tag and probe index from the frame. It also reloads the three control-word
constants from their linked addresses in the current memory. -/
def Reloaded (s : State) : Prop :=
  s.regs 5 = readLE s.mem (s.regs 2 + 88) 8 ∧ s.regs 6 = readLE s.mem (s.regs 2 + 72) 8 ∧
  s.regs 7 = readLE s.mem (s.regs 2 + 56) 8 ∧ s.regs 8 = readLE s.mem (s.regs 2 + 40) 8 ∧
  s.regs 11 = readLE s.mem (s.regs 2 + 48) 8 ∧ s.regs 13 = readLE s.mem ProbeData.onesAddr 8 ∧
  s.regs 14 = readLE s.mem ProbeData.highBitsAddr 8 ∧
  s.regs 16 = readLE s.mem ProbeData.negOnesAddr 8

private theorem retries (r : Nat → Word) (m : Memory)
    (code : Text.Mapped MapLookup.entry MapLookup.image m)
    (unequal : r 10 = 0) :
    Arrives ⟨MapLookup.entry + 536, r, m⟩ (fun s => s.pc = MapLookup.entry + 428 ∧ s.regs 2 = r 2 ∧
      s.regs 27 = r 27 ∧ s.regs 12 = remaining (readLE m (r 2 + 64) 8) ∧
      s.regs 9 = readLE m (r 2 + 112) 8 ∧ s.regs 10 = readLE m (r 2 + 128) 8 ∧
      s.mem = m ∧ Reloaded s) := by
  symbol_step (MapLookup.entry, MapLookup.image, code) 536 4 (.andi 5 10 255)
  rw [unequal]
  symbol_step (MapLookup.entry, MapLookup.image, code) 540 4 (.beq 5 0 (-162))
  symbol_step (MapLookup.entry, MapLookup.image, code) 378 2 (.load 15 2 8 64)
  symbol_step (MapLookup.entry, MapLookup.image, code) 380 4 (.addi 17 15 (-1))
  symbol_step (MapLookup.entry, MapLookup.image, code) 384 2 (.addi 0 0 0)
  symbol_step (MapLookup.entry, MapLookup.image, code) 386 4 (.band 12 15 17)
  symbol_step (MapLookup.entry, MapLookup.image, code) 390 2 (.load 5 2 8 88)
  symbol_step (MapLookup.entry, MapLookup.image, code) 392 2 (.load 6 2 8 72)
  symbol_step (MapLookup.entry, MapLookup.image, code) 394 2 (.load 7 2 8 56)
  symbol_step (MapLookup.entry, MapLookup.image, code) 396 2 (.load 8 2 8 40)
  symbol_step (MapLookup.entry, MapLookup.image, code) 398 2 (.load 9 2 8 112)
  symbol_step (MapLookup.entry, MapLookup.image, code) 400 2 (.load 10 2 8 128)
  symbol_step (MapLookup.entry, MapLookup.image, code) 402 2 (.load 11 2 8 48)
  symbol_step (MapLookup.entry, MapLookup.image, code) 404 4 (.auipc 13 0x648000)
  symbol_step (MapLookup.entry, MapLookup.image, code) 408 4 (.load 13 13 8 (-0x6fc))
  symbol_step (MapLookup.entry, MapLookup.image, code) 412 4 (.auipc 14 0x647000)
  symbol_step (MapLookup.entry, MapLookup.image, code) 416 4 (.load 14 14 8 0x174)
  symbol_step (MapLookup.entry, MapLookup.image, code) 420 4 (.auipc 16 0x648000)
  symbol_step (MapLookup.entry, MapLookup.image, code) 424 4 (.load 16 16 8 (-0x67c))
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem returns_hit (r : Nat → Word) (m : Memory)
    (code : Text.Mapped MapLookup.entry MapLookup.image m)
    (equal : r 10 = 1) (typePtr : readLE m (r 2 + 112) 8 = mapType)
    (element : readLE m (mapType + 96) 8 = ProbeData.elemOffset)
    (flags : readLE m (mapType + 104) 4 = ProbeData.typeFlags)
    (aligned : readLE m (r 2) 8 &&& ~~~1 = readLE m (r 2) 8) :
    Finishes ⟨MapLookup.entry + 536, r, m⟩ (fun s => s.pc = readLE m (r 2) 8 ∧
      s.regs 1 = readLE m (r 2) 8 ∧ s.regs 2 = r 2 + 104 ∧ s.regs 27 = r 27 ∧
      s.regs 10 = readLE m (r 2 + 80) 8 + ProbeData.elemOffset ∧ s.regs 11 = 1 ∧ s.mem = m) := by
  symbol_step (MapLookup.entry, MapLookup.image, code) 536 4 (.andi 5 10 255)
  rw [equal]
  symbol_step (MapLookup.entry, MapLookup.image, code) 540 4 (.beq 5 0 (-162))
  symbol_step (MapLookup.entry, MapLookup.image, code) 544 4 (.jal 0 32)
  symbol_step (MapLookup.entry, MapLookup.image, code) 576 2 (.load 5 2 8 112)
  rw [typePtr]
  symbol_step (MapLookup.entry, MapLookup.image, code) 578 4 (.load 6 5 8 96)
  rw [element]
  symbol_step (MapLookup.entry, MapLookup.image, code) 582 4 (.load 5 5 4 104)
  rw [flags]
  symbol_step (MapLookup.entry, MapLookup.image, code) 586 2 (.load 7 2 8 80)
  symbol_step (MapLookup.entry, MapLookup.image, code) 588 2 (.add 6 6 7)
  symbol_step (MapLookup.entry, MapLookup.image, code) 590 4 (.andi 5 5 8)
  symbol_step (MapLookup.entry, MapLookup.image, code) 594 4 (.beq 5 0 8)
  symbol_step (MapLookup.entry, MapLookup.image, code) 602 2 (.add 10 0 6)
  symbol_step (MapLookup.entry, MapLookup.image, code) 604 2 (.addi 11 0 1)
  symbol_step (MapLookup.entry, MapLookup.image, code) 606 2 (.load 1 2 8 0)
  symbol_step (MapLookup.entry, MapLookup.image, code) 608 4 (.addi 2 2 104)
  apply retireReturn (Text.decodedStep (entry := MapLookup.entry) (image := MapLookup.image)
    (by decide)
    612 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ code)
    ((Text.readText (by decide) code 612 4 (by decide)).trans (by decide))
  refine ⟨by simpa [execute, reg, put] using aligned, rfl, rfl, rfl, ?_, rfl, rfl⟩
  change 0 + (ProbeData.elemOffset + _) = _
  exact (BitVec.zero_add _).trans (BitVec.add_comm ..)

/-- The linked map type, equality descriptor, table and frame words at the
candidate-loop head. The two stack spills lie outside the code and live data. -/
structure Candidate (r : Nat → Word) (m : Memory) (group : Word) (i : Fin 8) : Prop where
  /-- The mask's lowest set bit belongs to this lane. -/
  low : (0 - r 12) &&& r 12 = laneBit i
  /-- The lookup carries the scanner's map type. -/
  typeReg : r 9 = mapType
  /-- The lookup has its linked instruction bytes. -/
  code : Text.Mapped MapLookup.entry MapLookup.image m
  /-- The key equality routine has its linked instruction bytes. -/
  equalCode : Text.Mapped Equal8.entry Equal8.image m
  /-- The writable lookup table contains its linked bytes. -/
  table : Text.Mapped ProbeData.tableAddr ProbeData.table m
  /-- The arithmetic constant is the one in the executable. -/
  multiplier : readLE m ProbeData.deBruijnAddr 8 = ProbeData.deBruijn
  /-- The frame holds the selected group pointer. -/
  groupPtr : readLE m (r 2 + 96) 8 = group
  /-- The frame holds the original map type. -/
  savedType : readLE m (r 2 + 112) 8 = mapType
  /-- The frame holds the original query pointer. -/
  savedQuery : readLE m (r 2 + 128) 8 = r 10
  /-- The caller return address is halfword aligned. -/
  aligned : readLE m (r 2) 8 &&& ~~~1 = readLE m (r 2) 8
  /-- The map's slots have the linked two-byte stride. -/
  stride : readLE m (mapType + 88) 8 = ProbeData.slotSize
  /-- Elements follow their key byte at the linked displacement. -/
  element : readLE m (mapType + 96) 8 = ProbeData.elemOffset
  /-- The map stores its keys and elements inline. -/
  flags : readLE m (mapType + 104) 4 = ProbeData.typeFlags
  /-- The map key is the linked byte type. -/
  keyType : readLE m (mapType + 48) 8 = ProbeData.keyType
  /-- The key type names the linked equality function descriptor. -/
  equalPtr : readLE m (ProbeData.keyType + 24) 8 = ProbeData.equalDescriptor
  /-- The descriptor names the one-byte equality routine. -/
  equalFn : readLE m ProbeData.equalDescriptor 8 = Equal8.entry
  /-- Both candidate spills preserve the live byte ranges. -/
  safe : ∀ (a : Word) (n : Nat), (a, n) ∈ [(MapLookup.entry, MapLookup.image.size),
    (Equal8.entry, Equal8.image.size), (ProbeData.tableAddr, ProbeData.table.size),
    (ProbeData.deBruijnAddr, 8), (mapType + 48, 8), (mapType + 88, 8),
    (mapType + 96, 8), (mapType + 104, 4), (ProbeData.keyType + 24, 8),
    (ProbeData.equalDescriptor, 8), (r 10, 1), (slot group i, 1)] →
    DisjointRead (r 2 + 64) 24 a n

private theorem firstSafe {sp a : Word} {n : Nat} (h : DisjointRead (sp + 64) 24 a n) :
    Apart (sp + 64) a n := fun j hj => Nat.le_trans (by decide : 8 ≤ 24) (h j hj)

private theorem secondSafe {sp a : Word} {n : Nat} (h : DisjointRead (sp + 64) 24 a n) :
    Apart (sp + 80) a n := by
  have apart := h.storeField 16 8 (by decide)
  rwa [BitVec.add_assoc] at apart

private theorem unchanged (r : Nat → Word) (m : Memory) (key a : Word) (n : Nat)
    (safe : DisjointRead (r 2 + 64) 24 a n) :
    readLE (candidateMemory r m key) a n = readLE m a n :=
  ((secondSafe safe).read_store _ _).trans ((firstSafe safe).read_store _ _)

private theorem stillMapped {base : Word} {bytes : Array (BitVec 8)}
    (r : Nat → Word) (m : Memory) (key : Word) (code : Text.Mapped base bytes m)
    (safe : DisjointRead (r 2 + 64) 24 base bytes.size) :
    Text.Mapped base bytes (candidateMemory r m key) :=
  (code.afterStore 8 (r 12) (firstSafe safe)).afterStore 8 key (secondSafe safe)

private theorem calls_equal (r : Nat → Word) (m : Memory) (group : Word) (i : Fin 8)
    (h : Candidate r m group i) :
    Arrives ⟨MapLookup.entry + 428, r, m⟩ (fun s => s.pc = Equal8.entry ∧
      s.regs 1 = MapLookup.entry + 536 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧
      s.regs 10 = r 10 ∧ s.regs 11 = slot group i ∧
      s.mem = candidateMemory r m (slot group i)) := by
  let first := store64 m (r 2 + 64) (r 12)
  have after := h.code.afterStore 8 (r 12) (firstSafe (h.safe _ _ (by simp)))
  have tab := h.table.afterStore 8 (r 12) (firstSafe (h.safe _ _ (by simp)))
  have done := stillMapped r m (slot group i) h.code (h.safe _ _ (by simp))
  have nonzero : r 12 ≠ 0 := by
    intro e
    have low := h.low
    rw [e] at low
    exact (show ∀ j : Fin 8, (0 - 0 : Word) &&& 0 ≠ laneBit j by decide) i low
  have loadGroup : readLE first (r 2 + 96) 8 = group :=
    (DisjointRead.read_field m (r 2) 64 96 (r 12) 8 8 (by decide)).trans h.groupPtr
  have word (a : Word) (n : Nat) (ha : DisjointRead (r 2 + 64) 24 a n) :
      readLE first a n = readLE m a n := (firstSafe ha).read_store ..
  symbol_step (MapLookup.entry, MapLookup.image, h.code) 428 4 (.beq 12 0 120)
  rw [ite_eq_right (fun eq => nonzero (eq_of_beq eq))]
  symbol_step (MapLookup.entry, MapLookup.image, h.code) 432 2 (.sd 2 12 64)
  symbol_step (MapLookup.entry, MapLookup.image, after) 434 2 (.load 15 9 8 88)
  rw [h.typeReg, show readLE first (mapType + 88) 8 = _ from
    (word _ _ (h.safe _ _ (by simp))).trans h.stride]
  symbol_step (MapLookup.entry, MapLookup.image, after) 436 2 (.load 17 2 8 96)
  rw [loadGroup]
  symbol_step (MapLookup.entry, MapLookup.image, after) 438 4 (.load 18 9 4 104)
  rw [h.typeReg, show readLE first (mapType + 104) 4 = _ from
    (word _ _ (h.safe _ _ (by simp))).trans h.flags]
  symbol_step (MapLookup.entry, MapLookup.image, after) 442 4 (.sub 19 0 12)
  symbol_step (MapLookup.entry, MapLookup.image, after) 446 4 (.band 19 19 12)
  rw [h.low]
  symbol_step (MapLookup.entry, MapLookup.image, after) 450 4 (.auipc 20 0x647000)
  symbol_step (MapLookup.entry, MapLookup.image, after) 454 4 (.load 20 20 8 0x3ce)
  rw [show MapLookup.entry + 450#64 + 0x647000 + 0x3ce = ProbeData.deBruijnAddr by decide,
    show readLE first ProbeData.deBruijnAddr 8 = _ from
    (word _ _ (h.safe _ _ (by simp))).trans h.multiplier]
  symbol_step (MapLookup.entry, MapLookup.image, after) 458 4 (.mul 19 20 19)
  symbol_step (MapLookup.entry, MapLookup.image, after) 462 4 (.srli 19 19 58)
  symbol_step (MapLookup.entry, MapLookup.image, after) 466 4 (.auipc 21 0xa77000)
  symbol_step (MapLookup.entry, MapLookup.image, after) 470 4 (.addi 21 21 0x57e)
  rw [show MapLookup.entry + 466#64 + 0xa77000 + 0x57e = ProbeData.tableAddr by decide]
  symbol_step (MapLookup.entry, MapLookup.image, after) 474 2 (.add 19 19 21)
  symbol_step (MapLookup.entry, MapLookup.image, after) 476 4 (.load 19 19 1 0)
  symbol_step (MapLookup.entry, MapLookup.image, after) 480 4 (.srli 19 19 3)
  have selected := lane_lookup i first tab
  unfold index at selected
  rw [show (readLE first (((ProbeData.deBruijn * laneBit i) >>> (58 : Nat)) + ProbeData.tableAddr) 1
    >>> (3 : Nat)) = _ from selected]
  symbol_step (MapLookup.entry, MapLookup.image, after) 484 4 (.mul 15 15 19)
  symbol_step (MapLookup.entry, MapLookup.image, after) 488 2 (.addi 15 15 8)
  symbol_step (MapLookup.entry, MapLookup.image, after) 490 2 (.addi 0 0 0)
  symbol_step (MapLookup.entry, MapLookup.image, after) 492 2 (.addi 0 0 0)
  symbol_step (MapLookup.entry, MapLookup.image, after) 494 2 (.addi 0 0 0)
  symbol_step (MapLookup.entry, MapLookup.image, after) 496 2 (.add 15 15 17)
  symbol_step (MapLookup.entry, MapLookup.image, after) 498 2 (.sd 2 15 80)
  symbol_step (MapLookup.entry, MapLookup.image, done) 500 4 (.andi 17 18 4)
  symbol_step (MapLookup.entry, MapLookup.image, done) 504 4 (.beq 17 0 12)
  symbol_step (MapLookup.entry, MapLookup.image, done) 516 2 (.add 17 0 15)
  symbol_step (MapLookup.entry, MapLookup.image, done) 518 4 (.load 5 9 8 48)
  rw [h.typeReg, show readLE (candidateMemory r m (slot group i)) (mapType + 48) 8 = _ from
    (unchanged _ _ _ _ _ (h.safe _ _ (by simp))).trans h.keyType]
  symbol_step (MapLookup.entry, MapLookup.image, done) 522 4 (.load 26 5 8 24)
  rw [show readLE (candidateMemory r m (slot group i)) (ProbeData.keyType + 24) 8 = _ from
    (unchanged _ _ _ _ _ (h.safe _ _ (by simp))).trans h.equalPtr]
  symbol_step (MapLookup.entry, MapLookup.image, done) 526 4 (.load 5 26 8 0)
  rw [show readLE (candidateMemory r m (slot group i)) ProbeData.equalDescriptor 8 = _ from
    (unchanged _ _ _ _ _ (h.safe _ _ (by simp))).trans h.equalFn]
  symbol_step (MapLookup.entry, MapLookup.image, done) 530 2 (.add 11 0 17)
  symbol_step (MapLookup.entry, MapLookup.image, done) 532 4 (.jalr 1 5 0)
  refine ⟨_, .refl, (show Equal8.entry &&& ~~~1 = Equal8.entry by decide),
    rfl, rfl, rfl, rfl, ?_, rfl⟩
  change 0 + (0 + slot group i) = _
  exact (BitVec.zero_add _).trans (BitVec.zero_add _)

private theorem compares (r : Nat → Word) (m : Memory) (group : Word) (i : Fin 8)
    (h : Candidate r m group i) :
    Arrives ⟨MapLookup.entry + 428, r, m⟩ (fun s => s.pc = MapLookup.entry + 536 ∧
      s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧
      s.regs 10 = (if m (r 10) = m (slot group i) then 1 else 0) ∧
      s.mem = candidateMemory r m (slot group i)) := by
  obtain ⟨⟨_, regs, _⟩, path, rfl, link, sp, g, query, key, rfl⟩ := calls_equal r m group i h
  dsimp only at link sp g query key
  apply Arrives.prepend path
  let saved := candidateMemory r m (slot group i)
  have code := stillMapped r m (slot group i) h.equalCode (h.safe _ _ (by simp))
  have aligned : regs 1 &&& ~~~1 = regs 1 := by rw [link]; decide
  obtain ⟨_, state, eqPath, _, ret, pc, stack, goroutine, result, mem⟩ :=
    returns_byte_equality regs saved code aligned
  have byte (a : Word) (safe : DisjointRead (r 2 + 64) 24 a 1) : saved a = m a := by
    have one := unchanged r m (slot group i) a 1 safe
    rw [readByte, readByte] at one
    simpa using congrArg (BitVec.truncate 8) one
  rw [query, key, byte _ (h.safe _ _ (by simp)), byte _ (h.safe _ _ (by simp))] at result
  exact ⟨state, eqPath.tail ret, pc.trans link, stack.trans sp, goroutine.trans g, result, mem⟩

/-- The lookup compares the query byte with the lowest candidate's inline key.
An equal key returns the element and true to the caller. A different key
reloads the probe registers and retries with the lowest candidate removed.
Both paths leave exactly the two candidate spills in memory. -/
theorem checks_candidate (r : Nat → Word) (m : Memory) (group : Word) (i : Fin 8)
    (h : Candidate r m group i) :
    if m (r 10) = m (slot group i) then
      Finishes ⟨MapLookup.entry + 428, r, m⟩ (fun s => s.pc = readLE m (r 2) 8 ∧
        s.regs 1 = readLE m (r 2) 8 ∧ s.regs 2 = r 2 + 104 ∧ s.regs 27 = r 27 ∧
        s.regs 10 = slot group i + ProbeData.elemOffset ∧ s.regs 11 = 1 ∧
        s.mem = candidateMemory r m (slot group i))
    else
      Arrives ⟨MapLookup.entry + 428, r, m⟩ (fun s => s.pc = MapLookup.entry + 428 ∧
        s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧ s.regs 12 = remaining (r 12) ∧
        s.regs 9 = mapType ∧ s.regs 10 = r 10 ∧ s.mem = candidateMemory r m (slot group i) ∧
        Reloaded s) := by
  obtain ⟨⟨_, regs, _⟩, path, rfl, sp, g, result, rfl⟩ := compares r m group i h
  dsimp only at sp g result
  let key := slot group i
  let saved := candidateMemory r m key
  have code := stillMapped r m key h.code (h.safe _ _ (by simp))
  have readType : readLE saved (regs 2 + 112) 8 = mapType := by
    rw [sp, show readLE saved (r 2 + 112) 8 = _ from unchanged r m key _ _
      (DisjointRead.atOffsets (r 2) (by decide))]
    exact h.savedType
  split
  next eq =>
    apply Finishes.prepend path
    rw [ite_eq_left eq] at result
    have ra : readLE saved (regs 2) 8 = readLE m (r 2) 8 := by
      rw [sp]
      apply unchanged
      have apart := DisjointRead.atOffsets (r 2) (dst := 64) (src := 0)
        (width := 24) (count := 8) (by decide)
      rwa [show r 2 + (0 : Word) = r 2 from BitVec.add_zero _] at apart
    have aligned : readLE saved (regs 2) 8 &&& ~~~1 = readLE saved (regs 2) 8 := by
      rw [ra]; exact h.aligned
    have stored : readLE saved (regs 2 + 80) 8 = key := by
      rw [sp]; exact readLE_store64 ..
    obtain ⟨before, after, p, ins, retired, pc, link, stack, goroutine, pointer, yes, mem⟩ :=
      returns_hit regs saved code result readType
        ((unchanged r m key _ _ (h.safe _ _ (by simp))).trans h.element)
        ((unchanged r m key _ _ (h.safe _ _ (by simp))).trans h.flags) aligned
    exact ⟨before, after, p, ins, retired, pc.trans ra, link.trans ra, stack.trans (sp ▸ rfl),
      goroutine.trans g, pointer.trans (stored ▸ rfl), yes, mem⟩
  next ne =>
    apply Arrives.prepend path
    rw [ite_eq_right ne] at result
    have mask : readLE saved (regs 2 + 64) 8 = r 12 := by
      rw [sp]
      exact (DisjointRead.read_field _ (r 2) 80 64 key 8 8 (by decide)).trans (readLE_store64 ..)
    have query : readLE saved (regs 2 + 128) 8 = r 10 := by
      rw [sp, show readLE saved (r 2 + 128) 8 = _ from unchanged r m key _ _
        (DisjointRead.atOffsets (r 2) (by decide))]
      exact h.savedQuery
    obtain ⟨state, p, pc, stack, goroutine, left, typePtr, queryPtr, mem, reloaded⟩ :=
      retries regs saved code result
    exact ⟨state, p, pc, stack.trans sp, goroutine.trans g, left.trans (congrArg remaining mask),
      typePtr.trans readType, queryPtr.trans query, mem, reloaded⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeKey
