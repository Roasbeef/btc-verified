import BtcVerified.Impl.Btcd.RiscV.Execution

/-!
  # Go heap representation at the RV64 function entry

  Every read is specified against the entry bytes. The one stack spill must
  be disjoint from those reads and the function text. Field offsets refer to
  the Go structs in the pinned Linux/riscv64 executable.

  Checked claims:
  * The spill preserves each represented read and every executable byte.
  * The original slice's sequence list remains readable after the spill.
-/

namespace BtcVerified.Impl.Btcd.RiscV

/-- Every byte of the read range lies outside the modular address range of a store. -/
def DisjointRead (store : Word) (size : Nat) (base : Word) (n : Nat) : Prop :=
  ∀ j, j < n → size ≤ (base + BitVec.ofNat 64 j - store).toNat

/-- A field of a disjoint range also lies outside the store. -/
theorem DisjointRead.field {store base : Word} {size n : Nat} (h : DisjointRead store size base n)
    (off width : Nat) (fits : off + width ≤ n) :
    DisjointRead store size (base + BitVec.ofNat 64 off) width := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (off + j) (by omega)

/-- Concrete disjoint field offsets give disjoint addresses in every instance of a struct. -/
theorem DisjointRead.atOffsets (p : Word) {dst src : Word} {width count : Nat}
    (h : ∀ i : Fin count, width ≤ (src + BitVec.ofNat 64 i.val - dst).toNat) :
    DisjointRead (p + dst) width (p + src) count := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm p, BitVec.add_sub_cancel]
  exact h ⟨i, hi⟩

/-- Writing a field of a disjoint store region also leaves the read region disjoint. -/
theorem DisjointRead.storeField {store base : Word} {size n : Nat}
    (h : DisjointRead store size base n) (off width : Nat) (fits : off + width ≤ size) :
    DisjointRead (store + BitVec.ofNat 64 off) width base n := by
  intro j hj
  let d := base + BitVec.ofNat 64 j - store
  have gap : size ≤ d.toNat := h j hj
  have bound : off < 2 ^ 64 := by have := d.isLt; omega
  have repr : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt bound
  rw [← BitVec.sub_sub]
  change width ≤ (d - BitVec.ofNat 64 off).toNat
  rw [BitVec.toNat_sub_of_le (show BitVec.ofNat 64 off ≤ d from
    (show (BitVec.ofNat 64 off).toNat ≤ d.toNat by omega)), repr]
  omega

/-- If the read avoids the store then the store's bytes also avoid the read region. -/
theorem DisjointRead.flip {store base : Word} {size n : Nat}
    (h : DisjointRead store size base n) : DisjointRead base n store size := by
  intro j hj
  by_contra! overlap
  have impossible := h _ overlap
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm base, BitVec.sub_add_cancel,
    BitVec.add_comm store, BitVec.add_sub_cancel] at impossible
  have bound : (BitVec.ofNat 64 j).toNat ≤ j := Nat.mod_le _ _
  omega

/-- The byte range starting at `a` lies outside the eight-byte stack spill. -/
abbrev Apart (spill a : Word) (n : Nat) := DisjointRead spill 8 a n

/-- A field contained in a disjoint byte range is disjoint from the same stack slot. -/
theorem Apart.field {spill base : Word} {size : Nat} (h : Apart spill base size)
    (off width : Nat) (fits : off + width ≤ size) :
    Apart spill (base + BitVec.ofNat 64 off) width := DisjointRead.field h off width fits

/-- Read a represented field whose bytes survive the entry spill. -/
def Cell (m : Memory) (spill a : Word) (n : Nat) (v : Word) : Prop :=
  a.toNat % n = 0 ∧ Apart spill a n ∧ readLE m a n = v

/-- A little-endian store preserves all bytes of a disjoint little-endian read. -/
theorem DisjointRead.read_store {store a : Word} {size n : Nat} (h : DisjointRead store size a n)
    (m : Memory) (v : Word) : readLE (storeLE size m store v) a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have unchanged : storeLE size m store v (a + BitVec.ofNat 64 n) = m (a + BitVec.ofNat 64 n) :=
      ite_eq_right (Nat.not_lt.mpr (h n (by omega)))
    rw [readLE, ih (fun j hj => h j (by omega)), unchanged]
    rfl

/-- Reading another field of a struct after a disjoint field store gives its old value. -/
theorem DisjointRead.read_field (m : Memory) (p dst src v : Word) (width n : Nat)
    (apart : ∀ i : Fin n, width ≤ (src + BitVec.ofNat 64 i.val - dst).toNat) :
    readLE (storeLE width m (p + dst) v) (p + src) n = readLE m (p + src) n :=
  (DisjointRead.atOffsets p apart).read_store m v

/-- Storing an eight-byte word leaves a disjoint little-endian read unchanged. -/
theorem read_after_spill (m : Memory) (spill a v : Word) (n : Nat) (h : Apart spill a n) :
    readLE (store64 m spill v) a n = readLE m a n := DisjointRead.read_store h m v

/-- After the entry spill a represented field still has its entry value. -/
theorem Cell.after {m : Memory} {spill a : Word} {n : Nat} {v : Word} (h : Cell m spill a n v)
    (stored : Word) : readLE (store64 m spill stored) a n = v :=
  (read_after_spill _ _ _ _ _ h.2.1).trans h.2.2

/-- A disjoint entry spill leaves every mapped instruction byte in place. -/
theorem Mapped.after {m : Memory} {spill : Word} (h : Mapped m)
    (apart : Apart spill entry image.size) (v : Word) : Mapped (store64 m spill v) := by
  exact Text.Mapped.afterStore h 8 v apart

/-- Each slot contains a pointer to a wire.TxIn with the corresponding sequence. -/
def Slots (m : Memory) (cursor : Word) : List (BitVec 32) → Prop
  | [] => True
  | x :: xs => readLE m (readLE m cursor 8 + 88) 4 = x.zeroExtend 64 ∧ Slots m (cursor + 8) xs

/-- The entry representation requires each slot and sequence load to be disjoint
from the scratch slot. Input pointers may repeat. -/
def InputCells (m : Memory) (spill cursor : Word) : List (BitVec 32) → Prop
  | [] => True
  | x :: xs => ∃ p, Cell m spill cursor 8 p ∧ Cell m spill (p + 88) 4 (x.zeroExtend 64) ∧
      InputCells m spill (cursor + 8) xs

/-- The spill preserves the entire list represented by the input pointer array. -/
theorem InputCells.after {m : Memory} {spill cursor : Word} {xs : List (BitVec 32)}
    (h : InputCells m spill cursor xs) (v : Word) : Slots (store64 m spill v) cursor xs := by
  induction xs generalizing cursor with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨p, hp, hx, tail⟩ := h
    exact ⟨by rw [hp.after v, hx.after v], ih tail⟩

/-- The entry bytes contain the Go wrapper, wire message and ordered input
pointers. The signed machine length represents the size of that list. -/
structure Heap (m : Memory) (spill tx : Word) (lock : BitVec 32)
    (xs : List (BitVec 32)) where
  /-- The caller supplies a naturally aligned eight-byte argument slot. -/
  spillAligned : spill.toNat % 8 = 0
  /-- Address of the wire message held by btcutil.Tx. -/
  msg : Word
  /-- Address of the first slot of the input slice. -/
  dataPtr : Word
  /-- Signed machine length of the slice. -/
  count : Word
  /-- The wrapper's first field points to its wire message. -/
  wrapper : Cell m spill tx 8 msg
  /-- The wire lock time is an unsigned four-byte field. -/
  lockTime : Cell m spill (msg + 56) 4 (lock.zeroExtend 64)
  /-- The slice header contains the backing array pointer. -/
  dataField : Cell m spill (msg + 8) 8 dataPtr
  /-- The slice header contains the signed length. -/
  lenField : Cell m spill (msg + 16) 8 count
  /-- The length denotes exactly the number of represented inputs. -/
  length_eq : count.toInt = (xs.length : Int)
  /-- Every sequence pointer and field is readable in slice order. -/
  inputs : InputCells m spill dataPtr xs

end BtcVerified.Impl.Btcd.RiscV
