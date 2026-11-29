import BtcVerified.Impl.Btcd.RiscV.Instruction
import Mathlib.Logic.Relation
import Mathlib.Tactic.IntervalCases

/-!
  # RV64 user-mode architectural steps

  Instruction fetch and data loads use the same byte-addressed memory. This
  fragment models successful accesses to ordinary mapped RAM with no external
  writes, traps or interrupts. Loads and addresses use 64-bit modular arithmetic.
-/

namespace BtcVerified.Impl.Btcd.RiscV

/-- Little-endian byte-addressed memory for a single hart. -/
abbrev Memory := Word → BitVec 8

/-- The PC, integer registers and memory at an instruction boundary. -/
structure State where
  /-- Virtual address of the next instruction. -/
  pc : Word
  /-- Integer register storage, indexed by the decoded register number. -/
  regs : Nat → Word
  /-- Shared byte memory for instruction fetch, loads and stores. -/
  mem : Memory

/-- Assemble consecutive bytes into a zero-extended word, least significant first. -/
def readLE (m : Memory) (a : Word) : Nat → Word
  | 0 => 0
  | n + 1 => readLE m a n ||| ((m (a + BitVec.ofNat 64 n)).zeroExtend 64 <<< (8*n))

/-- Reading one byte zero-extends it to a machine word. -/
theorem readByte (m : Memory) (a : Word) : readLE m a 1 = (m a).zeroExtend 64 := by
  change 0 ||| (m (a + 0)).zeroExtend 64 <<< 0 = _
  rw [show a + 0 = a from BitVec.add_zero _]
  simp

/-- Store the low `n` bytes of a register at a virtual address in little-endian order. -/
def storeLE (n : Nat) (m : Memory) (a v : Word) : Memory := fun p =>
  let off := (p - a).toNat
  if off < n then (v >>> (8*off)).truncate 8 else m p

/-- Store all eight bytes of an RV64 register. -/
abbrev store64 := storeLE 8

/-- Writing the same word twice to the same address has the same memory effect as one write. -/
theorem store64_twice (m : Memory) (a v : Word) :
    store64 (store64 m a v) a v = store64 m a v := by
  funext p
  by_cases h : (p - a).toNat < 8 <;> simp only [store64, storeLE, h, ↓reduceIte]

/-- Loading a full word at its store address reconstructs all 64 original bits. -/
theorem readLE_store64 (m : Memory) (a v : Word) : readLE (store64 m a v) a 8 = v := by
  have addr (i : Nat) : (a + BitVec.ofNat 64 i - a) = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, store64, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- Loading four bytes from the address of a word store recovers its low 32 bits. -/
theorem readLE_store32 (m : Memory) (a v : Word) :
    (readLE (storeLE 4 m a v) a 4).truncate 32 = v.truncate 32 := by
  have addr (i : Nat) : (a + BitVec.ofNat 64 i - a) = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- Register zero always reads as zero. -/
def reg (r : Nat → Word) (i : Nat) : Word := if i = 0 then 0 else r i

/-- A write to register zero is discarded. -/
def put (r : Nat → Word) (i : Nat) (v : Word) : Nat → Word :=
  if i = 0 then r else fun j => if j = i then v else r j

/-- Reading a register after a write observes the new value only at its nonzero index. -/
theorem put_apply (r : Nat → Word) (d : Nat) (v : Word) (i : Nat) :
    put r d v i = if d = 0 then r i else if i = d then v else r i := by
  unfold put
  split <;> rfl

/-- Execute one decoded integer instruction with its original instruction length. -/
def execute (op : Instruction) (width : Nat) (s : State) : State :=
  let next := s.pc + BitVec.ofNat 64 width
  let r := reg s.regs
  let set := fun i v => { s with pc := next, regs := put s.regs i v }
  let branch := fun (take : Bool) disp => { s with pc := if take then s.pc + disp else next }
  match op with
  | .addi d a v => set d (r a + v)
  | .addiw d a v => set d (((r a + v).truncate 32).signExtend 64)
  | .auipc d v => set d (s.pc + v)
  | .sub d a b => set d (r a - r b)
  | .mul d a b => set d (r a * r b)
  | .mulhu d a b => set d ((((r a).zeroExtend 128 * (r b).zeroExtend 128) >>> 64).truncate 64)
  | .lb d a v => set d ((s.mem (r a + v)).signExtend 64)
  | .lui d v => set d v
  | .add d a b => set d (r a + r b)
  | .andi d a v => set d (r a &&& v)
  | .xori d a v => set d (r a ^^^ v)
  | .sltiu d a v => set d (if (r a).toNat < v.toNat then 1 else 0)
  | .band d a b => set d (r a &&& r b)
  | .bor d a b => set d (r a ||| r b)
  | .bxor d a b => set d (r a ^^^ r b)
  | .slli d a n => set d (r a <<< n)
  | .srli d a n => set d (r a >>> n)
  | .srai d a n => set d ((r a).sshiftRight n)
  | .srl d a b => set d (r a >>> ((r b) &&& 63).toNat)
  | .load d a n v => set d (readLE s.mem (r a + v) n)
  | .lw d a v => set d (((readLE s.mem (r a + v) 4).truncate 32).signExtend 64)
  | .sb a b v => { s with pc := next, mem := storeLE 1 s.mem (r a + v) (r b) }
  | .sh a b v => { s with pc := next, mem := storeLE 2 s.mem (r a + v) (r b) }
  | .sw a b v => { s with pc := next, mem := storeLE 4 s.mem (r a + v) (r b) }
  | .sd a b v => { s with pc := next, mem := store64 s.mem (r a + v) (r b) }
  | .beq a b v => branch (r a == r b) v
  | .bne a b v => branch (r a != r b) v
  | .bltu a b v => branch (decide ((r a).toNat < (r b).toNat)) v
  | .blt a b v => branch (decide ((r a).toInt < (r b).toInt)) v
  | .bge a b v => branch (decide ((r b).toInt ≤ (r a).toInt)) v
  | .bgeu a b v => branch (decide ((r b).toNat ≤ (r a).toNat)) v
  | .jal d v => { s with pc := s.pc + v, regs := put s.regs d next }
  | .jalr d a v => { s with pc := (r a + v) &&& ~~~1, regs := put s.regs d next }

/-- Fetch instruction parcels at the PC and take one architectural step. -/
def step (s : State) : Option State :=
  let h := (readLE s.mem s.pc 2).toNat
  if h % 4 = 3 then (decode32 (readLE s.mem s.pc 4).toNat).map (execute · 4 s)
  else (decode16 h).map (execute · 2 s)

/-- Finite, possibly empty execution through successful instruction steps. -/
abbrev Reaches := Relation.ReflTransGen (fun s t => step s = some t)

end BtcVerified.Impl.Btcd.RiscV
