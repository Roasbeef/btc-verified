import BtcVerified.Impl.Btcd.RiscV.OpcodeTable
import BtcVerified.Impl.Btcd.RiscV.Tokenizer

/-!
  # Looking up the current Script opcode in the linked executable

  The tokenizer recovers the package pointer with a PC-relative load, bounds
  checks its cursor, and uses the script byte to index 40-byte Go records.
  The mapped table consists of the length fields extracted from the ELF.

  Checked claims:
  * From a live entry the only memory effects through lookup are the frame
    spill and four-byte ordinal increment.
  * The linked lookup reads the represented script byte and the corresponding
    record's width, and branches according to the independent token framing.
-/

namespace BtcVerified.Impl.Btcd.RiscV.Tokenizer

set_option maxRecDepth 8192

/-- Address of the package's initialized pointer to the Go opcode array. -/
def tableSlot : Word := 0xaf75a0

/-- The Go tokenizer represents a script slice and its current nonnegative cursor.
The 32-bit signed cursor and 64-bit slice length are those read by the linked code. -/
structure ScriptView (m : Memory) (tok data : Word) (bytes : List UInt8) (pos : Nat) : Prop where
  /-- The slice header points at the script's backing bytes. -/
  basePtr : readLE m tok 8 = data
  /-- The slice length contains the byte count. -/
  size : readLE m (tok + 8) 8 = BitVec.ofNat 64 bytes.length
  /-- The Go signed offset represents the list index. -/
  cursor : signed32 (readLE m (tok + 28) 4) = (pos : Int)
  /-- The live backing store contains all script bytes in their original order. -/
  contents : ∀ (i : Nat) (hi : i < bytes.length),
    m (data + BitVec.ofNat 64 i) = bytes[i].toBitVec

/-- After the width branch the code has the address of the selected record,
its length word, the original slice and cursor, and the caller's other registers. -/
def AtWidthBranch (r : Nat → Word) (m : Memory) (data : Word) (pos size : Nat) (op : UInt8)
    (s : State) : Prop :=
  s.pc = (if OpcodeTable.width op = 1 then entry + 136 else entry + 206) ∧
  s.mem = m ∧ s.regs 5 = OpcodeTable.record op ∧ s.regs 6 = BitVec.ofNat 64 pos ∧
  s.regs 7 = BitVec.ofNat 64 size ∧ s.regs 8 = BitVec.ofNat 64 pos ∧ s.regs 9 = data ∧
  s.regs 12 = OpcodeTable.width op ∧ s.regs 13 = OpcodeTable.width op + (-1) ∧
  ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 12 → i ≠ 13 → s.regs i = r i

/-- From the opcode lookup PC, a represented in-range byte selects its linked record
and the framing specified by the Lean parser. This block leaves memory unchanged. -/
theorem lookup_selects_width (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (inRange : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (mapped : Text.Mapped entry image m) (view : ScriptView m (r 10) data bytes pos)
    (slot : readLE m tableSlot 8 = OpcodeTable.base) (table : OpcodeTable.Mapped m) :
    Arrives ⟨entry + 78, r, m⟩ (AtWidthBranch r m data pos bytes.length bytes[pos]) := by
  let op := bytes[pos]
  have pcRel : entry + BitVec.ofNat 64 78 + 0x822000 + (-0x74e) = tableSlot := by decide
  have cursor : ((readLE m (r 10 + 28) 4).truncate 32).signExtend 64 = BitVec.ofNat 64 pos := by
    have h : ((readLE m (r 10 + 28) 4).truncate 32).toInt = (pos : Int) := view.cursor
    rw [BitVec.signExtend, h, BitVec.ofInt_natCast]
  have bound : ¬(BitVec.ofNat 64 bytes.length).toNat ≤ (BitVec.ofNat 64 pos).toNat := by
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (lt_trans inRange fit)] using Nat.not_le.mpr inRange
  have byte : readLE m (data + BitVec.ofNat 64 pos) 1 = op.toBitVec.zeroExtend 64 := by
    rw [readByte, view.contents pos inRange]
  token_step 78 4 (.auipc 5 0x822000)
  token_step 82 4 (.load 5 5 8 (-0x74e))
  rw [pcRel, slot]
  token_step 86 4 (.lb 0 5 0)
  token_step 90 4 (.lw 6 10 28)
  rw [cursor]
  token_step 94 4 (.load 7 10 8 8)
  rw [view.size]
  token_step 98 2 (.add 8 0 6)
  token_step 100 4 (.bgeu 8 7 1302)
  rw [show (0 : Word) + BitVec.ofNat 64 pos = BitVec.ofNat 64 pos from BitVec.zero_add _]
  simp only [decide_eq_true_eq]
  rw [ite_eq_right bound]
  token_step 104 2 (.load 9 10 8 0)
  rw [view.basePtr]
  token_step 106 4 (.add 12 9 8)
  token_step 110 4 (.load 12 12 1 0)
  rw [byte]
  token_step 114 4 (.addi 13 0 40)
  token_step 118 4 (.mul 12 12 13)
  token_step 122 2 (.add 5 5 12)
  token_step 124 4 (.load 12 5 8 24)
  have width : readLE m (OpcodeTable.base + op.toBitVec.zeroExtend 64 * (0 + 40) + 24) 8 =
      OpcodeTable.width op := (table op).trans (OpcodeTable.width_eq op)
  rw [width]
  token_step 128 4 (.addi 13 12 (-1))
  token_step 132 4 (.bne 13 0 74)
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have eq : OpcodeTable.width op + (-1) = 0 ↔ OpcodeTable.width op = 1 := by
      rw [BitVec.add_neg_eq_sub, BitVec.sub_eq_iff_eq_add]
      rfl
    by_cases h : OpcodeTable.width op = 1
    · rw [ite_eq_left h, ite_eq_right (fun h' => (bne_iff_ne.mp h') (eq.mpr h))]
      rfl
    · rw [ite_eq_right h, ite_eq_left (bne_iff_ne.mpr (fun h' => h (eq.mp h')))]
      rfl
  · intro i h5 h6 h7 h8 h9 h12 h13
    simp [put_apply, h5, h6, h7, h8, h9, h12, h13]

/-- The frame spill and ordinal update made before the opcode lookup. -/
def ordinalMemory (r : Nat → Word) (m : Memory) : Memory :=
  storeLE 4 (store64 m (frame (r 2)) (r 1)) (r 10 + 32)
    (((readLE m (r 10 + 32) 4).truncate 32).signExtend 64 + 1)

/-- A memory region lies outside both stores made by the live entry path. -/
def OutsideStores (r : Nat → Word) (addr : Word) (n : Nat) : Prop :=
  Apart (frame (r 2)) addr n ∧ DisjointRead (r 10 + 32) 4 addr n

private theorem readOrdinal {r : Nat → Word} {addr : Word} {n : Nat}
    (h : OutsideStores r addr n) (m : Memory) : readLE (ordinalMemory r m) addr n =
    readLE m addr n := (h.2.read_store _ _).trans (h.1.read_store _ _)

private theorem beforeOrdinal (tok : Word) : DisjointRead (tok + 32) 4 tok 32 := by
  intro j hj
  rw [← BitVec.sub_sub, BitVec.add_comm tok, BitVec.add_sub_cancel]
  have bound : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have lt : BitVec.ofNat 64 j < 32 := by
    change (BitVec.ofNat 64 j).toNat < 32
    omega
  rw [BitVec.toNat_sub_of_lt lt, bound]
  change 4 ≤ 2 ^ 64 - (32 - j)
  omega

/-- A represented live call reaches its opcode's width branch from the function
entry. The frame spill and incremented ordinal are its only memory effects. -/
theorem entry_selects_width (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (inRange : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (mapped : Text.Mapped entry image m) (view : ScriptView m (r 10) data bytes pos)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2 + (-40)).toNat)
    (live : ¬Stopped m (r 10)) (object : Apart (frame (r 2)) (r 10) 88)
    (code : OutsideStores r entry image.size) (backing : OutsideStores r data bytes.length)
    (slot : readLE m tableSlot 8 = OpcodeTable.base) (slotSafe : OutsideStores r tableSlot 8)
    (table : OpcodeTable.Mapped m)
    (records : ∀ op, OutsideStores r (OpcodeTable.record op + 24) 8) :
    Arrives ⟨entry, r, m⟩ (fun s =>
      AtWidthBranch (put r 2 (frame (r 2))) (ordinalMemory r m) data pos bytes.length bytes[pos] s ∧
      (readLE s.mem (r 10 + 32) 4).truncate 32 = (readLE m (r 10 + 32) 4).truncate 32 + 1) := by
  obtain ⟨⟨pc, regs, mem⟩, firstSteps, rfl, rfl, ordinal, sp, kept⟩ :=
    advances_ordinal_before_lookup r m mapped stack code.1 object live
  have tok : regs 10 = r 10 := kept 10 (by decide) (by decide) (by decide) (by decide)
  have prefixField (off n : Nat) (fits : off + n ≤ 32) :
      OutsideStores r (r 10 + BitVec.ofNat 64 off) n :=
    ⟨object.field off n (by omega), (beforeOrdinal _).field off n fits⟩
  have afterView : ScriptView (ordinalMemory r m) (regs 10) data bytes pos := by
    rw [tok]
    have start : OutsideStores r (r 10) 8 := by
      simpa only [show r 10 + BitVec.ofNat 64 0 = r 10 from BitVec.add_zero _] using
        prefixField 0 8 (by decide)
    refine ⟨(readOrdinal start m).trans view.basePtr,
      (readOrdinal (prefixField 8 8 (by decide)) m).trans view.size, ?_, ?_⟩
    · rw [show readLE (ordinalMemory r m) (r 10 + 28) 4 = _ from
        readOrdinal (prefixField 28 4 (by decide)) m]
      exact view.cursor
    · intro i hi
      exact (ite_eq_right (Nat.not_lt.mpr (backing.2 i hi))).trans
        ((ite_eq_right (Nat.not_lt.mpr (backing.1 i hi))).trans (view.contents i hi))
  obtain ⟨s, tail, pc, same, h5, h6, h7, h8, h9, h12, h13, rest⟩ :=
    lookup_selects_width regs (ordinalMemory r m) data bytes pos inRange fit
      ((mapped.afterStore 8 (r 1) code.1).afterStore 4 _ code.2) afterView
      ((readOrdinal slotSafe m).trans slot)
      (fun op => (readOrdinal (records op) m).trans (table op))
  refine ⟨s, firstSteps.trans tail, ⟨pc, same, h5, h6, h7, h8, h9, h12, h13, ?_⟩, ?_⟩
  · intro i h5 h6 h7 h8 h9 h12 h13
    rw [rest i h5 h6 h7 h8 h9 h12 h13]
    by_cases h : i = 2
    · subst i
      exact sp
    · simpa [put_apply, h] using kept i h h5 h6 h7
  · rw [same]
    exact ordinal

end BtcVerified.Impl.Btcd.RiscV.Tokenizer
