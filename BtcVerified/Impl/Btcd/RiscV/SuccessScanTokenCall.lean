import BtcVerified.Impl.Btcd.RiscV.SuccessMapCall
import BtcVerified.Impl.Btcd.RiscV.SuccessScanEmpty
import BtcVerified.Impl.Btcd.RiscV.TokenizerOneByte

/-!
  # From scanner entry to the first opcode membership lookup

  The linked scanner passes its local v0 tokenizer to Next. For a one-byte opcode,
  Next installs the selected record pointer in the tokenizer. The scanner reads the
  record's first byte and passes a stack copy to runtime.mapaccess2. The ELF extractor
  checks the opcode byte at offset zero in each of the 256 records.

  Checked claims:
  * On the disabled-barrier path, a represented nonempty script beginning with a
    one-byte opcode reaches the real lookup entry with that opcode as its key.
  * The scanner preserves the original slice header, caller link, goroutine and
    reads outside its combined frames. The tokenizer has consumed exactly one byte.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan

set_option maxRecDepth 8192

/-- At scanner entry the first opcode has a one-byte encoding, the original slice
contains the script, and the live code, table and runtime metadata survive the frame writes. -/
structure FirstTokenInput (r : Nat → Word) (m : Memory) (op : UInt8)
    (tail : List UInt8) : Prop where
  /-- The linked scanner is mapped outside the frames. -/
  scan : Text.Mapped entry image m ∧ OutsideFrames (r 2) entry image.size
  /-- The linked constructor is mapped outside the frames. -/
  ctor : Text.Mapped Constructor.entry Constructor.image m ∧
    OutsideFrames (r 2) Constructor.entry Constructor.image.size
  /-- The linked tokenizer is mapped outside the frames. -/
  next : Text.Mapped Tokenizer.entry Tokenizer.image m ∧
    OutsideFrames (r 2) Tokenizer.entry Tokenizer.image.size
  /-- The lookup trampoline is mapped outside the frames. -/
  thunk : Text.Mapped MapThunk.entry MapThunk.image m ∧
    OutsideFrames (r 2) MapThunk.entry MapThunk.image.size
  /-- The stack margin admits each fast-path guard check. -/
  room : (readLE m (r 27 + 16) 8).toNat + 272 < (r 2).toNat
  /-- The stack guard lives outside the frames. -/
  guardSafe : OutsideFrames (r 2) (r 27 + 16) 8
  /-- The slice length counts the represented bytes. -/
  length : r 11 = BitVec.ofNat 64 (op :: tail).length
  /-- The list length fits the signed tokenizer length comparison. -/
  fits : (op :: tail).length < 2 ^ 31
  /-- The backing memory contains the script in order. -/
  contents : ∀ i (hi : i < (op :: tail).length),
    m (r 10 + BitVec.ofNat 64 i) = (op :: tail)[i].toBitVec
  /-- The script backing array lies outside the frames. -/
  backing : OutsideFrames (r 2) (r 10) (op :: tail).length
  /-- The opcode table pointer is readable outside the frames. -/
  slot : readLE m Tokenizer.tableSlot 8 = OpcodeTable.base ∧
    OutsideFrames (r 2) Tokenizer.tableSlot 8
  /-- All 256 live width fields contain the linked table values. -/
  table : OpcodeTable.Mapped m
  /-- The width fields lie outside the frames. -/
  widthsSafe : ∀ b, OutsideFrames (r 2) (OpcodeTable.record b + 24) 8
  /-- The selected live record carries its authenticated opcode byte. -/
  record : m (OpcodeTable.record op) = op.toBitVec ∧
    OutsideFrames (r 2) (OpcodeTable.record op) 1
  /-- The write barrier is disabled and the flag lies outside the frames. -/
  disabled : readLE m Tokenizer.barrierFlag 4 = 0 ∧ OutsideFrames (r 2) Tokenizer.barrierFlag 4
  /-- The initialized map variable lies outside the frames. -/
  mapSafe : OutsideFrames (r 2) mapSlot 8
  /-- The independent opcode classification assigns width one. -/
  one : OpcodeTable.width op = 1

private theorem byteOfRead {m n : Memory} {a : Word}
    (h : readLE m a 1 = readLE n a 1) : m a = n a := by
  rw [readByte, readByte] at h
  simpa using congrArg (BitVec.truncate 8) h

private theorem objectArea {sp a : Word} {n : Nat} (safe : OutsideFrames sp a n) :
    DisjointRead (frame sp + 48) 88 a n := by
  simpa [Constructor.frame, frame, BitVec.add_assoc] using safe.storeField 224 88 (by decide)

private theorem keyArea {sp a : Word} {n : Nat} (safe : OutsideFrames sp a n) :
    DisjointRead (frame sp + 47) 1 a n := by
  simpa [Constructor.frame, frame, BitVec.add_assoc] using safe.storeField 223 1 (by decide)

private def afterOne (args : Nat → Word) (m : Memory) (op : UInt8) : Memory :=
  Tokenizer.publishOne (Tokenizer.advanceCursor (Tokenizer.ordinalMemory args m) (args 10) 0)
    (args 10) (OpcodeTable.record op)

private theorem readOne {args : Nat → Word} (m : Memory) (op : UInt8) (a : Word) (n : Nat)
    (spill : Apart (Tokenizer.frame (args 2)) a n)
    (safe : DisjointRead (args 10 + 28) 44 a n) :
    readLE (afterOne args m op) a n = readLE m a n := by
  have part (off size : Nat) (fits : off + size ≤ 44) :
      DisjointRead (args 10 + (28 + BitVec.ofNat 64 off)) size a n := by
    simpa only [BitVec.add_assoc] using safe.storeField off size fits
  exact ((part 20 8 (by decide)).read_store _ _).trans <|
    ((part 36 8 (by decide)).read_store _ _).trans <|
    ((part 28 8 (by decide)).read_store _ _).trans <|
    ((part 12 8 (by decide)).read_store _ _).trans <|
    ((part 0 4 (by decide)).read_store _ _).trans <|
    ((part 4 4 (by decide)).read_store _ _).trans (spill.read_store _ _)

/-- The first lookup receives the original opcode, linked type and live map. The
scanner retains its caller frame and its tokenizer retains the input slice at cursor one. -/
def FirstMapCall (r : Nat → Word) (m : Memory) (op : UInt8) (s : State) : Prop :=
  let base := frame (r 2)
  let tok := base + 48
  s.pc = mapEntry ∧ s.regs 1 = entry + 226 ∧ s.regs 2 = base ∧ s.regs 27 = r 27 ∧
    s.regs 10 = mapType ∧ s.regs 11 = readLE m mapSlot 8 ∧ s.regs 12 = base + 47 ∧
    s.mem (s.regs 12) = op.toBitVec ∧ readLE s.mem base 8 = r 1 ∧
    readLE s.mem tok 8 = r 10 ∧ readLE s.mem (tok + 8) 8 = r 11 ∧
    readLE s.mem (tok + 16) 8 = r 12 ∧ Tokenizer.signed32 (readLE s.mem (tok + 28) 4) = 1 ∧
    (readLE s.mem (tok + 32) 4).truncate 32 = 0 ∧
    readLE s.mem (tok + 40) 8 = OpcodeTable.record op ∧
    Protects (r 2) m s.mem

private theorem runNext (r args : Nat → Word) (m packed : Memory) (op : UInt8) (tail : List UInt8)
    (v : FirstTokenInput r m op tail) (h : FirstNext r m ⟨Tokenizer.entry, args, packed⟩) :
    Finishes ⟨Tokenizer.entry, args, packed⟩ (Tokenizer.ReturnedOne args packed 0 op) := by
  obtain ⟨_, link, stack, receiver, g, ptr, len, _, pos, empty, _, keep⟩ := h
  dsimp only at link stack receiver g ptr len pos empty keep
  let bytes := op :: tail
  have readByteAt (i : Nat) (hi : i < bytes.length) :
      packed (r 10 + BitVec.ofNat 64 i) = bytes[i].toBitVec :=
    (byteOfRead (keep _ _ (v.backing.field i 1 hi))).trans (v.contents i hi)
  have view : Tokenizer.ScriptView packed (args 10) (r 10) bytes 0 :=
    ⟨ptr, len.trans v.length, pos.2.1 ▸ rfl, readByteAt⟩
  have room : (readLE packed (args 27 + 16) 8).toNat < (args 2 + (-40)).toNat := by
    rw [g, keep _ _ v.guardSafe, stack, frame, BitVec.add_assoc]
    change _ < (r 2 + (-264)).toNat
    rw [BitVec.add_neg_eq_sub]
    exact stackGuard v.room 264 (by decide)
  have signedLen : Tokenizer.signed32 (readLE packed (args 10 + 8) 8) = (bytes.length : Int) := by
    rw [len, v.length]
    unfold Tokenizer.signed32
    rw [BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.ofInt_natCast]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> have := v.fits <;> omega
  have live : ¬Tokenizer.Stopped packed (args 10) := by
    rw [Tokenizer.stopped_iff_error_or_empty packed (args 10) bytes 0 signedLen view.cursor]
    rw [empty.2.2.2.2.1]
    simp [bytes]
  have object : Apart (Tokenizer.frame (args 2)) (args 10) 88 := by
    rw [stack, receiver]
    exact DisjointRead.atOffsets (frame (r 2)) (dst := -168) (src := 48) (by decide +kernel)
  have stores (a : Word) (n : Nat) (safe : OutsideFrames (r 2) a n) :
      Tokenizer.OutsideStores args a n := by
    constructor
    · rw [stack]
      exact nextSlot safe
    · rw [receiver]
      exact (objectArea safe).storeField 32 4 (by decide)
  have noObject (a : Word) (n : Nat) (safe : OutsideFrames (r 2) a n) :
      DisjointRead (args 10) 88 a n := receiver ▸ objectArea safe
  have table : OpcodeTable.Mapped packed := fun b => (keep _ _ (v.widthsSafe b)).trans (v.table b)
  have aligned : args 1 &&& ~~~1 = args 1 := by rw [link]; decide
  exact (Tokenizer.returns_one_of_barrier_disabled args packed (r 10) bytes 0 (by simp [bytes])
    (by have := v.fits; change (op :: tail).length < 2 ^ 64; omega)
    (mappedOfReads keep v.next.1 v.next.2) view room live object (stores _ _ v.next.2)
    (stores _ _ v.backing) ((keep _ _ v.slot.2).trans v.slot.1) (stores _ _ v.slot.2)
    table (fun b => stores _ _ (v.widthsSafe b)) (noObject _ _ v.next.2)
    (noObject _ _ v.disabled.2) (stack ▸ nextSlot v.disabled.2)
    ((keep _ _ v.disabled.2).trans v.disabled.1) aligned v.one).1

/-- On the sufficient-stack, disabled-barrier path, a scanner invocation whose first
opcode has width one calls runtime.mapaccess2 with the original byte from the script. -/
theorem calls_map_with_first_token (r : Nat → Word) (m : Memory) (op : UInt8) (tail : List UInt8)
    (v : FirstTokenInput r m op tail) : Arrives ⟨entry, r, m⟩ (FirstMapCall r m op) := by
  obtain ⟨⟨pc, args, packed⟩, start, ready⟩ := enters_first_next r m v.scan.1 v.ctor.1
    v.scan.2 v.ctor.2 v.guardSafe v.room
  have pcEq : pc = Tokenizer.entry := ready.pc
  subst pc
  apply Arrives.prepend start
  obtain ⟨_, ⟨pc, regs, mem⟩, path, _, ret, result, yes, hm, cursor, ordinal, current,
      _, _, _, keeps⟩ := runNext r args m packed op tail v ready
  dsimp only at result yes hm cursor ordinal current keeps
  change mem = afterOne args packed op at hm
  rw [show args 1 = _ from ready.link] at result
  subst pc mem
  apply Arrives.prepend (path.tail ret)
  let base := frame (r 2)
  let tok := base + 48
  let out := afterOne args packed op
  have stack : args 2 = base := ready.stack
  have receiver : args 10 = tok := ready.receiver
  have sp : regs 2 = base := (keeps 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans stack
  have g : regs 27 = r 27 := (keeps 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans ready.goroutine
  have read (a : Word) (n : Nat) (safe : OutsideFrames (r 2) a n) : readLE out a n = readLE m a n :=
    (readOne packed op a n (stack ▸ nextSlot safe)
      (receiver ▸ (objectArea safe).storeField 28 44 (by decide))).trans (ready.preserves _ _ safe)
  have now : readLE out (regs 2 + 88) 8 = OpcodeTable.record op := by
    rw [sp]
    change readLE out (args 10 + 40) 8 = _ at current
    simpa [receiver, tok, BitVec.add_assoc] using current
  obtain ⟨s, last, pc, link, stack', typ, map, key, mem, byte, goroutine⟩ :=
    calls_map_with_opcode_preserves_g regs out (OpcodeTable.record op)
      (mappedOfReads read v.scan.1 v.scan.2) (mappedOfReads read v.thunk.1 v.thunk.2)
      (by rw [yes]; decide) now (sp ▸ keyArea v.scan.2) (sp ▸ keyArea v.thunk.2)
      (sp ▸ keyArea v.mapSafe)
  have opByte : out (OpcodeTable.record op) = op.toBitVec :=
    (byteOfRead (read _ _ v.record.2)).trans v.record.1
  have keepKey (a : Word) (n : Nat) (safe : DisjointRead (base + 47) 1 a n) :
      readLE s.mem a n = readLE out a n := by
    rw [mem, sp]
    exact safe.read_store ..
  have firstSaved (off : Word) (n : Nat)
      (spill : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - (-168)).toNat)
      (fields : ∀ i : Fin n, 44 ≤ (off + BitVec.ofNat 64 i.val - 76).toNat)
      (slot : ∀ i : Fin n, 1 ≤ (off + BitVec.ofNat 64 i.val - 47).toNat) :
      readLE s.mem (base + off) n = readLE packed (base + off) n := by
    apply (keepKey _ _ (DisjointRead.atOffsets base slot)).trans
    apply readOne
    · rw [stack]
      exact DisjointRead.atOffsets base spill
    · rw [receiver]
      change DisjointRead (base + 48 + 28) 44 (base + off) n
      rw [BitVec.add_assoc]
      exact DisjointRead.atOffsets base fields
  refine ⟨s, last, pc, link, stack'.trans sp, goroutine.trans g, typ,
    map.trans (read _ _ v.mapSafe), key.trans (sp ▸ rfl), key ▸ byte.trans opByte,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have keep := firstSaved 0 8 (by decide) (by decide) (by decide)
    rw [show base + 0 = base from BitVec.add_zero _] at keep
    exact keep.trans ready.saved
  · have start : readLE packed (args 10) 8 = r 10 := ready.pointer
    rw [receiver] at start
    exact (firstSaved 48 8 (by decide) (by decide) (by decide)).trans start
  · have keep := firstSaved 56 8 (by decide) (by decide) (by decide)
    have header : readLE packed (args 10 + 8) 8 = r 11 := ready.length
    simpa [receiver, tok, BitVec.add_assoc] using keep.trans (by
      simpa [receiver, tok, BitVec.add_assoc] using header)
  · have keep := firstSaved 64 8 (by decide) (by decide) (by decide)
    have header : readLE packed (args 10 + 16) 8 = r 12 := ready.capacity
    simpa [receiver, tok, BitVec.add_assoc] using keep.trans (by
      simpa [receiver, tok, BitVec.add_assoc] using header)
  · have keep := keepKey (base + 76) 4 (DisjointRead.atOffsets base (by decide))
    change Tokenizer.signed32 (readLE out (args 10 + 28) 4) = 1 at cursor
    have next : Tokenizer.signed32 (readLE out (base + 76) 4) = 1 := by
      simpa [receiver, tok, BitVec.add_assoc] using cursor
    simpa [tok, BitVec.add_assoc] using (congrArg Tokenizer.signed32 keep).trans next
  · have keep := keepKey (base + 80) 4 (DisjointRead.atOffsets base (by decide))
    have start : readLE packed (args 10 + 32) 4 = 0xffffffff := ready.position.2.2
    rw [start] at ordinal
    have zero : (readLE out (base + 80) 4).truncate 32 = 0 := by
      simpa [receiver, tok, BitVec.add_assoc] using ordinal
    simpa [tok, BitVec.add_assoc] using (congrArg (BitVec.truncate 32) keep).trans zero
  · have keep := keepKey (base + 88) 8 (DisjointRead.atOffsets base (by decide))
    rw [sp] at now
    simpa [tok, BitVec.add_assoc] using keep.trans now
  · intro a n safe
    exact (keepKey _ _ (keyArea safe)).trans (read _ _ safe)

end BtcVerified.Impl.Btcd.RiscV.SuccessScan
