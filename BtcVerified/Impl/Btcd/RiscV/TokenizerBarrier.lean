import BtcVerified.Impl.Btcd.RiscV.TokenizerOneByte
import BtcVerified.Impl.Btcd.RiscV.WriteBarrier

/-!
  # Calling the Go write barrier for a one-byte token

  Next increments the cursor before invoking the garbage collector. The runtime
  returns a buffer address. Next fills those three words before publishing the
  opcode and clearing the payload slice.

  Checked claims:
  * With the barrier enabled and three slots available, the actual call, both
    returns, the runtime frame and the three pointer writes compose into one
    finite execution from the one-byte branch.
-/

namespace BtcVerified.Impl.Btcd.RiscV.Tokenizer

/-- A caller region avoids the runtime's frame, buffer cursor and reserved words. -/
def OutsideBarrier (sp p buf a : Word) (n : Nat) : Prop :=
  DisjointRead (WriteBarrier.frame sp) 216 a n ∧ Apart (WriteBarrier.nextSlot p) a n ∧
  DisjointRead buf 24 a n

/-- The exact runtime spills, reservation and three barrier entries. The supplied
memory already includes the tokenizer's cursor update. -/
def barrierMemory (r : Nat → Word) (m : Memory) (p buf : Word) : Memory :=
  let args := barrierArgs r m
  let reserve := store64 (WriteBarrier.saved args m) (WriteBarrier.nextSlot p) (buf + 24)
  store64 (store64 (store64 reserve buf (r 5)) (buf + 8) (args 6)) (buf + 16) (args 7)

/-- Every little-endian load outside all runtime and buffer stores still reads
the bytes from before the barrier. -/
theorem OutsideBarrier.read {r : Nat → Word} {p buf a : Word} {n : Nat}
    (safe : OutsideBarrier (r 2) p buf a n) (m : Memory) :
    readLE (barrierMemory r m p buf) a n = readLE m a n := by
  have first : Apart buf a n := fun i hi => le_trans (by decide : 8 ≤ 24) (safe.2.2 i hi)
  exact ((safe.2.2.storeField 16 8 (by decide)).read_store _ _).trans <|
    ((safe.2.2.storeField 8 8 (by decide)).read_store _ _).trans <|
    (first.read_store _ _).trans <| (safe.2.1.read_store _ _).trans <|
    WriteBarrier.readSaved (r := barrierArgs r m) safe.1 m

private theorem readPublished {tok a : Word} {n : Nat} (safe : DisjointRead tok 88 a n)
    (m : Memory) (record : Word) : readLE (publishOne m tok record) a n = readLE m a n :=
  ((safe.storeField 48 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 64 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 56 8 (by decide)).read_store _ _).trans <|
    (safe.storeField 40 8 (by decide)).read_store _ _

private theorem OutsideBarrier.field {sp p buf a : Word} {size : Nat}
    (h : OutsideBarrier sp p buf a size) (off n : Nat) (fits : off + n ≤ size) :
    OutsideBarrier sp p buf (a + BitVec.ofNat 64 off) n :=
  ⟨h.1.field off n fits, h.2.1.field off n fits, h.2.2.field off n fits⟩

/-- A read disjoint from the tokenizer, both stack frames, the buffer cursor and
the three reserved words observes its original value through the complete call. -/
theorem read_after_barrier_token (r cur : Nat → Word) (m : Memory) (pos p buf record a : Word)
    (n : Nat) (spill : Apart (frame (r 2)) a n) (object : DisjointRead (r 10) 88 a n)
    (runtime : OutsideBarrier (cur 2) p buf a n) :
    let next := advanceCursor (ordinalMemory r m) (r 10) pos
    readLE (publishOne (barrierMemory cur next p buf) (r 10) record) a n = readLE m a n :=
  (readPublished object _ _).trans <| (runtime.read _).trans <|
    ((object.storeField 28 4 (by decide)).read_store _ _).trans <|
    ((object.storeField 32 4 (by decide)).read_store _ _).trans <| spill.read_store _ _

private theorem metadata {r : Nat → Word} (m : Memory) (p buf tok record : Word)
    (heap : WriteBarrier.Buffer m (r 2) (r 27) p buf)
    (log : DisjointRead buf 24 (WriteBarrier.nextSlot p) 16)
    (object : DisjointRead tok 88 (WriteBarrier.nextSlot p) 16) :
    let out := publishOne (barrierMemory r m p buf) tok record
    readLE out (WriteBarrier.nextSlot p) 8 = buf + 24 ∧
    readLE out (WriteBarrier.endSlot p) 8 = readLE m (WriteBarrier.endSlot p) 8 := by
  have nextField (a : Word) (width : Nat) (h : DisjointRead a width (WriteBarrier.nextSlot p) 16) :
      DisjointRead a width (WriteBarrier.nextSlot p) 8 := fun i hi => h i (by omega)
  have lastField (a : Word) (width : Nat) (h : DisjointRead a width (WriteBarrier.nextSlot p) 16) :
      DisjointRead a width (WriteBarrier.endSlot p) 8 := by
    have field := h.field 8 8 (by decide)
    change DisjointRead a width ((0x2000 + p + 0x550) + 8) 8 at field
    rw [BitVec.add_assoc (0x2000 + p)] at field
    exact field
  let reserve := store64 (WriteBarrier.saved (barrierArgs r m) m)
    (WriteBarrier.nextSlot p) (buf + 24)
  have logged (a : Word) (disjoint : DisjointRead buf 24 a 8) :
      readLE (barrierMemory r m p buf) a 8 = readLE reserve a 8 :=
    ((disjoint.storeField 16 8 (by decide)).read_store _ _).trans <|
      ((disjoint.storeField 8 8 (by decide)).read_store _ _).trans <|
      DisjointRead.read_store (fun i hi => le_trans (by decide : 8 ≤ 24) (disjoint i hi)) _ _
  constructor
  · exact (readPublished (nextField _ _ object) _ _).trans <|
      (logged _ (nextField _ _ log)).trans (readLE_store64 _ _ _)
  · exact (readPublished (lastField _ _ object) _ _).trans <|
      (logged _ (lastField _ _ log)).trans <|
      (DisjointRead.read_field _ (0x2000 + p) 0x550 0x558 _ 8 8 (by decide)).trans <|
      WriteBarrier.readSaved (r := barrierArgs r m) heap.endSafe m

/-- Registers on arrival at the common publication code after the enabled barrier. -/
def barrierRegs (r : Nat → Word) (m : Memory) (p buf : Word) : Nat → Word :=
  put (put (barrierArgs r m) 24 buf) 31 (0x2000 + p)

/-- With an enabled barrier and a represented non-flushing buffer, the linked
one-byte branch calls the Go runtime, fills the reservation and returns true
to the saved aligned PC with the exact memory and register effects. -/
theorem oneByte_returns_enabled (r : Nat → Word) (m : Memory) (p buf ra : Word)
    (mapped : Text.Mapped entry image m) (code : DisjointRead (r 10) 88 entry image.size)
    (flag : DisjointRead (r 10) 88 barrierFlag 4) (enabled : readLE m barrierFlag 4 ≠ 0)
    (heap : WriteBarrier.Buffer (advanceCursor m (r 10) (r 6)) (r 2) (r 27) p buf)
    (textSafe : OutsideBarrier (r 2) p buf entry image.size)
    (stack : DisjointRead (r 10) 88 (r 2) 8) (stackSafe : OutsideBarrier (r 2) p buf (r 2) 8)
    (savedRA : readLE m (r 2) 8 = ra) (aligned : ra &&& ~~~1 = ra) :
    let next := advanceCursor m (r 10) (r 6)
    let regs := barrierRegs r next p buf
    Finishes ⟨entry + 136, r, m⟩ (fun t =>
      t.pc = ra ∧ t.mem = publishOne (barrierMemory r next p buf) (r 10) (r 5) ∧
      t.regs = put (put (put regs 10 1) 1 ra) 2 (r 2 + 168)) := by
  let next := advanceCursor m (r 10) (r 6)
  let args := barrierArgs r next
  let bumped := store64 (WriteBarrier.saved args next) (WriteBarrier.nextSlot p) (buf + 24)
  let regs := barrierRegs r next p buf
  have codeNext : Text.Mapped entry image next :=
    mapped.afterStore 4 _ (code.storeField 28 4 (by decide))
  have codeBump : Text.Mapped entry image bumped :=
    (WriteBarrier.mappedSaved args codeNext textSafe.1).afterStore 8 _ textSafe.2.1
  have first : Apart buf entry image.size :=
    fun i hi => le_trans (by decide : 8 ≤ 24) (textSafe.2.2 i hi)
  have codeFirst := codeBump.afterStore 8 (r 5) first
  have codeSecond := codeFirst.afterStore 8 (args 6) (textSafe.2.2.storeField 8 8 (by decide))
  have codeFilled : Text.Mapped entry image (barrierMemory r next p buf) :=
    codeSecond.afterStore 8 _ (textSafe.2.2.storeField 16 8 (by decide))
  obtain ⟨⟨pc, regsA, mem⟩, beginSteps, same, choice⟩ := oneByte_barrier_choice r m mapped code flag
  rw [ite_eq_right enabled] at choice
  obtain ⟨pcEq, argsEq⟩ := choice
  change pc = WriteBarrier.Trampoline.entry at pcEq
  change regsA = args at argsEq
  change mem = next at same
  subst pc regsA mem
  obtain ⟨before, ⟨pc, regsB, mem⟩, uptoRet, _, runtimeRet, pcEq, memEq, regsEq⟩ :=
    WriteBarrier.returns_from_trampoline args next p buf heap
      (show (entry + 166) &&& ~~~1 = entry + 166 from by decide)
  change pc = entry + 166 at pcEq
  change mem = bumped at memEq
  change regsB = regs at regsEq
  subst pc regsB mem
  obtain ⟨⟨pc, regsC, mem⟩, logging, pcEq, regsEq, memEq⟩ :=
    oneByte_fills_barrier regs bumped codeBump textSafe.2.2
  change pc = entry + 178 at pcEq
  change regsC = regs at regsEq
  change mem = barrierMemory r next p buf at memEq
  subst pc regsC mem
  have savedNext : readLE next (r 2) 8 = ra :=
    ((stack.storeField 28 4 (by decide)).read_store _ _).trans savedRA
  obtain ⟨beforeRet, t, exitSteps, ret, retire, post⟩ :=
    oneByte_epilogue regs (barrierMemory r next p buf) codeFilled code stack ra
      ((stackSafe.read next).trans savedNext) aligned
  exact ⟨beforeRet, t, (((beginSteps.trans uptoRet).tail runtimeRet).trans logging).trans exitSteps,
    ret, retire, post⟩

/-- The register file at the width branch, including the record, byte index and
slice values loaded by the lookup. All other registers retain their supplied values. -/
def widthRegs (r : Nat → Word) (data : Word) (pos size : Nat) (op : UInt8) : Nat → Word :=
  fun i => if i = 5 then OpcodeTable.record op else if i = 6 then BitVec.ofNat 64 pos
    else if i = 7 then BitVec.ofNat 64 size else if i = 8 then BitVec.ofNat 64 pos
    else if i = 9 then data else if i = 12 then OpcodeTable.width op
    else if i = 13 then OpcodeTable.width op + (-1) else r i

private theorem widthRegs_eq {r : Nat → Word} {m : Memory} {data : Word} {pos size : Nat}
    {op : UInt8} {s : State} (width : AtWidthBranch r m data pos size op s) :
    s.regs = widthRegs r data pos size op := by
  obtain ⟨_, _, h5, h6, h7, h8, h9, h12, h13, keep⟩ := width
  funext i
  unfold widthRegs
  split_ifs with a b c d e f g <;> first | subst i; assumption | exact keep i a b c d e f g

/-- A live one-byte call with an enabled, non-flushing write barrier returns the
Lean reader's token. Its signed cursor and ordinal advance once, the opcode and
nil slice are published, and the complete frame includes the runtime reservation. -/
theorem returns_one_of_barrier_room (r : Nat → Word) (m : Memory) (data p buf : Word)
    (bytes : List UInt8) (pos : Nat) (inRange : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (mapped : Text.Mapped entry image m) (view : ScriptView m (r 10) data bytes pos)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2 + (-40)).toNat)
    (live : ¬Stopped m (r 10)) (object : Apart (frame (r 2)) (r 10) 88)
    (code : OutsideStores r entry image.size) (backing : OutsideStores r data bytes.length)
    (slot : readLE m tableSlot 8 = OpcodeTable.base) (slotSafe : OutsideStores r tableSlot 8)
    (table : OpcodeTable.Mapped m) (records : ∀ op, OutsideStores r (OpcodeTable.record op + 24) 8)
    (textSafe : DisjointRead (r 10) 88 entry image.size)
    (flagObject : DisjointRead (r 10) 88 barrierFlag 4)
    (flagStack : Apart (frame (r 2)) barrierFlag 4) (enabled : readLE m barrierFlag 4 ≠ 0)
    (aligned : r 1 &&& ~~~1 = r 1) (one : OpcodeTable.width bytes[pos] = 1)
    (heap : WriteBarrier.Buffer
      (advanceCursor (ordinalMemory r m) (r 10) (BitVec.ofNat 64 pos)) (frame (r 2)) (r 27) p buf)
    (runtimeCode : OutsideBarrier (frame (r 2)) p buf entry image.size)
    (runtimeStack : OutsideBarrier (frame (r 2)) p buf (frame (r 2)) 8)
    (runtimeObject : OutsideBarrier (frame (r 2)) p buf (r 10) 88)
    (scriptObject : DisjointRead (r 10) 88 data bytes.length)
    (scriptGC : OutsideBarrier (frame (r 2)) p buf data bytes.length)
    (logMeta : DisjointRead buf 24 (WriteBarrier.nextSlot p) 16)
    (tokMeta : DisjointRead (r 10) 88 (WriteBarrier.nextSlot p) 16) :
    let op := bytes[pos]
    let cur := widthRegs (put r 2 (frame (r 2))) data pos bytes.length op
    let next := advanceCursor (ordinalMemory r m) (r 10) (BitVec.ofNat 64 pos)
    Finishes ⟨entry, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 10 = 1 ∧
      t.regs = put (put (put (barrierRegs cur next p buf) 10 1) 1 (r 1)) 2 (r 2) ∧
      t.mem = publishOne (barrierMemory cur next p buf) (r 10) (OpcodeTable.record op) ∧
      signed32 (readLE t.mem (r 10 + 28) 4) = (pos + 1 : Nat) ∧
      (readLE t.mem (r 10 + 32) 4).truncate 32 = (readLE m (r 10 + 32) 4).truncate 32 + 1 ∧
      readLE t.mem (r 10 + 40) 8 = OpcodeTable.record op ∧ readLE t.mem (r 10 + 48) 8 = 0 ∧
      readLE t.mem (r 10 + 56) 8 = 0 ∧ readLE t.mem (r 10 + 64) 8 = 0 ∧
      ScriptView t.mem (r 10) data bytes (pos + 1) ∧
      readLE t.mem (WriteBarrier.nextSlot p) 8 = buf + 24 ∧
      readLE t.mem (WriteBarrier.endSlot p) 8 = readLE next (WriteBarrier.endSlot p) 8) ∧
    Script.Token.read op (bytes.drop (pos + 1)) = some (⟨op, []⟩, bytes.drop (pos + 1)) := by
  refine ⟨?_, OpcodeTable.read_of_width_one _ _ one⟩
  obtain ⟨⟨pc, regs, mem⟩, firstSteps, branch, ordRead⟩ :=
    entry_selects_width r m data bytes pos inRange fit mapped view stack live object code backing
      slot slotSafe table records
  have regsEq := widthRegs_eq branch
  obtain ⟨hpc, hm, _⟩ := branch
  change pc = _ at hpc
  change mem = _ at hm
  change regs = _ at regsEq
  rw [ite_eq_left one] at hpc
  subst pc mem regs
  let cur := widthRegs (put r 2 (frame (r 2))) data pos bytes.length bytes[pos]
  let ord := ordinalMemory r m
  let next := advanceCursor ord (r 10) (BitVec.ofNat 64 pos)
  have codeOrd : Text.Mapped entry image ord :=
    (mapped.afterStore 8 (r 1) code.1).afterStore 4 _ code.2
  have flagOrd : readLE ord barrierFlag 4 = readLE m barrierFlag 4 :=
    ((flagObject.storeField 32 4 (by decide)).read_store _ _).trans (flagStack.read_store _ _)
  have retAddr : readLE ord (frame (r 2)) 8 = r 1 :=
    ((object.flip.storeField 32 4 (by decide)).read_store _ _).trans (readLE_store64 _ _ _)
  obtain ⟨before, t, run, ret, retired, pc, mem, regs⟩ :=
    oneByte_returns_enabled cur ord p buf (r 1) codeOrd textSafe flagObject
      (fun h => enabled (flagOrd.symm.trans h)) heap runtimeCode object.flip runtimeStack
      retAddr aligned
  change t.mem = publishOne (barrierMemory cur next p buf) (r 10)
    (OpcodeTable.record bytes[pos]) at mem
  have keptField (off n : Nat) (fits : off + n ≤ 88) :
      readLE (barrierMemory cur next p buf) (r 10 + BitVec.ofNat 64 off) n =
      readLE next (r 10 + BitVec.ofNat 64 off) n :=
    OutsideBarrier.read (r := cur) ⟨runtimeObject.1.field off n fits,
      runtimeObject.2.1.field off n fits, runtimeObject.2.2.field off n fits⟩ next
  obtain ⟨opcode, ptr, len, cap, cursor, counter⟩ :=
    publishOne_fields (barrierMemory cur next p buf) (r 10) (OpcodeTable.record bytes[pos])
  have strict : (pos : Int) < signed32 (readLE m (r 10 + 8) 8) := by
    rw [← view.cursor]
    exact Int.lt_of_not_ge (fun h => live (Or.inr h))
  have maxLen : signed32 (readLE m (r 10 + 8) 8) < (2 ^ 31 : Int) :=
    ((readLE m (r 10 + 8) 8).truncate 32).toInt_lt
  have signed : signed32 (readLE t.mem (r 10 + 28) 4) = (pos + 1 : Nat) := by
    rw [mem, cursor]
    unfold signed32
    exact (congrArg (fun w : Word => (w.truncate 32).toInt) (keptField 28 4 (by decide))).trans <|
      (congrArg BitVec.toInt (readLE_store32 _ _ _)).trans (signedSuccessor pos (by omega))
  refine ⟨before, t, firstSteps.trans run, ret, retired, pc, ?_, ?_, mem, signed, ?_,
    mem ▸ opcode, mem ▸ ptr, mem ▸ len, mem ▸ cap, ?_, ?_⟩
  · rw [regs]
    rfl
  · have sp : cur 2 + 168 = r 2 := by
      change (r 2 + (-168)) + 168 = r 2
      rw [BitVec.add_assoc]
      exact BitVec.add_zero _
    exact regs.trans (congrArg _ sp)
  · rw [mem, counter]
    have same : readLE next (r 10 + 32) 4 = readLE ord (r 10 + 32) 4 :=
      DisjointRead.read_field _ _ 28 32 _ 4 4 (by decide)
    exact (congrArg (BitVec.truncate 32) ((keptField 32 4 (by decide)).trans same)).trans ordRead
  · refine ⟨?_, ?_, signed, ?_⟩
    · have zero : r 10 + BitVec.ofNat 64 0 = r 10 := BitVec.add_zero _
      have header := keptField 0 8 (by decide)
      rw [← zero, mem]
      dsimp only [publishOne, store64]
      simp (disch := decide) only [DisjointRead.read_field]
      rw [header]
      dsimp only [next, ord, advanceCursor, ordinalMemory, store64]
      simp (disch := decide) only [DisjointRead.read_field]
      apply ((object.field 0 8 (by decide)).read_store _ _).trans
      rw [zero]
      exact view.basePtr
    · rw [mem]
      dsimp only [publishOne, store64]
      simp (disch := decide) only [DisjointRead.read_field]
      have header : readLE (barrierMemory cur next p buf) (r 10 + 8) 8 = _ :=
        keptField 8 8 (by decide)
      rw [header]
      dsimp only [next, ord, advanceCursor, ordinalMemory, store64]
      simp (disch := decide) only [DisjointRead.read_field]
      exact ((object.field 8 8 (by decide)).read_store _ _).trans view.size
    · intro i hi
      have unchanged := read_after_barrier_token r cur m (BitVec.ofNat 64 pos) p buf
        (OpcodeTable.record bytes[pos]) (data + BitVec.ofNat 64 i) 1
        (backing.1.field i 1 (by omega)) (scriptObject.field i 1 (by omega))
        (scriptGC.field i 1 (by omega))
      change readLE (publishOne _ _ _) _ 1 = _ at unchanged
      rw [← mem, readByte, readByte] at unchanged
      apply Eq.trans _ (view.contents i hi)
      apply BitVec.eq_of_toNat_eq
      exact (BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)).symm.trans <|
        (congrArg BitVec.toNat unchanged).trans (BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64))
  · rw [mem]
    exact metadata (r := cur) next p buf (r 10) _ heap logMeta tokMeta

end BtcVerified.Impl.Btcd.RiscV.Tokenizer
