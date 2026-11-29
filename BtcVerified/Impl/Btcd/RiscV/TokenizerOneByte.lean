import BtcVerified.Impl.Btcd.RiscV.TokenizerLookup

/-!
  # Returning a one-byte Script token

  After the width lookup, btcd increments the cursor and tests the Go write
  barrier. The common epilogue publishes the opcode and a nil data slice.

  Checked claims:
  * The barrier test reaches the epilogue directly or calls the actual runtime
    trampoline with the old pointer values and a return address inside Next.
  * The common epilogue writes the record and all three nil slice words before
    restoring the stack and retiring the linked return instruction.
-/

namespace BtcVerified.Impl.Btcd.RiscV.Tokenizer

set_option maxRecDepth 8192

/-- Virtual address of the four-byte Go runtime write-barrier flag. -/
def barrierFlag : Word := 0xb1c310

/-- The memory after incrementing the tokenizer's four-byte cursor. -/
def advanceCursor (m : Memory) (tok pos : Word) : Memory := storeLE 4 m (tok + 28) (pos + 1)

/-- The opcode pointer and nil data slice published by the common epilogue. -/
def publishOne (m : Memory) (tok record : Word) : Memory :=
  let opcode := store64 m (tok + 40) record
  let len := store64 opcode (tok + 56) 0
  let cap := store64 len (tok + 64) 0
  store64 cap (tok + 48) 0

/-- The write barrier sees the old opcode and data pointers in x6 and x7.
Its return address is the first instruction that fills the reserved buffer. -/
def barrierArgs (r : Nat → Word) (m : Memory) : Nat → Word :=
  let prev := put r 6 (readLE m (r 10 + 40) 8)
  put (put prev 7 (readLE m (r 10 + 48) 8)) 1 (entry + 166)

/-- From the one-byte path the machine increments the cursor and branches on the
runtime flag. A disabled barrier reaches the common stores. An enabled barrier
reaches the linked trampoline with its arguments and return PC in registers. -/
theorem oneByte_barrier_choice (r : Nat → Word) (m : Memory) (mapped : Text.Mapped entry image m)
    (code : DisjointRead (r 10) 88 entry image.size)
    (flag : DisjointRead (r 10) 88 barrierFlag 4) :
    let updated := advanceCursor m (r 10) (r 6)
    Arrives ⟨entry + 136, r, m⟩ (fun s => s.mem = updated ∧
      if readLE m barrierFlag 4 = 0 then s.pc = entry + 178 ∧ s.regs = put r 6 0
      else s.pc = 0x28b6d0 ∧ s.regs = barrierArgs r updated) := by
  dsimp only
  have next := mapped.afterStore 4 (r 6 + 1) (code.storeField 28 4 (by decide))
  have loadFlag : readLE (storeLE 4 m (r 10 + 28) (r 6 + 1)) barrierFlag 4 =
      readLE m barrierFlag 4 := (flag.storeField 28 4 (by decide)).read_store m (r 6 + 1)
  have addr : entry + BitVec.ofNat 64 142 + 0x846000 + 0x5e2 = barrierFlag := by decide
  token_step 136 2 (.addi 6 6 1)
  token_step 138 4 (.sw 10 6 28)
  token_step 142 4 (.auipc 6 0x846000)
  token_step 146 4 (.load 6 6 4 0x5e2)
  rw [addr, loadFlag]
  token_step 150 4 (.beq 6 0 28)
  by_cases disabled : readLE m barrierFlag 4 = 0
  · rw [ite_eq_left (beq_iff_eq.mpr disabled)]
    refine ⟨_, .refl, rfl, ?_⟩
    rw [ite_eq_left disabled]
    refine ⟨rfl, ?_⟩
    funext i
    by_cases h : i = 6 <;> simp [put, disabled, h]
  · rw [ite_eq_right (fun h => disabled (beq_iff_eq.mp h))]
    token_step 154 4 (.load 6 10 8 40)
    token_step 158 4 (.load 7 10 8 48)
    token_step 162 4 (.jal 1 (-0x4a672))
    refine ⟨_, .refl, rfl, ?_⟩
    rw [ite_eq_right disabled]
    refine ⟨rfl, ?_⟩
    funext i
    by_cases h : i = 6 <;> simp [barrierArgs, advanceCursor, put, h]
    rfl

/-- Upon return from the Go barrier, Next records the new opcode pointer and both
old pointers in the reserved buffer, then reaches the common publication code. -/
theorem oneByte_fills_barrier (r : Nat → Word) (m : Memory) (mapped : Text.Mapped entry image m)
    (code : DisjointRead (r 24) 24 entry image.size) :
    let first := store64 m (r 24) (r 5)
    let second := store64 first (r 24 + 8) (r 6)
    Arrives ⟨entry + 166, r, m⟩ (fun s =>
      s.pc = entry + 178 ∧ s.regs = r ∧ s.mem = store64 second (r 24 + 16) (r 7)) := by
  have field := code.storeField 0 8 (by decide)
  rw [show r 24 + BitVec.ofNat 64 0 = r 24 from BitVec.add_zero _] at field
  have m1 := mapped.afterStore 8 (r 5) field
  have m2 := m1.afterStore 8 (r 6) (code.storeField 8 8 (by decide))
  token_step 166 4 (.sd 24 5 0)
  token_step 170 4 (.sd 24 6 8)
  token_step 174 4 (.sd 24 7 16)
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- The common epilogue stores the opcode, clears all three slice words and
returns true to the aligned saved PC. It restores sp and ra and specifies every
register and byte of the outgoing machine state. -/
theorem oneByte_epilogue (r : Nat → Word) (m : Memory) (mapped : Text.Mapped entry image m)
    (code : DisjointRead (r 10) 88 entry image.size) (stack : DisjointRead (r 10) 88 (r 2) 8)
    (ra : Word) (saved : readLE m (r 2) 8 = ra) (aligned : ra &&& ~~~1 = ra) :
    Finishes ⟨entry + 178, r, m⟩ (fun s =>
      s.pc = ra ∧ s.mem = publishOne m (r 10) (r 5) ∧
      s.regs = put (put (put r 10 1) 1 ra) 2 (r 2 + 168)) := by
  have m1 := mapped.afterStore 8 (r 5) (code.storeField 40 8 (by decide))
  have m2 := m1.afterStore 8 0 (code.storeField 56 8 (by decide))
  have m3 := m2.afterStore 8 0 (code.storeField 64 8 (by decide))
  have m4 := m3.afterStore 8 0 (code.storeField 48 8 (by decide))
  have ret : readLE (publishOne m (r 10) (r 5)) (r 2) 8 = ra := by
    exact ((stack.storeField 48 8 (by decide)).read_store _ _).trans
      (((stack.storeField 64 8 (by decide)).read_store _ _).trans
      (((stack.storeField 56 8 (by decide)).read_store _ _).trans
      (((stack.storeField 40 8 (by decide)).read_store _ _).trans saved)))
  token_step 178 4 (.sd 10 5 40)
  token_step 182 4 (.sd 10 0 56)
  token_step 186 4 (.sd 10 0 64)
  token_step 190 4 (.sd 10 0 48)
  token_step 194 2 (.addi 10 0 1)
  token_step 196 2 (.load 1 2 8 0)
  dsimp only [publishOne] at ret
  rw [ret]
  token_step 198 4 (.addi 2 2 168)
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    202 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ m4)
    ((Text.readText (by decide) m4 202 4 (by decide)).trans (by decide))
  exact ⟨by simpa [execute, reg, put] using aligned, rfl, rfl⟩

/-- After publication, the opcode field holds the selected record, the data slice
is nil, and the cursor and ordinal have the same values as before publication. -/
theorem publishOne_fields (m : Memory) (tok record : Word) :
    let out := publishOne m tok record
    readLE out (tok + 40) 8 = record ∧ readLE out (tok + 48) 8 = 0 ∧
    readLE out (tok + 56) 8 = 0 ∧ readLE out (tok + 64) 8 = 0 ∧
    readLE out (tok + 28) 4 = readLE m (tok + 28) 4 ∧
    readLE out (tok + 32) 4 = readLE m (tok + 32) 4 := by
  dsimp only [publishOne, store64]
  have word (mem : Memory) (a v : Word) : readLE (storeLE 8 mem a v) a 8 = v :=
    readLE_store64 mem a v
  simp (disch := decide) only [word, DisjointRead.read_field, and_self]

/-- The successful one-byte call returns to its caller, represents a token with
an empty payload and retains all input bytes except for the specified stores. -/
def ReturnedOne (r : Nat → Word) (m : Memory) (pos : Nat) (op : UInt8) (t : State) : Prop :=
  let tok := r 10
  t.pc = r 1 ∧ t.regs 10 = 1 ∧
  t.mem = publishOne (advanceCursor (ordinalMemory r m) tok (BitVec.ofNat 64 pos))
    tok (OpcodeTable.record op) ∧
  signed32 (readLE t.mem (tok + 28) 4) = (pos + 1 : Nat) ∧
  (readLE t.mem (tok + 32) 4).truncate 32 = (readLE m (tok + 32) 4).truncate 32 + 1 ∧
  readLE t.mem (tok + 40) 8 = OpcodeTable.record op ∧ readLE t.mem (tok + 48) 8 = 0 ∧
  readLE t.mem (tok + 56) 8 = 0 ∧ readLE t.mem (tok + 64) 8 = 0 ∧
  ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 12 → i ≠ 13 →
    t.regs i = r i

/-- For a separately allocated backing array, a successful call still represents
the same script and slice header, with the cursor at the next byte. -/
theorem ReturnedOne.scriptView {r : Nat → Word} {m : Memory} {pos : Nat} {op : UInt8}
    {t : State} (result : ReturnedOne r m pos op t) {data : Word} {bytes : List UInt8}
    (view : ScriptView m (r 10) data bytes pos) (object : Apart (frame (r 2)) (r 10) 88)
    (spill : Apart (frame (r 2)) data bytes.length)
    (backing : DisjointRead (r 10) 88 data bytes.length) :
    ScriptView t.mem (r 10) data bytes (pos + 1) := by
  obtain ⟨_, _, mem, cursor, _⟩ := result
  refine ⟨?_, ?_, cursor, ?_⟩
  · have start := view.basePtr
    rw [← show r 10 + (0 : Word) = r 10 from BitVec.add_zero _] at start ⊢
    rw [mem]
    dsimp only [publishOne, advanceCursor, ordinalMemory, store64]
    simp (disch := decide) only [DisjointRead.read_field]
    exact ((object.field 0 8 (by decide)).read_store _ _).trans start
  · rw [mem]
    dsimp only [publishOne, advanceCursor, ordinalMemory, store64]
    simp (disch := decide) only [DisjointRead.read_field]
    exact ((object.field 8 8 (by decide)).read_store _ _).trans view.size
  · intro i hi
    have unaffected (off n : Nat) (fits : off + n ≤ 88) (value : Word) (before : Memory) :
        storeLE n before (r 10 + BitVec.ofNat 64 off) value (data + BitVec.ofNat 64 i) =
        before (data + BitVec.ofNat 64 i) :=
      ite_eq_right (Nat.not_lt.mpr ((backing.storeField off n fits) i hi))
    rw [mem]
    dsimp only [publishOne, ordinalMemory, advanceCursor, store64]
    exact (unaffected 48 8 (by decide) _ _).trans <|
      (unaffected 64 8 (by decide) _ _).trans <| (unaffected 56 8 (by decide) _ _).trans <|
      (unaffected 40 8 (by decide) _ _).trans <| (unaffected 28 4 (by decide) _ _).trans <|
      (unaffected 32 4 (by decide) _ _).trans <|
      (ite_eq_right (Nat.not_lt.mpr (spill i hi))).trans (view.contents i hi)

/-- Incrementing a natural cursor within the positive int32 range preserves its signed value. -/
theorem signedSuccessor (pos : Nat) (bound : pos + 1 < 2 ^ 31) :
    ((BitVec.ofNat 64 pos + 1).truncate 32).toInt = (pos + 1 : Nat) := by
  have add : BitVec.ofNat 64 pos + 1 = BitVec.ofNat 64 (pos + 1) :=
    BitVec.ofNat_add_ofNat pos 1
  rw [add, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide),
    ← BitVec.ofInt_natCast]
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

/-- From the function entry a live one-byte token returns true with the specified
cursor, ordinal, opcode, nil payload and caller frame when the barrier is disabled.
The independent reader consumes precisely this opcode and preserves the suffix. -/
theorem returns_one_of_barrier_disabled (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (inRange : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (mapped : Text.Mapped entry image m) (view : ScriptView m (r 10) data bytes pos)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2 + (-40)).toNat)
    (live : ¬Stopped m (r 10)) (object : Apart (frame (r 2)) (r 10) 88)
    (code : OutsideStores r entry image.size) (backing : OutsideStores r data bytes.length)
    (slot : readLE m tableSlot 8 = OpcodeTable.base) (slotSafe : OutsideStores r tableSlot 8)
    (table : OpcodeTable.Mapped m) (records : ∀ op, OutsideStores r (OpcodeTable.record op + 24) 8)
    (textSafe : DisjointRead (r 10) 88 entry image.size)
    (flagObject : DisjointRead (r 10) 88 barrierFlag 4)
    (flagStack : Apart (frame (r 2)) barrierFlag 4)
    (disabled : readLE m barrierFlag 4 = 0) (aligned : r 1 &&& ~~~1 = r 1)
    (one : OpcodeTable.width bytes[pos] = 1) :
    Finishes ⟨entry, r, m⟩ (ReturnedOne r m pos bytes[pos]) ∧
    Script.Token.read bytes[pos] (bytes.drop (pos + 1)) =
      some (⟨bytes[pos], []⟩, bytes.drop (pos + 1)) := by
  refine ⟨?_, OpcodeTable.read_of_width_one _ _ one⟩
  obtain ⟨⟨pc, regs, mem⟩, lookup, ⟨pcEq, rfl, recordEq, cursorEq, _, _, _, _, _, kept⟩, ordinal⟩ :=
    entry_selects_width r m data bytes pos inRange fit mapped view stack live object code backing
      slot slotSafe table records
  change pc = _ at pcEq
  rw [ite_eq_left one] at pcEq
  subst pc
  have tok : regs 10 = r 10 := kept 10 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have sp : regs 2 = frame (r 2) := kept 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  change regs 5 = _ at recordEq
  change regs 6 = _ at cursorEq
  let ord := ordinalMemory r m
  have afterOrd : Text.Mapped entry image ord :=
    (mapped.afterStore 8 (r 1) code.1).afterStore 4 _ code.2
  have flagOrd : readLE ord barrierFlag 4 = 0 :=
    ((flagObject.storeField 32 4 (by decide)).read_store _ _).trans
      ((flagStack.read_store _ _).trans disabled)
  have saved : readLE ord (frame (r 2)) 8 = r 1 :=
    ((object.flip.storeField 32 4 (by decide)).read_store _ _).trans (readLE_store64 _ _ _)
  have stepChoice := oneByte_barrier_choice regs ord afterOrd (tok ▸ textSafe) (tok ▸ flagObject)
  dsimp only at stepChoice
  obtain ⟨⟨pc, regs', mem'⟩, prefixSteps, rfl, choice⟩ := stepChoice
  rw [ite_eq_left flagOrd] at choice
  obtain ⟨rfl, rfl⟩ := choice
  let next := advanceCursor ord (r 10) (BitVec.ofNat 64 pos)
  rw [tok, cursorEq] at prefixSteps
  have afterCursor : Text.Mapped entry image next :=
    afterOrd.afterStore 4 _ (textSafe.storeField 28 4 (by decide))
  have savedNext : readLE next (frame (r 2)) 8 = r 1 :=
    ((object.flip.storeField 28 4 (by decide)).read_store _ _).trans saved
  let cur := put regs 6 0
  have t10 : cur 10 = r 10 := tok
  have t2 : cur 2 = frame (r 2) := sp
  have t5 : cur 5 = OpcodeTable.record bytes[pos] := recordEq
  obtain ⟨before, t, last, ret, retired, hpc, hmem, hregs⟩ :=
    oneByte_epilogue cur next afterCursor (t10 ▸ textSafe) (t10 ▸ t2 ▸ object.flip)
      (r 1) (t2 ▸ savedNext) aligned
  rw [t10, t5] at hmem
  have fields := publishOne_fields next (r 10) (OpcodeTable.record bytes[pos])
  obtain ⟨op, ptr, len, cap, offset, count⟩ := fields
  have lt : signed32 (readLE m (r 10 + 28) 4) < signed32 (readLE m (r 10 + 8) 8) :=
    Int.lt_of_not_ge (fun h => live (Or.inr h))
  have maxLen := ((readLE m (r 10 + 8) 8).truncate 32).toInt_lt
  rw [view.cursor] at lt
  change signed32 (readLE m (r 10 + 8) 8) < (2 ^ 31 : Int) at maxLen
  have signed := signedSuccessor pos (by omega)
  refine ⟨before, t, (lookup.trans prefixSteps).trans last, ret, retired, hpc, ?_, hmem, ?_, ?_,
    hmem ▸ op, hmem ▸ ptr, hmem ▸ len, hmem ▸ cap, ?_⟩
  · rw [hregs]
    rfl
  · rw [hmem, offset]
    unfold signed32
    exact (congrArg BitVec.toInt (readLE_store32 _ _ _)).trans signed
  · rw [hmem, count]
    have hn : readLE next (r 10 + 32) 4 = readLE ord (r 10 + 32) 4 :=
      DisjointRead.read_field _ _ 28 32 _ 4 4 (by decide)
    rw [hn]
    exact ordinal
  · intro i h5 h6 h7 h8 h9 h10 h12 h13
    rw [hregs]
    by_cases h1 : i = 1
    · subst i
      rfl
    by_cases h2 : i = 2
    · subst i
      change cur 2 + 168 = r 2
      rw [t2, frame, BitVec.add_assoc]
      exact BitVec.add_zero _
    · simpa [cur, put_apply, h1, h2, h6, h10] using kept i h5 h6 h7 h8 h9 h12 h13

end BtcVerified.Impl.Btcd.RiscV.Tokenizer
