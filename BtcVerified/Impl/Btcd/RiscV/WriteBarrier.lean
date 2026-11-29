import BtcVerified.Impl.Btcd.RiscV.BarrierTrampolineImage
import BtcVerified.Impl.Btcd.RiscV.BarrierThreeImage
import BtcVerified.Impl.Btcd.RiscV.BarrierReserveImage
import BtcVerified.Impl.Btcd.RiscV.Heap

/-!
  # Go's three-pointer write barrier in the pinned RISC-V executable

  The tokenizer calls a trampoline that enters the three-pointer stub, which
  requests 24 bytes from the per-P write-barrier buffer. The runtime saves the
  return address, x10 and x11 while it reads the buffer and its limit.

  Checked claims:
  * The trampoline and stub enter the reservation routine with x24 equal to 24.
  * With 24 bytes available, the reservation advances the buffer cursor and
    returns its previous value in x24. This includes exact fits.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier

set_option maxRecDepth 8192

/-- Stack address at which the runtime saves the return address of the barrier call. -/
def frame (sp : Word) : Word := sp + (-216)

/-- Word holding the Go P's next free write-barrier buffer address. -/
def nextSlot (p : Word) : Word := (0x2000 + p) + 0x550

/-- Word holding the exclusive end of the same buffer. -/
def endSlot (p : Word) : Word := (0x2000 + p) + 0x558

/-- The three surviving spills made by the reservation routine. -/
def saved (r : Nat → Word) (m : Memory) : Memory :=
  let sp := frame (r 2)
  store64 (store64 (store64 m sp (r 1)) (sp + 192) (r 10)) (sp + 200) (r 11)

/-- The two linked entry stubs preserve the return address and enter the shared
reservation routine with a 24-byte request in x24. -/
theorem enters_reservation (r : Nat → Word) (m : Memory)
    (tramp : Text.Mapped Trampoline.entry Trampoline.image m)
    (three : Text.Mapped Three.entry Three.image m) :
    Arrives ⟨Trampoline.entry, r, m⟩ (fun s =>
      s.pc = Reserve.entry ∧ s.mem = m ∧
      s.regs = put (put r 31 (Trampoline.entry + (-0x20a000))) 24 24) := by
  symbol_step (Trampoline.entry, Trampoline.image, tramp) 0 4 (.auipc 31 (-0x20a000))
  symbol_step (Trampoline.entry, Trampoline.image, tramp) 4 4 (.jalr 0 31 0x408)
  change Arrives ⟨Three.entry, _, m⟩ _
  symbol_step (Three.entry, Three.image, three) 0 2 (.addi 24 0 24)
  symbol_step (Three.entry, Three.image, three) 2 4 (.jal 0 (-0x1b5a))
  exact ⟨_, .refl, rfl, rfl, rfl⟩

private theorem saveBase {r : Nat → Word} {addr : Word} {n : Nat}
    (h : DisjointRead (frame (r 2)) 216 addr n) : Apart (frame (r 2)) addr n := by
  intro i hi
  exact le_trans (by decide : 8 ≤ 216) (h i hi)

/-- Reads outside the reservation stack frame retain their entry values after the spills. -/
theorem readSaved {r : Nat → Word} {addr : Word} {n : Nat}
    (safe : DisjointRead (frame (r 2)) 216 addr n) (m : Memory) :
    readLE (saved r m) addr n = readLE m addr n :=
  ((safe.storeField 200 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 192 8 (by decide)).read_store _ _).trans <| (saveBase safe).read_store _ _

/-- Mapped code outside the runtime frame retains its bytes after the three spills. -/
theorem mappedSaved {m : Memory} {a : Word} {bytes : Array (BitVec 8)} (r : Nat → Word)
    (mapped : Text.Mapped a bytes m) (safe : DisjointRead (frame (r 2)) 216 a bytes.size) :
    Text.Mapped a bytes (saved r m) :=
  ((mapped.afterStore 8 (r 1) (saveBase safe)).afterStore 8 (r 10)
    (safe.storeField 192 8 (by decide))).afterStore 8 (r 11) (safe.storeField 200 8 (by decide))

private theorem savedWords (r : Nat → Word) (m : Memory) :
    let sp := frame (r 2)
    readLE (saved r m) sp 8 = r 1 ∧ readLE (saved r m) (sp + 192) 8 = r 10 ∧
    readLE (saved r m) (sp + 200) 8 = r 11 := by
  let sp := frame (r 2)
  change readLE _ sp 8 = _ ∧ _ ∧ _
  have ra (mem : Memory) (v : Word) : readLE (store64 mem sp v) (sp + 0) 8 = v := by
    rw [show sp + 0 = sp from BitVec.add_zero _]
    exact readLE_store64 _ _ _
  constructor
  · change readLE (store64 (store64 (store64 m sp (r 1)) (sp + 192) (r 10))
      (sp + 200) (r 11)) sp 8 = r 1
    nth_rw 4 [← show sp + 0 = sp from BitVec.add_zero _]
    simp (disch := decide) only [store64, DisjointRead.read_field]
    exact ra _ _
  · dsimp only [saved]
    have word (mem : Memory) (a v : Word) : readLE (storeLE 8 mem a v) a 8 = v :=
      readLE_store64 mem a v
    simp (disch := decide) only [store64, word, DisjointRead.read_field, and_self]

/-- The register file immediately before the write-barrier capacity test. -/
def capacityRegs (r : Nat → Word) (p start limit : Word) : Nat → Word :=
  put (put (put (put r 2 (frame (r 2))) 10 p) 11 (start + 24)) 31 limit

/-- From its actual entry the reservation code loads both bounds from the
current P and reaches its capacity test with the candidate new cursor in x11. -/
theorem reaches_capacity (r : Nat → Word) (m : Memory) (machine p start limit : Word)
    (mapped : Text.Mapped Reserve.entry Reserve.image m)
    (textSafe : DisjointRead (frame (r 2)) 216 Reserve.entry Reserve.image.size)
    (g : readLE m (r 27 + 48) 8 = machine)
    (gSafe : DisjointRead (frame (r 2)) 216 (r 27 + 48) 8)
    (proc : readLE m (machine + 208) 8 = p)
    (procSafe : DisjointRead (frame (r 2)) 216 (machine + 208) 8)
    (next : readLE m (nextSlot p) 8 = start)
    (nextSafe : DisjointRead (frame (r 2)) 216 (nextSlot p) 8)
    (ending : readLE m (endSlot p) 8 = limit)
    (endSafe : DisjointRead (frame (r 2)) 216 (endSlot p) 8)
    (request : r 24 = 24) :
    Reaches ⟨Reserve.entry, r, m⟩
      ⟨Reserve.entry + 38, capacityRegs r p start limit, saved r m⟩ := by
  suffices arrived : Arrives ⟨Reserve.entry, r, m⟩ (fun t =>
      t = ⟨Reserve.entry + 38, capacityRegs r p start limit, saved r m⟩) by
    obtain ⟨_, path, rfl⟩ := arrived
    exact path
  have m1 := mapped.afterStore 8 (r 1) (saveBase textSafe)
  have m2 := m1.afterStore 8 (r 10) (textSafe.storeField 192 8 (by decide))
  have m3 : Text.Mapped Reserve.entry Reserve.image (saved r m) :=
    m2.afterStore 8 (r 11) (textSafe.storeField 200 8 (by decide))
  have gRead := (readSaved gSafe m).trans g
  have pRead := (readSaved procSafe m).trans proc
  have nextRead := (readSaved nextSafe m).trans next
  have endRead := (readSaved endSafe m).trans ending
  symbol_step (Reserve.entry, Reserve.image, mapped) 0 4 (.sd 2 1 (-216))
  symbol_step (Reserve.entry, Reserve.image, m1) 4 4 (.addi 2 2 (-216))
  symbol_step (Reserve.entry, Reserve.image, m1) 8 2 (.sd 2 1 0)
  change Arrives ⟨_, _, store64 (store64 m (frame (r 2)) (r 1)) (frame (r 2)) (r 1)⟩ _
  rw [store64_twice]
  symbol_step (Reserve.entry, Reserve.image, m1) 10 2 (.sd 2 10 192)
  symbol_step (Reserve.entry, Reserve.image, m2) 12 2 (.sd 2 11 200)
  change Arrives ⟨_, _, saved r m⟩ _
  symbol_step (Reserve.entry, Reserve.image, m3) 14 4 (.load 10 27 8 48)
  rw [gRead]
  symbol_step (Reserve.entry, Reserve.image, m3) 18 2 (.load 10 10 8 208)
  rw [pRead]
  symbol_step (Reserve.entry, Reserve.image, m3) 20 2 (.lui 31 0x2000)
  symbol_step (Reserve.entry, Reserve.image, m3) 22 2 (.add 31 31 10)
  symbol_step (Reserve.entry, Reserve.image, m3) 24 4 (.load 11 31 8 0x550)
  unfold nextSlot at nextRead
  rw [nextRead]
  symbol_step (Reserve.entry, Reserve.image, m3) 28 2 (.lui 31 0x2000)
  symbol_step (Reserve.entry, Reserve.image, m3) 30 2 (.add 31 31 10)
  symbol_step (Reserve.entry, Reserve.image, m3) 32 4 (.load 31 31 8 0x558)
  unfold endSlot at endRead
  rw [endRead]
  symbol_step (Reserve.entry, Reserve.image, m3) 36 2 (.add 11 11 24)
  rw [request]
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp (config := { contextual := true }) [capacityRegs, frame, put]
  grind only

/-- Starting at the runtime reservation entry with a request for three words,
sufficient buffer space yields a finite return. The old cursor becomes x24,
the cursor in memory advances by 24, and only the cursor and stack spills change. -/
theorem reserves_three (r : Nat → Word) (m : Memory) (machine p start limit : Word)
    (mapped : Text.Mapped Reserve.entry Reserve.image m)
    (textSafe : DisjointRead (frame (r 2)) 216 Reserve.entry Reserve.image.size)
    (cursorCode : Apart (nextSlot p) Reserve.entry Reserve.image.size)
    (g : readLE m (r 27 + 48) 8 = machine)
    (gSafe : DisjointRead (frame (r 2)) 216 (r 27 + 48) 8)
    (proc : readLE m (machine + 208) 8 = p)
    (procSafe : DisjointRead (frame (r 2)) 216 (machine + 208) 8)
    (next : readLE m (nextSlot p) 8 = start)
    (nextSafe : DisjointRead (frame (r 2)) 216 (nextSlot p) 8)
    (ending : readLE m (endSlot p) 8 = limit)
    (endSafe : DisjointRead (frame (r 2)) 216 (endSlot p) 8)
    (request : r 24 = 24) (room : start.toNat + 24 ≤ limit.toNat)
    (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨Reserve.entry, r, m⟩ (fun t => t.pc = r 1 ∧
      t.mem = store64 (saved r m) (nextSlot p) (start + 24) ∧
      t.regs = put (put r 24 start) 31 (0x2000 + p)) := by
  apply Finishes.prepend (reaches_capacity r m machine p start limit mapped textSafe g gSafe
    proc procSafe next nextSafe ending endSafe request)
  have m3 := mappedSaved r mapped textSafe
  have m4 := m3.afterStore 8 (start + 24) cursorCode
  have bound : ¬limit.toNat < (start + (24 : Word)).toNat := by
    rw [BitVec.toNat_add]
    have fits := limit.isLt
    change ¬ limit.toNat < (start.toNat + 24) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨ra, a0, a1⟩ := savedWords r m
  let out := store64 (saved r m) (nextSlot p) (start + 24)
  have raOut : readLE out (frame (r 2)) 8 = r 1 :=
    ((saveBase nextSafe).flip.read_store _ _).trans ra
  have a0Out : readLE out (frame (r 2) + 192) 8 = r 10 :=
    ((nextSafe.flip.field 192 8 (by decide)).read_store _ _).trans a0
  have a1Out : readLE out (frame (r 2) + 200) 8 = r 11 :=
    ((nextSafe.flip.field 200 8 (by decide)).read_store _ _).trans a1
  symbol_step (Reserve.entry, Reserve.image, m3) 38 4 (.bltu 31 11 30)
  simp (config := { decide := true }) only [capacityRegs, put_apply, ↓reduceIte]
  rw [ite_eq_right (fun h => bound (of_decide_eq_true h))]
  symbol_step (Reserve.entry, Reserve.image, m3) 42 2 (.lui 31 0x2000)
  symbol_step (Reserve.entry, Reserve.image, m3) 44 2 (.add 31 31 10)
  symbol_step (Reserve.entry, Reserve.image, m3) 46 4 (.sd 31 11 0x550)
  change Finishes ⟨_, _, out⟩ _
  symbol_step (Reserve.entry, Reserve.image, m4) 50 4 (.sub 24 11 24)
  rw [request, BitVec.add_sub_cancel]
  symbol_step (Reserve.entry, Reserve.image, m4) 54 2 (.load 10 2 8 192)
  rw [a0Out]
  symbol_step (Reserve.entry, Reserve.image, m4) 56 2 (.load 11 2 8 200)
  rw [a1Out]
  symbol_step (Reserve.entry, Reserve.image, m4) 58 2 (.load 1 2 8 0)
  rw [raOut]
  symbol_step (Reserve.entry, Reserve.image, m4) 60 4 (.addi 2 2 216)
  rw [show frame (r 2) + 216 = r 2 by unfold frame; rw [BitVec.add_assoc]; exact BitVec.add_zero _]
  apply retireReturn (Text.decodedStep (entry := Reserve.entry) (image := Reserve.image) (by decide)
    64 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ m4)
    ((Text.readText (by decide) m4 64 4 (by decide)).trans (by decide))
  refine ⟨by simpa [execute, reg, put] using aligned, rfl, ?_⟩
  funext i
  simp (config := { contextual := true }) [execute, put]
  grind only

/-- The runtime code mappings, per-P buffer fields and stack separation required
to reserve three pointer slots without flushing. The room bound uses naturals
so the new virtual address cannot wrap around. -/
structure Buffer (m : Memory) (sp g p start : Word) : Prop where
  /-- The call trampoline is mapped. -/
  trampoline : Text.Mapped Trampoline.entry Trampoline.image m
  /-- The three-pointer entry stub is mapped. -/
  stub : Text.Mapped Three.entry Three.image m
  /-- The reservation code is mapped. -/
  reserve : Text.Mapped Reserve.entry Reserve.image m
  /-- Spilling the runtime frame preserves its executing code. -/
  textSafe : DisjointRead (frame sp) 216 Reserve.entry Reserve.image.size
  /-- Advancing the cursor preserves the executing code. -/
  cursorCode : Apart (nextSlot p) Reserve.entry Reserve.image.size
  /-- The current goroutine's machine owns this P. -/
  proc : readLE m (readLE m (g + 48) 8 + 208) 8 = p
  /-- The goroutine's machine pointer survives the runtime frame. -/
  machineSafe : DisjointRead (frame sp) 216 (g + 48) 8
  /-- The machine's P pointer survives the runtime frame. -/
  procSafe : DisjointRead (frame sp) 216 (readLE m (g + 48) 8 + 208) 8
  /-- The next free byte is the beginning of the requested reservation. -/
  next : readLE m (nextSlot p) 8 = start
  /-- The next-free pointer survives the runtime frame. -/
  nextSafe : DisjointRead (frame sp) 216 (nextSlot p) 8
  /-- The end pointer survives the runtime frame. -/
  endSafe : DisjointRead (frame sp) 216 (endSlot p) 8
  /-- The requested 24 contiguous bytes fit before the exclusive buffer end. -/
  room : start.toNat + 24 ≤ (readLE m (endSlot p) 8).toNat

/-- From the actual trampoline, the Go runtime returns the old buffer cursor in
x24 and advances it by three words. The exact memory and register effects include
the runtime's stack frame and its x31 scratch register. -/
theorem returns_from_trampoline (r : Nat → Word) (m : Memory) (p start : Word)
    (heap : Buffer m (r 2) (r 27) p start) (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨Trampoline.entry, r, m⟩ (fun t => t.pc = r 1 ∧
      t.mem = store64 (saved r m) (nextSlot p) (start + 24) ∧
      t.regs = put (put r 24 start) 31 (0x2000 + p)) := by
  obtain ⟨⟨pc, regs, mem⟩, firstSteps, hpc, hm, hr⟩ :=
    enters_reservation r m heap.trampoline heap.stub
  change pc = _ at hpc
  change mem = m at hm
  change regs = _ at hr
  subst pc mem regs
  let cur := put (put r 31 (Trampoline.entry + (-0x20a000))) 24 24
  obtain ⟨before, t, last, ret, stepRet, pc, mem, regs⟩ :=
    reserves_three cur m _ p start _ heap.reserve heap.textSafe heap.cursorCode rfl heap.machineSafe
      heap.proc heap.procSafe heap.next heap.nextSafe rfl heap.endSafe rfl heap.room aligned
  refine ⟨before, t, firstSteps.trans last, ret, stepRet, pc, mem, ?_⟩
  rw [regs]
  funext i
  simp (config := { contextual := true }) [cur, put]

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier
