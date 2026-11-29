import BtcVerified.Impl.Btcd.RiscV.SuccessScan
import BtcVerified.Impl.Btcd.RiscV.SuccessConstructor
import BtcVerified.Impl.Btcd.RiscV.SuccessScanCopy
import BtcVerified.Impl.Btcd.RiscV.Tokenizer

/-!
  # The linked OP_SUCCESSx scanner on an empty script

  The scanner, constructor and tokenizer check the goroutine's stack guard.
  The deepest frame begins 400 bytes below the scanner's original stack
  pointer. The scanner also uses an eight-byte argument slot at sp + 8.

  Checked claims:
  * Starting at ScriptHasOpSuccess with script length zero, the linked scanner
    returns false to its caller, matching exhaustion of the BIP342 scan.
  * The original stack pointer, return address, goroutine and saved return word survive.
    Reads outside the stack and argument area keep their entry values.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan

set_option maxRecDepth 8192

/-- The 416 bytes beginning at the constructor's frame include all three
frames and the caller's script-pointer argument slot. -/
def OutsideFrames (sp a : Word) (n : Nat) : Prop :=
  DisjointRead (Constructor.frame (frame sp)) 416 a n

private abbrev Protects (sp : Word) (before after : Memory) : Prop :=
  ∀ a n, OutsideFrames sp a n → readLE after a n = readLE before a n

private theorem mappedOfReads {sp a : Word} {bytes : Array (BitVec 8)} {before after : Memory}
    (keep : Protects sp before after) (mapped : Text.Mapped a bytes before)
    (safe : OutsideFrames sp a bytes.size) : Text.Mapped a bytes after := by
  intro i hi
  have read := keep _ _ (safe.field i 1 (by omega))
  rw [readByte, readByte] at read
  have byte := congrArg (BitVec.truncate 8) read
  exact (by simpa using byte : after (a + BitVec.ofNat 64 i) = before (a + BitVec.ofNat 64 i))
    |>.trans (mapped i hi)

private theorem scannerSlot {sp a : Word} {n : Nat} (h : OutsideFrames sp a n) :
    Apart (frame sp) a n := by
  simpa [Constructor.frame, frame, BitVec.add_assoc] using h.storeField 176 8 (by decide)

private theorem argumentSlot {sp a : Word} {n : Nat} (h : OutsideFrames sp a n) :
    Apart (sp + 8) a n := by
  simpa [Constructor.frame, frame, BitVec.add_assoc] using h.storeField 408 8 (by decide)

private theorem constructorArea {sp a : Word} {n : Nat} (h : OutsideFrames sp a n) :
    DisjointRead (Constructor.frame (frame sp)) 200 a n := fun j hj =>
  le_trans (by decide : 200 ≤ 416) (h j hj)

private theorem copyArea {sp a : Word} {n : Nat} (h : OutsideFrames sp a n) :
    DisjointRead (frame sp + 48) 176 a n := by
  simpa [Constructor.frame, frame, BitVec.add_assoc] using h.storeField 224 176 (by decide)

private theorem nextSlot {sp a : Word} {n : Nat} (h : OutsideFrames sp a n) :
    Apart (Tokenizer.frame (frame sp)) a n := by
  simpa [Constructor.frame, Tokenizer.frame, frame, BitVec.add_assoc] using
    h.storeField 8 8 (by decide)

private theorem entryProtects (r : Nat → Word) (m : Memory) :
    Protects (r 2) m (entryMemory r m) := fun _ _ safe =>
  ((argumentSlot safe).read_store _ _).trans ((scannerSlot safe).read_store _ _)

private theorem constructorProtects (c : Nat → Word) (m : Memory) (sp : Word)
    (stack : c 2 = frame sp) : Protects sp m (Constructor.resultMemory c m) := by
  intro a n safe
  apply Constructor.read_resultMemory
  · rw [stack]
    exact fun i hi => le_trans (by decide : 8 ≤ 416) (safe i hi)
  · rw [stack]
    exact safe.storeField 48 88 (by decide)
  · rw [stack]
    exact safe.storeField 192 8 (by decide)

private theorem entryReturn (r : Nat → Word) (m : Memory) :
    readLE (entryMemory r m) (frame (r 2)) 8 = r 1 := by
  have sep : Apart (r 2 + 8) (frame (r 2)) 8 :=
    DisjointRead.atOffsets (r 2) (dst := 8) (src := -224) (by decide)
  exact (sep.read_store _ _).trans (readLE_store64 _ _ _)

private theorem constructorReturn (c : Nat → Word) (m : Memory) (sp : Word)
    (stack : c 2 = frame sp) :
    readLE (Constructor.resultMemory c m) (frame sp) 8 = readLE m (frame sp) 8 := by
  let base := Constructor.frame (c 2)
  have ra : frame sp = base + 176 := by simp [base, stack, Constructor.frame, BitVec.add_assoc]
  rw [ra]
  apply Constructor.read_resultMemory
  · have h := DisjointRead.atOffsets base (dst := 0) (src := 176) (width := 8) (count := 8)
      (by decide +kernel)
    rw [show base + 0 = base from BitVec.add_zero _] at h
    exact h
  · exact DisjointRead.atOffsets base (by decide +kernel)
  · exact DisjointRead.atOffsets base (by decide +kernel)

private theorem stackGuard {limit sp : Word} (room : limit.toNat + 272 < sp.toNat)
    (k : Nat) (hk : k ≤ 272) : limit.toNat < (sp - BitVec.ofNat 64 k).toNat := by
  have small : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub_of_le (show BitVec.ofNat 64 k ≤ sp from
    (show (BitVec.ofNat 64 k).toNat ≤ sp.toNat by omega)), small]
  omega

/-- The scanner has returned false to its caller, restored the link and stack
pointer, and preserved the goroutine, saved link and every read outside its call frames. -/
def ReturnedEmpty (r : Nat → Word) (m : Memory) (s : State) : Prop :=
  s.pc = r 1 ∧ s.regs 1 = r 1 ∧ s.regs 2 = r 2 ∧ s.regs 10 = 0 ∧ s.regs 27 = r 27 ∧
  readLE s.mem (frame (r 2)) 8 = r 1 ∧
  ∀ a n, OutsideFrames (r 2) a n → readLE s.mem a n = readLE m a n

private theorem finishEmpty (r args : Nat → Word) (m packed : Memory)
    (scanCode : Text.Mapped entry image m) (scanSafe : OutsideFrames (r 2) entry image.size)
    (nextCode : Text.Mapped Tokenizer.entry Tokenizer.image m)
    (nextSafe : OutsideFrames (r 2) Tokenizer.entry Tokenizer.image.size)
    (room : (readLE m (r 27 + 16) 8).toNat + 272 < (r 2).toNat)
    (guardSafe : OutsideFrames (r 2) (r 27 + 16) 8)
    (protects : Protects (r 2) m packed) (saved : readLE packed (frame (r 2)) 8 = r 1)
    (aligned : r 1 &&& ~~~1 = r 1)
    (link : args 1 = entry + 184) (stack : args 2 = frame (r 2))
    (receiver : args 10 = frame (r 2) + 48) (goroutine : args 27 = r 27)
    (stops : Tokenizer.Stopped packed (args 10)) :
    Finishes ⟨Tokenizer.entry, args, packed⟩ (ReturnedEmpty r m) := by
  let base := frame (r 2)
  have space : (readLE packed (args 27 + 16) 8).toNat < (args 2 + (-40)).toNat := by
    rw [goroutine, protects _ _ guardSafe, stack, frame, BitVec.add_assoc]
    change _ < (r 2 + (-264)).toNat
    rw [BitVec.add_neg_eq_sub]
    exact stackGuard room 264 (by decide)
  have object : Apart (Tokenizer.frame (args 2)) (args 10) 88 := by
    rw [stack, receiver]
    exact DisjointRead.atOffsets base (dst := -168) (src := 48) (by decide +kernel)
  have text := mappedOfReads protects nextCode nextSafe
  have noCode : Apart (Tokenizer.frame (args 2)) Tokenizer.entry Tokenizer.image.size := by
    rw [stack]
    exact nextSlot nextSafe
  have retAligned : args 1 &&& ~~~1 = args 1 := by rw [link]; decide
  obtain ⟨before, ⟨pc, regs, mem⟩, prefixSteps, _, stepRet, nextPost⟩ :=
    Tokenizer.returns_false_of_stopped args packed text space noCode object retAligned stops
  obtain ⟨hpc, result, hm, keeps⟩ := nextPost
  change pc = args 1 at hpc
  change mem = store64 packed (Tokenizer.frame (args 2)) (args 1) at hm
  change regs 10 = 0 at result
  have restSP : regs 2 = base :=
    (keeps 2 (by decide) (by decide) (by decide) (by decide)).trans stack
  rw [link] at hpc
  rw [link, stack] at hm
  subst pc mem
  apply Finishes.prepend (prefixSteps.tail stepRet)
  have safeRA : Apart (Tokenizer.frame base) base 8 := by
    have h := DisjointRead.atOffsets base (dst := -168) (src := 0) (width := 8) (count := 8)
      (by decide +kernel)
    rw [show base + 0 = base from BitVec.add_zero _] at h
    exact h
  have savedRA := (safeRA.read_store packed (entry + 184)).trans saved
  have scanner := (mappedOfReads protects scanCode scanSafe).afterStore 8 (entry + 184)
    (nextSlot scanSafe)
  obtain ⟨last, out, tail, ret, step, pc, ra, sp, zero, keptG, same⟩ :=
    returns_false_after_next regs _ (r 2) (r 1) scanner restSP savedRA aligned (by simp [result])
  have nextG : regs 27 = args 27 := keeps 27 (by decide) (by decide) (by decide) (by decide)
  refine ⟨last, out, tail, ret, step, pc, ra, sp, zero, keptG.trans (nextG.trans goroutine), ?_, ?_⟩
  · rw [same]
    exact savedRA
  · intro a n safe
    rw [same]
    exact ((nextSlot safe).read_store _ _).trans (protects _ _ safe)

/-- From the scanner entry an empty slice returns false and the independent
BIP342 scan reports exhaustion. The constructor, tokenizer and scanner all
return through their linked RETs. The stack bound covers their three guards. -/
theorem returns_false_of_empty (r : Nat → Word) (m : Memory)
    (scanCode : Text.Mapped entry image m)
    (ctorCode : Text.Mapped Constructor.entry Constructor.image m)
    (nextCode : Text.Mapped Tokenizer.entry Tokenizer.image m)
    (scanSafe : OutsideFrames (r 2) entry image.size)
    (ctorSafe : OutsideFrames (r 2) Constructor.entry Constructor.image.size)
    (nextSafe : OutsideFrames (r 2) Tokenizer.entry Tokenizer.image.size)
    (guardSafe : OutsideFrames (r 2) (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat + 272 < (r 2).toNat)
    (aligned : r 1 &&& ~~~1 = r 1) (empty : r 11 = 0) :
    Finishes ⟨entry, r, m⟩ (ReturnedEmpty r m) ∧
      BtcVerified.Script.OpSuccessScan.scan [] = .exhausted := by
  refine ⟨?_, by rw [BtcVerified.Script.OpSuccessScan.scan]⟩
  have firstGuard : (readLE m (r 27 + 16) 8).toNat < (r 2 + (-96)).toNat := by
    rw [BitVec.add_neg_eq_sub]
    exact stackGuard room 96 (by decide)
  obtain ⟨⟨pc, c, mem⟩, first, hpc, link, sp, version, _, length, _, g, hm⟩ :=
    calls_constructor r m scanCode firstGuard (scannerSlot scanSafe) (argumentSlot scanSafe)
  change pc = _ at hpc
  change mem = _ at hm
  subst pc mem
  apply Finishes.prepend first
  change c 1 = _ at link
  change c 2 = _ at sp
  change c 12 = _ at length
  change c 27 = _ at g
  have keepEntry := entryProtects r m
  have ctorGuard : (readLE (entryMemory r m) (c 27 + 16) 8).toNat < (c 2 + (-48)).toNat := by
    rw [g, keepEntry _ _ guardSafe, sp, frame, BitVec.add_assoc]
    change _ < (r 2 + (-272)).toNat
    rw [BitVec.add_neg_eq_sub]
    exact stackGuard room 272 (by decide)
  have ctorArea : DisjointRead (Constructor.frame (c 2)) 200
      Constructor.entry Constructor.image.size := by rw [sp]; exact constructorArea ctorSafe
  have ctorAligned : c 1 &&& ~~~1 = c 1 := by rw [link]; decide
  obtain ⟨_, ⟨pc, body, mem⟩, init, _, stepCtor, returned⟩ :=
    Constructor.returns_initialized c _ (mappedOfReads keepEntry ctorCode ctorSafe)
      version ctorGuard ctorArea ctorAligned
  obtain ⟨pcAfter, _, bodySP, bodyG, _, bodyLen, _, _, cursor, _, _, _, _, _, _, _, memAfter⟩ :=
    returned
  change pc = c 1 at pcAfter
  change mem = _ at memAfter
  rw [link] at pcAfter
  subst pc mem
  apply Finishes.prepend (init.tail stepCtor)
  have bodyStack : body 2 = frame (r 2) := bodySP.trans sp
  have bodyGoroutine : body 27 = r 27 := bodyG.trans g
  have bodyEmpty : body 11 = 0 := (bodyLen.trans length).trans empty
  change body 14 = 0 at cursor
  let initialized := Constructor.resultMemory c (entryMemory r m)
  have keepInit : Protects (r 2) m initialized := fun a n safe =>
    (constructorProtects c _ _ sp a n safe).trans (keepEntry a n safe)
  have localArea : DisjointRead (body 2 + 48) 176 entry image.size := by
    rw [bodyStack]
    exact copyArea scanSafe
  obtain ⟨⟨pc, args, mem⟩, copied, hpc, nextLink, nextSP, receiver, goroutine, hm⟩ :=
    calls_next body initialized (mappedOfReads keepInit scanCode scanSafe) localArea
  change pc = _ at hpc
  change mem = _ at hm
  subst pc mem
  apply Finishes.prepend copied
  change args 10 = body 2 + 48 at receiver
  let packed := copyMemory body initialized
  have keepCopy : Protects (r 2) m packed := by
    intro a n safe
    apply Eq.trans (read_copyMemory body initialized a n ?_) (keepInit a n safe)
    rw [bodyStack]
    exact copyArea safe
  have raSafe : DisjointRead (body 2 + 48) 176 (frame (r 2)) 8 := by
    rw [← bodyStack]
    have h := DisjointRead.atOffsets (body 2) (dst := 48) (src := 0) (width := 176) (count := 8)
      (by decide +kernel)
    rwa [show body 2 + 0 = body 2 from BitVec.add_zero _] at h
  have saved : readLE packed (frame (r 2)) 8 = r 1 :=
    (read_copyMemory body initialized _ _ raSafe).trans <|
      (constructorReturn c _ _ sp).trans (entryReturn r m)
  have fields := copied_fields body initialized
  have stopped : Tokenizer.Stopped packed (args 10) := by
    apply Or.inr
    rw [receiver, fields.length, fields.cursor, bodyEmpty, cursor]
    decide
  apply finishEmpty r args m packed scanCode scanSafe nextCode nextSafe room guardSafe
    keepCopy saved aligned nextLink (nextSP.trans bodyStack) _
    (goroutine.trans bodyGoroutine) stopped
  rw [receiver, bodyStack]

end BtcVerified.Impl.Btcd.RiscV.SuccessScan
