import BtcVerified.Impl.Btcd.RiscV.SuccessScanOneHit
import BtcVerified.Impl.Btcd.RiscV.SuccessCollisionMiss

/-!
  # Exhausting a singleton script after a tag collision

  The linked scanner passes its stack-resident opcode byte to runtime.mapaccess2.
  When the single candidate holds a different byte, the scanner retries Next on
  the same tokenizer. Its cursor is one and its original slice contains one byte.

  Checked claims:
  * An unequal inline key and a vacancy make the scanner retry and return false.
  * The linked RET restores the caller's link, stack and goroutine. Reads outside
    the scanner and callee frames retain their entry values.
  * The independent BIP342 scan exhausts the represented nonsuccess opcode.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.ScanCollision

set_option maxRecDepth 8192

private theorem singleton_exhausted (op : UInt8) (one : OpcodeTable.width op = 1)
    (ordinary : Script.isOpSuccess op = false) : Script.OpSuccessScan.scan [op] = .exhausted := by
  apply (Script.OpSuccessScan.scan_eq_iff [op] _).mpr
  exact ⟨[], Relation.ReflTransGen.single ⟨ordinary, ⟨op, []⟩,
    OpcodeTable.read_of_width_one op [] one⟩, trivial⟩

private theorem next_length_safe (sp : Word) :
    MapLookup.OutsideHashFrames sp ((sp + 48) + 8) 8 := by
  simpa [MapLookup.OutsideHashFrames, Hash8.frame, MapLookup.frame, BitVec.add_assoc] using
    DisjointRead.atOffsets sp (dst := -136) (src := 56) (width := 168) (count := 8) (by decide)

private theorem next_cursor_safe (sp : Word) :
    MapLookup.OutsideHashFrames sp ((sp + 48) + 28) 4 := by
  simpa [MapLookup.OutsideHashFrames, Hash8.frame, MapLookup.frame, BitVec.add_assoc] using
    DisjointRead.atOffsets sp (dst := -136) (src := 76) (width := 168) (count := 4) (by decide)

private theorem finish_retry (r y : Nat → Word) (m out : Memory) (op : UInt8)
    (t : FirstTokenInput r m op []) (keep : Protects (r 2) m out)
    (saved : readLE out (frame (r 2)) 8 = r 1) (aligned : r 1 &&& ~~~1 = r 1)
    (stack : y 2 = frame (r 2)) (goroutine : y 27 = r 27) (miss : y 11 = 0)
    (stopped : Tokenizer.Stopped out (frame (r 2) + 48)) :
    Finishes ⟨entry + 226, y, out⟩ (ReturnedEmpty r m) := by
  have code := mappedOfReads keep t.scan.1 t.scan.2
  apply Finishes.prepend (retries_after_lookup y out code (by rw [miss]; decide))
  symbol_step (entry, image, code) 178 2 (.addi 10 2 48)
  symbol_step (entry, image, code) 180 4 (.jal 1 30596)
  let args := put (put (put y 5 0) 10 (y 2 + 48)) 1 (entry + 184)
  exact returns_false_of_next_stopped r args m out t.scan.1 t.scan.2 t.next.1 t.next.2 t.room
    t.guardSafe keep saved aligned rfl stack (congrArg (· + (48 : Word)) stack) goroutine
    (show Tokenizer.Stopped out (y 2 + 48) from stack ▸ stopped)

/-- A complete one-byte nonsuccess script whose first probed group contains a
single colliding inline key and a vacancy exhausts the scanner. The machine
returns false, restores the original link, stack and goroutine, and preserves
the saved link and every read outside its combined frames. -/
theorem returns_false (r : Nat → Word) (m : Memory) (op : UInt8)
    (table groups control : Word) (i : Fin 8) (t : FirstTokenInput r m op [])
    (v : OneHit.MapInput r m op table groups control i)
    (single : GroupMatch.candidateMask control ((OneHit.opcodeHash m op).truncate 7) =
      ProbeKey.laneBit i)
    (different : op.toBitVec ≠ m (OneHit.key m table groups op i))
    (vacant : ∃ j : Fin 8, control.extractLsb' (8 * j.val) 8 = 0x80)
    (ordinary : Script.isOpSuccess op = false) (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨entry, r, m⟩ (fun s => s.pc = r 1 ∧ s.regs 1 = r 1 ∧ s.regs 2 = r 2 ∧
      s.regs 10 = 0 ∧ s.regs 27 = r 27 ∧ readLE s.mem (frame (r 2)) 8 = r 1 ∧
      Protects (r 2) m s.mem) ∧ Script.OpSuccessScan.scan [op] = .exhausted := by
  refine ⟨?_, singleton_exhausted op t.one ordinary⟩
  obtain ⟨⟨pc, x, live⟩, start, call⟩ := calls_map_with_first_token r m op [] t
  have pcEq : pc = mapEntry := call.1
  subst pc
  apply Finishes.prepend start
  obtain ⟨shape, hash, group⟩ := OneHit.layout r x m live op [] table groups control i t v call
  have keys := OneHit.keysAtCall r x m live op table groups control i v call
  obtain ⟨_, link, sp, g, _, _, _, byte, saved, _, length, _, cursor, _, _, keep⟩ := call
  dsimp only at link sp g byte saved length cursor keep
  have ne : live (x 12) ≠ live (OneHit.key m table groups op i) := by
    rw [byte]
    have read := keep (OneHit.key m table groups op i) 1
      (v.keys.safe _ 1 (by simp [FirstProbe.keyRanges]))
    rw [readByte, readByte] at read
    exact fun eq => different (eq.trans (by simpa using congrArg (BitVec.truncate 8) read))
  obtain ⟨_, ⟨pc, y, out⟩, mapPath, _, ret, pcEq, _, spEq, _, flag, gEq, memEq, after⟩ :=
    CollisionMiss.returns_false x live table groups control i shape
      (by rw [group]; exact keys) (hash ▸ single) (by rw [group]; exact ne) vacant
  dsimp only at pcEq spEq gEq flag memEq after
  rw [link] at pcEq
  subst pc
  apply Finishes.prepend (mapPath.tail ret)
  have caller : readLE out (frame (r 2)) 8 = r 1 := by
    rw [memEq, ← sp, OneHit.callerLink]
    exact sp ▸ saved
  have protect : Protects (r 2) m out := fun a n safe =>
    (after a n (sp ▸ OneHit.lookupSafe safe)).trans (keep a n safe)
  apply finish_retry r y m out op t protect caller aligned (spEq.trans sp) (gEq.trans g) flag
  apply Or.inr
  let tok := frame (r 2) + 48
  have lenSafe : MapLookup.OutsideHashFrames (x 2) (tok + 8) 8 := by
    rw [sp]; exact next_length_safe _
  have posSafe : MapLookup.OutsideHashFrames (x 2) (tok + 28) 4 := by
    rw [sp]; exact next_cursor_safe _
  change Tokenizer.signed32 (readLE out (tok + 8) 8) ≤ Tokenizer.signed32 (readLE out (tok + 28) 4)
  rw [after _ _ lenSafe, after _ _ posSafe, show readLE live (tok + 8) 8 = _ from length,
    show Tokenizer.signed32 (readLE live (tok + 28) 4) = 1 from cursor, t.length]
  exact Int.le_refl 1

/-- For the replay's control word, seed and process keys, the singleton script
0x54 collides with the resident 0x89. The scanner returns false with its caller
state restored, and the independent scan reports exhaustion. -/
theorem returns_false_for_0x54 (r : Nat → Word) (m : Memory) (table groups : Word)
    (t : FirstTokenInput r m 0x54 [])
    (v : OneHit.MapInput r m 0x54 table groups 0x80808009255d7b49 0)
    (seed : readLE m (readLE m mapSlot 8 + 8) 8 = 0x123456789abcdef)
    (key₀ : readLE m hashKey 8 = 0x1020304050607080)
    (key₁ : readLE m (hashKey + 8) 8 = 0x8877665544332211)
    (resident : m (OneHit.key m table groups 0x54 0) = 0x89)
    (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨entry, r, m⟩ (fun s => s.pc = r 1 ∧ s.regs 1 = r 1 ∧ s.regs 2 = r 2 ∧
      s.regs 10 = 0 ∧ s.regs 27 = r 27 ∧ readLE s.mem (frame (r 2)) 8 = r 1 ∧
      Protects (r 2) m s.mem) ∧ Script.OpSuccessScan.scan [0x54] = .exhausted := by
  have hash : OneHit.opcodeHash m 0x54 = CollisionMiss.replayHash 0x54 := by
    unfold OneHit.opcodeHash CollisionMiss.replayHash
    rw [seed, key₀, key₁, show (0x54 : UInt8).toBitVec = (0x54 : BitVec 8) by decide]
  apply returns_false r m 0x54 table groups 0x80808009255d7b49 0 t v
  · rw [hash, CollisionMiss.replay_collision.1]
    exact CollisionMiss.replay_collision.2.2.2.2
  · rw [resident]; decide
  · exact ⟨5, by decide⟩
  · decide
  · exact aligned

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.ScanCollision
