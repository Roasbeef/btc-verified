import BtcVerified.Impl.Btcd.RiscV.SuccessLookupEntry
import BtcVerified.Impl.Btcd.RiscV.SuccessFirstProbeHit

/-!
  # Returning from the linked success-opcode lookup

  The proof starts at runtime.mapaccess2 with the caller's map and key. The
  key byte, map seed, process key, selected table and first group all come
  from that entry state.

  Checked claims:
  * If the first group contains a vacant lane and none of its tags match,
    the linked lookup returns the runtime zero-value address and false.
  * If its first matching lane holds the key byte, the lookup returns the
    inline element address and true.
  * Both calls restore the caller's link, stack and goroutine. Their exact
    stack writes preserve every read outside the combined frames.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.LookupReturn

open LookupEntry

private theorem unwind (sp : Word) : MapLookup.frame sp + 104 = sp := by
  unfold MapLookup.frame
  rw [BitVec.add_assoc]
  exact BitVec.add_zero _

/-- When the first selected group has a vacant slot and no matching tag,
mapaccess2 retires its linked RET with the runtime zero-value pointer and false.
It restores the entry link, stack and goroutine and leaves just the hash and probe spills. -/
theorem first_group_miss (r : Nat → Word) (m : Memory) (table groups control : Word)
    (v : Layout r m table groups control)
    (noMatch : ∀ i : Fin 8, control.extractLsb' (8 * i.val) 8 ≠
      ((opcodeHash r m).truncate 7).zeroExtend 8)
    (vacant : ∃ i : Fin 8, control.extractLsb' (8 * i.val) 8 = 0x80) :
    Finishes ⟨MapLookup.entry, r, m⟩ (fun s => s.pc = r 1 ∧ s.regs 1 = r 1 ∧
      s.regs 2 = r 2 ∧ s.regs 10 = ProbeData.zeroVal ∧ s.regs 11 = 0 ∧ s.regs 27 = r 27 ∧
      s.mem = FirstProbe.memory (memory r m) (MapLookup.frame (r 2)) table groups (opcodeHash r m) ∧
      ∀ a n, MapLookup.OutsideHashFrames (r 2) a n → readLE s.mem a n = readLE m a n) := by
  obtain ⟨⟨_, regs, _⟩, path, rfl, sp, g, hash, rfl, view⟩ :=
    reaches_probe r m table groups control v
  dsimp only at sp g hash view
  apply Finishes.prepend path
  have link := (saved_arguments r m).1
  have aligned : readLE (memory r m) (regs 2) 8 &&& ~~~1 = readLE (memory r m) (regs 2) 8 := by
    rw [sp, link]
    exact v.aligned
  obtain ⟨before, after, p, ins, ret, pc, ra, stack, pointer, flag, goroutine, writes⟩ :=
    FirstProbe.first_group_miss regs (memory r m) (r 11) table groups control view
      (hash ▸ noMatch) vacant aligned
  rw [sp, link] at pc ra
  rw [sp, unwind] at stack
  rw [sp, hash] at writes
  refine ⟨before, after, p, ins, ret, pc, ra, stack, pointer, flag, goroutine.trans g, writes, ?_⟩
  intro a n safe
  rw [writes, FirstProbe.read_memory _ _ _ _ _ _ _ (probeSafe safe)]
  exact read_memory r m _ _ safe

/-- The lookup and hash spills preserve the inline-key type, equality function,
lane table and compared bytes, leaving them disjoint from the first probe frame. -/
theorem keyView (r : Nat → Word) (m : Memory) (key : Word)
    (k : FirstProbe.KeyView m (Hash8.frame (MapLookup.frame (r 2))) (r 12) key 168) :
    FirstProbe.KeyView (memory r m) (MapLookup.frame (r 2)) (r 12) key := by
  have read (a n) (mem : (a, n) ∈ FirstProbe.keyRanges (r 12) key) :=
    read_memory r m a n (k.safe a n mem)
  refine ⟨mapped_memory r m k.equalCode (k.safe _ _ (by simp [FirstProbe.keyRanges])),
    mapped_memory r m k.table (k.safe _ _ (by simp [FirstProbe.keyRanges])), ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, fun a n ha => probeSafe (k.safe a n ha)⟩
  · exact (read _ _ (by simp [FirstProbe.keyRanges])).trans k.multiplier
  · exact (read _ _ (by simp [FirstProbe.keyRanges])).trans k.stride
  · exact (read _ _ (by simp [FirstProbe.keyRanges])).trans k.element
  · exact (read _ _ (by simp [FirstProbe.keyRanges])).trans k.flags
  · exact (read _ _ (by simp [FirstProbe.keyRanges])).trans k.keyType
  · exact (read _ _ (by simp [FirstProbe.keyRanges])).trans k.equalPtr
  · exact (read _ _ (by simp [FirstProbe.keyRanges])).trans k.equalFn

/-- When the first matching control byte's slot holds the query byte, the linked
lookup retires its RET with that slot's element pointer and true. It restores
the entry link, stack and goroutine and preserves all reads outside its stack writes. -/
theorem first_group_hit (r : Nat → Word) (m : Memory) (table groups control : Word) (i : Fin 8)
    (v : Layout r m table groups control)
    (k : FirstProbe.KeyView m (Hash8.frame (MapLookup.frame (r 2))) (r 12)
      (ProbeKey.slot (FirstProbe.group m table groups (opcodeHash r m)) i) 168)
    (sameTag : control.extractLsb' (8 * i.val) 8 = ((opcodeHash r m).truncate 7).zeroExtend 8)
    (earlier : ∀ j : Fin 8, j.val < i.val → control.extractLsb' (8 * j.val) 8 ≠
      ((opcodeHash r m).truncate 7).zeroExtend 8)
    (equal : m (r 12) = m (ProbeKey.slot (FirstProbe.group m table groups (opcodeHash r m)) i)) :
    Finishes ⟨MapLookup.entry, r, m⟩ (fun s => s.pc = r 1 ∧ s.regs 1 = r 1 ∧
      s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧
      s.regs 10 = ProbeKey.slot (FirstProbe.group m table groups (opcodeHash r m)) i +
        ProbeData.elemOffset ∧ s.regs 11 = 1 ∧
      s.mem = FirstProbe.hitMemory (memory r m) (MapLookup.frame (r 2)) table groups
        (opcodeHash r m) control i ∧
      ∀ a n, MapLookup.OutsideHashFrames (r 2) a n → readLE s.mem a n = readLE m a n) := by
  let key := ProbeKey.slot (FirstProbe.group m table groups (opcodeHash r m)) i
  obtain ⟨⟨_, regs, _⟩, path, rfl, sp, g, hash, rfl, view⟩ :=
    reaches_probe r m table groups control v
  dsimp only at sp g hash view
  apply Finishes.prepend path
  have link := (saved_arguments r m).1
  have savedKey := (saved_arguments r m).2.2.2
  have selected := group_memory r m table groups control v
  have query : readLE (memory r m) (regs 2 + 128) 8 = r 12 := by rw [sp, savedKey]
  have slotEq : ProbeKey.slot (FirstProbe.group (memory r m) table groups (regs 10)) i = key := by
    rw [hash, selected]
  have byte (a : Word) (h : MapLookup.OutsideHashFrames (r 2) a 1) : memory r m a = m a := by
    have b := read_memory r m a 1 h
    rw [readByte, readByte] at b
    simpa using congrArg (BitVec.truncate 8) b
  have eq : memory r m (r 12) = memory r m key := by
    rw [byte _ (k.safe _ _ (by simp [FirstProbe.keyRanges])),
      byte _ (k.safe _ _ (by simp [FirstProbe.keyRanges, key]))]
    exact equal
  have aligned : readLE (memory r m) (regs 2) 8 &&& ~~~1 = readLE (memory r m) (regs 2) 8 := by
    rw [sp, link]; exact v.aligned
  obtain ⟨before, after, p, ins, ret, pc, ra, stack, goroutine, pointer, flag, writes⟩ :=
    FirstProbe.first_group_hit regs (memory r m) (r 11) table groups control i view
      (by rw [query, slotEq, sp]; exact keyView r m key k) (hash ▸ sameTag) (hash ▸ earlier)
      (by rw [query, slotEq]; exact eq) aligned
  rw [sp, link] at pc ra
  rw [sp, unwind] at stack
  rw [slotEq] at pointer
  rw [sp, hash] at writes
  refine ⟨before, after, p, ins, ret, pc, ra, stack, goroutine.trans g, pointer, flag, writes, ?_⟩
  intro a n safe
  rw [writes, FirstProbe.read_hitMemory _ _ _ _ _ _ _ _ _ (probeSafe safe)]
  exact read_memory r m _ _ safe

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.LookupReturn
