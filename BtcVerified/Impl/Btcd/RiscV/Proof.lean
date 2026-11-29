import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Impl.Btcd.Refinement

/-!
  # Total correctness of the linked RV64 finality helper

  Each instruction annotation supplies operands to the decoder certificate.
  Induction on the remaining inputs composes finite traces of the actual loop.

  Checked claims:
  * The linked function returns the shared finality verdict after a finite trace.
  * Its return word equals the existing Bitcoin rule on every represented call.
  * Final memory equals the entry memory after a single eight-byte spill.
-/

set_option maxRecDepth 8192

namespace BtcVerified.Impl.Btcd.RiscV

/-- All registers outside the function's observed write set retain their entry values. -/
def Kept (initial current : Nat → Word) : Prop :=
  ∀ j, j ≠ 5 → j ≠ 6 → j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 13 → current j = initial j

private theorem put_zero (r : Nat → Word) (v : Word) : put r 0 v = r := rfl

private theorem kept_write (initial r : Nat → Word) (d : Nat) (v : Word)
    (hd : d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 13)
    (hk : Kept initial r) : Kept initial (put r d v) := by
  intro j h5 h6 h7 h8 h9 h10 h13
  have ne : j ≠ d := by omega
  simpa [put_apply, ne] using hk j h5 h6 h7 h8 h9 h10 h13

/-- At return the PC is the caller's return address, x10 is the entire Boolean
word, and memory and the untouched registers have their specified values. -/
def Returned (initial : Nat → Word) (mem : Memory) (b : Bool) (s : State) : Prop :=
  s.pc = initial 1 ∧ s.regs 10 = (if b then 1 else 0) ∧ s.mem = mem ∧ Kept initial s.regs

private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w
private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

private theorem Kept.ra {initial current : Nat → Word} (h : Kept initial current) :
    current 1 = initial 1 :=
  h 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- Each annotation is checked by decoding the actual instruction parcels.
local macro "rv" off:num n:num op:term : tactic =>
  `(tactic|
    (apply advance (decodedStep $off $n $op (by decide) (by decide)
       (by decide) (by decide) _ _ (by assumption))
     simp (config := { decide := true }) only [execute, reg, put_apply, put_zero,
       ↓reduceIte, addZero, zeroAdd, State.pc, State.regs, State.mem]))

-- Record the retired RET as the final transition in the theorem statement.
local macro "rv_return" off:num : tactic =>
  `(tactic|
    (apply retireReturn (decodedStep $off 4 (.jalr 0 1 0) (by decide) (by decide)
       (by decide) (by decide) _ _ (by assumption))
       ((readText (by assumption) $off 4 (by decide)).trans (by decide))
     simp (config := { decide := true }) only [execute, reg, put_apply, put_zero,
       ↓reduceIte, addZero, zeroAdd, State.pc, State.regs, State.mem]))

private theorem loop (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (hm : Mapped m) (hk : Kept initial r) (hr : initial 1 &&& ~~~1 = initial 1)
    (hi : 0 ≤ (r 7).toInt)
    (hlen : (r 5).toInt = (r 7).toInt + (xs.length : Int))
    (slots : Slots m (r 6) xs) :
    Finishes ⟨entry + 128, r, m⟩ (Returned initial m (scanSequences xs).2) := by
  induction xs generalizing r with
  | nil =>
    have stop : (r 5).toInt ≤ (r 7).toInt := by simpa using hlen.le
    rv 128 4 (.bge 7 5 28)
    simp only [stop, decide_true, ite_true]
    rv 156 2 (.addi 10 0 1)
    rv_return 158
    have ra := hk.ra
    refine ⟨?_, rfl, rfl, kept_write _ _ 10 _ (by decide) hk⟩
    simpa only [ra, addZero] using hr
  | cons x xs ih =>
    have live : (r 7).toInt < (r 5).toInt := by simp at hlen; omega
    rv 128 4 (.bge 7 5 28)
    simp only [not_le.mpr live, decide_false, Bool.false_eq_true, ite_false]
    rv 132 2 (.add 8 0 6)
    rv 134 4 (.load 6 6 8 0)
    rv 138 4 (.load 6 6 4 88)
    rv 142 2 (.addi 9 0 (-1))
    rv 144 2 (.srli 9 9 32)
    rv 146 4 (.beq 6 9 (-24))
    obtain ⟨seqEq, tail⟩ := slots
    rw [seqEq]
    change Finishes ⟨(if x.zeroExtend 64 == 0xffffffff then _ else _), _, _⟩ _
    by_cases final : x = 0xffffffff
    · subst x
      simp only [show ((0xffffffff : BitVec 32).zeroExtend 64 == (0xffffffff : Word)) = true
        from rfl, ite_true]
      rv 122 4 (.addi 6 8 8)
      rv 126 2 (.addi 7 7 1)
      rw [scanSequences, ite_eq_left rfl]
      apply ih
      · repeat' apply kept_write _ _ _ _ (by decide)
        exact hk
      · change 0 ≤ (r 7 + 1).toInt
        have := (rangeIndex_progress (r 7) (r 5) hi live).1
        omega
      · change (r 5).toInt = (r 7 + 1).toInt + _
        have := (rangeIndex_progress (r 7) (r 5) hi live).1
        simp at hlen
        omega
      · exact tail
    · have ne : (x.zeroExtend 64 == (0xffffffff : Word)) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro eq
        apply final
        have h := congrArg (BitVec.truncate 32) eq
        change (x.setWidth 64).setWidth 32 = 0xffffffff at h
        simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
          BitVec.setWidth_eq] using h
      simp only [ne, Bool.false_eq_true, ite_false]
      rv 150 2 (.addi 10 0 0)
      rv_return 152
      have ra := hk.ra
      refine ⟨?_, ?_, rfl, ?_⟩
      · simpa only [ra, addZero] using hr
      · rw [scanSequences, ite_eq_right final]
        rfl
      · dsimp only
        repeat' apply kept_write _ _ _ _ (by decide)
        exact hk

private theorem compareCutoff (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (hm : Mapped m) (hk : Kept initial r) (hr : initial 1 &&& ~~~1 = initial 1)
    (hlen : (readLE m (r 5 + 16) 8).toInt = (xs.length : Int))
    (slots : Slots m (readLE m (r 5 + 8) 8) xs) :
    Finishes ⟨entry + 92, r, m⟩ (Returned initial m
      (if (r 6).toInt < (r 7).toInt then true else (scanSequences xs).2)) := by
  rv 92 4 (.blt 6 7 18)
  by_cases passed : (r 6).toInt < (r 7).toInt
  · simp only [passed, decide_true, ite_true]
    rv 110 2 (.addi 10 0 1)
    rv_return 112
    have ra := hk.ra
    exact ⟨ra ▸ hr, rfl, rfl, kept_write _ _ 10 _ (by decide) hk⟩
  · simp only [passed, decide_false, Bool.false_eq_true, ite_false]
    rv 96 4 (.load 6 5 8 8)
    rv 100 4 (.load 5 5 8 16)
    rv 104 2 (.addi 7 0 0)
    rv 106 4 (.jal 0 22)
    apply loop xs
    · exact hm
    · repeat' apply kept_write _ _ _ _ (by decide)
      exact hk
    · exact hr
    · change 0 ≤ (0 : Word).toInt
      decide
    · change (readLE m (r 5 + 16) 8).toInt = (0 : Word).toInt + _
      simpa only [Int.zero_add, show (0 : Word).toInt = 0 from rfl] using hlen
    · exact slots

private theorem epochBlock (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (hm : Mapped m) (hk : Kept initial r) (hr : initial 1 &&& ~~~1 = initial 1)
    (hlen : (readLE m (r 5 + 16) 8).toInt = (xs.length : Int))
    (slots : Slots m (readLE m (r 5 + 8) 8) xs) :
    Finishes ⟨entry + 78, r, m⟩ (Returned initial m
      (if (r 6).toInt < ((-62135596800 : Word) + r 13).toInt then true
       else (scanSequences xs).2)) := by
  rv 78 4 (.lui 8 (-242716672))
  rv 82 4 (.addiw 8 8 (-503))
  rv 86 2 (.slli 8 8 8)
  rv 88 4 (.add 7 8 13)
  apply compareCutoff xs
  · exact hm
  · repeat' apply kept_write _ _ _ _ (by decide)
    exact hk
  · exact hr
  · exact hlen
  · exact slots

private theorem timeBlock (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (hm : Mapped m) (hk : Kept initial r) (hr : initial 1 &&& ~~~1 = initial 1)
    (hlen : (readLE m (r 5 + 16) 8).toInt = (xs.length : Int))
    (slots : Slots m (readLE m (r 5 + 8) 8) xs) :
    Finishes ⟨entry + 40, r, m⟩ (Returned initial m
      (if (r 6).toInt < (unixSecondsOfWords (r 12) (r 13)).toInt then true
       else (scanSequences xs).2)) := by
  rv 40 2 (.addi 0 0 0)
  rv 42 2 (.addi 0 0 0)
  rv 44 2 (.addi 7 0 (-1))
  rv 46 2 (.slli 7 7 63)
  rv 48 4 (.band 7 12 7)
  rv 52 4 (.beq 7 0 26)
  by_cases noMono : r 12 &&& (0x8000000000000000 : Word) = 0
  · have flag : (r 12 &&& ((-1 : Word) <<< 63) == 0) = true := beq_iff_eq.mpr noMono
    rw [flag, ite_eq_left rfl, unixSecondsOfWords, ite_eq_left noMono]
    apply epochBlock xs
    · exact hm
    · repeat' apply kept_write _ _ _ _ (by decide)
      exact hk
    · exact hr
    · exact hlen
    · exact slots
  · have flag : (r 12 &&& ((-1 : Word) <<< 63) == 0) = false := beq_eq_false_iff_ne.mpr noMono
    rw [flag, ite_eq_right (by decide : false ≠ true), unixSecondsOfWords, ite_eq_right noMono]
    rv 56 4 (.slli 7 12 1)
    rv 60 4 (.srli 7 7 31)
    rv 64 4 (.lui 8 464478208)
    rv 68 4 (.addiw 8 8 767)
    rv 72 2 (.slli 8 8 7)
    rv 74 4 (.add 13 7 8)
    apply epochBlock xs
    · exact hm
    · repeat' apply kept_write _ _ _ _ (by decide)
      exact hk
    · exact hr
    · exact hlen
    · exact slots

/-- Starting at the symbol with the represented Go heap, the machine reaches the
return address with the shared word-level verdict and exactly the entry spill. -/
theorem executesFinality (r : Nat → Word) (m : Memory) (lock : BitVec 32) (xs : List (BitVec 32))
    (mapped : Mapped m) (apart : Apart (r 2 + 40) entry image.size)
    (heap : Heap m (r 2 + 40) (r 10) lock xs) (hr : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨entry, r, m⟩ (Returned r (store64 m (r 2 + 40) (r 14))
      (finality lock ((r 11).truncate 32) (unixSecondsOfWords (r 12) (r 13)) xs)) := by
  have hm := mapped.after apart (r 14)
  have hlen := heap.lenField.after (r 14)
  have hdata := heap.dataField.after (r 14)
  have hcount := heap.length_eq
  have hslots := heap.inputs.after (r 14)
  have hk : Kept r r := fun _ _ _ _ _ _ _ _ => rfl
  have hnat : (lock.zeroExtend 64).toNat = lock.toNat :=
    BitVec.toNat_setWidth_of_le (by decide)
  have widen : BitVec.ofInt 64 (lock.toNat : Int) = lock.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, hnat]
    exact Nat.mod_eq_of_lt (by have := lock.isLt; omega)
  rv 0 2 (.sd 2 14 40)
  rv 2 2 (.addi 0 0 0)
  rv 4 4 (.load 5 10 8 0)
  rw [heap.wrapper.after (r 14)]
  rv 8 4 (.load 6 5 4 56)
  rw [heap.lockTime.after (r 14)]
  rv 12 2 (.addi 0 0 0)
  rv 14 2 (.add 7 0 6)
  rv 16 4 (.beq 7 0 100)
  unfold finality
  by_cases zero : lock = 0
  · subst lock
    rw [ite_eq_left rfl, ite_eq_left (by decide)]
    rv 116 2 (.addi 10 0 1)
    rv_return 118
    refine ⟨hr, rfl, rfl, ?_⟩
    dsimp only
    repeat' apply kept_write _ _ _ _ (by decide)
    exact hk
  · have nz : (lock.zeroExtend 64 == (0 : Word)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro eq
      have := congrArg BitVec.toNat eq
      rw [hnat] at this
      exact zero (BitVec.eq_of_toNat_eq this)
    rw [nz, ite_eq_right (by decide : false ≠ true), ite_eq_right zero, widen]
    rv 20 4 (.lui 8 0x1dcd6000)
    rv 24 4 (.addiw 8 8 1280)
    rv 28 4 (.bgeu 7 8 12)
    change Finishes ⟨(if decide (500000000 ≤ (lock.zeroExtend 64).toNat) then _ else _), _, _⟩ _
    rw [hnat]
    by_cases low : (lock.toNat : Int) < 500000000
    · have lt : ¬ 500000000 ≤ lock.toNat := by omega
      rw [ite_eq_left low, decide_eq_false lt, ite_eq_right (by decide : false ≠ true)]
      rv 32 4 (.addiw 7 11 0)
      rv 36 4 (.jal 0 56)
      apply compareCutoff xs
      · exact hm
      · repeat' apply kept_write _ _ _ _ (by decide)
        exact hk
      · exact hr
      · exact hlen ▸ hcount
      · exact hdata ▸ hslots
    · have ge : 500000000 ≤ lock.toNat := by omega
      rw [ite_eq_right low, decide_eq_true ge, ite_eq_left rfl]
      apply timeBlock xs
      · exact hm
      · repeat' apply kept_write _ _ _ _ (by decide)
        exact hk
      · exact hr
      · exact hlen ▸ hcount
      · exact hdata ▸ hslots

/-- On a represented Bitcoin transaction and context, the actual RV64 entry
returns the Boolean of the existing absolute lock-time rule in finitely many
instructions, preserving the caller's memory outside its argument spill. -/
theorem returns_isLockTimeSatisfied (body : TxBody) (ctx : TxContext) (clock : LockTimeClock)
    (r : Nat → Word) (m : Memory) (mapped : Mapped m)
    (apart : Apart (r 2 + 40) entry image.size)
    (heap : Heap m (r 2 + 40) (r 10) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec))) (ra : r 1 &&& ~~~1 = r 1)
    (heightRep : ((r 11).truncate 32).toInt = (ctx.height : Int))
    (timeRep : (unixSecondsOfWords (r 12) (r 13)).toInt = (ctx.timeFor clock : Int)) :
    Finishes ⟨entry, r, m⟩ (Returned r (store64 m (r 2 + 40) (r 14))
      (body.isLockTimeSatisfied clock ctx)) := by
  rw [← finality_eq_isLockTimeSatisfied body ctx clock _ _ heightRep timeRep]
  exact executesFinality r m _ _ mapped apart heap ra

end BtcVerified.Impl.Btcd.RiscV
