/-!
  # btcd absolute finality

  This module is checked with both the repository toolchain and Perennial's
  toolchain. Its inputs are the machine words read by the Go function.

  Checked claims:
  * The sequence scan terminates after inspecting at most the slice length.
  * Its result is true exactly when every sequence is final.
  * Incrementing a live signed range index decreases the remaining distance.
-/

namespace BtcVerified.Impl.Btcd

/-- Inspect sequences in order and count the inputs read before returning. -/
def scanSequences : List (BitVec 32) → Nat × Bool
  | [] => (0, true)
  | x :: xs =>
    if x = 0xffffffff then
      let (n, b) := scanSequences xs
      (n + 1, b)
    else (1, false)

/-- The sequence loop reads at most the number of input slots in the slice. -/
theorem scanSequences_bounded (xs : List (BitVec 32)) :
    (scanSequences xs).1 ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    by_cases h : x = 0xffffffff <;> simp_all [scanSequences] <;> omega

/-- The sequence loop returns true precisely when every sequence is final. -/
theorem scanSequences_result (xs : List (BitVec 32)) :
    (scanSequences xs).2 = xs.all (· == 0xffffffff) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x = 0xffffffff <;> simp_all [scanSequences]

/-- A live, nonnegative signed 64-bit range index advances without wrapping
and decreases the distance to the fixed slice length by one. -/
theorem rangeIndex_progress (i len : BitVec 64)
    (nonneg : 0 ≤ i.toInt) (live : i.toInt < len.toInt) :
    (i + 1).toInt = i.toInt + 1 ∧
      len.toInt - (i + 1).toInt < len.toInt - i.toInt := by
  have lim := BitVec.toInt_lt (x := len)
  have one : (1 : BitVec 64).toInt = 1 := by decide
  have safe : ¬ i.saddOverflow 1 := by
    simp [BitVec.saddOverflow] at *
    omega
  rw [BitVec.toInt_add_of_not_saddOverflow safe, one]
  omega

/-- Successive backedges of Go's signed range counter form a well-founded
relation at every fixed slice length. -/
theorem rangeIndex_wellFounded (len : BitVec 64) :
    WellFounded (fun next i : BitVec 64 =>
      0 ≤ i.toInt ∧ i.toInt < len.toInt ∧ next = i + 1) := by
  let remaining (i : BitVec 64) := (len.toInt - i.toInt).toNat
  apply Subrelation.wf (r := (measure remaining).rel) ?_ (measure remaining).wf
  rintro next i ⟨hn, hl, rfl⟩
  change (len.toInt - (i + 1).toInt).toNat < (len.toInt - i.toInt).toNat
  have := (rangeIndex_progress i len hn hl).2
  omega

/-- Unix seconds from the raw wall and extended words of a Go time.Time.
The monotonic flag selects packed seconds and both offsets use word arithmetic. -/
def unixSecondsOfWords (wall ext : BitVec 64) : BitVec 64 :=
  (-62135596800 : BitVec 64) + (if wall &&& 0x8000000000000000 = 0 then ext
    else ((wall <<< 1) >>> 31) + 59453308800)

/-- btcd's finality verdict on the lock time, signed height, signed Unix
seconds and the sequences read from the transaction inputs. -/
def finality (lock height : BitVec 32) (unix : BitVec 64)
    (xs : List (BitVec 32)) : Bool :=
  if lock = 0 then true
  else if (BitVec.ofInt 64 lock.toNat).toInt <
      (if (lock.toNat : Int) < 500000000 then BitVec.ofInt 64 height.toInt
       else unix).toInt then true
  else (scanSequences xs).2

end BtcVerified.Impl.Btcd
