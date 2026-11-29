import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Impl.Btcd.RiscV.SuccessScanImage
import BtcVerified.Impl.Btcd.RiscV.SuccessTokenizerImage
import BtcVerified.Script.OpSuccess

/-!
  # Calls and returns of the linked btcd OP_SUCCESSx scanner

  At the Go ABI entry of `ScriptHasOpSuccess`, x10, x11 and x12 contain the
  script slice's pointer, length and capacity. The function constructs a version
  zero tokenizer and drives it with `Next` and a lookup in the package's success
  opcode map. The return blocks take their inputs from those calls' ABI result
  registers.

  Checked claims:
  * With sufficient stack, the linked entry calls the tokenizer constructor
    with version zero and the same pointer, length and capacity.
  * A false result from Next returns zero to the scanner's caller. A hit in
    the opcode map returns one. Each return restores the original stack pointer
    and return address.
  * At a parsed token boundary, if the map reports membership in the BIP342
    set for that token, its hit returns the specified success and its miss
    retries with the abstract result of scanning the remaining suffix.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan

set_option maxRecDepth 8192

/-- The base of the scanner's 224-byte frame. -/
def frame (sp : Word) : Word := sp + (-224)

/-- On entry the scanner saves the caller's return address in its frame and the
script backing pointer in the caller's first argument spill slot. -/
def entryMemory (r : Nat → Word) (m : Memory) : Memory :=
  store64 (store64 m (frame (r 2)) (r 1)) (r 2 + 8) (r 10)

/-- From its ABI entry the scanner calls MakeScriptTokenizer with version zero
and the original slice triple. Its link points to the instruction after the call,
its frame holds the caller's return PC, and its other memory changes consist
of saving the slice pointer in the caller's argument slot. -/
theorem calls_constructor (r : Nat → Word) (m : Memory) (mapped : Text.Mapped entry image m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2 + (-96)).toNat)
    (frameSafe : Apart (frame (r 2)) entry image.size)
    (argSafe : Apart (r 2 + 8) entry image.size) :
    Arrives ⟨entry, r, m⟩ (fun s =>
      s.pc = Constructor.entry ∧ s.regs 1 = entry + 54 ∧ s.regs 2 = frame (r 2) ∧
      s.regs 10 = 0 ∧ s.regs 11 = r 10 ∧ s.regs 12 = r 11 ∧ s.regs 13 = r 12 ∧
      s.regs 27 = r 27 ∧ s.mem = entryMemory r m) := by
  have spilled := mapped.afterStore 8 (r 1) frameSafe
  have saved := spilled.afterStore 8 (r 10) argSafe
  symbol_step (entry, image, mapped) 0 4 (.load 6 27 8 16)
  symbol_step (entry, image, mapped) 4 4 (.addi 7 2 (-96))
  symbol_step (entry, image, mapped) 8 4 (.bltu 6 7 24)
  rw [ite_eq_left (decide_eq_true stack)]
  symbol_step (entry, image, mapped) 32 4 (.sd 2 1 (-224))
  symbol_step (entry, image, spilled) 36 2 (.addi 2 2 (-224))
  symbol_step (entry, image, spilled) 38 2 (.sd 2 1 0)
  change Arrives ⟨_, _, store64 (store64 m (frame (r 2)) (r 1)) (frame (r 2)) (r 1)⟩ _
  rw [store64_twice]
  symbol_step (entry, image, spilled) 40 2 (.sd 2 10 232)
  rw [show r 2 + (-224) + 232 = r 2 + 8 from BitVec.add_assoc ..]
  symbol_step (entry, image, saved) 42 2 (.add 13 0 12)
  symbol_step (entry, image, saved) 44 2 (.add 12 0 11)
  symbol_step (entry, image, saved) 46 2 (.add 11 0 10)
  symbol_step (entry, image, saved) 48 2 (.addi 10 0 0)
  symbol_step (entry, image, saved) 50 4 (.jal 1 32150)
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, BitVec.zero_add _, BitVec.zero_add _,
    BitVec.zero_add _, rfl, rfl⟩

/-- The scanner has retired its RET with the given Boolean ABI word, restored
the caller's stack pointer and link, and preserved the goroutine and memory. -/
def Returned (sp ra result g : Word) (m : Memory) (s : State) : Prop :=
  s.pc = ra ∧ s.regs 1 = ra ∧ s.regs 2 = sp ∧ s.regs 10 = result ∧ s.regs 27 = g ∧ s.mem = m

private theorem restoreSP (sp : Word) : frame sp + 224 = sp := by
  rw [frame, BitVec.add_assoc]
  exact BitVec.add_zero sp

/-- At the return PC of Next, a zero low result byte makes the scanner return
zero, even if the high bytes of the Go Boolean result register are nonzero. -/
theorem returns_false_after_next (r : Nat → Word) (m : Memory) (sp ra : Word)
    (mapped : Text.Mapped entry image m) (stack : r 2 = frame sp)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra)
    (ended : r 10 &&& 255 = 0) :
    Finishes ⟨entry + 184, r, m⟩ (Returned sp ra 0 (r 27) m) := by
  symbol_step (entry, image, mapped) 184 4 (.andi 5 10 255)
  symbol_step (entry, image, mapped) 188 4 (.beq 5 0 56)
  rw [ended, beq_self_eq_true, ite_eq_left rfl]
  symbol_step (entry, image, mapped) 244 2 (.addi 10 0 0)
  symbol_step (entry, image, mapped) 246 2 (.load 1 2 8 0)
  rw [stack, saved]
  symbol_step (entry, image, mapped) 248 2 (.addi 2 2 224)
  rw [stack, restoreSP]
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    250 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ mapped)
    ((Text.readText (by decide) mapped 250 4 (by decide)).trans (by decide))
  exact ⟨by simpa [execute, reg, put_apply] using aligned, rfl, rfl, rfl, rfl, rfl⟩

/-- At the return PC of the map lookup, a nonzero low byte in the second result
makes the scanner return one with the caller's stack and link restored. -/
theorem returns_true_after_lookup (r : Nat → Word) (m : Memory) (sp ra : Word)
    (mapped : Text.Mapped entry image m) (stack : r 2 = frame sp)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra)
    (present : r 11 &&& 255 ≠ 0) :
    Finishes ⟨entry + 226, r, m⟩ (Returned sp ra 1 (r 27) m) := by
  symbol_step (entry, image, mapped) 226 4 (.andi 5 11 255)
  symbol_step (entry, image, mapped) 230 4 (.beq 5 0 (-52))
  rw [ite_eq_right (fun h => present (beq_iff_eq.mp h))]
  symbol_step (entry, image, mapped) 234 2 (.addi 10 0 1)
  symbol_step (entry, image, mapped) 236 2 (.load 1 2 8 0)
  rw [stack, saved]
  symbol_step (entry, image, mapped) 238 2 (.addi 2 2 224)
  rw [stack, restoreSP]
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    240 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ mapped)
    ((Text.readText (by decide) mapped 240 4 (by decide)).trans (by decide))
  exact ⟨by simpa [execute, reg, put_apply] using aligned, rfl, rfl, rfl, rfl, rfl⟩

/-- A miss in the opcode map jumps back to the next-token iteration, preserving
memory and every register except the low-byte scratch register. -/
theorem retries_after_lookup (r : Nat → Word) (m : Memory) (mapped : Text.Mapped entry image m)
    (miss : r 11 &&& 255 = 0) :
    Reaches ⟨entry + 226, r, m⟩ ⟨entry + 178, put r 5 0, m⟩ := by
  suffices path : Arrives ⟨entry + 226, r, m⟩ (fun s => s = ⟨entry + 178, put r 5 0, m⟩) by
    obtain ⟨_, reached, rfl⟩ := path
    exact reached
  symbol_step (entry, image, mapped) 226 4 (.andi 5 11 255)
  symbol_step (entry, image, mapped) 230 4 (.beq 5 0 (-52))
  rw [miss, beq_self_eq_true, ite_eq_left rfl]
  exact ⟨_, .refl, rfl⟩

open BtcVerified.Script

/-- Suppose a prefix of ordinary tokens leads to this decoded opcode and the
map lookup answers membership for this opcode. On a hit the linked code returns
one and the abstract scan finds OP_SUCCESSx. On a miss it retries and the
abstract scan has the same result as scanning after this token. -/
theorem lookup_refines_scan (r : Nat → Word) (m : Memory) (sp ra : Word)
    (bytes : List UInt8) (op : UInt8) (tail rest : List UInt8) (t : Token)
    (mapped : Text.Mapped entry image m) (stack : r 2 = frame sp)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra)
    (prefixTokens : Relation.ReflTransGen OpSuccessScan.PassesToken bytes (op :: tail))
    (decoded : Token.read op tail = some (t, rest))
    (lookup : r 11 &&& 255 ≠ 0 ↔ isOpSuccess op = true) :
    if isOpSuccess op then
      Finishes ⟨entry + 226, r, m⟩ (Returned sp ra 1 (r 27) m) ∧ OpSuccessScan.scan bytes = .found
    else
      Reaches ⟨entry + 226, r, m⟩ ⟨entry + 178, put r 5 0, m⟩ ∧
        OpSuccessScan.scan bytes = OpSuccessScan.scan rest := by
  split
  next hit =>
    exact ⟨returns_true_after_lookup r m sp ra mapped stack saved aligned (lookup.mpr hit),
      (OpSuccessScan.scan_eq_found_iff bytes).mpr ⟨op, tail, prefixTokens, hit⟩⟩
  next miss =>
    have ordinary : OpSuccessScan.PassesToken (op :: tail) rest :=
      ⟨Bool.eq_false_iff.mpr miss, t, decoded⟩
    obtain ⟨suffix, path, stop⟩ := (OpSuccessScan.scan_eq_iff rest _).mp rfl
    exact ⟨retries_after_lookup r m mapped (not_ne_iff.mp (miss ∘ lookup.mp)),
      (OpSuccessScan.scan_eq_iff bytes _).mpr
        ⟨suffix, prefixTokens.trans (path.head ordinary), stop⟩⟩

/-- If Next stops after a prefix of ordinary tokens at exhaustion or a truncated
push, the linked scanner returns zero for either cause and the abstract scan
returns the corresponding decoding outcome. -/
theorem next_stop_refines_scan (r : Nat → Word) (m : Memory) (sp ra : Word)
    (bytes suffix : List UInt8) (mapped : Text.Mapped entry image m) (stack : r 2 = frame sp)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra)
    (prefixTokens : Relation.ReflTransGen OpSuccessScan.PassesToken bytes suffix)
    (stopped : suffix = [] ∨ ∃ op tail, suffix = op :: tail ∧ Token.read op tail = none)
    (ended : r 10 &&& 255 = 0) :
    Finishes ⟨entry + 184, r, m⟩ (Returned sp ra 0 (r 27) m) ∧
      OpSuccessScan.scan bytes = (if suffix = [] then .exhausted else .malformed) := by
  refine ⟨returns_false_after_next r m sp ra mapped stack saved aligned ended, ?_⟩
  rcases stopped with rfl | ⟨op, tail, rfl, truncated⟩
  · exact (OpSuccessScan.scan_eq_iff bytes _).mpr ⟨[], prefixTokens, trivial⟩
  · exact (OpSuccessScan.scan_eq_iff bytes _).mpr ⟨op :: tail, prefixTokens, truncated⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan
