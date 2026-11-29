import BtcVerified.Impl.Btcd.RiscV.Image
import BtcVerified.Impl.Btcd.RiscV.Text

/-!
  # Executing the pinned image in byte-addressed memory

  A code mapping fixes only the bytes belonging to the function. Certified
  instruction steps read those bytes from the same memory used by data accesses.

  Checked claims:
  * Reads from the mapped text agree with the pinned bytes.
  * A verified instruction decode gives a step of the memory-fetching machine.
-/

set_option maxRecDepth 8192

namespace BtcVerified.Impl.Btcd.RiscV

/-- The finality function's bytes are present at their pinned virtual addresses. -/
abbrev Mapped := Text.Mapped entry image

/-- Reference memory for the linked finality function. -/
abbrev text := Text.text entry image

/-- Reads within the finality symbol agree with the pinned bytes. -/
theorem readText {m : Memory} (hm : Mapped m) (off n : Nat) (h : off + n ≤ image.size) :
    readLE m (entry + BitVec.ofNat 64 off) n = readLE text (entry + BitVec.ofNat 64 off) n :=
  Text.readText (by decide) hm off n h

/-- A certified decode of the finality bytes gives a memory-fetching machine step. -/
theorem decodedStep (off n : Nat) (op : Instruction) (bound : off + n ≤ image.size)
    (len : n = 2 ∨ n = 4)
    (width : (if (readLE text (entry + BitVec.ofNat 64 off) 2).toNat % 4 = 3 then 4 else 2) = n)
    (decode : (if n = 4 then decode32 else decode16)
      (readLE text (entry + BitVec.ofNat 64 off) n).toNat = some op)
    (r : Nat → Word) (m : Memory) (hm : Mapped m) :
    step ⟨entry + BitVec.ofNat 64 off, r, m⟩ =
      some (execute op n ⟨entry + BitVec.ofNat 64 off, r, m⟩) :=
  Text.decodedStep (by decide) off n op bound len width decode r m hm

/-- A finite instruction trace reaches a state satisfying the postcondition. -/
def Arrives (s : State) (post : State → Prop) : Prop := ∃ t, Reaches s t ∧ post t

/-- A finite prefix followed by arrival at a postcondition also reaches that postcondition. -/
theorem Arrives.prepend {s t : State} {post : State → Prop} (firstSteps : Reaches s t)
    (tail : Arrives t post) : Arrives s post := by
  obtain ⟨u, path, done⟩ := tail
  exact ⟨u, firstSteps.trans path, done⟩

/-- A successful step extends a finite trace to a postcondition. -/
theorem Arrives.head {s t : State} {post : State → Prop} (h : step s = some t)
    (tail : Arrives t post) : Arrives s post := by
  obtain ⟨u, path, done⟩ := tail
  exact ⟨u, path.head h, done⟩

/-- A finite execution retires an actual RET (JALR x0,x1,0) as its last
instruction and the state after that instruction satisfies the postcondition. -/
def Finishes (s : State) (post : State → Prop) : Prop :=
  ∃ before after, Reaches s before ∧ readLE before.mem before.pc 4 = 0x00008067 ∧
    step before = some after ∧ post after

/-- A finite prefix followed by a finite subroutine return gives a finite return. -/
theorem Finishes.prepend {s t : State} {post : State → Prop} (prefixSteps : Reaches s t)
    (tail : Finishes t post) : Finishes s post := by
  obtain ⟨before, after, suffixSteps, ret⟩ := tail
  exact ⟨before, after, prefixSteps.trans suffixSteps, ret⟩

/-- A successful instruction followed by a finite return gives a finite return. -/
theorem advance {s t : State} {post : State → Prop} (h : step s = some t)
    (tail : Finishes t post) : Finishes s post := by
  obtain ⟨before, after, path, rest⟩ := tail
  exact ⟨before, after, path.head h, rest⟩

/-- Executing the encoded RET finishes the call when its successor satisfies
the return contract. -/
theorem retireReturn {s t : State} {post : State → Prop} (h : step s = some t)
    (ret : readLE s.mem s.pc 4 = 0x00008067) (done : post t) : Finishes s post :=
  ⟨s, t, .refl, ret, h, done⟩

private theorem addZero (x : Word) : x + (0 : Word) = x := BitVec.add_zero x

/-- Retire an instruction whose encoding is checked against a supplied linked symbol. -/
scoped macro "symbol_step" "(" base:term "," bytes:term "," mapped:term ")"
    off:num n:num op:term : tactic =>
  `(tactic|
    (first
      | apply advance (Text.decodedStep (entry := $base) (image := $bytes) (by decide)
          $off $n $op (by decide) (by decide) (by decide) (by decide) _ _ $mapped)
      | apply Arrives.head (Text.decodedStep (entry := $base) (image := $bytes) (by decide)
      $off $n $op (by decide) (by decide) (by decide) (by decide) _ _ $mapped)
     simp (config := { decide := true }) only [execute, reg, put_apply, ↓reduceIte,
       State.pc, State.regs, State.mem, addZero]))

end BtcVerified.Impl.Btcd.RiscV
