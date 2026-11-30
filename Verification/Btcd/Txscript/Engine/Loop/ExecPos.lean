import Txscript.Engine.Loop.RuleBounds

/-!
  # A rule step advances the opcode position by one

  `dispatch` never changes the opcode position of the rule's state, and
  `checkStackSize` adds one; so a successful `step` advances it by one. The
  loop of `execute` uses this to keep the tokenizer's position one behind
  the rule's.

  Checked claims:
  * `dispatch_opcodePosition`: a successful `dispatch` keeps the opcode
    position.
  * `step_opcodePosition`: a successful `step` advances it by one.
-/

namespace Perennial
namespace TxscriptEngine
namespace Exec

open _root_.BtcVerified.Script
open _root_.BtcVerified.Script.Interpreter

/-- The opcode position is kept from `s` to `s'`. -/
abbrev PosKept (s s' : ExecState) : Prop := s'.opcodePosition = s.opcodePosition

set_option hygiene false in
/-- Split a successful result down to its record and read off the position. -/
local macro "pos_solve" : tactic => `(tactic| (
  try simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | cases h
    | (simp only [Except.ok.injEq, reduceCtorEq] at h; try (subst h; rfl))
    | skip))

/-- `applyShuffle` keeps the position. -/
theorem applyShuffle_pos {op : Opcode} {s s' : ExecState} (h : applyShuffle op s = .ok s') :
    PosKept s s' := by
  unfold applyShuffle at h; pos_solve

/-- `verifyTop` keeps the position. -/
theorem verifyTop_pos {err : ScriptError} {s s' : ExecState} (h : verifyTop err s = .ok s') :
    PosKept s s' := by
  unfold verifyTop at h; pos_solve

/-- `unary` keeps the position. -/
theorem unary_pos {f : Int → Int} {s s' : ExecState} (h : unary f s = .ok s') :
    PosKept s s' := by
  unfold unary at h; pos_solve

/-- `binary` keeps the position. -/
theorem binary_pos {f : Int → Int → Int} {s s' : ExecState} (h : binary f s = .ok s') :
    PosKept s s' := by
  unfold binary at h; pos_solve

/-- `within` keeps the position. -/
theorem within_pos {s s' : ExecState} (h : within s = .ok s') : PosKept s s' := by
  unfold within at h; pos_solve

/-- `pickOrRoll` keeps the position. -/
theorem pickOrRoll_pos {roll : Bool} {s s' : ExecState} (h : pickOrRoll roll s = .ok s') :
    PosKept s s' := by
  unfold pickOrRoll at h; pos_solve

/-- `equal` keeps the position. -/
theorem equal_pos {verify : Bool} {s s' : ExecState} (h : equal verify s = .ok s') :
    PosKept s s' := by
  unfold equal at h; pos_solve

/-- `hashTop` keeps the position. -/
theorem hashTop_pos {hash : List UInt8 → List UInt8} {s s' : ExecState}
    (h : hashTop hash s = .ok s') : PosKept s s' := by
  unfold hashTop at h; pos_solve

/-- `conditional` keeps the position. -/
theorem conditional_pos {ctx : Context} {op : Opcode} {executing : Bool} {s s' : ExecState}
    (h : conditional ctx op executing s = .ok s') : PosKept s s' := by
  unfold conditional at h; pos_solve

/-- A signature check keeps the position. -/
theorem checkSignature_pos {ctx : Context} {s s₁ : ExecState} {sig pubkey : List UInt8}
    {b : Bool} (h : checkSignature ctx s sig pubkey = .ok (b, s₁)) : PosKept s s₁ := by
  unfold checkSignature at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals rw [← h.2]

/-- `checkSig` keeps the position. -/
theorem checkSig_pos {ctx : Context} {verify : Bool} {s s' : ExecState}
    (h : checkSig ctx verify s = .ok s') : PosKept s s' := by
  unfold checkSig at h
  split at h
  · rename_i pubkey sig rest hst
    cases hc : checkSignature ctx s sig pubkey with
    | error e => simp [hc, bind, Except.bind] at h
    | ok v =>
      obtain ⟨b, s1⟩ := v
      have hp := checkSignature_pos hc
      simp only [hc, bind, Except.bind] at h
      split at h
      · split at h
        · cases h; exact hp
        · cases h
      · cases h; exact hp
  · cases h

/-- `checkSigAdd` keeps the position. -/
theorem checkSigAdd_pos {ctx : Context} {s s' : ExecState}
    (h : checkSigAdd ctx s = .ok s') : PosKept s s' := by
  unfold checkSigAdd at h
  split at h
  · cases h
  split at h
  · rename_i pubkey num sig rest hst
    cases hn : readNumber num with
    | error e => simp [hn, bind, Except.bind] at h
    | ok n =>
      cases hc : checkSignature ctx s sig pubkey with
      | error e => simp [hn, hc, bind, Except.bind] at h
      | ok v =>
        obtain ⟨b, s1⟩ := v
        simp only [hn, hc, bind, Except.bind, Except.ok.injEq] at h
        subst h; exact (checkSignature_pos hc :)
  · cases h

/-- `checkMultiSig` keeps the position. -/
theorem checkMultiSig_pos {ctx : Context} {verify : Bool} {s s' : ExecState}
    (h : checkMultiSig ctx verify s = .ok s') : PosKept s s' := by
  unfold checkMultiSig at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | (cases h)

/-- `checkLockTimeVerify` keeps the position. -/
theorem checkLockTimeVerify_pos {ctx : Context} {s s' : ExecState}
    (h : checkLockTimeVerify ctx s = .ok s') : PosKept s s' := by
  unfold checkLockTimeVerify at h; pos_solve

/-- `checkSequenceVerify` keeps the position. -/
theorem checkSequenceVerify_pos {ctx : Context} {s s' : ExecState}
    (h : checkSequenceVerify ctx s = .ok s') : PosKept s s' := by
  unfold checkSequenceVerify at h; pos_solve

/-- `execute` keeps the position. -/
theorem execute_pos {ctx : Context} {data : List UInt8} {nb : Nat} {op : Opcode}
    {s s' : ExecState} (h : execute ctx data nb op s = .ok s') : PosKept s s' := by
  unfold execute at h
  split at h
  all_goals first
    | (cases h; rfl)
    | exact applyShuffle_pos h
    | exact verifyTop_pos h
    | exact unary_pos h
    | exact binary_pos h
    | exact within_pos h
    | exact pickOrRoll_pos h
    | exact equal_pos h
    | exact hashTop_pos h
    | exact conditional_pos h
    | exact checkSig_pos h
    | exact checkSigAdd_pos h
    | exact checkMultiSig_pos h
    | cases h
    | skip
  all_goals (try simp only [bind, Except.bind] at h); (try repeat' split at h)
  all_goals first | (cases h; rfl) | cases h | skip
  all_goals first
    | exact checkLockTimeVerify_pos h
    | exact checkSequenceVerify_pos h
    | (rename_i heq _; exact (verifyTop_pos h).trans (binary_pos heq))
    | (rename_i heq; exact binary_pos heq)

/-- `dispatch` keeps the position. -/
theorem dispatch_opcodePosition {ctx : Context} {token : Token} {nb : Nat} {s s' : ExecState}
    (h : dispatch ctx token nb s = .ok s') : PosKept s s' := by
  unfold dispatch at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  cases hc : countOpcode ctx token.opcode s with
  | error e => simp [hc] at h
  | ok s1 =>
    have h1 : PosKept s s1 := by
      unfold countOpcode at hc
      repeat' split at hc
      all_goals first | (cases hc; rfl) | cases hc
    simp only [hc] at h
    repeat' split at h
    all_goals first
      | cases h
      | exact (execute_pos h).trans h1
      | exact (conditional_pos h).trans h1
      | (cases h; exact h1)
      | exact h1
    all_goals exact h1

/-- A successful `step` advances the position by one. -/
theorem step_opcodePosition {ctx : Context} {token : Token} {nb : Nat} {s s' : ExecState}
    (h : step ctx token nb s = .ok s') : s'.opcodePosition = s.opcodePosition + 1 := by
  unfold step at h
  cases hd : dispatch ctx token nb s with
  | error e => simp [hd, bind, Except.bind] at h
  | ok s1 =>
    simp only [hd, bind, Except.bind, checkStackSize] at h
    split at h
    · cases h
    · cases h; simp [dispatch_opcodePosition hd]

end Exec
end TxscriptEngine
end Perennial
