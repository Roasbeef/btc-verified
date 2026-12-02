import BtcLean.Script.Interpreter.SignatureChecker

/-!
  # A question the interpreter asks its signature checker

  The interpreter consults its `SignatureChecker` through four functions.
  `Query` names one call of one of them with its arguments, and
  `SignatureChecker.answer` is the checker's reply to it, as one type:
  the three yes/no checks answer `.ok` with their verdict; the Schnorr check
  answers `.ok true` when it passes and its error when it fails. Two checkers
  give the same `answer` to a query exactly when the underlying call returns
  the same value under both.

  `SignatureChecker.AgreeOn c₁ c₂ queries` says two checkers answer every
  query in a list alike. `Interpreter.Queries` computes the list a script
  run asks and proves that agreement on it is all evaluation depends on.

  Checked claims:
  * `SignatureChecker.AgreeOn.append`: agreement on two lists is agreement on
    their concatenation.
  * `SignatureChecker.answer_ecdsa`, `answer_schnorr`, `answer_lockTime`,
    `answer_sequence`: equal answers mean equal calls.
-/

namespace BtcLean.Script

/-- One call to a `SignatureChecker`, with its arguments. -/
inductive Query where
  /-- `checkEcdsa sig pubkey scriptCode sigVersion`. -/
  | ecdsa (sig pubkey scriptCode : List UInt8) (sigVersion : SigVersion)
  /-- `checkSchnorr sig pubkey codeSeparatorPosition`. -/
  | schnorr (sig pubkey : List UInt8) (codeSeparatorPosition : UInt32)
  /-- `checkLockTime n`. -/
  | lockTime (n : Int)
  /-- `checkSequence n`. -/
  | sequence (n : Int)
  deriving DecidableEq, Repr

namespace SignatureChecker

/-- The checker's reply to a query: the verdict of a yes/no check, or for a
Schnorr check `.ok true` when it passes and its error when it fails. -/
def answer (c : SignatureChecker) : Query → Except ScriptError Bool
  | .ecdsa sig pubkey scriptCode sigVersion => .ok (c.checkEcdsa sig pubkey scriptCode sigVersion)
  | .schnorr sig pubkey position => (c.checkSchnorr sig pubkey position).map fun () => true
  | .lockTime n => .ok (c.checkLockTime n)
  | .sequence n => .ok (c.checkSequence n)

/-- Two checkers answer every query in the list alike. -/
def AgreeOn (c₁ c₂ : SignatureChecker) (queries : List Query) : Prop :=
  ∀ q ∈ queries, c₁.answer q = c₂.answer q

/-- Two checkers agree on a concatenation of lists exactly when they agree
on each list. -/
theorem AgreeOn.append {c₁ c₂ : SignatureChecker} {qs qs' : List Query} :
    AgreeOn c₁ c₂ (qs ++ qs') ↔ AgreeOn c₁ c₂ qs ∧ AgreeOn c₁ c₂ qs' := by
  simp only [AgreeOn, List.mem_append]
  exact ⟨fun h => ⟨fun q hq => h q (.inl hq), fun q hq => h q (.inr hq)⟩,
    fun h q hq => hq.elim (h.1 q) (h.2 q)⟩

/-- Equal answers to an ECDSA query mean equal ECDSA verdicts. -/
theorem answer_ecdsa {c₁ c₂ : SignatureChecker} {sig pubkey code : List UInt8}
    {sigVersion : SigVersion}
    (h : c₁.answer (.ecdsa sig pubkey code sigVersion) =
      c₂.answer (.ecdsa sig pubkey code sigVersion)) :
    c₁.checkEcdsa sig pubkey code sigVersion = c₂.checkEcdsa sig pubkey code sigVersion := by
  simpa [answer] using h

/-- Equal answers to a Schnorr query mean equal Schnorr results. -/
theorem answer_schnorr {c₁ c₂ : SignatureChecker} {sig pubkey : List UInt8} {position : UInt32}
    (h : c₁.answer (.schnorr sig pubkey position) = c₂.answer (.schnorr sig pubkey position)) :
    c₁.checkSchnorr sig pubkey position = c₂.checkSchnorr sig pubkey position := by
  simp only [answer] at h
  cases h₁ : c₁.checkSchnorr sig pubkey position <;>
    cases h₂ : c₂.checkSchnorr sig pubkey position <;>
    simp_all [Except.map]

/-- Equal answers to a lock-time query mean equal lock-time verdicts. -/
theorem answer_lockTime {c₁ c₂ : SignatureChecker} {n : Int}
    (h : c₁.answer (.lockTime n) = c₂.answer (.lockTime n)) :
    c₁.checkLockTime n = c₂.checkLockTime n := by
  simpa [answer] using h

/-- Equal answers to a sequence query mean equal sequence verdicts. -/
theorem answer_sequence {c₁ c₂ : SignatureChecker} {n : Int}
    (h : c₁.answer (.sequence n) = c₂.answer (.sequence n)) :
    c₁.checkSequence n = c₂.checkSequence n := by
  simpa [answer] using h

end SignatureChecker

end BtcLean.Script
