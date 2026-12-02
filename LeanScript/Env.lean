import BtcLean.Script.Interpreter.SignatureChecker
import BtcLean.Script.Bool
import LeanScript.Backend

/-!
  # What the spend decides about witness items

  The meaning of a condition depends on the spend only through four
  questions: does this non-empty signature verify for this key, does the
  transaction satisfy this absolute lock time, and does it satisfy this
  relative lock time; and on the backend, which decides whether a branch
  selector must be minimal and whether an invalid signature aborts. `Env`
  packages them. `Env.tapscript` reads them off the interpreter's
  `SignatureChecker` exactly as tapscript asks them: a Schnorr check with no
  executed `OP_CODESEPARATOR` (position `0xFFFFFFFF`), `CheckLockTime`,
  `CheckSequence`, and BIP342's consensus MINIMALIF.

  Covenant-style primitives will need more of the spend (the outputs, the
  input's own scriptPubKey and amount). They add fields here and in `Offer`;
  existing primitives ignore fields they do not read.

  Checked claims:
  * `Env.selects_tapscript`: under MINIMALIF only `[0x01]` and the empty
    string select a branch.
  * `Env.tapscript_sigOk_eq_true`: the tapscript answers accept a signature
    exactly when the checker's Schnorr check succeeds.
-/

namespace LeanScript

open BtcLean.Script

/-- The answers a spend gives about witness items. -/
structure Env where
  /-- Whether a non-empty signature verifies for a key. -/
  sigOk : (sig key : List UInt8) → Bool
  /-- `CheckLockTime` on a non-negative operand. -/
  lockTimeOk : Int → Bool
  /-- `CheckSequence` on a non-negative operand with the disable bit clear. -/
  sequenceOk : Int → Bool
  /-- The script dialect being run. -/
  backend : Backend

namespace Env

/-- Whether an `OP_IF` selector must be `[0x01]` or empty: consensus in
tapscript, policy only in witness v0. -/
def minimalIf (env : Env) : Bool := env.backend == .tapscript

/-- The branch an `OP_IF` selector picks, or `none` when the selector is
rejected: under MINIMALIF only `[0x01]` (true) and the empty string (false)
are accepted; otherwise every element is read as a Boolean. -/
def selects (env : Env) (sel : List UInt8) : Option Bool :=
  if env.minimalIf then
    if sel = [] then some false else if sel = [1] then some true else none
  else some (castToBool sel)

/-- The tapscript answers of a signature checker: Schnorr verification with
no executed `OP_CODESEPARATOR`, the lock-time checks, and MINIMALIF. -/
def tapscript (checker : SignatureChecker) : Env where
  sigOk sig key := (checker.checkSchnorr sig key 0xFFFFFFFF).isOk
  lockTimeOk := checker.checkLockTime
  sequenceOk := checker.checkSequence
  backend := .tapscript

/-- The tapscript answers accept a signature exactly when the checker's
Schnorr check, with no executed `OP_CODESEPARATOR`, returns `.ok ()`. -/
theorem tapscript_sigOk_eq_true {checker : SignatureChecker} {sig key : List UInt8} :
    (tapscript checker).sigOk sig key = true ↔
      checker.checkSchnorr sig key 0xFFFFFFFF = .ok () := by
  simp only [tapscript]
  rcases checker.checkSchnorr sig key 0xFFFFFFFF with _ | ⟨⟩ <;> simp [Except.toBool]

/-- Every accepted signature is between 50 and 520 bytes: it pays for its
50 units of tapscript validation weight with its own witness bytes, and it
fits the witness element limit. BIP340 signatures are 64 or 65 bytes. -/
def SignatureSize (env : Env) : Prop :=
  ∀ sig key, env.sigOk sig key = true → 50 ≤ sig.length ∧ sig.length ≤ 520

/-- Under MINIMALIF a selector picks a branch exactly when it is `[0x01]`
(the first branch) or empty (the second). -/
theorem selects_tapscript (checker : SignatureChecker) (sel : List UInt8) (b : Bool) :
    (tapscript checker).selects sel = some b ↔
      (sel = [1] ∧ b = true) ∨ (sel = [] ∧ b = false) := by
  have hm : (tapscript checker).minimalIf = true := rfl
  unfold selects
  rw [hm]
  by_cases h0 : sel = []
  · subst h0; cases b <;> simp
  · by_cases h1 : sel = [1]
    · subst h1; cases b <;> simp
    · simp [h0, h1]

end Env

end LeanScript
