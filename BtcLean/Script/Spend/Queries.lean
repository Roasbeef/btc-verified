import BtcLean.Script.Spend.VerifyScript
import BtcLean.Script.Interpreter.Queries

/-!
  # The checker queries of the checker-taking spend steps

  `eval_congr_queries` says a script run depends on its checker only through
  the queries it asks. This module carries that to the two spend steps that
  take a `SignatureChecker` as an argument and consult it only through
  `eval`:

  * `verifyLegacyStacks` / `verifyLegacy`, the scriptSig-then-scriptPubKey
    rule: the queries of the scriptSig run, then, if it succeeded, those of
    the scriptPubKey run on the stack it left;
  * `executeWitnessScript`: the queries of the script run, when the
    tapscript pre-scan and the initial stack limits let it start.

  `verifyScript` and `scriptCheck` are not covered. They take a
  `SpendContext`, not a checker, and build three checkers from it (one with
  no annex or tapleaf hash for legacy, P2SH and witness v0 scripts, one per
  tapscript leaf), and the Taproot key path calls
  `SpendContext.checkSchnorrSignature` directly, outside any checker. A
  query-level statement for them needs those checkers as parameters first.

  Checked claims:
  * `verifyLegacyStacks_congr_queries`, `verifyLegacy_congr_queries`,
    `verifyLegacyQueries_congr`: two checkers that agree on the queries the
    legacy rule asks the first give the same verdict and are asked the same
    queries.
  * `executeWitnessScript_congr_queries`, `executeWitnessScriptQueries_congr`:
    the same for one witness script.
-/

namespace BtcLean.Script

open SignatureChecker

/-- The checker queries of the legacy rule: those of the scriptSig run on an
empty stack, then, if it succeeded, those of the scriptPubKey run on the
stack it left. -/
def verifyLegacyQueries (flags : Flags) (checker : SignatureChecker)
    (scriptSig scriptPubKey : List UInt8) : List Query :=
  evalQueries flags .base checker 0 scriptSig [] ++
    match eval flags .base checker 0 scriptSig [] with
    | .error _ => []
    | .ok stack => evalQueries flags .base checker 0 scriptPubKey stack

/-- The legacy rule, with the stack the scriptSig left, gives the same result
under two checkers that answer alike every query it asks the first. -/
theorem verifyLegacyStacks_congr_queries {flags : Flags} {c₁ c₂ : SignatureChecker}
    {scriptSig scriptPubKey : List UInt8}
    (h : c₁.AgreeOn c₂ (verifyLegacyQueries flags c₁ scriptSig scriptPubKey)) :
    verifyLegacyStacks flags c₁ scriptSig scriptPubKey =
      verifyLegacyStacks flags c₂ scriptSig scriptPubKey := by
  rw [verifyLegacyQueries, AgreeOn.append] at h
  unfold verifyLegacyStacks
  rw [← eval_congr_queries h.1]
  have h₂ := h.2
  cases he : eval flags .base c₁ 0 scriptSig [] with
  | error e => rfl
  | ok stack =>
    rw [he] at h₂
    simp only
    rw [eval_congr_queries h₂]

/-- The legacy verdict is the same under two checkers that answer alike every
query the rule asks the first. -/
theorem verifyLegacy_congr_queries {flags : Flags} {c₁ c₂ : SignatureChecker}
    {scriptSig scriptPubKey : List UInt8}
    (h : c₁.AgreeOn c₂ (verifyLegacyQueries flags c₁ scriptSig scriptPubKey)) :
    verifyLegacy flags c₁ scriptSig scriptPubKey =
      verifyLegacy flags c₂ scriptSig scriptPubKey := by
  unfold verifyLegacy
  rw [verifyLegacyStacks_congr_queries h]

/-- Two checkers that answer alike every query the legacy rule asks the first
are asked the same queries. -/
theorem verifyLegacyQueries_congr {flags : Flags} {c₁ c₂ : SignatureChecker}
    {scriptSig scriptPubKey : List UInt8}
    (h : c₁.AgreeOn c₂ (verifyLegacyQueries flags c₁ scriptSig scriptPubKey)) :
    verifyLegacyQueries flags c₁ scriptSig scriptPubKey =
      verifyLegacyQueries flags c₂ scriptSig scriptPubKey := by
  have h' := h
  rw [verifyLegacyQueries, AgreeOn.append] at h'
  unfold verifyLegacyQueries
  rw [← eval_congr_queries h'.1, ← evalQueries_congr h'.1]
  have h₂ := h'.2
  cases he : eval flags .base c₁ 0 scriptSig [] with
  | error e => rfl
  | ok stack =>
    rw [he] at h₂
    simp only
    rw [evalQueries_congr h₂]

/-- The checker queries of one witness script: those of its run, when the
tapscript `OP_SUCCESSx` pre-scan, the tapscript initial stack limit and the
520-byte limit on initial elements let it start; none otherwise. -/
def executeWitnessScriptQueries (flags : Flags) (sigVersion : SigVersion)
    (checker : SignatureChecker) (validationWeight : Int) (script : List UInt8)
    (stack : List (List UInt8)) : List Query :=
  if sigVersion = .tapscript ∧ OpSuccessScan.scan script = .found then []
  else if sigVersion = .tapscript ∧ OpSuccessScan.scan script = .malformed then []
  else if sigVersion = .tapscript ∧ 1000 < stack.length then []
  else if stack.any (fun element => 520 < element.length) then []
  else evalQueries flags sigVersion checker validationWeight script stack

/-- A witness script gives the same verdict under two checkers that answer
alike every query it asks the first. -/
theorem executeWitnessScript_congr_queries {flags : Flags} {sigVersion : SigVersion}
    {c₁ c₂ : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack : List (List UInt8)}
    (h : c₁.AgreeOn c₂
      (executeWitnessScriptQueries flags sigVersion c₁ validationWeight script stack)) :
    executeWitnessScript flags sigVersion c₁ validationWeight script stack =
      executeWitnessScript flags sigVersion c₂ validationWeight script stack := by
  unfold executeWitnessScriptQueries at h
  unfold executeWitnessScript
  split_ifs at h ⊢
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [eval_congr_queries h]

/-- Two checkers that answer alike every query a witness script asks the
first are asked the same queries. -/
theorem executeWitnessScriptQueries_congr {flags : Flags} {sigVersion : SigVersion}
    {c₁ c₂ : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack : List (List UInt8)}
    (h : c₁.AgreeOn c₂
      (executeWitnessScriptQueries flags sigVersion c₁ validationWeight script stack)) :
    executeWitnessScriptQueries flags sigVersion c₁ validationWeight script stack =
      executeWitnessScriptQueries flags sigVersion c₂ validationWeight script stack := by
  unfold executeWitnessScriptQueries at h ⊢
  split_ifs at h ⊢
  · rfl
  · rfl
  · rfl
  · rfl
  · exact evalQueries_congr h

end BtcLean.Script
