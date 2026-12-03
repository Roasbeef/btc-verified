import BtcLean.Script.Spend.SpendChecker
import BtcLean.Script.Interpreter.Query

/-!
  # A question a spend asks of its transaction

  `SpendQuery` names one call of one of the four `SpendChecker` checks with
  its arguments, as `Query` does for a script run's `SignatureChecker`. The
  Schnorr form carries the annex and the BIP342 extension: the Taproot key
  path asks it with no extension, and a tapscript run with the leaf's
  extension. `SpendChecker.answer` is the reply, and
  `SpendChecker.AgreeOn sc₁ sc₂ queries` says two spend checkers reply alike
  to every query in a list.

  `SpendQuery.lift annex leaf` turns the queries of a script run under
  `sc.signatureChecker annex leaf` into spend queries: ECDSA, lock-time and
  sequence queries unchanged, a Schnorr query with the leaf's extension, and
  no query for a Schnorr check without a tapleaf hash, which that checker
  answers without consulting `sc`.

  Checked claims:
  * `SpendChecker.AgreeOn.append`: agreement on two lists is agreement on
    their concatenation.
  * `SpendChecker.answer_schnorr`: equal answers to a Schnorr query mean
    equal Schnorr results.
  * `SpendChecker.agreeOn_lift`: two spend checkers that agree on the
    lifted queries of a script run build checkers that agree on the run's
    queries.
-/

namespace BtcLean.Script

/-- One call to a `SpendChecker`, with its arguments. -/
inductive SpendQuery where
  /-- `checkEcdsa sig pubkey scriptCode sigVersion`. -/
  | ecdsa (sig pubkey scriptCode : List UInt8) (sigVersion : SigVersion)
  /-- `checkSchnorr annex ext sig pubkey`. -/
  | schnorr (annex : Option (List UInt8)) (ext : Option Sighash.ScriptPathExtension)
      (sig pubkey : List UInt8)
  /-- `checkLockTime n`. -/
  | lockTime (n : Int)
  /-- `checkSequence n`. -/
  | sequence (n : Int)
  deriving DecidableEq

namespace SpendQuery

/-- The spend queries behind one query of a script run under the checker
built for an annex and tapleaf hash: the same call for ECDSA, lock time and
sequence; for Schnorr, the call under the leaf's extension, or none without
a tapleaf hash. -/
def ofQuery (annex : Option (List UInt8)) (tapleafHash : Option Hash256) :
    Query → List SpendQuery
  | .ecdsa sig pubkey scriptCode sigVersion => [.ecdsa sig pubkey scriptCode sigVersion]
  | .schnorr sig pubkey codeSeparatorPosition =>
    match tapleafHash with
    | none => []
    | some leaf =>
      [.schnorr annex (some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition })
        sig pubkey]
  | .lockTime n => [.lockTime n]
  | .sequence n => [.sequence n]

/-- The spend queries behind the queries of a script run under the checker
built for an annex and tapleaf hash, in order. -/
def lift (annex : Option (List UInt8)) (tapleafHash : Option Hash256) (queries : List Query) :
    List SpendQuery :=
  queries.flatMap (ofQuery annex tapleafHash)

end SpendQuery

namespace SpendChecker

/-- The spend checker's reply to a query: the verdict of a yes/no check, or
for a Schnorr check `.ok true` when it passes and its error when it fails. -/
def answer (sc : SpendChecker) : SpendQuery → Except SpendError Bool
  | .ecdsa sig pubkey scriptCode sigVersion => .ok (sc.checkEcdsa sig pubkey scriptCode sigVersion)
  | .schnorr annex ext sig pubkey => (sc.checkSchnorr annex ext sig pubkey).map fun () => true
  | .lockTime n => .ok (sc.checkLockTime n)
  | .sequence n => .ok (sc.checkSequence n)

/-- Two spend checkers answer every query in the list alike. -/
def AgreeOn (sc₁ sc₂ : SpendChecker) (queries : List SpendQuery) : Prop :=
  ∀ q ∈ queries, sc₁.answer q = sc₂.answer q

/-- Two spend checkers agree on a concatenation of lists exactly when they
agree on each list. -/
theorem AgreeOn.append {sc₁ sc₂ : SpendChecker} {qs qs' : List SpendQuery} :
    AgreeOn sc₁ sc₂ (qs ++ qs') ↔ AgreeOn sc₁ sc₂ qs ∧ AgreeOn sc₁ sc₂ qs' := by
  simp only [AgreeOn, List.mem_append]
  exact ⟨fun h => ⟨fun q hq => h q (.inl hq), fun q hq => h q (.inr hq)⟩,
    fun h q hq => hq.elim (h.1 q) (h.2 q)⟩

/-- Equal answers to a Schnorr query mean equal Schnorr results. -/
theorem answer_schnorr {sc₁ sc₂ : SpendChecker} {annex : Option (List UInt8)}
    {ext : Option Sighash.ScriptPathExtension} {sig pubkey : List UInt8}
    (h : sc₁.answer (.schnorr annex ext sig pubkey) = sc₂.answer (.schnorr annex ext sig pubkey)) :
    sc₁.checkSchnorr annex ext sig pubkey = sc₂.checkSchnorr annex ext sig pubkey := by
  simp only [answer] at h
  cases h₁ : sc₁.checkSchnorr annex ext sig pubkey <;>
    cases h₂ : sc₂.checkSchnorr annex ext sig pubkey <;>
    simp_all [Except.map]

/-- Two spend checkers that answer alike every lifted query of a script run
under the checkers they build for an annex and tapleaf hash build checkers
that answer alike every query of the run. -/
theorem agreeOn_lift {sc₁ sc₂ : SpendChecker} {annex : Option (List UInt8)}
    {tapleafHash : Option Hash256} {queries : List Query}
    (h : sc₁.AgreeOn sc₂ (SpendQuery.lift annex tapleafHash queries)) :
    (sc₁.signatureChecker annex tapleafHash).AgreeOn (sc₂.signatureChecker annex tapleafHash)
      queries := by
  intro q hq
  have hq' : ∀ q' ∈ SpendQuery.ofQuery annex tapleafHash q, sc₁.answer q' = sc₂.answer q' :=
    fun q' hq' => h q' (List.mem_flatMap.mpr ⟨q, hq, hq'⟩)
  cases q with
  | ecdsa sig pubkey scriptCode sigVersion =>
    simpa [SpendQuery.ofQuery, answer, SignatureChecker.answer, signatureChecker] using hq'
  | schnorr sig pubkey position =>
    cases tapleafHash with
    | none => rfl
    | some leaf =>
      have hs := answer_schnorr (hq' _ (List.mem_singleton_self _))
      simp only [SignatureChecker.answer, signatureChecker, hs]
  | lockTime n =>
    simpa [SpendQuery.ofQuery, answer, SignatureChecker.answer, signatureChecker] using hq'
  | sequence n =>
    simpa [SpendQuery.ofQuery, answer, SignatureChecker.answer, signatureChecker] using hq'

end SpendChecker

end BtcLean.Script
