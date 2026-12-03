import Txscript.Engine.Sig.Link
import BtcLean.Script.Interpreter.Queries

/-!
  # The signature link on the queries of one step

  `SigLink ops checker v` (`Link.lean`) asks the fork's call sequences to
  answer the Lean checker on every signature, key and script code.
  An opcode consults the checker only on the queries the interpreter lists
  for it (`Interpreter.executeQueries`, `BtcLean/Script/Interpreter/Queries.lean`),
  so the opcode theorems of this directory need the link only there.
  `SigLinkOn ops checker v queries` is `SigLink` restricted to a list of
  queries: each ECDSA and Schnorr clause is asked only of a query in the
  list. The BIP143 sighash clause is about `ops` alone and stays as it is.

  A checker linked on a list can be replaced by one linked everywhere that
  answers the list alike (`SigLinkOn.exists_sigLink`): the replacement asks
  the original checker on the list and the fork's sequences off it. With
  the interpreter's congruence theorems (`checkSignature_congr`,
  `execute_congr`, `matchSignatures_congr`), the Lean side of an opcode is
  the same under both checkers, so each opcode theorem proved under
  `SigLink` holds under `SigLinkOn` for the opcode's queries.

  Checked claims:
  * `SigLink.on`: global agreement is agreement on every query list.
  * `SigLinkOn.exists_sigLink`: a checker linked on a query list agrees on
    that list with a checker linked on every query.
  * `checkSig_congr`, `checkSigAdd_congr`, `checkMultiSig_congr`: the
    rule's three signature opcodes give the same result under a second
    checker that agrees with the context's checker on the opcode's queries.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcLean.Script (Context ExecState Query SignatureChecker SigVersion)
open _root_.BtcLean.Script.Interpreter (executeQueries)

/-- The checker of the Lean context, for a script run under signature version
`v`, is answered by the fork's call sequences on the queries in the list
(module header). -/
structure SigLinkOn (ops : SigOps) (checker : SignatureChecker) (v : SigVersion)
    (queries : List Query) : Prop where
  /-- An empty ECDSA signature in a listed query never verifies. -/
  ecdsa_nil : ∀ pubKey code v', Query.ecdsa [] pubKey code v' ∈ queries →
    checker.checkEcdsa [] pubKey code v' = false
  /-- A non-empty ECDSA signature in a listed query verifies exactly when the
  fork's sequence accepts it. -/
  ecdsa : ∀ sig pubKey code v', Query.ecdsa sig pubKey code v' ∈ queries → sig ≠ [] →
    v' ≠ .tapscript → checker.checkEcdsa sig pubKey code v' = ops.ecdsaOutcome v' sig pubKey code
  /-- The BIP143 sighash call never fails. -/
  witnessV0Sighash_isSome : ∀ code hashType, (ops.witnessV0Sighash code hashType).isSome
  /-- In tapscript, a non-empty Schnorr signature under a 32-byte key in a
  listed query verifies exactly when the fork's sequence accepts it. -/
  schnorr : v = .tapscript → ∀ sig pubKey pos, Query.schnorr sig pubKey pos ∈ queries →
    sig ≠ [] → pubKey.length = 32 →
    (checker.checkSchnorr sig pubKey pos).isOk = ops.schnorrOutcome sig pubKey pos

/-- A checker answered by the fork's call sequences on every query is
answered by them on any list of queries. -/
theorem SigLink.on {ops : SigOps} {checker : SignatureChecker} {v : SigVersion}
    (h : SigLink ops checker v) (queries : List Query) : SigLinkOn ops checker v queries where
  ecdsa_nil pubKey code v' _ := h.ecdsa_nil pubKey code v'
  ecdsa sig pubKey code v' _ := h.ecdsa sig pubKey code v'
  witnessV0Sighash_isSome := h.witnessV0Sighash_isSome
  schnorr hv sig pubKey pos _ := h.schnorr hv sig pubKey pos

/-- The checker that asks `checker` on the listed queries and the fork's call
sequences on every other one (module header). -/
def SigLinkOn.patch (ops : SigOps) (checker : SignatureChecker) (queries : List Query) :
    SignatureChecker where
  checkEcdsa sig pubKey code v' :=
    if Query.ecdsa sig pubKey code v' ∈ queries then checker.checkEcdsa sig pubKey code v'
    else !sig.isEmpty && ops.ecdsaOutcome v' sig pubKey code
  checkSchnorr sig pubKey pos :=
    if Query.schnorr sig pubKey pos ∈ queries then checker.checkSchnorr sig pubKey pos
    else if ops.schnorrOutcome sig pubKey pos then .ok () else .error .schnorrSig
  checkLockTime := checker.checkLockTime
  checkSequence := checker.checkSequence

/-- A checker answered by the fork's call sequences on a list of queries
answers that list alike with a checker answered by them on every query. -/
theorem SigLinkOn.exists_sigLink {ops : SigOps} {checker : SignatureChecker} {v : SigVersion}
    {queries : List Query} (h : SigLinkOn ops checker v queries) :
    ∃ c, SigLink ops c v ∧ checker.AgreeOn c queries := by
  refine ⟨SigLinkOn.patch ops checker queries, ⟨?_, ?_, h.witnessV0Sighash_isSome, ?_⟩, ?_⟩
  · intro pubKey code v'
    by_cases hq : Query.ecdsa [] pubKey code v' ∈ queries
    · simp [SigLinkOn.patch, hq, h.ecdsa_nil pubKey code v' hq]
    · simp [SigLinkOn.patch, hq]
  · intro sig pubKey code v' hne hv
    by_cases hq : Query.ecdsa sig pubKey code v' ∈ queries
    · simp [SigLinkOn.patch, hq, h.ecdsa sig pubKey code v' hq hne hv]
    · simp [SigLinkOn.patch, hq, hne]
  · intro hv sig pubKey pos hne hlen
    by_cases hq : Query.schnorr sig pubKey pos ∈ queries
    · simp [SigLinkOn.patch, hq, h.schnorr hv sig pubKey pos hq hne hlen]
    · simp only [SigLinkOn.patch, hq, ite_false]
      cases ops.schnorrOutcome sig pubKey pos <;> rfl
  · intro q hq
    cases q <;> simp [SignatureChecker.answer, SigLinkOn.patch, hq]

/-- The rule's `OP_CHECKSIG(VERIFY)` gives the same result under a second
checker that agrees with the context's checker on the opcode's queries. -/
theorem checkSig_congr {ctx : Context} {c : SignatureChecker} {verify : Bool} {s : ExecState}
    (h : ctx.checker.AgreeOn c (executeQueries ctx (.checkSig verify) s)) :
    _root_.BtcLean.Script.Interpreter.checkSig ctx verify s =
      _root_.BtcLean.Script.Interpreter.checkSig { ctx with checker := c } verify s :=
  (_root_.BtcLean.Script.Interpreter.execute_congr (data := []) (nextByte := 0) h).1

/-- The rule's `OP_CHECKSIGADD` gives the same result under a second checker
that agrees with the context's checker on the opcode's queries. -/
theorem checkSigAdd_congr {ctx : Context} {c : SignatureChecker} {s : ExecState}
    (h : ctx.checker.AgreeOn c (executeQueries ctx .checkSigAdd s)) :
    _root_.BtcLean.Script.Interpreter.checkSigAdd ctx s =
      _root_.BtcLean.Script.Interpreter.checkSigAdd { ctx with checker := c } s :=
  (_root_.BtcLean.Script.Interpreter.execute_congr (data := []) (nextByte := 0) h).1

/-- The rule's `OP_CHECKMULTISIG(VERIFY)` gives the same result under a second
checker that agrees with the context's checker on the opcode's queries. -/
theorem checkMultiSig_congr {ctx : Context} {c : SignatureChecker} {verify : Bool}
    {s : ExecState} (h : ctx.checker.AgreeOn c (executeQueries ctx (.checkMultiSig verify) s)) :
    _root_.BtcLean.Script.Interpreter.checkMultiSig ctx verify s =
      _root_.BtcLean.Script.Interpreter.checkMultiSig { ctx with checker := c } verify s :=
  (_root_.BtcLean.Script.Interpreter.execute_congr (data := []) (nextByte := 0) h).1

end Sig
end TxscriptEngine
end Perennial
