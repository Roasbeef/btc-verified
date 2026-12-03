import BtcLean.Script.Spend.Checker

/-!
  # The checks a spend asks of its transaction

  The whole-spend rule (`verifyScript`, `scriptCheck`) consults the spending
  transaction only through four checks, all defined in `Spend.Checker` over
  a `SpendContext`: ECDSA (`checkEcdsa`), Schnorr under an annex and an
  optional BIP342 extension (`checkSchnorrSignature`, used both on the
  Taproot key path, with no extension, and by the tapscript checker),
  `checkLockTime` and `checkSequence`. `SpendChecker` is those four
  functions as one value, so that the spend rule can be stated over any
  answers to them (`Spend.VerifyScriptBy`) and the transaction's own
  answers recovered as one instance, `SpendContext.spendChecker`.

  `SpendChecker.signatureChecker` builds the interpreter's checker for one
  script execution from them exactly as `SpendContext.signatureChecker`
  does from a context.

  Checked claims:
  * `SpendContext.signatureChecker_eq_spendChecker`: a context's checker
    for an annex and tapleaf hash is the one its `spendChecker` builds
    (definitional).
-/

namespace BtcLean.Script

/-- The answers a spend needs from its transaction: the four checks of
Core's `GenericTransactionSignatureChecker`, with the Schnorr check taking the
annex and BIP342 extension explicitly. -/
structure SpendChecker where
  /-- `CheckECDSASignature`: does the signature (DER bytes and hash-type
  byte) verify under the public key for the script code and signature
  version? -/
  checkEcdsa : (sig pubkey scriptCode : List UInt8) → SigVersion → Bool
  /-- `CheckSchnorrSignature` under the input's annex and, in tapscript, the
  BIP342 extension (none on the Taproot key path): `.ok ()` for a valid
  signature under the 32-byte key, or a Schnorr error. -/
  checkSchnorr : (annex : Option (List UInt8)) → Option Sighash.ScriptPathExtension →
    (sig pubkey : List UInt8) → Except SpendError Unit
  /-- `CheckLockTime` for an operand. -/
  checkLockTime : Int → Bool
  /-- `CheckSequence` for an operand. -/
  checkSequence : Int → Bool

namespace SpendChecker

/-- The interpreter's checker for one script execution, given the input's
annex and, in tapscript, the executing leaf's tapleaf hash: the Schnorr
answer is `checkSchnorr` under the leaf's extension with its error renamed to
the interpreter's code of the same Core name, and a `schnorrSig` failure
without a tapleaf hash. -/
def signatureChecker (sc : SpendChecker) (annex : Option (List UInt8))
    (tapleafHash : Option Hash256) : SignatureChecker where
  checkEcdsa := sc.checkEcdsa
  checkSchnorr sig pubkey codeSeparatorPosition :=
    match tapleafHash with
    | none => .error .schnorrSig
    | some leaf =>
      (sc.checkSchnorr annex
          (some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition })
          sig pubkey).mapError SpendContext.schnorrScriptError
  checkLockTime := sc.checkLockTime
  checkSequence := sc.checkSequence

end SpendChecker

namespace SpendContext

/-- The transaction's own answers to the spend's checks. -/
def spendChecker (ctx : SpendContext) : SpendChecker :=
  ⟨ctx.checkEcdsa, ctx.checkSchnorrSignature, ctx.checkLockTime, ctx.checkSequence⟩

/-- A context's checker for an annex and tapleaf hash is the checker its
`spendChecker` builds for them. -/
theorem signatureChecker_eq_spendChecker (ctx : SpendContext) (annex : Option (List UInt8))
    (tapleafHash : Option Hash256) :
    ctx.signatureChecker annex tapleafHash = ctx.spendChecker.signatureChecker annex tapleafHash :=
  rfl

end SpendContext

end BtcLean.Script
