import BtcLean.Script.Interpreter.SigVersion
import BtcLean.Script.Interpreter.ScriptError

/-!
  # The signature checker interface

  The interpreter core is parametric in everything that needs the spending
  transaction: signature hashing, ECDSA and Schnorr verification, and the
  lock-time comparisons. This mirrors Bitcoin Core's `BaseSignatureChecker`
  (`src/script/interpreter.h`, v28.0); a transaction checker is supplied by
  the sighash and spend-mode layers.

  The interpreter keeps every rule that decides whether a failure *aborts*
  the script rather than pushing false: BIP66 strict DER under DERSIG, the
  tapscript empty-key, unknown-key-type and budget rules, and the negative
  and disabled-bit lock-time rules. The checker answers the remaining
  yes/no questions, except the Schnorr check: as Core's
  `CheckSchnorrSignature` sets `serror` when it fails, the checker reports
  which of the three Schnorr error codes a failure has.
-/

namespace BtcLean.Script

/-- The transaction-dependent checks the interpreter delegates. -/
structure SignatureChecker where
  /-- `CheckECDSASignature` (`interpreter.cpp:1648-1670`): does the signature
  (DER bytes followed by the hash-type byte; possibly empty) verify for the
  public key over the transaction, committing to `scriptCode`? The
  interpreter passes as `scriptCode` the executing script from the byte after
  the last executed `OP_CODESEPARATOR` (or from its start) to its end. Under
  `SigVersion.base` it has already removed every push of the signature(s)
  being checked (`FindAndDelete`), exactly as `EvalScript` does before
  calling the checker (`interpreter.cpp:324-332, 1137-1149`). A false answer
  pushes false; it never aborts. -/
  checkEcdsa : (sig pubkey scriptCode : List UInt8) → SigVersion → Bool
  /-- `CheckSchnorrSignature` (`interpreter.cpp:1673-1698`), asked only for a
  non-empty signature and a 32-byte key in tapscript, given the opcode
  position of the last executed `OP_CODESEPARATOR` (`0xFFFFFFFF` if none).
  The tapleaf hash and annex are fixed per spend and belong to the checker.
  The answer is `.ok ()` for a valid signature, or the error Core's check
  sets: `schnorrSigSize`, `schnorrSigHashType` or `schnorrSig`. An error
  aborts the script with that error, as BIP342 requires for non-empty
  invalid signatures. -/
  checkSchnorr : (sig pubkey : List UInt8) → (codeSeparatorPosition : UInt32) →
    Except ScriptError Unit
  /-- `CheckLockTime` (`interpreter.cpp:1701-1735`), asked only for a
  non-negative operand below `2 ^ 39`. -/
  checkLockTime : Int → Bool
  /-- `CheckSequence` (`interpreter.cpp:1738-1783`), asked only for a
  non-negative operand below `2 ^ 39` whose disable bit (`1 <<< 31`) is
  clear. -/
  checkSequence : Int → Bool

/-- The checker that accepts no signature and no lock time; it reports every
Schnorr signature as one that does not verify. -/
def SignatureChecker.rejectAll : SignatureChecker :=
  ⟨fun _ _ _ _ => false, fun _ _ _ => .error .schnorrSig, fun _ => false, fun _ => false⟩

end BtcLean.Script
