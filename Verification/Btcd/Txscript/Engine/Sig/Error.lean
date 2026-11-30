/-!
  # The errors the fork's signature opcodes return

  The Go-order models of the five signature opcodes (`Engine/Sig/`) return
  `Except SigError _`. `SigError` names the error values the fork's
  `opcodeCheckSig`, `opcodeCheckSigVerify`, `opcodeCheckSigAdd`,
  `opcodeCheckMultiSig` and `opcodeCheckMultiSigVerify` (`txscript/opcode.go`,
  fork commit `bfb9708`) and the functions they call (`sigvalidate.go`,
  `engine.go`, `stack.go`) can produce, one constructor per Go error code or
  non-script error value. The handler template (`HandlerRefines`) only asks
  whether the error is nil, so the theorems compare verdicts; the names are
  kept so that a later Perennial triple can say which Go return each model
  branch is.

  Only one distinction matters inside the models themselves: whether an
  error is a script `Error` (`errors.As(err, &scriptErr)` in
  `opcodeCheckSig`). `errECDSAParse`, the one non-script error the ECDSA
  verifier constructors return, makes `OP_CHECKSIG` push false instead of
  failing (`SigError.isScriptError`).
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

/-- The error values the fork's signature opcodes can return (module
header). -/
inductive SigError where
  /-- `ErrInvalidStackOperation`: a pop from a stack with too few items. -/
  | invalidStackOperation
  /-- `ErrNumberTooBig` / `ErrMinimalData`: `PopInt` on an operand that is not
  a 4-byte script number. -/
  | invalidNumber
  /-- `ErrInvalidSigHashType` (STRICTENC, policy). -/
  | invalidSigHashType
  /-- Any of the `ErrSig…` DER-shape errors of `checkSignatureEncoding`
  (BIP66 under DERSIG, or STRICTENC). -/
  | sigDer
  /-- `ErrSigHighS` (LOW_S, policy). -/
  | sigHighS
  /-- `ErrWitnessPubKeyType` (WITNESS_PUBKEYTYPE, policy). -/
  | witnessPubKeyType
  /-- `ErrPubKeyType` (STRICTENC, policy). -/
  | pubKeyType
  /-- `errECDSAParse`: the public key or the signature does not parse. Not a
  script `Error`. -/
  | ecdsaParse
  /-- `ErrNonConstScriptCode` (CONST_SCRIPTCODE, policy). -/
  | nonConstScriptCode
  /-- `ErrNullFail`: NULLFAIL (policy), or a failed non-empty tapscript
  signature (consensus, BIP342). -/
  | nullFail
  /-- `ErrTaprootMaxSigOps`: the tapscript validation-weight budget went
  negative. -/
  | taprootMaxSigOps
  /-- `ErrTaprootPubkeyIsEmpty`: an empty public key in tapscript. -/
  | taprootPubkeyIsEmpty
  /-- The error `SchnorrPubKeyParse` returns for a 32-byte key that does not
  lift. -/
  | schnorrPubKey
  /-- The error `SchnorrSignatureParse` returns for a malformed 64-byte
  signature. -/
  | schnorrSignature
  /-- `ErrInvalidTaprootSigLen`: a tapscript signature that is neither 64
  bytes nor 65 bytes with a non-zero hash type. -/
  | invalidTaprootSigLen
  /-- `ErrDiscourageUpgradeablePubKeyType` (policy). -/
  | discourageUpgradeablePubKeyType
  /-- `ErrReservedOpcode`: `OP_CHECKSIGADD` outside tapscript. -/
  | reservedOpcode
  /-- `ErrTapscriptCheckMultisig`: `OP_CHECKMULTISIG(VERIFY)` in tapscript. -/
  | tapscriptCheckMultisig
  /-- `ErrInvalidPubKeyCount`. -/
  | invalidPubKeyCount
  /-- `ErrTooManyOperations`. -/
  | tooManyOperations
  /-- `ErrInvalidSignatureCount`. -/
  | invalidSignatureCount
  /-- `ErrSigNullDummy` (NULLDUMMY, BIP147). -/
  | sigNullDummy
  /-- `ErrCheckSigVerify`. -/
  | checkSigVerify
  /-- `ErrCheckMultiSigVerify`. -/
  | checkMultiSigVerify
  /-- The error `calcWitnessSignatureHashRaw` returns (an input index past the
  last input), which `opcodeCheckMultiSig` propagates. -/
  | witnessSighash
  /-- A Go panic: the zero `sigVerifier` (`sigVerifierNone`), or an index out
  of range. The models mark the branches the engine never reaches with it. -/
  | panic
  deriving DecidableEq, Repr

/-- Whether an error is a script `Error` (`errors.As(err, &scriptErr)`):
every error here except the library errors `errECDSAParse`, the two Schnorr
parse errors and the BIP143 sighash error (only `errECDSAParse` ever reaches
the test). -/
def SigError.isScriptError : SigError → Bool
  | .ecdsaParse | .schnorrPubKey | .schnorrSignature | .witnessSighash => false
  | _ => true

end Sig
end TxscriptEngine
end Perennial
