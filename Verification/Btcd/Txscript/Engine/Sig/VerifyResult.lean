/-!
  # The result of one signature verification

  `verifyResult` (`txscript/sigvalidate.go`, fork commit `9c971df`): whether
  the signature verified. Since that commit the CONST_SCRIPTCODE policy is
  checked by `opcodeCheckSig` before any verifier is built, and the result no
  longer reports whether the signature was found in the script code.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

/-- `verifyResult`: the verification verdict. -/
structure VerifyResult where
  /-- `sigValid`. -/
  sigValid : Bool
  deriving DecidableEq, Repr

end Sig
end TxscriptEngine
end Perennial
