/-!
  # The result of one signature verification

  `verifyResult` (`txscript/sigvalidate.go`, fork commit `bfb9708`): whether
  the signature verified, and, for the legacy verifier, whether removing the
  signature from the script code removed anything (`sigMatch`, which only
  the CONST_SCRIPTCODE policy reads).
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

/-- `verifyResult`: the verification verdict and whether the signature was
found in (and removed from) the script code. -/
structure VerifyResult where
  /-- `sigValid`. -/
  sigValid : Bool
  /-- `sigMatch`. -/
  sigMatch : Bool
  deriving DecidableEq, Repr

end Sig
end TxscriptEngine
end Perennial
