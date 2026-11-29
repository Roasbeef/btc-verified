import BtcVerified.Script.Interpreter.Flags
import BtcVerified.Script.Interpreter.SignatureChecker

/-!
  # The fixed context of one script execution

  What stays constant while one script runs: the flags, the signature
  version, the signature checker and the script bytes themselves (needed to
  cut the script code that signature checks commit to). These are the
  arguments of Bitcoin Core's `EvalScript` other than the stack
  (`src/script/interpreter.cpp:406`, v28.0).
-/

namespace BtcVerified.Script

/-- The parameters of one `EvalScript` call that do not change during it. -/
structure Context where
  /-- The consensus verification flags. -/
  flags : Flags
  /-- The rule set the script runs under. -/
  sigVersion : SigVersion
  /-- The transaction-dependent checks. -/
  checker : SignatureChecker
  /-- The whole script being executed. -/
  script : List UInt8

end BtcVerified.Script
