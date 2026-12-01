/-!
  # Consensus script verification flags

  Bitcoin Core passes `EvalScript` a bit set of script verification flags
  (`src/script/interpreter.h`, v28.0). Some of them are soft-fork activations
  and therefore consensus; the rest are relay policy. This structure carries
  only the consensus ones, and the consensus definitions (`eval`,
  `verifyScript`, `scriptCheck`) take it alone: in them every policy-gated
  rule (MINIMALDATA, STRICTENC, LOW_S, NULLFAIL, MINIMALIF in witness v0,
  CLEANSTACK, SIGPUSHONLY, CONST_SCRIPTCODE, WITNESS_PUBKEYTYPE and the
  DISCOURAGE_* family) is off, which is the consensus behaviour. The policy
  flags are `PolicyFlags`; `evalWith`, `verifyScriptWith` and
  `scriptCheckWith` take both and equal the consensus definitions when every
  policy flag is off.

  Only `derSig`, `nullDummy`, `checkLockTimeVerify` and `checkSequenceVerify`
  change what the interpreter core does. `p2sh`, `witness` and `taproot`
  select spend modes in `VerifyScript`; they live here so that the spend-mode
  layer and the interpreter share one flag set.
-/

namespace BtcLean.Script

/-- The consensus script verification flags, one field per soft fork that
changed script validation. -/
structure Flags where
  /-- BIP16 pay-to-script-hash evaluation (`SCRIPT_VERIFY_P2SH`). -/
  p2sh : Bool
  /-- BIP66 strict DER signature encoding (`SCRIPT_VERIFY_DERSIG`). -/
  derSig : Bool
  /-- BIP147: the extra `OP_CHECKMULTISIG` argument must be empty
  (`SCRIPT_VERIFY_NULLDUMMY`). -/
  nullDummy : Bool
  /-- BIP65 `OP_CHECKLOCKTIMEVERIFY` in place of `OP_NOP2`
  (`SCRIPT_VERIFY_CHECKLOCKTIMEVERIFY`). -/
  checkLockTimeVerify : Bool
  /-- BIP112 `OP_CHECKSEQUENCEVERIFY` in place of `OP_NOP3`
  (`SCRIPT_VERIFY_CHECKSEQUENCEVERIFY`). -/
  checkSequenceVerify : Bool
  /-- BIP141 witness program evaluation (`SCRIPT_VERIFY_WITNESS`). -/
  witness : Bool
  /-- BIP341/BIP342 Taproot and tapscript (`SCRIPT_VERIFY_TAPROOT`). -/
  taproot : Bool
  deriving DecidableEq

/-- Every consensus flag off: the original rules before any script soft fork. -/
def Flags.none : Flags := ⟨false, false, false, false, false, false, false⟩

/-- Every consensus flag on: the rules in force since Taproot activation. -/
def Flags.all : Flags := ⟨true, true, true, true, true, true, true⟩

end BtcLean.Script
