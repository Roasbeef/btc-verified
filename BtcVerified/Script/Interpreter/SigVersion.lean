/-!
  # Signature versions

  Bitcoin Core's `SigVersion` (`src/script/interpreter.h`, v28.0) names the
  rule set a script executes under. `TAPROOT` (key-path spending) runs no
  script, so `EvalScript` asserts it never sees it (`interpreter.cpp:417`);
  it is omitted here.
-/

namespace BtcVerified.Script

/-- The rule set under which a script is executed. -/
inductive SigVersion where
  /-- Legacy scripts: scriptSig, scriptPubKey and BIP16 redeem scripts. -/
  | base
  /-- BIP141 witness version 0 scripts (P2WSH witness scripts). -/
  | witnessV0
  /-- BIP342 tapscript: Taproot script-path leaves of leaf version `0xc0`. -/
  | tapscript
  deriving DecidableEq, Repr

/-- Whether the legacy and witness v0 resource limits apply: the 10,000-byte
script size and the 201 non-push opcode count (`interpreter.cpp:427,449`). -/
def SigVersion.isPreTapscript : SigVersion → Bool
  | .base | .witnessV0 => true
  | .tapscript => false

end BtcVerified.Script
