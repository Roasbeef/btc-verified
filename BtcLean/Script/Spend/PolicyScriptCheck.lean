import BtcLean.Script.Spend.PolicyVerifyScript
import BtcLean.Script.Spend.ScriptCheck

/-!
  # The script judgment under every script verification flag

  `scriptCheckWith p flags` is `scriptCheck flags` with `verifyScriptWith p`
  in place of `verifyScript`: the per-input verdict Bitcoin Core's
  `CheckInputScripts` reaches under a full flag word (for example
  `STANDARD_SCRIPT_VERIFY_FLAGS` in mempool acceptance). With
  `PolicyFlags.none` it is `scriptCheck flags`
  (`PolicyProperties.scriptCheckWith_none`).
-/

namespace BtcLean.Script

/-- The script judgment under the policy flags `p` and the consensus flags. -/
def scriptCheckWith (p : PolicyFlags) (flags : Flags) : ScriptCheck := fun coins i tx =>
  if coins.length ≠ tx.body.inputs.val.length then false else
  match tx.body.inputs.val[i]?, coins[i]? with
  | some input, some coin =>
    spendVerdict (verifyScriptWith p flags ⟨coins.map Coin.output, i, tx⟩
      input.scriptSig.code.val coin.output.scriptPubKey.code.val (tx.inputWitness i))
  | _, _ => false

end BtcLean.Script
