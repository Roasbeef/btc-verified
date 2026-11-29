import BtcVerified.Script.Taproot.Hash
import BtcVerified.Script.Taproot.ControlBlock
import BtcVerified.Script.Taproot.Tweak
import BtcVerified.Script.Taproot.ScriptPath
import BtcVerified.Script.Taproot.Annex
/-!
  # Taproot (BIP341) script-tree commitments

  Umbrella over the BIP341 commitment layer, one concern per module:

  * `Taproot.Hash` — the `TapLeaf`, `TapBranch` and `TapTweak` tagged hashes
    and the merkle-path fold;
  * `Taproot.ControlBlock` — the control-block layout and its length rule;
  * `Taproot.Tweak` — `taproot_tweak_pubkey`, internal key to output key;
  * `Taproot.ScriptPath` — `verifyScriptPath`, the script-path commitment
    check;
  * `Taproot.Annex` — annex detection and removal.

  The Taproot signature message lives with the other signature hashes, in
  `Script.Sighash.Taproot`.
-/
