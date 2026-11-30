import BtcVerified.Script.Spend.WitnessProgram

/-!
  # What `verifyWitnessProgram` leaves the engine with

  `WitnessOutcome` names the outcomes of the fork's
  `Engine.verifyWitnessProgram` (`engine.go`, fork commit `520cb47`), in the
  Lean rule's vocabulary, so that the Go triple
  (`WitnessProgram.lean`) and its link to the rule's `verifyWitnessProgram`
  (`WitnessProgramModel.lean`) share one statement:

  * `reject`: a non-`nil` error;
  * `rejectStack`: a non-`nil` error from the step that accepts a witness
    program of a version without rules, which reads the data stack the
    scriptPubKey (or redeem script) left;
  * `accept`: `nil`, nothing changed (a Taproot output with the TAPROOT flag
    off);
  * `succeed annex`: `nil`, and a taproot context marked to succeed, with
    the witness's annex (the key path, an OP_SUCCESSx leaf, a leaf version
    without rules);
  * `keepBottom bottom`: `nil`, and the data stack reduced to its bottom
    element (a witness program of a version without rules);
  * `run script stack tap`: `nil`, with `script` appended to the engine's
    scripts and `stack` (top first) as the data stack; `tap` is `none` for
    witness v0 and, for tapscript, the annex, the tapleaf hash and the
    initial validation weight.

  Checked claims: none; this module fixes a type.
-/

namespace Perennial.TxscriptEngine.Setup

/-- The outcomes of `verifyWitnessProgram` (module header). -/
inductive WitnessOutcome where
  /-- A non-`nil` error. -/
  | reject
  /-- A non-`nil` error from accepting a program of a version without rules. -/
  | rejectStack
  /-- `nil`, nothing changed. -/
  | accept
  /-- `nil`, a taproot context marked to succeed, with this annex. -/
  | succeed (annex : Option (List UInt8))
  /-- `nil`, the data stack reduced to this bottom element. -/
  | keepBottom (bottom : List UInt8)
  /-- `nil`, this script to run next on this stack (top first); for
  tapscript, the annex, the tapleaf hash bytes and the validation weight. -/
  | run (script : List UInt8) (stack : List (List UInt8))
      (tap : Option (Option (List UInt8) × List UInt8 × Int))

end Perennial.TxscriptEngine.Setup
