import Tests.BlockFixtures
import Tests.CoreCpp
import Tests.ScriptSpend.FlagSubsets
import Tests.SighashJson
import Tests.WycheproofEcdsa
/-!
  # The test driver

  Runs the fixture checks that need `IO` — fetching blocks into the local
  fixture cache and decoding them (the inline golden vectors run as
  elaboration-time `#guard`s and need no driver). Invoked by `lake test`.
-/

open Tests.BlockFixtures

/-- Run every fixture check; exit non-zero if any fails. -/
def main : IO UInt32 := do
  let ok ← checkFixture
    "0000000000000000001c8018d9cb3b742ef25114f27563e3fc4a1902167f9893"
    block481824Checks
  let sigOps ← checkFixture
    "0000000000000000001c8018d9cb3b742ef25114f27563e3fc4a1902167f9893"
    block481824SigOpChecks
  let sighash ← Tests.SighashJson.check
  let wycheproof ← Tests.WycheproofEcdsa.check
  let coreCpp ← Tests.CoreCpp.check
  let flagSubsets ← Tests.ScriptSpend.checkFamily
  return if ok && sigOps && sighash && wycheproof && coreCpp && flagSubsets then 0 else 1
