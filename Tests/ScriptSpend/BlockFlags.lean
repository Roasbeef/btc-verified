import BtcLean.Consensus.Activation.ScriptFlags

/-!
  # Mainnet block flags for the mainnet spends

  `Tests/ScriptSpend/mainnet_spends.py` checks each recorded spend under the
  flags of its block. It takes those flags from this script, so the Lean
  definition `ScriptFlagParams.mainnet.heightFlags` is their only source. Not
  part of the build; run from the repository root:

      lake env lean --run Tests/ScriptSpend/BlockFlags.lean 156401 481824

  It prints one line per height argument, the height, a tab, and the names of
  the flags on at that height outside the two exception blocks, in bit order
  and separated by commas. A malformed height is an error. The script takes
  no block hash: none of the spends is in an exception block (the script
  holds the heights of both exception blocks out of its list).
-/

namespace Tests.ScriptSpend.BlockFlags

open BtcLean.Consensus BtcLean.Script

/-- The flag names `mainnet_spends.py` records for a height. -/
def flagText (height : Nat) : String :=
  ",".intercalate (VerifyFlags.ofConsensus (ScriptFlagParams.mainnet.heightFlags height)).names

end Tests.ScriptSpend.BlockFlags

open Tests.ScriptSpend.BlockFlags in
/-- Print the flags of every height given on the command line. -/
def main (args : List String) : IO UInt32 := do
  for arg in args do
    match arg.toNat? with
    | some height => IO.println s!"{height}\t{flagText height}"
    | none =>
      IO.eprintln s!"not a height: {arg}"
      return 1
  return 0
