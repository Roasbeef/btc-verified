import BtcLean.Consensus.Activation.ScriptFlags
import Tests.GoldenVectors
/-!
  # Mainnet block script flags

  Checks `ScriptFlagParams.mainnet` against two outside records.

  The first is the flag table `Tests/ScriptSpend/mainnet_spends.py` carried
  before it took its flags from Lean: its `flags(h)` output at the 8 distinct
  heights of the ten spends it listed then and at both sides of each of the
  four activation heights (`h - 1` and `h`), 16 heights in all. Each row is the
  Python output verbatim; the comparison is as flag sets, since the Python
  table listed NULLDUMMY after WITNESS rather than in bit order.

  The second is Core's `CMainParams` (`kernel/chainparams.cpp:88-91`, v28.0):
  the two exception hashes as Core writes them, in display hex, and the
  flags of each exception block at its height. The heights 170,060 and
  692,261 were read from blockstream.info and mempool.space, which agreed;
  they are not authenticated against a node or a header chain.
-/

namespace Tests.BlockScriptFlags

open BtcLean BtcLean.Consensus BtcLean.Script Tests.GoldenVectors

set_option linter.hashCommand false

/-- `(height, flags(height))` from `mainnet_spends.py`'s former table. -/
def pythonRows : List (Nat × String) :=
  [(110300, "P2SH,WITNESS,TAPROOT"),
   (156401, "P2SH,WITNESS,TAPROOT"),
   (165084, "P2SH,WITNESS,TAPROOT"),
   (238797, "P2SH,WITNESS,TAPROOT"),
   (268932, "P2SH,WITNESS,TAPROOT"),
   (363724, "P2SH,WITNESS,TAPROOT"),
   (363725, "P2SH,DERSIG,WITNESS,TAPROOT"),
   (388380, "P2SH,DERSIG,WITNESS,TAPROOT"),
   (388381, "P2SH,DERSIG,CHECKLOCKTIMEVERIFY,WITNESS,TAPROOT"),
   (419327, "P2SH,DERSIG,CHECKLOCKTIMEVERIFY,WITNESS,TAPROOT"),
   (419328, "P2SH,DERSIG,CHECKLOCKTIMEVERIFY,CHECKSEQUENCEVERIFY,WITNESS,TAPROOT"),
   (481823, "P2SH,DERSIG,CHECKLOCKTIMEVERIFY,CHECKSEQUENCEVERIFY,WITNESS,TAPROOT"),
   (481824, "P2SH,DERSIG,CHECKLOCKTIMEVERIFY,CHECKSEQUENCEVERIFY,WITNESS,NULLDUMMY,TAPROOT"),
   (709640, "P2SH,DERSIG,CHECKLOCKTIMEVERIFY,CHECKSEQUENCEVERIFY,WITNESS,NULLDUMMY,TAPROOT"),
   (760000, "P2SH,DERSIG,CHECKLOCKTIMEVERIFY,CHECKSEQUENCEVERIFY,WITNESS,NULLDUMMY,TAPROOT"),
   (780001, "P2SH,DERSIG,CHECKLOCKTIMEVERIFY,CHECKSEQUENCEVERIFY,WITNESS,NULLDUMMY,TAPROOT")]

/-- Whether the mainnet flags at a row's height are the row's flag set. -/
def rowAgrees (row : Nat × String) : Bool :=
  VerifyFlags.ofNames (row.2.splitOn ",") ==
    some (VerifyFlags.ofConsensus (ScriptFlagParams.mainnet.heightFlags row.1))

#guard pythonRows.length = 16
#guard (pythonRows.filter rowAgrees).length = 16

-- Every activation height and the height below it are among the rows.
#guard [363725, 388381, 419328, 481824].all fun h =>
  pythonRows.any (·.1 == h) && pythonRows.any (·.1 == h - 1)

-- The exception hashes are Core's, written in display hex.
#guard ScriptFlagParams.bip16ExceptionHash ==
  hashOfDisplay "00000000000002dc756eebf4f49723ed8d30cc28a5f108eb94b1ba88ac4f9c22"
#guard ScriptFlagParams.taprootExceptionHash ==
  hashOfDisplay "0000000000000000000f14c35b2d841e986ab5441de8c585d5ffe55ea1e395ad"

-- The BIP16 exception block (height 170,060) is checked under no flag.
#guard ScriptFlagParams.mainnet.blockScriptFlags 170060 ScriptFlagParams.bip16ExceptionHash ==
  Flags.none

-- The Taproot exception block (height 692,261) is checked under every
-- consensus flag but TAPROOT.
#guard ScriptFlagParams.mainnet.blockScriptFlags 692261 ScriptFlagParams.taprootExceptionHash ==
  { Flags.all with taproot := false }

-- Each exception hash at the other one's height still gets its own entry.
#guard ScriptFlagParams.mainnet.blockScriptFlags 170060 ScriptFlagParams.taprootExceptionHash ==
  { Flags.none with p2sh := true, witness := true }
#guard ScriptFlagParams.mainnet.blockScriptFlags 692261 ScriptFlagParams.bip16ExceptionHash ==
  { Flags.all with p2sh := false, witness := false, taproot := false }

/-- The genesis block hash, which is no exception. -/
def genesisHash : Hash256 :=
  hashOfDisplay "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f"

-- At the exception heights, a hash with no entry gets the height's flags.
#guard ScriptFlagParams.mainnet.blockScriptFlags 170060 genesisHash ==
  ScriptFlagParams.defaultFlags
#guard ScriptFlagParams.mainnet.blockScriptFlags 692261 genesisHash == Flags.all

end Tests.BlockScriptFlags
