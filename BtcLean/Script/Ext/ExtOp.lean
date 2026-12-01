/-!
  # The proposed tapscript opcodes the extension models

  The extended interpreter (`BtcLean.Script.Ext`) models four opcodes that
  are proposals, not consensus. Bitcoin's tapscript rule treats their bytes
  as `OP_SUCCESSx`; nothing here changes that rule. Each constructor names
  one proposal:

  * `cat`: `OP_CAT`, BIP 347;
  * `tx`: `OP_TX`, the draft "OP_TX" BIP (Rusty Russell, version 0.1.0),
    of which only two selectors are modelled;
  * `csfs`: `OP_CHECKSIGFROMSTACK`, BIP 348;
  * `ccv`: `OP_CHECKCONTRACTVERIFY`, BIP 443.
-/

namespace BtcLean.Script.Ext

/-- One of the four proposed opcodes the extended interpreter can enable. -/
inductive ExtOp where
  /-- `OP_CAT` (BIP 347). -/
  | cat
  /-- `OP_TX` (draft BIP, two selectors). -/
  | tx
  /-- `OP_CHECKSIGFROMSTACK` (BIP 348). -/
  | csfs
  /-- `OP_CHECKCONTRACTVERIFY` (BIP 443). -/
  | ccv
  deriving DecidableEq, Repr

end BtcLean.Script.Ext
