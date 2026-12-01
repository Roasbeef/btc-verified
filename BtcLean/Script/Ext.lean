import BtcLean.Script.Ext.ExtOp
import BtcLean.Script.Ext.ExtOpcodes
import BtcLean.Script.Ext.CcvMode
import BtcLean.Script.Ext.CcvEvent
import BtcLean.Script.Ext.TxView
import BtcLean.Script.Ext.XState
import BtcLean.Script.Ext.ExtError
import BtcLean.Script.Ext.Key
import BtcLean.Script.Ext.Operations
import BtcLean.Script.Ext.Step
import BtcLean.Script.Ext.Scan
import BtcLean.Script.Ext.Spend
import BtcLean.Script.Ext.TxCheck
import BtcLean.Script.Ext.CcvLedger
import BtcLean.Script.Ext.Sequential
import BtcLean.Script.Ext.Properties
import BtcLean.Script.Ext.Run
import BtcLean.Script.Ext.Collision

/-!
  # An extended tapscript interpreter for proposed opcodes

  **These opcodes are proposals, not consensus.** Bitcoin's tapscript rule
  treats their bytes as `OP_SUCCESSx`, and `BtcLean`'s consensus rule
  (`Script.Spend`, `Consensus`) is unchanged by this directory. The
  extension is a separate rule set, in namespace `BtcLean.Script.Ext`,
  modelling `OP_CAT` (BIP 347), two selectors of `OP_TX` (draft),
  `OP_CHECKSIGFROMSTACK` (BIP 348) and `OP_CHECKCONTRACTVERIFY` (BIP 443),
  as layertree's CCV0 tier uses them. One concern per module:

  * `ExtOp`, `ExtOpcodes` — the opcodes and the table of their bytes;
  * `CcvMode`, `CcvEvent` — `OP_CHECKCONTRACTVERIFY`'s modes and the log
    entry each successful check leaves;
  * `TxView`, `XState`, `ExtError` — what the opcodes read, the extended
    state, the extended errors;
  * `Key` — BIP 443's data tweak composed with BIP341's taptweak, and
    `ccvSpk`;
  * `Operations` — the four opcodes;
  * `Step`, `Scan` — the extended loop and the extended `OP_SUCCESSx`
    pre-scan;
  * `Spend` — `xExecuteWitnessScript`, `xVerifyTaproot`,
    `xVerifyWitnessProgram`, `xVerifyScript`;
  * `TxCheck`, `CcvLedger`, `Sequential` — the transaction-level amount rule
    `ccvTxOk`, BIP 443's sequential pseudocode, and their equivalence;
  * `Properties` — conservative extension and delegation to the consensus
    interpreter, and LeanScript's step lemmas;
  * `Run` — Hoare-style run lemmas for each proposed opcode;
  * `Collision` — binding of `ccvSpk` as collision extraction.

  See `README.md` in this directory.
-/
