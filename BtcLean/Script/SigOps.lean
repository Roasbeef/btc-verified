import BtcLean.Script.SigOps.Count
import BtcLean.Script.SigOps.PayToScriptHash
import BtcLean.Script.SigOps.Witness
import BtcLean.Script.SigOps.Transaction
import BtcLean.Script.SigOps.Templates
import BtcLean.Script.SigOps.Block

/-!
  # Signature-operation counting

  The static count of signature operations Bitcoin Core v28.0 bounds per
  block (`MAX_BLOCK_SIGOPS_COST`), transcribed from `src/script/script.cpp`,
  `src/script/interpreter.cpp` and `src/consensus/tx_verify.cpp`. Nothing is
  executed: the counts read opcodes with the interpreter's `Token.read`. One
  concern per module:

  * `Count` — `GetSigOpCount(fAccurate)`, its agreement with the tokenizer
    and its bounds;
  * `PayToScriptHash` — `GetSigOpCount(scriptSig)`, the redeem-script count;
  * `Witness` — `WitnessSigOps` and `CountWitnessSigOps`;
  * `Transaction` — `GetLegacySigOpCount`, `GetP2SHSigOpCount` and
    `GetTransactionSigOpCost`;
  * `Templates` — the counts of P2PKH and bare multisig;
  * `Block` — Core's measures as the parameters of the block rules in
    `Consensus/BlockSigOps.lean`.

  Checked claims are listed in the submodules.
-/
