import BtcLean.Script.Spend.SpendError
import BtcLean.Script.Spend.SpendContext
import BtcLean.Script.Spend.Checker
import BtcLean.Script.Spend.WitnessProgram
import BtcLean.Script.Spend.VerifyScript
import BtcLean.Script.Spend.ScriptCheck
import BtcLean.Script.Spend.Queries
import BtcLean.Script.Spend.SpendChecker
import BtcLean.Script.Spend.SpendQuery
import BtcLean.Script.Spend.VerifyScriptBy
import BtcLean.Script.Spend.SpendQueries
import BtcLean.Script.Spend.Properties
import BtcLean.Script.Spend.Reconcile
import BtcLean.Script.Spend.PolicyWitnessProgram
import BtcLean.Script.Spend.PolicyVerifyScript
import BtcLean.Script.Spend.PolicyScriptCheck
import BtcLean.Script.Spend.PolicyOff
import BtcLean.Script.Spend.SoftFork
import BtcLean.Script.Spend.Block

/-!
  # Spend verification

  The per-input Bitcoin Script verdict, composed from the interpreter
  (`Script.Interpreter`), the signature hashes (`Script.Sighash`), the
  Taproot commitments (`Script.Taproot`) and secp256k1 (`Crypto.Secp256k1`),
  following Bitcoin Core v28.0 `src/script/interpreter.cpp`. `verifyScript`
  and `scriptCheck` take the consensus flags; `verifyScriptWith` and
  `scriptCheckWith` also take the policy flags and equal them when every
  policy flag is off. One concern per module:

  * `SpendError` — why a spend failed, named after Core's codes;
  * `SpendContext` — the transaction, input index and spent outputs;
  * `Checker` — `GenericTransactionSignatureChecker`: ECDSA, Schnorr,
    `CheckLockTime`, `CheckSequence`;
  * `WitnessProgram` — `ExecuteWitnessScript` and `VerifyWitnessProgram`
    (P2WPKH, P2WSH, Taproot key and script paths, upgrade paths);
  * `VerifyScript` — `VerifyScript`: legacy, P2SH, native and P2SH-wrapped
    witness programs;
  * `ScriptCheck` — `scriptCheck`, the consensus layer's `ScriptCheck`;
  * `Queries` — the legacy rule and a witness script depend on their
    checker only through the queries they ask;
  * `SpendChecker`, `SpendQuery` — the four checks a spend asks of its
    transaction as one value, and one call of them;
  * `VerifyScriptBy` — the spend rule over any `SpendChecker`, equal to
    `verifyScript` and `scriptCheck` at the transaction's own checks;
  * `SpendQueries` — the whole spend depends on those checks only through
    the queries it asks;
  * `Properties` — the flags-off rule, version 0 lengths, upgradable
    versions, the Taproot key path and `OP_SUCCESSx` leaves;
  * `Reconcile` — the duplicate `FindAndDelete` and BIP66 definitions are
    equal;
  * `PolicyWitnessProgram`, `PolicyVerifyScript`, `PolicyScriptCheck` — the
    spend verdict under every flag (`verifyScriptWith`, `scriptCheckWith`);
  * `PolicyOff` — with every policy flag off they are the consensus rule;
  * `SoftFork` — every flag only adds failures, given Core's flag
    assertions;
  * `Block` — `scriptCheck` under the block's flags as the judgment of the
    block script rule in `Consensus/BlockScripts.lean`.

  Checked claims are listed in the submodules.
-/
