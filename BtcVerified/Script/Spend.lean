import BtcVerified.Script.Spend.SpendError
import BtcVerified.Script.Spend.SpendContext
import BtcVerified.Script.Spend.Checker
import BtcVerified.Script.Spend.WitnessProgram
import BtcVerified.Script.Spend.VerifyScript
import BtcVerified.Script.Spend.ScriptCheck
import BtcVerified.Script.Spend.Properties
import BtcVerified.Script.Spend.Reconcile

/-!
  # Spend verification

  The per-input Bitcoin Script verdict, composed from the interpreter
  (`Script.Interpreter`), the signature hashes (`Script.Sighash`), the
  Taproot commitments (`Script.Taproot`) and secp256k1 (`Crypto.Secp256k1`),
  following Bitcoin Core v28.0 `src/script/interpreter.cpp` with every policy
  flag off. One concern per module:

  * `SpendError` — why a spend failed, named after Core's codes;
  * `SpendContext` — the transaction, input index and spent outputs;
  * `Checker` — `GenericTransactionSignatureChecker`: ECDSA, Schnorr,
    `CheckLockTime`, `CheckSequence`;
  * `WitnessProgram` — `ExecuteWitnessScript` and `VerifyWitnessProgram`
    (P2WPKH, P2WSH, Taproot key and script paths, upgrade paths);
  * `VerifyScript` — `VerifyScript`: legacy, P2SH, native and P2SH-wrapped
    witness programs;
  * `ScriptCheck` — `scriptCheck`, the consensus layer's `ScriptCheck`;
  * `Properties` — the flags-off rule, version 0 lengths, upgradable
    versions, the Taproot key path and `OP_SUCCESSx` leaves;
  * `Reconcile` — the duplicate `FindAndDelete` and BIP66 definitions are
    equal.

  Checked claims are listed in the submodules.
-/
