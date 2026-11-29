import BtcVerified.Script.Interpreter.Flags
import BtcVerified.Script.Interpreter.SigVersion
import BtcVerified.Script.Interpreter.ScriptError
import BtcVerified.Script.Interpreter.SignatureChecker
import BtcVerified.Script.Interpreter.Opcode
import BtcVerified.Script.Interpreter.SignatureEncoding
import BtcVerified.Script.Interpreter.FindAndDelete
import BtcVerified.Script.Interpreter.Context
import BtcVerified.Script.Interpreter.ExecState
import BtcVerified.Script.Interpreter.Operations
import BtcVerified.Script.Interpreter.Signature
import BtcVerified.Script.Interpreter.Step
import BtcVerified.Script.Interpreter.Eval
import BtcVerified.Script.Interpreter.Properties
import BtcVerified.Script.Interpreter.Skip
import BtcVerified.Script.Interpreter.ElementSize

/-!
  # The Script interpreter core

  An executable functional specification of Bitcoin Core's `EvalScript`
  (`src/script/interpreter.cpp`, v28.0): evaluating one script on a stack
  under the consensus flags, a signature version, and a signature checker
  that supplies every transaction-dependent answer. Spend modes (legacy,
  P2SH, witness v0, tapscript) and signature hashing are separate layers that
  call `eval`.

  One type per module:

  * `Flags` — the consensus verification flags (policy flags are off);
  * `SigVersion` — base, witness v0, tapscript;
  * `ScriptError` — why an execution failed, named after Core's codes;
  * `SignatureChecker` — ECDSA, Schnorr, lock-time and sequence queries;
  * `Opcode` — the meaning of each opcode byte;
  * `Context` / `ExecState` — what stays fixed and what changes during a run;
  * `SignatureEncoding`, `FindAndDelete` — BIP66 strict DER and legacy
    signature removal from the script code;
  * `Operations`, `Signature`, `Step` — the opcode semantics and one loop
    iteration;
  * `Eval` — `eval`, the total evaluation function;
  * `Properties`, `Skip`, `ElementSize` — the empty script, the size
    limits, checker determinism, opcode laws, skipped branches, and the
    1,000-element / 520-byte invariant.

  Checked claims are listed in the submodules.
-/
