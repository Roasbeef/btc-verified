import BtcLean.Script.Interpreter.Flags
import BtcLean.Script.Interpreter.SigVersion
import BtcLean.Script.Interpreter.ScriptError
import BtcLean.Script.Interpreter.SignatureChecker
import BtcLean.Script.Interpreter.Opcode
import BtcLean.Script.Interpreter.SignatureEncoding
import BtcLean.Script.Interpreter.FindAndDelete
import BtcLean.Script.Interpreter.Context
import BtcLean.Script.Interpreter.ExecState
import BtcLean.Script.Interpreter.Operations
import BtcLean.Script.Interpreter.Signature
import BtcLean.Script.Interpreter.Step
import BtcLean.Script.Interpreter.Eval
import BtcLean.Script.Interpreter.Properties
import BtcLean.Script.Interpreter.Skip
import BtcLean.Script.Interpreter.ElementSize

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
