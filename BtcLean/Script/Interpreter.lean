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
import BtcLean.Script.Interpreter.Query
import BtcLean.Script.Interpreter.Queries
import BtcLean.Script.Interpreter.Skip
import BtcLean.Script.Interpreter.ElementSize
import BtcLean.Script.Interpreter.VerifyFlag
import BtcLean.Script.Interpreter.PolicyFlags
import BtcLean.Script.Interpreter.VerifyFlags
import BtcLean.Script.Interpreter.PolicyEncoding
import BtcLean.Script.Interpreter.PolicyOperations
import BtcLean.Script.Interpreter.PolicySignature
import BtcLean.Script.Interpreter.PolicyStep
import BtcLean.Script.Interpreter.PolicyEval
import BtcLean.Script.Interpreter.PolicyOff
import BtcLean.Script.Interpreter.SoftFork

/-!
  # The Script interpreter core

  An executable functional specification of Bitcoin Core's `EvalScript`
  (`src/script/interpreter.cpp`, v28.0): evaluating one script on a stack
  under the script verification flags, a signature version, and a signature
  checker that supplies every transaction-dependent answer. `eval` takes the
  consensus flags only; `evalWith` also takes the policy flags and is `eval`
  when they are all off. Spend modes (legacy,
  P2SH, witness v0, tapscript) and signature hashing are separate layers that
  call `eval`.

  One type per module:

  * `Flags` — the consensus verification flags;
  * `PolicyFlags`, `VerifyFlag`, `VerifyFlags` — the policy flags, each of
    Core's 21 flags by name and bit, and the whole flag word;
  * `SigVersion` — base, witness v0, tapscript;
  * `ScriptError` — why an execution failed, named after Core's codes;
  * `SignatureChecker` — ECDSA, Schnorr, lock-time and sequence queries;
  * `Query` — one call to the checker, and the checker's answer to it;
  * `Opcode` — the meaning of each opcode byte;
  * `Context` / `ExecState` — what stays fixed and what changes during a run;
  * `SignatureEncoding`, `FindAndDelete` — BIP66 strict DER and legacy
    signature removal from the script code;
  * `Operations`, `Signature`, `Step` — the opcode semantics and one loop
    iteration;
  * `Eval` — `eval`, the total evaluation function;
  * `Properties`, `Skip`, `ElementSize` — the empty script, the size
    limits, opcode laws, skipped branches, and the 1,000-element / 520-byte
    invariant;
  * `Queries` — the checker queries a run asks, and that agreement on them
    is all evaluation depends on;
  * `PolicyEncoding`, `PolicyOperations`, `PolicySignature`, `PolicyStep`,
    `PolicyEval` — the same interpreter with every policy rule (`evalWith`);
  * `PolicyOff` — with every policy flag off, `evalWith` is `eval`;
  * `SoftFork` — every flag the interpreter reads only adds failures.

  Checked claims are listed in the submodules.
-/
