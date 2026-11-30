# The per-opcode execution layer: dispatch, `executeOpcode` and `Step`

This directory composes the opcode-handler theorems of `Engine/` into the
fork's per-opcode execution (`opcode_dispatch.go` and `engine.go` at fork
commit `520cb47`). `dispatchOpcode` is the 256-way switch from an opcode byte
to its handler; `executeOpcode` applies the checks every opcode is subject to
and then dispatches. Both are proved against the Lean rule: `dispatchOpcode`
against `runOpcode` (what the rule's `dispatch` does once the generic checks
pass), `executeOpcode` against the rule's `dispatch` of the token.

| Module | Content |
| --- | --- |
| `HandlerOf.lean` | `handlerOf n`: the handler the switch calls for the byte `n`. |
| `DispatchBytes/Range0.lean` … `Range7.lean` | The switch on 32 bytes each: it calls `handlerOf n`. |
| `Dispatch.lean` | `wpDispatchOpcode`: the switch calls `handlerOf v.toNat`, for every byte. |
| `Refines.lean` | `ByteRefines`, `DispatchRefines`; reading the three handler-theorem shapes at one byte; `refines_dispatchOpcode`. |
| `Table.lean` | `HandlerTable` (one field per `case`, per script mode for the signature opcodes), `DispatchCover`, `refines_dispatchOpcode_table`. |
| `TableProved.lean` | `handlerTable_of_proved`: the table from the proved handler theorems. |
| `OpcodeClass.lean` | `isOpcodeDisabled`, `isOpcodeAlwaysIllegal`, `isOpcodeConditional`. |
| `CheckOrder.lean` | The rule's `dispatch` on the bytes of each Go branch of `executeOpcode`. |
| `ExecCover.lean`, `ExecPre.lean` | The cover and the state preconditions of `executeOpcode`. |
| `Execute.lean` | `refines_executeOpcode`. |
| `ExecuteTable.lean` | `refines_executeOpcode_table`: `executeOpcode` from the table. |
| `StepRep.lean` | `StepRep`: the tokenizer and extras facts `Step` uses, as hypotheses. |
| `Step.lean` | `refines_step`: `Step` on a token that is not the last of its script. |
| `Audit.lean` | Axiom audit. |

Build with `lake build Txscript.Engine.Loop.Audit`. The eight
`DispatchBytes` modules each take a few minutes (each byte runs the
translated switch to its case) and build in parallel.

Checked claims:

* `wpDispatchOpcode_range0` … `wpDispatchOpcode_range7`, `wpDispatchOpcode`:
  for every opcode byte `v`, any triple of the call `handlerOf v.toNat (op,
  data, vm)` from a precondition holding the opcode struct is a triple of
  `vm.dispatchOpcode(op, data)`.
* `byteRefines_of_handlerRefines`, `byteRefines_of_handlerRefinesOn`,
  `byteRefines_of_sigHandlerRefines`, `ByteRefines.or`, `ByteRefines.mono`,
  `refines_dispatchOpcode`: a handler theorem refines each byte it handles
  under its cover (and data or state precondition); a refinement of the
  selected handler is one of the dispatch.
* `HandlerTable.byteRefines`, `refines_dispatchOpcode_table`: from the
  table, `dispatchOpcode` refines every byte `v` under `DispatchCover v.toNat`:
  it returns nil exactly when the Lean `runOpcode` succeeds on
  `Opcode.ofByte v`, and the engine then represents the new state.
* `handlerTable_of_proved`: every field of the table follows from the proved
  handler theorems and their hypotheses, except four, which are taken as
  hypotheses: `OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY` in witness v0
  scripts and with a taproot context.
* `wpIsOpcodeDisabled` (the result is the rule's `isDisabled`, by a
  kernel-checked table on all 256 bytes), `wpIsOpcodeAlwaysIllegal`,
  `wpIsOpcodeConditional`.
* `dispatch_of_disabled`, `dispatch_of_verIf`, `dispatch_of_enabled`,
  `countOpcode_of_counted`, `countOpcode_of_uncounted`,
  `runOpcode_of_skipped`, `isConditional_eq_goConditional`: the rule's
  `dispatch` on the bytes of each branch of `executeOpcode`.
* `refines_executeOpcode`, `refines_executeOpcode_table`: given a dispatch
  refinement at the byte (from the table), `vm.executeOpcode(op, data)`
  returns nil exactly when the rule's `dispatch` of the token succeeds, and
  the engine then represents the new state, opcode count included; on a Lean
  failure it returns a non-nil error. This is the verdict-level agreement of
  the fork's order of the generic checks (disabled, `OP_VERIF`/`OP_VERNOTIF`,
  opcode count or push size, CONST_SCRIPTCODE, skipped branch, MINIMALDATA)
  with the rule's (push size, opcode count, disabled).

* `refines_step`: `vm.Step()` on a token after which the tokenizer is not
  done returns `(false, nil)` exactly when the Lean `step` (dispatch, then the
  1,000-item stack check and the opcode position increment) succeeds on that
  token, the engine then representing the new state with the tokenizer
  advanced; otherwise a non-nil error. With `run_cons_of_read` this is one
  iteration of the rule's `Interpreter.run`.

The covers, as stated:

* `DispatchCover n` is the cover of the handler of `n`: MINIMALDATA off for
  the numeric handlers and `OP_PICK`/`OP_ROLL`, the discourage-NOPs bit clear
  for the NOPs, `IfModeAgrees` for `OP_IF`/`OP_NOTIF`, the lock-time covers,
  empty data for `OP_0`, and for the signature opcodes the disjunction over
  script modes of that mode's cover and state precondition (`LegacySigCover`
  with `CodeSepInScript` or `MultiSigPre`, `WitnessV0SigCover` with
  `WitnessV0SigPre` or `MultiSigPre`, `TapSigCover` or `CheckSigAddCover`
  with `TapBudgetFits`; a taproot context for the multisig handlers; no
  taproot context for `OP_CHECKSIGADD`).
* `ExecCover`: MINIMALDATA and CONST_SCRIPTCODE off.
* `ExecPre`: the tokenizer position and size bounds of `HandlerPre`, an opcode
  count below `2 ^ 62`, and `CountedNoData` (an opcode above `OP_16` carries
  no data, as the tokenizer produces it).
* `handlerTable_of_proved` takes the hypotheses of the handler theorems it
  uses: `BytesEqualContract`, `ScriptCryptoContracts`, the
  `LockTimeThreshold` value, `LockTimeRep`, `HashEqualsSemantics`, `SigDeps`,
  `TapSigDeps`, `SighashContracts`, `SigRep`, `HashCacheRep`, `TapSigRep`.

* `refines_step` takes `StepRep` (the tokenizer's `Next`, `Done`, `Data` and
  `op` field over its abstract state, `Next` keeping the script, the extras'
  `opcodeIdx`, and `checkValidPC` returning nil under the invariant
  `ValidPC`), that `Next()` reads a token and `Done()` is false after it, the
  assumptions of `refines_executeOpcode`, and that a successful `dispatch`
  leaves fewer than `2 ^ 30` stack items.

Not yet covered here: the end-of-script branch of `Step` (balanced
conditionals, the alt stack and counter resets, the P2SH and witness-program
transitions, the move to the next script), an instance of `StepRep` from the
tokenizer proofs and `NewEngine`, and the loop of `execute` with the final
`CheckErrorCondition`.

Why it matters: these theorems turn the per-handler refinements into a
refinement of one opcode step of the fork's engine, with the generic checks
in the fork's order shown to give the rule's verdict; the script loop, and
with it the agreement of script validation used by the fork-choice stack,
is built on this step.
