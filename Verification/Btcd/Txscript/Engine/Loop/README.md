# The per-opcode execution layer: dispatch, `executeOpcode` and `Step`

This directory composes the opcode-handler theorems of `Engine/` into the
fork's per-opcode execution (`opcode_dispatch.go` and `engine.go` at fork
commit `47c2e87`). `dispatchOpcode` is the 256-way switch from an opcode byte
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
| `StepRepProved.lean` | `stepRep`: `StepRep` from the tokenizer triples and the concrete extras; `wpCheckValidPC`. |
| `RuleBounds.lean` | `StepBound`, `dispatch_bound`: what one rule step may change of the stack size, operation count, code separator and budget. |
| `StepInv.lean` | `StepInv`: the rule-state invariant, initial and preserved by `step` and `run`. |
| `StepOfInv.lean` | `refines_step_inv`, `refines_step_concrete`: `Step` under `StepInv`, abstract and concrete. |
| `CodeReach.lean` | `Reaches`, `CodeInv`: whole-token suffixes of the script and the script code; signature removal keeps tokenization. |
| `SigCodePre.lean` | The script-code preconditions of the legacy and witness v0 signature handlers from `StepInv` and `CodeInv`. |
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
  handler theorems and their hypotheses.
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

* `stepRep le16 le32 sc` (`StepRepProved.lean`): the tokenizer worker's
  `ownTokenizer` and the concrete extras `extrasRep sc` form a `StepRep`,
  given the two `LittleEndian` width specs `wpNext` takes; its `ValidPC` is
  `True` (`wpCheckValidPC`: the signature view records an element of
  `scripts` at `scriptIdx`, so `checkValidPC()` returns nil).
  `TokenizerState.next_script`, `TokenizerState.next_last`,
  `ownTokenizer_openOp`, `ownExtras_openOpcodeIdx` are its fields.
* `dispatch_bound` (`RuleBounds.lean`, with one lemma per operation): every
  successful rule `dispatch` adds at most three stack elements, keeps an
  operation count of at most 201 at most 201, keeps the code separator or
  sets it to the token's end, and keeps the validation weight or leaves it
  non-negative. `read_countedNoData`: `Token.read` of an opcode above
  `OP_16` gives no data.
* `StepInv.initial`, `StepInv.step`, `StepInv.run` (`StepInv.lean`): the
  invariant (operation count at most 201, at most `2 ^ 30 - 4` stack
  elements, which admits a witness script starting on more than 1,000
  witness items, the
  code separator within the script, budget at least `-2 ^ 31 + 50`) holds
  initially and along every successful run; `StepInv.small`,
  `StepInv.opCount_lt`, `StepInv.dispatch_small`, `StepInv.countOpcode`
  give the `2 ^ 30` and `2 ^ 62` bounds before and after `dispatch` and
  counting.
* `refines_step_inv` (`StepOfInv.lean`): `refines_step` with
  `ExecPre.small`, `ExecPre.opCountSmall` and the post-dispatch stack bound
  replaced by `StepInv`; `refines_step_concrete`: for `stepRep`, also without
  the `checkValidPC` and `CountedNoData` hypotheses (`countedNoData_next`)
  and with the offset bound from a script shorter than `2 ^ 31` bytes
  (`offset_next_le`). `codeSepInScript_of_count`, `multiSigPre_of_count`,
  `tapBudgetFits_of_count`: the signature covers' `CodeSepInScript`,
  `MultiSigPre` and `TapBudgetFits` after counting, from `StepInv`.
* `CodeInv.initial`, `CodeInv.step` (`CodeReach.lean`): the remaining bytes
  and the script code are whole-token suffixes of the script, and the
  remaining bytes of the script code, at the start and after every
  successful rule step. `tokenize_of_reaches`, `tokenize_findAndDelete`,
  `pushEncoding_token`: such suffixes of a tokenizing script tokenize, and
  deleting a signature push of at most `0xffff` bytes keeps them tokenizing;
  `tokenize_foldl_findAndDelete`: so does deleting several, one after the
  other, without lengthening the code (`OP_CHECKMULTISIG`).
  `not_p2wpkhShape_of_reaches`: from the P2WPKH program shape only `OP_0`
  and `OP_DATA_20` are reached.
* `legacyCodeFits_of`,
  `legacyCodeFits_of_count`, `witnessV0SigPre_of_count`,
  `multiSigWitnessV0Pre_of_count` (`SigCodePre.lean`): `LegacyCodeFits`,
  `WitnessV0SigPre` and `MultiSigWitnessV0Pre` from
  `StepInv`, `CodeInv` for the executing signature opcode, the rule's
  520-byte element bound, and a running script that tokenizes to its end
  and is shorter than `2 ^ 31` bytes.
* `stateFits_of_facts` (`ExecLoopState.lean`): the initial state of a stage
  whose context has signature version `base` satisfies the rule's
  element-size invariant `StateFits` (at most 1,000 elements of at most 520
  bytes; the scriptPubKey and redeem script start on the scriptSig's final
  stack, `run_fits`). The loop facts carry it from there
  (`LoopFacts.fits`, preserved by `step_fits`), and the legacy signature
  handlers read it through `LegacyCodeFits`.

The covers, as stated:

* `DispatchCover n` is the cover of the handler of `n`: MINIMALDATA off for
  the numeric handlers and `OP_PICK`/`OP_ROLL`, the discourage-NOPs bit clear
  for the NOPs, `IfModeAgrees` for `OP_IF`/`OP_NOTIF`, the lock-time covers,
  empty data for `OP_0`, and for the signature opcodes the disjunction over
  script modes of that mode's cover and state precondition (`LegacySigCover`
  with `LegacySigPre` or `MultiSigLegacyPre`, `WitnessV0SigCover` with
  `WitnessV0SigPre` or `MultiSigWitnessV0Pre`, `TapSigCover` or `CheckSigAddCover`
  with `TapBudgetFits`; a taproot context for the multisig handlers; no
  taproot context for `OP_CHECKSIGADD`).
* `ExecCover`: MINIMALDATA and CONST_SCRIPTCODE off.
* `ExecPre`: the tokenizer position and size bounds of `HandlerPre`, an opcode
  count below `2 ^ 62`, and `CountedNoData` (an opcode above `OP_16` carries
  no data, as the tokenizer produces it).
* `handlerTable_of_proved` takes the hypotheses of the handler theorems it
  uses: `BytesEqualContract`, `ScriptCryptoContracts`, `LockTimeRep`,
  `SigDeps`, `TapSigDeps`, `SighashContracts`, `SigRep`, `HashCacheRep`,
  `TapSigRep`.

* `refines_step` takes `StepRep` (the tokenizer's `Next`, `Done`, `Data` and,
  after a `Next()` that read a token, `op` field over its abstract state,
  `Next` keeping the script, the extras' `opcodeIdx`, and `checkValidPC`
  returning nil under the invariant `ValidPC`), that `Next()` reads a token
  and `Done()` is false after it, the assumptions of `refines_executeOpcode`,
  and that a successful `dispatch` leaves fewer than `2 ^ 30` stack items.
  `refines_step_concrete` takes, of these, the dispatch refinement and its
  precondition after counting, `ExecCover`, `StepInv`, the tokenizer's
  position agreeing with the Lean opcode position and below `2 ^ 31`, a
  script shorter than `2 ^ 31` bytes, `Next()` reading a token and `Done()`
  false after it, and the two `LittleEndian` width specs.

`refines_step` covers a token that is not the last of its script. The end of
a script, the loop of `execute` and `Execute` are in the next two sections;
the link of `StepInv` and `CodeInv` to the tokenizer's position across
iterations is carried by the loop state (`LoopFacts`).

Why it matters: these theorems turn the per-handler refinements into a
refinement of one opcode step of the fork's engine, with the generic checks
in the fork's order shown to give the rule's verdict; the script loop, and
with it the agreement of script validation used by the fork-choice stack,
is built on this step.

## MINIMALDATA free: accept-only dispatch and `executeOpcode`

`ExecCover` asks for MINIMALDATA and CONST_SCRIPTCODE off. With MINIMALDATA
on, btcd's `executeOpcode` checks an executed push with `checkMinimalDataPush`
before dispatching; the rule has no such check, so the statements here are
accept-only (`HandlerPostStrict`, `Engine/HandlerMinimal.lean`): a nil error
comes with the rule's result, and a rule failure with a non-nil error.

| Module | Content |
| --- | --- |
| `PushCheckMinimal.lean` | `minimalPush` and `wpCheckMinimalDataPush`. |
| `RefinesMinimal.lean` | `ByteRefinesStrict`, `DispatchRefinesStrict`, `refines_dispatchOpcode_strict`. |
| `TableMinimal.lean` | `HandlerTableMinimal`, `DispatchCoverMinimal`, `refines_dispatchOpcode_tableMinimal`. |
| `TableProvedMinimal.lean` | `handlerTableMinimal_of_proved`. |
| `ExecuteMinimal.lean` | `refines_executeOpcode_minimal`. |
| `ExecuteTableMinimal.lean` | `refines_executeOpcode_tableMinimal`. |
| `MinimalAudit.lean` | Axiom audit. |

Checked claims:

* `wpCheckMinimalDataPush`: `checkMinimalDataPush` returns the nil error
  exactly when `minimalPush` holds of the opcode byte and the data (the
  shape of Core's `CheckMinimalPush`: empty data with `OP_0`, one byte
  `1` to `16` with `OP_1` to `OP_16`, `0x81` with `OP_1NEGATE`, up to 75
  bytes with a direct push, then `OP_PUSHDATA1` up to 255 and
  `OP_PUSHDATA2` up to 65535 bytes).
* `ByteRefines.strict`, `DispatchRefines.strict`,
  `byteRefinesStrict_of_handlerRefinesStrict`,
  `byteRefinesStrict_of_sigHandlerRefinesStrict`, `ByteRefinesStrict.or`,
  `ByteRefinesStrict.mono`, `refines_dispatchOpcode_strict`: the exact
  statements give the accept-only ones, and an accept-only handler theorem is
  an accept-only dispatch theorem at each byte it handles.
* `HandlerTableMinimal.byteRefinesStrict`,
  `refines_dispatchOpcode_tableMinimal`: from `HandlerTable` and
  `HandlerTableMinimal`, `dispatchOpcode` is accept-only at every byte under
  `DispatchCoverMinimal`, the cover of `DispatchCover` without the
  minimal-data and discourage-NOPs parts: no cover for the numeric handlers,
  `OP_PICK`/`OP_ROLL`, the NOPs and the lock-time handlers (`nop` is
  `refines_opcodeNop_strict`), and `PolicyOffMinimal` in place of
  `PolicyOff` for the `OP_CHECKSIG(VERIFY)`, multisig and `OP_CHECKSIGADD`
  handlers. No part of `DispatchCoverMinimal` asks for the MINIMALDATA or
  the DISCOURAGE_UPGRADABLE_NOPS bit to be clear.
* `handlerTableMinimal_of_proved`: `HandlerTableMinimal` follows from the
  `…_strict` and `…_minimal` handler theorems and their hypotheses.
* `refines_executeOpcode_minimal`: with only CONST_SCRIPTCODE off,
  `executeOpcode` returns nil only with the rule's `dispatch` result, and an
  error whenever the rule's `dispatch` fails, given an accept-only dispatch
  refinement.
* `refines_executeOpcode_tableMinimal`: the same from the two tables, under
  `ExecPre` and `DispatchCoverMinimal` of the opcode's byte.

The loop and the top-level statement with MINIMALDATA on are in the last
section.

Why it matters: these theorems are the per-opcode statement of the engine
with the MINIMALDATA bit set, in the accept-only form the rule can support.

## `Execute` and the top-level statement for spends without a witness program

| Module | Content |
| --- | --- |
| `ExecModel.lean` | `goVerify`: the script sequence in the engine's order, `goVerify_eq` (it gives the rule's verdict), `runScript`. |
| `ExecStage.lean` | The stages of a spend (`Stage`), `SpendParams`, the engine-order verdict and its continuations. |
| `ExecEngine.lean` | `ownScripts`, `ownEngineAt`: the engine between scripts. |
| `ExecLoopState.lean` | `LoopState`, `LoopFacts`, `StageRel`, `EndPost`: the invariant of `execute`'s loop. |
| `ExecBetween.lean` | `ownBetween`, `Between`, `reindex`, `nextFrame`: the engine between two scripts. |
| `ExecCheckError.lean` | `checkErrorB`, `wpCheckErrorCondition`. |
| `ExecEndRule.lean` | The pure facts of the end of a script without a witness program (`between_sig`, `between_pk_bip16`, `between_last`). |
| `ExecPos.lean`, `ExecRun.lean` | A rule step advances the opcode position by one; the rule's run along the tokenizer. |
| `ExecStepEnd.lean` | `refines_step_end`: `Step` on the last token of a script, for a spend without a witness program. |
| `ExecMid.lean` | `refines_step_mid`: `Step` inside a script, in the loop state. |
| `ExecLoop.lean` | `refines_step_loop`, `wpExecuteLoop`, `wpExecute`. |
| `ExecHyps.lean` | `ExecHyps`: the remaining assumptions in one structure, and the contract structures built from them. |
| `ExecTop.lean` | `newEngine_execute`, `newEngine_execute_scriptCheck`. |
| `ExecAudit.lean` | Axiom audit of the `Exec*` modules. |

Checked claims:

* `goVerify_eq`, `eval_eq_runScript`, `runScript_witnessProgram`,
  `runScript_p2sh_nil`: the engine's order of the scripts (scriptSig, then
  scriptPubKey, then under BIP16 the redeem script, then the final checks)
  gives the rule's `verifyScript` verdict on every spend that passes
  `NewEngine`'s checks.
* `verdict_eq_sig`, `verdict_eq_pk`, `cont_sig_ok`, `cont_pk_bip16`,
  `cont_redeem_ok`, `finishClean_initial`: the spend's engine-order verdict
  is the continuation of the first stage applied to the run of the first
  script, and the transitions between stages.
* `wpCheckErrorCondition`: `vm.CheckErrorCondition(final)` returns nil exactly
  when `checkErrorB` holds, leaving the mode, `scripts`, `mustSucceed` and a
  data stack no longer than before.
* `checkErrorB_legacy`, `between_sig`, `between_pk_bip16`, `between_last`:
  the pure facts of the three transitions at the end of a script without a
  witness program.
* `dispatch_opcodePosition`, `step_opcodePosition`, `run_of_next`,
  `remaining_of_done`: a successful rule step advances the opcode position by
  one, and a tokenizer that reads a token follows the rule's `run`.
* `refines_step_end`: `vm.Step()` on the last token of a script, for a spend
  whose engine recorded no witness program, returns a non-nil error with a
  false engine-order verdict, `(true, nil)` with the verdict being
  `CheckErrorCondition(true)`'s decision, or `(false, nil)` with the loop
  state of the next stage. It covers the open-conditional check, the alt
  stack drop, the BIP16 save, `CheckErrorCondition(false)`, the redeem
  script's parse check and `SetStack`, the skip of an empty script and
  `MakeScriptTokenizer` for the next one. It takes the `GetStack` contract,
  which the top-level theorems supply from `getStackContract_holds`.
* `wpExecute`: from the engine `NewEngine` returns, `Execute` returns `nil`
  exactly when the spend's verdict holds.
* `newEngine_execute`: for a spend whose engine records no witness program
  (legacy and P2SH), `NewEngine` either returns an error and `verifyScript`
  fails, or returns an engine on which `Execute` returns `nil` exactly when
  `verifyScript` accepts. It assumes `ExecHyps` (the signature and tapscript
  package facts, the cryptographic and sighash contracts), the caller facts of `wpNewEngine`, `PolicyOff`, and the
  witness bit only with the P2SH bit.
* `newEngine_execute_scriptCheck`: the same against `scriptCheck` for coins
  matching the inputs.

The triples are partial-correctness statements. Spends with a recorded
witness program are in the sections below.

Why it matters: for legacy and P2SH spends the fork's script check returns
`nil` exactly when the Lean rule accepts.

## The end of a script with a witness program (`ExecWitness*`)

| Module | Content |
| --- | --- |
| `ExecWitnessRule.lean`, `ExecWitnessBetween.lean` | The rule side of the end of a script with a witness program: the stack at the call, the outcomes' shapes and verdicts, `Between` after each transition. |
| `ExecWitnessCall.lean` | `wpWitnessCall`: `verifyWitnessProgram` over `ownMode`/`ownExtras`, with `callPost` by outcome. |
| `ExecWitnessJoin.lean` | `witness_join`: the call's outcome as an error, `ownBetweenW` with `Between`, or `ownDoneAt`. |
| `ExecWitnessStep.lean` | `refines_step_end_witness`. |
| `ExecWitnessAudit.lean` | Axiom audit. |

Checked claims:

* `refines_step_end_witness`: for a spend recording a witness program,
  `vm.Step()` on the last token of a script returns a non-nil error only when
  the engine-order verdict is false, `(true, nil)` with the verdict being
  `CheckErrorCondition(true)`'s decision, or `(false, nil)` with the loop state
  of the next stage. This covers the move from the scriptPubKey or redeem
  script into the witness script through `CheckErrorCondition(false)` (the
  true-top check of BIP 141, which pops the program and leaves the version
  push) and `verifyWitnessProgram` on that stack, and the end of the witness
  script.
* `wpWitnessCall`, `witness_join`: `verifyWitnessProgram` between two engine
  representations, by outcome.
* `between_witness_run`, `between_witness_end`, `between_sig_w`,
  `between_pk_bip16_w`, `verdict_of_outcome`, `verdict_call`: the pure
  transitions against `goVerify`.
* `outcome_ne_rejectStack`, `done_accept`, `done_keepBottom`: on the version
  push left by the true-top check, `verifyWitnessProgram` does not fail on
  the stack, and the final check after an `accept` or `keepBottom` passes.
* `wpCheckErrorCondition` (`ExecCheckError.lean`) also gives, without a
  taproot context and with a nil error, the stack without its top.

It assumes, besides the assumptions of `refines_step_end`, the callee
contracts of `verifyWitnessProgram`, `PolicyOff`, a witness with Go size
below `2 ^ 30 - 50`, the signed input's previous output
resolved, a built hash cache with some version 1 input under the key path's
inputs, and the witness script's index in the witness stage.

The readiness assumptions are now carried by the loop state (next section).
Since fork commit `713a2a4` the signature paths return `ErrMissingPrevOut`
where a previous output or the sighash cache they read is missing; the
triples without readiness are `wpOpcodeCheckSigWitnessV0_any`,
`wpOpcodeCheckMultiSigWitnessV0_any`, `wpOpcodeCheckSigTapscript_any`,
`wpOpcodeCheckSigAdd_any`, `wpOpcodeCheckSigAdd_minimal_any`
([`../Sig/Go/`](../Sig/Go/README.md)), `wpVerifyTaprootKeySpend_any` and
`wpVerifyWitnessProgram_any` ([`../Setup/`](../Setup/README.md)). The exact
loop keeps the readiness facts: without them a signature opcode may return
an error where the rule accepts, which the exact loop does not allow. The
accept-only loop (`Exec.Minimal`, last section) allows it and no longer
assumes readiness.

## Witness scripts in the loop, and the statement for every spend

| Module | Content |
| --- | --- |
| `ExecWitnessTame.lean` | `Tame`: the scripts run before a witness script reach only pushes, small numbers, `OP_HASH160` and `OP_EQUAL`. |
| `ExecNextRead.lean` | `read_of_next`: the token `next` reads as a `Token.read` of the remaining bytes. |
| `ExecWitnessMid.lean` | `dispatchCover_loop`: the dispatch precondition in the loop state of every spend. |
| `ExecWitnessLoop.lean` | `SpendKinds`; `refines_step_mid_any`, `refines_step_loop_any`, `wpExecuteLoop_any`, `wpExecute_any`. |
| `SizeFits.lean` | `TxFits`; the scriptSig and witness size bounds from the transaction's serialized size. |
| `ExecWitnessKinds.lean` | `SpendVersions`; `SpendVersions.kinds` builds `SpendKinds` from it and `TxFits`. |
| `ExecWitnessTop.lean` | `ready_of_frame`; `newEngine_execute_any`, `newEngine_execute_any_scriptCheck`. |

The loop facts now carry `CodeInv` (`LoopFacts.codeInv`), and the stage facts
the readiness of a witness program spend (`StageRel.ready`: a hash cache that
is not `nil` and the signed input's previous-output entry holding its spent
output), the witness script's index (`StageRel.widx`), the program version
under a taproot context (`StageRel.tapVersion`) and `Tame` of the scripts
before the witness script (`StageRel.tame`). `NewEngine` exports the cache it
builds (`NewEngineFrame.cacheBuilt`); `ExecHyps` gains the Taproot
verification contracts and the key path's parse checks (`getStack` and
`wire.VarIntSerializeSize` are proved from their bodies,
`Setup/WitnessProgramContractsProved.lean`). `loopFacts_initial`, `ownReady_of_started` and
`verdict_iff` are now corollaries of their `_any` forms.

Checked claims:

* `dispatchCover_loop`: after counting, `DispatchCover` holds in the loop
  state of every spend: before the witness script by `Tame` (`tame_head`); in
  a witness v0 script with `WitnessV0SigCover` and `WitnessV0SigPre` or
  `MultiSigWitnessV0Pre`; in a tapscript with `TapSigCover` or
  `CheckSigAddCover`, `TapBudgetFits` and `IfModeAgrees`.
* `refines_step_mid_any`, `refines_step_loop_any`, `wpExecuteLoop_any`,
  `wpExecute_any`: `Step`, `execute` and `Execute` for every spend, `Step` at
  the end of a script dispatching to `refines_step_end` or
  `refines_step_end_witness`.
* `kinds_of_coin`: for a scriptPubKey that is the coin's script and an
  outpoint that is not coinbase-shaped, the version 0 and version 1 parts of
  `SpendKinds`.
* `newEngine_execute_any`: for every spend (legacy, P2SH, native and nested
  P2WPKH and P2WSH, Taproot key and script path, witness versions without
  rules), `NewEngine` either returns an error and `verifyScript` fails, or
  returns an engine on which `Execute` returns `nil` exactly when
  `verifyScript` accepts; `newEngine_execute_any_scriptCheck`: the same
  against `scriptCheck`, with `SpendVersions` derived from the coin.
* `TxFits.scriptSig_lt`, `TxFits.witness_lt` (`SizeFits.lean`): a
  transaction whose serialization is at most `wire.MaxBlockPayload` bytes has
  every scriptSig shorter than `2 ^ 31` bytes and every witness's Go size plus
  50 below `2 ^ 30`; `SpendVersions.kinds` (`ExecWitnessKinds.lean`).

`newEngine_execute_any` assumes, besides the assumptions of
`newEngine_execute` without the restriction to no recorded program (the
globals `verifyWitnessProgram` reads, `Setup.ownWitnessGlobals`, follow from
`ExecHyps.globals` by `ExecHyps.witnessGlobals`): with a
recorded program a passed hash cache or every previous output resolving
through the fetcher, and the signed input's resolving, `SpendVersions` (some
input counting as version 0 for a version 0 program and as version 1 for an
unwrapped 32-byte version 1 program) and `TxFits` (the transaction's
serialization is at most `wire.MaxBlockPayload` bytes). `SpendVersions.kinds`
(`ExecWitnessKinds.lean`) builds the loop's `SpendKinds` from them: an input
index below `2 ^ 63` holds of every signed index, and `TxFits` gives a witness
Go size below `2 ^ 30 - 50` and a scriptSig shorter than `2 ^ 31` bytes
(`SizeFits.lean`). `ExecHyps` carries the cryptographic contracts, the parts
of the sighash and signature contracts that have no proof
(`SighashResidual` and the signature cache's method; `removeSignature` and
`calcSignatureHash` are proved, `ExecHyps.deps`), and the package state as the postcondition of the proved package
initialisation (`globals`, `Init/SpendPath.lean`); it builds the full
structures from them (`ExecHyps.sighash`, `deps`, `tapDeps`, `taproot`). The assumptions are listed in the
[proof guide](../../../README.md#the-go-source-statement).

Not proved: termination (the triples are partial-correctness statements;
[D20](../../../decisions.md#d20--state-termination-as-partial-correctness-with-a-loop-inventory)
lists the loops of the spend path with their variants) and the assumptions
above. `RunSteps.lean` bounds the rule's side: `runFuel_eq` and
`runWithFuel_eq` show that `run` and `runWith` call `step` at most once per
remaining byte, so a script of `k` bytes runs within `k` steps. With MINIMALDATA on, see the next section.

Why it matters: this is the fork's script check for one input agreeing with
the Lean rule for every kind of spend the fork-choice stack validates.

## The loop and the statement for every spend, MINIMALDATA free

What the rule says about MINIMALDATA: nothing. `Flags` (`BtcLean/Script/
Interpreter/Flags.lean`) carries only the consensus bits, and the rule reads
every number with `ScriptNum.read false` and has no minimal-push check. btcd
with the bit set rejects, besides the rule's failures, an executed push that
is not the minimal one (`checkMinimalDataPush`, Core's `CheckMinimalPush`)
and a number operand that is not minimally encoded (`MakeScriptNum(…, true,
…)`). So the statement with the bit set is accept-only: `Execute` returns
`nil` only when the rule accepts; a rejection by btcd says nothing about the
rule.

The modules below restate the loop of the sections above in the namespace
`Exec.Minimal`, over a loop state whose `StageRel` records each stack's
minimal-data flag as the MINIMALDATA bit and `PolicyOffMinimal` in place of
`PolicyOff`. The proofs are those of the `Exec*` modules; the changes are the
accept-only `executeOpcode` (`refines_executeOpcode_minimal`), one more
branch where it fails on a rule success (`Step` returns that error), the
dispatch precondition `DispatchCoverMinimal`, and the post `EndPostStrict`.
`NewEngine` (`Setup.wpNewEngine`) now assumes `PolicyOffMinimal`: with the
bit set it sets both stacks' minimal-data flags, which `NewEngineFrame`
records.

| Module | Content |
| --- | --- |
| `StepMinimal.lean` | `StepPostStrict`, `refines_step_strict`, `refines_step_inv_strict`, `refines_step_concrete_strict`. |
| `ExecLoopStateMinimal.lean` | `StageRel`, `LoopFacts`, `LoopState`, `EndPost`, `EndPostStrict` with the minimal-data fields free. |
| `ExecBetweenMinimal.lean`, `ExecEndRuleMinimal.lean` | `NextOK`, `Between`, `ownBetween`; `between_sig`, `between_last`, `between_pk_bip16`. |
| `ExecStepEndMinimal.lean` | `refines_step_end`. |
| `ExecMidMinimal.lean` | The loop-state lemmas, `dispatchCover_legacy` (to `DispatchCoverMinimal`). |
| `ExecWitnessBetweenMinimal.lean`, `ExecWitnessCallMinimal.lean`, `ExecWitnessJoinMinimal.lean` | The witness transitions; `wpWitnessCall` under `PolicyOffMinimal`; `witness_join`. |
| `ExecWitnessStepMinimal.lean`, `ExecWitnessMidMinimal.lean` | `refines_step_end_witness`; `dispatchCover_loop` (to `DispatchCoverMinimal`). |
| `ExecLoopMinimal.lean`, `ExecWitnessLoopMinimal.lean` | `ownReady`; `refines_step_mid_any`, `refines_step_loop_any`, `wpExecuteLoop_any`, `wpExecute_any`. |
| `ExecTopMinimal.lean`, `ExecWitnessTopMinimal.lean` | `loopFacts_initial_any`, `ownReady_of_started_any`, `verdict_iff_any`; `entries_of_frame`, `newEngine_execute_any`, `newEngine_execute_any_scriptCheck`. |
| `ExecWitnessTopMinimalIff.lean` | `newEngine_execute_any_minimal_iff`. |
| `ExecMinimalAudit.lean` | Axiom audit. |

Checked claims (names in `Exec.Minimal` unless stated):

* `refines_step_strict`, `refines_step_inv_strict`,
  `refines_step_concrete_strict` (namespace `TxscriptEngine`): `vm.Step()` on
  a token that is not the last of its script returns `(false, nil)` only
  when the rule's `step` succeeds, the engine then representing the new
  state, and an error whenever it fails, given an accept-only dispatch
  refinement and CONST_SCRIPTCODE off.
* `refines_step_end`, `refines_step_end_witness`: `Step` on the last token of
  a script returns a non-nil error, `(true, nil)` with the verdict being
  `CheckErrorCondition(true)`'s decision, or `(false, nil)` with the loop
  state of the next stage (`EndPostStrict`); `endPost_strict`: `EndPost`
  entails `EndPostStrict`.
* `dispatchCover_legacy`, `dispatchCover_loop`: in the loop state of every
  spend, after counting, `DispatchCoverMinimal` holds; no part of it needs
  the MINIMALDATA bit clear.
* `wpExecuteLoop_any`, `wpExecute_any`: `execute` and `Execute` return `nil`
  only when the spend's engine-order verdict is true.
* `newEngine_execute_any`: under `ExecHyps`, the caller facts,
  any value of the policy bits, the witness bit only with the P2SH bit and
  `SpendKinds`, with previous outputs that need not resolve,
  `NewEngine` returns an error only when `verifyScript` fails the spend, and
  otherwise `Execute` returns `nil` only when `verifyScript` accepts;
  `newEngine_execute_any_scriptCheck`: the same against `scriptCheck`.
* `newEngine_execute_any_minimal_iff`: both of the above, and, with the
  resolution assumption and the MINIMALDATA bit clear, also `Execute`
  returning `nil` whenever `verifyScript` accepts (from
  `newEngine_execute_any`).

Previous outputs that need not resolve. The `Exec.Minimal` loop does not
assume readiness: its `StageRel.ready` records only one previous-output
entry per spent output under a recorded program (`entries_of_frame`; the
entries of `NewEngine` are always of that length), the signature covers
`WitnessV0SigCoverMinimal`, `TapSigCoverMinimal` and
`CheckSigAddCoverMinimal` drop the resolution and cache fields, the
witness v0 and tapscript fields of `HandlerTableMinimal` are accept-only
(`SigHandlerRefinesStrict`) and come from the `_any` triples, and the
witness call is `wpVerifyWitnessProgram_any`. Two interface changes support
this: `SigRep.view_agree` (every resolved entry is its input's spent
output) and `TapSigRep.hashCache_own`, which now needs a hash cache that is
not `nil`; under a taproot context the extras hold a cache that is `nil` or
built for the spend (`Setup.ownTapHashCache`). The exact covers
`TapSigCover` and `CheckSigAddCover` gain the matching `hashCache` field,
which the exact loop gives from its readiness facts. For the tapscript
handlers, `checkSig_restrictTap` and `checkSigAdd_restrictTap`
(`../Sig/TapReadyMono.lean`): a success of the Go-order model whose sighash is
undefined where `TapReady` fails is a success, with the same state, of the
model with the full sighash.

* `entries_of_frame`: with a recorded program, `NewEngine` records one
  previous-output entry per spent output.
* `newEngine_execute_any`, `newEngine_execute_any_scriptCheck`: hold without
  the resolution of the previous outputs (`hres` of the exact theorem).
  The other caller facts stay: the agreement of resolved entries with the
  spent outputs (`FetcherAgrees`), a passed cache built for the spend and the
  input amount decide the sighash a signature is checked against, and
  `SpendKinds` and the size bounds are read by the midstates and the Go
  arithmetic.

Not proved: which spends btcd rejects with the bit set beyond the rule's
rejections (that needs a Lean model of MINIMALDATA); termination; the
assumptions of `newEngine_execute_any` other than the resolution.

Why it matters: the fork's script check with MINIMALDATA on never accepts a
spend the Lean rule rejects, for every kind of spend.

## Flag words beyond `PolicyOff`

The Lean rule's `Flags` has P2SH, DERSIG, NULLDUMMY, CHECKLOCKTIMEVERIFY,
CHECKSEQUENCEVERIFY, WITNESS and TAPROOT; it models every btcd policy bit as
off. Each policy bit only adds failures in btcd, so with a bit set the
natural statement is accept-only (btcd accepts only what the rule accepts).
The fork's `blockchain` package (`validate.go`, `checkConnectBlock`) builds
its script flags from P2SH (block time at or after the BIP16 activation
time), DERSIG, CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY, WITNESS with
STRICTMULTISIG (NULLDUMMY) when segwit is active, and TAPROOT: it sets no
policy bit.

| Flag | Where btcd reads it | Status | What is needed |
| --- | --- | --- | --- |
| MINIMALDATA | `executeOpcode` (pushes), `MakeScriptNum(…, true, …)` (stack numbers, lock times, multisig counts, `OP_CHECKSIGADD`) | Accept-only, every spend: `Exec.Minimal.newEngine_execute_any`, `…_minimal_iff` | The converse needs a Lean model of the bit. |
| CLEANSTACK | `CheckErrorCondition(true)`; `NewEngine` rejects it without P2SH and WITNESS | Accept-only, every spend: `Setup.wpNewEngine_policy` (`CleanStackRejects`), the `Exec.Minimal` loop states the verdict as the final check's decision for `cleanMode` of the mode (`checkErrorB_cleanMode`); free in `PolicyOffMinimal` | — |
| SIGPUSHONLY | `NewEngine` (`ErrNotPushOnly` for a scriptSig that is not push-only) | Accept-only, every spend: `Setup.wpNewEngine_policy` (an error means the rule fails or `SigPushOnlyRejects`), `Exec.Minimal.newEngine_execute_any` (free in `PolicyOffMinimal`) | — (only `NewEngine` reads it). |
| CONST_SCRIPTCODE | `executeOpcode` (`OP_CODESEPARATOR` outside segwit), `OP_CHECKSIG`/`OP_CHECKMULTISIG` (signature found in the script code; `OP_CHECKSIG` tests it before any other signature check, empty signatures included, since fork commit `9c971df`) | Accept-only, every spend: `refines_executeOpcode_minimal` returns `ErrCodeSeparator` with the bit set (no `hcs` hypothesis in the `…_strict` step theorems), `wpOpcodeCheckSigLegacy` and `wpOpcodeCheckMultiSigLegacy_minimal` follow the removal test, and the legacy handlers compare with the rule through `Sig.checkSig_agrees_any` / `checkMultiSig_agrees_any` (`Sig/PolicyClear.lean`); free in `PolicyOffMinimal` | — |
| DISCOURAGE_UPGRADABLE_NOPS | `OP_NOP1`, `OP_NOP4`…`OP_NOP10`; `OP_CHECKLOCKTIMEVERIFY`/`OP_CHECKSEQUENCEVERIFY` with their flags off | Accept-only, every spend: `refines_opcodeNop_strict`, the lock-time `…_strict` theorems with no cover, `HandlerTableMinimal.nop`; free in `PolicyOffMinimal` (`Exec.Minimal.newEngine_execute_any`) | — |
| STRICTENC, LOW_S, WITNESS_PUBKEYTYPE | `checkHashTypeEncoding`, `checkSignatureEncoding`, `checkPubKeyEncoding` (`Sig/Encoding.lean` transcribes them) | Accept-only, every spend: the legacy and witness v0 `OP_CHECKSIG` and `OP_CHECKMULTISIG` triples return each check's error (`Sig.parseBaseSigAndPubkey_error_cases`), and the handlers compare with the rule through `Sig.checkSig_agrees_any` / `checkMultiSig_agrees_any`, which clear the bits (`Sig/PolicyClear.lean`); free in `PolicyOffMinimal` | — |
| NULLFAIL | `OP_CHECKSIG(VERIFY)`, `OP_CHECKMULTISIG(VERIFY)` on a failed check with a non-empty signature | Accept-only, every spend: the legacy and witness v0 `OP_CHECKSIG` triples return `ErrNullFail` with the bit set, the multisig triples (`wpOpcodeCheckMultiSigLegacy_minimal`, `wpOpcodeCheckMultiSigWitnessV0_any`) scan the signatures as Go does, and the handlers compare with the rule through `Sig.checkSig_agrees_any` / `checkMultiSig_agrees_any`; free in `PolicyOffMinimal` | — |
| DISCOURAGE_UPGRADEABLE_PUBKEYTYPE | tapscript key check with an unknown key type (`checkTapscriptPubKeyEncoding`, `sigvalidate.go`; applied to empty signatures too) | Accept-only, every spend: `wpOpcodeCheckSigTapscript_any` returns `ErrDiscourageUpgradeablePubKeyType` with the bit set (`OP_CHECKSIGADD`'s triple already followed both values), and the handlers compare with the rule through `Sig.checkSig_agrees_any` / `checkSigAdd_agrees_any`; free in `PolicyOffMinimal` | — |
| MINIMALIF | `OP_IF`/`OP_NOTIF` in witness v0 scripts (tapscript's rule is consensus and modelled) | Accept-only, every spend: `refines_opcodeIf_strict`, `refines_opcodeNotIf_strict` under `IfModeWeak`, `HandlerTableMinimal.opIf`/`notIf`; free in `PolicyOffMinimal` | — |
| DISCOURAGE_UPGRADEABLE_WITNESS_PROGRAM, DISCOURAGE_UPGRADEABLE_TAPROOT_VERSION, DISCOURAGE_OP_SUCCESS | `verifyWitnessProgram` (unknown program versions, leaf versions, `OP_SUCCESS` in a base-version leaf) | Accept-only, every spend: `Setup.wpVerifyWitnessProgram_any` holds for any value of the three bits (`wpVerifyWitnessProgram_other_gen`, `wpVerifyWitnessProgram_taproot_gen` return an error where the outcome succeeds); free in `PolicyOffMinimal` | — |
| WITNESS without P2SH | `NewEngine` (`ErrInvalidFlags`) | `NewEngine` returns an error for this flag word (`Setup.wpNewEngine_witness_noP2sh_invalid`, under `PolicyOffMinimal`); the top-level theorems assume it absent (`hwb`) | — |

The `Exec.Minimal` loop's policy predicate is `PolicyOffMinimal`, the bits
of `policyFlagsMinimal` (`../FlagsMinimal.lean`). Each bit was freed by
dropping it from that list once every theorem that read it clear was
restated accept-only; the list is now empty (`policyOffMinimal_any`), and
the top-level `Exec.Minimal` theorems take no hypothesis on the policy
bits. SIGPUSHONLY is read only by `NewEngine`, whose triple
(`Setup.wpNewEngine_policy`) allows the policy rejection; the exact
theorems and `newEngine_execute_any_minimal_iff` assume it clear.
DISCOURAGE_UPGRADABLE_NOPS is read by the NOP handler and by the lock-time
handlers with their flag off; each returns an error with the bit set where
the rule's NOP succeeds (`refines_opcodeNop_strict`,
`refines_opcodeCheckLockTimeVerify_strict`,
`refines_opcodeCheckSequenceVerify_strict`). CLEANSTACK is read by
`NewEngine` (the word is rejected without P2SH and WITNESS,
`Setup.CleanStackRejects`) and by the final `CheckErrorCondition(true)`,
where it only adds a failure: the loop states the verdict as the final
check's decision for `cleanMode m` (`checkErrorB_cleanMode`). MINIMALIF is
read by `popIfBool`; `OP_IF`/`OP_NOTIF` are accept-only under `IfModeWeak`.
The three witness-program DISCOURAGE bits are read by
`verifyWitnessProgram`, which with one set returns an error where its
outcome would succeed (`Setup.wpVerifyWitnessProgram_any`).
CONST_SCRIPTCODE is read by `executeOpcode`, which returns
`ErrCodeSeparator` for an `OP_CODESEPARATOR` outside segwit with the bit set
(`refines_executeOpcode_minimal`; the step theorems no longer take a
CONST_SCRIPTCODE hypothesis), and by the legacy `OP_CHECKSIG` and
`OP_CHECKMULTISIG`. The signature bits (CONST_SCRIPTCODE, STRICTENC, LOW_S,
NULLFAIL, WITNESS_PUBKEYTYPE, DISCOURAGE_UPGRADEABLE_PUBKEYTYPE) are read by
the signature handlers: their Go triples follow both values of each bit and
return each check's error, and the Go-order models compare with the rule
accept-only for any flag word (`Sig.checkSig_agrees_any`,
`checkMultiSig_agrees_any`, `checkSigAdd_agrees_any`, `Sig/PolicyClear.lean`):
a model success under a flag word is a success with the same state with the
six bits cleared, where the exact comparisons apply.

Against the full rule. The Lean rule models every policy flag
(`verifyScriptWith`, `BtcLean/Script/`), and `FlagsDecode.lean` decodes a
btcd flag word into the rule's flag set by meaning (`flagsOf` for the
consensus part, `policyOf` for the policy part; btcd's bit positions differ
from Core's). `Exec.newEngine_execute_any_with` is the exact statement
against `verifyScriptWith (policyOf flags) (flagsOf flags)`, for words with
every policy bit clear (`verifyScriptWith_policyOf`). No policy bit has an
exact statement of its own yet: with a bit set, the statements are the
accept-only ones above (nil only when the consensus rule `verifyScript`
accepts, which `verifyScript_of_verifyScriptWith` relates to the full rule),
or the bit is assumed clear. `standardVerifyFlags` is btcd's
`txscript.StandardVerifyFlags` (every bit but SIGPUSHONLY,
`verifyFlagsOf_standard`); the accept-only statements cover it
(`Blockchain.wpValidateInput_standard` for the node's per-input check,
`Blockchain.wpValidateTxInputs_standard` for its per-transaction check).

| Status | Flags |
| --- | --- |
| Exact against `verifyScriptWith` | words with every policy bit clear (`newEngine_execute_any_with`) |
| Accept-only (against `verifyScript`) | MINIMALDATA, SIGPUSHONLY, DISCOURAGE_UPGRADABLE_NOPS, CLEANSTACK, MINIMALIF, DISCOURAGE_UPGRADEABLE_WITNESS_PROGRAM, DISCOURAGE_UPGRADEABLE_TAPROOT_VERSION, DISCOURAGE_OP_SUCCESS, CONST_SCRIPTCODE, NULLFAIL, STRICTENC, LOW_S, WITNESS_PUBKEYTYPE, DISCOURAGE_UPGRADEABLE_PUBKEYTYPE: all fourteen |

Each bit was checked against the fork's source to only add failures: every
read of it returns a script error (or, for CLEANSTACK, a
`CheckErrorCondition` error) on a path that otherwise continues as with the
bit clear, and none turns a failure into a success.
