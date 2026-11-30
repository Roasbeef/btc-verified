# The Script engine: representation predicate and opcode handlers

This directory relates the fork's `Engine` (Goose snapshot of
`txscript/engine.go`, `opcode.go`, `opcode_dispatch.go` at fork commit
`c4632ee`) to the Lean interpreter (`BtcVerified/Script/Interpreter/`). It
fixes the contract every handler proof codes against, `ownEngine`, and the
statement every handler proves, `HandlerRefines`. 64 of the 69 handlers have a
`refines_opcode…` theorem against the rule (count: the distinct
`theorem refines_opcode…` declarations under `Verification/Btcd/Txscript/`, by
`grep`; not rebuilt in this documentation change). The five signature opcodes
have Go-order models proved equal to the rule in `Sig/`; `OP_CHECKSIG` and
`OP_CHECKSIGVERIFY` also have `SigHandlerRefines` theorems against the Go
source for legacy and witness v0 scripts (`Sig/Go/`), counted separately. The
partition of what is left is at the end.

| Module | Content |
| --- | --- |
| `Flags.lean` | btcd's `ScriptFlags` bits as the Lean `Flags`; `PolicyOff`. |
| `CondStack.lean` | btcd's `[]int` condition stack (`OpCondFalse/True/Skip`) as the Lean `List Bool`: `CondRel` and its five lemmas. |
| `State.lean` | `EngineMode`, `TokenizerRep`, `ExtrasRep`, `EngineFrame`, `FrameRel`, `ownEngine` and its open/close lemmas. |
| `Handler.lean` | `runOpcode`, `ownOpcode`, `HandlerPost`, `HandlerPre`, **`HandlerRefines`**. |
| `Lift.lean` | `StackHandler` (data-stack-only triple) and `refines_of_stackHandler`; `liftStack` forms of the Lean stack operations. |
| `Helpers.lean` | `wpHasFlag`, `wpIsBranchExecuting`. |
| `StackOps.lean` | `OP_DUP`, `OP_DROP`, `OP_TOALTSTACK`, `OP_FROMALTSTACK`. |
| `Numeric.lean` | `OP_1ADD`, `OP_ADD`. |
| `Trivial.lean` | `refines_of_error`; `OP_NOP`/upgradable NOPs, `OP_RETURN`, disabled, reserved, invalid. |
| `Compare.lean` | `BytesEqualContract`, `wpAbstractVerify`; `OP_EQUAL`, `OP_EQUALVERIFY`, `OP_VERIFY`. |
| `Hash.lean` | `OP_SHA256`. |
| `Cond.lean` | `OP_ELSE`, `OP_ENDIF`. |
| `If.lean` | `wpIsWitnessVersionActive`, `wpPopIfBool`; `OP_IF`, `OP_NOTIF`. |
| `CodeSep.lean` | `OP_CODESEPARATOR` (uses the tokenizer interface). |
| `Rearrange/` | 16 handlers: `Shuffle.lean` (`OP_2DROP`, `OP_2DUP`, `OP_3DUP`, `OP_2OVER`, `OP_2ROT`, `OP_2SWAP`, `OP_NIP`, `OP_OVER`, `OP_ROT`, `OP_SWAP`, `OP_TUCK`), `Inspect.lean` (`OP_IFDUP`, `OP_DEPTH`, `OP_SIZE`), `PickRoll.lean` (`OP_PICK`, `OP_ROLL`). |
| `Arith/` | 18 numeric handlers: `Unary.lean` (`OP_1SUB`, `OP_NEGATE`, `OP_ABS`, `OP_NOT`, `OP_0NOTEQUAL`), `Binary.lean` (11 binary handlers, `OP_SUB` to `OP_MAX`), `NumEqualVerify.lean`, `Within.lean`. |
| `Push/` | 10 handlers: `Data.lean` (`OP_0`, data pushes, `OP_1NEGATE`, `OP_1`–`OP_16`), `Hashes.lean` (`OP_RIPEMD160`, `OP_SHA1`, `OP_HASH160`, `OP_HASH256`), `Cltv.lean`, `Csv.lean`; the lifts `StackHandlerData` and `HandlerRefinesOn` (`Lift.lean`) and the `LockTimeRep` interface (`LockTime.lean`). |
| `Sig/` | Go-order models of the five signature opcodes and their agreement with the rule, and the `SigRep` interface. Has its own [README](Sig/README.md). `Sig/Go/` has the Go triples for `OP_CHECKSIG(VERIFY)` in legacy and witness v0 scripts ([README](Sig/Go/README.md)). |
| `Audit.lean` | Axiom audit of the theorems in this directory's top-level modules; each subdirectory has its own `Audit.lean`. |

Build one module with `lake build Txscript.Engine.<Name>`. `lake build
Txscript.Engine.Audit` audits the top-level modules and each subdirectory has
its own `Audit.lean`. No build was run for the documentation change that
wrote this table; the module headers state what each file proves.

## The contract: `ownEngine I X vm F ctx s`

`State.lean`'s header is the reference; in short, `ownEngine` is the
separating conjunction of

* `ownMode vm F.mode`: `flags`, `version`, `bip16`, `scriptIdx`,
  `witnessVersion`, `witnessProgram` (and its bytes, read-only), the
  `taprootCtx` pointer;
* `ownDStack vm m s.stack`, `ownAStack vm m s.altStack`: `ownStack` of the
  Lean stacks converted with `ofU8` (the minimal flags are mode fields);
* `ownCondStack vm s.conditions`: the `condStack` slice with capacity, and
  `CondRel (values reversed) s.conditions`;
* `ownNumOps vm s.opCount`;
* `ownCodeSep vm m s.codeSeparator`: `lastCodeSep`, and `codeSepPos` of a
  taproot context;
* `ownTapBudget m s.validationWeight`: `sigOpsBudget` of a taproot context;
* `I.own (tokenizerRef vm) F.tok`: the tokenizer worker's predicate;
* `X.own vm F.mode F.extra`: everything else (tx, caches, prevOuts,
  scripts, the other taproot-context fields), opaque;
* `⌜FrameRel I X F ctx⌝`: `ctx.flags = flagsOf flags`,
  `ctx.sigVersion = F.mode.sigVersion` (tapscript ⇔ `taprootCtx ≠ nil`;
  witness v0 ⇔ v0 program and `scriptIdx` is the witness script's), the
  tokenizer's script is `ctx.script`, `dstackMinimal = hasFlag(MinimalData)`,
  and `X.checker F.extra ctx.checker`.

`F : EngineFrame` holds everything a handler never changes; handlers
change only `s`. The template fixes `F`, so a handler theorem says the frame
is preserved.

### Flags and policy

`flagsOf w` reads the seven consensus bits with btcd's own test
(`hasFlagBit w f = decide (w &&& f = f)`), so a `wpHasFlag` result compares
with a `Flags` field by `rfl`. Policy bits are never read by `flagsOf`. A
handler that branches on a policy bit is proved under that bit clear
(stated as `hasFlagBit … = false`, implied by `PolicyOff`), or for all
values when the branch cannot change the verdict. The covers used so far:

| Handler | Cover |
| --- | --- |
| `OP_NOP` family | `hasFlagBit flags flagDiscourageUpgradableNops = false` |
| `OP_1ADD`, `OP_ADD` and the other `PopInt` users (`Arith/`, `OP_PICK`, `OP_ROLL`) | `dstackMinimal = false` (MINIMALDATA off) |
| `OP_CHECKLOCKTIMEVERIFY`, `OP_CHECKSEQUENCEVERIFY` | with the flag off, the discourage-NOPs bit clear; with it on, `dstackMinimal = false` |
| `OP_IF`, `OP_NOTIF` | `IfModeAgrees`: btcd's MINIMALIF test ⇔ tapscript |
| all others above | none (`True`) |

### Plugging in the tokenizer and the extras

`TokenizerRep GF` asks for: `State`, `own : Loc → State → IProp`,
`script`, `offset`, `opcodePos` (an integer, `-1` before the first token, as
`MakeScriptTokenizer` leaves it), and two triples, `ByteIndex()` returning
`W32 (offset st)` and `OpcodePosition()` returning `W32 (opcodePos st)`,
both unchanged. The tokenizer worker instantiates it with `ownTokenizer`
(at the engine's `tokenizer` field, `tokenizerRef vm`). The handler template
reads `nextByte := I.offset F.tok` and assumes `I.opcodePos F.tok =
s.opcodePosition` (the tokenizer has just read the current opcode; the Lean
position is incremented only in `checkStackSize`, btcd's at the next
`Next()`). `ExtrasRep GF` is `State`, `own : Loc → EngineMode → State → IProp`, and
`checker : State → SignatureChecker → Prop`. Two refinements expose the
fields that handlers read from the opaque `X.own`, and each states what an
instantiation must provide:

* `LockTimeRep X` (`Push/LockTime.lean`), for `OP_CHECKLOCKTIMEVERIFY` and
  `OP_CHECKSEQUENCEVERIFY`: a view of the transaction's lock time and
  version, the input index and the current input's sequence, held read-only,
  and the statement that, whenever `X.checker st c`, the checker's
  `checkLockTime` and `checkSequence` are `SpendContext.checkLockTime` and
  `SpendContext.checkSequence` of the represented spend on every operand in
  `[0, 2 ^ 39)`, which is all the two opcodes ask about.
* `SigRep X` (`Sig/SigRep.lean`), for the five signature opcodes: a
  read-only view of the input index, spent amount, previous outputs, the
  signature and hash caches, the running script and, in Tapscript, the
  annex and tapleaf hash; the `scripts` field lent out in full with a wand
  that closes the extras (the engine assigns it between scripts); the
  represented transaction, spent outputs and previous-output entries
  (`ownMsgTx`, `ownPrevOuts` of `Sighash/Repr.lean`); and the statement,
  read off the ownership, that `X.checker` is answered under the mode's
  signature version by the Lean transaction checker of one spend
  (`SigLink`). It states no triple.

`Setup/` instantiates `ExtrasRep`, `LockTimeRep`, `SigRep` and the two
hash-cache views over the real `Engine` struct (`Setup/README.md`).

## The template: `HandlerRefines I X cover h handles`

```lean
def HandlerRefines (cover : EngineFrame I.State X.State → Context → Prop) (h : GoString)
    (handles : w8 → Prop) : Prop :=
  ∀ (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (value : w8) (name : GoString) (data : List w8),
    cover F ctx → handles value → HandlerPre I X F s value →
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp value name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (App (Val #(functions h [])) (Val #opp)) (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err;
        HandlerPost I X vm F ctx
          (runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec value)) s)
          err }}
```

`runOpcode` is what the Lean `dispatch` does after the push-size,
opcode-count and disabled checks (`dispatch_eq`): `execute` in an executing
branch, `conditional … false` for a conditional opcode in a skipped branch.
`HandlerPost (.ok s') err` is `err = nil ∗ ownEngine … s'`;
`HandlerPost (.error _) err` is `err ≠ nil ∗ ∃ s', ownEngine … s'`.
`HandlerPre` says btcd would make this call (executing, or conditional), the
tokenizer position matches, and sizes are far below `int32` limits (stacks
below `2 ^ 30` items together). The `dispatchOpcode` proof is then one lemma
per `case`: the case's bytes satisfy the handler's `handles`.

## How to prove a handler

Pick the pattern that fits.

1. **Data-stack only** (rearrangements, numerics, hashes, `OP_SIZE`, …):
   prove `StackHandler cover h f` (a triple over `ownStack (dstackRef vm)`
   alone) and lift it with `refines_of_stackHandler`, giving two side
   conditions: the bytes are not conditional (`by decide`) and
   `execute … = liftStack f s` (use `applyShuffle_eq_liftStack`,
   `unary_eq_liftStack`, `binary_eq_liftStack`, `hashTop_eq_liftStack`,
   `equal_eq_liftStack`, `verifyTop_eq_liftStack`, or add one for a new
   Lean operation in `Lift.lean`'s style).
2. **Always fails** (`OP_RETURN`-like): prove a triple from `ownOpcode`
   alone returning a non-nil error and use `refines_of_error`.
3. **Several engine parts** (alt stack, condition stack, flags, code
   separator): open the engine with the matching lemma (`ownEngine_stacks`,
   `ownEngine_condStack`, `ownEngine_codeSep`, `ownEngine_mode`,
   `ownEngine_dstack`), which returns the pieces and a closing wand
   `Hclose`; run the code; close with `ispecialize Hclose $$ %new1 %new2`
   then `iapply Hclose $$ [...]`.

4. **Data- or value-dependent data-stack handlers** (`OP_0`, data pushes,
   `OP_1NEGATE`, `OP_1`–`OP_16`): prove `StackHandlerData cover h hdata f`,
   where the stack function `f` takes the value byte and the data and
   `hdata value data` relates them, and lift it with
   `refines_of_stackHandlerData` (`Push/Lift.lean`). The result is
   `HandlerRefinesOn … hdata`, which is `HandlerRefines` restricted to calls
   whose data satisfy `hdata`; `handlerRefines_of_on` removes the
   restriction when `hdata` holds on every byte served. `OP_0` is stated for
   empty data only, as the tokenizer produces it, so the `dispatchOpcode`
   proof has to discharge that from the tokenizer's parse of the current
   token. `OP_DATA_1`–`OP_PUSHDATA4` hold on every data.

### Worked example: `OP_DROP` (`StackOps.lean`)

```lean
theorem stackHandler_opcodeDrop [FuncUnfold txscript.v2.opcodeDrop [] txscript.v2.opcodeDrop.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeDrop (shuffleStack .drop) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩          -- unfolds opcodeDrop through its FuncUnfold
  wp_auto                                  -- runs up to the call vm.dstack.DropN(1)
  have hfits : (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpDropN (dstackRef vm) minimal (st.map ofU8) (W32 1) hfits $$ [$Hd] as %err Hpost
  iapply HΦ                                -- the rest of the body was run by wp_apply
  unfold shuffleStack StackPost
  cases st with
  | nil =>                                 -- DropN fails; so does the Lean shuffle
    simp only [List.map_nil, List.length_nil, shuffle, Nat.one_le_iff_ne_zero, ne_eq,
      not_true_eq_false, ite_false]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons a rest =>                         -- both drop the top item
    simp only [List.map_cons, List.length_cons, shuffle, le_add_iff_nonneg_left, zero_le, ite_true]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp

theorem refines_opcodeDrop [FuncUnfold txscript.v2.opcodeDrop [] txscript.v2.opcodeDrop.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeDrop (· = W8 0x75) :=
  refines_of_stackHandler I X stackHandler_opcodeDrop
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .drop s)
```

`OP_ADD` (`Numeric.lean`) shows the numeric pattern (two `wpPopInt`, the
operand bounds from `abs_lt_of_readNumber`, the `int64` sum by `word`, and
`wpPushInt`); `OP_TOALTSTACK` shows pattern 3; `OP_IF` the condition stack
with `append`.

### Pitfalls (each cost time here)

* Every called function needs a `FuncUnfold` instance argument; methods are
  unfolded by the type assumptions (`Engine.TypeAssumptions`,
  `stack.TypeAssumptions`, `opcode.TypeAssumptions` for `op.name` and
  `op.value`, `taprootExecutionCtx.TypeAssumptions`,
  `ScriptFlags.TypeAssumptions` for `hasFlag`).
* Triples stated over `.impl` (`wpAsBool`, `wpMakeScriptNum`) need
  `rw [FuncUnfold.func_unfold (f := …) (type_args := [])]` before
  `wp_apply`; triples stated over `#(functions f [])` (`wpPopIfBool`, the
  handler theorems, `wpScriptError`) must *not* be preceded by it.
* `wp_apply` keeps going after the call; a following `wp_auto` often fails
  with "no progress" or "not a GooseLang WP". Look at the goal first.
* Reducible `val` constants (`ErrMinimalIf`, `ScriptVerifyMinimalIf`,
  `OpCondTrue`, …) must be unfolded with `simp only [txscript.v2.X]` before
  `wp_apply wpScriptError` or `wpHasFlag`. Flag literals arrive as
  `W32 16384`, not the `flagMinimalIf` abbreviation; state `hasFlag`
  hypotheses with the `W32` literal or bridge by `rfl`.
* A returned error the proof only knows to be non-nil (`PopInt`'s,
  `popIfBool`'s) blocks `if err != nil`: do `cases err` and close the nil
  constructor with `all_goals first | exact absurd rfl Herr | skip`.
* `wp_if_destruct` on an equality test substitutes the variable in the
  equal branch, which comes first; name hypotheses accordingly.
* `cases st` on a list that also appears inside a `match` in an Iris
  hypothesis may leave the `match` unreduced: `dsimp only` (or
  `simp only [List.map_cons]`) before `icases`.
* `iframe` does not frame intuitionistic hypotheses; prove those
  conjuncts with `isplitr; · iexact H`, or keep the hypothesis spatial.
* `ownDStack` is an `abbrev` for `ownStack … (st.map ofU8)`; after
  `simp` the Go side is in `ofU8 a :: …` form, so close engine wands with
  `iExactEq Hd; rfl` or `iExactEq Hd; simp`.
* `simp only [h]` with `h : x = c` also rewrites the postcondition (it did
  for `witnessVersion = W64 1`); use `rw [decide_eq_true h]`.
* Do not name a Lean variable `wp`: the WP notation captures it.

## Proof obligations and preconditions

Each item is a condition a handler theorem carries or an obligation of a later
proof, in the style of the [findings register](../../findings.md), where the
numbered entries have the full text.

* **MINIMALIF mode of `popIfBool`** (register 14). btcd decides whether
  `OP_IF` needs a minimal argument from the engine's witness version and
  Taproot context; the rule decides it from the signature version of the
  script being run. `refines_opcodeIf` and `refines_opcodeNotIf` are proved
  under `IfModeAgrees`, which says btcd's test agrees with the rule's
  signature version. The spend-mode proof must show that every script that
  executes `OP_IF` satisfies it: Tapscript, legacy scripts without a witness
  program, and version 0 scripts with the MINIMALIF policy flag off. Under a
  version 1 spend, the scriptSig, the scriptPubKey and a P2SH redeem script
  are empty, push-only or the witness-program template, and the proof must
  show that. With the policy flag on, the same holds for the scripts of a
  version 0 spend other than the witness script.
* **Order of the generic checks** (register 15). btcd's `executeOpcode`
  checks, in order: disabled opcode, `OP_VERIF`/`OP_VERNOTIF`, the opcode
  count (non-Tapscript, above `OP_16`) or else the push size, CONST_SCRIPTCODE,
  the skipped-branch return, MINIMALDATA pushes, then dispatch. The Lean
  `dispatch` checks push size, opcode count, then disabled, then runs. The
  `executeOpcode`/`Step` proof must show the two orders give the same verdict
  (`dispatch_eq`); no theorem here states it. The stack-size check follows a
  successful step in both.
* **Error classes.** The handler template asks only that an error on one side
  is an error on the other. Which error class is returned is not part of any
  handler claim: `OP_FROMALTSTACK` on an empty alternate stack, operand
  decoding, a non-number operand, and tapscript MINIMALIF each name their own
  class on each side.
* **Skipped-branch encoding.** btcd keeps `OpCondSkip` through an `OP_ELSE` in
  a skipped branch where the rule toggles a Boolean. `CondRel`
  (`CondStack.lean`) relates the two encodings; execution status is the same
  on both.
* **`OP_VERIF` and `OP_VERNOTIF` in dispatch.** `opcodeReserved` serves both
  bytes, but `executeOpcode` handles them before dispatch. The handler theorem
  holds for them regardless; the `executeOpcode` proof owes the earlier check.
* **`scriptNum.Bytes` on the minimum 64-bit integer** (register 11). The
  `PushInt` triple assumes the value is not `-2 ^ 63`. The numeric handlers
  discharge it from operand bounds: operands are at most four bytes, so
  results fit in five.
* **`RotN` bound** (register 10). `OP_ROT` and `OP_2ROT` meet `wpRotN`'s
  `3n ≤ 2 ^ 31` because they pass 1 and 2.
* **Signature opcodes** (register 16 and 17). The order of signature removal,
  encoding checks and the constant-script-code check in `OP_CHECKSIG`, and the
  position of the dummy-element check in `OP_CHECKMULTISIG`, are stated as
  Go-order models in `Sig/` and proved to give the rule's verdict
  (`checkSig_agrees`, `checkMultiSig_agrees`), under the conditions listed in
  its [README](Sig/README.md). `Sig/Go/` shows the Go `opcodeCheckSig` returns
  the model for legacy and witness v0 scripts (`refines_opcodeCheckSig_legacy`,
  `refines_opcodeCheckSig_witnessV0` and the `…Verify…` and `…_legacyProved`
  variants), under the preconditions in its [README](Sig/Go/README.md) and
  findings 18 to 24. A later triple has to show the same for tapscript
  `OP_CHECKSIG`, `OP_CHECKSIGADD` and the two `OP_CHECKMULTISIG` handlers.
* **Lock-time threshold constant.** `LockTimeThreshold` is an opaque value in
  the snapshot because Goose does not translate the untyped constant `5e8`.
  `refines_opcodeCheckLockTimeVerify` and its sequence counterpart take its
  value as the hypothesis `hthreshold`; the `NewEngine`/spend proof or the
  fork has to supply it.
* **MINIMALDATA on.** Every `PopInt` and `MakeScriptNum` user, including the
  lock-time handlers, is proved with the data stack's MINIMALDATA flag clear.
  The cases with it set are open.
* **`OP_0` data.** `refines_opcodeFalse` is proved for empty data only; see
  pattern 4.
* **Opcode tables** (register 13). The tokenizer proofs take the opcode and
  success tables as a heap hypothesis (`isOpcodeTable`, `isSuccessTable`),
  not as proved facts about package initialisation.

## Lean-rule lemmas added here

None in `BtcVerified/`. Local facts: `CondRel` and its lemmas, the
`liftStack` equations (`Lift.lean`, `Compare.lean`), `abs_lt_of_readNumber`,
`ofU8_injective`, `boolBytes_eq_ofU8`, `castToBool_encodeBool`,
`W32_natCast_eq_toBitVec`, `map_reverse_eq_getLast_cons`,
`set_length_sub_one`, `condRel_set_last`.

## What is left

Proved here: the `HandlerRefines` or `HandlerRefinesOn` theorem for 64 of the
69 handlers; `SigHandlerRefines` for `OP_CHECKSIG` and `OP_CHECKSIGVERIFY` in
legacy and witness v0 scripts (in `Sig/Go/`). Not proved here:

* **Go triples for the remaining signature handlers**: tapscript
  `OP_CHECKSIG` (the taproot parse and `verifyTapscript`), `OP_CHECKSIGADD`
  and `OP_CHECKMULTISIG(VERIFY)` (in progress). `Sig/` proves the Go-order
  models equal the rule; a triple must show the translated handler returns the
  model, using `SigRep`, `ownNumOps` (multisig keys count towards the opcode
  limit) and `ownTapBudget` (Tapscript validation weight). Add open/close
  lemmas `ownEngine_numOps`, `ownEngine_tapBudget` and an `ownEngine_extras`
  in `State.lean`'s style.
* **Discharging the stated preconditions at engine level**: findings 18 to
  24 and the hypotheses of the signature triples (`SigDeps`,
  `ScriptCryptoContracts`, `SighashContracts`, `HashEqualsSemantics`,
  `LegacyProvedPre`, `WitnessV0SigPre`).
* **Taproot verification helpers** (`taproot_verify.go`) and **witness program verification**.
* **`NewEngine`**, which also has to produce `ExtrasRep`, `LockTimeRep` and
  `SigRep` and discharge the opcode-table hypothesis.
* **`dispatchOpcode`** (one lemma per `case` over these theorems, including the
  data hypothesis of `OP_0`), **`executeOpcode`** (the order-of-checks
  obligation above, `dispatch_eq`), **`Step`** and **`Execute`**.
* **The top-level theorem** that the fork's `NewEngine` and `Execute` equal
  `scriptCheck`.
* **The cases listed under proof obligations:** MINIMALDATA on, the
  lock-time threshold hypothesis, `IfModeAgrees` from the spend mode.

## Snapshot bodies each proof unfolds

For re-checking after the snapshot moves, the original set (each newer
module header lists its own): `Opcode.lean` bodies
`opcodeDup`, `opcodeDrop`, `opcodeToAltStack`, `opcodeFromAltStack`,
`opcode1Add`, `opcodeAdd`, `opcodeEqual`, `opcodeEqualVerify`,
`opcodeVerify`, `abstractVerify`, `opcodeSha256`, `opcodeIf`,
`opcodeNotIf`, `popIfBool`, `opcodeElse`, `opcodeEndif`, `opcodeNop`,
`opcodeReturn`, `opcodeDisabled`, `opcodeReserved`, `opcodeInvalid`,
`opcodeCodeSeparator`; `Engine.lean` bodies `Engine.hasFlag`,
`Engine.isBranchExecuting`, `Engine.isWitnessVersionActive`;
`Scriptcrypto.lean` `Sha256`; and, through the stack and number triples,
`stack.{DupN,DropN,PopByteArray,nipN,PushByteArray,PopBool,PopInt,PushBool,
PushInt}`, `fromBool`, `asBool`, `MakeScriptNum`,
`checkMinimalDataEncoding`, `scriptNum.Bytes`, `scriptError`. The
struct layouts used are `Engine`, `opcode`, `stack`, `taprootExecutionCtx`
and `ScriptTokenizer` (`Types.lean`).
