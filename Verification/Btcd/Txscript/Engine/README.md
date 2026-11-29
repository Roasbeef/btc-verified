# The Script engine: representation predicate and opcode handlers

This directory relates the fork's `Engine` (Goose snapshot of
`txscript/engine.go`, `opcode.go`, `opcode_dispatch.go` at commit
f437783) to the Lean interpreter (`BtcVerified/Script/Interpreter/`). It
fixes the contract every handler proof codes against, `ownEngine`, and the
statement every handler proves, `HandlerRefines`, and proves the first 20
handlers against them. The remaining 49 handlers can be proved in parallel
by imitation; the partition is at the end.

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
| `Hash.lean` | `OP_SHA256` (template for the other hashes). |
| `Cond.lean` | `OP_ELSE`, `OP_ENDIF`. |
| `If.lean` | `wpIsWitnessVersionActive`, `wpPopIfBool`; `OP_IF`, `OP_NOTIF`. |
| `CodeSep.lean` | `OP_CODESEPARATOR` (uses the tokenizer interface). |
| `Audit.lean` | Axiom audit of every theorem above. |

Build one module with `lake build Txscript.Engine.<Name>`; `lake build
Txscript.Engine.Audit` builds and audits everything.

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
| `OP_1ADD`, `OP_ADD` (every `PopInt` user) | `dstackMinimal = false` (MINIMALDATA off) |
| `OP_IF`, `OP_NOTIF` | `IfModeAgrees`: btcd's MINIMALIF test ⇔ tapscript |
| all others above | none (`True`) |

### Plugging in the tokenizer and the extras

`TokenizerRep GF` asks for: `State`, `own : Loc → State → IProp`,
`script`, `offset`, `opcodePos`, and two triples, `ByteIndex()` returning
`W32 (offset st)` and `OpcodePosition()` returning `W32 (opcodePos st)`,
both unchanged. The tokenizer worker instantiates it with `ownTokenizer`
(at the engine's `tokenizer` field, `tokenizerRef vm`). The handler template
reads `nextByte := I.offset F.tok` and assumes `I.opcodePos F.tok =
s.opcodePosition` (the tokenizer has just read the current opcode; the Lean
position is incremented only in `checkStackSize`, btcd's at the next
`Next()`). `ExtrasRep GF` is `State`, `own : Loc → EngineMode → State →
IProp`, and `checker : State → SignatureChecker → Prop`; the sighash,
signature and `NewEngine` workers fill it in. Nothing proved here opens it.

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

## Findings (Go vs the Lean rule)

* **E1 (`popIfBool`, witness v1 legacy scripts).** btcd applies tapscript
  MINIMALIF whenever witness version 1 is active, including the scriptSig,
  scriptPubKey and P2SH redeem script of a v1 spend, which the Lean rule
  runs as `base` without MINIMALIF. Input: `OP_IF` with argument `0x02` in
  such a script; btcd fails, the Lean rule takes the branch. Not reachable
  through `Execute`: those scripts are empty, push-only (BIP16/BIP141
  checks in `NewEngine`) or the `OP_1 <32 bytes>` template, none with
  `OP_IF`. `refines_opcodeIf` excludes it by `IfModeAgrees`.
* **E2 (`popIfBool`, witness v0 under `ScriptVerifyMinimalIf`).** The same
  keying applies the v0 MINIMALIF policy to every script of a v0 spend,
  not only the witness script (Core keys it on `SigVersion::WITNESS_V0`).
  Policy only; the other scripts are again templates or push-only.
* **E3 (order of the generic checks).** btcd's `executeOpcode`: disabled,
  then `OP_VERIF`/`OP_VERNOTIF`, then the opcode count (non-tapscript,
  above `OP_16`) *or else* the push size, then CONST_SCRIPTCODE, then the
  skipped-branch return, then MINIMALDATA pushes, then dispatch. The Lean
  `dispatch`: push size, opcode count, disabled, then run. Both reject the
  same steps; when two checks fail at once the error class differs (a
  disabled opcode that is also the 202nd counted opcode: btcd
  `ErrDisabledOpcode`, Lean `opCount`). btcd skips the push-size check for
  counted opcodes, which carry no data, so no verdict changes. The stack
  size check follows a successful step in both. Not part of any theorem
  here; it is the obligation of the `executeOpcode`/`Step` proof.
* **E4 (error classes).** Verdicts agree; codes differ: `OP_FROMALTSTACK`
  on an empty alt stack (btcd `ErrInvalidStackOperation`, Lean
  `invalidAltstackOperation`); a one-item stack whose item is not a number
  under `OP_ADD` (btcd the number error, Lean `invalidStackOperation`);
  tapscript MINIMALIF (`ErrMinimalIf` vs `tapscriptMinimalIf`); operand
  decoding (`ErrNumberTooBig` vs `invalidNumber`).
* **E5 (skipped-branch encoding).** btcd keeps `OpCondSkip` through an
  `OP_ELSE` in a skipped branch where the Lean rule toggles the Boolean;
  execution status and every verdict agree (`CondRel`, `CondStack.lean`).
* **E6 (`OP_VERIF` in dispatch).** `opcodeReserved` serves `OP_VERIF` and
  `OP_VERNOTIF`, but `executeOpcode` rejects both before dispatch; the
  handler theorem holds anyway.

## Lean-rule lemmas added here

None in `BtcVerified/`. Local facts: `CondRel` and its lemmas, the
`liftStack` equations (`Lift.lean`, `Compare.lean`), `abs_lt_of_readNumber`,
`ofU8_injective`, `boolBytes_eq_ofU8`, `castToBool_encodeBool`,
`W32_natCast_eq_toBitVec`, `map_reverse_eq_getLast_cons`,
`set_length_sub_one`, `condRel_set_last`.

## Remaining handlers: four independent groups

Each group needs only what is here plus the stack triples, except where
noted. Shared lemmas to add first are listed per group.

**Group A: stack rearrangements and inspection (16).** `opcode2Drop`,
`opcode2Dup`, `opcode3Dup`, `opcode2Over`, `opcode2Rot`, `opcode2Swap`,
`opcodeNip`, `opcodeOver`, `opcodeRot`, `opcodeSwap`, `opcodeTuck` (all
`StackHandler` + `shuffleStack` + the `Loops`/`Rearrange` triples, exactly
like `OP_DUP`); `opcodeIfDup` (`wpPeekByteArray`, `wpAsBool`,
`wpPushByteArray`); `opcodeDepth`, `opcodeSize` (`wpDepth` /
`wpPeekByteArray` + `wpPushInt`; need `liftStack` equations for
`.depth`/`.size`); `opcodePick`, `opcodeRoll` (`wpPopInt`, a triple for
`scriptNum.Int32`, which clamps but is exact on 4-byte operands, then
`wpPickN`/`wpRollN`; need a `liftStack` equation for `pickOrRoll`). Cover:
`True`, except Pick/Roll/Depth/Size with `PopInt` or none, and
Pick/Roll need `dstackMinimal = false`.

**Group B: numerics (18).** `opcode1Sub`, `opcodeNegate`, `opcodeAbs`,
`opcodeNot`, `opcode0NotEqual` (`unaryStack`), `opcodeSub`, `opcodeBoolAnd`,
`opcodeBoolOr`, `opcodeNumEqual`, `opcodeNumNotEqual`, `opcodeLessThan`,
`opcodeGreaterThan`, `opcodeLessThanOrEqual`, `opcodeGreaterThanOrEqual`,
`opcodeMin`, `opcodeMax` (`binaryStack`), `opcodeNumEqualVerify`
(`binaryStack` then `wpAbstractVerify`, as `OP_EQUALVERIFY`), `opcodeWithin`
(needs a `withinStack` equation). Template: `OP_ADD`. Shared: a small
lemma that `sint.Z` of `-n`, `n - 1`, `a - b` is exact under
`abs_lt_of_readNumber` bounds (each proof currently calls `word`); the
comparisons push via `PushInt` of `0`/`1` or `PushBool` (check each body).
Cover: `dstackMinimal = false`.

**Group C: pushes, hashes and lock times (10).** `opcodeFalse`,
`opcodePushData`, `opcode1Negate`, `opcodeN`: data- or value-dependent
pushes; first generalize `StackHandler` so `f` may depend on `data` and
`value` (`StackHandlerData`) and add its lifting lemma. `opcodeRipemd160`,
`opcodeSha1`, `opcodeHash160`, `opcodeHash256`: copy `Hash.lean` with
`wpHash160`/`wpSha1`/`wpHash256` and the `Ripemd160` contract (20-byte
arrays: adjust `slice_array`'s length). `opcodeCheckLockTimeVerify`,
`opcodeCheckSequenceVerify`: read flags (`wpHasFlag`), peek a 5-byte number
(`MakeScriptNum` with limit 5) and the transaction; they need an
`ExtrasRep` refinement exposing the lock time and sequence and their
relation to `ctx.checker.checkLockTime`/`checkSequence`; coordinate with
the sighash/NewEngine worker on that interface.

**Group D: signatures (5).** `opcodeCheckSig`, `opcodeCheckSigVerify`,
`opcodeCheckSigAdd`, `opcodeCheckMultiSig`, `opcodeCheckMultiSigVerify`.
They depend on the sighash and signature-validation packets (`X.checker`,
`ScriptCryptoContracts`), on `ownNumOps` (multisig keys count towards the
opcode limit) and on `ownTapBudget` (tapscript validation weight). Add the
open/close lemmas `ownEngine_numOps`, `ownEngine_tapBudget` and an
`ownEngine_extras` in `State.lean`'s style. Keep the signature-verifier
internals behind `ExtrasRep`; the fork's newer commits (c0e786e) merged the
BER/DER signature-check kinds, so these proofs should start from the moved
snapshot.

Then `dispatchOpcode` (one lemma per case over these theorems),
`executeOpcode` (the E3 checks, `dispatch_eq`), and `Step`.

## Snapshot bodies each proof unfolds

For re-checking after the snapshot moves: `Opcode.lean` bodies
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
