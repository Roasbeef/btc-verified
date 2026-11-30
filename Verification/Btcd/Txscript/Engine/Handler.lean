import Txscript.Engine.State

/-!
  # The opcode-handler specification template

  btcd executes an opcode in two stages. `Engine.executeOpcode`
  (`engine.go:520-574`) applies the checks every opcode is subject to (the
  disabled and always-illegal opcodes, the opcode count or push size,
  CONST_SCRIPTCODE) and returns early for a non-conditional opcode in a
  skipped branch; otherwise it calls `dispatchOpcode`, whose 256-way switch
  (`opcode_dispatch.go`) calls one handler `opcodeX(op, data, vm)`. The Lean
  rule's `Interpreter.dispatch` does the same checks and then either
  executes the opcode, runs a conditional in a skipped branch, or skips.
  `runOpcode` is that last part, so that

  `dispatch ctx token nextByte s` = push-size check, `countOpcode`,
  disabled check, then `runOpcode ctx token.data nextByte op s`

  (`dispatch_eq`, by `rfl`), and a handler is specified against
  `runOpcode` alone.

  ## `HandlerRefines cover h handles`

  For every engine `vm` representing `(ctx, s)` with frame `F`
  (`ownEngine I X vm F ctx s`), every opcode struct `opp` whose `value`
  byte satisfies `handles` (owned read-only, `ownOpcode`), and every data
  slice holding `data` (read-only), if

  * `cover F ctx` (the handler's flag and mode assumptions), and
  * `HandlerPre`: the call is one btcd makes (the branch executes, or the
    opcode is conditional), the tokenizer has just read this opcode
    (`I.opcodePos F.tok = s.opcodePosition`, as integers), and the sizes are far from
    Go's integer limits,

  then `h(opp, data, vm)` returns an `error` value `err` and

  * if `runOpcode ctx data' nextByte op s = .ok s'` (with `data'` the data
    as Lean bytes, `nextByte = I.offset F.tok`, `op = Opcode.ofByte value`),
    then `err = nil` and the engine represents `s'`, with the same frame;
  * if it is `.error e`, then `err ≠ nil` and the engine still represents
    some state with the same frame (the Lean state after an error is
    irrelevant: `Step` returns the error at once).

  The verdict is what the template pins: nil exactly when the Lean rule
  succeeds. Handler theorems that also pin the btcd error value say so in
  their own statements; `README.md` lists the error-class differences
  found.

  The statement is uniform in the handler, so the later proof of
  `dispatchOpcode` is one lemma per `case` of the switch: each case calls
  one handler on bytes its `handles` predicate covers.

  Checked claims:
  * `dispatch_eq`: the Lean `dispatch` is the generic checks followed by
    `runOpcode`.
  * `runOpcode_of_executing`, `runOpcode_of_not_conditional`: in an
    executing branch `runOpcode` is `execute`; a call btcd makes for a
    non-conditional opcode is in an executing branch.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError Token)
open _root_.BtcVerified.Script.Interpreter (execute conditional countOpcode dispatch)

namespace TxscriptEngine

/-- What the Lean `dispatch` does with an opcode once the push-size,
opcode-count and disabled-opcode checks have passed: execute it in an
executing branch, run it as a conditional in a skipped branch if it is one,
and skip it otherwise. -/
def runOpcode (ctx : Context) (data : List UInt8) (nextByte : Nat) (op : Opcode)
    (s : ExecState) : Except ScriptError ExecState :=
  if s.conditions.all id then execute ctx data nextByte op s
  else if op.isConditional then conditional ctx op false s
  else .ok s

/-- The Lean `dispatch` is the push-size check, the opcode count and the
disabled-opcode check, followed by `runOpcode`. -/
theorem dispatch_eq (ctx : Context) (token : Token) (nextByte : Nat) (s : ExecState) :
    dispatch ctx token nextByte s =
      (if 520 < token.data.length then .error .pushSize else
        countOpcode ctx token.opcode s >>= fun s =>
          if (Opcode.ofByte token.opcode).isDisabled then .error .disabledOpcode
          else runOpcode ctx token.data nextByte (Opcode.ofByte token.opcode) s) := rfl

/-- In an executing branch, `runOpcode` executes the opcode. -/
theorem runOpcode_of_executing {ctx : Context} {data : List UInt8} {nextByte : Nat} {op : Opcode}
    {s : ExecState} (h : s.conditions.all id = true) :
    runOpcode ctx data nextByte op s = execute ctx data nextByte op s := by
  simp [runOpcode, h]

/-- A non-conditional opcode that is executing or conditional is
executing. -/
theorem runOpcode_of_not_conditional {s : ExecState} {op : Opcode}
    (h : s.conditions.all id = true ∨ op.isConditional = true) (hc : op.isConditional = false) :
    s.conditions.all id = true := by
  rcases h with h | h
  · exact h
  · rw [hc] at h; cases h

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- The opcode struct at `opp` has `value` byte `value` and `name` `name`,
both read-only (the handlers receive pointers into the global
`opcodeArray`). -/
noncomputable def ownOpcode (opp : Loc) (value : w8) (name : GoString) : IProp GF :=
  iprop(structFieldRef txscript.v2.opcode go!"value" opp ↦□ value ∗
    structFieldRef txscript.v2.opcode go!"name" opp ↦□ name)

/-- The opcode struct's read-only fields are persistent. -/
instance ownOpcode_persistent (opp : Loc) (value : w8) (name : GoString) :
    Persistent (ownOpcode (GF := GF) opp value name) := by
  unfold ownOpcode; infer_instance

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- What a handler leaves: on a Lean success the nil error and the engine
representing the new state; on a Lean failure a non-nil error and the
engine representing some state, with the same frame. -/
noncomputable def HandlerPost (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (r : Except ScriptError ExecState) (err : GoInterface) : IProp GF :=
  match r with
  | .ok s' => iprop(⌜err = interface.nil⌝ ∗ ownEngine I X vm F ctx s')
  | .error _ => iprop(⌜err ≠ interface.nil⌝ ∗ ∃ s', ownEngine I X vm F ctx s')

/-- The conditions under which btcd calls a handler, as the template
assumes them: the branch executes or the opcode is conditional
(`executeOpcode`'s early return), the tokenizer has just read this opcode,
and the stacks, the script offset and the opcode position are far below
Go's `int32` limits. -/
structure HandlerPre (F : EngineFrame I.State X.State) (s : ExecState) (value : w8) : Prop where
  /-- btcd only dispatches an executing or conditional opcode. -/
  reachable : s.conditions.all id = true ∨ (Opcode.ofByte (UInt8.ofBitVec value)).isConditional
  /-- The tokenizer's position is the Lean opcode position. -/
  opcodePos : I.opcodePos F.tok = (s.opcodePosition : Int)
  /-- Both stacks together hold fewer than `2 ^ 30` items. -/
  small : s.stack.length + s.altStack.length < 2 ^ 30
  /-- The byte offset fits an `int32`. -/
  offsetSmall : I.offset F.tok < 2 ^ 31
  /-- The opcode position fits an `int32`. -/
  positionSmall : s.opcodePosition < 2 ^ 31

/-- **The handler template.** The Go handler `h`, called on an opcode whose
byte satisfies `handles`, implements the Lean `runOpcode` for that byte on
every represented engine satisfying `cover` (module header). -/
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

/-- A successful Lean result: the post is the nil error and the new
state. -/
theorem handlerPost_ok (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (s' : ExecState) (err : GoInterface) :
    HandlerPost I X vm F ctx (.ok s') err =
      iprop(⌜err = interface.nil⌝ ∗ ownEngine I X vm F ctx s') := rfl

/-- A failed Lean result: the post is a non-nil error and some state. -/
theorem handlerPost_error (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (e : ScriptError) (err : GoInterface) :
    HandlerPost I X vm F ctx (.error e) err =
      iprop(⌜err ≠ interface.nil⌝ ∗ ∃ s', ownEngine I X vm F ctx s') := rfl

end

end TxscriptEngine
end Perennial
