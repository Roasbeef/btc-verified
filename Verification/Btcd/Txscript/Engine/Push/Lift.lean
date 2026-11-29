import Txscript.Engine.Lift

/-!
  # Data- and value-dependent data-stack handlers

  `refines_of_stackHandler` (`Engine/Lift.lean`) lifts a handler whose stack
  function is fixed. The push handlers compute a stack function that depends
  on the opcode's data (`opcodePushData` pushes the token's payload) or its
  value byte (`opcodeN` pushes `value - 0x50`). `StackHandlerData` is the
  same data-stack triple with the stack function indexed by the value byte
  and the data, and a hypothesis `hdata value data` relating them.

  The hypothesis is needed because `HandlerRefines` quantifies over every
  data slice for every byte, while the Lean `execute` of a push opcode reads
  the data: for `OP_0` (`0x00`, Lean `pushData`) the Lean rule pushes the
  data, the Go `opcodeFalse` pushes `nil`. They agree on the data the
  tokenizer produces for `OP_0`, which is empty. `HandlerRefinesOn … hdata`
  is `HandlerRefines` restricted to calls whose data satisfy `hdata`; it is
  `HandlerRefines` when `hdata` holds on every byte served
  (`handlerRefines_of_on`). The
  `dispatchOpcode` proof discharges `hdata` from the tokenizer's parse of
  the current token (for `OP_0`: `data = []`).

  Checked claims:
  * `refines_of_stackHandlerData`: a `StackHandlerData` triple and a
    `liftStack` equation for every byte and admissible data give
    `HandlerRefinesOn` with the cover "the data stack's minimal flag
    satisfies `cover`".
  * `handlerRefines_of_on`: `HandlerRefinesOn` under a data hypothesis that
    holds on every byte served is `HandlerRefines`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- **The data-dependent data-stack handler triple.** Called on an opcode
struct with value byte `value` and a data slice holding `data` with
`hdata value data`, with only the engine's data stack owned (holding `st`,
with a minimal flag satisfying `cover`), the handler `h` computes the stack
function `f value data`. -/
def StackHandlerData (cover : Bool → Prop) (h : GoString) (hdata : w8 → List w8 → Prop)
    (f : w8 → List w8 → List (List UInt8) → Except ScriptError (List (List UInt8))) : Prop :=
  ∀ (vm opp : Loc) (dataSl : GoSlice) (minimal : Bool) (st : List (List UInt8)) (value : w8)
    (name : GoString) (data : List w8),
    cover minimal → hdata value data → st.length < 2 ^ 30 →
    {{ (ownStack (dstackRef vm) minimal (st.map ofU8) ∗ ownOpcode opp value name ∗
        dataSl ↦*□ data : IProp GF) }}
      (App (App (App (Val #(functions h [])) (Val #opp)) (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err; StackPost vm minimal (f value data st) err }}

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- **The template on admissible data.** `HandlerRefines`, for the calls
whose value byte and data satisfy `hdata`. -/
def HandlerRefinesOn (cover : EngineFrame I.State X.State → Context → Prop) (h : GoString)
    (handles : w8 → Prop) (hdata : w8 → List w8 → Prop) : Prop :=
  ∀ (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (value : w8) (name : GoString) (data : List w8),
    cover F ctx → handles value → hdata value data → HandlerPre I X F s value →
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp value name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (App (Val #(functions h [])) (Val #opp)) (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err;
        HandlerPost I X vm F ctx
          (runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec value)) s)
          err }}

/-- If every data is admissible for every byte the handler serves,
`HandlerRefinesOn` is `HandlerRefines`. -/
theorem handlerRefines_of_on {cover : EngineFrame I.State X.State → Context → Prop}
    {h : GoString} {handles : w8 → Prop} {hdata : w8 → List w8 → Prop}
    (hall : ∀ v d, handles v → hdata v d) (hh : HandlerRefinesOn I X cover h handles hdata) :
    HandlerRefines I X cover h handles :=
  fun vm opp dataSl F ctx s value name data hcov hv hpre =>
    hh vm opp dataSl F ctx s value name data hcov hv (hall value data hv) hpre

/-- **Lifting.** A data-dependent data-stack handler whose stack function is
what the Lean `execute` does for each byte it serves (none of them
conditional) and each admissible data refines those bytes on that data,
under the cover "the data stack's minimal flag satisfies `cover`". -/
theorem refines_of_stackHandlerData {cover : Bool → Prop} {h : GoString}
    {hdata : w8 → List w8 → Prop}
    {f : w8 → List w8 → List (List UInt8) → Except ScriptError (List (List UInt8))}
    {handles : w8 → Prop}
    (hh : StackHandlerData (GF := GF) cover h hdata f)
    (hcond : ∀ v, handles v → (Opcode.ofByte (UInt8.ofBitVec v)).isConditional = false)
    (hexec : ∀ v d, handles v → hdata v d → ∀ ctx nextByte s,
      execute ctx (toU8 d) nextByte (Opcode.ofByte (UInt8.ofBitVec v)) s = liftStack (f v d) s) :
    HandlerRefinesOn I X (fun F _ => cover F.mode.dstackMinimal) h handles hdata := by
  intro vm opp dataSl F ctx s value name data hcov hv hd hpre
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (hcond value hv)
  rw [runOpcode_of_executing hexecuting, hexec value data hv hd]
  have hsmall : s.stack.length < 2 ^ 30 := by have := hpre.small; omega
  iintro %Φ ⟨Heng, #Hop, #Hdata⟩ HΦ
  icases ownEngine_dstack I X vm F ctx s $$ Heng with ⟨Hd, %Hrel, Hclose⟩
  iapply (hh vm opp dataSl F.mode.dstackMinimal s.stack value name data hcov hd hsmall)
    $$ [$Hd $Hop $Hdata]
  inext
  iintro %err Hpost
  iapply HΦ
  unfold liftStack
  unfold StackPost
  cases f value data s.stack with
  | ok st =>
    icases Hpost with ⟨%Herr, Hd⟩
    rw [handlerPost_ok]
    isplitr
    · ipureintro; exact Herr
    · ispecialize Hclose $$ %st
      iapply Hclose
      iexact Hd
  | error e =>
    icases Hpost with ⟨%Herr, %st, Hd⟩
    rw [handlerPost_error]
    isplitr
    · ipureintro; exact Herr
    · iexists { s with stack := st.map toU8 }
      ispecialize Hclose $$ %(st.map toU8)
      iapply Hclose
      iExactEq Hd
      simp [ownDStack, List.map_map, Function.comp_def]

end

end TxscriptEngine
end Perennial
