import Txscript.Engine.Loop.Dispatch
import Txscript.Engine.Push.Lift
import Txscript.Engine.Sig.Go.RefinesCheckSig

/-!
  # Per-byte refinement and the dispatch rule

  The handler theorems come in three shapes: `HandlerRefines` (a cover on
  the frame), `HandlerRefinesOn` (also a condition on the data) and
  `SigHandlerRefines` (also a condition on the Lean state). For dispatch
  all three are read at one byte, as `ByteRefines pre h v`: the handler
  call `h(op, data, vm)` on an opcode struct holding `v` refines the Lean
  `runOpcode` for `Opcode.ofByte v` whenever `pre F ctx s data` and
  `HandlerPre` hold. `DispatchRefines pre v` is the same statement for the
  call `vm.dispatchOpcode(op, data)`.

  Checked claims:
  * `byteRefines_of_handlerRefines`, `byteRefines_of_handlerRefinesOn`,
    `byteRefines_of_sigHandlerRefines`: each handler theorem gives
    `ByteRefines` at every byte it handles, with its cover (and data or state
    condition) as `pre`.
  * `ByteRefines.or`, `ByteRefines.mono`: two refinements of one handler at
    one byte combine under the disjunction of their preconditions; a
    refinement holds under any stronger precondition.
  * `refines_dispatchOpcode`: if the handler `handlerOf v.toNat` refines the
    byte `v` under `pre`, then `dispatchOpcode` does.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- A precondition of one opcode step: on the Go frame, the Lean context,
the Lean state and the opcode's data. -/
abbrev StepPre := EngineFrame I.State X.State → Context → ExecState → List w8 → Prop

/-- The handler `h`, called on an opcode struct holding the byte `v`,
implements the Lean `runOpcode` for `v` on every represented engine and data
satisfying `pre`, whenever `HandlerPre` holds. -/
def ByteRefines (pre : StepPre I X) (h : GoString) (v : w8) : Prop :=
  ∀ (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (name : GoString) (data : List w8),
    pre F ctx s data → HandlerPre I X F s v →
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp v name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (App (Val #(functions h [])) (Val #opp)) (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err;
        HandlerPost I X vm F ctx
          (runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec v)) s)
          err }}

/-- `vm.dispatchOpcode(op, data)`, on an opcode struct holding the byte `v`,
implements the Lean `runOpcode` for `v` on every represented engine and data
satisfying `pre`, whenever `HandlerPre` holds. -/
def DispatchRefines (pre : StepPre I X) (v : w8) : Prop :=
  ∀ (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (name : GoString) (data : List w8),
    pre F ctx s data → HandlerPre I X F s v →
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp v name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"dispatchOpcode"))
        (Val #opp)) (Val #dataSl))
    {{ (err : GoInterface), RET #err;
        HandlerPost I X vm F ctx
          (runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec v)) s)
          err }}

variable {I X}

/-- A `HandlerRefines` theorem refines each byte it handles, under its
cover. -/
theorem byteRefines_of_handlerRefines {cover : EngineFrame I.State X.State → Context → Prop}
    {h : GoString} {handles : w8 → Prop} (H : HandlerRefines I X cover h handles) {v : w8}
    (hv : handles v) : ByteRefines I X (fun F ctx _ _ => cover F ctx) h v :=
  fun vm opp dataSl F ctx s name data hpre hp =>
    H vm opp dataSl F ctx s v name data hpre hv hp

/-- A `HandlerRefinesOn` theorem refines each byte it handles, under its
cover and its data condition. -/
theorem byteRefines_of_handlerRefinesOn
    {cover : EngineFrame I.State X.State → Context → Prop} {h : GoString}
    {handles : w8 → Prop} {hdata : w8 → List w8 → Prop}
    (H : HandlerRefinesOn I X cover h handles hdata) {v : w8} (hv : handles v) :
    ByteRefines I X (fun F ctx _ d => cover F ctx ∧ hdata v d) h v :=
  fun vm opp dataSl F ctx s name data hpre hp =>
    H vm opp dataSl F ctx s v name data hpre.1 hv hpre.2 hp

/-- A `SigHandlerRefines` theorem refines each byte it handles, under its
cover and its state precondition. -/
theorem byteRefines_of_sigHandlerRefines
    {cover : EngineFrame I.State X.State → Context → Prop}
    {spre : EngineFrame I.State X.State → Context → ExecState → Prop} {h : GoString}
    {handles : w8 → Prop} (H : Sig.SigHandlerRefines I X cover spre h handles) {v : w8}
    (hv : handles v) : ByteRefines I X (fun F ctx s _ => cover F ctx ∧ spre F ctx s) h v :=
  fun vm opp dataSl F ctx s name data hpre hp =>
    H vm opp dataSl F ctx s v name data hpre.1 hpre.2 hv hp

/-- Two refinements of one handler at one byte give a refinement under the
disjunction of their preconditions. -/
theorem ByteRefines.or {p q : StepPre I X} {h : GoString} {v : w8}
    (hp : ByteRefines I X p h v) (hq : ByteRefines I X q h v) :
    ByteRefines I X (fun F ctx s d => p F ctx s d ∨ q F ctx s d) h v := by
  intro vm opp dataSl F ctx s name data hpre hh
  rcases hpre with hpre | hpre
  · exact hp vm opp dataSl F ctx s name data hpre hh
  · exact hq vm opp dataSl F ctx s name data hpre hh

/-- A refinement holds under every precondition that implies its own. -/
theorem ByteRefines.mono {p q : StepPre I X} {h : GoString} {v : w8}
    (hp : ByteRefines I X p h v) (hqp : ∀ F ctx s d, q F ctx s d → p F ctx s d) :
    ByteRefines I X q h v :=
  fun vm opp dataSl F ctx s name data hpre hh =>
    hp vm opp dataSl F ctx s name data (hqp F ctx s data hpre) hh

variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]

/-- **Dispatch refines its byte.** If the handler the switch selects for
`v`, `handlerOf v.toNat`, refines `v` under `pre`, then
`vm.dispatchOpcode(op, data)` refines `v` under `pre`. -/
theorem refines_dispatchOpcode {pre : StepPre I X} {v : w8}
    (H : ByteRefines I X pre (handlerOf v.toNat) v) : DispatchRefines I X pre v := by
  intro vm opp dataSl F ctx s name data hpre hp
  have hh := H vm opp dataSl F ctx s name data hpre hp
  have hd := wpDispatchOpcode vm opp dataSl v name
    (iprop(ownEngine I X vm F ctx s ∗ dataSl ↦*□ data))
    (fun err => HandlerPost I X vm F ctx
      (runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec v)) s) err)
    (by
      iintro %Φ ⟨⟨He, #Hd⟩, #Hop⟩ HΦ
      iapply hh $$ [$He]
      · isplitl [] <;> iassumption
      · iexact HΦ)
  iintro %Φ ⟨He, #Hop, #Hd⟩ HΦ
  iapply hd $$ [He]
  · isplitl [He]
    · isplitl [He]
      · iexact He
      · iexact Hd
    · iexact Hop
  · iexact HΦ

end

end TxscriptEngine
end Perennial
