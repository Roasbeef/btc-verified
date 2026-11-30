import Txscript.Engine.Loop.Refines
import Txscript.Engine.Sig.Go.SigHandlerMinimal

/-!
  # Per-byte accept-only refinement and the dispatch rule

  The accept-only counterparts of `Refines.lean`. `ByteRefinesStrict pre h v`
  says the handler call `h(op, data, vm)` on an opcode struct holding `v`
  meets `HandlerPostStrict` (`HandlerMinimal.lean`) for the Lean `runOpcode`
  on `Opcode.ofByte v` whenever `pre F ctx s data` and `HandlerPre` hold: a
  nil error comes with the rule's new state, and a rule failure with a
  non-nil error. `DispatchRefinesStrict pre v` is the same statement for
  `vm.dispatchOpcode(op, data)`.

  Checked claims:
  * `ByteRefines.strict`, `DispatchRefines.strict`: the exact statements give
    the accept-only ones.
  * `byteRefinesStrict_of_handlerRefinesStrict`,
    `byteRefinesStrict_of_sigHandlerRefinesStrict`: each accept-only handler
    theorem gives `ByteRefinesStrict` at every byte it handles.
  * `ByteRefinesStrict.or`, `ByteRefinesStrict.mono`: preconditions combine
    by disjunction and may be strengthened.
  * `refines_dispatchOpcode_strict`: if the handler `handlerOf v.toNat` is
    accept-only at `v` under `pre`, so is `dispatchOpcode`.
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

/-- The handler `h`, called on an opcode struct holding the byte `v`, is
accept-only for the Lean `runOpcode` on `v` on every represented engine and
data satisfying `pre`, whenever `HandlerPre` holds. -/
def ByteRefinesStrict (pre : StepPre I X) (h : GoString) (v : w8) : Prop :=
  ∀ (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (name : GoString) (data : List w8),
    pre F ctx s data → HandlerPre I X F s v →
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp v name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (App (Val #(functions h [])) (Val #opp)) (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err;
        HandlerPostStrict I X vm F ctx
          (runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec v)) s)
          err }}

/-- `vm.dispatchOpcode(op, data)`, on an opcode struct holding the byte `v`,
is accept-only for the Lean `runOpcode` on `v` on every represented engine
and data satisfying `pre`, whenever `HandlerPre` holds. -/
def DispatchRefinesStrict (pre : StepPre I X) (v : w8) : Prop :=
  ∀ (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (name : GoString) (data : List w8),
    pre F ctx s data → HandlerPre I X F s v →
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp v name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"dispatchOpcode"))
        (Val #opp)) (Val #dataSl))
    {{ (err : GoInterface), RET #err;
        HandlerPostStrict I X vm F ctx
          (runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec v)) s)
          err }}

variable {I X}

/-- An exact per-byte refinement is an accept-only one. -/
theorem ByteRefines.strict {pre : StepPre I X} {h : GoString} {v : w8}
    (H : ByteRefines I X pre h v) : ByteRefinesStrict I X pre h v := by
  intro vm opp dataSl F ctx s name data hp hh
  iintro %Φ Hpre HΦ
  iapply (H vm opp dataSl F ctx s name data hp hh) $$ [$Hpre]
  inext
  iintro %err Hpost
  iapply HΦ
  iapply handlerPost_strict I X $$ Hpost

/-- An exact dispatch refinement is an accept-only one. -/
theorem DispatchRefines.strict {pre : StepPre I X} {v : w8}
    (H : DispatchRefines I X pre v) : DispatchRefinesStrict I X pre v := by
  intro vm opp dataSl F ctx s name data hp hh
  iintro %Φ Hpre HΦ
  iapply (H vm opp dataSl F ctx s name data hp hh) $$ [$Hpre]
  inext
  iintro %err Hpost
  iapply HΦ
  iapply handlerPost_strict I X $$ Hpost

/-- A `HandlerRefinesStrict` theorem is accept-only at each byte it handles,
under its cover. -/
theorem byteRefinesStrict_of_handlerRefinesStrict
    {cover : EngineFrame I.State X.State → Context → Prop} {h : GoString}
    {handles : w8 → Prop} (H : HandlerRefinesStrict I X cover h handles) {v : w8}
    (hv : handles v) : ByteRefinesStrict I X (fun F ctx _ _ => cover F ctx) h v :=
  fun vm opp dataSl F ctx s name data hpre hp =>
    H vm opp dataSl F ctx s v name data hpre hv hp

/-- A `SigHandlerRefinesStrict` theorem is accept-only at each byte it
handles, under its cover and its state precondition. -/
theorem byteRefinesStrict_of_sigHandlerRefinesStrict
    {cover : EngineFrame I.State X.State → Context → Prop}
    {spre : EngineFrame I.State X.State → Context → ExecState → Prop} {h : GoString}
    {handles : w8 → Prop} (H : Sig.SigHandlerRefinesStrict I X cover spre h handles) {v : w8}
    (hv : handles v) :
    ByteRefinesStrict I X (fun F ctx s _ => cover F ctx ∧ spre F ctx s) h v :=
  fun vm opp dataSl F ctx s name data hpre hp =>
    H vm opp dataSl F ctx s v name data hpre.1 hpre.2 hv hp

/-- Two accept-only refinements of one handler at one byte give one under the
disjunction of their preconditions. -/
theorem ByteRefinesStrict.or {p q : StepPre I X} {h : GoString} {v : w8}
    (hp : ByteRefinesStrict I X p h v) (hq : ByteRefinesStrict I X q h v) :
    ByteRefinesStrict I X (fun F ctx s d => p F ctx s d ∨ q F ctx s d) h v := by
  intro vm opp dataSl F ctx s name data hpre hh
  rcases hpre with hpre | hpre
  · exact hp vm opp dataSl F ctx s name data hpre hh
  · exact hq vm opp dataSl F ctx s name data hpre hh

/-- An accept-only refinement holds under every precondition that implies its
own. -/
theorem ByteRefinesStrict.mono {p q : StepPre I X} {h : GoString} {v : w8}
    (hp : ByteRefinesStrict I X p h v) (hqp : ∀ F ctx s d, q F ctx s d → p F ctx s d) :
    ByteRefinesStrict I X q h v :=
  fun vm opp dataSl F ctx s name data hpre hh =>
    hp vm opp dataSl F ctx s name data (hqp F ctx s data hpre) hh

variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]

/-- **Dispatch is accept-only at its byte.** If the handler the switch
selects for `v`, `handlerOf v.toNat`, is accept-only at `v` under `pre`, then
`vm.dispatchOpcode(op, data)` is accept-only at `v` under `pre`. -/
theorem refines_dispatchOpcode_strict {pre : StepPre I X} {v : w8}
    (H : ByteRefinesStrict I X pre (handlerOf v.toNat) v) : DispatchRefinesStrict I X pre v := by
  intro vm opp dataSl F ctx s name data hpre hp
  have hh := H vm opp dataSl F ctx s name data hpre hp
  have hd := wpDispatchOpcode vm opp dataSl v name
    (iprop(ownEngine I X vm F ctx s ∗ dataSl ↦*□ data))
    (fun err => HandlerPostStrict I X vm F ctx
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
