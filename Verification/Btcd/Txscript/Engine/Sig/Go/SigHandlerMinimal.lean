import Txscript.Engine.Sig.Go.RefinesCheckSig
import Txscript.Engine.HandlerMinimal

/-!
  # The accept-only template with a state precondition

  `SigHandlerRefines` (`RefinesCheckSig.lean`) is `HandlerRefines` with a
  precondition on the Lean state. `SigHandlerRefinesStrict` is the same
  with the accept-only post `HandlerPostStrict` (`HandlerMinimal.lean`): a
  nil error comes with the rule's new state, and a rule failure with a
  non-nil error.

  Checked claims:
  * `SigHandlerRefines.strict`: a `SigHandlerRefines` theorem gives
    `SigHandlerRefinesStrict` under the same cover and precondition.
  * `HandlerRefinesStrict.toSig`: a `HandlerRefinesStrict` theorem is a
    `SigHandlerRefinesStrict` theorem under any state precondition.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- `HandlerRefinesStrict` with a precondition on the Lean state: on every
represented engine satisfying `cover` whose state satisfies `pre`, the
handler returns nil only with the rule's new state and a non-nil error
whenever the rule fails. -/
def SigHandlerRefinesStrict (cover : EngineFrame I.State X.State → Context → Prop)
    (pre : EngineFrame I.State X.State → Context → ExecState → Prop) (h : GoString)
    (handles : w8 → Prop) : Prop :=
  ∀ (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (value : w8) (name : GoString) (data : List w8),
    cover F ctx → pre F ctx s → handles value → HandlerPre I X F s value →
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp value name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (App (Val #(functions h [])) (Val #opp)) (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err;
        HandlerPostStrict I X vm F ctx
          (runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec value)) s)
          err }}

variable {I X}

/-- A `SigHandlerRefines` theorem is accept-only under the same cover and
precondition. -/
theorem SigHandlerRefines.strict {cover : EngineFrame I.State X.State → Context → Prop}
    {pre : EngineFrame I.State X.State → Context → ExecState → Prop} {h : GoString}
    {handles : w8 → Prop} (H : SigHandlerRefines I X cover pre h handles) :
    SigHandlerRefinesStrict I X cover pre h handles := by
  intro vm opp dataSl F ctx s value name data hcov hp hv hpre
  iintro %Φ Hpre HΦ
  iapply (H vm opp dataSl F ctx s value name data hcov hp hv hpre) $$ [$Hpre]
  inext
  iintro %err Hpost
  iapply HΦ
  iapply handlerPost_strict I X $$ Hpost

/-- An accept-only theorem without a state precondition is one under any
state precondition. -/
theorem HandlerRefinesStrict.toSig {cover : EngineFrame I.State X.State → Context → Prop}
    {h : GoString} {handles : w8 → Prop} (H : HandlerRefinesStrict I X cover h handles)
    (pre : EngineFrame I.State X.State → Context → ExecState → Prop) :
    SigHandlerRefinesStrict I X cover pre h handles :=
  fun vm opp dataSl F ctx s value name data hcov _ hv hpre =>
    H vm opp dataSl F ctx s value name data hcov hv hpre

end

end Sig
end TxscriptEngine
end Perennial
