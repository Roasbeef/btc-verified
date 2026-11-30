import Txscript.Engine.Handler

/-!
  # The accept-only handler template

  `HandlerRefines` (`Handler.lean`) pins the verdict both ways: the handler
  returns nil exactly when the Lean `runOpcode` succeeds. The Lean rule
  models every policy flag as off; with btcd's MINIMALDATA bit set, the data
  stack decodes numbers with `MakeScriptNum(…, true, …)`, which also requires
  a minimal encoding. Such a handler is stated with the weaker template
  `HandlerRefinesStrict`: a nil error means the Lean rule succeeds and the
  engine represents its new state; a Lean failure means a non-nil error. A
  non-nil error on a Lean success is allowed.

  `HandlerPostStrict r err` is that postcondition. `HandlerPost` implies it,
  so every `HandlerRefines` theorem is a `HandlerRefinesStrict` theorem
  (`HandlerRefines.strict`), and two strict theorems under two covers
  combine under their disjunction (`HandlerRefinesStrict.or`).

  Checked claims:
  * `handlerPost_strict`: `HandlerPost r err` entails `HandlerPostStrict r err`.
  * `handlerPostStrict_ok`, `handlerPostStrict_error`: the post on a Lean
    success and on a Lean failure.
  * `handlerPostStrict_of_error`: a non-nil error with some represented
    state meets the post, whatever the Lean result.
  * `HandlerRefines.strict`: a `HandlerRefines` theorem gives
    `HandlerRefinesStrict` under the same cover.
  * `HandlerRefinesStrict.or`, `HandlerRefinesStrict.mono`: covers combine
    by disjunction and may be strengthened.
  * `HandlerRefinesStrict.of_minimal`: a `HandlerRefines` theorem under
    `dstackMinimal = false` and a `HandlerRefinesStrict` theorem under
    `dstackMinimal = true` give `HandlerRefinesStrict` under the cover `True`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- What an accept-only handler leaves: on a Lean success either the nil
error and the engine representing the new state, or a non-nil error and the
engine representing some state; on a Lean failure a non-nil error and some
state. The frame is the same throughout. -/
noncomputable def HandlerPostStrict (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (r : Except ScriptError ExecState) (err : GoInterface) : IProp GF :=
  match r with
  | .ok s' => iprop((⌜err = interface.nil⌝ ∗ ownEngine I X vm F ctx s') ∨
      (⌜err ≠ interface.nil⌝ ∗ ∃ s'', ownEngine I X vm F ctx s''))
  | .error _ => iprop(⌜err ≠ interface.nil⌝ ∗ ∃ s', ownEngine I X vm F ctx s')

/-- **The accept-only template.** The Go handler `h`, called on an opcode
whose byte satisfies `handles`, on every represented engine satisfying
`cover`, returns nil only when the Lean `runOpcode` succeeds, the engine
then representing the Lean result, and returns a non-nil error whenever the
Lean `runOpcode` fails. -/
def HandlerRefinesStrict (cover : EngineFrame I.State X.State → Context → Prop) (h : GoString)
    (handles : w8 → Prop) : Prop :=
  ∀ (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (value : w8) (name : GoString) (data : List w8),
    cover F ctx → handles value → HandlerPre I X F s value →
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp value name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (App (Val #(functions h [])) (Val #opp)) (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err;
        HandlerPostStrict I X vm F ctx
          (runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec value)) s)
          err }}

/-- The exact postcondition entails the accept-only one. -/
theorem handlerPost_strict (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (r : Except ScriptError ExecState) (err : GoInterface) :
    HandlerPost I X vm F ctx r err ⊢ HandlerPostStrict I X vm F ctx r err := by
  cases r with
  | ok s' =>
    rw [handlerPost_ok]
    iintro H
    unfold HandlerPostStrict
    ileft
    iexact H
  | error e =>
    rw [handlerPost_error]
    iintro H
    unfold HandlerPostStrict
    iexact H

/-- On a Lean success, the accept-only post is the nil error with the new
state, or a non-nil error with some state. -/
theorem handlerPostStrict_ok (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (s' : ExecState) (err : GoInterface) :
    HandlerPostStrict I X vm F ctx (.ok s') err =
      iprop((⌜err = interface.nil⌝ ∗ ownEngine I X vm F ctx s') ∨
        (⌜err ≠ interface.nil⌝ ∗ ∃ s'', ownEngine I X vm F ctx s'')) := rfl

/-- On a Lean failure, the accept-only post is a non-nil error with some
state. -/
theorem handlerPostStrict_error (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (e : ScriptError) (err : GoInterface) :
    HandlerPostStrict I X vm F ctx (.error e) err =
      iprop(⌜err ≠ interface.nil⌝ ∗ ∃ s', ownEngine I X vm F ctx s') := rfl

/-- A non-nil error with the engine representing some state meets the
accept-only post, whatever the Lean result. -/
theorem handlerPostStrict_of_error (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (r : Except ScriptError ExecState) (err : GoInterface) :
    iprop(⌜err ≠ interface.nil⌝ ∗ ∃ s', ownEngine I X vm F ctx s') ⊢
      HandlerPostStrict I X vm F ctx r err := by
  cases r with
  | ok s' =>
    rw [handlerPostStrict_ok]
    iintro H
    iright
    iexact H
  | error e =>
    rw [handlerPostStrict_error]

variable {I X}

/-- A handler that refines the Lean rule under `cover` is accept-only under
`cover`. -/
theorem HandlerRefines.strict {cover : EngineFrame I.State X.State → Context → Prop}
    {h : GoString} {handles : w8 → Prop} (H : HandlerRefines I X cover h handles) :
    HandlerRefinesStrict I X cover h handles := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  iintro %Φ Hpre HΦ
  iapply (H vm opp dataSl F ctx s value name data hcov hv hpre) $$ [$Hpre]
  inext
  iintro %err Hpost
  iapply HΦ
  iapply handlerPost_strict I X $$ Hpost

/-- Two accept-only theorems for one handler give an accept-only theorem
under the disjunction of their covers. -/
theorem HandlerRefinesStrict.or {c₁ c₂ : EngineFrame I.State X.State → Context → Prop}
    {h : GoString} {handles : w8 → Prop}
    (H₁ : HandlerRefinesStrict I X c₁ h handles) (H₂ : HandlerRefinesStrict I X c₂ h handles) :
    HandlerRefinesStrict I X (fun F ctx => c₁ F ctx ∨ c₂ F ctx) h handles := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  rcases hcov with hcov | hcov
  · exact H₁ vm opp dataSl F ctx s value name data hcov hv hpre
  · exact H₂ vm opp dataSl F ctx s value name data hcov hv hpre

/-- An accept-only theorem holds under every cover that implies its own. -/
theorem HandlerRefinesStrict.mono {c₁ c₂ : EngineFrame I.State X.State → Context → Prop}
    {h : GoString} {handles : w8 → Prop} (H : HandlerRefinesStrict I X c₁ h handles)
    (hc : ∀ F ctx, c₂ F ctx → c₁ F ctx) : HandlerRefinesStrict I X c₂ h handles :=
  fun vm opp dataSl F ctx s value name data hcov hv hpre =>
    H vm opp dataSl F ctx s value name data (hc F ctx hcov) hv hpre

/-- A handler that refines the Lean rule with the data stack's minimal flag
clear and is accept-only with it set is accept-only under the cover `True`. -/
theorem HandlerRefinesStrict.of_minimal {h : GoString} {handles : w8 → Prop}
    (Hoff : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) h handles)
    (Hon : HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true) h handles) :
    HandlerRefinesStrict I X (fun _ _ => True) h handles :=
  (HandlerRefinesStrict.or Hoff.strict Hon).mono (fun F _ _ => by
    cases F.mode.dstackMinimal
    · exact Or.inl rfl
    · exact Or.inr rfl)

end

end TxscriptEngine
end Perennial
