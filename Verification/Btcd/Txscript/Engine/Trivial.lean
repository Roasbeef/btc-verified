import Txscript.Engine.Helpers
import TxscriptScriptNum

/-!
  # Trivial handlers: NOPs, `OP_RETURN`, disabled, reserved and invalid opcodes

  Four handlers always fail: `opcodeDisabled` (the fifteen disabled
  opcodes), `opcodeReserved` (`OP_RESERVED`, `OP_VER`, `OP_VERIF`,
  `OP_VERNOTIF`, `OP_RESERVED1`, `OP_RESERVED2`), `opcodeInvalid` (the bytes
  from `0xbb`) and `opcodeReturn`. Each builds a `scriptError` and touches
  no engine field; `refines_of_error` lifts such a handler. The Lean rule
  fails on the same bytes: `disabled`, `invalid`, `verIf` (badOpcode in an
  executing and in a skipped branch alike) and `opReturn`.

  `executeOpcode` rejects the disabled opcodes and `OP_VERIF`/`OP_VERNOTIF`
  before dispatch (`engine.go:522-532`), so `opcodeDisabled`, and
  `opcodeReserved` on those two bytes, are unreachable through `Execute`;
  the theorems hold regardless.

  `opcodeNop` serves `OP_NOP` and the upgradable NOPs (`OP_NOP1`,
  `OP_NOP4`–`OP_NOP10`). On an upgradable NOP it fails when
  `ScriptDiscourageUpgradableNops` is set; that bit is policy, and the
  theorem assumes it clear (`PolicyOff` implies this). On `OP_NOP` the
  bit is never read.

  Snapshot bodies unfolded: `opcodeDisabled`, `opcodeReserved`,
  `opcodeInvalid`, `opcodeReturn`, `opcodeNop` (`Opcode.lean`),
  `scriptError`, `Engine.hasFlag`.

  Checked claims:
  * `refines_of_error`: a handler that always returns a non-nil error, on
    bytes where the Lean `runOpcode` always fails, refines them.
  * `refines_opcodeDisabled`, `refines_opcodeReserved`,
    `refines_opcodeInvalid`, `refines_opcodeReturn`: for every flag word.
  * `refines_opcodeNop`: `OP_NOP` and the upgradable NOPs, with
    `ScriptDiscourageUpgradableNops` clear.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute conditional)

namespace TxscriptEngine

/-- In a call btcd makes, the Lean `runOpcode` fails on an opcode whose
execution fails, if it is not conditional. -/
theorem runOpcode_error_of_execute {ctx : Context} {data : List UInt8} {nextByte : Nat}
    {op : Opcode} {s : ExecState} {e : ScriptError}
    (hr : s.conditions.all id = true ∨ op.isConditional = true) (hc : op.isConditional = false)
    (he : execute ctx data nextByte op s = .error e) :
    ∃ e, runOpcode ctx data nextByte op s = .error e :=
  ⟨e, by rw [runOpcode_of_executing (runOpcode_of_not_conditional hr hc), he]⟩

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable (I : TokenizerRep GF) (X : ExtrasRep GF)

omit [GooseSemantics] [GooseInterp] in
/-- A `scriptError` converted to `error` is not nil. -/
theorem scriptErrorValue_ne_nil (code : w64) (d : GoString) :
    interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk code d) ≠ interface.nil := by
  simp [interface.mkOk]

omit [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
  [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl] in
/-- **Always-failing handlers.** A handler that, given only its opcode
struct, returns a non-nil error, refines every byte on which the Lean
`runOpcode` fails whenever btcd would call it. -/
theorem refines_of_error {h : GoString} {handles : w8 → Prop}
    (hh : ∀ (vm opp : Loc) (dataSl : GoSlice) (value : w8) (name : GoString), handles value →
      {{ (ownOpcode opp value name : IProp GF) }}
        (App (App (App (Val #(functions h [])) (Val #opp)) (Val #dataSl)) (Val #vm))
      {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ }})
    (hexec : ∀ v, handles v → ∀ ctx data nextByte s,
      (s.conditions.all id = true ∨ (Opcode.ofByte (UInt8.ofBitVec v)).isConditional = true) →
      ∃ e, runOpcode ctx data nextByte (Opcode.ofByte (UInt8.ofBitVec v)) s = .error e) :
    HandlerRefines I X (fun _ _ => True) h handles := by
  intro vm opp dataSl F ctx s value name data _ hv hpre
  obtain ⟨e, he⟩ := hexec value hv ctx (toU8 data) (I.offset F.tok) s hpre.reachable
  rw [he]
  iintro %Φ ⟨Heng, #Hop, #Hdata⟩ HΦ
  iapply (hh vm opp dataSl value name hv) $$ [$Hop]
  inext
  iintro %err %Herr
  iapply HΦ
  rw [handlerPost_error]
  isplitr
  · ipureintro; exact Herr
  · iexists s; iexact Heng

/-- `opcodeDisabled` always returns a non-nil error. -/
theorem wpOpcodeDisabled [txscript.v2.opcode.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeDisabled [] txscript.v2.opcodeDisabled.impl]
    (vm opp : Loc) (dataSl : GoSlice) (value : w8) (name : GoString) :
    {{ (ownOpcode opp value name : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeDisabled [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ }} := by
  wp_start as #Hop
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hn⟩
  wp_auto
  simp only [txscript.v2.ErrDisabledOpcode]
  wp_apply wpScriptError
  iapply HΦ
  ipureintro; exact scriptErrorValue_ne_nil _ _

/-- `opcodeReserved` always returns a non-nil error. -/
theorem wpOpcodeReserved [txscript.v2.opcode.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeReserved [] txscript.v2.opcodeReserved.impl]
    (vm opp : Loc) (dataSl : GoSlice) (value : w8) (name : GoString) :
    {{ (ownOpcode opp value name : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeReserved [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ }} := by
  wp_start as #Hop
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hn⟩
  wp_auto
  simp only [txscript.v2.ErrReservedOpcode]
  wp_apply wpScriptError
  iapply HΦ
  ipureintro; exact scriptErrorValue_ne_nil _ _

/-- `opcodeInvalid` always returns a non-nil error. -/
theorem wpOpcodeInvalid [txscript.v2.opcode.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeInvalid [] txscript.v2.opcodeInvalid.impl]
    (vm opp : Loc) (dataSl : GoSlice) (value : w8) (name : GoString) :
    {{ (ownOpcode opp value name : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeInvalid [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ }} := by
  wp_start as #Hop
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hn⟩
  wp_auto
  simp only [txscript.v2.ErrReservedOpcode]
  wp_apply wpScriptError
  iapply HΦ
  ipureintro; exact scriptErrorValue_ne_nil _ _

/-- `opcodeReturn` always returns a non-nil error. -/
theorem wpOpcodeReturn [txscript.v2.opcode.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeReturn [] txscript.v2.opcodeReturn.impl]
    (vm opp : Loc) (dataSl : GoSlice) (value : w8) (name : GoString) :
    {{ (ownOpcode opp value name : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeReturn [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ }} := by
  wp_start as #Hop
  wp_auto
  simp only [txscript.v2.ErrEarlyReturn]
  wp_apply wpScriptError
  iapply HΦ
  ipureintro; exact scriptErrorValue_ne_nil _ _

/-- `opcodeDisabled` refines the disabled opcodes for every flag word. -/
theorem refines_opcodeDisabled [txscript.v2.opcode.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeDisabled [] txscript.v2.opcodeDisabled.impl] :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeDisabled
      (fun v => Opcode.ofByte (UInt8.ofBitVec v) = .disabled) :=
  refines_of_error I X (fun vm opp dataSl value name _ => wpOpcodeDisabled vm opp dataSl value name)
    (by intro v hv ctx data nextByte s hr; rw [hv] at hr ⊢
        exact runOpcode_error_of_execute hr rfl rfl)

/-- `opcodeReserved` refines `OP_RESERVED`, `OP_VER`, `OP_VERIF`,
`OP_VERNOTIF`, `OP_RESERVED1` and `OP_RESERVED2` (the Lean `invalid` and
`verIf` bytes it is called on) for every flag word. -/
theorem refines_opcodeReserved [txscript.v2.opcode.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeReserved [] txscript.v2.opcodeReserved.impl] :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeReserved
      (fun v => Opcode.ofByte (UInt8.ofBitVec v) = .invalid ∨
        Opcode.ofByte (UInt8.ofBitVec v) = .verIf) :=
  refines_of_error I X (fun vm opp dataSl value name _ => wpOpcodeReserved vm opp dataSl value name)
    (by
      intro v hv ctx data nextByte s hr
      rcases hv with hv | hv <;> rw [hv] at hr ⊢
      · exact runOpcode_error_of_execute hr rfl rfl
      · unfold runOpcode
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩)

/-- `opcodeInvalid` refines the undefined bytes (`0xbb` and above) for every
flag word. -/
theorem refines_opcodeInvalid [txscript.v2.opcode.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeInvalid [] txscript.v2.opcodeInvalid.impl] :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeInvalid
      (fun v => Opcode.ofByte (UInt8.ofBitVec v) = .invalid) :=
  refines_of_error I X (fun vm opp dataSl value name _ => wpOpcodeInvalid vm opp dataSl value name)
    (by intro v hv ctx data nextByte s hr; rw [hv] at hr ⊢
        exact runOpcode_error_of_execute hr rfl rfl)

/-- `opcodeReturn` refines `OP_RETURN` (`0x6a`) for every flag word. -/
theorem refines_opcodeReturn [txscript.v2.opcode.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeReturn [] txscript.v2.opcodeReturn.impl] :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeReturn (· = W8 0x6a) :=
  refines_of_error I X (fun vm opp dataSl value name _ => wpOpcodeReturn vm opp dataSl value name)
    (by
      intro v hv ctx data nextByte s hr; subst hv
      rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0x6a)) = .opReturn by decide] at hr ⊢
      exact runOpcode_error_of_execute hr rfl rfl)

omit [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
  [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl] in
/-- `opcodeNop` refines `OP_NOP` and the upgradable NOPs with
`ScriptDiscourageUpgradableNops` clear. -/
theorem refines_opcodeNop [txscript.v2.opcode.TypeAssumptions]
    [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeNop [] txscript.v2.opcodeNop.impl] :
    HandlerRefines I X
      (fun F _ => hasFlagBit F.mode.flags flagDiscourageUpgradableNops = false)
      txscript.v2.opcodeNop
      (fun v => Opcode.ofByte (UInt8.ofBitVec v) = .nop ∨
        Opcode.ofByte (UInt8.ofBitVec v) = .upgradableNop) := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  have hexec := runOpcode_of_not_conditional hpre.reachable
    (by rcases hv with h | h <;> rw [h] <;> rfl)
  have hok : runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec value)) s =
      .ok s := by
    rw [runOpcode_of_executing hexec]; rcases hv with h | h <;> rw [h] <;> rfl
  rw [hok]
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_mode I X vm F ctx s $$ Heng with ⟨Hm, %Hrel, Hclose⟩
  unfold ownMode
  icases Hm with ⟨Hf, Hm⟩
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hn⟩
  wp_auto
  -- The `switch` tests the byte against the eight upgradable NOPs one by one.
  repeat' wp_if_destruct
  all_goals first
    | (simp only [txscript.v2.ScriptDiscourageUpgradableNops]
       wp_apply wpHasFlag vm F.mode.flags (W32 4) $$ [$Hf] as Hf
       rw [show hasFlagBit F.mode.flags (W32 4) = false from hcov]
       wp_auto
       iapply HΦ
       rw [handlerPost_ok]
       isplitr
       · ipureintro; rfl
       · iapply Hclose
         iframe)
    | (iapply HΦ
       rw [handlerPost_ok]
       isplitr
       · ipureintro; rfl
       · iapply Hclose
         iframe)

end

end TxscriptEngine
end Perennial
