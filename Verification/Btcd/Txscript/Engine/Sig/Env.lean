import Txscript.Engine.Flags

/-!
  # The engine fields the signature opcodes read

  The Go-order models of the signature opcodes take the engine's fixed
  fields as one `SigEnv` and its mutable fields as the Lean `ExecState`
  itself (`ownEngine` relates them field by field: `dstack ↦ stack`,
  `numOps ↦ opCount`, `lastCodeSep`/`taprootCtx.codeSepPos ↦
  codeSeparator`, `taprootCtx.sigOpsBudget ↦ validationWeight`).

  `SigEnv` holds what the five handlers read and never write: the flag word
  (`vm.flags`), the data stack's MINIMALDATA flag (`dstack.verifyMinimalData`),
  the three mode tests the handlers branch on (`vm.witnessProgram == nil`,
  `vm.isWitnessVersionActive(0)`, `vm.taprootCtx != nil`) and the running
  script (`vm.scripts[vm.scriptIdx]`). `subScript` is `vm.subScript()`,
  `scripts[scriptIdx][lastCodeSep:]`; `codeSepPos` is
  `vm.taprootCtx.codeSepPos`, both read through the `ownCodeSep`
  correspondence.

  ## The mode correspondence

  btcd selects the signature rules from the three mode tests, the Lean rule
  from `ctx.sigVersion`. `SigEnv.ModeAgrees env v` says the tests give the
  rule set `v`: legacy has no witness program and no taproot context;
  witness v0 has an active version 0 program and no taproot context;
  tapscript has a taproot context and a program that is not version 0. This
  is the analogue of `IfModeAgrees` for `OP_IF`: `EngineMode.sigVersion`
  calls the scriptSig and scriptPubKey of a witness spend `base` while the
  mode tests see the witness program, so the precondition holds for the
  scripts a spend's signature opcodes run in and must be discharged by the
  spend-mode proof for the others.

  Checked claims:
  * `subScript_eq_scriptCode`: `vm.subScript()` read through `ownCodeSep` is
    the Lean rule's `scriptCode`.
  * `codeSepPos_eq_codeSeparatorPosition`: the taproot context's
    `codeSepPos` read through `ownCodeSep` is the Lean rule's
    `codeSeparatorPosition`.
  * `ModeAgrees.base`, `ModeAgrees.witnessV0`, `ModeAgrees.tapscript`: the
    three mode tests each rule set implies.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcVerified.Script (Context ExecState SigVersion)

/-- The engine fields the signature opcodes read and never write (module
header). -/
structure SigEnv where
  /-- `vm.flags`. -/
  flags : BitVec 32
  /-- `vm.dstack.verifyMinimalData`, which `PopInt` passes to
  `MakeScriptNum`. -/
  dstackMinimal : Bool
  /-- `vm.witnessProgram == nil`. -/
  witnessProgramNil : Bool
  /-- `vm.isWitnessVersionActive(0)`: a version 0 witness program. -/
  witnessV0Active : Bool
  /-- `vm.taprootCtx != nil`. -/
  taprootActive : Bool
  /-- The running script, `vm.scripts[vm.scriptIdx]`. -/
  script : List UInt8

namespace SigEnv

/-- `vm.hasFlag(f)`. -/
def hasFlag (env : SigEnv) (f : BitVec 32) : Bool := hasFlagBit env.flags f

/-- `vm.lastCodeSep`, read through `ownCodeSep`: the byte after the last
executed `OP_CODESEPARATOR`, or `0`. -/
def lastCodeSep (s : ExecState) : Nat := (s.codeSeparator.map (·.byteAfter)).getD 0

/-- `vm.subScript()`: the running script from `lastCodeSep` on. -/
def subScript (env : SigEnv) (s : ExecState) : List UInt8 := env.script.drop (lastCodeSep s)

/-- `vm.taprootCtx.codeSepPos`, read through `ownCodeSep`: the opcode
position of the last executed tapscript `OP_CODESEPARATOR`, or
`0xFFFFFFFF` (`blankCodeSepValue`). -/
def codeSepPos (s : ExecState) : UInt32 := (s.codeSeparator.bind (·.tapPosition)).getD 0xFFFFFFFF

/-- The mode tests give the rule set `v` (module header). -/
def ModeAgrees (env : SigEnv) : SigVersion → Prop
  | .base => env.witnessProgramNil = true ∧ env.witnessV0Active = false ∧
      env.taprootActive = false
  | .witnessV0 => env.witnessProgramNil = false ∧ env.witnessV0Active = true ∧
      env.taprootActive = false
  | .tapscript => env.witnessProgramNil = false ∧ env.witnessV0Active = false ∧
      env.taprootActive = true

/-- Under the legacy rules there is no witness program, no version 0
program and no taproot context. -/
theorem ModeAgrees.base {env : SigEnv} (h : env.ModeAgrees .base) :
    env.witnessProgramNil = true ∧ env.witnessV0Active = false ∧ env.taprootActive = false := h

/-- Under the witness v0 rules there is a version 0 witness program and no
taproot context. -/
theorem ModeAgrees.witnessV0 {env : SigEnv} (h : env.ModeAgrees .witnessV0) :
    env.witnessProgramNil = false ∧ env.witnessV0Active = true ∧ env.taprootActive = false := h

/-- Under the tapscript rules there is a witness program that is not
version 0, and a taproot context. -/
theorem ModeAgrees.tapscript {env : SigEnv} (h : env.ModeAgrees .tapscript) :
    env.witnessProgramNil = false ∧ env.witnessV0Active = false ∧ env.taprootActive = true := h

end SigEnv

/-- `vm.subScript()` read through `ownCodeSep` is the Lean rule's script code
whenever the running script is the context's. -/
theorem subScript_eq_scriptCode (env : SigEnv) (ctx : Context) (s : ExecState)
    (h : env.script = ctx.script) :
    env.subScript s = _root_.BtcVerified.Script.Interpreter.scriptCode ctx s := by
  simp [SigEnv.subScript, SigEnv.lastCodeSep, _root_.BtcVerified.Script.Interpreter.scriptCode, h]

/-- The taproot context's `codeSepPos` read through `ownCodeSep` is the Lean
rule's code-separator position. -/
theorem codeSepPos_eq_codeSeparatorPosition (s : ExecState) :
    SigEnv.codeSepPos s = _root_.BtcVerified.Script.Interpreter.codeSeparatorPosition s := rfl

end Sig
end TxscriptEngine
end Perennial
