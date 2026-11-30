import Txscript.Engine.Handler

/-!
  # What `Step` needs from the tokenizer and the extras

  `vm.Step()` calls tokenizer methods the opcode handlers never call
  (`Next`, `Data`, `Done`), reads the tokenizer's `op` field, increments
  the engine's `opcodeIdx` (held by the opaque extras) and calls
  `checkValidPC` (which reads `scripts`, also held by the extras).
  `StepRep I X` states these as hypotheses, in one place, over the abstract
  tokenizer state of `TokenizerRep` and the abstract extras of `ExtrasRep`:

  * `next`, `done`, `lastByte`, `lastData`: the Lean view of `Next()`,
    `Done()` and the last token read, and the three triples relating them to
    the Go methods (the tokenizer worker's `wpNext`, `wpDone`, `wpData` are
    of this shape for `ownTokenizer`);
  * `openOp`: after a `Next()` that read a token, the tokenizer lends out
    its `op` field, pointing at an opcode struct holding `lastByte`;
  * `next_script`: `Next()` does not change the script;
  * `openOpcodeIdx`: the extras lend out `opcodeIdx`, taking back any value;
  * `ValidPC` and `checkValidPC`: under the engine invariant that the
    running script's index names a script, `checkValidPC()` returns nil.

  This module states no theorem; `StepRepProved.lean` instantiates it from
  the tokenizer proofs and the concrete extras.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- The tokenizer and extras facts `Step` uses (module header). -/
structure StepRep (I : TokenizerRep GF) (X : ExtrasRep GF) where
  /-- `Next()`: whether a token was read, and the new state. -/
  next : I.State → Bool × I.State
  /-- `Done()`. -/
  done : I.State → Bool
  /-- The opcode byte of the last token read. -/
  lastByte : I.State → w8
  /-- The data of the last token read. -/
  lastData : I.State → List w8
  /-- `Next()` returns `next`. -/
  wpNext : ∀ (t : Loc) (st : I.State),
    {{ I.own t st }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!! go!"Next"))
        (Val #()))
    {{ RET #(next st).1; I.own t (next st).2 }}
  /-- `Done()` returns `done` and changes nothing. -/
  wpDone : ∀ (t : Loc) (st : I.State),
    {{ I.own t st }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!! go!"Done"))
        (Val #()))
    {{ RET #(done st); I.own t st }}
  /-- `Data()` returns a read-only slice of the last token's data. -/
  wpData : ∀ (t : Loc) (st : I.State),
    {{ I.own t st }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!! go!"Data"))
        (Val #()))
    {{ (d : GoSlice), RET #d; I.own t st ∗ d ↦*□ lastData st }}
  /-- After a `Next()` that read a token, the tokenizer lends out its `op`
  field, which points at an opcode struct holding that token's byte. -/
  openOp : ∀ (t : Loc) (st : I.State), (next st).1 = true →
    I.own t (next st).2 ⊢ ∃ (opp : Loc) (name : GoString),
      structFieldRef txscript.v2.ScriptTokenizer go!"op" t ↦ opp ∗
        ownOpcode opp (lastByte (next st).2) name ∗
        (structFieldRef txscript.v2.ScriptTokenizer go!"op" t ↦ opp -∗ I.own t (next st).2)
  /-- `Next()` keeps the script. -/
  next_script : ∀ st : I.State, I.script (next st).2 = I.script st
  /-- The extras lend out `opcodeIdx` and take back any value. -/
  openOpcodeIdx : ∀ (vm : Loc) (m : EngineMode) (st : X.State),
    X.own vm m st ⊢ ∃ w : w64, structFieldRef txscript.v2.Engine go!"opcodeIdx" vm ↦ w ∗
      (∀ w' : w64, structFieldRef txscript.v2.Engine go!"opcodeIdx" vm ↦ w' -∗ X.own vm m st)
  /-- The engine invariant that the running script's index names a script. -/
  ValidPC : EngineMode → X.State → Prop
  /-- Under `ValidPC`, `checkValidPC()` returns nil and changes nothing. -/
  checkValidPC : ∀ (vm : Loc) (m : EngineMode) (st : X.State), ValidPC m st →
    {{ ownMode vm m ∗ X.own vm m st }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"checkValidPC"))
        (Val #()))
    {{ RET #interface.nil; ownMode vm m ∗ X.own vm m st }}

end

end TxscriptEngine
end Perennial
