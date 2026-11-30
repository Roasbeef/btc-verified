import Txscript.Engine.Loop.ExecLoopState

/-!
  # The engine between two scripts

  After its `switch` on the finished script, `Step` skips an empty next
  script, resets `lastCodeSep`, stops when no script is left, and otherwise
  makes a tokenizer for the next script. `ownBetween` is the engine at that
  point, and `Between` the pure facts that make the rest of `Step` produce
  `EndPost`: the next script index `skipIdx`, and either the final verdict
  (`CheckErrorCondition(true)`'s decision) or the facts of the next stage
  (`NextOK`).

  `reindex ex k script` is the extras with the signature view moved to the
  running script `scripts[k]`; `nextFrame` the frame of the next stage.

  Checked claims:
  * `ownExtras_reindex`: the concrete extras for one script index give the
    extras for any other index whose script bytes `ownScripts` holds.
  * `ownExtras_scripts`, `ownExtras_saved`, `ownExtras_setScripts`,
    `ownExtras_must`: the concrete extras lend out `scripts`,
    `savedFirstStack` and `mustSucceed`, and close around the values `Step`
    writes.
  * `w64_eq_of_sint`: a word whose signed value is a small natural number is
    that number.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState ownTokenizer isOpcodeTable)
open _root_.BtcVerified.Script (Context ExecState SpendContext)
open _root_.BtcVerified.Script.Interpreter (run)

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState ownExtras extrasRep tokenizerRep ownElements extrasChecker)

/-- The index of the next script to run: one more past an empty script. -/
def skipIdx (BL : List (List UInt8)) (i : Nat) : Nat :=
  if BL[i]? = some [] then i + 1 else i

/-- The extras with the signature view moved to `scripts[k]` holding
`script`. -/
def reindex [GooseExts] (ex : ExtrasState) (k : Nat) (script : List UInt8) : ExtrasState :=
  { ex with
    sig := { ex.sig with
      script := ex.sig.scriptList[k]?.getD slice.nil
      scriptBytes := ofU8 script } }

/-- The frame of the stage that runs `scripts[k] = script`. -/
def nextFrame [GooseExts] (m : EngineMode) (ex : ExtrasState) (k : Nat) (script : List UInt8) :
    EngineFrame TokenizerState ExtrasState :=
  ⟨{ m with scriptIdx := W64 k }, TokenizerState.init (W16 0) (ofU8 script), reindex ex k script⟩

/-- The facts of the next stage (module header). -/
structure NextOK [GooseExts] (P : SpendParams) (sc : SpendContext) (m : EngineMode)
    (ex : ExtrasState) (s : ExecState) (BL : List (List UInt8)) (items : List (List w8))
    (k : Nat) (stage : Stage) (ctx : Context) (script : List UInt8)
    (stInit : List (List UInt8)) (wInit : Int) : Prop where
  /-- The next script. -/
  scriptAt : BL[k]? = some script
  /-- The context runs it. -/
  ctxScript : ctx.script = script
  /-- It is not empty. -/
  nonempty : script ≠ []
  /-- The engine's Lean state is the stage's initial state, up to the code
  separator `Step` resets. -/
  stack : s.stack = stInit
  alt : s.altStack = []
  cond : s.conditions = []
  ops : s.opCount = 0
  weight : m.taprootCtx ≠ null → s.validationWeight = wInit
  /-- With a taproot context no code separator is recorded. -/
  codeSep : m.taprootCtx ≠ null → s.codeSeparator = none
  /-- The stage's facts. -/
  rel : StageRel P stage (nextFrame m ex k script) ctx BL stInit wInit
  /-- The verdict is the stage's continuation of the run of its script. -/
  verdict : P.verdict = stage.cont P (run ctx script (ExecState.initial stInit wInit))
  /-- The initial state satisfies `StepInv`. -/
  stackSize : stInit.length ≤ 1000
  /-- The initial weight satisfies `StepInv`. -/
  budget : -2 ^ 31 + 50 ≤ wInit
  /-- The script is short. -/
  scriptShort : script.length < 2 ^ 31
  /-- The script tokenizes. -/
  tokenizes : (_root_.BtcVerified.Script.Token.tokenize script).isSome = true
  /-- The context's flags are the mode's. -/
  flags : ctx.flags = flagsOf m.flags
  /-- The context's signature version is the next mode's. -/
  sigVersion : ctx.sigVersion = (nextFrame m ex k script).mode.sigVersion
  /-- The data stack's minimal-data flag is the flag word's. -/
  dmin : m.dstackMinimal = hasFlagBit m.flags flagMinimalData
  /-- The extras implement the context's checker. -/
  checker : extrasChecker sc ex ctx.checker
  /-- The saved stack. -/
  saved : SavedRel P stage items

/-- The pure facts between two scripts (module header). -/
def Between [GooseExts] (P : SpendParams) (sc : SpendContext) (m : EngineMode)
    (ex : ExtrasState) (s : ExecState) (BL : List (List UInt8)) (items : List (List w8)) :
    Prop :=
  0 ≤ sint.Z m.scriptIdx ∧ (sint.Z m.scriptIdx).toNat ≤ BL.length ∧ BL.length ≤ 4 ∧
    (BL.length ≤ skipIdx BL (sint.Z m.scriptIdx).toNat →
      P.verdict = checkErrorB { m with scriptIdx := W64 (skipIdx BL (sint.Z m.scriptIdx).toNat) }
        (W64 BL.length) ex.mustSucceed true s.stack ∧ s.stack.length < 2 ^ 31) ∧
    (skipIdx BL (sint.Z m.scriptIdx).toNat < BL.length →
      ∃ stage ctx script stInit wInit,
        NextOK P sc m ex s BL items (skipIdx BL (sint.Z m.scriptIdx).toNat) stage ctx script
          stInit wInit)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]

/-- **The engine between two scripts** (module header). -/
noncomputable def ownBetween (P : SpendParams) (sc : SpendContext) (vm tbl : Loc)
    (m : EngineMode) (j : w64) (ex : ExtrasState) (s : ExecState) (BL : List (List UInt8))
    (items : List (List w8)) : IProp GF :=
  iprop(ownEngineAt sc vm m j ex s ∗ ownSliceCap GoSlice ex.sig.scripts (DFrac.own 1) ∗
    ownScripts ex.sig.scriptList BL ∗ ownElements ex.saved items ∗ isOpcodeTable tbl ∗
    ⌜tokenizerRef vm ≠ null ∧ Between P sc m ex s BL items⌝)

/-- The concrete extras for one script index give the extras for any other
index `k < 4` whose script bytes `ownScripts` holds. -/
theorem ownExtras_reindex (sc : SpendContext) (vm : Loc) (m : EngineMode) (j : w64)
    (ex : ExtrasState) (BL : List (List UInt8)) (k : Nat) (script : List UInt8)
    (hk : BL[k]? = some script) (hk4 : k < 4) :
    ownExtras GF sc vm { m with scriptIdx := j } ex ∗ ownScripts ex.sig.scriptList BL ⊢
      ownExtras GF sc vm { m with scriptIdx := W64 k } (reindex ex k script) := by
  iintro ⟨Hx, #Hsc⟩
  unfold ownScripts
  icases Hsc with ⟨%Hlen, #Hall⟩
  have hkl : k < ex.sig.scriptList.length := by
    rw [Hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨sl, hsl⟩ : ∃ sl, ex.sig.scriptList[k]? = some sl :=
    ⟨_, List.getElem?_eq_getElem hkl⟩
  ihave #Hk := BigSepL.bigSepL_lookup (Φ := fun _ x => (x.1 ↦*□ ofU8 x.2 : IProp GF))
    (i := k) (x := (sl, script)) (by simp [List.getElem?_zip_eq_some, hsl, hk]) $$ Hall
  unfold ownExtras
  icases Hx with ⟨#Hs, Hscr, #Hl, #Htx, #Hpo, #Hhc, #Htap, Hrest, %Hf⟩
  unfold ownSigView
  icases Hs with ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, %H8, #H9⟩
  have hkz : (sint.Z (W64 (k : Int))).toNat = k := by
    interval_cases k <;> rfl
  simp only [reindex, hsl, Option.getD_some]
  isplitl []
  · simp only [hkz, hsl]
    iframe H1 H2 H3 H4 H5 H6
    isplitl []
    · iexact Hk
    isplitl []
    · ipureintro; trivial
    iexact H9
  simp only [Setup.ownTapHashCache, Setup.ownExtrasRest]
  isplitl [Hscr]
  · iexact Hscr
  isplitl []
  · iexact Hl
  isplitl []
  · iexact Htx
  isplitl []
  · iexact Hpo
  isplitl []
  · iexact Hhc
  isplitl []
  · iexact Htap
  isplitl [Hrest]
  · iexact Hrest
  ipureintro
  exact Hf

/-- The concrete extras lend out the `scripts` field and its signature view,
and close again around the same field. -/
theorem ownExtras_scripts (sc : SpendContext) (vm : Loc) (m : EngineMode) (ex : ExtrasState) :
    ownExtras GF sc vm m ex ⊢ structFieldRef txscript.v2.Engine go!"scripts" vm ↦ ex.sig.scripts ∗
      ownSigView vm m ex.sig ∗
      (structFieldRef txscript.v2.Engine go!"scripts" vm ↦ ex.sig.scripts -∗
        ownExtras GF sc vm m ex) := by
  unfold ownExtras
  iintro ⟨#Hs, Hscr, #Hl, #Htx, #Hpo, #Hhc, #Htap, Hrest, %Hf⟩
  iframe Hscr
  isplitl []
  · iexact Hs
  iintro Hscr
  iframe Hscr Hrest
  isplitl []
  · iexact Hs
  isplitl []
  · iexact Hl
  isplitl []
  · iexact Htx
  isplitl []
  · iexact Hpo
  isplitl []
  · iexact Hhc
  isplitl []
  · iexact Htap
  ipureintro; exact Hf

/-- The concrete extras lend out `savedFirstStack` and close around any new
value, which they then record. -/
theorem ownExtras_saved (sc : SpendContext) (vm : Loc) (m : EngineMode) (ex : ExtrasState) :
    ownExtras GF sc vm m ex ⊢
      structFieldRef txscript.v2.Engine go!"savedFirstStack" vm ↦ ex.saved ∗
      (∀ x : GoSlice, structFieldRef txscript.v2.Engine go!"savedFirstStack" vm ↦ x -∗
        ownExtras GF sc vm m { ex with saved := x }) := by
  unfold ownExtras Setup.ownExtrasRest
  iintro ⟨#Hs, Hscr, #Hl, #Htx, #Hpo, #Hhc, #Htap, ⟨Hi, Hsv, Hcb, Hm⟩, %Hf⟩
  iframe Hsv
  iintro %x Hsv
  iframe
  isplitl []
  · iexact Hs
  isplitl []
  · iexact Hl
  isplitl []
  · iexact Htx
  isplitl []
  · iexact Hpo
  isplitl []
  · iexact Hhc
  isplitl []
  · iexact Htap
  ipureintro; exact Hf

/-- The concrete extras lend out the `scripts` and `savedFirstStack` fields
and close around a new `scripts` slice holding a list that keeps the running
script at the mode's index. -/
theorem ownExtras_setScripts (sc : SpendContext) (vm : Loc) (m : EngineMode)
    (ex : ExtrasState) :
    ownExtras GF sc vm m ex ⊢
      structFieldRef txscript.v2.Engine go!"scripts" vm ↦ ex.sig.scripts ∗
      structFieldRef txscript.v2.Engine go!"savedFirstStack" vm ↦ ex.saved ∗
      (∀ (ss : GoSlice) (L : List GoSlice),
        structFieldRef txscript.v2.Engine go!"scripts" vm ↦ ss -∗
        structFieldRef txscript.v2.Engine go!"savedFirstStack" vm ↦ ex.saved -∗ ss ↦*□ L -∗
        ⌜L[(sint.Z m.scriptIdx).toNat]? = some ex.sig.script⌝ -∗
        ownExtras GF sc vm m
          { ex with sig := { ex.sig with scripts := ss, scriptList := L } }) := by
  unfold ownExtras Setup.ownExtrasRest
  iintro ⟨#Hs, Hscr, #Hl, #Htx, #Hpo, #Hhc, #Htap, ⟨Hi, Hsv, Hcb, Hm⟩, %Hf⟩
  iframe Hscr Hsv
  iintro %ss %L Hscr Hsv #HL %HLi
  unfold ownSigView
  icases Hs with ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, %H8, #H9⟩
  isplitl []
  · iframe H1 H2 H3 H4 H5
    isplitl []
    · iexact HL
    isplitl []
    · iexact H7
    isplitl []
    · ipureintro; exact HLi
    iexact H9
  isplitl [Hscr]
  · iexact Hscr
  isplitl []
  · iexact Hl
  isplitl []
  · iexact Htx
  isplitl []
  · iexact Hpo
  isplitl []
  · iexact Hhc
  isplitl []
  · iexact Htap
  isplitl [Hi Hsv Hcb Hm]
  · iframe
  ipureintro; exact Hf

/-- The concrete extras hold the `scripts` field and the `mustSucceed` field
of a taproot context. -/
theorem ownExtras_must [txscript.v2.taprootExecutionCtx.TypeAssumptions] (sc : SpendContext)
    (vm : Loc) (m : EngineMode) (ex : ExtrasState) :
    ownExtras GF sc vm m ex ⊢
      structFieldRef txscript.v2.Engine go!"scripts" vm ↦ ex.sig.scripts ∗
        ownMust m ex.mustSucceed := by
  unfold ownExtras Setup.ownExtrasRest ownMust
  iintro ⟨-, Hs, -, -, -, -, -, ⟨-, -, -, Hm⟩, -⟩
  iframe

/-- A word whose signed value is a small natural number is that number. -/
theorem w64_eq_of_sint (w : w64) (n : Nat) (h : sint.Z w = n) (hn : n < 2 ^ 63) :
    w = W64 (n : Int) := by
  apply BitVec.eq_of_toInt_eq
  rw [show (W64 (n : Int)) = BitVec.ofInt 64 n from rfl, BitVec.toInt_ofInt]
  have : sint.Z w = w.toInt := rfl
  rw [← this, h]
  rw [Int.bmod_eq_of_le] <;> omega

end

end Exec
end TxscriptEngine
end Perennial
