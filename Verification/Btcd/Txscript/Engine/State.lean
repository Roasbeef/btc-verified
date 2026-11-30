import Txscript.Stack.Loops
import Txscript.Stack.Rearrange
import Txscript.Stack.Push
import Txscript.Crypto.Contracts
import Txscript.Engine.Flags
import Txscript.Engine.CondStack

/-!
  # The Engine representation predicate `ownEngine`

  This module is the contract every opcode-handler proof codes against. It
  relates the fork's `Engine` struct (`engine.go:255-339`, commit f437783)
  to the Lean interpreter's fixed `Context` and mutable `ExecState`
  (`BtcVerified/Script/Interpreter/{Context,ExecState}.lean`).

  ## Shape

  `ownEngine I X vm F ctx s` takes

  * `I : TokenizerRep GF` and `X : ExtrasRep GF`, the two plug-in
    interfaces described below;
  * `vm : Loc`, the `*Engine`;
  * `F : EngineFrame I X`, the Go-side values no opcode handler changes:
    the mode fields (`EngineMode`), the tokenizer's abstract state and the
    extras' abstract state;
  * `ctx : Context` and `s : ExecState`, the Lean side.

  It is a separating conjunction of named, separately foldable pieces. Each
  piece is its own definition, and `ownEngine_unfold` states the whole as
  their conjunction, so a handler proof opens only the pieces it touches and
  frames the rest.

  Conjuncts (Go fields ↦ Lean side):

  * `ownMode vm m`: `flags`, `version`, `bip16`, `scriptIdx`,
    `witnessVersion`, `witnessProgram` (and its bytes, read-only),
    `taprootCtx` (the pointer) ↦ `ctx.flags`, `ctx.sigVersion` (through
    `FrameRel`);
  * `ownDStack vm m st`: `dstack` ↦ `s.stack`;
  * `ownAStack vm m st`: `astack` ↦ `s.altStack`;
  * `ownCondStack vm cs`: `condStack` ↦ `s.conditions`;
  * `ownNumOps vm n`: `numOps` ↦ `s.opCount`;
  * `ownCodeSep vm m cs`: `lastCodeSep`, and `taprootCtx.codeSepPos` when
    `taprootCtx ≠ nil` ↦ `s.codeSeparator`;
  * `ownTapBudget m w`: `taprootCtx.sigOpsBudget` when `taprootCtx ≠ nil`
    ↦ `s.validationWeight`;
  * `I.own (tokenizerRef vm) F.tok`: `tokenizer` ↦ `ctx.script`, and
    `s.opcodePosition` and the step's `nextByte` through the handler
    template;
  * `X.own vm F.mode F.extra`: everything else (`tx`, `txIdx`, `sigCache`,
    `hashCache`, `prevOuts`, `scripts`, `opcodeIdx`, `savedFirstStack`,
    `inputAmount`, `stepCallback`, and the other `taprootCtx` fields
    `annex`, `tapLeafHash`, `mustSucceed`) ↦ `ctx.checker` (through
    `X.checker`);
  * `⌜FrameRel I X F ctx⌝`: the pure links below.

  Stacks. Both stacks are `ownStack` (`TxscriptStack.lean`) of the Lean
  stack converted to Go bytes with `ofU8`: the interpreter's items are
  `List UInt8`, the Go items `List w8`. The stacks' `verifyMinimalData`
  flags are mode fields (`dstackMinimal`, `astackMinimal`); `FrameRel`
  requires `dstackMinimal = hasFlag(ScriptVerifyMinimalData)`, as
  `NewEngine` sets it.

  Condition stack. `condStack` is a fully owned `[]int` slice with its
  spare capacity (so `append` may grow it in place); its values, reversed
  (innermost first) and read as integers, are `CondRel`-related to
  `s.conditions` (`CondStack.lean`). `wpIsBranchExecuting` proves btcd's
  `isBranchExecuting` returns `s.conditions.all id`.

  Code separator. `lastCodeSep` is the byte offset after the last executed
  `OP_CODESEPARATOR`, `0` if none: `(cs.map byteAfter).getD 0`. With a
  taproot context, its `codeSepPos` is the separator's opcode position, or
  `0xFFFFFFFF` (`blankCodeSepValue`) if none:
  `((cs.bind tapPosition).getD 0xFFFFFFFF)`.

  Validation weight. With a taproot context, its `sigOpsBudget` (`int32`)
  holds `s.validationWeight`. Without one the Lean field is unused and
  unconstrained.

  ## The pure links: `FrameRel`

  * `ctx.flags = flagsOf F.mode.flags` (`Flags.lean` has the bit table and
    the treatment of policy bits);
  * `ctx.sigVersion = F.mode.sigVersion`, where `EngineMode.sigVersion` is
    `tapscript` exactly when `taprootCtx ≠ nil`, `witnessV0` when the v0
    witness program is active and `scriptIdx` is the witness script's
    index (`2`, or `3` under BIP16), and `base` otherwise;
  * `ctx.script = toU8 (I.script F.tok)`: the tokenizer walks the script
    the Lean context runs;
  * `F.mode.dstackMinimal = hasFlagBit F.mode.flags flagMinimalData`;
  * `X.checker F.extra ctx.checker`: the extras justify the Lean signature
    checker (the sighash and signature workers fill this in).

  ## The plug-in interfaces

  `TokenizerRep GF` is what the engine needs from the tokenizer worker's
  `ownTokenizer` (`Verification/Btcd/Txscript/Tokenizer/`): an abstract
  state type, the ownership predicate at the `tokenizer` field's address,
  projections to the script bytes, the byte offset and the opcode position
  (an integer: `-1` before the first token, as `MakeScriptTokenizer` leaves
  it),
  and the triples for the two getters the handlers call (`ByteIndex`,
  `OpcodePosition`). Instantiate it by setting `own := ownTokenizer` (or a
  wrapper fixing the extra indices) and proving the two triples, which are
  field reads.

  `ExtrasRep GF` is an abstract state type, an ownership predicate over the
  remaining fields, and the relation `checker` to the Lean signature
  checker. Opcode handlers other than the signature opcodes never open it;
  the sighash and NewEngine workers give it content.

  Checked claims:
  * `ownEngine_unfold`: `ownEngine` is the conjunction of its pieces.
  * `ownEngine_dstack`, `ownEngine_stacks`, `ownEngine_condStack`,
    `ownEngine_codeSep`, `ownEngine_mode`, `ownEngine_tokenizer`: opening one
    or two pieces and closing them again after an update of the matching
    Lean fields (the "open/close" lemmas).
  * `EngineMode.sigVersion_eq_tapscript_iff`: the sig version is tapscript
    exactly when the taproot context pointer is non-nil.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState SigVersion CodeSeparator SignatureChecker)

namespace TxscriptEngine

/-- The engine fields that select the rule set and that no opcode handler
writes: the flag word, the script version, the BIP16 bit, the index of the
running script, the witness version and program, the taproot context
pointer, and the stacks' `verifyMinimalData` flags. -/
structure EngineMode where
  /-- `flags`. -/
  flags : w32
  /-- `version` (the script version; `Execute` runs only version 0). -/
  version : w16
  /-- `bip16`: the scriptPubKey is P2SH and BIP16 is active. -/
  bip16 : Bool
  /-- `scriptIdx`: which entry of `scripts` is running. -/
  scriptIdx : w64
  /-- `witnessVersion`. -/
  witnessVersion : w64
  /-- `witnessProgram`: nil unless the spend is a witness program. -/
  witnessProgram : GoSlice
  /-- The witness program's bytes. -/
  witnessProgramBytes : List w8
  /-- `taprootCtx`: non-nil exactly in a tapscript (or key-path) spend. -/
  taprootCtx : Loc
  /-- `dstack.verifyMinimalData`. -/
  dstackMinimal : Bool
  /-- `astack.verifyMinimalData`. -/
  astackMinimal : Bool

/-- btcd's `isWitnessVersionActive(v)`: a witness program was extracted and
its version is `v`. -/
def EngineMode.witnessActive (m : EngineMode) (v : w64) : Prop :=
  m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = v

open Classical in
/-- The Lean signature version of the running script. A taproot context
means tapscript; otherwise the v0 witness script (index 2, or 3 after a
P2SH redeem script) runs as witness v0; everything else is legacy. -/
noncomputable def EngineMode.sigVersion (m : EngineMode) : SigVersion :=
  if m.taprootCtx ≠ null then .tapscript
  else if m.witnessActive (W64 0) ∧ m.scriptIdx = (if m.bip16 then W64 3 else W64 2) then
    .witnessV0
  else .base

/-- The sig version is tapscript exactly when the taproot context pointer is
non-nil. -/
theorem EngineMode.sigVersion_eq_tapscript_iff (m : EngineMode) :
    m.sigVersion = .tapscript ↔ m.taprootCtx ≠ null := by
  unfold EngineMode.sigVersion
  by_cases h : m.taprootCtx = null
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, iff_false]
    by_cases hw : m.witnessActive (W64 0) ∧ m.scriptIdx = (if m.bip16 then W64 3 else W64 2)
    · simp only [hw]; simp
    · simp only [hw, ↓reduceIte]; simp
  · simp [h]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- What the engine needs from the tokenizer's representation predicate
(supplied by the tokenizer proofs): the predicate at the address of the
engine's `tokenizer` field, its script bytes, byte offset and opcode
position, and the triples of the two getters the opcode handlers call. -/
structure TokenizerRep where
  /-- The tokenizer's abstract state. -/
  State : Type
  /-- Ownership of the `ScriptTokenizer` at an address. -/
  own : Loc → State → IProp GF
  /-- The bytes of the script being tokenized. -/
  script : State → List w8
  /-- `offset`: the byte offset just after the last token read. -/
  offset : State → Nat
  /-- `opcodePos`: the zero-based position of the last token read, `-1`
  before the first. -/
  opcodePos : State → Int
  /-- `ByteIndex()` returns the offset and changes nothing. -/
  byteIndex : ∀ (t : Loc) (st : State),
    {{ own t st }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!! go!"ByteIndex"))
        (Val #()))
    {{ RET #(W32 (offset st)); own t st }}
  /-- `OpcodePosition()` returns the opcode position and changes nothing. -/
  opcodePosition : ∀ (t : Loc) (st : State),
    {{ own t st }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.ScriptTokenizer.ty @!!
          go!"OpcodePosition")) (Val #()))
    {{ RET #(W32 (opcodePos st)); own t st }}

/-- The engine fields no opcode handler outside the signature opcodes
touches, as one opaque predicate with a relation to the Lean signature
checker (supplied by the sighash, signature and `NewEngine` proofs). -/
structure ExtrasRep where
  /-- The abstract state of the remaining fields. -/
  State : Type
  /-- Ownership of the remaining fields of the engine at `vm`, given its
  mode (the predicate may read `taprootCtx` to own that struct's other
  fields). -/
  own : Loc → EngineMode → State → IProp GF
  /-- The Lean signature checker these fields implement. -/
  checker : State → SignatureChecker → Prop

end

section
variable [GooseExts] [GoSemanticsFunctions]

/-- The address of the engine's `dstack` field. -/
noncomputable abbrev dstackRef (vm : Loc) : Loc := structFieldRef txscript.v2.Engine go!"dstack" vm
/-- The address of the engine's `astack` field. -/
noncomputable abbrev astackRef (vm : Loc) : Loc := structFieldRef txscript.v2.Engine go!"astack" vm
/-- The address of the engine's `tokenizer` field. -/
noncomputable abbrev tokenizerRef (vm : Loc) : Loc :=
  structFieldRef txscript.v2.Engine go!"tokenizer" vm

end

/-- The Go-side values of an engine that opcode handlers keep fixed. -/
structure EngineFrame (TokState ExtraState : Type) where
  /-- The mode fields. -/
  mode : EngineMode
  /-- The tokenizer's abstract state. -/
  tok : TokState
  /-- The extras' abstract state. -/
  extra : ExtraState

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

/-- The pure links between the Go frame and the Lean context (module
header, "The pure links"). -/
structure FrameRel (I : TokenizerRep GF) (X : ExtrasRep GF) (F : EngineFrame I.State X.State)
    (ctx : Context) : Prop where
  /-- The consensus flags are the flag word's. -/
  flags : ctx.flags = flagsOf F.mode.flags
  /-- The sig version is the mode's. -/
  sigVersion : ctx.sigVersion = F.mode.sigVersion
  /-- The script is the tokenizer's. -/
  script : ctx.script = toU8 (I.script F.tok)
  /-- The data stack checks minimal numbers exactly under MINIMALDATA. -/
  dstackMinimal : F.mode.dstackMinimal = hasFlagBit F.mode.flags flagMinimalData
  /-- The extras implement the signature checker. -/
  checker : X.checker F.extra ctx.checker

/-- The mode fields, owned in full; the witness program's bytes read-only. -/
noncomputable def ownMode (vm : Loc) (m : EngineMode) : IProp GF :=
  iprop(engineField go!"flags" vm ↦ m.flags ∗
    engineField go!"version" vm ↦ m.version ∗
    engineField go!"bip16" vm ↦ m.bip16 ∗
    engineField go!"scriptIdx" vm ↦ m.scriptIdx ∗
    engineField go!"witnessVersion" vm ↦ m.witnessVersion ∗
    engineField go!"witnessProgram" vm ↦ m.witnessProgram ∗
    m.witnessProgram ↦*□ m.witnessProgramBytes ∗
    engineField go!"taprootCtx" vm ↦ m.taprootCtx)

/-- The data stack holds the Lean stack `st` (top first). -/
noncomputable abbrev ownDStack (vm : Loc) (m : EngineMode) (st : List (List UInt8)) : IProp GF :=
  ownStack (GF := GF) (dstackRef vm) m.dstackMinimal (st.map ofU8)

/-- The alt stack holds the Lean alt stack `st` (top first). -/
noncomputable abbrev ownAStack (vm : Loc) (m : EngineMode) (st : List (List UInt8)) : IProp GF :=
  ownStack (GF := GF) (astackRef vm) m.astackMinimal (st.map ofU8)

/-- The condition stack: a fully owned `[]int` slice, with its capacity,
whose values (innermost first) are `CondRel`-related to `cs`. -/
noncomputable def ownCondStack (vm : Loc) (cs : List Bool) : IProp GF :=
  iprop(∃ (sl : GoSlice) (gs : List w64),
    engineField go!"condStack" vm ↦ sl ∗ sl ↦* gs ∗ ownSliceCap w64 sl (DFrac.own 1) ∗
    ⌜CondRel (gs.map sint.Z).reverse cs⌝)

/-- The non-push opcode counter holds `n`. -/
noncomputable def ownNumOps (vm : Loc) (n : Nat) : IProp GF :=
  iprop(∃ w : w64, engineField go!"numOps" vm ↦ w ∗ ⌜sint.Z w = n⌝)

/-- The taproot context's `codeSepPos` value for a Lean code separator:
its tapscript opcode position, or `0xFFFFFFFF` if none was executed. -/
def tapCodeSepPos (cs : Option CodeSeparator) : w32 :=
  ((cs.bind (·.tapPosition)).getD 0xFFFFFFFF).toBitVec

open Classical in
/-- The last executed code separator: `lastCodeSep` holds the byte after it
(or `0`), and a taproot context's `codeSepPos` its opcode position (or
`0xFFFFFFFF`). -/
noncomputable def ownCodeSep (vm : Loc) (m : EngineMode) (cs : Option CodeSeparator) :
    IProp GF :=
  iprop((∃ w : w64, engineField go!"lastCodeSep" vm ↦ w ∗
      ⌜sint.Z w = ((cs.map (·.byteAfter)).getD 0 : Nat)⌝) ∗
    (if m.taprootCtx = null then True
     else tapField go!"codeSepPos" m.taprootCtx ↦ tapCodeSepPos cs))

open Classical in
/-- A taproot context's signature-operation budget holds the validation
weight; without a taproot context nothing is owned. -/
noncomputable def ownTapBudget (m : EngineMode) (weight : Int) : IProp GF :=
  iprop(if m.taprootCtx = null then True
    else ∃ b : w32, tapField go!"sigOpsBudget" m.taprootCtx ↦ b ∗ ⌜sint.Z b = weight⌝)

/-- **The engine representation predicate.** The engine at `vm`, with the
Go frame `F`, represents the Lean context `ctx` and execution state `s`
(module header). -/
noncomputable def ownEngine (I : TokenizerRep GF) (X : ExtrasRep GF) (vm : Loc)
    (F : EngineFrame I.State X.State) (ctx : Context) (s : ExecState) : IProp GF :=
  iprop(ownMode vm F.mode ∗
    ownDStack vm F.mode s.stack ∗ ownAStack vm F.mode s.altStack ∗
    ownCondStack vm s.conditions ∗ ownNumOps vm s.opCount ∗
    ownCodeSep vm F.mode s.codeSeparator ∗ ownTapBudget F.mode s.validationWeight ∗
    I.own (tokenizerRef vm) F.tok ∗ X.own vm F.mode F.extra ∗
    ⌜FrameRel I X F ctx⌝)

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- `ownEngine` is the conjunction of its pieces. -/
theorem ownEngine_unfold (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) :
    ownEngine I X vm F ctx s ⊣⊢ iprop(ownMode vm F.mode ∗
      ownDStack vm F.mode s.stack ∗ ownAStack vm F.mode s.altStack ∗
      ownCondStack vm s.conditions ∗ ownNumOps vm s.opCount ∗
      ownCodeSep vm F.mode s.codeSeparator ∗ ownTapBudget F.mode s.validationWeight ∗
      I.own (tokenizerRef vm) F.tok ∗ X.own vm F.mode F.extra ∗
      ⌜FrameRel I X F ctx⌝) := .rfl

/-- Open the data stack: the engine is its data stack and a wand that closes
the engine again around any new data stack. -/
theorem ownEngine_dstack (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) :
    ownEngine I X vm F ctx s ⊢
      ownDStack vm F.mode s.stack ∗ ⌜FrameRel I X F ctx⌝ ∗
      (∀ st, ownDStack vm F.mode st -∗ ownEngine I X vm F ctx { s with stack := st }) := by
  unfold ownEngine
  iintro ⟨Hm, Hd, Ha, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  iframe
  isplitr
  · ipureintro; exact Hrel
  iintro %st Hd
  iframe
  ipureintro; exact Hrel

/-- Open both stacks: the engine is its data and alt stacks and a wand that
closes the engine again around any new pair of stacks. -/
theorem ownEngine_stacks (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) :
    ownEngine I X vm F ctx s ⊢
      ownDStack vm F.mode s.stack ∗ ownAStack vm F.mode s.altStack ∗ ⌜FrameRel I X F ctx⌝ ∗
      (∀ st alt, ownDStack vm F.mode st -∗ ownAStack vm F.mode alt -∗
        ownEngine I X vm F ctx { s with stack := st, altStack := alt }) := by
  unfold ownEngine
  iintro ⟨Hm, Hd, Ha, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  iframe
  isplitr
  · ipureintro; exact Hrel
  iintro %st %alt Hd Ha
  iframe
  ipureintro; exact Hrel

/-- Open the condition stack and the data stack (what `OP_IF` touches): the
engine is the two and a wand that closes the engine around new ones. The
mode is also lent out read-only through the wand's argument. -/
theorem ownEngine_condStack (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) :
    ownEngine I X vm F ctx s ⊢
      ownMode vm F.mode ∗ ownDStack vm F.mode s.stack ∗ ownCondStack vm s.conditions ∗
      ⌜FrameRel I X F ctx⌝ ∗
      (∀ st cs, ownMode vm F.mode -∗ ownDStack vm F.mode st -∗ ownCondStack vm cs -∗
        ownEngine I X vm F ctx { s with stack := st, conditions := cs }) := by
  unfold ownEngine
  iintro ⟨Hm, Hd, Ha, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  iframe
  isplitr
  · ipureintro; exact Hrel
  iintro %st %cs Hm Hd Hc
  iframe
  ipureintro; exact Hrel

/-- Open the code separator, the mode and the tokenizer (what
`OP_CODESEPARATOR` touches): the engine is the three and a wand that closes
the engine around a new code separator. -/
theorem ownEngine_codeSep (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) :
    ownEngine I X vm F ctx s ⊢
      ownMode vm F.mode ∗ ownCodeSep vm F.mode s.codeSeparator ∗ I.own (tokenizerRef vm) F.tok ∗
      ⌜FrameRel I X F ctx⌝ ∗
      (∀ c, ownMode vm F.mode -∗ ownCodeSep vm F.mode c -∗ I.own (tokenizerRef vm) F.tok -∗
        ownEngine I X vm F ctx { s with codeSeparator := c }) := by
  unfold ownEngine
  iintro ⟨Hm, Hd, Ha, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  iframe
  isplitr
  · ipureintro; exact Hrel
  iintro %c Hm Hcs Ht
  iframe
  ipureintro; exact Hrel

/-- Lend out the mode fields and close the engine unchanged around them. -/
theorem ownEngine_mode (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) :
    ownEngine I X vm F ctx s ⊢
      ownMode vm F.mode ∗ ⌜FrameRel I X F ctx⌝ ∗
      (ownMode vm F.mode -∗ ownEngine I X vm F ctx s) := by
  unfold ownEngine
  iintro ⟨Hm, Hd, Ha, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  iframe
  isplitr
  · ipureintro; exact Hrel
  iintro Hm
  iframe
  ipureintro; exact Hrel

end

end TxscriptEngine
end Perennial
