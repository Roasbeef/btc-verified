import Txscript.Engine.Setup.WitnessProgramModel
import Txscript.Engine.Setup.WitnessProgramDeps
import Txscript.Engine.Setup.WitnessProgramStack
import Txscript.Engine.Setup.WitnessProgramTapCtx
import Txscript.Engine.Setup.WitnessKeySpend
import Txscript.Tokenizer.OpSuccess
import Txscript.Taproot.LeafHash

/-!
  # The `verifyWitnessProgram` triple: what it owns before and after

  The triple of `WitnessProgram.lean` is stated over the engine fields the
  method touches, in the representation the other `Setup/` modules use
  (`ownStack` for the data stack, `ownMsgTx` and `ownPrevOuts` for the
  transaction and previous outputs, the read-only `vm.scripts` elements of
  `ownSigView`, the taproot-context fields of `ownSigView` and
  `ownTapBudget`). This module names the pieces:

  * `ownWitnessMode`: the fields the method only reads, owned in full: the
    witness program (and its bytes, read-only), witness version, flags,
    script version (`0`) and P2SH bit;
  * `ownWitnessGlobals`: the package variables reached (opcode and
    OP_SUCCESS tables, the TapLeaf and TapBranch tags, the tweak errors, the
    signature and Taproot sighash globals), read-only;
  * `ownKeySpendInputs`: what the key path reads, read-only: the embedded
    transaction, the input index, the previous outputs and the two caches;
    the BIP341 sub-hashes are required only when the program is an unwrapped
    32-byte version 1 program under the TAPROOT flag
    (`ownKeySpendInputsWith` takes that requirement as a parameter);
  * `ownTapAnnex t annex`: the context's `annex` field holds the Lean annex;
  * `witnessPost`: the postcondition, by `WitnessOutcome` (module
    `WitnessProgramOutcome.lean`);
  * `keyPathInputs`: when the key path's inputs are needed;
  * `VerifyWitnessProgramSpec`: the triple itself, with the outcome
    `goWitnessOutcome` of the TAPROOT flag, the version, the program, the
    P2SH bit, the witness, the data stack and the key-path verdict
    `keySpendVerdict`;
  * `VerifyWitnessProgramSpecWith`: the same triple with the key path's
    resource and verdict as parameters and, unless `Exact` holds, a
    rejection allowed in place of the outcome; `VerifyWitnessProgramSpecAny`
    instantiates it with a hash cache that may be `nil`.

  Checked claims:
  * `ownKeySpendInputs_eq`: `ownKeySpendInputs` is `ownKeySpendInputsWith`
    with the BIP341 sub-hashes as the key-path resource.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Setup
noncomputable section

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions]
variable [chainhash.v2.Hash.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

/-- The fields `verifyWitnessProgram` only reads, owned in full: the witness
program and its bytes (read-only), the witness version, the flags, the
script version `0` and the P2SH bit. -/
def ownWitnessMode (vm : Loc) (wp : GoSlice) (prog : List w8) (wv : w64) (fl : w32)
    (b16 : Bool) : IProp GF :=
  iprop(engineField go!"witnessProgram" vm ↦ wp ∗ wp ↦*□ prog ∗
    engineField go!"witnessVersion" vm ↦ wv ∗ engineField go!"flags" vm ↦ fl ∗
    engineField go!"version" vm ↦ W16 0 ∗ engineField go!"bip16" vm ↦ b16)

/-- The package variables the method reaches, read-only: the opcode and
OP_SUCCESS tables, the TapLeaf and TapBranch tags, the two tweak errors, and
the signature and Taproot sighash globals. -/
def ownWitnessGlobals (tbl : Loc) (stagL stagB : GoSlice)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF)
    (TD : Sig.TapSigDeps GF D) : IProp GF :=
  iprop(TxscriptTokenizer.isOpcodeTable tbl ∗ TxscriptTokenizer.isSuccessTable ∗
    globalAddr chainhash.v2.TagTapLeaf ↦□ stagL ∗
    stagL ↦*□ ofU8 TxscriptTaproot.tapLeafTag ∗
    globalAddr chainhash.v2.TagTapBranch ↦□ stagB ∗
    stagB ↦*□ ofU8 TxscriptTaproot.tapBranchTag ∗
    globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦□ T.tweakError ∗
    globalAddr scriptcrypto.ErrTapTweakInfinity ↦□ T.infinityError ∗
    Sig.ownSigGlobals GF D.ecdsaErr D.le D.errIdx ∗
    Sig.ownTapGlobals GF TD.errType TD.errSingle TD.stag)

/-- The globals are persistent. -/
instance instPersistentOwnWitnessGlobals (tbl : Loc) (stagL stagB : GoSlice)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF)
    (TD : Sig.TapSigDeps GF D) : Persistent (ownWitnessGlobals tbl stagL stagB T D TD) := by
  unfold ownWitnessGlobals; infer_instance

/-- What the Taproot key path reads, read-only: the embedded transaction, the
input index, the previous outputs, the signature cache and the hash cache,
and the resource `R` about the hash cache when `keyPath` holds. -/
def ownKeySpendInputsWith (vm : Loc) (tx : _root_.BtcLean.Tx) (idx : w64) (po : GoSlice)
    (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc) (keyPath : Prop)
    [Decidable keyPath] (R : IProp GF) : IProp GF :=
  iprop(TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗
    engineField go!"txIdx" vm ↦□ idx ∗ engineField go!"prevOuts" vm ↦□ po ∗
    TxscriptSighash.ownPrevOuts po outs ∗ engineField go!"hashCache" vm ↦□ hc ∗
    engineField go!"sigCache" vm ↦□ sigc ∗ (if keyPath then R else True))

/-- The key path's inputs are persistent for a persistent `R`. -/
instance instPersistentOwnKeySpendInputsWith (vm : Loc) (tx : _root_.BtcLean.Tx) (idx : w64)
    (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (keyPath : Prop) [Decidable keyPath] (R : IProp GF) [Persistent R] :
    Persistent (ownKeySpendInputsWith (GF := GF) vm tx idx po outs hc sigc keyPath R) := by
  unfold ownKeySpendInputsWith
  by_cases h : keyPath <;> simp only [h, ↓reduceIte] <;> infer_instance

/-- What the Taproot key path reads, read-only: the embedded transaction, the
input index, the previous outputs, the signature cache and the hash cache,
whose BIP341 sub-hashes are required when `keyPath` holds. -/
def ownKeySpendInputs (vm : Loc) (tx : _root_.BtcLean.Tx) (idx : w64) (po : GoSlice)
    (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (spent : List _root_.BtcLean.TxOut) (keyPath : Prop) [Decidable keyPath] :
    IProp GF :=
  iprop(TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗
    engineField go!"txIdx" vm ↦□ idx ∗ engineField go!"prevOuts" vm ↦□ po ∗
    TxscriptSighash.ownPrevOuts po outs ∗ engineField go!"hashCache" vm ↦□ hc ∗
    engineField go!"sigCache" vm ↦□ sigc ∗
    (if keyPath then TxscriptSighash.sigHashesV1 hc tx.body spent else True))

/-- `ownKeySpendInputs` is `ownKeySpendInputsWith` with the BIP341 sub-hashes
as the key-path resource. -/
theorem ownKeySpendInputs_eq (vm : Loc) (tx : _root_.BtcLean.Tx) (idx : w64) (po : GoSlice)
    (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (spent : List _root_.BtcLean.TxOut) (keyPath : Prop) [Decidable keyPath] :
    ownKeySpendInputs (GF := GF) vm tx idx po outs hc sigc spent keyPath =
      ownKeySpendInputsWith vm tx idx po outs hc sigc keyPath
        (TxscriptSighash.sigHashesV1 hc tx.body spent) := rfl

/-- The key path's inputs are persistent. -/
instance instPersistentOwnKeySpendInputs (vm : Loc) (tx : _root_.BtcLean.Tx) (idx : w64)
    (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (spent : List _root_.BtcLean.TxOut) (keyPath : Prop) [Decidable keyPath] :
    Persistent (ownKeySpendInputs (GF := GF) vm tx idx po outs hc sigc spent keyPath) := by
  unfold ownKeySpendInputs TxscriptSighash.sigHashesV1
  by_cases h : keyPath <;> simp only [h, ↓reduceIte] <;> infer_instance

/-- The context's `annex` field holds a slice whose bytes are the Lean annex
(`nil` for none). -/
def ownTapAnnex (t : Loc) (annex : Option (List UInt8)) : IProp GF :=
  iprop(∃ (a : GoSlice) (ab : List w8), tapField go!"annex" t ↦ a ∗ a ↦*□ ab ∗
    ⌜(if a = slice.nil then none else some (toU8 ab)) = annex⌝)

/-- **The postcondition** of `verifyWitnessProgram`, by outcome: a rejection
returns a non-`nil` error (the fields it wrote hold some values); `accept`
leaves everything; `succeed` sets a taproot context marked to succeed with
the annex; `keepBottom` leaves the data stack holding that element; `run`
appends a read-only slice holding the script to `vm.scripts`, sets the data
stack, and for tapscript sets a context with the annex, the tapleaf hash, the
budget, `codeSepPos` `0xFFFFFFFF` and `mustSucceed` false. -/
def witnessPost (vm : Loc) (minimal : Bool) (ss : GoSlice) (sl : List GoSlice)
    (stack : List (List w8)) (o : WitnessOutcome) (err : GoInterface) : IProp GF :=
  match o with
  | .reject | .rejectStack => iprop(⌜err ≠ interface.nil⌝ ∗
      (∃ ss' : GoSlice, engineField go!"scripts" vm ↦ ss') ∗
      (∃ t : Loc, engineField go!"taprootCtx" vm ↦ t) ∗
      ∃ st : List (List w8), ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal st)
  | .accept => iprop(⌜err = interface.nil⌝ ∗ engineField go!"scripts" vm ↦ ss ∗
      engineField go!"taprootCtx" vm ↦ null ∗
      ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal stack)
  | .succeed annex => iprop(⌜err = interface.nil⌝ ∗ engineField go!"scripts" vm ↦ ss ∗
      ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal stack ∗
      ∃ t : Loc, engineField go!"taprootCtx" vm ↦ t ∗ ⌜t ≠ null⌝ ∗
        tapField go!"mustSucceed" t ↦ true ∗ ownTapAnnex t annex ∗
        (∃ c : w32, tapField go!"codeSepPos" t ↦ c) ∗
        (∃ h : chainhash.v2.Hash, tapField go!"tapLeafHash" t ↦ h) ∗
        (∃ b : w32, tapField go!"sigOpsBudget" t ↦ b))
  | .keepBottom bottom => iprop(⌜err = interface.nil⌝ ∗ engineField go!"scripts" vm ↦ ss ∗
      engineField go!"taprootCtx" vm ↦ null ∗
      ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal [ofU8 bottom])
  | .run script st tap => iprop(⌜err = interface.nil⌝ ∗
      (∃ (ss' x : GoSlice), engineField go!"scripts" vm ↦ ss' ∗ ss' ↦*□ (sl ++ [x]) ∗
        ownSliceCap GoSlice ss' (DFrac.own 1) ∗ x ↦*□ ofU8 script) ∗
      ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal (st.map ofU8) ∗
      match tap with
      | none => engineField go!"taprootCtx" vm ↦ null
      | some (annex, leaf, w) => ∃ t : Loc, engineField go!"taprootCtx" vm ↦ t ∗ ⌜t ≠ null⌝ ∗
          ownTapAnnex t annex ∗
          tapField go!"tapLeafHash" t ↦ (array.mk 32 (ofU8 leaf) : chainhash.v2.Hash) ∗
          (∃ b : w32, tapField go!"sigOpsBudget" t ↦ b ∗ ⌜sint.Z b = w⌝) ∗
          tapField go!"codeSepPos" t ↦ W32 0xFFFFFFFF ∗
          tapField go!"mustSucceed" t ↦ false)

/-- The key path's inputs are needed: an unwrapped 32-byte version 1
program under the TAPROOT flag. -/
def keyPathInputs (prog : List w8) (wv : w64) (fl : w32) (b16 : Bool) : Prop :=
  wv = W64 1 ∧ prog.length = 32 ∧ b16 = false ∧ hasFlagBit fl flagTaproot = true

instance instDecidableKeyPathInputs (prog : List w8) (wv : w64) (fl : w32) (b16 : Bool) :
    Decidable (keyPathInputs prog wv fl b16) := by
  unfold keyPathInputs; infer_instance

variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]

/-- **The `verifyWitnessProgram` triple** (module header): from the fields,
the data stack `stack` (top first), the witness `wit` (bottom first, read
only), the globals and the key path's inputs, `vm.verifyWitnessProgram(w)`
returns `err` with the mode fields unchanged and `witnessPost` of
`goWitnessOutcome`. -/
def VerifyWitnessProgramSpec (T : TxscriptTaproot.TaprootVerifyContracts GF)
    (D : Sig.SigDeps GF) (TD : Sig.TapSigDeps GF D) (W : WitnessProgramDeps T)
    (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (wp : GoSlice) (prog : List w8)
    (wv : w64) (fl : w32) (b16 : Bool) (ss : GoSlice) (sl : List GoSlice) (minimal : Bool)
    (stack : List (List w8)) (tbl : Loc) (stagL stagB : GoSlice) (tx : _root_.BtcLean.Tx)
    (idx : w64) (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (spent : List _root_.BtcLean.TxOut) : Prop :=
  {{ (ownWitnessMode vm wp prog wv fl b16 ∗ engineField go!"scripts" vm ↦ ss ∗ ss ↦*□ sl ∗
      ownSliceCap GoSlice ss (DFrac.own 1) ∗ engineField go!"taprootCtx" vm ↦ null ∗
      ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal stack ∗
      ownWitnessItems wsl wit ∗ ownWitnessGlobals tbl stagL stagB T D TD ∗
      ownKeySpendInputs vm tx idx po outs hc sigc spent (keyPathInputs prog wv fl b16) :
      IProp GF) }}
    (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"verifyWitnessProgram"))
      (Val #wsl))
  {{ (err : GoInterface), RET #err; ownWitnessMode vm wp prog wv fl b16 ∗
      witnessPost vm minimal ss sl stack
        (goWitnessOutcome (hasFlagBit fl flagTaproot) wv.toNat (toU8 prog) b16 wit
          (stack.map toU8)
          (fun sig => keySpendVerdict W.ops spent tx (sint.Z idx).toNat
            (_root_.BtcLean.Script.Taproot.annex? wit) (toU8 prog) sig)) err }}

/-- **The `verifyWitnessProgram` triple, generic in the key path**: as
`VerifyWitnessProgramSpec`, with the key path's resource `R` about the hash
cache, the key-path verdict `kv`, and, unless `Exact` holds, a rejection
(a non-`nil` error) in place of the outcome. -/
def VerifyWitnessProgramSpecWith (T : TxscriptTaproot.TaprootVerifyContracts GF)
    (D : Sig.SigDeps GF) (TD : Sig.TapSigDeps GF D)
    (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (wp : GoSlice) (prog : List w8)
    (wv : w64) (fl : w32) (b16 : Bool) (ss : GoSlice) (sl : List GoSlice) (minimal : Bool)
    (stack : List (List w8)) (tbl : Loc) (stagL stagB : GoSlice) (tx : _root_.BtcLean.Tx)
    (idx : w64) (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (R : IProp GF) (kv : List UInt8 → Bool) (Exact : Prop) : Prop :=
  {{ (ownWitnessMode vm wp prog wv fl b16 ∗ engineField go!"scripts" vm ↦ ss ∗ ss ↦*□ sl ∗
      ownSliceCap GoSlice ss (DFrac.own 1) ∗ engineField go!"taprootCtx" vm ↦ null ∗
      ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal stack ∗
      ownWitnessItems wsl wit ∗ ownWitnessGlobals tbl stagL stagB T D TD ∗
      ownKeySpendInputsWith vm tx idx po outs hc sigc (keyPathInputs prog wv fl b16) R :
      IProp GF) }}
    (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"verifyWitnessProgram"))
      (Val #wsl))
  {{ (err : GoInterface), RET #err; ownWitnessMode vm wp prog wv fl b16 ∗
      (witnessPost vm minimal ss sl stack
        (goWitnessOutcome (hasFlagBit fl flagTaproot) wv.toNat (toU8 prog) b16 wit
          (stack.map toU8) kv) err ∨
        (⌜¬ Exact⌝ ∗ witnessPost vm minimal ss sl stack .reject err)) }}

/-- **The `verifyWitnessProgram` triple with previous outputs that may be
unresolved**: `VerifyWitnessProgramSpecWith` with, on the key path, a hash
cache that is `nil` or holds the BIP341 sub-hashes, the key-path verdict
`keySpendVerdict`, and a rejection allowed in place of the outcome. -/
def VerifyWitnessProgramSpecAny (T : TxscriptTaproot.TaprootVerifyContracts GF)
    (D : Sig.SigDeps GF) (TD : Sig.TapSigDeps GF D) (W : WitnessProgramDeps T)
    (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (wp : GoSlice) (prog : List w8)
    (wv : w64) (fl : w32) (b16 : Bool) (ss : GoSlice) (sl : List GoSlice) (minimal : Bool)
    (stack : List (List w8)) (tbl : Loc) (stagL stagB : GoSlice) (tx : _root_.BtcLean.Tx)
    (idx : w64) (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (spent : List _root_.BtcLean.TxOut) : Prop :=
  VerifyWitnessProgramSpecWith T D TD vm wsl wit wp prog wv fl b16 ss sl minimal stack tbl
    stagL stagB tx idx po outs hc sigc
    iprop(⌜hc = null⌝ ∨ TxscriptSighash.sigHashesV1 hc tx.body spent)
    (fun sig => keySpendVerdict W.ops spent tx (sint.Z idx).toNat
      (_root_.BtcLean.Script.Taproot.annex? wit) (toU8 prog) sig) False

end

end
end Setup
end TxscriptEngine
end Perennial
