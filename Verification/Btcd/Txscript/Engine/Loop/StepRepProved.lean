import Txscript.Engine.Loop.StepRep
import Txscript.Engine.Setup.Tokenizer
import Txscript.Engine.Setup.Extras

/-!
  # `StepRep` from the tokenizer proofs and the concrete extras

  `stepRep le16 le32 sc` instantiates `StepRep` over the concrete tokenizer
  interface `tokenizerRep` (`ownTokenizer`) and the concrete extras
  `extrasRep sc` (`Setup/Extras.lean`):

  * `next` is `TokenizerState.next`, `done` the value `Done()` returns
    (sticky error set, or the offset at the end of the script), and the last
    token's byte and data are read off `TokenizerState.last`; the three
    triples are the tokenizer worker's `wpNext`, `wpDone` and `wpData`.
    `wpNext` takes the two `LittleEndian` width specs, which `stepRep` takes
    as arguments.
  * `openOp`: after a `Next()` that read a token, the `op` field points at
    the opcode table's entry for its byte (`ownLastToken`), whose `value` and
    `name` fields are read-only (`isOpcodeTable_entry`).
  * `openOpcodeIdx`: `opcodeIdx` is held, with any value, by `ownExtrasRest`.
  * `ValidPC` is `True`: the signature view inside the concrete extras
    records that `scripts` has an element at `scriptIdx`, so `scriptIdx` is
    below `len(scripts)` and `checkValidPC()` returns nil
    (`wpCheckValidPC`).

  Checked claims:
  * `TokenizerState.next_script`: `next` keeps the script.
  * `TokenizerState.next_last`: a `next` that reads a token records it as the
    last token.
  * `wpCheckValidPC`: with the mode fields and the concrete extras,
    `checkValidPC()` returns nil and changes nothing.
  * `stepRep`: the concrete tokenizer and extras form a `StepRep`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptTokenizer (TokenizerState ownTokenizer ownLastToken isOpcodeTable_entry
  LittleEndianUint16Spec LittleEndianUint32Spec)
open _root_.BtcVerified.Script (SpendContext)

/-- `next` keeps the script. -/
theorem TxscriptTokenizer.TokenizerState.next_script (st : TokenizerState) :
    st.next.2.script = st.script := by
  unfold TokenizerState.next
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- A `next` that reads a token records it as the last token. -/
theorem TxscriptTokenizer.TokenizerState.next_last (st : TokenizerState) (h : st.next.1 = true) :
    ∃ b d, st.next.2.last = some (b, d) := by
  unfold TokenizerState.next at h ⊢
  cases hf : st.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · cases hr : st.remaining with
    | nil => simp [hr] at h
    | cons op rest =>
      simp only [hr] at h ⊢
      split at h
      · simp
      · cases h

namespace TxscriptEngine
namespace Setup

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
variable [txscript.v2.Engine.TypeAssumptions]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- With the mode fields and the concrete extras, `checkValidPC()` returns
nil and changes nothing: `scriptIdx` names an element of `scripts`. -/
theorem wpCheckValidPC (sc : SpendContext) (vm : Loc) (m : EngineMode) (st : ExtrasState) :
    {{ ownMode vm m ∗ ownExtras GF sc vm m st }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"checkValidPC"))
        (Val #()))
    {{ RET #interface.nil; ownMode vm m ∗ ownExtras GF sc vm m st }} := by
  wp_start as ⟨Hm, Hx⟩
  unfold ownMode
  icases Hm with ⟨Hf, Hv, Hb, Hsi, Hwv, Hwp, #Hwpb, Ht⟩
  unfold ownExtras
  icases Hx with ⟨#Hs, Hscr, #Hl, #Htx, #Hpo, #Hhc, #Htap, Hrest, %Hfacts⟩
  ihave #Hs2 := Hs
  unfold ownSigView
  icases Hs2 with ⟨-, -, -, -, -, #Hsl, -, %Hidx, -⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  have hlt : sint.Z m.scriptIdx < sint.Z st.sig.scripts.len := by
    have hb := (List.getElem?_eq_some_iff.mp Hidx).1
    have hn : sint.nat st.sig.scripts.len = (sint.Z st.sig.scripts.len).toNat := rfl
    omega
  wp_auto
  wp_if_destruct
  · exfalso; omega
  · iapply HΦ
    iframe
    iframe Hwpb Hs Hl Htx Hpo Hhc Htap
    ipureintro; exact Hfacts

variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

/-- The opcode byte of the last token, `0` before any. -/
def lastByteOf (st : TokenizerState) : w8 := (st.last.map Prod.fst).getD 0

/-- After a `next` that read a token, the tokenizer lends out its `op` field,
which points at an opcode struct holding that token's byte, read-only. -/
theorem ownTokenizer_openOp (t : Loc) (st : TokenizerState) (hn : st.next.1 = true) :
    ownTokenizer (GF := GF) t st.next.2 ⊢ ∃ (opp : Loc) (name : GoString),
      structFieldRef txscript.v2.ScriptTokenizer go!"op" t ↦ opp ∗
        ownOpcode opp (lastByteOf st.next.2) name ∗
        (structFieldRef txscript.v2.ScriptTokenizer go!"op" t ↦ opp -∗
          ownTokenizer t st.next.2) := by
  obtain ⟨b, d, hl⟩ := TokenizerState.next_last st hn
  have hb : lastByteOf st.next.2 = b := by simp [lastByteOf, hl]
  rw [hb]
  unfold ownTokenizer
  iintro H
  icases H with ⟨%sl, %tbl, %op, %data, %err, #Htbl, Hs, #Hsl, Hver, Hoff, Hpos, Hop, Hdata,
    Herr, Hlast, %Hwf⟩
  rw [hl]
  unfold ownLastToken
  icases Hlast with ⟨%Hop', #Hd⟩
  subst Hop'
  icases isOpcodeTable_entry tbl b $$ Htbl with ⟨%name, #Hglob, #Hval, #Hname, #Hlength⟩
  iexists _, name
  iframe Hop
  isplitl []
  · unfold ownOpcode
    iframe Hval Hname
  · iintro Hop
    iexists sl, tbl, _, data, err
    iframe
    iframe Htbl Hsl
    isplitl []
    · isplitl []
      · ipureintro; rfl
      · iexact Hd
    · ipureintro; exact Hwf

/-- The concrete extras lend out `opcodeIdx` and take back any value. -/
theorem ownExtras_openOpcodeIdx (sc : SpendContext) (vm : Loc) (m : EngineMode)
    (st : ExtrasState) :
    ownExtras GF sc vm m st ⊢ ∃ w : w64, engineField go!"opcodeIdx" vm ↦ w ∗
      (∀ w' : w64, engineField go!"opcodeIdx" vm ↦ w' -∗ ownExtras GF sc vm m st) := by
  unfold ownExtras
  iintro ⟨Hs, Hscr, Hl, Htx, Hpo, Hhc, Htap, Hrest, %Hfacts⟩
  unfold ownExtrasRest
  icases Hrest with ⟨⟨%w, Hidx⟩, Hsfs, Hcb, Hmust⟩
  iexists w
  iframe Hidx
  iintro %w' Hidx
  iframe
  ipureintro; exact Hfacts

/-- **The concrete `StepRep`** (module header): the tokenizer worker's
triples over `ownTokenizer`, and the concrete extras of the spend `sc`. -/
noncomputable def stepRep (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (sc : SpendContext) :
    StepRep (tokenizerRep GF) (extrasRep GF sc) where
  next st := TokenizerState.next st
  done st := st.failed || decide (st.script.length ≤ st.offset)
  lastByte := lastByteOf
  lastData st := TokenizerState.lastData st
  wpNext t st := TxscriptTokenizer.wpNext le16 le32 t st
  wpDone t st := TxscriptTokenizer.wpDone t st
  wpData t st := TxscriptTokenizer.wpData t st
  openOp t st hn := ownTokenizer_openOp t st hn
  next_script st := TokenizerState.next_script st
  openOpcodeIdx vm m st := ownExtras_openOpcodeIdx sc vm m st
  ValidPC _ _ := True
  checkValidPC vm m st _ := wpCheckValidPC sc vm m st

end

end Setup
end TxscriptEngine
end Perennial
