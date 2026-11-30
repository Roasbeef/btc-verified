import Txscript.Engine.Setup.Fetch
import TxscriptScriptNum
import BtcVerified.Script.Spend.ScriptCheck

/-!
  # `NewEngine`: the two checks before the engine is allocated

  `NewEngine(scriptPubKey, tx, txIdx, flags, …)` first rejects an index that
  names no input of `tx` (`ErrInvalidIndex`), then a spend whose scriptSig
  and scriptPubKey are both empty (`ErrEvalFalse`). Both checks return before
  the engine struct is allocated.

  * `wpNewEngine_invalidIndex`: for an index outside the inputs of a
    represented transaction, `NewEngine` returns a `nil` engine and a
    non-`nil` error. The Lean rule fails such a spend as well
    (`scriptCheck_of_length_le_index`, for the non-negative indices it
    names).
  * `wpNewEngine_emptyScripts`: for a valid index whose input has an empty
    scriptSig and an empty scriptPubKey, `NewEngine` returns a `nil` engine
    and a non-`nil` error; `verifyScript_nil_nil` shows the Lean rule fails
    the same spend (`evalFalse`), for every flag set, spend and witness.

  Snapshot bodies unfolded: `NewEngine` (`Engine.lean`), `scriptError`.

  Checked claims:
  * `wpNewEngine_invalidIndex`, `wpNewEngine_emptyScripts`: the two early
    errors.
  * `verifyScript_nil_nil`: the Lean rule fails a spend with an empty
    scriptSig and an empty scriptPubKey with `evalFalse`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptSighash
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Setup

/-- The Lean rule fails a spend whose scriptSig and scriptPubKey are both
empty with `evalFalse`, under every flag set, spend and witness. -/
theorem verifyScript_nil_nil (flags : _root_.BtcVerified.Script.Flags)
    (ctx : _root_.BtcVerified.Script.SpendContext) (witness : List (List UInt8)) :
    _root_.BtcVerified.Script.verifyScript flags ctx [] [] witness =
      .error .evalFalse := by
  simp [_root_.BtcVerified.Script.verifyScript, _root_.BtcVerified.Script.verifyLegacyStacks,
    _root_.BtcVerified.Script.Interpreter.eval_nil]
  rfl

section
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The call `NewEngine(scriptPubKey, tx, txIdx, flags, sigCache, hashCache,
inputAmount, prevOutFetcher)`. -/
noncomputable abbrev newEngineCall (pk : GoSlice) (m : Loc) (idx : w64) (flags : w32)
    (sigCache hashCache : Loc) (amount : w64) (fetcher : GoInterface) : Expr :=
  App (App (App (App (App (App (App (App (Val #(functions txscript.v2.NewEngine []))
    (Val #pk)) (Val #m)) (Val #idx)) (Val #flags)) (Val #sigCache)) (Val #hashCache))
    (Val #amount)) (Val #fetcher)

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.PrevOutputFetcher.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.NewEngine [] txscript.v2.NewEngine.impl]

/-- For an index outside the inputs of a represented transaction,
`NewEngine` returns a `nil` engine and a non-`nil` error. -/
theorem wpNewEngine_invalidIndex (pk : GoSlice) (m : Loc) (tx : _root_.BtcVerified.Tx)
    (idx : w64) (flags : w32) (sigCache hashCache : Loc) (amount : w64) (fetcher : GoInterface)
    (hidx : sint.Z idx < 0 ∨ tx.body.inputs.val.length ≤ sint.Z idx) :
    {{ (ownMsgTx m tx : IProp GF) }}
      (newEngineCall pk m idx flags sigCache hashCache amount fetcher)
    {{ (err : GoInterface), RET (PairV #(null : Loc) #err); (⌜err ≠ interface.nil⌝ : IProp GF) }} := by
  unfold newEngineCall
  wp_start as #Htx
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %Hlen := ownSlice_len $$ Hins
  wp_auto
  have hbad : sint.Z idx < 0 ∨ sint.Z v.TxIn'.len ≤ sint.Z idx := by
    have e2 : sint.nat v.TxIn'.len = (sint.Z v.TxIn'.len).toNat := rfl
    omega
  wp_if_destruct
  · simp only [txscript.v2.ErrInvalidIndex]
    wp_apply wpScriptError
    iapply HΦ
    ipureintro
    simp [interface.mkOk]
  · wp_if_destruct
    · simp only [txscript.v2.ErrInvalidIndex]
      wp_apply wpScriptError
      iapply HΦ
      ipureintro
      simp [interface.mkOk]
    · exfalso
      have h0 : sint.Z (W64 0) = 0 := rfl
      omega

/-- For a valid index whose input has an empty scriptSig, and an empty
scriptPubKey, `NewEngine` returns a `nil` engine and a non-`nil` error. -/
theorem wpNewEngine_emptyScripts (pk : GoSlice) (m : Loc) (tx : _root_.BtcVerified.Tx)
    (idx : w64) (flags : w32) (sigCache hashCache : Loc) (amount : w64) (fetcher : GoInterface)
    (inp : _root_.BtcVerified.TxIn) (hpos : 0 ≤ sint.Z idx)
    (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hsig : inp.scriptSig.code.val = []) :
    {{ (ownMsgTx m tx ∗ pk ↦*□ ([] : List w8) : IProp GF) }}
      (newEngineCall pk m idx flags sigCache hashCache amount fetcher)
    {{ (err : GoInterface), RET (PairV #(null : Loc) #err); (⌜err ≠ interface.nil⌝ : IProp GF) }} := by
  unfold newEngineCall
  wp_start as ⟨#Htx, #Hpk⟩
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %Hlen := ownSlice_len $$ Hins
  ihave %Hpklen := ownSlice_len $$ Hpk
  obtain ⟨hk', -⟩ := List.getElem?_eq_some_iff.mp hinp
  have hk : (sint.Z idx).toNat < ins.length := by omega
  obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z idx).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[(sint.Z idx).toNat]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by rw [BtcVerified.Tx.length_witnesses]; exact hk')⟩
  ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
    (i := (sint.Z idx).toNat) (x := (p, inp, w))
    (by simp [List.getElem?_zip_eq_some, hp, hinp, hw]) $$ Hinputs
  unfold ownTxIn
  icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
  ihave ⟨#Hprev, #HsigF, #HwitF, #Hseq⟩ := TxIn_fields p vi _ $$ Hp
  ihave %Hsiglen := ownSlice_len $$ Hsig
  simp only [hsig, TxscriptCrypto.ofU8, List.map_nil, List.length_nil] at Hsiglen
  have h0 : sint.Z (W64 0) = 0 := rfl
  have e2 : sint.nat v.TxIn'.len = (sint.Z v.TxIn'.len).toNat := rfl
  wp_auto
  wp_if_destruct
  · exfalso; omega
  wp_if_destruct
  · exfalso; omega
  rw [ite_eq_left ⟨hpos, by omega⟩]
  wp_apply wp_load_slice_index v.TxIn' (sint.Z idx) ins DFrac.discard p hpos $$ [] as -
  · iframe Hins; ipureintro; exact hp
  have hs0 : vi.SignatureScript'.len = W64 0 := by
    have e : sint.nat vi.SignatureScript'.len = (sint.Z vi.SignatureScript'.len).toNat := rfl
    word
  have hp0 : pk.len = W64 0 := by
    have e : sint.nat pk.len = (sint.Z pk.len).toNat := rfl
    simp only [List.length_nil] at Hpklen
    word
  rw [hs0]
  wp_if_destruct
  · try wp_auto
    rw [hp0]
    wp_if_destruct
    · simp only [txscript.v2.ErrEvalFalse]
      wp_apply wpScriptError
      iapply HΦ
      ipureintro
      simp [interface.mkOk]
    · exact absurd rfl ‹¬W64 0 = W64 0›
  · exact absurd rfl ‹¬W64 0 = W64 0›

end

end Setup
end TxscriptEngine
end Perennial
