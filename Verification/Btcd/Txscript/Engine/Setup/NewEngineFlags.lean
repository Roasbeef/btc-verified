import Txscript.Engine.Setup.NewEngineEarly
import Txscript.Engine.Setup.EngineStruct
import Txscript.Engine.Helpers

/-!
  # `NewEngine`: the clean-stack flag sanity check

  After its two early checks, `NewEngine` builds the engine struct value
  (`vm := Engine{flags, sigCache, hashCache, inputAmount}`), allocates it, and
  rejects the clean-stack flag set without either the P2SH or the witness
  flag (`ErrInvalidFlags`). `wpNewEngine_invalidFlags` proves that, for a
  valid index and a spend whose scriptSig or scriptPubKey is non-empty, such a
  flag word makes `NewEngine` return a `nil` engine and a non-`nil` error.

  Snapshot bodies unfolded: `NewEngine` (`Engine.lean`), `Engine.hasFlag`,
  `scriptError`.

  Checked claims:
  * `wpNewEngine_invalidFlags`: the clean-stack flag without P2SH and
    witness is rejected.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptSighash
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Setup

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
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.NewEngine [] txscript.v2.NewEngine.impl]

/-- For a valid index, a spend whose scriptSig or scriptPubKey is non-empty,
and a flag word with the clean-stack bit set and both the P2SH and witness
bits clear, `NewEngine` returns a `nil` engine and a non-`nil` error. -/
theorem wpNewEngine_invalidFlags (pk : GoSlice) (pkBytes : List w8) (m : Loc)
    (tx : _root_.BtcVerified.Tx) (idx : w64) (flags : w32) (sigCache hashCache : Loc)
    (amount : w64) (fetcher : GoInterface) (inp : _root_.BtcVerified.TxIn)
    (hpos : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hne : inp.scriptSig.code.val ≠ [] ∨ pkBytes ≠ [])
    (hclean : hasFlagBit flags flagCleanStack = true)
    (hbip16 : hasFlagBit flags flagBip16 = false)
    (hwit : hasFlagBit flags flagWitness = false) :
    {{ (ownMsgTx m tx ∗ pk ↦*□ pkBytes : IProp GF) }}
      (newEngineCall pk m idx flags sigCache hashCache amount fetcher)
    {{ (err : GoInterface), RET (PairV #(null : Loc) #err);
        (⌜err ≠ interface.nil⌝ : IProp GF) }} := by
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
  have h0 : sint.Z (W64 0) = 0 := rfl
  have e2 : sint.nat v.TxIn'.len = (sint.Z v.TxIn'.len).toNat := rfl
  have hnotboth : ¬ (vi.SignatureScript'.len = W64 0 ∧ pk.len = W64 0) := by
    rintro ⟨h1, h2⟩
    have z : sint.nat (W64 0) = 0 := rfl
    have hs := Hsiglen.1
    have hq := Hpklen.1
    rw [h1, z] at hs
    rw [h2, z] at hq
    simp only [TxscriptCrypto.ofU8, List.length_map] at hs
    rcases hne with h | h
    · exact h (List.eq_nil_of_length_eq_zero hs)
    · exact h (List.eq_nil_of_length_eq_zero hq)
  wp_auto
  wp_if_destruct
  · exfalso; omega
  wp_if_destruct
  · exfalso; omega
  rw [ite_eq_left ⟨hpos, by omega⟩]
  wp_apply wp_load_slice_index v.TxIn' (sint.Z idx) ins DFrac.discard p hpos $$ [] as -
  · iframe Hins; ipureintro; exact hp
  have hfl : ∀ f : w32, hasFlagBit flags f = decide (flags &&& f = f) := fun _ => rfl
  wp_if_destruct
  · try wp_auto
    wp_if_destruct
    · exfalso; exact hnotboth ⟨‹_›, ‹_›⟩
    · try wp_auto
      ihave ⟨Hvf, -⟩ := Engine_fields vm_ptr _ _ $$ vm
      simp only [txscript.v2.ScriptVerifyCleanStack, txscript.v2.ScriptBip16,
        txscript.v2.ScriptVerifyWitness]
      wp_apply wpHasFlag vm_ptr flags (W32 32) $$ [Hvf] as Hvf
      · iexact Hvf
      rw [show hasFlagBit flags (W32 32) = true from hclean]
      wp_auto
      wp_apply wpHasFlag vm_ptr flags (W32 1) $$ [Hvf] as Hvf
      · iexact Hvf
      rw [show hasFlagBit flags (W32 1) = false from hbip16]
      wp_auto
      wp_apply wpHasFlag vm_ptr flags (W32 4096) $$ [Hvf] as Hvf
      · iexact Hvf
      rw [show hasFlagBit flags (W32 4096) = false from hwit]
      wp_auto
      simp only [txscript.v2.ErrInvalidFlags]
      wp_apply wpScriptError
      iapply HΦ
      ipureintro
      simp [interface.mkOk]
  · try wp_auto
    ihave ⟨Hvf, -⟩ := Engine_fields vm_ptr _ _ $$ vm
    simp only [txscript.v2.ScriptVerifyCleanStack, txscript.v2.ScriptBip16,
      txscript.v2.ScriptVerifyWitness]
    wp_apply wpHasFlag vm_ptr flags (W32 32) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [show hasFlagBit flags (W32 32) = true from hclean]
    wp_auto
    wp_apply wpHasFlag vm_ptr flags (W32 1) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [show hasFlagBit flags (W32 1) = false from hbip16]
    wp_auto
    wp_apply wpHasFlag vm_ptr flags (W32 4096) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [show hasFlagBit flags (W32 4096) = false from hwit]
    wp_auto
    simp only [txscript.v2.ErrInvalidFlags]
    wp_apply wpScriptError
    iapply HΦ
    ipureintro
    simp [interface.mkOk]

end

end Setup
end TxscriptEngine
end Perennial
