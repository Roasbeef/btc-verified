import Txscript.Engine.Setup.WitnessProgramSpec
import Txscript.Engine.If
import Txscript.Engine.Helpers
import Txscript.Tokenizer.Parses
import Txscript.Crypto.Hashes

/-!
  # `verifyWitnessProgram` on witness version 0

  The witness v0 cases of the method (`engine.go`, fork commit `520cb47`):
  a 20-byte program (P2WPKH) needs exactly two witness elements and runs the
  P2PKH script of the program (`payToPubKeyHashScript`) on the witness; a
  32-byte program (P2WSH) needs a non-empty witness whose last element, at
  most 10,000 bytes, hashes (single SHA-256) to the program, and runs it on
  the other elements; any other length is rejected. A script to run must
  parse (`checkScriptParses`), is appended to `vm.scripts`, its stack is set
  with `vm.SetStack`, and every element of the new stack must be at most 520
  bytes.

  Snapshot bodies unfolded: `Engine.verifyWitnessProgram`,
  `Engine.isWitnessVersionActive`, `Engine.SetStack`, `setStack`,
  `Engine.GetStack`, `checkScriptParses`, `MakeScriptTokenizer`,
  `scriptcrypto.Sha256`, `scriptError`; assumed: `WitnessProgramDeps` and
  `ScriptCryptoContracts`.

  Checked claims:
  * `wpVerifyWitnessProgram_v0`: `VerifyWitnessProgramSpec` holds for
    witness version 0, for a recorded program, a data stack and a witness of
    fewer than `2 ^ 31` items.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open _root_.BtcVerified.Script (Token)

namespace TxscriptEngine
namespace Setup
noncomputable section

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [chainhash.v2.Hash.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [FuncUnfold txscript.v2.checkScriptParses [] txscript.v2.checkScriptParses.impl]
variable [FuncUnfold txscript.v2.setStack [] txscript.v2.setStack.impl]
variable [FuncUnfold scriptcrypto.Sha256 [] scriptcrypto.Sha256.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- A witness slice's length is its element count. -/
theorem ownWitnessItems_len (sl : GoSlice) (ws : List (List UInt8)) :
    ownWitnessItems (GF := GF) sl ws ⊢ ⌜(sint.Z sl.len).toNat = ws.length ∧ 0 ≤ sint.Z sl.len⌝ := by
  unfold ownWitnessItems
  iintro ⟨%items, #Hsl, %Hl, -⟩
  ihave %H := ownSlice_len $$ Hsl
  ipureintro
  exact ⟨by rw [← Hl, H.1], H.2⟩

/-- An element of a slice of read-only elements: the slice's entry `k` holds
the element's bytes. -/
theorem ownElements_lookup (sl : GoSlice) (data : List (List w8)) (k : Nat) (x : List w8)
    (hx : data[k]? = some x) :
    ownElements (GF := GF) sl data ⊢
      ∃ (ws : List GoSlice) (w : GoSlice), sl ↦*□ ws ∗ ⌜ws[k]? = some w⌝ ∗ w ↦*□ x := by
  unfold ownElements
  iintro ⟨%ws, #Hws, %Hl, #H⟩
  obtain ⟨w, hw⟩ : ∃ w, ws[k]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp hx).1; omega)⟩
  ihave #Hw := BigSepL.bigSepL_lookup (Φ := fun _ y => (y.1 ↦*□ y.2 : IProp GF)) (i := k)
    (x := (w, x)) (by simp [List.getElem?_zip_eq_some, hw, hx]) $$ H
  iexists ws, w
  iframe Hws
  isplitr
  · ipureintro; exact hw
  iexact Hw

set_option hygiene false in
/-- Close a rejection: give back the mode fields and some values of the
written fields, with a non-`nil` error; `ho` states the outcome. -/
macro "witness_finish_reject" : tactic => `(tactic| (
  iapply HΦ
  isplitl [Hwp Hwv Hfl Hver Hb16]
  · iframe; try iexact Hprog
  rw [ho]
  unfold witnessPost
  isplitr
  · ipureintro; simp [interface.mkOk]
  isplitl [Hss]
  · iexists _; iexact Hss
  isplitl [Htc]
  · iexists _; iexact Htc
  iexists _; iexact Hst))

attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- For witness version 0, a recorded program, a data stack of fewer than
`2 ^ 31` items and a witness of fewer than `2 ^ 31` elements,
`VerifyWitnessProgramSpec` holds. -/
theorem wpVerifyWitnessProgram_v0 (C : ScriptCryptoContracts GF)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF)
    (TD : Sig.TapSigDeps GF D) (W : WitnessProgramDeps T)
    (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (wp : GoSlice) (prog : List w8)
    (wv : w64) (fl : w32) (b16 : Bool) (ss : GoSlice) (sl : List GoSlice) (minimal : Bool)
    (stack : List (List w8)) (tbl : Loc) (stagL stagB : GoSlice) (tx : _root_.BtcVerified.Tx)
    (idx : w64) (po : GoSlice) (outs : List (Option _root_.BtcVerified.TxOut)) (hc sigc : Loc)
    (spent : List _root_.BtcVerified.TxOut)
    (hv : wv = W64 0) (hwp : wp ≠ slice.nil) (hstk : stack.length < 2 ^ 31)
    (hwl : wit.length < 2 ^ 31) :
    VerifyWitnessProgramSpec T D TD W vm wsl wit wp prog wv fl b16 ss sl minimal stack tbl
      stagL stagB tx idx po outs hc sigc spent := by
  subst hv
  unfold VerifyWitnessProgramSpec ownWitnessMode ownWitnessGlobals
  wp_start as ⟨⟨Hwp, #Hprog, Hwv, Hfl, Hver, Hb16⟩, Hss, #Hsl, Hcap, Htc, Hst, #Hwit,
    ⟨#Htbl, #Hsucc, #HgL, #HtagL, #HgB, #HtagB, #Hte, #Hie, #Hsg, #Htg⟩, #Hks⟩
  wp_auto
  wp_apply wpIsWitnessVersionActive vm wp (W64 0) (W64 0) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
  rw [decide_eq_false hwp]
  wp_auto
  ihave %Hpl := ownSlice_len $$ Hprog
  have e2 : sint.nat wp.len = (sint.Z wp.len).toNat := rfl
  have hmodel : goWitnessOutcome (hasFlagBit fl flagTaproot) (W64 0).toNat (toU8 prog) b16 wit
      (stack.map toU8) (fun sig => keySpendVerdict W.ops spent tx (sint.Z idx).toNat
        (_root_.BtcVerified.Script.Taproot.annex? wit) (toU8 prog) sig) =
      goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) := by
    simp [goWitnessOutcome]
  rw [hmodel]
  ihave %Hwn := ownWitnessItems_len $$ Hwit
  ihave #Hel := ownElements_of_witnessItems $$ Hwit
  by_cases h20 : prog.length = 20
  · have hl : wp.len = W64 20 := by word
    rw [decide_eq_true hl]
    wp_auto
    by_cases h2 : wit.length = 2
    · have hw2 : wsl.len = W64 2 := by word
      rw [decide_eq_true hw2]
      wp_auto
      wp_apply W.payToPubKeyHash wp prog DFrac.discard h20 $$ [$Hprog] as %r ⟨Hr, -⟩
      imod ownSlice_persist $$ Hr with #Hr
      have hpk : (ofU8 (goPayToPubKeyHash (toU8 prog))).length < 2 ^ 31 := by
        simp [goPayToPubKeyHash, toU8, ofU8, h20]
      rw [FuncUnfold.func_unfold (f := txscript.v2.checkScriptParses) (type_args := [])]
      wp_apply TxscriptTokenizer.wpCheckScriptParses W.le16 W.le32 tbl (W16 0) r _ hpk
        $$ [$Htbl $Hr] as %err %Herr
      rw [show List.map UInt8.ofBitVec (ofU8 (goPayToPubKeyHash (toU8 prog))) =
        goPayToPubKeyHash (toU8 prog) from TxscriptCrypto.toU8_ofU8 _] at Herr
      by_cases ht : (Token.tokenize (goPayToPubKeyHash (toU8 prog))).isSome = true
      · have he : err = interface.nil := Herr.mpr ⟨rfl, ht⟩
        subst he
        wp_auto
        wp_apply wp_slice_literal (V := GoSlice) [r]
        isplitr
        · ipureintro; rfl
        iintro %lit ⟨Hlit, -⟩
        try wp_auto
        wp_apply wp_slice_append_persistent (V := GoSlice) ss sl _ [r] (DFrac.own 1)
          $$ [$Hsl $Hcap $Hlit] as %ss' ⟨#Hss', Hcap', -⟩
        wp_apply wpEngineSetStack vm minimal stack wsl (wit.map ofU8) hstk $$ [$Hst $Hel] as Hst
        wp_apply wpIsWitnessVersionActive vm wp (W64 0) (W64 1) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
        rw [show decide (wp ≠ slice.nil ∧ W64 0 = W64 1) = false by simp]
        wp_auto
        wp_apply wpIsWitnessVersionActive vm wp (W64 0) (W64 0) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
        rw [decide_eq_false hwp]
        wp_auto
        wp_apply wpEngineGetStack W.getStack vm minimal (wit.map ofU8).reverse
          (by simp only [List.length_reverse, List.length_map]; omega)
          $$ [$Hst] as %out ⟨Hst, #Hout⟩
        rw [List.reverse_reverse]
        unfold ownElements
        icases Hout with ⟨%ws, #Hws, %Hwsl, #Hwse⟩
        ihave %Houtl := ownSlice_len $$ Hws
        have e3 : sint.nat out.len = (sint.Z out.len).toNat := rfl
        ihave IH : iprop(∃ (k : w64) (we : GoSlice),
            "i" ∷ i_ptr ↦ k ∗ "witElement" ∷ witElement_ptr ↦ we ∗
            "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z out.len ∧
              ∀ j e, j < (sint.Z k).toNat → wit[j]? = some e → e.length ≤ 520⌝) $$ [i witElement]
        · iexists _, _
          iframe
          ipureintro
          refine ⟨le_refl _, Houtl.2, ?_⟩
          intro j e hj; simp at hj
        wp_for IH
        obtain ⟨hk0, hkl, hall⟩ := Hk
        wp_if_destruct
        · have hlt : (sint.Z k).toNat < ws.length := by omega
          obtain ⟨it, hit⟩ : ∃ it, ws[(sint.Z k).toNat]? = some it :=
            ⟨_, List.getElem?_eq_getElem hlt⟩
          obtain ⟨e, he⟩ : ∃ e, wit[(sint.Z k).toNat]? = some e :=
            ⟨_, List.getElem?_eq_getElem (by simp at Hwsl; omega)⟩
          ihave #Hit := BigSepL.bigSepL_lookup
            (Φ := fun _ x => (x.1 ↦*□ x.2 : IProp GF)) (i := (sint.Z k).toNat) (x := (it, ofU8 e))
            (by simp [List.getElem?_zip_eq_some, hit, he]) $$ Hwse
          ihave %Hitl := ownSlice_len $$ Hit
          rw [ite_eq_left ⟨hk0, Hif⟩]
          wp_apply wp_load_slice_index out (sint.Z k) ws DFrac.discard it hk0 $$ [] as -
          · iframe Hws; ipureintro; exact hit
          have hitn : sint.Z it.len = (e.length : Int) := by
            dsimp only at Hitl
            simp only [TxscriptCrypto.ofU8, List.length_map] at Hitl
            have : sint.nat it.len = (sint.Z it.len).toNat := rfl
            omega
          have c520 : sint.Z (W64 520) = 520 := rfl
          wp_if_destruct
          · simp only [txscript.v2.ErrElementTooBig]
            wp_apply wpScriptError
            wp_for_post
            have ho : goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) =
                .reject := by
              have h20' : (toU8 prog).length = 20 := by simp [toU8, h20]
              have ht' : (Token.tokenize (goPayToPubKeyHash (toU8 prog))).isNone = false := by
                simpa using ht
              have hbad : elementsOk 0 wit.reverse = false :=
                elementsOk_false_of_mem (by omega) (List.mem_reverse.mpr (List.mem_of_getElem? he))
                  (by omega)
              unfold goWitnessOutcome
              simp only [h20', h2, ht', hbad, ↓reduceIte, Bool.false_eq_true]
            witness_finish_reject
          · wp_for_post
            iframe
            iexists _, _
            iframe
            ipureintro
            have hadv : sint.Z (k + W64 1) = sint.Z k + 1 := by word
            refine ⟨by omega, by omega, ?_⟩
            intro j e' hj hj'
            by_cases hjk : j < (sint.Z k).toNat
            · exact hall j e' hjk hj'
            · have : j = (sint.Z k).toNat := by omega
              subst this
              rw [he] at hj'
              cases hj'
              omega
        · have hend : (sint.Z k).toNat = wit.length := by simp at Hwsl; omega
          have ho : goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) =
              .run (goPayToPubKeyHash (toU8 prog)) wit.reverse none := by
            have h20' : (toU8 prog).length = 20 := by simp [toU8, h20]
            have ht' : (Token.tokenize (goPayToPubKeyHash (toU8 prog))).isNone = false := by
              simpa using ht
            have hok : elementsOk 0 wit.reverse = true := by
              apply elementsOk_of_le (by omega)
              intro e he
              obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_reverse.mp he)
              exact hall j e (by rw [hend]; exact (List.getElem?_eq_some_iff.mp hj).1) hj
            unfold goWitnessOutcome
            simp only [h20', h2, ht', hok, ↓reduceIte, Bool.false_eq_true]
          iapply HΦ
          isplitl [Hwp Hwv Hfl Hver Hb16]
          · iframe; try iexact Hprog
          rw [ho]
          unfold witnessPost
          isplitr
          · ipureintro; rfl
          isplitl [Hss Hcap']
          · iexists ss', r
            iframe
            isplitr
            · iexact Hss'
            iexact Hr
          rw [List.map_reverse]
          iframe
      · have he : err ≠ interface.nil := fun h => ht (Herr.mp h).2
        cases err with
        | nil => exact absurd rfl he
        | ok i =>
          wp_auto
          have ho : goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) =
              .reject := by
            have h20' : (toU8 prog).length = 20 := by simp [toU8, h20]
            have ht' : (Token.tokenize (goPayToPubKeyHash (toU8 prog))).isNone = true := by
              simpa using ht
            unfold goWitnessOutcome
            simp only [h20', h2, ht', ↓reduceIte]
          iapply HΦ
          isplitl [Hwp Hwv Hfl Hver Hb16]
          · iframe; try iexact Hprog
          rw [ho]
          unfold witnessPost
          isplitr
          · ipureintro; simp
          isplitl [Hss]
          · iexists _; iexact Hss
          isplitl [Htc]
          · iexists _; iexact Htc
          iexists _; iexact Hst
    · have hw2 : wsl.len ≠ W64 2 := by
        intro h; apply h2; rw [h] at Hwn; rw [← Hwn.1]; rfl
      rw [decide_eq_false hw2]
      wp_auto
      simp only [txscript.v2.ErrWitnessProgramMismatch]
      wp_apply wpScriptError
      have ho : goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) = .reject := by
        simp [goWitnessOutcome, h20, h2, toU8]
      witness_finish_reject
  · have hl : wp.len ≠ W64 20 := by
      intro h; apply h20; rw [h] at Hpl; rw [Hpl.1]; rfl
    rw [decide_eq_false hl]
    wp_auto
    by_cases h32 : prog.length = 32
    · have hl32 : wp.len = W64 32 := by word
      rw [decide_eq_true hl32]
      wp_auto
      rcases hlast : wit.getLast? with _ | s
      · have hw0 : wit = [] := List.getLast?_eq_none_iff.mp hlast
        have hz : wsl.len = W64 0 := by
          subst hw0
          apply BitVec.eq_of_toInt_eq
          simp only [List.length_nil] at Hwn
          simp only [sint.Z] at Hwn
          simp; omega
        rw [decide_eq_true hz]
        wp_auto
        simp only [txscript.v2.ErrWitnessProgramEmpty]
        wp_apply wpScriptError
        have ho : goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) = .reject := by
          have h32' : (toU8 prog).length = 32 := by simp [toU8, h32]
          unfold goWitnessOutcome
          simp [h32', hlast]
        witness_finish_reject
      · have hne : wit ≠ [] := by rintro rfl; simp at hlast
        have hpos : 0 < wit.length := List.length_pos_of_ne_nil hne
        have hz : wsl.len ≠ W64 0 := by
          intro h; rw [h] at Hwn; have := Hwn.1; simp at this; omega
        rw [decide_eq_false hz]
        wp_auto
        have hsl : wit[wit.length - 1]? = some s := by
          rw [← List.getLast?_eq_getElem?]; exact hlast
        have hsl' : (wit.map ofU8)[wit.length - 1]? = some (ofU8 s) := by
          rw [List.getElem?_map, hsl]; rfl
        ihave ⟨%ws, %w, #Hws, %Hw, #Hs⟩ := ownElements_lookup wsl _ _ _ hsl' $$ Hel
        ihave %Hwsl := ownSlice_len $$ Hws
        have hidx : sint.Z (wsl.len - W64 1) = ((wit.length - 1 : Nat) : Int) := by
          have : sint.Z wsl.len = (wit.length : Int) := by omega
          word
        rw [hidx, ite_eq_left ⟨by omega, by omega⟩]
        wp_apply wp_load_slice_index wsl ((wit.length - 1 : Nat) : Int) ws DFrac.discard w
          (by omega) $$ [] as -
        · iframe Hws; ipureintro; simpa using Hw
        ihave %Hsl := ownSlice_len $$ Hs
        have hsn : sint.Z w.len = (s.length : Int) := by
          simp only [TxscriptCrypto.ofU8, List.length_map] at Hsl
          have : sint.nat w.len = (sint.Z w.len).toNat := rfl
          omega
        have c10000 : sint.Z (W64 10000) = 10000 := rfl
        have h20' : (toU8 prog).length ≠ 20 := by simp [toU8, h32]
        have h32' : (toU8 prog).length = 32 := by simp [toU8, h32]
        by_cases hbig : 10000 < s.length
        · rw [decide_eq_true (by omega)]
          wp_auto
          simp only [txscript.v2.ErrScriptTooBig]
          wp_apply wpScriptError
          have ho : goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) =
              .reject := by
            unfold goWitnessOutcome
            simp [h32', hlast, hbig]
          witness_finish_reject
        · rw [decide_eq_false (by omega)]
          wp_auto
          wp_apply TxscriptCrypto.wpSha256 C w (ofU8 s) DFrac.discard $$ [$Hs] as -
          rw [TxscriptCrypto.toU8_ofU8]
          ihave Hhash := slice_array (GF := GF) witnessHash_ptr _ _
            (by simp [_root_.BtcVerified.Sha256.sha256_length]) $$ witnessHash
          rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) witnessHash_ptr) (W64 32 - W64 0)
              (W64 32 - W64 0) = slice.mk witnessHash_ptr (W64 32) (W64 32) by
            rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
          wp_apply W.bytesEqual _ wp (DFrac.own 1) DFrac.discard _ prog $$ [$Hhash $Hprog] as -
          have heqh : decide (ofU8 (_root_.BtcVerified.Sha256.sha256 s) = prog) =
              decide (_root_.BtcVerified.Sha256.sha256 s = toU8 prog) := by
            apply decide_eq_decide.mpr
            constructor
            · rintro h; rw [← h, TxscriptCrypto.toU8_ofU8]
            · intro h; rw [h, TxscriptCrypto.ofU8_toU8]
          rw [heqh]
          by_cases hh : _root_.BtcVerified.Sha256.sha256 s = toU8 prog
          · rw [decide_eq_true hh]
            wp_auto
            rw [FuncUnfold.func_unfold (f := txscript.v2.checkScriptParses) (type_args := [])]
            wp_apply TxscriptTokenizer.wpCheckScriptParses W.le16 W.le32 tbl (W16 0) w _
              (by simp [TxscriptCrypto.ofU8]; omega) $$ [$Htbl $Hs] as %err %Herr
            rw [show List.map UInt8.ofBitVec (ofU8 s) = s from TxscriptCrypto.toU8_ofU8 _] at Herr
            by_cases ht : (Token.tokenize s).isSome = true
            · have he : err = interface.nil := Herr.mpr ⟨rfl, ht⟩
              subst he
              wp_auto
              wp_apply wp_slice_literal (V := GoSlice) [w]
              isplitr
              · ipureintro; rfl
              iintro %lit ⟨Hlit, -⟩
              try wp_auto
              wp_apply wp_slice_append_persistent (V := GoSlice) ss sl _ [w] (DFrac.own 1)
                $$ [$Hsl $Hcap $Hlit] as %ss' ⟨#Hss', Hcap', -⟩
              ihave %Hwf := ownSlice_wf $$ Hws
              have hk1 : 0 ≤ sint.Z (wsl.len - W64 1) ∧ sint.Z (wsl.len - W64 1) ≤ sint.Z wsl.len :=
                ⟨by omega, by omega⟩
              rw [ite_eq_left ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega,
                by omega⟩]
              have htake : (wit.map ofU8).take (sint.nat (wsl.len - W64 1)) =
                  wit.dropLast.map ofU8 := by
                rw [List.dropLast_eq_take, List.map_take]
                congr 1
                have : sint.nat (wsl.len - W64 1) = (sint.Z (wsl.len - W64 1)).toNat := rfl
                omega
              ihave #Hel' : ownElements (slice.slice wsl GoSlice (W64 0) (wsl.len - W64 1))
                  (wit.dropLast.map ofU8) $$ [Hel]
              · rw [← htake]
                iapply ownElements_take wsl _ (wsl.len - W64 1) hk1
                iexact Hel
              wp_auto
              wp_apply wpEngineSetStack vm minimal stack _ _ hstk $$ [$Hst $Hel'] as Hst
              wp_apply wpIsWitnessVersionActive vm wp (W64 0) (W64 1) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
              rw [show decide (wp ≠ slice.nil ∧ W64 0 = W64 1) = false by simp]
              wp_auto
              wp_apply wpIsWitnessVersionActive vm wp (W64 0) (W64 0) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
              rw [decide_eq_false hwp]
              wp_auto
              wp_apply wpEngineGetStack W.getStack vm minimal (wit.dropLast.map ofU8).reverse
                (by simp only [List.length_reverse, List.length_map, List.length_dropLast]; omega)
                $$ [$Hst] as %out ⟨Hst, #Hout⟩
              rw [List.reverse_reverse]
              unfold ownElements
              icases Hout with ⟨%ws2, #Hws2, %Hwsl2, #Hwse⟩
              ihave %Houtl := ownSlice_len $$ Hws2
              have e3 : sint.nat out.len = (sint.Z out.len).toNat := rfl
              ihave IH : iprop(∃ (k : w64) (we : GoSlice),
                  "i" ∷ i_ptr ↦ k ∗ "witElement" ∷ witElement_ptr ↦ we ∗
                  "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z out.len ∧
                    ∀ j e, j < (sint.Z k).toNat → wit.dropLast[j]? = some e → e.length ≤ 520⌝)
                  $$ [i witElement]
              · iexists _, _
                iframe
                ipureintro
                refine ⟨le_refl _, Houtl.2, ?_⟩
                intro j e hj; simp at hj
              wp_for IH
              obtain ⟨hk0, hkl, hall⟩ := Hk
              wp_if_destruct
              · have hlt : (sint.Z k).toNat < ws2.length := by omega
                obtain ⟨it, hit⟩ : ∃ it, ws2[(sint.Z k).toNat]? = some it :=
                  ⟨_, List.getElem?_eq_getElem hlt⟩
                obtain ⟨e, he⟩ : ∃ e, wit.dropLast[(sint.Z k).toNat]? = some e :=
                  ⟨_, List.getElem?_eq_getElem (by simp only [List.length_map] at Hwsl2; omega)⟩
                ihave #Hit := BigSepL.bigSepL_lookup
                  (Φ := fun _ x => (x.1 ↦*□ x.2 : IProp GF)) (i := (sint.Z k).toNat)
                  (x := (it, ofU8 e))
                  (List.getElem?_zip_eq_some.mpr ⟨hit, by rw [List.getElem?_map, he]; rfl⟩) $$ Hwse
                ihave %Hitl := ownSlice_len $$ Hit
                rw [ite_eq_left ⟨hk0, Hif⟩]
                wp_apply wp_load_slice_index out (sint.Z k) ws2 DFrac.discard it hk0 $$ [] as -
                · iframe Hws2; ipureintro; exact hit
                have hitn : sint.Z it.len = (e.length : Int) := by
                  dsimp only at Hitl
                  simp only [TxscriptCrypto.ofU8, List.length_map] at Hitl
                  have : sint.nat it.len = (sint.Z it.len).toNat := rfl
                  omega
                have c520 : sint.Z (W64 520) = 520 := rfl
                wp_if_destruct
                · simp only [txscript.v2.ErrElementTooBig]
                  wp_apply wpScriptError
                  wp_for_post
                  have ho : goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) =
                      .reject := by
                    have ht' : (Token.tokenize s).isNone = false := by simpa using ht
                    have hbad : elementsOk 0 wit.dropLast.reverse = false :=
                      elementsOk_false_of_mem (by omega)
                        (List.mem_reverse.mpr (List.mem_of_getElem? he)) (by omega)
                    unfold goWitnessOutcome
                    simp [h32', hlast, hbig, hh, ht', hbad]
                  witness_finish_reject
                · wp_for_post
                  iframe
                  iexists _, _
                  iframe
                  ipureintro
                  have hadv : sint.Z (k + W64 1) = sint.Z k + 1 := by word
                  refine ⟨by omega, by omega, ?_⟩
                  intro j e' hj hj'
                  by_cases hjk : j < (sint.Z k).toNat
                  · exact hall j e' hjk hj'
                  · have : j = (sint.Z k).toNat := by omega
                    subst this
                    rw [he] at hj'
                    cases hj'
                    omega
              · have hend : (sint.Z k).toNat = wit.dropLast.length := by simp at Hwsl2 ⊢; omega
                have ho : goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) =
                    .run s wit.dropLast.reverse none := by
                  have ht' : (Token.tokenize s).isNone = false := by simpa using ht
                  have hok : elementsOk 0 wit.dropLast.reverse = true := by
                    apply elementsOk_of_le (by omega)
                    intro e he
                    obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_reverse.mp he)
                    exact hall j e (by rw [hend]; exact (List.getElem?_eq_some_iff.mp hj).1) hj
                  unfold goWitnessOutcome
                  simp [h32', hlast, hbig, hh, ht', hok]
                iapply HΦ
                isplitl [Hwp Hwv Hfl Hver Hb16]
                · iframe; try iexact Hprog
                rw [ho]
                unfold witnessPost
                isplitr
                · ipureintro; rfl
                isplitl [Hss Hcap']
                · iexists ss', w
                  iframe
                  isplitr
                  · iexact Hss'
                  iexact Hs
                rw [List.map_reverse]
                iframe
            · have he : err ≠ interface.nil := fun h => ht (Herr.mp h).2
              cases err with
              | nil => exact absurd rfl he
              | ok i =>
                wp_auto
                have ho : goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) =
                    .reject := by
                  have ht' : (Token.tokenize s).isNone = true := by simpa using ht
                  unfold goWitnessOutcome
                  simp [h32', hlast, hbig, hh, ht']
                iapply HΦ
                isplitl [Hwp Hwv Hfl Hver Hb16]
                · iframe; try iexact Hprog
                rw [ho]
                unfold witnessPost
                isplitr
                · ipureintro; simp
                isplitl [Hss]
                · iexists _; iexact Hss
                isplitl [Htc]
                · iexists _; iexact Htc
                iexists _; iexact Hst
          · rw [decide_eq_false hh]
            wp_auto
            simp only [txscript.v2.ErrWitnessProgramMismatch]
            wp_apply wpScriptError
            have ho : goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) =
                .reject := by
              unfold goWitnessOutcome
              simp [h32', hlast, hbig, hh]
            witness_finish_reject
    · have hl32 : wp.len ≠ W64 32 := by
        intro h; apply h32; rw [h] at Hpl; rw [Hpl.1]; rfl
      rw [decide_eq_false hl32]
      wp_auto
      simp only [txscript.v2.ErrWitnessProgramWrongLength]
      wp_apply wpScriptError
      have ho : goWitnessOutcome false 0 (toU8 prog) b16 wit [] (fun _ => false) = .reject := by
        unfold goWitnessOutcome
        simp [h20, h32]
      witness_finish_reject

end

end
end Setup
end TxscriptEngine
end Perennial
