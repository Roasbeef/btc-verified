import Txscript.Engine.Setup.WitnessProgramV0

/-!
  # `verifyWitnessProgram` on programs without rules

  For a witness version other than 0 that is not an unwrapped 32-byte
  version 1 program, the method (`engine.go`, fork commit `47c2e87`) checks
  for a pay-to-anchor program (`IsPayToAnchorWitnessProgram`), then, with the
  DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM flag off, accepts in both cases with
  `witnessProgramAcceptStack`: the data stack the previous script left must
  have a true top, and is reduced to its bottom element. Under witness
  version 1 the method then checks that element against the 520-byte limit
  (and the stack against 1,000 elements).

  Snapshot bodies unfolded: `Engine.verifyWitnessProgram`,
  `Engine.isWitnessVersionActive`, `IsPayToAnchorWitnessProgram`,
  `Engine.witnessProgramAcceptStack`, `Engine.hasFlag`, `Engine.GetStack`,
  `scriptError`; through its triple, `stack.Depth`; assumed:
  `WitnessProgramDeps`.

  Checked claims:
  * `wpVerifyWitnessProgram_other_gen`: `VerifyWitnessProgramSpecWith` holds
    for a version other than 0, outside the unwrapped 32-byte version 1 case,
    for a recorded program and a data stack of fewer than `2 ^ 31` items,
    with the DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM flag off when `Exact`
    holds; with the flag set the method returns an error.
  * `wpVerifyWitnessProgram_other`: its corollary `VerifyWitnessProgramSpec`
    with the flag off.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open _root_.BtcLean.Script (Token)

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
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
variable [FuncUnfold txscript.v2.IsPayToAnchorWitnessProgram []
  txscript.v2.IsPayToAnchorWitnessProgram.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- The bottom element of a stack of Go byte lists, as Lean bytes. -/
theorem getLast_map_toU8 (stack : List (List w8)) :
    (stack.map toU8).getLast?.getD [] = toU8 (stack.getLast?.getD []) := by
  rw [List.getLast?_map]
  cases stack.getLast? <;> rfl

-- The DISCOURAGE error branch adds a goal to each of the four program cases.
set_option maxHeartbeats 1000000 in
/-- For a version other than 0, outside the unwrapped 32-byte version 1 case,
with the DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM flag off, a recorded program
and a data stack of fewer than `2 ^ 31` items, `VerifyWitnessProgramSpec`
holds. -/
theorem wpVerifyWitnessProgram_other_gen
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF)
    (TD : Sig.TapSigDeps GF D) (W : WitnessProgramDeps T)
    (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (wp : GoSlice) (prog : List w8)
    (wv : w64) (fl : w32) (b16 : Bool) (ss : GoSlice) (sl : List GoSlice) (minimal : Bool)
    (stack : List (List w8)) (tbl : Loc) (stagL stagB : GoSlice) (tx : _root_.BtcLean.Tx)
    (idx : w64) (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (R : IProp GF) [Persistent R] (kv : List UInt8 → Bool) (Exact : Prop)
    (hv : wv ≠ W64 0) (htc : ¬ (wv = W64 1 ∧ prog.length = 32 ∧ b16 = false))
    (hpol : Exact → hasFlagBit fl flagDiscourageUpgradeableWitnessProgram = false)
    (hwp : wp ≠ slice.nil) (hstk : stack.length < 2 ^ 31) :
    VerifyWitnessProgramSpecWith T D TD vm wsl wit wp prog wv fl b16 ss sl minimal stack tbl
      stagL stagB tx idx po outs hc sigc R kv Exact := by
  unfold VerifyWitnessProgramSpecWith ownWitnessMode ownWitnessGlobals
  wp_start as ⟨⟨Hwp, #Hprog, Hwv, Hfl, Hver, Hb16⟩, Hss, #Hsl, Hcap, Htc, Hst, #Hwit,
    ⟨#Htbl, #Hsucc, #HgL, #HtagL, #HgB, #HtagB, #Hte, #Hie, #Hsg, #Htg⟩, #Hks⟩
  ihave %Hpl := ownSlice_len $$ Hprog
  have e2 : sint.nat wp.len = (sint.Z wp.len).toNat := rfl
  have hv0 : wv.toNat ≠ 0 := fun h => hv (by apply BitVec.eq_of_toNat_eq; simpa using h)
  have hv1 : wv.toNat = 1 ↔ wv = W64 1 := by
    constructor
    · intro h; apply BitVec.eq_of_toNat_eq; simpa using h
    · rintro rfl; rfl
  have hmodel : goWitnessOutcome (hasFlagBit fl flagTaproot) wv.toNat (toU8 prog) b16 wit
      (stack.map toU8) kv =
      match stack.map toU8 with
      | [] => .rejectStack
      | top :: _ =>
        if _root_.BtcLean.Script.castToBool top then
          if wv.toNat = 1 ∧ 520 < ((stack.map toU8).getLast?.getD []).length then .rejectStack
          else .keepBottom ((stack.map toU8).getLast?.getD [])
        else .rejectStack := by
    unfold goWitnessOutcome
    have htc' : ¬ (wv.toNat = 1 ∧ (toU8 prog).length = 32 ∧ b16 = false) := by
      rintro ⟨h1, h2, h3⟩; exact htc ⟨hv1.mp h1, by simpa [toU8] using h2, h3⟩
    rw [ite_eq_right hv0, ite_eq_right htc']
    rfl
  rw [hmodel]
  wp_auto
  wp_apply wpIsWitnessVersionActive vm wp wv (W64 0) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
  rw [decide_eq_false (show ¬ (wp ≠ slice.nil ∧ wv = W64 0) from fun h => hv h.2)]
  wp_auto
  wp_apply wpIsWitnessVersionActive vm wp wv (W64 1) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
  by_cases hw1 : wv = W64 1
  on_goal 1 =>
    rw [decide_eq_true (show wp ≠ slice.nil ∧ wv = W64 1 from ⟨hwp, hw1⟩)]
    wp_auto
    by_cases h32 : prog.length = 32
    on_goal 1 =>
      have hl : wp.len = W64 32 := by word
      have hb : b16 = true := by
        cases b16
        · exact absurd ⟨hw1, h32, rfl⟩ htc
        · rfl
      rw [decide_eq_true hl]
      wp_auto
      rw [hb]
      wp_auto
    on_goal 2 =>
      have hl : wp.len ≠ W64 32 := by
        intro h; apply h32; rw [h] at Hpl; rw [Hpl.1]; rfl
      rw [decide_eq_false hl]
      wp_auto
  on_goal 3 =>
    rw [decide_eq_false (show ¬ (wp ≠ slice.nil ∧ wv = W64 1) from fun h => hw1 h.2)]
    wp_auto
  all_goals
    wp_apply wpIsPayToAnchorWitnessProgram W.bytesEqual wv wp prog $$ [$Hprog]
  -- Pay-to-anchor and every other program go to `witnessProgramAcceptStack`.
  all_goals
    by_cases hpa : wv = W64 1 ∧ prog = [W8 78, W8 115]
    all_goals first
      | (rw [decide_eq_true hpa]
         try wp_auto
         cases b16 <;> (try wp_auto))
      | (rw [decide_eq_false hpa]
         try wp_auto)
  all_goals
    try (wp_apply wpHasFlag vm fl (W32 8192) $$ [$Hfl] as Hfl
         cases hW : hasFlagBit fl (W32 8192)
         on_goal 2 => (
           -- DISCOURAGE_UPGRADEABLE_WITNESS_PROGRAM: an error where the outcome
           -- accepts or rejects
           have hnex : ¬ Exact := fun hx => by
             have h2 : hasFlagBit fl (W32 8192) = false := hpol hx
             rw [h2] at hW; cases hW
           wp_auto
           wp_apply wpScriptError
           iapply HΦ
           isplitl [Hwp Hwv Hfl Hver Hb16]
           · iframe; try iexact Hprog
           iright
           isplitr
           · ipureintro; exact hnex
           unfold witnessPost
           isplitr
           · ipureintro; simp [interface.mkOk]
           isplitl [Hss]
           · iexists _; iexact Hss
           isplitl [Htc]
           · iexists _; iexact Htc
           iexists _; iexact Hst)
         wp_auto)
    try wp_auto
    wp_apply wpWitnessProgramAcceptStack vm minimal stack hstk $$ [$Hst] as %err Hpost
    by_cases htt : topTrue stack = true
    · simp only [htt, ↓reduceIte]
      icases Hpost with ⟨%Herr, Hst⟩
      subst Herr
      wp_auto
      obtain ⟨top, rest, hsr, htop⟩ : ∃ top rest, stack = top :: rest ∧
          _root_.BtcLean.Script.castToBool (toU8 top) = true := by
        cases stack with
        | nil => simp [topTrue] at htt
        | cons top rest => exact ⟨top, rest, rfl, htt⟩
      have hlast : (stack.map toU8).getLast?.getD [] = toU8 (stack.getLast?.getD []) :=
        getLast_map_toU8 stack
      have hm : ∀ (P : Prop) [Decidable P],
          (match stack.map toU8 with
            | [] => WitnessOutcome.rejectStack
            | top :: _ =>
              if _root_.BtcLean.Script.castToBool top then
                if P then WitnessOutcome.rejectStack
                else .keepBottom ((stack.map toU8).getLast?.getD [])
              else .rejectStack) =
          if P then .rejectStack else .keepBottom (toU8 (stack.getLast?.getD [])) := by
        intro P _
        split
        · rename_i h; rw [hsr] at h; cases h
        · rename_i top' rest' h
          rw [hsr] at h
          simp only [List.map_cons, List.cons.injEq] at h
          rw [← h.1, htop, hlast]
          rfl
      rw [hm]
      wp_apply wpIsWitnessVersionActive vm wp wv (W64 1) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
      by_cases hw1 : wv = W64 1
      · rw [decide_eq_true (show wp ≠ slice.nil ∧ wv = W64 1 from ⟨hwp, hw1⟩)]
        wp_auto
        wp_apply wpDepth _ minimal _ $$ [$Hst] as Hst
        simp only [List.length_singleton, Nat.cast_one]
        rw [show decide (sint.Z (W32 1000) < sint.Z (W32 1)) = false by decide]
        wp_auto
        wp_apply wpEngineGetStack W.getStack vm minimal [stack.getLast?.getD []] (by simp)
          $$ [$Hst] as %out ⟨Hst, #Hout⟩
        simp only [List.reverse_singleton]
        unfold ownElements
        icases Hout with ⟨%ws2, #Hws2, %Hwsl2, #Hwse⟩
        ihave %Houtl := ownSlice_len $$ Hws2
        have e3 : sint.nat out.len = (sint.Z out.len).toNat := rfl
        ihave IH : iprop(∃ (k : w64) (we : GoSlice),
            "i" ∷ i_ptr ↦ k ∗ "witElement" ∷ witElement_ptr ↦ we ∗
            "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z out.len ∧
              ∀ j e, j < (sint.Z k).toNat → [stack.getLast?.getD []][j]? = some e → e.length ≤ 520⌝)
            $$ [i witElement]
        · iexists _, _
          iframe
          ipureintro
          refine ⟨le_refl _, Houtl.2, ?_⟩
          intro j e hj; simp at hj
        wp_for IH
        obtain ⟨hk0, hkl, hall⟩ := Hk
        wp_if_destruct
        · have hlt : (sint.Z k).toNat < ws2.length := by have := Houtl.1; omega
          obtain ⟨it, hit⟩ : ∃ it, ws2[(sint.Z k).toNat]? = some it :=
            ⟨_, List.getElem?_eq_getElem hlt⟩
          obtain ⟨e, he⟩ : ∃ e, [stack.getLast?.getD []][(sint.Z k).toNat]? = some e :=
            ⟨_, List.getElem?_eq_getElem (by simp only [List.length_singleton] at Hwsl2 ⊢; omega)⟩
          ihave #Hit := BigSepL.bigSepL_lookup
            (Φ := fun _ x => (x.1 ↦*□ x.2 : IProp GF)) (i := (sint.Z k).toNat)
            (x := (it, e)) (List.getElem?_zip_eq_some.mpr ⟨hit, he⟩) $$ Hwse
          ihave %Hitl := ownSlice_len $$ Hit
          rw [ite_eq_left (show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z out.len from ⟨hk0, Hif⟩)]
          wp_apply wp_load_slice_index out (sint.Z k) ws2 DFrac.discard it hk0 $$ [] as -
          · iframe Hws2; ipureintro; exact hit
          have hitn : sint.Z it.len = (e.length : Int) := by
            dsimp only at Hitl
            have : sint.nat it.len = (sint.Z it.len).toNat := rfl
            omega
          have c520 : sint.Z (W64 520) = 520 := rfl
          have hk0' : (sint.Z k).toNat = 0 := by
            simp only [List.length_singleton] at Hwsl2; omega
          rw [hk0'] at he
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          wp_if_destruct
          · simp only [txscript.v2.ErrElementTooBig]
            wp_apply wpScriptError
            wp_for_post
            have hc : wv.toNat = 1 ∧ 520 < ((stack.map toU8).getLast?.getD []).length := by
              refine ⟨hv1.mpr hw1, ?_⟩
              rw [hlast]
              simp only [toU8, List.length_map]
              omega
            rw [ite_eq_left hc]
            iapply HΦ
            isplitl [Hwp Hwv Hfl Hver Hb16]
            · iframe; try iexact Hprog
            ileft
            unfold witnessPost
            isplitr
            · ipureintro; simp [interface.mkOk]
            isplitl [Hss]
            · iexists _; iexact Hss
            isplitl [Htc]
            · iexists _; iexact Htc
            iexists _; iexact Hst
          · wp_for_post
            iframe
            iexists _, _
            iframe
            ipureintro
            have hadv : sint.Z (k + W64 1) = sint.Z k + 1 := by word
            refine ⟨by omega, by omega, ?_⟩
            intro j e' hj hj'
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj'
            subst hj'
            omega
        · have hend : (sint.Z k).toNat = 1 := by
            simp only [List.length_singleton] at Hwsl2; omega
          have hsmall : (stack.getLast?.getD []).length ≤ 520 :=
            hall 0 (stack.getLast?.getD []) (by omega) rfl
          have hc : ¬ (wv.toNat = 1 ∧ 520 < ((stack.map toU8).getLast?.getD []).length) := by
            rintro ⟨-, h⟩
            rw [hlast] at h
            simp only [toU8, List.length_map] at h
            omega
          rw [ite_eq_right hc]
          iapply HΦ
          isplitl [Hwp Hwv Hfl Hver Hb16]
          · iframe; try iexact Hprog
          ileft
          unfold witnessPost
          isplitr
          · ipureintro; rfl
          rw [TxscriptCrypto.ofU8_toU8]
          iframe
      · rw [decide_eq_false (show ¬ (wp ≠ slice.nil ∧ wv = W64 1) from fun h => hw1 h.2)]
        wp_auto
        wp_apply wpIsWitnessVersionActive vm wp wv (W64 0) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
        rw [decide_eq_false (show ¬ (wp ≠ slice.nil ∧ wv = W64 0) from fun h => hv h.2)]
        wp_auto
        iapply HΦ
        isplitl [Hwp Hwv Hfl Hver Hb16]
        · iframe; try iexact Hprog
        ileft
        have hw1' : ¬ (wv.toNat = 1 ∧
            520 < ((stack.map toU8).getLast?.getD []).length) := fun h => hw1 (hv1.mp h.1)
        rw [ite_eq_right hw1']
        unfold witnessPost
        isplitr
        · ipureintro; rfl
        rw [TxscriptCrypto.ofU8_toU8]
        iframe
    · simp only [htt, Bool.false_eq_true, ↓reduceIte]
      icases Hpost with ⟨%Herr, Hst⟩
      cases err with
      | nil => exact absurd rfl Herr
      | ok i =>
        wp_auto
        have ho : (match stack.map toU8 with
            | [] => WitnessOutcome.rejectStack
            | top :: _ =>
              if _root_.BtcLean.Script.castToBool top then
                if wv.toNat = 1 ∧ 520 < ((stack.map toU8).getLast?.getD []).length then
                  WitnessOutcome.rejectStack
                else .keepBottom ((stack.map toU8).getLast?.getD [])
              else .rejectStack) = .rejectStack := by
          cases stack with
          | nil => rfl
          | cons top rest =>
            simp only [topTrue, Bool.not_eq_true] at htt
            simp only [List.map_cons]
            rw [show _root_.BtcLean.Script.castToBool (toU8 top) = false from htt]
            rfl
        iapply HΦ
        isplitl [Hwp Hwv Hfl Hver Hb16]
        · iframe; try iexact Hprog
        ileft
        rw [ho]
        unfold witnessPost
        isplitr
        · ipureintro; simp
        isplitl [Hss]
        · iexists _; iexact Hss
        isplitl [Htc]
        · iexists _; iexact Htc
        iexists _; iexact Hst


/-- For a version other than 0, outside the unwrapped 32-byte version 1 case,
with the DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM flag off, a recorded program
and a data stack of fewer than `2 ^ 31` items, `VerifyWitnessProgramSpec`
holds. -/
theorem wpVerifyWitnessProgram_other
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF)
    (TD : Sig.TapSigDeps GF D) (W : WitnessProgramDeps T)
    (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (wp : GoSlice) (prog : List w8)
    (wv : w64) (fl : w32) (b16 : Bool) (ss : GoSlice) (sl : List GoSlice) (minimal : Bool)
    (stack : List (List w8)) (tbl : Loc) (stagL stagB : GoSlice) (tx : _root_.BtcLean.Tx)
    (idx : w64) (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (spent : List _root_.BtcLean.TxOut)
    (hv : wv ≠ W64 0) (htc : ¬ (wv = W64 1 ∧ prog.length = 32 ∧ b16 = false))
    (hpol : hasFlagBit fl flagDiscourageUpgradeableWitnessProgram = false)
    (hwp : wp ≠ slice.nil) (hstk : stack.length < 2 ^ 31) :
    VerifyWitnessProgramSpec T D TD W vm wsl wit wp prog wv fl b16 ss sl minimal stack tbl
      stagL stagB tx idx po outs hc sigc spent := by
  have G := wpVerifyWitnessProgram_other_gen T D TD W vm wsl wit wp prog wv fl b16 ss sl
    minimal stack tbl stagL stagB tx idx po outs hc sigc
    iprop(True)
    (fun sig => keySpendVerdict W.ops spent tx (sint.Z idx).toNat
      (_root_.BtcLean.Script.Taproot.annex? wit) (toU8 prog) sig) True hv htc (fun _ => hpol)
    hwp hstk
  have hk : ¬ keyPathInputs prog wv fl b16 := fun h => htc ⟨h.1, h.2.1, h.2.2.1⟩
  unfold VerifyWitnessProgramSpecWith at G
  unfold VerifyWitnessProgramSpec
  rw [ownKeySpendInputs_eq]
  unfold ownKeySpendInputsWith at G ⊢
  simp only [hk, ↓reduceIte] at G ⊢
  iintro %Φ Hpre HΦ
  iapply G $$ [$Hpre]
  inext
  iintro %err ⟨Hm, Hpost⟩
  icases Hpost with (Hpost | ⟨%Hf, -⟩)
  · iapply HΦ; iframe
  · exact absurd trivial Hf

end

end
end Setup
end TxscriptEngine
end Perennial
