import Txscript.Engine.Setup.WitnessDetect
import Txscript.Engine.Setup.CanonicalPush
import Txscript.Tokenizer.FinalData
import TxscriptScriptNum

/-!
  # `buildWitnessProgram`: native and P2SH-nested witness programs

  Under the witness flag, `NewEngine` calls `vm.buildWitnessProgram(scriptSig,
  scriptPubKey, hasWitness)`. It records a witness program in
  `vm.witnessVersion` and `vm.witnessProgram`, or rejects the spend:

  * a scriptPubKey that is a witness program is the program, and the
    scriptSig must then be empty;
  * otherwise, with `vm.bip16` set, a non-empty push-only scriptSig whose
    final push is a witness program makes that push the program, and the
    scriptSig must then be exactly the canonical push of it;
  * with no program found, a non-empty witness is rejected.

  `buildOutcome` states this in the Lean rule's vocabulary (`witnessProgram?`,
  `isPushOnly`, `pushEncoding`) and `Token.finalData`, the data of the
  script's final token; `wpBuildWitnessProgram` proves the Go method computes
  it.

  Snapshot bodies unfolded: `Engine.buildWitnessProgram` (`Engine.lean`),
  `IsWitnessProgram`, `ExtractWitnessProgramInfo`, `IsPushOnlyScript`,
  `finalOpcodeData`, `MakeScriptTokenizer`, `scriptError`,
  `canonicalDataPushScript` (`CanonicalPush.lean`); taken as hypotheses: the
  contracts `IsWitnessProgramScriptContract` and
  `ExtractWitnessProgramInfoContract` (proved from the snapshot in
  `WitnessContractsProved.lean`), `bytes.Equal` (`BytesEqualContract`), and
  the tokenizer's two `binary.LittleEndian` contracts. The
  `ScriptBuilderContract` parameter is no longer used by the proof.

  Checked claims:
  * `wpBuildWitnessProgram`: the method returns a `nil` error exactly when
    `buildOutcome` succeeds; on a recorded program the two fields hold its
    version and a read-only slice of its bytes, and otherwise they are
    unchanged.
  * `length_of_witnessProgram?`: a witness program has 4 to 42 bytes.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer
open _root_.BtcVerified.Script (witnessProgram? isPushOnly pushEncoding Token)

namespace TxscriptEngine
namespace Setup
noncomputable section

/-- The witness program `buildWitnessProgram` records for a scriptSig, a
scriptPubKey, the engine's P2SH bit and whether the input has a witness:
`.ok (some (version, program))`, `.ok none` for none, or `.error ()` for a
rejection. -/
def buildOutcome (bip16 : Bool) (sig pk : List UInt8) (hasWitness : Bool) :
    Except Unit (Option (Nat × List UInt8)) :=
  match witnessProgram? pk with
  | some info => if sig = [] then .ok (some info) else .error ()
  | none =>
    let nested : Option (List UInt8 × Nat × List UInt8) :=
      if bip16 = true ∧ sig ≠ [] ∧ isPushOnly sig = true then
        (Token.finalData sig).bind fun redeem => (witnessProgram? redeem).map (redeem, ·)
      else none
    match nested with
    | some (redeem, info) => if sig = pushEncoding redeem then .ok (some info) else .error ()
    | none => if hasWitness then .error () else .ok none

/-- A script the rule reads as a witness program has 4 to 42 bytes. -/
theorem length_of_witnessProgram? {s : List UInt8} {info : Nat × List UInt8}
    (h : witnessProgram? s = some info) : 4 ≤ s.length ∧ s.length ≤ 42 := by
  unfold witnessProgram? at h
  split at h
  · split at h
    · rename_i hc
      exact ⟨hc.1, hc.2.1⟩
    · cases h
  · cases h

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.ScriptBuilder.TypeAssumptions]
variable [txscript.v2.ScriptBuilderOpt.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [FuncUnfold txscript.v2.IsPushOnlyScript [] txscript.v2.IsPushOnlyScript.impl]
variable [FuncUnfold txscript.v2.finalOpcodeData [] txscript.v2.finalOpcodeData.impl]
variable [FuncUnfold txscript.v2.IsWitnessProgram [] txscript.v2.IsWitnessProgram.impl]
variable [FuncUnfold txscript.v2.ExtractWitnessProgramInfo []
  txscript.v2.ExtractWitnessProgramInfo.impl]
variable [FuncUnfold txscript.v2.canonicalDataPushScript []
  txscript.v2.canonicalDataPushScript.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

set_option hygiene false in
/-- The end of `buildWitnessProgram` with no program found: a witness is
rejected, otherwise `nil` is returned; `ho` states the outcome. -/
local macro "finish_noProgram" : tactic => `(tactic| (
  rw [ho]
  cases hasWitness
  · simp only [Bool.false_eq_true, ite_false]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; rfl
  · simp only [ite_true]
    wp_auto
    simp only [txscript.v2.ErrWitnessUnexpected]
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro; simp [interface.mkOk]))

-- `hBuilder` is kept so the statement is unchanged; the body now builds the
-- canonical push with `canonicalDataPushScript` and does not reach the builder.
set_option linter.unusedVariables false in
/-- For the fork's opcode table, a read-only scriptSig shorter than `2 ^ 31`
bytes and a read-only scriptPubKey, `vm.buildWitnessProgram(scriptSig,
scriptPubKey, hasWitness)` leaves `vm.bip16` unchanged and: when
`buildOutcome` rejects, returns a non-`nil` error with the witness fields
unchanged; when it finds no program, returns `nil` with them unchanged; and
when it finds version `v` and program `p`, returns `nil` with
`vm.witnessVersion` holding `v` and `vm.witnessProgram` a read-only slice
holding `p`. -/
theorem wpBuildWitnessProgram (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF))
    (hIsWit : IsWitnessProgramScriptContract (GF := GF))
    (hExtract : ExtractWitnessProgramInfoContract (GF := GF))
    (builder : Loc → List UInt8 → IProp GF) (hBuilder : ScriptBuilderContract builder)
    (hEqual : BytesEqualContract (GF := GF))
    (vm tbl : Loc) (sig pk : GoSlice) (sigBytes pkBytes : List w8) (hasWitness b16 : Bool)
    (wv : w64) (wp : GoSlice) (hsig : sigBytes.length < 2 ^ 31) :
    {{ (isOpcodeTable tbl ∗ sig ↦*□ sigBytes ∗ pk ↦*□ pkBytes ∗
        engineField go!"bip16" vm ↦ b16 ∗
        engineField go!"witnessVersion" vm ↦ wv ∗ engineField go!"witnessProgram" vm ↦ wp :
        IProp GF) }}
      (App (App (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!!
          go!"buildWitnessProgram")) (Val #sig)) (Val #pk)) (Val #hasWitness))
    {{ (err : GoInterface), RET #err; engineField go!"bip16" vm ↦ b16 ∗
        match buildOutcome b16 (toU8 sigBytes) (toU8 pkBytes) hasWitness with
        | .error _ => ⌜err ≠ interface.nil⌝ ∗
            engineField go!"witnessVersion" vm ↦ wv ∗ engineField go!"witnessProgram" vm ↦ wp
        | .ok none => ⌜err = interface.nil⌝ ∗
            engineField go!"witnessVersion" vm ↦ wv ∗ engineField go!"witnessProgram" vm ↦ wp
        | .ok (some (v, p)) => ⌜err = interface.nil⌝ ∗
            engineField go!"witnessVersion" vm ↦ W64 v ∗
            ∃ r : GoSlice, engineField go!"witnessProgram" vm ↦ r ∗ r ↦*□ ofU8 p }} := by
  wp_start as ⟨#Htbl, #Hsig, #Hpk, Hb, Hwv, Hwp⟩
  ihave %Hsiglen := ownSlice_len $$ Hsig
  ihave %Hpklen := ownSlice_len $$ Hpk
  wp_auto
  wp_apply wpIsWitnessProgram hIsWit pk pkBytes DFrac.discard $$ [$Hpk] as -
  rcases hw : witnessProgram? (toU8 pkBytes) with _ | ⟨v, p⟩
  · simp only [Option.isSome_none]
    wp_auto
    cases b16
    · simp only [show decide (true = false) = false from rfl]
      wp_auto
      have ho : buildOutcome false (toU8 sigBytes) (toU8 pkBytes) hasWitness =
          if hasWitness then .error () else .ok none := by
        simp [buildOutcome, hw]
      finish_noProgram
    · wp_auto
      by_cases hse : sigBytes = []
      · have hl0 : sig.len = W64 0 := by
          subst hse
          have e : sint.nat sig.len = (sint.Z sig.len).toNat := rfl
          simp only [List.length_nil] at Hsiglen
          word
        rw [decide_eq_true hl0]
        wp_auto
        have ho : buildOutcome true (toU8 sigBytes) (toU8 pkBytes) hasWitness =
            if hasWitness then .error () else .ok none := by
          simp [buildOutcome, hw, hse]
        finish_noProgram
      · have hl0 : sig.len ≠ W64 0 := by
          intro h
          rw [h] at Hsiglen
          exact hse (List.eq_nil_of_length_eq_zero (by rw [Hsiglen.1]; rfl))
        rw [decide_eq_false hl0]
        wp_auto
        rw [FuncUnfold.func_unfold (f := txscript.v2.IsPushOnlyScript) (type_args := [])]
        wp_apply wpIsPushOnlyScript le16 le32 tbl sig sigBytes hsig $$ [$Htbl $Hsig]
        rw [← isPushOnly_eq_token]
        by_cases hpo : isPushOnly (toU8 sigBytes) = true
        · rw [hpo]
          wp_auto
          rw [FuncUnfold.func_unfold (f := txscript.v2.finalOpcodeData) (type_args := [])]
          wp_apply wpFinalOpcodeData le16 le32 tbl (W16 0) sig sigBytes hsig $$ [$Htbl $Hsig]
            as %d %out ⟨#Hd, %Hdout⟩
          simp only [ite_true] at Hdout
          ihave %Hdlen := ownSlice_len $$ Hd
          rcases hfd : Token.finalData (toU8 sigBytes) with _ | redeem
          · rw [hfd] at Hdout
            subst Hdout
            simp only [show decide (slice.nil.len = W64 0) = true from rfl]
            wp_auto
            have ho : buildOutcome true (toU8 sigBytes) (toU8 pkBytes) hasWitness =
                if hasWitness then .error () else .ok none := by
              simp [buildOutcome, hw, hpo, hse, hfd]
            finish_noProgram
          · rw [hfd] at Hdout
            subst Hdout
            by_cases hd0 : d.len = W64 0
            · rw [decide_eq_true hd0]
              wp_auto
              have hout : out = [] := by
                rw [hd0] at Hdlen
                exact List.eq_nil_of_length_eq_zero (by rw [Hdlen.1]; rfl)
              subst hout
              have ho : buildOutcome true (toU8 sigBytes) (toU8 pkBytes) hasWitness =
                  if hasWitness then .error () else .ok none := by
                simp [buildOutcome, hw, hpo, hse, hfd]
                rfl
              finish_noProgram
            · rw [decide_eq_false hd0]
              wp_auto
              wp_apply wpIsWitnessProgram hIsWit d out DFrac.discard $$ [$Hd] as #Hd2
              rcases hwr : witnessProgram? (toU8 out) with _ | ⟨v, p⟩
              · simp only [Option.isSome_none]
                wp_auto
                have ho : buildOutcome true (toU8 sigBytes) (toU8 pkBytes) hasWitness =
                    if hasWitness then .error () else .ok none := by
                  simp [buildOutcome, hw, hpo, hse, hfd, hwr]
                finish_noProgram
              · simp only [Option.isSome_some]
                wp_auto
                have hrl := length_of_witnessProgram? hwr
                simp only [TxscriptCrypto.toU8, List.length_map] at hrl
                wp_apply wpCanonicalDataPushScript d out DFrac.discard (by omega) (by omega)
                  $$ [$Hd2] as %r ⟨Hr, -⟩
                wp_apply hEqual sig r DFrac.discard (DFrac.own 1) sigBytes _ $$ [$Hsig $Hr]
                  as ⟨-, Hr⟩
                have hcan : decide (sigBytes = ofU8 (goCanonicalPush (toU8 out))) =
                    decide (toU8 sigBytes = pushEncoding (toU8 out)) := by
                  rw [goCanonicalPush_eq (by simp; omega)]
                  apply decide_eq_decide.mpr
                  constructor
                  · rintro rfl; exact TxscriptCrypto.toU8_ofU8 _
                  · intro h; rw [← h]; exact (TxscriptCrypto.ofU8_toU8 _).symm
                rw [hcan]
                by_cases heq : toU8 sigBytes = pushEncoding (toU8 out)
                · rw [decide_eq_true heq]
                  wp_auto
                  have hdn : d ≠ slice.nil := fun h => hd0 (by rw [h]; rfl)
                  rw [decide_eq_false hdn]
                  wp_auto
                  wp_apply wpExtractWitnessProgramInfo hExtract d out v p hwr $$ [$Hd2]
                    as %r' #Hr'
                  have ho : buildOutcome true (toU8 sigBytes) (toU8 pkBytes) hasWitness =
                      .ok (some (v, p)) := by
                    have hne : toU8 sigBytes ≠ [] := by simpa using hse
                    simp only [buildOutcome, hw]
                    rw [ite_eq_left ⟨trivial, hne, hpo⟩]
                    simp only [hfd, Option.bind_some, hwr, Option.map_some]
                    rw [ite_eq_left heq]
                  rw [ho]
                  dsimp only
                  iapply HΦ
                  iframe
                  isplitr
                  · ipureintro; rfl
                  iexact Hr'
                · rw [decide_eq_false heq]
                  wp_auto
                  simp only [txscript.v2.ErrWitnessMalleatedP2SH]
                  wp_apply wpScriptError
                  have ho : buildOutcome true (toU8 sigBytes) (toU8 pkBytes) hasWitness =
                      .error () := by
                    simp [buildOutcome, hw, hpo, hse, hfd, hwr, heq]
                  rw [ho]
                  dsimp only
                  iapply HΦ
                  iframe
                  ipureintro; simp [interface.mkOk]
        · rw [Bool.not_eq_true] at hpo
          rw [hpo]
          wp_auto
          have ho : buildOutcome true (toU8 sigBytes) (toU8 pkBytes) hasWitness =
              if hasWitness then .error () else .ok none := by
            simp [buildOutcome, hw, hpo]
          finish_noProgram
  · simp only [Option.isSome_some]
    wp_auto
    by_cases hse : sigBytes = []
    · have hl0 : sig.len = W64 0 := by
        subst hse
        have e : sint.nat sig.len = (sint.Z sig.len).toNat := rfl
        simp only [List.length_nil] at Hsiglen
        word
      rw [hl0]
      wp_auto
      have hpl := length_of_witnessProgram? hw
      simp only [TxscriptCrypto.toU8, List.length_map] at hpl
      have hpn : pk ≠ slice.nil := by
        intro h
        rw [h] at Hpklen
        have : sint.nat slice.nil.len = 0 := rfl
        omega
      rw [decide_eq_false hpn]
      wp_auto
      wp_apply wpExtractWitnessProgramInfo hExtract pk pkBytes v p hw $$ [$Hpk] as %r' #Hr'
      have ho : buildOutcome b16 (toU8 sigBytes) (toU8 pkBytes) hasWitness =
          .ok (some (v, p)) := by
        simp [buildOutcome, hw, hse]
      rw [ho]
      dsimp only
      iapply HΦ
      iframe
      isplitr
      · ipureintro; rfl
      iexact Hr'
    · have hl0 : sig.len ≠ W64 0 := by
        intro h
        rw [h] at Hsiglen
        exact hse (List.eq_nil_of_length_eq_zero (by rw [Hsiglen.1]; rfl))
      rw [decide_eq_false hl0]
      simp only [Bool.not_false]
      wp_auto
      simp only [txscript.v2.ErrWitnessMalleated]
      wp_apply wpScriptError
      have ho : buildOutcome b16 (toU8 sigBytes) (toU8 pkBytes) hasWitness = .error () := by
        simp [buildOutcome, hw, hse]
      rw [ho]
      dsimp only
      iapply HΦ
      iframe
      ipureintro; simp [interface.mkOk]

end

end
end Setup
end TxscriptEngine
end Perennial
