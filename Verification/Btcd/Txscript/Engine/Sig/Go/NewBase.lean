import Txscript.Engine.Sig.Go.ParseBase
import Txscript.Engine.Sig.Go.Struct

/-!
  # The ECDSA verifier constructors

  `newBaseSigVerifier` and `newBaseSegwitSigVerifier` (`sigvalidate.go`,
  commit `bfb9708`) call `parseBaseSigVerifier`, which calls
  `parseBaseSigAndPubkey` and then `vm.subScript()`, and wrap the result in a
  `sigVerifier` of kind `sigVerifierBase` (`1`) or `sigVerifierSegwitV0`
  (`2`). On a non-empty signature each returns, on success, a verifier whose
  base fields are the engine, the full signature, the signature without its
  hash-type byte, the key, the script code from `lastCodeSep` on and the hash
  type (`BaseRep`); on failure the `parseBaseSigAndPubkey` error.

  Checked claims:
  * `wpParseBaseSigVerifier`, `wpNewBaseSigVerifier`,
    `wpNewBaseSegwitSigVerifier`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- A base verifier `b` for engine `vm`, key slice `pkSl` and signature slice
`sigSl`: those fields, the hash type `ht`, and, read-only, the signature
without its last byte `sig` and the script code `sub`. -/
noncomputable def BaseRep (vm : Loc) (pkSl sigSl : GoSlice) (b : txscript.v2.baseSigVerifier)
    (ht : UInt32) (sig sub : List w8) : IProp GF :=
  iprop(⌜b.vm' = vm ∧ b.pkBytes' = pkSl ∧ b.fullSigBytes' = sigSl ∧ b.hashType' = ht.toBitVec⌝ ∗
    b.sigBytes' ↦*□ sig ∗ b.subScript' ↦*□ sub)

/-- `BaseRep` is persistent. -/
instance BaseRep_persistent (vm : Loc) (pkSl sigSl : GoSlice) (b : txscript.v2.baseSigVerifier)
    (ht : UInt32) (sig sub : List w8) : Persistent (BaseRep (GF := GF) vm pkSl sigSl b ht sig sub) := by
  unfold BaseRep; infer_instance

/-- The engine fields the base constructors read: the mode fields of
`checkPubKeyEncoding` and the fields of `subScript`. -/
noncomputable def ownBaseFields (vm : Loc) (w : w32) (prog : GoSlice) (wv : w64) (scripts : GoSlice)
    (scriptList : List GoSlice) (idx : w64) (script : GoSlice) (bytes : List w8) (lcs : w64) :
    IProp GF :=
  iprop(engineField go!"flags" vm ↦ w ∗ engineField go!"witnessProgram" vm ↦ prog ∗
    engineField go!"witnessVersion" vm ↦ wv ∗ engineField go!"scripts" vm ↦□ scripts ∗
    scripts ↦*□ scriptList ∗ script ↦*□ bytes ∗ engineField go!"scriptIdx" vm ↦ idx ∗
    engineField go!"lastCodeSep" vm ↦ lcs)

variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
variable [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
variable [scriptcrypto.laxSignature.TypeAssumptions]
variable [FuncUnfold scriptcrypto.ECDSASignatureParses [] scriptcrypto.ECDSASignatureParses.impl]
variable [FuncUnfold scriptcrypto.parseDERLax [] scriptcrypto.parseDERLax.impl]
variable [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
variable [FuncUnfold scriptcrypto.ScalarInRange [] scriptcrypto.ScalarInRange.impl]
variable [FuncUnfold txscript.v2.parseBaseSigAndPubkey [] txscript.v2.parseBaseSigAndPubkey.impl]

/-- The outcome of a base constructor: on success the nil error and a
represented verifier, on failure the parse error. -/
noncomputable def BaseOutcome (ecdsaErr : GoInterface) (r : Except SigError UInt32)
    (P : UInt32 → IProp GF) (err : GoInterface) : IProp GF :=
  match r with
  | .ok h => iprop(⌜err = interface.nil⌝ ∗ P h)
  | .error e => iprop(⌜SigErrRel ecdsaErr (.error e : Except SigError UInt32) err⌝)

/-- `parseBaseSigVerifier(pk, fullSig, vm)` on a non-empty signature returns,
on success, a base verifier over the script code from `lastCodeSep` on, and
otherwise the parse error. -/
theorem wpParseBaseSigVerifier
    [FuncUnfold txscript.v2.parseBaseSigVerifier [] txscript.v2.parseBaseSigVerifier.impl]
    (C : ScriptCryptoContracts GF) (ops : SigOps) (env : SigEnv)
    (hP : ∀ pk, ops.ecdsaPubKeyParses pk = (_root_.BtcVerified.Secp256k1.parseSec1 pk).isSome)
    (hS : ops.ecdsaSignatureParses = laxSignatureParses)
    (vm : Loc) (w : w32) (prog : GoSlice) (wv : w64) (hw : env.flags = w)
    (hwa : env.witnessV0Active = decide (prog ≠ slice.nil ∧ wv = W64 0))
    (scripts : GoSlice) (scriptList : List GoSlice) (idx : w64) (script : GoSlice)
    (bytes : List w8) (lcs : w64)
    (hidx : 0 ≤ sint.Z idx) (hget : scriptList[(sint.Z idx).toNat]? = some script)
    (hlcs : 0 ≤ sint.Z lcs ∧ sint.Z lcs ≤ bytes.length)
    (pkSl sigSl : GoSlice) (pk fullSig : List w8) (hne : fullSig ≠ []) (ecdsaErr : GoInterface)
    (hecdsa : ecdsaErr ≠ interface.nil) :
    {{ (ownBaseFields vm w prog wv scripts scriptList idx script bytes lcs ∗ pkSl ↦*□ pk ∗
        sigSl ↦*□ fullSig ∗ ownParseGlobals ecdsaErr : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.parseBaseSigVerifier [])) (Val #pkSl))
        (Val #sigSl)) (Val #vm))
    {{ (b : txscript.v2.baseSigVerifier) (err : GoInterface), RET (PairV #b #err);
        ownBaseFields vm w prog wv scripts scriptList idx script bytes lcs ∗
        BaseOutcome ecdsaErr (parseBaseSigAndPubkey ops env (toU8 pk) (toU8 fullSig))
          (fun h => BaseRep vm pkSl sigSl b h fullSig.dropLast (bytes.drop (sint.Z lcs).toNat))
          err }} := by
  wp_start as ⟨Hfs, #Hpk, #Hsig, #Hg⟩
  unfold ownBaseFields
  icases Hfs with ⟨Hf, Hp, Hv, #Hs, #Hsl, #Hscr, Hidx, Hlcs⟩
  wp_auto
  wp_apply wpParseBaseSigAndPubkey C ops env hP hS vm w prog wv hw hwa pkSl sigSl pk fullSig hne
    ecdsaErr $$ [$Hf $Hp $Hv] as %ht %err ⟨Hf, Hp, Hv, %Hrel⟩
  on_goal 1 => (isplitr; iexact Hpk; isplitr; iexact Hsig; iexact Hg)
  unfold BaseOutcome
  rcases hr : parseBaseSigAndPubkey ops env (toU8 pk) (toU8 fullSig) with e | h
  · rw [hr] at Hrel
    have hne' : err ≠ interface.nil := by
      unfold ParseRel SigErrRel at Hrel
      cases e <;> simp only at Hrel <;> first | exact Hrel.1 | (rw [Hrel]; exact hecdsa)
    cases err with
    | nil => exact absurd rfl hne'
    | ok i =>
      wp_auto
      iapply HΦ
      iframe
      dsimp only
      isplitr
      · isplitr; iexact Hs; isplitr; iexact Hsl; iexact Hscr
      · ipureintro; exact Hrel
  · rw [hr] at Hrel
    obtain ⟨rfl, rfl⟩ := Hrel
    wp_auto
    wp_apply wpSubScript vm scripts scriptList idx script bytes lcs hidx hget hlcs $$ [$Hidx $Hlcs]
      as %sub ⟨#Hsub, Hidx, Hlcs⟩
    on_goal 1 => (isplitr; iexact Hs; isplitr; iexact Hsl; iexact Hscr)
    obtain ⟨init, last, rfl⟩ := List.eq_nil_or_concat fullSig |>.resolve_left hne
    simp only [List.concat_eq_append, List.dropLast_concat]
    ihave ⟨%Hb, #Hinit⟩ := dropLast_slice sigSl init last $$ Hsig
    simp only [Hb.2, _root_.and_self, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe
    isplitr
    · isplitr; iexact Hs; isplitr; iexact Hsl; iexact Hscr
    isplitr
    · ipureintro; rfl
    unfold BaseRep
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    isplitr
    · iexact Hinit
    · iexact Hsub
/-- `newBaseSigVerifier(pk, fullSig, vm)` on a non-empty signature returns, on success, a
verifier of kind `sigVerifierBase` (`1`) wrapping a base verifier over the script code
from `lastCodeSep` on, and otherwise the parse error. -/
theorem wpNewBaseSigVerifier
    [FuncUnfold txscript.v2.parseBaseSigVerifier [] txscript.v2.parseBaseSigVerifier.impl]
    [FuncUnfold txscript.v2.newBaseSigVerifier [] txscript.v2.newBaseSigVerifier.impl]
    [txscript.v2.sigVerifier.TypeAssumptions] [txscript.v2.sigVerifierKind.TypeAssumptions]
    [txscript.v2.taprootSigVerifier.TypeAssumptions]
    (C : ScriptCryptoContracts GF) (ops : SigOps) (env : SigEnv)
    (hP : ∀ pk, ops.ecdsaPubKeyParses pk = (_root_.BtcVerified.Secp256k1.parseSec1 pk).isSome)
    (hS : ops.ecdsaSignatureParses = laxSignatureParses)
    (vm : Loc) (w : w32) (prog : GoSlice) (wv : w64) (hw : env.flags = w)
    (hwa : env.witnessV0Active = decide (prog ≠ slice.nil ∧ wv = W64 0))
    (scripts : GoSlice) (scriptList : List GoSlice) (idx : w64) (script : GoSlice)
    (bytes : List w8) (lcs : w64)
    (hidx : 0 ≤ sint.Z idx) (hget : scriptList[(sint.Z idx).toNat]? = some script)
    (hlcs : 0 ≤ sint.Z lcs ∧ sint.Z lcs ≤ bytes.length)
    (pkSl sigSl : GoSlice) (pk fullSig : List w8) (hne : fullSig ≠ []) (ecdsaErr : GoInterface)
    (hecdsa : ecdsaErr ≠ interface.nil) :
    {{ (ownBaseFields vm w prog wv scripts scriptList idx script bytes lcs ∗ pkSl ↦*□ pk ∗
        sigSl ↦*□ fullSig ∗ ownParseGlobals ecdsaErr : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.newBaseSigVerifier [])) (Val #pkSl))
        (Val #sigSl)) (Val #vm))
    {{ (v : txscript.v2.sigVerifier) (err : GoInterface), RET (PairV #v #err);
        ownBaseFields vm w prog wv scripts scriptList idx script bytes lcs ∗
        BaseOutcome ecdsaErr (parseBaseSigAndPubkey ops env (toU8 pk) (toU8 fullSig))
          (fun h => iprop(⌜v.kind' = W8 1⌝ ∗
            BaseRep vm pkSl sigSl v.base' h fullSig.dropLast (bytes.drop (sint.Z lcs).toNat)))
          err }} := by
  wp_start as ⟨Hfs, #Hpk, #Hsig, #Hg⟩
  wp_auto
  wp_apply wpParseBaseSigVerifier C ops env hP hS vm w prog wv hw hwa scripts scriptList idx script
    bytes lcs hidx hget hlcs pkSl sigSl pk fullSig hne ecdsaErr hecdsa $$ [$Hfs]
    as %b %err ⟨Hfs, Hout⟩
  on_goal 1 => (isplitr; iexact Hpk; isplitr; iexact Hsig; iexact Hg)
  unfold BaseOutcome
  rcases hr : parseBaseSigAndPubkey ops env (toU8 pk) (toU8 fullSig) with e | h
  · icases Hout with %Hrel
    have hne' : err ≠ interface.nil := by
      unfold SigErrRel at Hrel
      cases e <;> simp only at Hrel <;> first | exact Hrel.1 | (rw [Hrel]; exact hecdsa)
    cases err with
    | nil => exact absurd rfl hne'
    | ok i =>
      wp_auto
      iapply HΦ
      iframe
      ipureintro
      exact Hrel
  · icases Hout with ⟨%Herr, #Hrep⟩
    subst Herr
    wp_auto
    iapply HΦ
    iframe
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    · iexact Hrep

/-- `newBaseSegwitSigVerifier(pk, fullSig, vm)` on a non-empty signature returns, on success, a
verifier of kind `sigVerifierSegwitV0` (`2`) wrapping a base verifier over the script code
from `lastCodeSep` on, and otherwise the parse error. -/
theorem wpNewBaseSegwitSigVerifier
    [FuncUnfold txscript.v2.parseBaseSigVerifier [] txscript.v2.parseBaseSigVerifier.impl]
    [FuncUnfold txscript.v2.newBaseSegwitSigVerifier [] txscript.v2.newBaseSegwitSigVerifier.impl]
    [txscript.v2.sigVerifier.TypeAssumptions] [txscript.v2.sigVerifierKind.TypeAssumptions]
    [txscript.v2.taprootSigVerifier.TypeAssumptions]
    (C : ScriptCryptoContracts GF) (ops : SigOps) (env : SigEnv)
    (hP : ∀ pk, ops.ecdsaPubKeyParses pk = (_root_.BtcVerified.Secp256k1.parseSec1 pk).isSome)
    (hS : ops.ecdsaSignatureParses = laxSignatureParses)
    (vm : Loc) (w : w32) (prog : GoSlice) (wv : w64) (hw : env.flags = w)
    (hwa : env.witnessV0Active = decide (prog ≠ slice.nil ∧ wv = W64 0))
    (scripts : GoSlice) (scriptList : List GoSlice) (idx : w64) (script : GoSlice)
    (bytes : List w8) (lcs : w64)
    (hidx : 0 ≤ sint.Z idx) (hget : scriptList[(sint.Z idx).toNat]? = some script)
    (hlcs : 0 ≤ sint.Z lcs ∧ sint.Z lcs ≤ bytes.length)
    (pkSl sigSl : GoSlice) (pk fullSig : List w8) (hne : fullSig ≠ []) (ecdsaErr : GoInterface)
    (hecdsa : ecdsaErr ≠ interface.nil) :
    {{ (ownBaseFields vm w prog wv scripts scriptList idx script bytes lcs ∗ pkSl ↦*□ pk ∗
        sigSl ↦*□ fullSig ∗ ownParseGlobals ecdsaErr : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.newBaseSegwitSigVerifier [])) (Val #pkSl))
        (Val #sigSl)) (Val #vm))
    {{ (v : txscript.v2.sigVerifier) (err : GoInterface), RET (PairV #v #err);
        ownBaseFields vm w prog wv scripts scriptList idx script bytes lcs ∗
        BaseOutcome ecdsaErr (parseBaseSigAndPubkey ops env (toU8 pk) (toU8 fullSig))
          (fun h => iprop(⌜v.kind' = W8 2⌝ ∗
            BaseRep vm pkSl sigSl v.base' h fullSig.dropLast (bytes.drop (sint.Z lcs).toNat)))
          err }} := by
  wp_start as ⟨Hfs, #Hpk, #Hsig, #Hg⟩
  wp_auto
  wp_apply wpParseBaseSigVerifier C ops env hP hS vm w prog wv hw hwa scripts scriptList idx script
    bytes lcs hidx hget hlcs pkSl sigSl pk fullSig hne ecdsaErr hecdsa $$ [$Hfs]
    as %b %err ⟨Hfs, Hout⟩
  on_goal 1 => (isplitr; iexact Hpk; isplitr; iexact Hsig; iexact Hg)
  unfold BaseOutcome
  rcases hr : parseBaseSigAndPubkey ops env (toU8 pk) (toU8 fullSig) with e | h
  · icases Hout with %Hrel
    have hne' : err ≠ interface.nil := by
      unfold SigErrRel at Hrel
      cases e <;> simp only at Hrel <;> first | exact Hrel.1 | (rw [Hrel]; exact hecdsa)
    cases err with
    | nil => exact absurd rfl hne'
    | ok i =>
      wp_auto
      iapply HΦ
      iframe
      ipureintro
      exact Hrel
  · icases Hout with ⟨%Herr, #Hrep⟩
    subst Herr
    wp_auto
    iapply HΦ
    iframe
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    · iexact Hrep

end

end Sig
end TxscriptEngine
end Perennial
