import Txscript.Engine.Sig.Go.SigEncoding
import Txscript.Engine.Sig.Go.Helpers
import Txscript.Engine.Sig.Verifier
import Txscript.Crypto.Ecdsa
import Txscript.Crypto.Secp.KeyParse

/-!
  # `parseBaseSigAndPubkey`: Go against its transcription

  `parseBaseSigAndPubkey(pkBytes, fullSigBytes, vm)` (`sigvalidate.go`, commit
  `b2f0ec5`) on a non-empty signature returns the hash type (the last byte,
  widened) or the first failing check's error, as the transcription
  `Sig.parseBaseSigAndPubkey` does, for any `SigOps` whose two parse fields are
  the contracts' (`parseSec1` success, the lax DER parse with both values
  nonzero). The Go errors relate to the model's as `SigErrRel`: the encoding
  checks return script errors, the two parse failures the value of
  `errECDSAParse`.

  The package variables the call reads are bundled, read-only, in
  `ownParseGlobals`: `errECDSAParse`, the engine's `halfOrder` (LOW_S) and
  `scriptcrypto.groupOrder` (`ECDSASignatureParses`).

  Snapshot bodies unfolded: `parseBaseSigAndPubkey` and, through their
  triples, the three encoding checks and `ECDSASignatureParses`.

  Checked claims:
  * `ecdsaSignatureParses_eq_lax`: the contracts' lax-parse predicate is
    `laxSignatureParses`.
  * `wpParseBaseSigAndPubkey`: as above.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 wpECDSASignatureParses ScriptCryptoContracts)
open _root_.BtcLean.Btcd.ScriptCrypto (halfOrderBytes groupOrderBytes)

namespace TxscriptEngine
namespace Sig

/-- The contracts' lax-parse predicate is `laxSignatureParses`. -/
theorem ecdsaSignatureParses_eq_lax (sig : List UInt8) :
    _root_.BtcLean.Btcd.ScriptCrypto.ecdsaSignatureParses sig = laxSignatureParses sig := by
  unfold _root_.BtcLean.Btcd.ScriptCrypto.ecdsaSignatureParses laxSignatureParses
  cases _root_.BtcLean.Secp256k1.Der.parseLax sig with
  | none => rfl
  | some p =>
    obtain ⟨r, s⟩ := p
    simp only [Nat.pos_iff_ne_zero, ne_eq]
    cases r <;> cases s <;> rfl

/-- `checkHashTypeEncoding` never fails with `.ecdsaParse`. -/
theorem checkHashTypeEncoding_ne_ecdsa {f : BitVec 32} {h : UInt32} {e : SigError}
    (he : checkHashTypeEncoding f h = .error e) : e ≠ .ecdsaParse := by
  rintro rfl
  revert he
  unfold checkHashTypeEncoding
  intro he
  simp (maxSteps := 10000000) only [ite_eq_iff, reduceCtorEq, Except.error.injEq, and_false,
    or_false] at he

/-- `checkSignatureEncoding` never fails with `.ecdsaParse`. -/
theorem checkSignatureEncoding_ne_ecdsa {f : BitVec 32} {s : List UInt8} {e : SigError}
    (he : checkSignatureEncoding f s = .error e) : e ≠ .ecdsaParse := by
  rintro rfl
  revert he
  unfold checkSignatureEncoding
  intro he
  simp (maxSteps := 10000000) only [ite_eq_iff, reduceCtorEq, Except.error.injEq, and_false,
    or_false] at he

/-- `checkPubKeyEncoding` never fails with `.ecdsaParse`. -/
theorem checkPubKeyEncoding_ne_ecdsa {f : BitVec 32} {a : Bool} {pk : List UInt8} {e : SigError}
    (he : checkPubKeyEncoding f a pk = .error e) : e ≠ .ecdsaParse := by
  rintro rfl
  revert he
  unfold checkPubKeyEncoding
  intro he
  simp (maxSteps := 10000000) only [ite_eq_iff, reduceCtorEq, Except.error.injEq, and_false,
    or_false] at he

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- The package variables `parseBaseSigAndPubkey` reads, read-only:
`errECDSAParse`, the engine's `halfOrder` and `scriptcrypto.groupOrder`. -/
noncomputable def ownParseGlobals (ecdsaErr : GoInterface) : IProp GF :=
  iprop(globalAddr txscript.v2.errECDSAParse ↦□ ecdsaErr ∗
    globalAddr txscript.v2.halfOrder ↦□ (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) ∗
    globalAddr scriptcrypto.groupOrder ↦□ (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32))

/-- The parse globals are persistent. -/
instance ownParseGlobals_persistent (ecdsaErr : GoInterface) :
    Persistent (ownParseGlobals (GF := GF) ecdsaErr) := by
  unfold ownParseGlobals; infer_instance

variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
variable [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
variable [scriptcrypto.laxSignature.TypeAssumptions]
variable [FuncUnfold scriptcrypto.ECDSASignatureParses [] scriptcrypto.ECDSASignatureParses.impl]
variable [FuncUnfold scriptcrypto.parseDERLax [] scriptcrypto.parseDERLax.impl]
variable [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
variable [FuncUnfold scriptcrypto.ScalarInRange [] scriptcrypto.ScalarInRange.impl]

/-- The Go outcome of `parseBaseSigAndPubkey` against the model's: on success
the nil error and the hash type's bits, on failure `SigErrRel`. -/
def ParseRel (ecdsaErr : GoInterface) (r : Except SigError UInt32) (ht : w32)
    (err : GoInterface) : Prop :=
  match r with
  | .ok h => err = interface.nil ∧ ht = h.toBitVec
  | .error e => SigErrRel ecdsaErr (.error e : Except SigError UInt32) err

/-- `parseBaseSigAndPubkey(pk, fullSig, vm)` on a non-empty signature returns
the transcription's outcome for every `SigOps` whose parse fields are the
contracts' and every `SigEnv` with the engine's flag word and
`isWitnessVersionActive(0)` (module header). -/
theorem wpParseBaseSigAndPubkey
    [FuncUnfold txscript.v2.parseBaseSigAndPubkey [] txscript.v2.parseBaseSigAndPubkey.impl]
    (C : ScriptCryptoContracts GF) (ops : SigOps) (env : SigEnv)
    (hP : ∀ pk, ops.ecdsaPubKeyParses pk = (_root_.BtcLean.Secp256k1.parseSec1 pk).isSome)
    (hS : ops.ecdsaSignatureParses = laxSignatureParses)
    (vm : Loc) (w : w32) (prog : GoSlice) (wv : w64) (hw : env.flags = w)
    (hwa : env.witnessV0Active = decide (prog ≠ slice.nil ∧ wv = W64 0))
    (pkSl sigSl : GoSlice) (pk fullSig : List w8) (hne : fullSig ≠ []) (ecdsaErr : GoInterface) :
    {{ (engineField go!"flags" vm ↦ w ∗ engineField go!"witnessProgram" vm ↦ prog ∗
        engineField go!"witnessVersion" vm ↦ wv ∗ pkSl ↦*□ pk ∗ sigSl ↦*□ fullSig ∗
        ownParseGlobals ecdsaErr : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.parseBaseSigAndPubkey [])) (Val #pkSl))
        (Val #sigSl)) (Val #vm))
    {{ (ht : w32) (err : GoInterface), RET (PairV #ht #err);
        engineField go!"flags" vm ↦ w ∗ engineField go!"witnessProgram" vm ↦ prog ∗
        engineField go!"witnessVersion" vm ↦ wv ∗
        ⌜ParseRel ecdsaErr (parseBaseSigAndPubkey ops env (toU8 pk) (toU8 fullSig)) ht err⌝ }} := by
  wp_start as ⟨Hf, Hp, Hv, #Hpk, #Hsig, #Hg⟩
  unfold ownParseGlobals
  icases Hg with ⟨#He, #Hho, #Hgo⟩
  ihave %Hlen := ownSlice_len $$ Hsig
  ihave %Hwf := ownSlice_wf $$ Hsig
  obtain ⟨init, last, rfl⟩ := List.eq_nil_or_concat fullSig |>.resolve_left hne
  simp only [List.concat_eq_append] at Hlen hne ⊢
  have hL := sliceLen_Z Hlen
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hL
  have hsub1 : sint.Z (sigSl.len - W64 1) = (init.length : Int) := by
    rw [sint_sub_one _ (by omega), hL]; ring
  wp_auto
  obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (sigSl.len - W64 1) init.length hsub1 (by simp)
  simp only [Hb, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index sigSl _ (init ++ [last]) DFrac.discard _ Hb.1
  on_goal 1 => (isplitr; iexact Hsig; ipureintro; exact Hget)
  iintro -
  have hgl : (init ++ [last]).getD init.length 0 = last := by simp
  rw [hgl]
  wp_auto
  have hb2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (sigSl.len - W64 1) ∧
      sint.Z (sigSl.len - W64 1) ≤ sint.Z sigSl.cap := ⟨by decide, by rw [hsub1]; simp, by omega⟩
  simp only [hb2, _root_.and_self, ↓reduceIte]
  ihave #Hinit := TxscriptTokenizer.ownSlice_slice_discard sigSl (init ++ [last]) (W64 0)
    (sigSl.len - W64 1) ⟨hb2.1, hb2.2.1, by omega⟩ $$ Hsig
  have hsubl : subslice (sint.nat (W64 0)) (sint.nat (sigSl.len - W64 1)) (init ++ [last]) = init := by
    have e1 : sint.nat (sigSl.len - W64 1) = init.length := by
      change (sint.Z _).toNat = _; omega
    rw [e1, show sint.nat (W64 0) = 0 from rfl, subslice, List.drop_zero, List.take_left]
  rw [hsubl]
  have hm : (toU8 (init ++ [last])).getLast? = some (UInt8.ofBitVec last) := by simp
  have hd : (toU8 (init ++ [last])).dropLast = toU8 init := by simp
  unfold parseBaseSigAndPubkey
  simp only [hm, hd, hw, hwa]
  wp_auto
  wp_apply wpCheckHashTypeEncoding vm w (W32 (uint.Z last)) $$ [$Hf] as %err1 ⟨Hf, %Herr1⟩
  rw [ofBitVec_W32_uint] at Herr1
  rcases h1 : checkHashTypeEncoding w (UInt8.ofBitVec last).toUInt32 with e1 | u1
  · rw [h1] at Herr1
    have hne1 := checkHashTypeEncoding_ne_ecdsa h1
    obtain ⟨c, d, rfl⟩ := Herr1
    simp only [interface.mkOk]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp only [ParseRel]
    exact ScriptErrRel.sigErrRel ecdsaErr (r := .error e1) ⟨c, d, rfl⟩ (by rintro e ⟨⟩; exact hne1)
  · rw [h1] at Herr1
    change err1 = interface.nil at Herr1
    subst Herr1
    wp_auto
    wp_apply wpCheckSignatureEncoding vm w _ init $$ [$Hf] as %err2 ⟨Hf, %Herr2⟩
    on_goal 1 => (isplitr; iexact Hinit; iexact Hho)
    rcases h2 : checkSignatureEncoding w (toU8 init) with e2 | u2
    · rw [h2] at Herr2
      have hne2 := checkSignatureEncoding_ne_ecdsa h2
      obtain ⟨c, d, rfl⟩ := Herr2
      simp only [interface.mkOk]
      wp_auto
      iapply HΦ
      iframe
      ipureintro
      simp only [ParseRel]
      exact ScriptErrRel.sigErrRel ecdsaErr (r := .error e2) ⟨c, d, rfl⟩
        (by rintro e ⟨⟩; exact hne2)
    rw [h2] at Herr2
    change err2 = interface.nil at Herr2
    subst Herr2
    wp_auto
    wp_apply wpCheckPubKeyEncoding vm w prog wv pkSl pk DFrac.discard $$ [$Hf $Hp $Hv]
      as %err3 ⟨Hf, Hp, Hv, -, %Herr3⟩
    on_goal 1 => iexact Hpk
    rcases h3 : checkPubKeyEncoding w (decide (prog ≠ slice.nil ∧ wv = W64 0)) (toU8 pk)
      with e3 | u3
    · rw [h3] at Herr3
      have hne3 := checkPubKeyEncoding_ne_ecdsa h3
      obtain ⟨c, d, rfl⟩ := Herr3
      simp only [interface.mkOk]
      wp_auto
      iapply HΦ
      iframe
      ipureintro
      simp only [ParseRel]
      exact ScriptErrRel.sigErrRel ecdsaErr (r := .error e3) ⟨c, d, rfl⟩
        (by rintro e ⟨⟩; exact hne3)
    rw [h3] at Herr3
    change err3 = interface.nil at Herr3
    subst Herr3
    simp only [hP, hS]
    wp_auto
    wp_apply C.ecdsaPubKeyParses pkSl pk DFrac.discard
    on_goal 1 => iexact Hpk
    iintro -
    cases hp : (_root_.BtcLean.Secp256k1.parseSec1 (toU8 pk)).isSome
    · wp_auto
      iapply HΦ
      iframe
      ipureintro
      simp only [bind, Except.bind, Bool.not_false, ↓reduceIte, ParseRel, SigErrRel]
    wp_auto
    wp_apply wpECDSASignatureParses _ init DFrac.discard
    on_goal 1 => (isplitr; iexact Hinit; iexact Hgo)
    iintro -
    rw [ecdsaSignatureParses_eq_lax]
    cases hs : laxSignatureParses (toU8 init)
    · wp_auto
      iapply HΦ
      iframe
      ipureintro
      simp only [bind, Except.bind, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, ParseRel, SigErrRel]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp only [bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ParseRel]
    exact ⟨trivial, by rw [← ofBitVec_W32_uint]⟩

end

end Sig
end TxscriptEngine
end Perennial
