import Txscript.Crypto.Secp.Schnorr
import Txscript.Engine.Sig.Go.Helpers
import Txscript.Engine.Sig.Verifier

/-!
  # `parseTaprootSigAndPubKey`: Go against its transcription

  `parseTaprootSigAndPubKey(pkBytes, rawSig)` (`sigvalidate.go`, commit
  `b2f0ec5`) returns the 64-byte signature and the hash type, or the first
  failing check's error, as the transcription `Sig.parseTaprootSigAndPubKey`
  does, for every `SigOps` whose two Schnorr parse fields are the contracts'
  (`parseXOnly` success, `schnorrSigParses`). On success the returned slice
  holds the model's signature read-only and the hash type is the model's byte
  widened; on failure the error is non-nil.

  Snapshot bodies unfolded: `parseTaprootSigAndPubKey`, `scriptError`.

  Checked claims:
  * `wpParseTaprootSigAndPubKey`: as above.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)

namespace TxscriptEngine
namespace Sig

/-- A Go byte list read as Lean bytes, at an index: the Lean byte of the Go
byte there. -/
theorem toU8_getD (xs : List w8) (i : Nat) :
    (toU8 xs).getD i 0 = UInt8.ofBitVec (xs.getD i 0) := by
  simp only [toU8, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- The Go outcome of `parseTaprootSigAndPubKey` against the model's: on
success the nil error, the hash type's bits and a read-only slice holding the
signature; on failure a non-nil error. -/
noncomputable def TapParseRel (r : Except SigError (List UInt8 × UInt8)) (sl : GoSlice) (ht : w32)
    (err : GoInterface) : IProp GF :=
  match r with
  | .ok (sig, h) => iprop(⌜err = interface.nil ∧ ht = h.toUInt32.toBitVec⌝ ∗ sl ↦*□ ofU8 sig)
  | .error _ => iprop(⌜err ≠ interface.nil⌝)

variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

/-- `parseTaprootSigAndPubKey(pk, rawSig)` returns the transcription's
outcome for every `SigOps` whose Schnorr parse fields are the contracts'
(module header). -/
theorem wpParseTaprootSigAndPubKey
    [FuncUnfold txscript.v2.parseTaprootSigAndPubKey []
      txscript.v2.parseTaprootSigAndPubKey.impl]
    (C : ScriptCryptoContracts GF) (ops : SigOps)
    (hP : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome)
    (hS : ops.schnorrSignatureParses = _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses)
    (pkSl sigSl : GoSlice) (pk raw : List w8) :
    {{ (pkSl ↦*□ pk ∗ sigSl ↦*□ raw : IProp GF) }}
      (App (App (Val #(functions txscript.v2.parseTaprootSigAndPubKey [])) (Val #pkSl))
        (Val #sigSl))
    {{ (r : GoSlice) (ht : w32) (err : GoInterface), RET (PairV (PairV #r #ht) #err);
        TapParseRel (parseTaprootSigAndPubKey ops (toU8 pk) (toU8 raw)) r ht err }} := by
  wp_start as ⟨#Hpk, #Hsig⟩
  wp_auto
  wp_apply C.schnorrPubKeyParse pkSl pk DFrac.discard as %err1 ⟨-, %Herr1⟩
  on_goal 1 => iexact Hpk
  ihave %Hlen := ownSlice_len $$ Hsig
  unfold parseTaprootSigAndPubKey
  rw [hP, hS]
  cases hpx : (_root_.BtcLean.Secp256k1.parseXOnly (toU8 pk)).isSome
  · have hne : err1 ≠ GoInterface.nil := fun h => by simp [Herr1.mp h] at hpx
    cases err1 with
    | nil => exact absurd rfl hne
    | ok i =>
      wp_auto
      iapply HΦ
      simp only [TapParseRel, Bool.not_false, ↓reduceIte]
      ipureintro; simp
  have he1 : err1 = GoInterface.nil := Herr1.mpr hpx
  subst he1
  wp_auto
  have e64 : sigSl.len = W64 64 ↔ raw.length = 64 := sliceLen_eq_iff Hlen 64 (by norm_num)
  have e65 : sigSl.len = W64 65 ↔ raw.length = 65 := sliceLen_eq_iff Hlen 65 (by norm_num)
  simp only [TxscriptCrypto.length_toU8, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases h64 : raw.length = 64
  · rw [decide_eq_true (e64.mpr h64)]
    simp only [h64, decide_true, ↓reduceIte]
    wp_auto
    wp_apply C.schnorrSignatureParse sigSl raw DFrac.discard as %err2 ⟨-, %Herr2⟩
    on_goal 1 => iexact Hsig
    cases hsp : _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses (toU8 raw)
    · have hne : err2 ≠ GoInterface.nil := fun h => by simp [Herr2.mp h] at hsp
      cases err2 with
      | nil => exact absurd rfl hne
      | ok i =>
        wp_auto
        iapply HΦ
        simp only [TapParseRel, Bool.not_false, ↓reduceIte]
        ipureintro; simp
    have he2 : err2 = GoInterface.nil := Herr2.mpr hsp
    subst he2
    simp only [txscript.v2.SigHashDefault]
    wp_auto
    iapply HΦ
    simp only [TapParseRel, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TxscriptCrypto.ofU8_toU8]
    isplitr
    · ipureintro; exact ⟨trivial, rfl⟩
    · iexact Hsig
  rw [decide_eq_false (fun h => h64 (e64.mp h))]
  simp only [h64, ↓reduceIte]
  wp_auto
  by_cases h65 : raw.length = 65
  · rw [decide_eq_true (e65.mpr h65)]
    wp_auto
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 64) 64 rfl (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sigSl _ raw DFrac.discard _ Hb.1
    on_goal 1 => (isplitr; iexact Hsig; ipureintro; exact Hget)
    iintro -
    rw [toU8_getD]
    wp_auto
    by_cases hz : raw.getD 64 0 = W8 0
    · rw [decide_eq_true hz, hz, show UInt8.ofBitVec (W8 0) = 0 from rfl]
      simp only [Bool.not_true, Bool.true_eq_false, decide_false, ne_eq, not_true_eq_false,
        and_false, ↓reduceIte]
      wp_auto
      wp_apply wpScriptError
      iapply HΦ
      simp only [TapParseRel]
      ipureintro; simp [interface.mkOk]
    have hz' : UInt8.ofBitVec (raw.getD 64 0) ≠ 0 := fun h => hz (by
      have := congrArg UInt8.toBitVec h; exact this)
    rw [decide_eq_false hz]
    simp only [Bool.not_false, _root_.decide_true, h65, ne_eq, hz', not_false_eq_true,
      _root_.and_self, ↓reduceIte, txscript.v2.schnorrSignatureSize]
    wp_auto
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sigSl _ raw DFrac.discard _ Hb.1
    on_goal 1 => (isplitr; iexact Hsig; ipureintro; exact Hget)
    iintro -
    wp_auto
    ihave %Hwf := ownSlice_wf $$ Hsig
    have hL := sliceLen_Z Hlen
    have hb2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 64) ∧
        sint.Z (W64 64) ≤ sint.Z sigSl.cap := ⟨by decide, by decide, by
          rw [show sint.Z (W64 64) = 64 from rfl]; omega⟩
    simp only [hb2, _root_.and_self, ↓reduceIte]
    wp_auto
    ihave #Hsub := TxscriptTokenizer.ownSlice_slice_discard sigSl raw (W64 0) (W64 64)
      ⟨hb2.1, hb2.2.1, by rw [show sint.Z (W64 64) = 64 from rfl]; omega⟩ $$ Hsig
    have hsubl : subslice (sint.nat (W64 0)) (sint.nat (W64 64)) raw = raw.take 64 := by
      rw [show sint.nat (W64 0) = 0 from rfl, show sint.nat (W64 64) = 64 from rfl, subslice,
        List.drop_zero]
    rw [hsubl]
    wp_apply C.schnorrSignatureParse _ (raw.take 64) DFrac.discard as %err2 ⟨-, %Herr2⟩
    on_goal 1 => iexact Hsub
    have htk : List.take 64 (toU8 raw) = toU8 (raw.take 64) := by simp [toU8, List.map_take]
    rw [htk]
    cases hsp : _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses (toU8 (raw.take 64))
    · have hne : err2 ≠ GoInterface.nil := fun h => absurd (Herr2.mp h) (by
        simp only [toU8, List.map_take] at hsp ⊢; simp [hsp])
      cases err2 with
      | nil => exact absurd rfl hne
      | ok i =>
        wp_auto
        iapply HΦ
        simp only [TapParseRel, Bool.not_false, ↓reduceIte]
        ipureintro; simp
    have he2 : err2 = GoInterface.nil := Herr2.mpr hsp
    subst he2
    wp_auto
    iapply HΦ
    simp only [TapParseRel, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TxscriptCrypto.ofU8_toU8]
    isplitr
    · ipureintro; exact ⟨trivial, ofBitVec_W32_uint _ ▸ rfl⟩
    · iexact Hsub
  rw [decide_eq_false (fun h => h65 (e65.mp h))]
  simp only [h65, _root_.false_and, ↓reduceIte]
  wp_auto
  wp_apply wpScriptError
  iapply HΦ
  simp only [TapParseRel]
  ipureintro; simp [interface.mkOk]

end

end Sig
end TxscriptEngine
end Perennial
