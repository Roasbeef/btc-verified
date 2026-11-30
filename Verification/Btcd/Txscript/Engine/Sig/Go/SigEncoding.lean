import Txscript.Engine.Sig.Go.Encoding
import Txscript.Crypto.HighS
import Txscript.Tokenizer.State

/-!
  # `checkSignatureEncoding`: Go against its transcription

  The fork's `Engine.checkSignatureEncoding(sig)` (`engine.go`, commit
  `bfb9708`) returns the error the transcription `Sig.checkSignatureEncoding`
  gives, in the sense of `ScriptErrRel`. The signature is owned read-only (the
  engine passes a subslice of a stack item); the LOW_S branch hands a further
  subslice to `isHighS`, whose triple (`wpIsHighS`) needs the package variable
  `halfOrder` read-only.

  Every index Go reads is in bounds once the checks before it passed, and all
  offsets are below `2 ^ 8`, so the `int` arithmetic is exact.

  Snapshot bodies unfolded: `Engine.checkSignatureEncoding`, `isHighS`,
  `Engine.hasFlag`, `scriptError`.

  Checked claims:
  * `wpCheckSignatureEncoding`: `checkSignatureEncoding(sig)` returns the
    outcome of `Sig.checkSignatureEncoding flags sig`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 wpIsHighS)
open _root_.BtcVerified.Btcd.ScriptCrypto (halfOrderBytes)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

set_option maxHeartbeats 4000000 in
/-- `vm.checkSignatureEncoding(sig)` returns the outcome of the transcription
`checkSignatureEncoding` on the flag word and the signature bytes, and leaves
the flag word unchanged. -/
theorem wpCheckSignatureEncoding [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
    (vm : Loc) (w : w32) (sl : GoSlice) (sig : List w8) :
    {{ (engineField go!"flags" vm ↦ w ∗ sl ↦*□ sig ∗
        globalAddr txscript.v2.halfOrder ↦□
          (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!!
          go!"checkSignatureEncoding")) (Val #sl))
    {{ (err : GoInterface), RET #err; engineField go!"flags" vm ↦ w ∗
        ⌜ScriptErrRel (checkSignatureEncoding w (toU8 sig)) err⌝ }} := by
  wp_start as ⟨Hf, #Hsl, #Hhalf⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  ihave %Hwf := ownSlice_wf $$ Hsl
  have hL : sint.Z sl.len = (sig.length : Int) := sliceLen_Z Hlen
  have lits : sint.Z (W64 0) = 0 ∧ sint.Z (W64 1) = 1 ∧ sint.Z (W64 2) = 2 ∧
      sint.Z (W64 4) = 4 ∧ sint.Z (W64 8) = 8 ∧ sint.Z (W64 72) = 72 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb3 : (sig.getD 3 0).toNat < 256 := (sig.getD 3 0).isLt
  have eT : sint.Z (W64 4 + W64 (uint.Z (sig.getD 3 0))) = 4 + ((sig.getD 3 0).toNat : Int) := by
    rw [sint_add_small _ _ (by omega) (by rw [sint_W64_uint_w8]; omega), lits.2.2.2.1,
      sint_W64_uint_w8]
  have eL : sint.Z (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1) =
      5 + ((sig.getD 3 0).toNat : Int) := by
    rw [sint_add_small _ _ (by omega) (by omega), eT, lits.2.1]; ring
  have eO : sint.Z (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1) =
      6 + ((sig.getD 3 0).toNat : Int) := by
    rw [sint_add_small _ _ (by omega) (by omega), eL, lits.2.1]; ring
  have eO1 : sint.Z (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1 + W64 1) =
      7 + ((sig.getD 3 0).toNat : Int) := by
    rw [sint_add_small _ _ (by omega) (by omega), eO, lits.2.1]; ring
  have l5 : sint.Z (W64 5) = 5 := rfl
  have w8lits : (W8 48).toNat = 48 ∧ (W8 2).toNat = 2 ∧ (W8 0).toNat = 0 ∧ (W8 128).toNat = 128 :=
    ⟨rfl, rfl, rfl, rfl⟩
  unfold checkSignatureEncoding
  rw [show hasFlagBit w flagDERSignatures = hasFlagBit w (W32 64) from rfl,
    show hasFlagBit w flagLowS = hasFlagBit w (W32 128) from rfl,
    show hasFlagBit w flagStrictEncoding = hasFlagBit w (W32 2048) from rfl]
  wp_auto
  simp only [txscript.v2.ScriptVerifyDERSignatures]
  wp_apply wpHasFlag vm w (W32 64) $$ [$Hf] as Hf
  cases hd : hasFlagBit w (W32 64)
  all_goals try wp_auto
  on_goal 1 =>
    simp only [txscript.v2.ScriptVerifyLowS]
    wp_apply wpHasFlag vm w (W32 128) $$ [$Hf] as Hf
    cases hl : hasFlagBit w (W32 128)
    all_goals wp_auto
    on_goal 1 =>
      simp only [txscript.v2.ScriptVerifyStrictEncoding]
      wp_apply wpHasFlag vm w (W32 2048) $$ [$Hf] as Hf
      cases hs : hasFlagBit w (W32 2048)
      all_goals wp_auto
      on_goal 1 =>
        iapply HΦ
        iframe
        ipureintro
        rfl
  -- Three goals remain: at least one of the gate bits is set.
  all_goals simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  all_goals simp only [TxscriptCrypto.length_toU8, toU8_getD_toNat]
  -- `len(sig) < minSigLen`.
  all_goals wp_if_destruct
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `len(sig) > maxSigLen`.
  all_goals wp_if_destruct
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `sig[0] != asn1SequenceID`.
  all_goals (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 0) 0 lits.1 (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD 0 0) Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try simp only [BitVec.toNat_eq, w8lits] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `int(sig[dataLenOffset]) != sigLen - 2`.
  all_goals (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 1) 1 lits.2.1 (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD 1 0) Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try rw [w64_eq_iff_sint, sint_W64_uint_w8, sint_sub_small _ _ (by omega) (by omega),
    lits.2.2.1, hL] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `rLen := int(sig[rLenOffset])` and the S offsets.
  all_goals (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 3) 3 rfl (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD 3 0) Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  -- `sTypeOffset >= sigLen`.
  all_goals wp_if_destruct
  all_goals try rw [eT] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `sLenOffset >= sigLen`.
  all_goals wp_if_destruct
  all_goals try rw [eL] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `sLen := int(sig[sLenOffset])`; `sOffset + sLen != sigLen`.
  all_goals (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1)
      (4 + (sig.getD 3 0).toNat + 1) (by rw [eL]; push_cast; ring) (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD (4 + (sig.getD 3 0).toNat + 1) 0)
      Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try rw [w64_eq_iff_sint, sint_add_small _ _ (by omega) (by rw [sint_W64_uint_w8]; omega),
    eO, sint_W64_uint_w8, hL] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `sig[rTypeOffset] != asn1IntegerID`.
  all_goals (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 2) 2 lits.2.2.1 (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD 2 0) Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try simp only [BitVec.toNat_eq, w8lits] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `rLen == 0`.
  all_goals wp_if_destruct
  all_goals try rw [w64_eq_iff_sint, sint_W64_uint_w8, lits.1] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `sig[rOffset] & 0x80 != 0`.
  all_goals (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 4) 4 lits.2.2.2.1 (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD 4 0) Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try simp only [BitVec.toNat_eq, BitVec.toNat_and, w8lits] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `rLen > 1 && sig[rOffset] == 0 && sig[rOffset+1] & 0x80 == 0`.
  all_goals wp_if_destruct
  all_goals try rw [sint_W64_uint_w8, lits.2.1] at Hif
  all_goals try (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 4) 4 lits.2.2.2.1 (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD 4 0) Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  all_goals try wp_if_destruct
  all_goals try simp only [BitVec.toNat_eq, w8lits] at Hif
  all_goals try (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 5) 5 l5 (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD 5 0) Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  all_goals try wp_if_destruct
  all_goals try simp only [BitVec.toNat_eq, BitVec.toNat_and, w8lits] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `sig[sTypeOffset] != asn1IntegerID`.
  all_goals (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 4 + W64 (uint.Z (sig.getD 3 0))) (4 + (sig.getD 3 0).toNat) (by rw [eT]; push_cast; ring) (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD (4 + (sig.getD 3 0).toNat) 0) Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try simp only [BitVec.toNat_eq, w8lits] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `sLen == 0`.
  all_goals wp_if_destruct
  all_goals try rw [w64_eq_iff_sint, sint_W64_uint_w8, lits.1] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `sig[sOffset] & 0x80 != 0`.
  all_goals (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1) (4 + (sig.getD 3 0).toNat + 1 + 1) (by rw [eO]; push_cast; ring) (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD (4 + (sig.getD 3 0).toNat + 1 + 1) 0) Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try simp only [BitVec.toNat_eq, BitVec.toNat_and, w8lits] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- `sLen > 1 && sig[sOffset] == 0 && sig[sOffset+1] & 0x80 == 0`.
  all_goals wp_if_destruct
  all_goals try rw [sint_W64_uint_w8, lits.2.1] at Hif
  all_goals try (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1) (4 + (sig.getD 3 0).toNat + 1 + 1) (by rw [eO]; push_cast; ring) (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD (4 + (sig.getD 3 0).toNat + 1 + 1) 0) Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  all_goals try wp_if_destruct
  all_goals try simp only [BitVec.toNat_eq, w8lits] at Hif
  all_goals try (
    obtain ⟨Hb, Hget⟩ := sliceIdx Hlen (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1 + W64 1) (4 + (sig.getD 3 0).toNat + 1 + 1 + 1) (by rw [eO1]; push_cast; ring) (by omega)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ sig DFrac.discard (sig.getD (4 + (sig.getD 3 0).toNat + 1 + 1 + 1) 0) Hb.1
    on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact Hget)
    iintro -)
  all_goals try wp_auto
  all_goals try wp_if_destruct
  all_goals try simp only [BitVec.toNat_eq, BitVec.toNat_and, w8lits] at Hif
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by omega)]
    exact ⟨_, _, rfl⟩)
  all_goals rw [ite_of_neg (by omega)]
  -- LOW_S: `hasFlag(ScriptVerifyLowS) && isHighS(sig[sOffset:sOffset+sLen])`.
  all_goals wp_apply wpHasFlag vm w (W32 128) $$ [$Hf] as Hf
  all_goals cases hl2 : hasFlagBit w (W32 128)
  all_goals try exact absurd (hl.symm.trans hl2) (by decide)
  all_goals wp_auto
  all_goals try (
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_neg (by simp)]
    rfl)
  all_goals (
    have eS : sint.Z (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1 + W64 (uint.Z (sig.getD (4 + (sig.getD 3 0).toNat + 1) 0))) = 6 + ((sig.getD 3 0).toNat : Int) +
        ((sig.getD (4 + (sig.getD 3 0).toNat + 1) 0).toNat : Int) := by
      rw [sint_add_small _ _ (by omega) (by rw [sint_W64_uint_w8]; omega), eO, sint_W64_uint_w8]
    have hbS : 0 ≤ sint.Z (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1) ∧ sint.Z (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1) ≤ sint.Z (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1 + W64 (uint.Z (sig.getD (4 + (sig.getD 3 0).toNat + 1) 0))) ∧
        sint.Z (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1 + W64 (uint.Z (sig.getD (4 + (sig.getD 3 0).toNat + 1) 0))) ≤ sint.Z sl.cap := by
      rw [eO, eS]; omega
    simp only [hbS, _root_.and_self, ↓reduceIte]
    ihave #Hsub := TxscriptTokenizer.ownSlice_slice_discard sl sig (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1) (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1 + W64 (uint.Z (sig.getD (4 + (sig.getD 3 0).toNat + 1) 0)))
      ⟨hbS.1, hbS.2.1, by rw [eS]; omega⟩ $$ Hsl
    have hsub : subslice (sint.nat (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1)) (sint.nat (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1 + W64 (uint.Z (sig.getD (4 + (sig.getD 3 0).toNat + 1) 0)))) sig =
        (sig.drop (4 + (sig.getD 3 0).toNat + 1 + 1)).take
          (sig.getD (4 + (sig.getD 3 0).toNat + 1) 0).toNat := by
      have e1 : sint.nat (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1) = 4 + (sig.getD 3 0).toNat + 1 + 1 := by
        change (sint.Z _).toNat = _; rw [eO]; omega
      have e2 : sint.nat (W64 4 + W64 (uint.Z (sig.getD 3 0)) + W64 1 + W64 1 + W64 (uint.Z (sig.getD (4 + (sig.getD 3 0).toNat + 1) 0))) = 4 + (sig.getD 3 0).toNat + 1 + 1 +
          (sig.getD (4 + (sig.getD 3 0).toNat + 1) 0).toNat := by
        change (sint.Z _).toNat = _; rw [eS]; omega
      rw [e1, e2, subslice_add]
    rw [hsub]
    wp_apply wpIsHighS _ _
    on_goal 1 => (isplitr; iexact Hsub; iexact Hhalf)
    iintro -)
  all_goals wp_if_destruct
  all_goals try (
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_pos (by
      refine ⟨by trivial, ?_⟩
      simp only [isHighS, TxscriptCrypto.toU8, List.map_take, List.map_drop,
        decide_eq_true_eq] at Hif ⊢
      exact Hif)]
    exact ⟨_, _, rfl⟩)
  all_goals (
    iapply HΦ
    iframe
    ipureintro
    rw [ite_of_neg (by
      rintro ⟨-, h⟩
      simp only [isHighS, TxscriptCrypto.toU8, List.map_take, List.map_drop,
        decide_eq_true_eq] at h Hif
      exact Hif h)]
    rfl)

end

end Sig
end TxscriptEngine
end Perennial
