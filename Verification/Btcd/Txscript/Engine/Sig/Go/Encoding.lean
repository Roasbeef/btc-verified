import Txscript.Engine.If
import Txscript.Engine.Sig.Encoding
import Txscript.Engine.Sig.Go.Basic

/-!
  # The encoding checks: Go against their transcriptions

  Triples for the fork's three engine methods `checkHashTypeEncoding`,
  `checkPubKeyEncoding` and `checkSignatureEncoding` (`engine.go`, commit
  `adf3176`): each returns the error its transcription in `Sig/Encoding.lean`
  gives, in the sense of `ScriptErrRel` (nil on success, a script `Error` on
  failure). They read the flag word and, for the public-key check, the
  witness program and version; the byte slices are owned at any fraction and
  returned unchanged.

  Snapshot bodies unfolded: `Engine.checkHashTypeEncoding`,
  `Engine.checkPubKeyEncoding`, `isCompressedPubKey`,
  `Engine.checkSignatureEncoding`, `isHighS` (through `wpIsHighS`),
  `Engine.hasFlag`, `Engine.isWitnessVersionActive`, `scriptError`.

  Checked claims:
  * `wpCheckHashTypeEncoding`: `checkHashTypeEncoding(ht)` returns the
    outcome of `Sig.checkHashTypeEncoding flags ht`.
  * `wpCheckPubKeyEncoding`: `checkPubKeyEncoding(pk)` returns the outcome of
    `Sig.checkPubKeyEncoding flags (isWitnessVersionActive 0) pk`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Sig

/-- The transcription's hash-type range test is Go's unsigned comparisons. -/
theorem hashTypeCond_iff (ht : w32) :
    (UInt32.ofBitVec ht &&& ~~~128 < 1 ∨ UInt32.ofBitVec ht &&& ~~~128 > 3) ↔
      (uint.Z (ht &&& ~~~W32 128) < uint.Z (W32 1) ∨ uint.Z (W32 3) < uint.Z (ht &&& ~~~W32 128)) := by
  have h : (UInt32.ofBitVec ht &&& ~~~128).toNat = (ht &&& ~~~W32 128).toNat := rfl
  simp only [UInt32.lt_iff_toNat_lt, gt_iff_lt, h]
  unfold uint.Z
  simp

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine


/-- `vm.checkHashTypeEncoding(ht)` returns the outcome of the transcription
`checkHashTypeEncoding` on the flag word and the hash type, and leaves the
flag word unchanged. -/
theorem wpCheckHashTypeEncoding (vm : Loc) (w ht : w32) :
    {{ (engineField go!"flags" vm ↦ w : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!!
          go!"checkHashTypeEncoding")) (Val #ht))
    {{ (err : GoInterface), RET #err; engineField go!"flags" vm ↦ w ∗
        ⌜ScriptErrRel (checkHashTypeEncoding w (UInt32.ofBitVec ht)) err⌝ }} := by
  wp_start as Hf
  wp_auto
  simp only [txscript.v2.ScriptVerifyStrictEncoding]
  wp_apply wpHasFlag vm w (W32 2048) $$ [$Hf] as Hf
  unfold checkHashTypeEncoding
  rw [show hasFlagBit w flagStrictEncoding = hasFlagBit w (W32 2048) from rfl]
  cases hse : hasFlagBit w (W32 2048)
  · wp_auto
    iapply HΦ
    iframe
    ipureintro; rfl
  · wp_auto
    repeat' (wp_if_destruct <;> try wp_auto)
    all_goals try (wp_apply wpScriptError; try wp_auto)
    all_goals iapply HΦ
    all_goals iframe
    all_goals ipureintro
    all_goals simp only [ScriptErrRel, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hashTypeCond_iff]
    · simp only [Hif, true_or, ↓reduceIte]; exact ⟨_, _, rfl⟩
    · simp only [Hif, or_true, ↓reduceIte]; exact ⟨_, _, rfl⟩
    · simp only [*, or_self, ↓reduceIte]

/-- `isCompressedPubKey(pk)` returns the transcription's `isCompressedPubKey`
of the bytes and gives the slice back. -/
theorem wpIsCompressedPubKey
    [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
    (sl : GoSlice) (pk : List w8) (dq : DFrac) :
    {{ (sl ↦*{dq} pk : IProp GF) }}
      (App (Val #(functions txscript.v2.isCompressedPubKey [])) (Val #sl))
    {{ RET #(isCompressedPubKey (toU8 pk)); sl ↦*{dq} pk }} := by
  wp_start as Hsl
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_auto
  wp_if_destruct
  · have hl : pk.length = 33 := by rw [Hlen.1, Hif]; rfl
    obtain ⟨b, rest, rfl⟩ : ∃ b rest, pk = b :: rest := by
      cases pk with
      | nil => simp at hl
      | cons b rest => exact ⟨b, rest, rfl⟩
    have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
      rw [Hif]; decide
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ (b :: rest) dq b Hb.1 $$ [Hsl] with Hsl
    · iframe; ipureintro; rfl
    have hc : isCompressedPubKey (toU8 (b :: rest)) = decide (b &&& ~~~W8 1 = W8 2) := by
      have hl' : (toU8 (b :: rest)).length = 33 := by simpa using hl
      simp only [isCompressedPubKey, hl', beq_self_eq_true, Bool.true_and]
      simp only [toU8, List.map_cons, List.getD_cons_zero]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro h; have := congrArg UInt8.toBitVec h; exact this
      · intro h; exact UInt8.toBitVec_inj.mp h
    rw [hc]
    iapply HΦ $$ Hsl
  · have hc : isCompressedPubKey (toU8 pk) = false := by
      have : pk.length ≠ 33 := by
        intro h; apply Hif; rw [h] at Hlen; unfold sint.nat at Hlen; word
      simp [isCompressedPubKey, this]
    rw [hc]
    iapply HΦ $$ Hsl

/-- `vm.checkPubKeyEncoding(pk)` returns the outcome of the transcription
`checkPubKeyEncoding` on the flag word, the engine's
`isWitnessVersionActive(0)` and the key bytes, and leaves the fields and the
slice unchanged. -/
theorem wpCheckPubKeyEncoding
    [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
    (vm : Loc) (w : w32) (prog : GoSlice) (wv : w64) (sl : GoSlice) (pk : List w8) (dq : DFrac) :
    {{ (engineField go!"flags" vm ↦ w ∗ engineField go!"witnessProgram" vm ↦ prog ∗
        engineField go!"witnessVersion" vm ↦ wv ∗ sl ↦*{dq} pk : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!!
          go!"checkPubKeyEncoding")) (Val #sl))
    {{ (err : GoInterface), RET #err; engineField go!"flags" vm ↦ w ∗
        engineField go!"witnessProgram" vm ↦ prog ∗ engineField go!"witnessVersion" vm ↦ wv ∗
        sl ↦*{dq} pk ∗
        ⌜ScriptErrRel (checkPubKeyEncoding w (decide (prog ≠ slice.nil ∧ wv = W64 0)) (toU8 pk))
          err⌝ }} := by
  wp_start as ⟨Hf, Hp, Hv, Hsl⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  unfold checkPubKeyEncoding
  have hl : (toU8 pk).length = sint.nat sl.len ∧ 0 ≤ sint.Z sl.len := by simpa using Hlen
  simp only [← sliceLen_eq_iff hl 33 (by norm_num), ← sliceLen_eq_iff hl 65 (by norm_num)]
  rw [show hasFlagBit w flagWitnessPubKeyType = hasFlagBit w (W32 32768) from rfl,
    show hasFlagBit w flagStrictEncoding = hasFlagBit w (W32 2048) from rfl]
  wp_auto
  simp only [txscript.v2.ScriptVerifyWitnessPubKeyType]
  wp_apply wpHasFlag vm w (W32 32768) $$ [$Hf] as Hf
  cases h1 : hasFlagBit w (W32 32768)
  all_goals wp_auto
  on_goal 2 =>
    wp_apply wpIsWitnessVersionActive vm prog wv (W64 0) $$ [$Hp $Hv] as ⟨Hp, Hv⟩
    cases h2 : decide (prog ≠ slice.nil ∧ wv = W64 0)
    all_goals wp_auto
    on_goal 2 =>
      wp_apply wpIsCompressedPubKey sl pk dq $$ [$Hsl] as Hsl
      cases h3 : isCompressedPubKey (toU8 pk)
      all_goals wp_auto
      on_goal 1 =>
        wp_apply wpScriptError
        iapply HΦ
        iframe
        ipureintro
        exact ⟨_, _, rfl⟩
  all_goals simp only [txscript.v2.ScriptVerifyStrictEncoding]
  all_goals wp_apply wpHasFlag vm w (W32 2048) $$ [$Hf] as Hf
  all_goals cases h4 : hasFlagBit w (W32 2048)
  all_goals wp_auto
  all_goals try (
    iapply HΦ
    iframe
    ipureintro
    rfl)
  all_goals (rcases pk with _ | ⟨b, rest⟩)
  all_goals wp_if_destruct
  all_goals try (
    exfalso
    have := (sliceLen_eq_iff Hlen 33 (by norm_num)).mp Hif
    simp at this
    done)
  all_goals try (
    have Hb := idx0_inBounds Hlen
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ (b :: rest) dq b Hb.1 $$ [Hsl] with Hsl
    on_goal 1 => (iframe; ipureintro; rfl)
    wp_if_destruct
    on_goal 2 => (
      simp only [Hb, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index sl _ (b :: rest) dq b Hb.1 $$ [Hsl] with Hsl
      on_goal 1 => (iframe; ipureintro; rfl)))
  -- The 65-byte test, then the final error.
  all_goals try wp_if_destruct
  all_goals try (
    exfalso
    have := (sliceLen_eq_iff Hlen 65 (by norm_num)).mp Hif
    simp at this
    done)
  all_goals try (
    have Hb := idx0_inBounds Hlen
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ (b :: rest) dq b Hb.1 $$ [Hsl] with Hsl
    on_goal 1 => (iframe; ipureintro; rfl)
    wp_if_destruct)
  all_goals try wp_if_destruct
  all_goals try (exfalso; simp_all; done)
  all_goals try (wp_apply wpScriptError)
  all_goals (iapply HΦ; iframe; ipureintro)
  all_goals simp_all [ScriptErrRel, toU8, ofBitVec_eq_iff]
  all_goals exact ⟨_, _, rfl⟩

end

end Sig
end TxscriptEngine
end Perennial
