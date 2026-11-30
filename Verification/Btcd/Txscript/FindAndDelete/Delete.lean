import Txscript.FindAndDelete.OpEnd
import Txscript.FindAndDelete.PushEncoding
import Txscript.Engine.Compare
import Txscript.Tokenizer.State

/-!
  # `findAndDelete` and `removeSignature` are the Lean rule's `FindAndDelete`

  The fork's `findAndDelete(script, pattern)` (`txscript/findanddelete.go`)
  returns `script` unchanged for an empty pattern. Otherwise it allocates
  `result` with the script's capacity and loops: append `script[pc2:pc]`
  (the token kept last time), skip every back-to-back copy of the pattern at
  `pc` (`n-pc >= m && bytes.Equal(script[pc:pc+m], pattern)`), set `pc2 = pc`,
  and ask `scriptOpEnd` for the end of the token at `pc`, stopping when there
  is none. If nothing was skipped it returns `script` itself; otherwise
  `result` with the unscanned tail `script[pc2:]` appended.

  The loop invariant `DeleteInv` relates the bytes kept to the Lean rule
  (`BtcVerified/Script/Interpreter/FindAndDelete.lean`): the kept bytes
  followed by `findAndDeleteFrom` run from `pc` are `findAndDeleteFrom` run on
  the whole script; before any removal the kept bytes are the script's first
  `pc` bytes, after one they are shorter than `pc`. Skipping a copy leaves the
  rule's run unchanged (`DeleteInv.remove`), keeping a token advances it by
  one step (`DeleteInv.keep`), and when no token ends at `pc` the rule's
  result is the kept bytes and the rest of the script (`DeleteInv.finish`).
  This holds for every script and pattern, including scripts that stop
  tokenizing: there the rule and Go both keep the unscanned tail.

  Ownership: the script and pattern are only read and are owned read-only.
  The result is stated by `ownFindAndDelete`: when nothing is removed it is
  the script slice itself (it aliases the input), otherwise a fresh, fully
  owned slice, strictly shorter than the script.

  `removeSignature(scriptCode, sig)` is `findAndDelete(scriptCode,
  pushEncoding(sig))` with the flag `len(result) != len(scriptCode)`; the
  flag is exactly whether the Lean result differs from the script code. Its
  one precondition is `wpPushEncoding`'s: the signature is shorter than
  `2 ^ 63 - 5` bytes.

  `bytes.Equal` is the standard library's, assumed through
  `TxscriptEngine.BytesEqualContract` as in the engine's `OP_EQUAL` proof.

  Checked claims:
  * `deleteInv_init`, `DeleteInv.length_le`, `DeleteInv.remove`,
    `DeleteInv.keep`, `DeleteInv.finish`: the loop invariant and its steps.
  * `window_discard`: a read-only slice owns its windows read-only.
  * `wpFindAndDelete`: the translated `findAndDelete` returns the Lean
    `findAndDelete` of the script and pattern, owned as `ownFindAndDelete`.
  * `wpRemoveSignature`: the translated `removeSignature` returns the Lean
    `findAndDelete` of the script code with `pushEncoding sig`, and the flag
    `findAndDelete … ≠ scriptCode`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptFindAndDelete

open TxscriptCrypto _root_.BtcVerified.Script

/-- The loop invariant of the fork's `findAndDelete` at offset `p`, with the
bytes `bs` kept so far: `bs` followed by the rule run from `p` is the rule run
on the whole script; while nothing was removed `bs` is the script's first `p`
bytes, and after a removal it is shorter than `p`. -/
def DeleteInv (S Pt bs : List w8) (fd : Bool) (p : Nat) : Prop :=
  toU8 bs ++ findAndDeleteFrom (toU8 Pt) ((toU8 S).drop p) =
      findAndDeleteFrom (toU8 Pt) (toU8 S) ∧
    (fd = false → bs = S.take p) ∧ (fd = true → bs.length < p)

/-- The invariant holds at the start: nothing kept, nothing removed, offset 0. -/
theorem deleteInv_init (S Pt : List w8) : DeleteInv S Pt [] false 0 := by
  simp [DeleteInv]

/-- The bytes kept are never longer than the offset. -/
theorem DeleteInv.length_le {S Pt bs : List w8} {fd : Bool} {p : Nat} (h : DeleteInv S Pt bs fd p)
    (hp : p ≤ S.length) : bs.length ≤ p := by
  cases fd
  · rw [h.2.1 rfl, List.length_take]; omega
  · exact Nat.le_of_lt (h.2.2 rfl)

/-- Removing a copy of a nonempty pattern found at `p` keeps the invariant at
`p + m`, with the removal recorded. -/
theorem DeleteInv.remove {S Pt bs : List w8} {fd : Bool} {p : Nat} (h : DeleteInv S Pt bs fd p)
    (hp : p ≤ S.length) (hm : Pt ≠ []) (hle : Pt.length ≤ S.length - p)
    (hw : (S.drop p).take Pt.length = Pt) : DeleteInv S Pt bs true (p + Pt.length) := by
  have hpre := (isPrefixOf_drop_iff S Pt p).mpr ⟨hle, hw⟩
  have hne : toU8 Pt ≠ [] := by simpa [toU8] using hm
  refine ⟨?_, by simp, fun _ => ?_⟩
  · rw [← h.1, findAndDeleteFrom_eq_afterDrop,
      findAndDeleteFrom_eq_afterDrop (toU8 Pt) ((toU8 S).drop p),
      dropRepeatedPrefix_of_isPrefixOf _ _ hne hpre, List.drop_drop]
    simp [toU8]
  · have := h.length_le hp
    have : 0 < Pt.length := List.length_pos_iff.mpr hm
    omega

/-- When the pattern is not a prefix at `p` and a token ends at `k`, keeping
that token keeps the invariant at `k`. -/
theorem DeleteInv.keep {S Pt bs : List w8} {fd : Bool} {p k : Nat} (h : DeleteInv S Pt bs fd p)
    (hpre : (toU8 Pt).isPrefixOf ((toU8 S).drop p) = false) (hk : opEnd (toU8 S) p = some k) :
    DeleteInv S Pt (bs ++ (S.drop p).take (k - p)) fd k := by
  obtain ⟨hlt, hle⟩ := opEnd_bounds hk
  have hl : (toU8 S).length = S.length := by simp [toU8]
  refine ⟨?_, fun hf => ?_, fun hf => ?_⟩
  · have e := afterDrop_drop (toU8 Pt) (toU8 S) p
    rw [hk] at e
    rw [← h.1, findAndDeleteFrom_eq_afterDrop _ ((toU8 S).drop p),
      dropRepeatedPrefix_of_not_isPrefixOf _ _ hpre, e]
    simp [toU8, List.map_take, List.map_drop]
  · rw [h.2.1 hf, ← List.take_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
  · have := h.2.2 hf
    simp only [List.length_append, List.length_take, List.length_drop]
    omega

/-- When the pattern is not a prefix at `p` and no token ends there, the rule's
result is the bytes kept followed by the rest of the script. -/
theorem DeleteInv.finish {S Pt bs : List w8} {fd : Bool} {p : Nat} (h : DeleteInv S Pt bs fd p)
    (hpre : (toU8 Pt).isPrefixOf ((toU8 S).drop p) = false) (hk : opEnd (toU8 S) p = none) :
    findAndDeleteFrom (toU8 Pt) (toU8 S) = toU8 (bs ++ S.drop p) := by
  have e := afterDrop_drop (toU8 Pt) (toU8 S) p
  rw [hk] at e
  rw [← h.1, findAndDeleteFrom_eq_afterDrop _ ((toU8 S).drop p),
    dropRepeatedPrefix_of_not_isPrefixOf _ _ hpre, e]
  simp [toU8, List.map_drop]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- A read-only slice gives read-only ownership of its window from `a` to `b`. -/
theorem window_discard (sl : GoSlice) (S : List w8) (a b : w64)
    (h : 0 ≤ sint.Z a ∧ sint.Z a ≤ sint.Z b ∧ sint.Z b ≤ sint.Z sl.len) :
    (sl ↦*□ S : IProp GF) ⊢ slice.slice sl w8 a b ↦*□
      (S.drop (sint.Z a).toNat).take ((sint.Z b).toNat - (sint.Z a).toNat) := by
  have e : (S.drop (sint.Z a).toNat).take ((sint.Z b).toNat - (sint.Z a).toNat) =
      subslice (sint.nat a) (sint.nat b) S := by
    rw [subslice, List.drop_take]
  rw [e]
  exact TxscriptTokenizer.ownSlice_slice_discard sl S a b h

/-- The slice `out` a deletion returns, for the input slice `sl` holding
`script` and the Lean result `result`: either `out` is `sl` itself and the
result is the script unchanged, or `out` is a fresh, fully owned slice (with
its capacity) holding the result, which is strictly shorter than the script. -/
noncomputable def ownFindAndDelete (out sl : GoSlice) (script : List w8) (result : List UInt8) :
    IProp GF :=
  iprop(⌜out = sl ∧ result = toU8 script⌝ ∨
    (out ↦* ofU8 result ∗ ownSliceCap w8 out (DFrac.own 1) ∗ ⌜result.length < script.length⌝))

/-- For any script and pattern held read-only, the translated
`findAndDelete(script, pattern)` returns the Lean rule's `findAndDelete` of
the script and pattern, owned as `ownFindAndDelete`: the script slice itself
when the rule leaves the script unchanged, otherwise a fresh slice. -/
theorem wpFindAndDelete [FuncUnfold txscript.v2.findAndDelete [] txscript.v2.findAndDelete.impl]
    [FuncUnfold txscript.v2.scriptOpEnd [] txscript.v2.scriptOpEnd.impl]
    (beq : TxscriptEngine.BytesEqualContract (GF := GF))
    (sl psl : GoSlice) (script pattern : List w8) :
    {{ (sl ↦*□ script ∗ psl ↦*□ pattern : IProp GF) }}
      (App (App (Val #(functions txscript.v2.findAndDelete [])) (Val #sl)) (Val #psl))
    {{ (out : GoSlice), RET #out;
        ownFindAndDelete out sl script (findAndDelete (toU8 script) (toU8 pattern)) }} := by
  wp_start as ⟨#Hs, #Hp⟩
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hplen := ownSlice_len $$ Hp
  have Hn : sint.Z sl.len = script.length := by
    rw [Hlen.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]; omega
  have Hm : sint.Z psl.len = pattern.length := by
    rw [Hplen.1, show sint.nat psl.len = (sint.Z psl.len).toNat from rfl]; omega
  have Hn63 : (script.length : Int) < 2 ^ 63 := by rw [← Hn]; word
  wp_auto
  wp_if_destruct
  · iapply HΦ
    unfold ownFindAndDelete
    ileft
    ipureintro
    have : pattern = [] :=
      List.eq_nil_of_length_eq_zero (by rw [Hif] at Hm; simpa using Hm.symm)
    subst this
    exact ⟨rfl, findAndDelete_nil _⟩
  · wp_apply wp_slice_make3 (V := w8) (W64 0) sl.len ⟨by decide, Hlen.2⟩ as %rs0 ⟨Hr, Hcap, -⟩
    try wp_auto
    have hm0 : pattern ≠ [] := by
      intro h; subst h; exact Hif (by apply BitVec.eq_of_toInt_eq; simpa using Hm)
    ihave IH : iprop(∃ (bs : List w8) (rs : GoSlice) (fd : Bool) (p p2 : w64),
        "result" ∷ result_ptr ↦ rs ∗ "Hr" ∷ rs ↦* bs ∗
        "Hcap" ∷ ownSliceCap w8 rs (DFrac.own 1) ∗
        "found" ∷ found_ptr ↦ fd ∗ "pc" ∷ pc_ptr ↦ p ∗ "pc2" ∷ pc2_ptr ↦ p2 ∗
        "%Hinv" ∷ ⌜0 ≤ sint.Z p2 ∧ sint.Z p2 ≤ sint.Z p ∧ sint.Z p ≤ script.length ∧
          DeleteInv script pattern (bs ++ (script.drop (sint.Z p2).toNat).take
            ((sint.Z p).toNat - (sint.Z p2).toNat)) fd (sint.Z p).toNat⌝)
      $$ [result Hr Hcap found pc pc2]
    · iexists [], rs0, false, W64 0, W64 0
      iframe
      ipureintro
      refine ⟨by decide, le_refl _, by simp, ?_⟩
      simpa using deleteInv_init script pattern
    wp_for IH
    obtain ⟨H0, H1, H2, Hd⟩ := Hinv
    ihave %Hwf := ownSlice_wf $$ Hs
    have Hb : 0 ≤ sint.Z p2 ∧ sint.Z p2 ≤ sint.Z p ∧ sint.Z p ≤ sint.Z sl.len := ⟨H0, H1, by omega⟩
    simp only [show 0 ≤ sint.Z p2 ∧ sint.Z p2 ≤ sint.Z p ∧ sint.Z p ≤ sint.Z sl.cap from
      ⟨H0, H1, by omega⟩, _root_.and_self, ↓reduceIte]
    ihave #Hw := window_discard sl script p2 p Hb $$ Hs
    wp_apply wp_slice_append (V := w8) (t := go.byte) rs bs _ _ DFrac.discard
      $$ [$Hr $Hcap $Hw] as %rs1 ⟨Hr, Hcap, -⟩
    try wp_auto
    generalize hbs1 : bs ++ (script.drop (sint.Z p2).toNat).take
      ((sint.Z p).toNat - (sint.Z p2).toNat) = bs1 at Hd ⊢
    ihave IH2 : iprop(∃ (fd' : Bool) (q : w64),
        "found" ∷ found_ptr ↦ fd' ∗ "pc" ∷ pc_ptr ↦ q ∗
        "%Hq" ∷ ⌜0 ≤ sint.Z q ∧ sint.Z q ≤ script.length ∧
          DeleteInv script pattern bs1 fd' (sint.Z q).toNat⌝) $$ [found pc]
    · iexists fd, p
      iframe
      ipureintro
      exact ⟨by omega, H2, Hd⟩
    wp_for IH2
    obtain ⟨Hq0, Hq1, Hqd⟩ := Hq
    have hsub : sint.Z (sl.len - q) = script.length - sint.Z q := by word
    wp_if_destruct
    · have hqm : sint.Z (q + psl.len) = sint.Z q + pattern.length := by word
      have Hb2 : 0 ≤ sint.Z q ∧ sint.Z q ≤ sint.Z (q + psl.len) ∧
          sint.Z (q + psl.len) ≤ sint.Z sl.len := ⟨Hq0, by omega, by omega⟩
      simp only [show 0 ≤ sint.Z q ∧ sint.Z q ≤ sint.Z (q + psl.len) ∧
          sint.Z (q + psl.len) ≤ sint.Z sl.cap from ⟨Hq0, by omega, by omega⟩,
        _root_.and_self, ↓reduceIte]
      ihave #Hw2 := window_discard sl script q (q + psl.len) Hb2 $$ Hs
      wp_auto
      wp_apply (beq (slice.slice sl w8 q (q + psl.len)) psl DFrac.discard DFrac.discard _ pattern)
        $$ [$Hw2]
      · iexact Hp
      iintro -
      have hwin : (sint.Z (q + psl.len)).toNat - (sint.Z q).toNat = pattern.length := by omega
      rw [hwin]
      by_cases hw : (script.drop (sint.Z q).toNat).take pattern.length = pattern
      · simp only [hw, decide_true, ↓reduceIte]
        wp_auto
        wp_for_post
        iframe
        iexists true, q + psl.len
        iframe
        ipureintro
        refine ⟨by omega, by omega, ?_⟩
        rw [show (sint.Z (q + psl.len)).toNat = (sint.Z q).toNat + pattern.length by omega]
        exact Hqd.remove (by omega) hm0 (by omega) hw
      · have hnp : (toU8 pattern).isPrefixOf ((toU8 script).drop (sint.Z q).toNat) = false := by
          cases h : (toU8 pattern).isPrefixOf ((toU8 script).drop (sint.Z q).toNat)
          · rfl
          · exact absurd ((isPrefixOf_drop_iff script pattern _).mp h).2 hw
        simp only [hw, decide_false]
        cleanup_bool_decide
        try wp_auto
        wp_apply wpScriptOpEnd sl script q Hq0 $$ [Hs]
        · iexact Hs
        try wp_auto
        cases hk : opEnd (toU8 script) (sint.Z q).toNat with
        | none =>
          have hfin := Hqd.finish hnp hk
          rw [show opEndWord (toU8 script) (sint.Z q).toNat = W64 (-1) by simp [opEndWord, hk]]
          wp_if_destruct
          · wp_for_post
            have hne : ¬ toU8 pattern = [] := by simpa [toU8] using hm0
            cases fd'
            · wp_auto
              iapply HΦ
              unfold ownFindAndDelete
              ileft
              ipureintro
              refine ⟨rfl, ?_⟩
              simp only [findAndDelete, hne, ↓reduceIte]
              rw [hfin, Hqd.2.1 rfl, List.take_append_drop]
            · wp_auto
              simp only [show 0 ≤ sint.Z q ∧ sint.Z q ≤ sint.Z sl.len ∧
                  sint.Z sl.len ≤ sint.Z sl.cap from
                ⟨Hq0, by omega, by omega⟩, _root_.and_self, ↓reduceIte]
              ihave #Hw3 := window_discard sl script q sl.len ⟨Hq0, by omega, le_refl _⟩ $$ Hs
              wp_apply wp_slice_append (V := w8) (t := go.byte) rs1 bs1 _ _ DFrac.discard
                $$ [$Hr $Hcap $Hw3] as %rs2 ⟨Hr, Hcap, -⟩
              try wp_auto
              iapply HΦ
              unfold ownFindAndDelete
              iright
              have hwin3 : (script.drop (sint.Z q).toNat).take
                  ((sint.Z sl.len).toNat - (sint.Z q).toNat) =
                  script.drop (sint.Z q).toNat := List.take_of_length_le (by simp; omega)
              have eres : findAndDelete (toU8 script) (toU8 pattern) =
                  toU8 (bs1 ++ script.drop (sint.Z q).toNat) := by
                simp only [findAndDelete, hne, ↓reduceIte]; exact hfin
              rw [eres, ofU8_toU8, hwin3]
              iframe
              ipureintro
              have := Hqd.2.2 rfl
              simp only [toU8, List.length_map, List.length_append, List.length_drop]
              omega
          · exfalso; exact Hif (by decide)
        | some k =>
          obtain ⟨hk1, hk2⟩ := opEnd_bounds hk
          have hk2' : k ≤ script.length := by simpa [toU8] using hk2
          have hkeep := Hqd.keep hnp hk
          rw [show opEndWord (toU8 script) (sint.Z q).toNat = W64 (k : Int) by simp [opEndWord, hk]]
          have hkz : sint.Z (W64 (k : Int)) = k := by
            rw [TxscriptTokenizer.sint_W64 _ ⟨by omega, by omega⟩]
          wp_if_destruct
          · exfalso; rw [show sint.Z (W64 0) = 0 from rfl] at Hif; omega
          · wp_for_post
            iframe
            iexists bs1, rs1, fd', W64 k, q
            iframe
            ipureintro
            refine ⟨Hq0, by omega, by omega, ?_⟩
            rw [hkz]
            simpa using hkeep
    · have hnp : (toU8 pattern).isPrefixOf ((toU8 script).drop (sint.Z q).toNat) = false := by
        cases h : (toU8 pattern).isPrefixOf ((toU8 script).drop (sint.Z q).toNat)
        · rfl
        · have := ((isPrefixOf_drop_iff script pattern _).mp h).1; omega
      wp_apply wpScriptOpEnd sl script q Hq0 $$ [Hs]
      · iexact Hs
      try wp_auto
      cases hk : opEnd (toU8 script) (sint.Z q).toNat with
      | none =>
        have hfin := Hqd.finish hnp hk
        rw [show opEndWord (toU8 script) (sint.Z q).toNat = W64 (-1) by simp [opEndWord, hk]]
        wp_if_destruct
        · wp_for_post
          have hne : ¬ toU8 pattern = [] := by simpa [toU8] using hm0
          cases fd'
          · wp_auto
            iapply HΦ
            unfold ownFindAndDelete
            ileft
            ipureintro
            refine ⟨rfl, ?_⟩
            simp only [findAndDelete, hne, ↓reduceIte]
            rw [hfin, Hqd.2.1 rfl, List.take_append_drop]
          · wp_auto
            simp only [show 0 ≤ sint.Z q ∧ sint.Z q ≤ sint.Z sl.len ∧
                  sint.Z sl.len ≤ sint.Z sl.cap from
              ⟨Hq0, by omega, by omega⟩, _root_.and_self, ↓reduceIte]
            ihave #Hw3 := window_discard sl script q sl.len ⟨Hq0, by omega, le_refl _⟩ $$ Hs
            wp_apply wp_slice_append (V := w8) (t := go.byte) rs1 bs1 _ _ DFrac.discard
              $$ [$Hr $Hcap $Hw3] as %rs2 ⟨Hr, Hcap, -⟩
            try wp_auto
            iapply HΦ
            unfold ownFindAndDelete
            iright
            have hwin3 : (script.drop (sint.Z q).toNat).take
                  ((sint.Z sl.len).toNat - (sint.Z q).toNat) =
                script.drop (sint.Z q).toNat := List.take_of_length_le (by simp; omega)
            have eres : findAndDelete (toU8 script) (toU8 pattern) =
                  toU8 (bs1 ++ script.drop (sint.Z q).toNat) := by
              simp only [findAndDelete, hne, ↓reduceIte]; exact hfin
            rw [eres, ofU8_toU8, hwin3]
            iframe
            ipureintro
            have := Hqd.2.2 rfl
            simp only [toU8, List.length_map, List.length_append, List.length_drop]
            omega
        · exfalso; exact Hif (by decide)
      | some k =>
        obtain ⟨hk1, hk2⟩ := opEnd_bounds hk
        have hk2' : k ≤ script.length := by simpa [toU8] using hk2
        have hkeep := Hqd.keep hnp hk
        rw [show opEndWord (toU8 script) (sint.Z q).toNat = W64 (k : Int) by simp [opEndWord, hk]]
        have hkz : sint.Z (W64 (k : Int)) = k := by
          rw [TxscriptTokenizer.sint_W64 _ ⟨by omega, by omega⟩]
        wp_if_destruct
        · exfalso; rw [show sint.Z (W64 0) = 0 from rfl] at Hif; omega
        · wp_for_post
          iframe
          iexists bs1, rs1, fd', W64 k, q
          iframe
          ipureintro
          refine ⟨Hq0, by omega, by omega, ?_⟩
          rw [hkz]
          simpa using hkeep

/-- For a script code and a signature shorter than `2 ^ 63 - 5` bytes, both
held read-only, the translated `removeSignature(scriptCode, sig)` returns the
Lean rule's `findAndDelete` of the script code with `pushEncoding sig` (owned
as `ownFindAndDelete`: the script-code slice itself when nothing is removed,
otherwise a fresh slice), and a flag that is true exactly when that result
differs from the script code. -/
theorem wpRemoveSignature
    [FuncUnfold txscript.v2.removeSignature [] txscript.v2.removeSignature.impl]
    [FuncUnfold txscript.v2.findAndDelete [] txscript.v2.findAndDelete.impl]
    [FuncUnfold txscript.v2.scriptOpEnd [] txscript.v2.scriptOpEnd.impl]
    [FuncUnfold txscript.v2.pushEncoding [] txscript.v2.pushEncoding.impl]
    (beq : TxscriptEngine.BytesEqualContract (GF := GF))
    (csl ssl : GoSlice) (code sig : List w8) (hsig : sig.length + 5 < 2 ^ 63) :
    {{ (csl ↦*□ code ∗ ssl ↦*□ sig : IProp GF) }}
      (App (App (Val #(functions txscript.v2.removeSignature [])) (Val #csl)) (Val #ssl))
    {{ (out : GoSlice) (found : Bool), RET (PairV #out #found);
        ownFindAndDelete out csl code (findAndDelete (toU8 code) (pushEncoding (toU8 sig))) ∗
        ⌜found = decide (findAndDelete (toU8 code) (pushEncoding (toU8 sig)) ≠ toU8 code)⌝ }} := by
  wp_start as ⟨#Hc, #Hsg⟩
  ihave %Hlen := ownSlice_len $$ Hc
  wp_auto
  wp_apply wpPushEncoding ssl sig hsig $$ [Hsg] as %pe ⟨Hpe, -⟩
  · iexact Hsg
  imod ownSlice_persist $$ Hpe with #Hpe
  wp_apply wpFindAndDelete beq csl pe code _ $$ [Hc Hpe] as %out Hout
  · isplitl
    · iexact Hc
    · iexact Hpe
  rw [toU8_ofU8]
  unfold ownFindAndDelete
  icases Hout with (%Hal | ⟨Ho, Hcap, %Hlt⟩)
  · obtain ⟨rfl, Heq⟩ := Hal
    wp_auto
    iapply HΦ
    isplitl
    · ileft
      ipureintro
      exact ⟨rfl, Heq⟩
    · ipureintro
      simp [Heq]
  · ihave %Holen := ownSlice_len $$ Ho
    wp_auto
    have hl : (findAndDelete (toU8 code) (pushEncoding (toU8 sig))).length =
        sint.nat out.len := by simpa [ofU8] using Holen.1
    have hne : out.len ≠ csl.len := fun h => by
      rw [h] at hl; omega
    have hne2 : findAndDelete (toU8 code) (pushEncoding (toU8 sig)) ≠ toU8 code := fun h => by
      rw [h] at Hlt; simp [toU8] at Hlt
    simp only [hne, decide_false, Bool.not_false]
    iapply HΦ
    isplitl
    · iright
      iframe
      ipureintro
      exact Hlt
    · ipureintro
      simp [hne2]

end
end TxscriptFindAndDelete
end Perennial
