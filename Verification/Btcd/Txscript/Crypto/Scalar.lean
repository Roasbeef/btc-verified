import Txscript.Crypto.Contracts

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptCrypto

open _root_.BtcVerified _root_.BtcVerified.Secp256k1 _root_.BtcVerified.Btcd.ScriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

set_option linter.unusedTactic false in
theorem wpScalarBelowOrder
    [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
    (s : GoSlice) (b : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} b ∗ globalAddr scriptcrypto.groupOrder ↦□
        (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (Val #(functions scriptcrypto.ScalarBelowOrder [])) (Val #s))
    {{ RET #(scalarBelowOrder (toU8 b)); s ↦*{dq} b }} := by
  wp_start as ⟨Hs, #Hg⟩
  ihave %Hlen := ownSlice_len $$ Hs
  wp_auto
  wp_if_destruct
  · have H32len := Hif
    have H32 : b.length = 32 := by rw [Hlen.1, H32len]; rfl
    rename_i key_ptr
    irename : (key_ptr ↦ zero_val w64 : IProp GF) => key
    ihave IH : iprop(∃ (n k : w64),
        "i" ∷ i_ptr ↦ n ∗
        "key" ∷ key_ptr ↦ k ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ 32⌝ ∗
        "%Heq" ∷ ⌜∀ (j : Nat), j < (sint.Z n).toNat →
          b[j]? = (ofU8 groupOrderBytes)[j]?⌝) $$ [i key]
    · iexists _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      intro j hj
      simp at hj
    wp_for IH
    wp_if_destruct
    · have Hlt : (sint.Z n).toNat < 32 := by word
      obtain ⟨x, Hx⟩ : ∃ x, b[(sint.Z n).toNat]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y, Hy⟩ : ∃ y, (ofU8 groupOrderBytes)[(sint.Z n).toNat]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by simp [groupOrderBytes_length]; omega)⟩
      icases array_acc (V := w8) (globalAddr scriptcrypto.groupOrder) (sint.Z n) DFrac.discard 32
        (array.mk 32 (ofU8 groupOrderBytes)) y Hn.1 Hy $$ Hg with ⟨#Hy, -⟩
      have Hbound : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z s.len := ⟨Hn.1, by rw [H32len]; word⟩
      have Hbound' : 0 ≤ sint.Z n ∧ sint.Z n < 32 := ⟨Hn.1, by word⟩
      simp only [Hbound, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index s (sint.Z n) b dq x Hn.1 $$ [Hs] with Hs
      · iframe; ipureintro; exact Hx
      simp only [Hbound', _root_.and_self, ↓reduceIte]
      wp_auto
      wp_if_destruct
      · -- Equal bytes: one more byte of agreement.
        wp_for_post
        iframe
        iexists _, _
        iframe
        ipureintro
        refine ⟨⟨by word, by word⟩, ?_⟩
        intro j hj
        by_cases earlier : j < (sint.Z n).toNat
        · exact Heq j earlier
        · have : j = (sint.Z n).toNat := by word
          subst this
          rw [Hx, Hy, Hif]
      · -- The first differing byte decides.
        simp only [Hbound, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index s (sint.Z n) b dq x Hn.1 $$ [Hs] with Hs
        · iframe; ipureintro; exact Hx
        simp only [Hbound', _root_.and_self, ↓reduceIte]
        wp_auto
        wp_for_post
        have Hg' : groupOrderBytes = toU8 (ofU8 groupOrderBytes) := (toU8_ofU8 _).symm
        have Hcmp := natOfBytes_lt_iff_of_getElem? (b := toU8 b) (g := groupOrderBytes)
          (i := (sint.Z n).toNat) (x := UInt8.ofBitVec x) (y := UInt8.ofBitVec y)
          (by rw [length_toU8, H32, groupOrderBytes_length])
          (fun j hj => by rw [Hg', List.getElem?_map, List.getElem?_map, Heq j hj])
          (by rw [List.getElem?_map, Hx]; rfl)
          (by rw [Hg', List.getElem?_map, Hy]; rfl)
          (fun h => Hif (congrArg UInt8.toBitVec h))
        have Hval : scalarBelowOrder (toU8 b) = decide (uint.Z x < uint.Z y) := by
          have Hiff : natOfBytes (toU8 b) < groupOrder ↔ uint.Z x < uint.Z y := by
            rw [← natOfBytes_groupOrderBytes, Hcmp, UInt8.lt_iff_toNat_lt]
            show x.toNat < y.toNat ↔ _
            constructor <;> intro h <;> word
          simp [scalarBelowOrder, H32, Hiff]
        rw [Hval]
        iapply HΦ $$ Hs
    · -- Every byte agrees: `b` is `n` itself, not below it.
      have Hb : b = ofU8 groupOrderBytes := by
        apply List.ext_getElem?
        intro j
        by_cases hj : j < 32
        · exact Heq j (by word)
        · rw [List.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by simp [groupOrderBytes_length]; omega)]
      rw [Hb, toU8_ofU8, show scalarBelowOrder groupOrderBytes = false by
        simp [scalarBelowOrder, natOfBytes_groupOrderBytes]]
      iapply HΦ $$ Hs
  · have Hne : (toU8 b).length ≠ 32 := by
      rw [length_toU8, Hlen.1]; intro h; apply Hif; word
    rw [show scalarBelowOrder (toU8 b) = false by
      unfold scalarBelowOrder; rw [show ((toU8 b).length == 32) = false by simpa using Hne]]
    iapply HΦ $$ Hs

end
end TxscriptCrypto
end Perennial
