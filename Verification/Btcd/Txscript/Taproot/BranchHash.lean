import Txscript.Taproot.Order

/-!
  # `tapBranchHash` computes the BIP341 branch hash

  `tapBranchHash(l, r)` swaps the two children when `bytes.Compare(l, r) > 0`,
  concatenates them into `make([]byte, 0, len(l)+len(r))` with two `append`s,
  and returns `scriptcrypto.TaggedHash(chainhash.TagTapBranch, msg)`. The
  Lean `Taproot.tapBranchHash` takes the children in `bytesLe` order;
  `compareResult_pos_iff` says the two tests agree.

  Snapshot bodies unfolded: `tapBranchHash`; through its triple
  `scriptcrypto.TaggedHash` (`wpTaggedHash`).

  Checked claims:
  * `wpTapBranchHash`: with the package variable `chainhash.TagTapBranch`
    holding the bytes of `"TapBranch"`, and the two lengths summing below
    `2 ^ 63`, the result is the Lean `Taproot.tapBranchHash` of the two
    children.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptTaproot

open TxscriptCrypto _root_.BtcVerified _root_.BtcVerified.Secp256k1
open _root_.BtcVerified.Btcd.ScriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [chainhash.v2.Hash.TypeAssumptions]

/-- Given read access to two child slices whose lengths sum below `2 ^ 63`
and the initialized package variable `chainhash.TagTapBranch` holding the
bytes of `"TapBranch"`, the translated `tapBranchHash` returns BIP341's
`tapBranchHash` of the two children's bytes as a `chainhash.Hash` value, and
gives both slices back. -/
theorem wpTapBranchHash
    [FuncUnfold txscript.v2.tapBranchHash [] txscript.v2.tapBranchHash.impl]
    [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
    (C : ScriptCryptoContracts GF) (T : TaprootVerifyContracts GF)
    (sl sr stag : GoSlice) (l r : List w8) (dql dqr : DFrac)
    (small : l.length + r.length < 2 ^ 63) :
    {{ (sl ↦*{dql} l ∗ sr ↦*{dqr} r ∗ globalAddr chainhash.v2.TagTapBranch ↦□ stag ∗
        stag ↦*□ ofU8 tapBranchTag : IProp GF) }}
      (App (App (Val #(functions txscript.v2.tapBranchHash [])) (Val #sl)) (Val #sr))
    {{ RET #(array.mk 32 (ofU8 (Script.Taproot.tapBranchHash (toU8 l) (toU8 r))) :
          chainhash.v2.Hash);
        sl ↦*{dql} l ∗ sr ↦*{dqr} r }} := by
  wp_start as ⟨Hl, Hr, #Hglobal, #Htag⟩
  ihave %Hll := ownSlice_len $$ Hl
  ihave %Hlr := ownSlice_len $$ Hr
  ihave %Hwl := ownSlice_wf $$ Hl
  ihave %Hwr := ownSlice_wf $$ Hr
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, Hwl.1, Hwl.2⟩),
    ← slice_slice_trivial]
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, Hwr.1, Hwr.2⟩),
    ← slice_slice_trivial]
  wp_apply (T.bytesCompare sl sr dql dqr l r) $$ [Hl Hr] as ⟨Hl, Hr⟩
  · iframe
  have hcmp := compareResult_pos_iff l r
  unfold Script.Taproot.tapBranchHash
  cases hb : Script.Taproot.bytesLe (toU8 l) (toU8 r)
  · rw [decide_eq_true (hcmp.2 hb)]
    wp_auto
    wp_apply (wp_slice_make3 (V := w8) (W64 0) (sr.len + sl.len) (by word))
      as %sm ⟨Hsm, Hcap, -⟩
    wp_apply (wp_slice_append (V := w8) (t := go.byte) sm _ sr r dqr)
      $$ [Hsm Hcap Hr] as %sm1 ⟨Hsm1, Hcap1, Hr⟩
    · iframe
    wp_auto
    wp_apply (wp_slice_append (V := w8) (t := go.byte) sm1 _ sl l dql)
      $$ [Hsm1 Hcap1 Hl] as %sm2 ⟨Hsm2, Hcap2, Hl⟩
    · iframe
    wp_auto
    wp_apply (wpTaggedHash C stag sm2 _ _ DFrac.discard (DFrac.own 1)) $$ [Htag Hsm2]
      as ⟨-, -⟩
    · iframe; iexact Htag
    rw [List.replicate_zero, List.nil_append, toU8_ofU8, toU8_append,
      ← tapBranchHash_eq_taggedHashBytes]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    iapply HΦ
    iframe
  · rw [decide_eq_false (fun h => by rw [hcmp.1 h] at hb; cases hb)]
    wp_auto
    wp_apply (wp_slice_make3 (V := w8) (W64 0) (sl.len + sr.len) (by word))
      as %sm ⟨Hsm, Hcap, -⟩
    wp_apply (wp_slice_append (V := w8) (t := go.byte) sm _ sl l dql)
      $$ [Hsm Hcap Hl] as %sm1 ⟨Hsm1, Hcap1, Hl⟩
    · iframe
    wp_auto
    wp_apply (wp_slice_append (V := w8) (t := go.byte) sm1 _ sr r dqr)
      $$ [Hsm1 Hcap1 Hr] as %sm2 ⟨Hsm2, Hcap2, Hr⟩
    · iframe
    wp_auto
    wp_apply (wpTaggedHash C stag sm2 _ _ DFrac.discard (DFrac.own 1)) $$ [Htag Hsm2]
      as ⟨-, -⟩
    · iframe; iexact Htag
    rw [List.replicate_zero, List.nil_append, toU8_ofU8, toU8_append,
      ← tapBranchHash_eq_taggedHashBytes]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    iapply HΦ
    iframe

end
end TxscriptTaproot
end Perennial
