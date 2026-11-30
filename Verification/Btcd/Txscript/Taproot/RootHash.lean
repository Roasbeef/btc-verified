import Txscript.Taproot.LeafHash
import Txscript.Taproot.BranchHash
import Txscript.Crypto.LaxDer

/-!
  # `tapscriptRootHash` walks the inclusion proof

  `tapscriptRootHash(leafVersion, inclusionProof, revealedScript)` starts from
  `tapLeafHash(leafVersion, revealedScript)` and, for each of the
  `len(inclusionProof) / 32` nodes `inclusionProof[32i : 32i+32]` in order,
  replaces the accumulator by `tapBranchHash(accumulator[:], node)`; it
  returns `accumulator[:]`, a slice of the local array.

  `proofNodes p` is the list of those 32-byte nodes of a byte string; the
  result is the Lean `merkleRootOfPath` of the leaf hash along them. The loop
  invariant is that the accumulator holds the root along the first `i` nodes;
  the measure is the node count minus the counter.

  Snapshot bodies unfolded: `tapscriptRootHash`; through their triples
  `tapLeafHash` (`wpTapLeafHash`) and `tapBranchHash` (`wpTapBranchHash`).

  Checked claims:
  * `merkleRootOfPath_take_succ`: one more node is one more branch hash.
  * `wpTapscriptRootHash`: with the two tag variables initialized, the
    result is a fresh slice holding `merkleRootOfPath` of the script's leaf
    hash along `proofNodes` of the proof bytes.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptTaproot

open TxscriptCrypto TxscriptSighash _root_.BtcVerified _root_.BtcVerified.Secp256k1
open _root_.BtcVerified.Btcd.ScriptCrypto

/-- The 32-byte nodes `p[32i : 32i+32]`, for `i < len(p) / 32`, of a byte
string, in order. -/
def proofNodes (p : List UInt8) : List (List UInt8) :=
  (List.range (p.length / 32)).map fun j => (p.drop (32 * j)).take 32

/-- The `j`-th node of a byte string, for `j` below its node count, is its
32 bytes from offset `32j`. -/
theorem proofNodes_getElem? (p : List UInt8) (j : Nat) (h : j < p.length / 32) :
    (proofNodes p)[j]? = some ((p.drop (32 * j)).take 32) := by
  simp [proofNodes, List.getElem?_map, List.getElem?_range h]

/-- The root along the first `n + 1` nodes of a path is the branch hash of the
root along the first `n` and the `n`-th node. -/
theorem merkleRootOfPath_take_succ (leaf : List UInt8) (path : List (List UInt8)) (n : Nat)
    (node : List UInt8) (h : path[n]? = some node) :
    Script.Taproot.merkleRootOfPath leaf (path.take (n + 1)) =
      Script.Taproot.tapBranchHash (Script.Taproot.merkleRootOfPath leaf (path.take n)) node := by
  unfold Script.Taproot.merkleRootOfPath
  rw [List.take_add_one, h, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [TypedPointsto (GF := GF) txscript.v2.TapscriptLeafVersion]
variable [IntoValTypedUnderlying (GF := GF) txscript.v2.TapscriptLeafVersion
  txscript.v2.TapscriptLeafVersion.underlying]

/-- Given read access to the inclusion-proof and script slices and the
initialized tag variables `chainhash.TagTapLeaf` and `TagTapBranch`, the
translated `tapscriptRootHash` returns a fresh slice holding the merkle root
reached from the script's leaf hash (under the leaf version's byte) along the
proof's 32-byte nodes, and gives both slices back. -/
theorem wpTapscriptRootHash
    [FuncUnfold txscript.v2.tapscriptRootHash [] txscript.v2.tapscriptRootHash.impl]
    [FuncUnfold txscript.v2.tapLeafHash [] txscript.v2.tapLeafHash.impl]
    [FuncUnfold txscript.v2.tapBranchHash [] txscript.v2.tapBranchHash.impl]
    [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
    [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (T : TaprootVerifyContracts GF)
    (lv : txscript.v2.TapscriptLeafVersion) (sp ss stagL stagB : GoSlice)
    (proof script : List w8) (dqp dqs : DFrac) :
    {{ (sp ↦*{dqp} proof ∗ ss ↦*{dqs} script ∗
        globalAddr chainhash.v2.TagTapLeaf ↦□ stagL ∗ stagL ↦*□ ofU8 tapLeafTag ∗
        globalAddr chainhash.v2.TagTapBranch ↦□ stagB ∗ stagB ↦*□ ofU8 tapBranchTag :
        IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.tapscriptRootHash [])) (Val #lv)) (Val #sp))
        (Val #ss))
    {{ (r : GoSlice), RET #r;
        r ↦* ofU8 (Script.Taproot.merkleRootOfPath
          (Script.Taproot.tapLeafHash (UInt8.ofBitVec (T.leafByte lv)) (toU8 script))
          (proofNodes (toU8 proof))) ∗
        sp ↦*{dqp} proof ∗ ss ↦*{dqs} script }} := by
  wp_start as ⟨Hp, Hs, #HgL, #HtagL, #HgB, #HtagB⟩
  ihave %Hlen := ownSlice_len $$ Hp
  ihave %Hwf := ownSlice_wf $$ Hp
  wp_auto
  wp_apply (wpTapLeafHash C K T lv ss stagL script dqs) $$ [Hs] as Hs
  · iframe; isplitr
    · iexact HgL
    · iexact HtagL
  rw [T.nodeSize]
  wp_auto
  have hlenZ : sint.Z sp.len = (proof.length : Int) := by rw [Hlen.1]; word
  have hN : sint.Z (BitVec.sdiv sp.len (W64 32)) = ((proof.length / 32 : Nat) : Int) := by
    word
  let leaf := Script.Taproot.tapLeafHash (UInt8.ofBitVec (T.leafByte lv)) (toU8 script)
  ihave HI : iprop(∃ (n : w64) (acc : List UInt8),
      "nodeOffset" ∷ nodeOffset_ptr ↦ n ∗
      "merkleAccumulator" ∷ merkleAccumulator_ptr ↦ (array.mk 32 (ofU8 acc) : GoArray w8 32) ∗
      "Hp" ∷ sp ↦*{dqp} proof ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ ((proof.length / 32 : Nat) : Int)⌝ ∗
      "%Hacc" ∷ ⌜acc = Script.Taproot.merkleRootOfPath leaf
        ((proofNodes (toU8 proof)).take (sint.Z n).toNat)⌝)
      $$ [nodeOffset merkleAccumulator Hp]
  · iexists _, _
    iframe
    ipureintro
    exact ⟨⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega⟩, rfl⟩
  wp_for HI
  have haccLen : acc.length = 32 := by
    rw [Hacc]
    exact Script.Taproot.merkleRootOfPath_length_of_length _
      (Script.Taproot.tapLeafHash_length _ _)
  by_cases live : sint.Z n < sint.Z (BitVec.sdiv sp.len (W64 32))
  · rw [decide_eq_true live]
    simp only [ite_true]
    wp_auto
    have hn32 : sint.Z (W64 32 * n) = 32 * sint.Z n := by
      rw [hN] at live; word
    have hn32' : sint.Z (W64 32 * n + W64 32) = 32 * sint.Z n + 32 := by
      rw [hN] at live; word
    have hbound : 32 * sint.Z n + 32 ≤ sint.Z sp.len := by
      rw [hN] at live; rw [hlenZ]; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega, by omega⟩)]
    wp_auto
    icases (ownSlice_slice (W64 32 * n) (W64 32 * n + W64 32) sp dqp proof
      ⟨by omega, by omega, by omega⟩).1 $$ Hp with ⟨Hp1, Hp2, Hp3⟩
    rw [slice_arrayIndexRef_zero]
    ihave Hsl := slice_array (GF := GF) merkleAccumulator_ptr 32
      (array.mk 32 (ofU8 acc) : GoArray w8 32) (by simp [haccLen]) $$ merkleAccumulator
    have e1 : sint.nat (W64 32 * n) = 32 * (sint.Z n).toNat := by
      have : (W64 32 * n).toInt = 32 * sint.Z n := hn32
      unfold sint.nat; rw [this]; omega
    have e2 : sint.nat (W64 32 * n + W64 32) = 32 * (sint.Z n).toNat + 32 := by
      have : (W64 32 * n + W64 32).toInt = 32 * sint.Z n + 32 := hn32'
      unfold sint.nat; rw [this]; omega
    have hnodeLen : (subslice (sint.nat (W64 32 * n)) (sint.nat (W64 32 * n + W64 32))
        proof).length = 32 := by
      simp only [subslice, List.length_drop, List.length_take]
      rw [e1, e2]; rw [hN] at live; omega
    wp_apply (wpTapBranchHash C T _ _ stagB (ofU8 acc)
      (subslice (sint.nat (W64 32 * n)) (sint.nat (W64 32 * n + W64 32)) proof) (DFrac.own 1) dqp
      (by rw [hnodeLen, List.length_map, haccLen]; norm_num)) $$ [Hsl Hp2] as ⟨Hsl, Hp2⟩
    · iframe; isplitr
      · iexact HgB
      · iexact HtagB
    ihave Hm := array_of_slice _ _ $$ Hsl
    wp_auto
    wp_for_post
    ihave Hp : (sp ↦*{dqp} proof : IProp GF) $$ [Hp1 Hp2 Hp3]
    · iapply (ownSlice_slice (W64 32 * n) (W64 32 * n + W64 32) sp dqp proof
        ⟨by omega, by omega, by omega⟩).2
      iframe
    iframe
    iexists _, _
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by rw [hN] at live; word
    have hj : (sint.Z n).toNat < (toU8 proof).length / 32 := by
      rw [length_toU8]; rw [hN] at live; omega
    ipureintro
    refine ⟨⟨by omega, by rw [hN] at live; omega⟩, ?_⟩
    rw [advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
      merkleRootOfPath_take_succ _ _ _ _ (proofNodes_getElem? _ _ hj), ← Hacc, toU8_ofU8]
    congr 2
    simp only [subslice, toU8, List.map_drop, List.map_take]
    rw [e1, e2, List.drop_take]
    congr 2
    omega
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    rw [slice_arrayIndexRef_zero]
    ihave Hr := slice_array (GF := GF) merkleAccumulator_ptr 32
      (array.mk 32 (ofU8 acc) : GoArray w8 32) (by simp [haccLen]) $$ merkleAccumulator
    have hnN : (sint.Z n).toNat = (proofNodes (toU8 proof)).length := by
      simp only [proofNodes, List.length_map, List.length_range]
      rw [hN] at live; omega
    rw [Hacc, hnN, List.take_length]
    iapply HΦ
    iframe

end
end TxscriptTaproot
end Perennial
