import Txscript.Sighash.LegacySighash

/-!
  # `shallowCopyTx`: the legacy sighash's private copy of the transaction

  `shallowCopyTx(tx)` (`sighash.go`) builds a `MsgTx` with the same version
  and lock time and two fresh pointer slices, one per input and output, that
  point into two fresh contiguous backing slices: `txIns[i] = *tx.TxIn[i]`,
  `txCopy.TxIn[i] = &txIns[i]`, and likewise for the outputs. The legacy
  signature hash then mutates the copy through those pointers, so the copy is
  owned in full while the original stays read-only.

  `copyRepr c body` states what the copy is: the pointer slices hold the
  addresses of the backing elements (`inRefs`, `outRefs`), and each backing
  struct carries the facts of the corresponding Lean input or output that the
  witness-free serialization reads (`txInFacts`, `txOutFacts`). The facts are
  persistent, so a later store to a field of one element only replaces that
  element's fact (`bigSepL_zip_set`).

  Checked claims:
  * `ownSlice_elems`: a slice points-to is its elements' points-tos.
  * `bigSepL_zip_set`, `bigSepL_zip_snoc`: a persistent relation over a zipped
    pair of lists survives setting a position and extending the first list.
  * `wpShallowCopyTx`: on a represented transaction, `shallowCopyTx` returns a
    `copyRepr` copy of its body.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash
noncomputable section

open TxscriptCrypto _root_.BtcVerified _root_.BtcVerified.Serialize

section
variable [GooseExts] [GoSemanticsFunctions]

/-- The addresses of the first `n` `TxIn` elements of the backing slice `b`. -/
def inRefs (b : GoSlice) (n : Nat) : List Loc :=
  (List.range n).map fun (j : Nat) => sliceIndexRef wire.v2.TxIn (j : Int) b

/-- The addresses of the first `n` `TxOut` elements of the backing slice `b`. -/
def outRefs (b : GoSlice) (n : Nat) : List Loc :=
  (List.range n).map fun (j : Nat) => sliceIndexRef wire.v2.TxOut (j : Int) b

/-- `inRefs b n` has `n` addresses. -/
@[simp] theorem inRefs_length (b : GoSlice) (n : Nat) : (inRefs b n).length = n := by
  simp [inRefs]

/-- `outRefs b n` has `n` addresses. -/
@[simp] theorem outRefs_length (b : GoSlice) (n : Nat) : (outRefs b n).length = n := by
  simp [outRefs]

/-- One more address. -/
theorem inRefs_succ (b : GoSlice) (n : Nat) :
    inRefs b (n + 1) = inRefs b n ++ [sliceIndexRef wire.v2.TxIn (n : Int) b] := by
  simp [inRefs, List.range_succ]

/-- One more address. -/
theorem outRefs_succ (b : GoSlice) (n : Nat) :
    outRefs b (n + 1) = outRefs b n ++ [sliceIndexRef wire.v2.TxOut (n : Int) b] := by
  simp [outRefs, List.range_succ]

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- A slice points-to is the points-tos of its elements, each at its index. -/
theorem ownSlice_elems {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (s : GoSlice)
    (dq : DFrac) (vs : List V) :
    (s ↦*{dq} vs : IProp GF) ⊢
      [∗list] i ↦ v ∈ vs, typedPointsto (sliceIndexRef V (i : Int) s) v dq := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H | ⟨Harr, -⟩)
  · rw [H.2]
    iapply BigSepL.bigSepL_nil.2
    iempintro
  · icases typedPointsto_split _ _ _ $$ Harr with Harr
    simp only [TypedPointsto.typedPointstoDef]
    icases Harr with ⟨-, Harr⟩
    simp only [sliceIndexRef]
    iexact Harr

/-- A persistent relation over a zipped pair of lists survives setting one
position of each list to a pair it holds for. -/
theorem bigSepL_zip_set {A B : Type} (P : A → B → IProp GF) [∀ a b, Persistent (P a b)]
    (xs : List A) (ys : List B) (n : Nat) (a : A) (b : B) :
    ([∗list] x ∈ xs.zip ys, P x.1 x.2) ⊢ P a b -∗
      [∗list] x ∈ (xs.set n a).zip (ys.set n b), P x.1 x.2 := by
  iintro #H #Hab
  ihave #H' := BigSepL.bigSepL_forall_intro $$ H
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hx
  obtain ⟨y, z⟩ := x
  obtain ⟨hy, hz⟩ := List.getElem?_zip_eq_some.mp hx
  simp only at hy hz ⊢
  rw [List.getElem?_set] at hy hz
  by_cases hk : n = k
  · subst hk
    have ha : n < xs.length := by by_contra h; simp [h] at hy
    have hb : n < ys.length := by by_contra h; simp [h] at hz
    simp only [ite_true, ha, hb, Option.some.injEq] at hy hz
    subst hy hz
    iexact Hab
  · simp only [hk, ite_false] at hy hz
    iapply H' $$ %k %(y, z)
    ipureintro
    exact List.getElem?_zip_eq_some.mpr ⟨hy, hz⟩

/-- A persistent relation over a zipped pair of lists extends to one more
element of the first list, paired with the element of the second at that
position. -/
theorem bigSepL_zip_snoc {A B : Type} (P : A → B → IProp GF) [∀ a b, Persistent (P a b)]
    (xs : List A) (ys : List B) (a : A) (b : B) (hb : ys[xs.length]? = some b) :
    ([∗list] x ∈ xs.zip ys, P x.1 x.2) ⊢ P a b -∗
      [∗list] x ∈ (xs ++ [a]).zip ys, P x.1 x.2 := by
  iintro #H #Hab
  ihave #H' := BigSepL.bigSepL_forall_intro $$ H
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hx
  obtain ⟨y, z⟩ := x
  obtain ⟨hy, hz⟩ := List.getElem?_zip_eq_some.mp hx
  simp only at hy hz ⊢
  rw [List.getElem?_append] at hy
  by_cases hk : k < xs.length
  · simp only [hk, ite_true] at hy
    iapply H' $$ %k %(y, z)
    ipureintro
    exact List.getElem?_zip_eq_some.mpr ⟨hy, hz⟩
  · simp only [hk, ite_false] at hy
    have hk' : k = xs.length := by
      rcases Nat.lt_or_ge (k - xs.length) 1 with h | h
      · omega
      · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; exact h)] at hy
        cases hy
    subst hk'
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hy
    rw [hb, Option.some.injEq] at hz
    subst hy hz
    iexact Hab

variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]

/-- Setting the first position past a prefix, inside a run of fillers, extends
the prefix by one element. -/
theorem set_append_replicate {α : Type} (l : List α) (k m : Nat) (z x : α) (hk : l.length = k)
    (h : 0 < m) :
    (l ++ List.replicate m z).set k x = l ++ [x] ++ List.replicate (m - 1) z := by
  subst hk
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [List.replicate_succ, List.set_append_right]

/-- The facts about a Go `TxIn` value that the witness-free serialization
reads, for the Lean input `inp`: `SignatureScript` holds the `scriptSig` bytes
read-only, and outpoint and sequence are the Lean words. Persistent. -/
def txInFacts (w : wire.v2.TxIn) (inp : _root_.BtcVerified.TxIn) : IProp GF :=
  iprop(w.SignatureScript' ↦*□ ofU8 inp.scriptSig.code.val ∗
    ⌜OutPointRel w.PreviousOutPoint' inp.prevout ∧ w.Sequence' = inp.sequence.toBitVec⌝)

instance txInFacts_persistent (w : wire.v2.TxIn) (inp : _root_.BtcVerified.TxIn) :
    Persistent (txInFacts (GF := GF) w inp) := by
  unfold txInFacts; infer_instance

/-- The facts about a Go `TxOut` value that the serialization reads, for the
Lean output `o`: `PkScript` holds the script bytes read-only and `Value` has
the amount's bit pattern. Persistent. -/
def txOutFacts (w : wire.v2.TxOut) (o : _root_.BtcVerified.TxOut) : IProp GF :=
  iprop(w.PkScript' ↦*□ ofU8 o.scriptPubKey.code.val ∗ ⌜w.Value' = o.value.toBitVec⌝)

instance txOutFacts_persistent (w : wire.v2.TxOut) (o : _root_.BtcVerified.TxOut) :
    Persistent (txOutFacts (GF := GF) w o) := by
  unfold txOutFacts; infer_instance

/-- The `MsgTx` value `c` is a fresh copy of the Lean body `body` as
`shallowCopyTx` returns it: its `TxIn` and `TxOut` slices are owned and hold
the addresses of the elements of two owned backing slices, whose `TxIn` and
`TxOut` values carry the facts of the body's inputs and outputs, and version
and lock time are the body's words. -/
def copyRepr (c : wire.v2.MsgTx) (body : _root_.BtcVerified.TxBody) : IProp GF :=
  iprop(∃ (bIn bOut : GoSlice) (ws : List wire.v2.TxIn) (os : List wire.v2.TxOut),
    c.TxIn' ↦* inRefs bIn ws.length ∗ c.TxOut' ↦* outRefs bOut os.length ∗
    bIn ↦* ws ∗ bOut ↦* os ∗
    ⌜c.Version' = body.version.toBitVec ∧ c.LockTime' = body.lockTime.toBitVec ∧
      ws.length = body.inputs.val.length ∧ os.length = body.outputs.val.length⌝ ∗
    ([∗list] x ∈ ws.zip body.inputs.val, txInFacts x.1 x.2) ∗
    [∗list] x ∈ os.zip body.outputs.val, txOutFacts x.1 x.2)

/-- `shallowCopyTx(tx)` on a represented transaction returns a fresh copy of
its body (`copyRepr`): new pointer slices into new contiguous backing slices
holding the input and output structs. -/
theorem wpShallowCopyTx
    [FuncUnfold txscript.v2.shallowCopyTx [] txscript.v2.shallowCopyTx.impl]
    (m : Loc) (tx : Tx) :
    {{ (ownMsgTx m tx : IProp GF) }}
      (App (Val #(functions txscript.v2.shallowCopyTx [])) (Val #m))
    {{ (c : wire.v2.MsgTx), RET #c; copyRepr c tx.body }} := by
  wp_start as #Htx
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %HwfI := ownSlice_wf $$ Hins
  ihave %HwfO := ownSlice_wf $$ Houts
  ihave %HlenI := ownSlice_len $$ Hins
  ihave %HlenO := ownSlice_len $$ Houts
  wp_auto
  wp_apply (wp_slice_make2 (V := Loc) v.TxIn'.len) as %sIn ⟨HsIn, -⟩
  · ipureintro; exact HwfI.1
  try wp_auto
  wp_apply (wp_slice_make2 (V := Loc) v.TxOut'.len) as %sOut ⟨HsOut, -⟩
  · ipureintro; exact HwfO.1
  try wp_auto
  wp_apply (wp_slice_make2 (V := wire.v2.TxIn) v.TxIn'.len) as %bIn ⟨HbIn, -⟩
  · ipureintro; exact HwfI.1
  try wp_auto
  rename_i key_ptr
  ihave %HlbIn0 := ownSlice_len $$ HbIn
  ihave %HlsIn0 := ownSlice_len $$ HsIn
  have hbIn : sint.Z bIn.len = sint.Z v.TxIn'.len := by
    simp only [List.length_replicate] at HlbIn0; word
  have hsIn : sint.Z sIn.len = sint.Z v.TxIn'.len := by
    simp only [List.length_replicate] at HlsIn0; word
  irename i => Hctr
  irename i => Hkey
  ihave HI : iprop(∃ (n k : w64) (cur : Loc) (ws : List wire.v2.TxIn),
      "Hctr" ∷ i_ptr ↦ n ∗ "Hkey" ∷ key_ptr ↦ k ∗ "oldTxIn" ∷ oldTxIn_ptr ↦ cur ∗
      "HsIn" ∷ sIn ↦* (inRefs bIn ws.length ++
        List.replicate (sint.nat v.TxIn'.len - ws.length) (zero_val Loc)) ∗
      "HbIn" ∷ bIn ↦* (ws ++
        List.replicate (sint.nat v.TxIn'.len - ws.length) (zero_val wire.v2.TxIn)) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.TxIn'.len ∧ ws.length = (sint.Z n).toNat⌝ ∗
      "#Hws" ∷ [∗list] x ∈ ws.zip tx.body.inputs.val, txInFacts (GF := GF) x.1 x.2)
    $$ [Hctr Hkey oldTxIn HsIn HbIn]
  · iexists W64 0, zero_val w64, zero_val Loc, []
    iframe
    simp only [List.length_nil]
    iframe
    isplitl []
    · ipureintro; exact ⟨by decide, HwfI.1, rfl⟩
    · simp only [List.zip_nil_left]
      iapply BigSepL.bigSepL_nil.2
      iempintro
  wp_for HI
  by_cases live : sint.Z n < sint.Z v.TxIn'.len
  · rw [decide_eq_true live]
    simp only [ite_true]
    wp_auto
    have hk : (sint.Z n).toNat < ins.length := by word
    obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z n).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    have hk' : (sint.Z n).toNat < tx.body.inputs.val.length := by omega
    obtain ⟨inp, hinp⟩ : ∃ inp, tx.body.inputs.val[(sint.Z n).toNat]? = some inp :=
      ⟨_, List.getElem?_eq_getElem hk'⟩
    obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[(sint.Z n).toNat]? = some w :=
      ⟨_, List.getElem?_eq_getElem (by rw [Tx.length_witnesses]; exact hk')⟩
    ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
      (i := (sint.Z n).toNat) (x := (p, inp, w))
      (by simp [List.getElem?_zip_eq_some, hp, hinp, hw]) $$ Hinputs
    unfold ownTxIn
    icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index v.TxIn' (sint.Z n) ins DFrac.discard p Hn.1 $$ [] as -
    · iframe Hins; ipureintro; exact hp
    try wp_auto
    have hN : (sint.Z n).toNat ≤ sint.nat v.TxIn'.len := by
      have : sint.nat v.TxIn'.len = (sint.Z v.TxIn'.len).toNat := rfl
      omega
    have hb : sint.Z n < sint.Z bIn.len := by omega
    have hs : sint.Z n < sint.Z sIn.len := by omega
    rw [ite_eq_left ⟨Hn.1, hb⟩]
    wp_apply (wp_store_slice_index bIn (sint.Z n) _ vi) $$ [HbIn] as HbIn
    · iframe HbIn; ipureintro
      refine ⟨Hn.1, ?_⟩
      simp only [List.length_append, List.length_replicate]
      omega
    try wp_auto
    rw [ite_eq_left ⟨Hn.1, hb⟩]
    try wp_auto
    rw [ite_eq_left ⟨Hn.1, hs⟩]
    wp_apply (wp_store_slice_index sIn (sint.Z n) _ (sliceIndexRef wire.v2.TxIn (sint.Z n) bIn))
      $$ [HsIn] as HsIn
    · iframe HsIn; ipureintro
      refine ⟨Hn.1, ?_⟩
      simp only [List.length_append, List.length_replicate, inRefs_length]
      omega
    wp_for_post
    iframe
    have hpos : 0 < sint.nat v.TxIn'.len - ws.length := by omega
    rw [set_append_replicate _ _ _ _ _ Hn.2.2 hpos,
      set_append_replicate _ _ _ _ _ ((inRefs_length _ _).trans Hn.2.2) hpos]
    have hsl : sliceIndexRef wire.v2.TxIn (sint.Z n) bIn =
        sliceIndexRef wire.v2.TxIn ((ws.length : Nat) : Int) bIn := by
      rw [Hn.2.2, Int.toNat_of_nonneg Hn.1]
    rw [hsl, ← inRefs_succ]
    iexists n + W64 1, n, p, ws ++ [vi]
    simp only [List.length_append, List.length_singleton, Nat.sub_add_eq]
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    isplitl []
    · ipureintro
      refine ⟨by omega, by omega, by omega⟩
    · iapply bigSepL_zip_snoc _ _ _ _ inp (by rw [Hn.2.2]; exact hinp) $$ Hws
      unfold txInFacts
      iframe Hsig
      ipureintro
      exact Hvi
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    have hwsl : ws.length = sint.nat v.TxIn'.len := by
      have : sint.nat v.TxIn'.len = (sint.Z v.TxIn'.len).toNat := rfl
      omega
    rw [show sint.nat v.TxIn'.len - ws.length = 0 by omega]
    simp only [List.replicate_zero, List.append_nil]
    wp_apply (wp_slice_make2 (V := wire.v2.TxOut) v.TxOut'.len) as %bOut ⟨HbOut, -⟩
    · ipureintro; exact HwfO.1
    try wp_auto
    rename_i keyO_ptr
    irename i => HctrO
    irename i => HkeyO
    ihave %HlbOut0 := ownSlice_len $$ HbOut
    ihave %HlsOut0 := ownSlice_len $$ HsOut
    have hbOut : sint.Z bOut.len = sint.Z v.TxOut'.len := by
      simp only [List.length_replicate] at HlbOut0; word
    have hsOut : sint.Z sOut.len = sint.Z v.TxOut'.len := by
      simp only [List.length_replicate] at HlsOut0; word
    ihave HO : iprop(∃ (n k : w64) (cur : Loc) (os : List wire.v2.TxOut),
        "HctrO" ∷ i_ptr ↦ n ∗ "HkeyO" ∷ keyO_ptr ↦ k ∗ "oldTxOut" ∷ oldTxOut_ptr ↦ cur ∗
        "HsOut" ∷ sOut ↦* (outRefs bOut os.length ++
          List.replicate (sint.nat v.TxOut'.len - os.length) (zero_val Loc)) ∗
        "HbOut" ∷ bOut ↦* (os ++
          List.replicate (sint.nat v.TxOut'.len - os.length) (zero_val wire.v2.TxOut)) ∗
        "%HnO" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.TxOut'.len ∧ os.length = (sint.Z n).toNat⌝ ∗
        "#Hos" ∷ [∗list] x ∈ os.zip tx.body.outputs.val, txOutFacts (GF := GF) x.1 x.2)
      $$ [HctrO HkeyO oldTxOut HsOut HbOut]
    · iexists W64 0, zero_val w64, zero_val Loc, []
      iframe
      simp only [List.length_nil]
      iframe
      isplitl []
      · ipureintro; exact ⟨by decide, HwfO.1, rfl⟩
      · simp only [List.zip_nil_left]
        iapply BigSepL.bigSepL_nil.2
        iempintro
    wp_for HO
    by_cases liveO : sint.Z n < sint.Z v.TxOut'.len
    · rw [decide_eq_true liveO]
      simp only [ite_true]
      wp_auto
      have hk : (sint.Z n).toNat < outs.length := by word
      obtain ⟨p, hp⟩ : ∃ p, outs[(sint.Z n).toNat]? = some p :=
        ⟨_, List.getElem?_eq_getElem hk⟩
      have hk' : (sint.Z n).toNat < tx.body.outputs.val.length := by omega
      obtain ⟨o, ho⟩ : ∃ o, tx.body.outputs.val[(sint.Z n).toNat]? = some o :=
        ⟨_, List.getElem?_eq_getElem hk'⟩
      ihave Ho := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxOut (GF := GF) x.1 x.2))
        (i := (sint.Z n).toNat) (x := (p, o))
        (by simp [List.getElem?_zip_eq_some, hp, ho]) $$ Houtputs
      unfold ownTxOut txOutAt
      icases Ho with ⟨%vo, #Hp, #Hpk, %Hvo⟩
      rw [ite_eq_left ⟨HnO.1, liveO⟩]
      wp_apply wp_load_slice_index v.TxOut' (sint.Z n) outs DFrac.discard p HnO.1 $$ [] as -
      · iframe Houts; ipureintro; exact hp
      try wp_auto
      have hN : (sint.Z n).toNat ≤ sint.nat v.TxOut'.len := by
        have : sint.nat v.TxOut'.len = (sint.Z v.TxOut'.len).toNat := rfl
        omega
      have hb : sint.Z n < sint.Z bOut.len := by omega
      have hs : sint.Z n < sint.Z sOut.len := by omega
      rw [ite_eq_left ⟨HnO.1, hb⟩]
      wp_apply (wp_store_slice_index bOut (sint.Z n) _ vo) $$ [HbOut] as HbOut
      · iframe HbOut; ipureintro
        refine ⟨HnO.1, ?_⟩
        simp only [List.length_append, List.length_replicate]
        omega
      try wp_auto
      rw [ite_eq_left ⟨HnO.1, hb⟩]
      try wp_auto
      rw [ite_eq_left ⟨HnO.1, hs⟩]
      wp_apply (wp_store_slice_index sOut (sint.Z n) _
        (sliceIndexRef wire.v2.TxOut (sint.Z n) bOut)) $$ [HsOut] as HsOut
      · iframe HsOut; ipureintro
        refine ⟨HnO.1, ?_⟩
        simp only [List.length_append, List.length_replicate, outRefs_length]
        omega
      wp_for_post
      iframe
      have hpos : 0 < sint.nat v.TxOut'.len - os.length := by omega
      rw [set_append_replicate _ _ _ _ _ HnO.2.2 hpos,
        set_append_replicate _ _ _ _ _ ((outRefs_length _ _).trans HnO.2.2) hpos]
      have hsl : sliceIndexRef wire.v2.TxOut (sint.Z n) bOut =
          sliceIndexRef wire.v2.TxOut ((os.length : Nat) : Int) bOut := by
        rw [HnO.2.2, Int.toNat_of_nonneg HnO.1]
      rw [hsl, ← outRefs_succ]
      iexists n + W64 1, n, p, os ++ [vo]
      simp only [List.length_append, List.length_singleton, Nat.sub_add_eq]
      iframe
      have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
      isplitl []
      · ipureintro
        refine ⟨by omega, by omega, by omega⟩
      · iapply bigSepL_zip_snoc _ _ _ _ o (by rw [HnO.2.2]; exact ho) $$ Hos
        unfold txOutFacts
        iframe Hpk
        ipureintro
        exact Hvo
    · rw [decide_eq_false liveO]
      simp only [Bool.false_eq_true, ite_false]
      wp_auto
      have hosl : os.length = sint.nat v.TxOut'.len := by
        have : sint.nat v.TxOut'.len = (sint.Z v.TxOut'.len).toNat := rfl
        omega
      rw [show sint.nat v.TxOut'.len - os.length = 0 by omega]
      simp only [List.replicate_zero, List.append_nil]
      iapply HΦ
      unfold copyRepr
      iexists bIn, bOut, ws, os
      iframe
      isplitl []
      · ipureintro
        exact ⟨Hrel.1, Hrel.2.1, by omega, by omega⟩
      iframe Hws Hos

end
end
end TxscriptSighash
end Perennial
