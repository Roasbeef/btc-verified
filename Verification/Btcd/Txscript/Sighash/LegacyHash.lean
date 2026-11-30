import Txscript.Sighash.ShallowCopy
import Txscript.FindAndDelete.RemoveOpcode

/-!
  # The legacy signature hash

  `calcSignatureHash(script, hashType, tx, idx)` (`sighash.go`), past the
  `SIGHASH_SINGLE`-without-output case (`wpCalcSignatureHashSingleNoOutput`),
  removes `OP_CODESEPARATOR` from the script code (`removeOpcodeRaw`), copies
  the transaction (`shallowCopyTx`), and edits the copy through its pointers:

  * loop A sets the signed input's `SignatureScript` to the processed script
    code and every other input's to `nil`;
  * the switch on the base type empties the outputs (`SIGHASH_NONE`) or cuts
    them to `idx + 1` and blanks the first `idx` (`SIGHASH_SINGLE`), and in
    both cases zeroes every other input's sequence (loop B); every other base
    type leaves the copy alone;
  * under `SIGHASH_ANYONECANPAY` the inputs are cut to `[idx : idx + 1]`;

  then hashes `SerializeNoWitness` of the copy followed by the hash type with
  `chainhash.DoubleHashRaw`.

  The proof keeps the copy's backing slices owned and the facts about their
  elements (`txInFacts`, `txOutFacts`) persistent over a Lean list that each
  loop updates position by position (`prefixMap`). Each branch point is joined
  (`wp_join`) at the Lean state it leaves: after the switch, the inputs are
  `legacyCopyInput` of every input and the outputs `legacyCopyOutputs`; after
  `SIGHASH_ANYONECANPAY`, the copy represents `legacyCopyBody`
  (`msgTxBodyAt`), so `SerializeNoWitnessContract` writes its encoding and
  `legacyPreimage_eq_encode` makes the digest the Lean rule's.

  `removeOpcodeRaw` enters through `RemoveOpcodeRawCodeSepContract`, which
  `removeOpcodeRawCodeSepContract` proves from `wpRemoveOpcodeRaw`
  (`FindAndDelete/RemoveOpcode.lean`): the script slice itself or a fresh
  slice, made read-only here.

  Preconditions, all explicit: the sighash contracts (`SighashContracts`),
  the fork's opcode table and the `LittleEndian.Uint16`/`Uint32` specs (as for
  `wpRemoveOpcodeRaw`), a script code shorter than `2 ^ 31` bytes that
  tokenizes to its end, a non-negative index naming an input, and a
  represented transaction.

  Checked claims:
  * `prefixMap_succ`, `prefixMap_all`, `prefixMap_const_take`: the loop states.
  * `parsesFully_eq_isSome_tokenize`: `parsesFully` is `Token.tokenize`
    succeeding.
  * `inputs_elems`, `outputs_elems`, `bigSepL_zip_take`: a read-only backing
    slice with its facts gives the `txInBodyAt`/`ownTxOut` pointers of
    `msgTxBodyAt`.
  * `wpCalcSignatureHashMain`: outside the `SIGHASH_SINGLE`-without-output
    case, `calcSignatureHash` returns a fresh slice holding the bytes of the
    Lean `Sighash.legacy`, given `RemoveOpcodeRawCodeSepContract`.
  * `removeOpcodeRawCodeSepContract`: the contract holds of the translated
    `removeOpcodeRaw`, with the opcode table as resource.
  * `wpCalcSignatureHash`: for every hash type and an index naming an input,
    `calcSignatureHash` returns a fresh slice holding the bytes of the Lean
    `Sighash.legacy`, and the transaction stays represented.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash
noncomputable section

open TxscriptCrypto _root_.BtcVerified _root_.BtcVerified.Serialize

/-- The list `l` with `f` applied, by position, to its first `n` elements: the
state of a loop that has updated positions `0 … n - 1`. -/
def prefixMap {α : Type} (f : Nat → α → α) (n : Nat) (l : List α) : List α :=
  l.mapIdx fun j x => if j < n then f j x else x

/-- Before the loop nothing is updated. -/
theorem prefixMap_zero {α : Type} (f : Nat → α → α) (l : List α) : prefixMap f 0 l = l := by
  apply List.ext_getElem?
  intro j
  simp [prefixMap, List.getElem?_mapIdx]

/-- `prefixMap` keeps the length. -/
@[simp] theorem prefixMap_length {α : Type} (f : Nat → α → α) (n : Nat) (l : List α) :
    (prefixMap f n l).length = l.length := by
  simp [prefixMap]

/-- Position `j` of `prefixMap f n l`. -/
theorem prefixMap_getElem? {α : Type} (f : Nat → α → α) (n j : Nat) (l : List α) :
    (prefixMap f n l)[j]? = l[j]?.map (fun x => if j < n then f j x else x) := by
  simp [prefixMap, List.getElem?_mapIdx]

/-- One more iteration updates position `n`. -/
theorem prefixMap_succ {α : Type} (f : Nat → α → α) (n : Nat) (l : List α) (x : α)
    (hx : l[n]? = some x) :
    prefixMap f (n + 1) l = (prefixMap f n l).set n (f n x) := by
  apply List.ext_getElem?
  intro j
  rw [prefixMap_getElem?, List.getElem?_set, prefixMap_getElem?]
  have hn : n < l.length := (List.getElem?_eq_some_iff.mp hx).1
  by_cases hj : n = j
  · subst hj
    have := List.getElem_of_getElem? hx
    simp [hn, (List.getElem?_eq_some_iff.mp hx).2]
  · have : (j < n + 1) = (j < n) := by
      apply propext; constructor <;> intro h <;> omega
    simp [hj, this]

/-- After the whole list, every position is updated. -/
theorem prefixMap_all {α : Type} (f : Nat → α → α) (n : Nat) (l : List α) (h : l.length ≤ n) :
    prefixMap f n l = l.mapIdx f := by
  apply List.ext_getElem?
  intro j
  rw [prefixMap_getElem?, List.getElem?_mapIdx]
  by_cases hj : j < l.length
  · simp [show j < n by omega]
  · simp [List.getElem?_eq_none (by omega : l.length ≤ j)]

/-- Replacing the first `k` elements by `b` and keeping `k + 1` elements gives
`k` copies of `b` and the element at `k`. -/
theorem prefixMap_const_take {α : Type} (b : α) (l : List α) (k : Nat) (x : α)
    (hx : l[k]? = some x) :
    (prefixMap (fun _ _ => b) k l).take (k + 1) = List.replicate k b ++ [x] := by
  have hk : k < l.length := (List.getElem?_eq_some_iff.mp hx).1
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, prefixMap_getElem?, List.getElem?_append]
  by_cases hj : j < k
  · have : j < l.length := by omega
    simp [show j < k + 1 by omega, this, hj]
  · by_cases hjk : j = k
    · subst hjk; simp [hx]
    · simp [show ¬ j < k + 1 by omega, hj,
        List.getElem?_eq_none (by simp; omega : [x].length ≤ j - k)]

/-- A script tokenizes to its end (`parsesFully`) exactly when `Token.tokenize`
reads it whole. -/
theorem parsesFully_eq_isSome_tokenize (s : List UInt8) :
    parsesFully s = (Script.Token.tokenize s).isSome := by
  induction hn : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    match s with
    | [] => simp [parsesFully, Script.Token.tokenize]
    | op :: rest =>
      rw [parsesFully, Script.Token.tokenize_cons]
      split
      · rename_i hr; rw [hr]; rfl
      · rename_i t rest' hr
        rw [hr, Option.isSome_map]
        exact ih rest'.length (by rw [← hn]; exact Script.Token.read_progress hr) rest' rfl

section
variable [GooseExts] [GoSemanticsFunctions]

/-- Position `j` of `inRefs b n`: the address of element `j`, below `n`. -/
theorem inRefs_getElem? (b : GoSlice) (n j : Nat) (h : j < n) :
    (inRefs b n)[j]? = some (sliceIndexRef wire.v2.TxIn (j : Int) b) := by
  rw [inRefs, List.getElem?_map, List.getElem?_range h]; rfl

/-- Position `j` of `outRefs b n`: the address of element `j`, below `n`. -/
theorem outRefs_getElem? (b : GoSlice) (n j : Nat) (h : j < n) :
    (outRefs b n)[j]? = some (sliceIndexRef wire.v2.TxOut (j : Int) b) := by
  rw [outRefs, List.getElem?_map, List.getElem?_range h]; rfl

/-- An address in `inRefs b n` is that of an element below `n`. -/
theorem inRefs_getElem?_some (b : GoSlice) (n j : Nat) (p : Loc)
    (h : (inRefs b n)[j]? = some p) : j < n ∧ p = sliceIndexRef wire.v2.TxIn (j : Int) b := by
  rw [inRefs, List.getElem?_map] at h
  by_cases hj : j < n
  · rw [List.getElem?_range hj] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨hj, h.symm⟩
  · rw [List.getElem?_eq_none (by simpa using hj)] at h
    cases h

/-- An address in `outRefs b n` is that of an element below `n`. -/
theorem outRefs_getElem?_some (b : GoSlice) (n j : Nat) (p : Loc)
    (h : (outRefs b n)[j]? = some p) : j < n ∧ p = sliceIndexRef wire.v2.TxOut (j : Int) b := by
  rw [outRefs, List.getElem?_map] at h
  by_cases hj : j < n
  · rw [List.getElem?_range hj] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨hj, h.symm⟩
  · rw [List.getElem?_eq_none (by simpa using hj)] at h
    cases h

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- A persistent relation over a zipped pair of lists holds over their first
`k` elements. -/
theorem bigSepL_zip_take {A B : Type} (P : A → B → IProp GF) [∀ a b, Persistent (P a b)]
    (xs : List A) (ys : List B) (k : Nat) :
    ([∗list] x ∈ xs.zip ys, P x.1 x.2) ⊢ [∗list] x ∈ (xs.take k).zip (ys.take k), P x.1 x.2 := by
  iintro #H
  ihave #H' := BigSepL.bigSepL_forall_intro $$ H
  iapply BigSepL.bigSepL_forall_elim
  iintro %j %x %hx
  obtain ⟨y, z⟩ := x
  obtain ⟨hy, hz⟩ := List.getElem?_zip_eq_some.mp hx
  simp only [List.getElem?_take] at hy hz
  by_cases hj : j < k
  · simp only [hj, ite_true] at hy hz
    iapply H' $$ %j %(y, z)
    ipureintro
    exact List.getElem?_zip_eq_some.mpr ⟨hy, hz⟩
  · simp [hj] at hy

variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]

/-- A read-only backing slice of `TxIn` values carrying the facts of the Lean
inputs `L` gives, at its element addresses, read-only `txInBodyAt` pointers
for `L`. -/
theorem inputs_elems (b : GoSlice) (ws : List wire.v2.TxIn) (L : List TxIn) :
    (b ↦*□ ws : IProp GF) ⊢ ([∗list] x ∈ ws.zip L, txInFacts x.1 x.2) -∗
      [∗list] x ∈ (inRefs b ws.length).zip L, txInBodyAt DFrac.discard x.1 x.2 := by
  iintro #Hb #Hf
  ihave #He := ownSlice_elems $$ Hb
  ihave #Hf' := BigSepL.bigSepL_forall_intro $$ Hf
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hx
  obtain ⟨p, inp⟩ := x
  obtain ⟨hp, hinp⟩ := List.getElem?_zip_eq_some.mp hx
  obtain ⟨hk, rfl⟩ := inRefs_getElem?_some _ _ _ _ hp
  obtain ⟨w, hw⟩ : ∃ w, ws[k]? = some w := ⟨_, List.getElem?_eq_getElem hk⟩
  ihave #Hw := BigSepL.bigSepL_lookup (Φ := fun (i : Nat) (v : wire.v2.TxIn) =>
    typedPointsto (GF := GF) (sliceIndexRef wire.v2.TxIn (i : Int) b) v DFrac.discard) hw $$ He
  ihave #Hfk := Hf' $$ %k %(w, inp)
  ihave #Hfk := Hfk $$ %(List.getElem?_zip_eq_some.mpr ⟨hw, hinp⟩)
  unfold txInBodyAt txInFacts
  icases Hfk with ⟨#Hs, %Hr⟩
  iexists w
  dsimp only at Hr ⊢
  isplitr
  · iexact Hw
  isplitr
  · iexact Hs
  ipureintro
  exact Hr

/-- A read-only backing slice of `TxOut` values carrying the facts of the Lean
outputs `O` gives, at its element addresses, read-only `ownTxOut` pointers for
`O`. -/
theorem outputs_elems (b : GoSlice) (os : List wire.v2.TxOut) (O : List TxOut) :
    (b ↦*□ os : IProp GF) ⊢ ([∗list] x ∈ os.zip O, txOutFacts x.1 x.2) -∗
      [∗list] x ∈ (outRefs b os.length).zip O, ownTxOut x.1 x.2 := by
  iintro #Hb #Hf
  ihave #He := ownSlice_elems $$ Hb
  ihave #Hf' := BigSepL.bigSepL_forall_intro $$ Hf
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hx
  obtain ⟨p, o⟩ := x
  obtain ⟨hp, ho⟩ := List.getElem?_zip_eq_some.mp hx
  obtain ⟨hk, rfl⟩ := outRefs_getElem?_some _ _ _ _ hp
  obtain ⟨w, hw⟩ : ∃ w, os[k]? = some w := ⟨_, List.getElem?_eq_getElem hk⟩
  ihave #Hw := BigSepL.bigSepL_lookup (Φ := fun (i : Nat) (v : wire.v2.TxOut) =>
    typedPointsto (GF := GF) (sliceIndexRef wire.v2.TxOut (i : Int) b) v DFrac.discard) hw $$ He
  ihave #Hfk := Hf' $$ %k %(w, o)
  ihave #Hfk := Hfk $$ %(List.getElem?_zip_eq_some.mpr ⟨hw, ho⟩)
  unfold ownTxOut txOutAt txOutFacts
  icases Hfk with ⟨#Hs, %Hr⟩
  iexists w
  dsimp only at Hr ⊢
  isplitr
  · iexact Hw
  isplitr
  · iexact Hs
  ipureintro
  exact Hr

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]

/-- Outside the `SIGHASH_SINGLE`-without-output case, for an index naming an
input and given `RemoveOpcodeRawCodeSepContract` for the persistent resource
`P`, `calcSignatureHash` on a read-only script code shorter than `2 ^ 31`
bytes that tokenizes to its end, a represented transaction and the
initialized `LittleEndian` variable returns a fresh slice holding the bytes
of the Lean `Sighash.legacy` of the script code. -/
theorem wpCalcSignatureHashMain
    [FuncUnfold txscript.v2.calcSignatureHash [] txscript.v2.calcSignatureHash.impl]
    [FuncUnfold txscript.v2.shallowCopyTx [] txscript.v2.shallowCopyTx.impl]
    (K : SighashContracts GF) (P : IProp GF) [Persistent P]
    (hrm : RemoveOpcodeRawCodeSepContract (GF := GF) P)
    (sub : GoSlice) (code : List w8) (hcode : parsesFully (toU8 code) = true)
    (hlen : code.length < 2 ^ 31)
    (hashType : w32) (m : Loc) (tx : Tx) (idx : w64) (le : encoding.binary.littleEndian)
    (hidx : 0 ≤ sint.Z idx) (hin : (sint.Z idx).toNat < tx.body.inputs.val.length)
    (hout : hashType &&& W32 31 = W32 3 → (sint.Z idx).toNat < tx.body.outputs.val.length) :
    {{ (P ∗ sub ↦*□ code ∗ ownMsgTx m tx ∗ globalAddr encoding.binary.LittleEndian ↦□ le :
        IProp GF) }}
      (App (App (App (App (Val #(functions txscript.v2.calcSignatureHash []))
        (Val #sub)) (Val #hashType)) (Val #m)) (Val #idx))
    {{ (r : GoSlice), RET #r;
        r ↦* ofU8 (Script.Sighash.legacy (toU8 code) tx (sint.Z idx).toNat
          (UInt32.ofBitVec hashType)).bytes }} := by
  wp_start as ⟨#HP, #Hsub, #Htx, #Hle⟩
  ihave #Htx' := Htx
  unfold ownMsgTx
  icases Htx' with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %HlenO := ownSlice_len $$ Houts
  ihave %HlenI := ownSlice_len $$ Hins
  simp only [txscript.v2.sigHashMask, txscript.v2.SigHashSingle]
  wp_auto
  wp_join (Q := fun r => (iprop(⌜r = #false⌝ ∗ idx_ptr ↦ idx ∗ tx_ptr ↦ m) : IProp GF))
    at (if: #(decide (hashType &&& W32 31 = W32 3)) then _ else _) with [idx tx]
    as ⟨%Hc, idx, tx⟩
  · by_cases hs : hashType &&& W32 31 = W32 3
    · rw [decide_eq_true hs]
      wp_auto
      have hlt : ¬ sint.Z v.TxOut'.len ≤ sint.Z idx := by
        have := hout hs; have := Hrel.2.2.2; word
      rw [decide_eq_false hlt]
      iframe
      ipureintro; rfl
    · rw [decide_eq_false hs]
      wp_auto
      iframe
      ipureintro; rfl
  subst Hc
  wp_auto
  wp_apply (hrm sub code hcode hlen) as %r #Hr
  · iframe HP; iexact Hsub
  try wp_auto
  wp_apply (wpShallowCopyTx m tx) as %c Hc
  · unfold ownMsgTx; iexact Htx
  unfold copyRepr
  icases Hc with ⟨%bIn, %bOut, %ws, %os, HsIn, HsOut, HbIn, HbOut, %Hc, #Hws, #Hos⟩
  imod ownSlice_persist $$ HsIn with #HsIn
  imod ownSlice_persist $$ HsOut with #HsOut
  try wp_auto
  ihave %HlenS := ownSlice_len $$ Hsub
  have hsclen : (Script.Sighash.removeCodeSeparators (toU8 code)).length < 2 ^ 64 := by
    have := removeCodeSeparators_length_add _ hcode
    have : sint.nat sub.len < 2 ^ 63 := by word
    simp only [toU8, List.length_map] at *
    omega
  let sc : Script := ⟨⟨Script.Sighash.removeCodeSeparators (toU8 code), hsclen⟩⟩
  let idxN := (sint.Z idx).toNat
  let fA : Nat → TxIn → TxIn := fun j x => legacyCopyInput sc false idxN (x, j)
  rename_i key_ptr
  irename i => Hctr
  irename i => Hkey
  ihave HA : iprop(∃ (n k : w64) (ws' : List wire.v2.TxIn),
      "Hctr" ∷ i_ptr ↦ n ∗ "Hkey" ∷ key_ptr ↦ k ∗ "HbIn" ∷ bIn ↦* ws' ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z c.TxIn'.len ∧ ws'.length = ws.length⌝ ∗
      "#Hws" ∷ [∗list] x ∈ ws'.zip (prefixMap fA (sint.Z n).toNat tx.body.inputs.val),
        txInFacts (GF := GF) x.1 x.2)
    $$ [Hctr Hkey HbIn]
  · iexists W64 0, zero_val w64, ws
    iframe
    ihave %Hwf := ownSlice_wf $$ HsIn
    isplitl []
    · ipureintro; exact ⟨by decide, Hwf.1, rfl⟩
    · rw [show (sint.Z (W64 0)).toNat = 0 from rfl, prefixMap_zero]
      iexact Hws
  wp_for HA
  ihave %HlA := ownSlice_len $$ HsIn
  simp only [inRefs_length] at HlA
  by_cases live : sint.Z n < sint.Z c.TxIn'.len
  · rw [decide_eq_true live]
    simp only [ite_true]
    wp_auto
    have hnw : (sint.Z n).toNat < ws.length := by
      have : sint.nat c.TxIn'.len = (sint.Z c.TxIn'.len).toNat := rfl
      omega
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index c.TxIn' (sint.Z n) (inRefs bIn ws.length) DFrac.discard
      (sliceIndexRef wire.v2.TxIn (((sint.Z n).toNat : Nat) : Int) bIn) Hn.1 $$ [] as -
    · iframe HsIn; ipureintro
      exact inRefs_getElem? _ _ _ hnw
    try wp_auto
    obtain ⟨w, hw⟩ : ∃ w, ws'[(sint.Z n).toNat]? = some w :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨inp, hinp⟩ : ∃ inp, tx.body.inputs.val[(sint.Z n).toNat]? = some inp :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hpm :
        (prefixMap fA (sint.Z n).toNat tx.body.inputs.val)[(sint.Z n).toNat]? = some inp := by
      rw [prefixMap_getElem?, hinp]; simp
    ihave #Hf := BigSepL.bigSepL_lookup (Φ := fun _ x => txInFacts (GF := GF) x.1 x.2)
      (i := (sint.Z n).toNat) (x := (w, inp)) (List.getElem?_zip_eq_some.mpr ⟨hw, hpm⟩) $$ Hws
    have hnz : (((sint.Z n).toNat : Nat) : Int) = sint.Z n := Int.toNat_of_nonneg Hn.1
    have hlk : (inRefs bIn ws.length)[(sint.Z n).toNat]? =
        some (sliceIndexRef wire.v2.TxIn (sint.Z n) bIn) := by
      rw [inRefs_getElem? _ _ _ hnw, hnz]
    icases ownSlice_elem_acc (sint.Z n) w bIn _ ws' Hn.1 hw $$ HbIn with ⟨Hel, Hback⟩
    wp_join (iprop(sigScript_ptr ↦ r ∗ idx_ptr ↦ idx ∗ txCopy_ptr ↦ c ∗ key_ptr ↦ n ∗
        ∃ y : GoSlice, bIn ↦* ws'.set (sint.Z n).toNat { w with SignatureScript' := y } ∗
        y ↦*□ ofU8 (fA (sint.Z n).toNat inp).scriptSig.code.val))
      with [Hel Hback sigScript idx txCopy Hkey]
      as ⟨sigScript, idx, txCopy, Hkey, %y, HbIn, #Hy⟩
    · subst Hif
      try wp_auto
      rw [ite_eq_left ⟨Hn.1, live⟩]
      wp_apply wp_load_slice_index c.TxIn' (sint.Z n) (inRefs bIn ws.length) DFrac.discard
        (sliceIndexRef wire.v2.TxIn (sint.Z n) bIn) Hn.1 $$ [] as -
      · iframe HsIn; ipureintro; exact hlk
      try wp_auto
      ihave HbIn := Hback $$ Hel
      have hsig : (fA (sint.Z n).toNat inp).scriptSig = sc := by
        simp [fA, legacyCopyInput, idxN]
      rw [hsig]
      isplitl []
      · ipureintro; rfl
      iframe
      iexact Hr
    · try wp_auto
      rw [ite_eq_left ⟨Hn.1, live⟩]
      wp_apply wp_load_slice_index c.TxIn' (sint.Z n) (inRefs bIn ws.length) DFrac.discard
        (sliceIndexRef wire.v2.TxIn (sint.Z n) bIn) Hn.1 $$ [] as -
      · iframe HsIn; ipureintro; exact hlk
      try wp_auto
      ihave HbIn := Hback $$ Hel
      have hne : (sint.Z n).toNat ≠ idxN := by
        intro h; apply Hif; simp only [idxN] at h; word
      have hsig : (fA (sint.Z n).toNat inp).scriptSig = Script.Sighash.emptyScript := by
        simp [fA, legacyCopyInput, hne]
      rw [hsig]
      isplitl []
      · ipureintro; rfl
      iframe
      rw [show ofU8 Script.Sighash.emptyScript.code.val = ([] : List w8) from rfl]
      iapply (ownSlice_nil (V := w8) DFrac.discard)
    wp_for_post
    iframe
    iexists n + W64 1, n, ws'.set (sint.Z n).toNat { w with SignatureScript' := y }
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    rw [advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
      prefixMap_succ fA _ _ inp hinp]
    isplitl []
    · ipureintro
      refine ⟨by omega, by omega, by simp [Hn.2.2]⟩
    iapply bigSepL_zip_set _ _ _ _ _ _ $$ Hws
    unfold txInFacts
    icases Hf with ⟨-, %Hfp⟩
    iframe Hy
    ipureintro
    simpa [fA, legacyCopyInput] using Hfp
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    have hnN : (sint.Z n).toNat = tx.body.inputs.val.length := by
      have : sint.nat c.TxIn'.len = (sint.Z c.TxIn'.len).toNat := rfl
      have : ws.length = tx.body.inputs.val.length := Hc.2.2.1
      omega
    rw [hnN, prefixMap_all fA _ _ (le_refl _)]
    let ht := UInt32.ofBitVec hashType
    let zs := Script.Sighash.isNone ht || Script.Sighash.isSingle ht
    let fZ : Nat → TxIn → TxIn := fun j x => legacyCopyInput sc zs idxN (x, j)
    let LO := legacyCopyOutputs tx.body.outputs.val idxN ht
    wp_join (iprop(∃ (c' : wire.v2.MsgTx) (ws2 : List wire.v2.TxIn) (outPtrs : List Loc),
        txCopy_ptr ↦ c' ∗ idx_ptr ↦ idx ∗ hashType_ptr ↦ hashType ∗
        ⌜c'.TxIn' = c.TxIn' ∧ c'.Version' = c.Version' ∧ c'.LockTime' = c.LockTime' ∧
          ws2.length = ws.length ∧ outPtrs.length = LO.length⌝ ∗
        bIn ↦* ws2 ∗
        ([∗list] x ∈ ws2.zip (tx.body.inputs.val.mapIdx fZ), txInFacts (GF := GF) x.1 x.2) ∗
        c'.TxOut' ↦*□ outPtrs ∗
        [∗list] x ∈ outPtrs.zip LO, ownTxOut (GF := GF) x.1 x.2))
      with [txCopy idx hashType HbIn HbOut]
      as ⟨%c', %ws2, %outPtrs, txCopy, idx, hashType, %HJ, HbIn, #HJin, #HoutP, #HJout⟩
    · -- `SIGHASH_NONE`
      have hnone : Script.Sighash.isNone ht = true := by
        simp only [ht, isNone_ofBitVec, decide_eq_true Hif]
      have hsingle : Script.Sighash.isSingle ht = false := by
        simp only [ht, isSingle_ofBitVec]; rw [decide_eq_false]; rw [Hif]; decide
      have hzs : zs = true := by simp [zs, hnone]
      let fB : Nat → TxIn → TxIn := fun j x =>
        if j = idxN then x else { x with sequence := 0 }
      have hmapZ : (fun i => fB i ∘ fA i) = fZ := by
        funext j x
        by_cases hj : j = idxN
        · simp [fB, fA, fZ, legacyCopyInput, hj, hzs]
        · simp [fB, fA, fZ, legacyCopyInput, hj, hzs]
      ihave %HwfO := ownSlice_wf $$ HsOut
      rw [ite_eq_left ⟨by decide, by decide, HwfO.1.trans HwfO.2⟩]
      wp_auto
      rename_i keyB_ptr
      irename i => HkeyB
      ihave HB : iprop(∃ (n k : w64) (ws2 : List wire.v2.TxIn),
          "HctrB" ∷ i_ptr ↦ n ∗ "HkeyB" ∷ keyB_ptr ↦ k ∗ "HbIn" ∷ bIn ↦* ws2 ∗
          "%HnB" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z c.TxIn'.len ∧ ws2.length = ws.length⌝ ∗
          "#HwsB" ∷ [∗list] x ∈ ws2.zip (prefixMap fB (sint.Z n).toNat
            (tx.body.inputs.val.mapIdx fA)), txInFacts (GF := GF) x.1 x.2)
        $$ [i HkeyB HbIn]
      · iexists W64 0, zero_val w64, ws'
        iframe
        ihave %Hwf := ownSlice_wf $$ HsIn
        isplitl []
        · ipureintro; exact ⟨by decide, Hwf.1, Hn.2.2⟩
        · rw [show (sint.Z (W64 0)).toNat = 0 from rfl, prefixMap_zero]
          iexact Hws
      wp_for HB
      by_cases liveB : sint.Z n < sint.Z c.TxIn'.len
      · rw [decide_eq_true liveB]
        simp only [ite_true]
        wp_auto
        have hnw : (sint.Z n).toNat < ws.length := by
          have : sint.nat c.TxIn'.len = (sint.Z c.TxIn'.len).toNat := rfl
          omega
        rw [ite_eq_left ⟨HnB.1, liveB⟩]
        wp_apply wp_load_slice_index c.TxIn' (sint.Z n) (inRefs bIn ws.length) DFrac.discard
          (sliceIndexRef wire.v2.TxIn (((sint.Z n).toNat : Nat) : Int) bIn) HnB.1 $$ [] as -
        · iframe HsIn; ipureintro
          exact inRefs_getElem? _ _ _ hnw
        try wp_auto
        obtain ⟨w, hw⟩ : ∃ w, ws2[(sint.Z n).toNat]? = some w :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨inp, hinp⟩ : ∃ inp,
            (tx.body.inputs.val.mapIdx fA)[(sint.Z n).toNat]? = some inp :=
          ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
        have hpm : (prefixMap fB (sint.Z n).toNat
            (tx.body.inputs.val.mapIdx fA))[(sint.Z n).toNat]? = some inp := by
          rw [prefixMap_getElem?, hinp]; simp
        ihave #Hf := BigSepL.bigSepL_lookup (Φ := fun _ x => txInFacts (GF := GF) x.1 x.2)
          (i := (sint.Z n).toNat) (x := (w, inp)) (List.getElem?_zip_eq_some.mpr ⟨hw, hpm⟩) $$ HwsB
        have hnz : (((sint.Z n).toNat : Nat) : Int) = sint.Z n := Int.toNat_of_nonneg HnB.1
        have hlk : (inRefs bIn ws.length)[(sint.Z n).toNat]? =
            some (sliceIndexRef wire.v2.TxIn (sint.Z n) bIn) := by
          rw [inRefs_getElem? _ _ _ hnw, hnz]
        wp_join (iprop(idx_ptr ↦ idx ∗
            txCopy_ptr ↦ ({ c with TxOut' := slice.slice c.TxOut' Loc (W64 0) (W64 0) } :
              wire.v2.MsgTx) ∗ keyB_ptr ↦ n ∗
            ∃ w' : wire.v2.TxIn, bIn ↦* ws2.set (sint.Z n).toNat w' ∗
            txInFacts (GF := GF) w' (fB (sint.Z n).toNat inp)))
          with [HbIn idx txCopy HkeyB]
          as ⟨idx, txCopy, HkeyB, %w', HbIn, #Hw'⟩
        · subst Hif
          have hfb : fB (sint.Z n).toNat inp = inp := by simp [fB, idxN]
          have hset : ws2.set (sint.Z n).toNat w = ws2 := by
            obtain ⟨hlt, hweq⟩ := List.getElem?_eq_some_iff.mp hw
            rw [← hweq, List.set_getElem_self]
          iframe
          iexists w
          rw [hset, hfb]
          iframe
          iexact Hf
        · try wp_auto
          rw [ite_eq_left ⟨HnB.1, liveB⟩]
          wp_apply wp_load_slice_index c.TxIn' (sint.Z n) (inRefs bIn ws.length) DFrac.discard
            (sliceIndexRef wire.v2.TxIn (sint.Z n) bIn) HnB.1 $$ [] as -
          · iframe HsIn; ipureintro; exact hlk
          icases ownSlice_elem_acc (sint.Z n) w bIn _ ws2 HnB.1 hw $$ HbIn with ⟨Hel, Hback⟩
          try wp_auto
          ihave HbIn := Hback $$ Hel
          have hne : (sint.Z n).toNat ≠ idxN := by
            intro h; apply Hif; simp only [idxN] at h; word
          isplitl []
          · ipureintro; rfl
          iframe
          unfold txInFacts
          icases Hf with ⟨#Hs, %Hfp⟩
          simp only [fB, hne, ite_false]
          iframe Hs
          ipureintro
          exact ⟨Hfp.1, rfl⟩
        wp_for_post
        iframe
        iexists n + W64 1, n, ws2.set (sint.Z n).toNat w'
        iframe
        have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
        rw [advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
          prefixMap_succ fB _ _ inp hinp]
        isplitl []
        · ipureintro
          refine ⟨by omega, by omega, by simp [HnB.2.2]⟩
        iapply bigSepL_zip_set _ _ _ _ _ _ $$ HwsB Hw'
      · rw [decide_eq_false liveB]
        simp only [Bool.false_eq_true, ite_false]
        try wp_auto
        have hnNB : (sint.Z n).toNat = tx.body.inputs.val.length := by
          have : sint.nat c.TxIn'.len = (sint.Z c.TxIn'.len).toNat := rfl
          have : ws.length = tx.body.inputs.val.length := Hc.2.2.1
          omega
        rw [hnNB, prefixMap_all fB _ _ (by simp), List.mapIdx_mapIdx, hmapZ]
        have hLO : LO = [] := by simp [LO, legacyCopyOutputs, hnone]
        icases (ownSlice_slice (W64 0) (W64 0) c.TxOut' DFrac.discard _
          ⟨by decide, by decide, HwfO.1⟩).1 $$ HsOut with ⟨-, #Hmid, -⟩
        isplitl []
        · itrivial
        iexists _, ws2, []
        iframe
        isplitl []
        · ipureintro
          exact ⟨rfl, rfl, rfl, HnB.2.2, by simp [hLO]⟩
        isplitr
        · iexact HwsB
        isplitr
        · rw [show subslice (sint.nat (W64 0)) (sint.nat (W64 0)) (outRefs bOut os.length) = [] by
            simp [subslice]]
          iexact Hmid
        · simp only [List.zip_nil_left]
          iapply BigSepL.bigSepL_nil.2
          iempintro
    · have hnone : Script.Sighash.isNone ht = false := by
        simp only [ht, isNone_ofBitVec, decide_eq_false Hif]
      try wp_auto
      by_cases hs : hashType &&& W32 31 = W32 3
      · -- `SIGHASH_SINGLE`
        have hsingle : Script.Sighash.isSingle ht = true := by
          simp only [ht, isSingle_ofBitVec, decide_eq_true hs]
        have hzs : zs = true := by simp [zs, hsingle]
        have hO : idxN < tx.body.outputs.val.length := hout hs
        rw [decide_eq_true hs]
        wp_auto
        ihave %HwfO := ownSlice_wf $$ HsOut
        ihave %HlO := ownSlice_len $$ HsOut
        simp only [outRefs_length] at HlO
        have hosl : os.length = tx.body.outputs.val.length := Hc.2.2.2
        have hidx1 : sint.Z (idx + W64 1) = sint.Z idx + 1 := by
          have : sint.nat c.TxOut'.len = (sint.Z c.TxOut'.len).toNat := rfl
          have : sint.Z c.TxOut'.len < 2 ^ 63 := by word
          word
        have hle1 : sint.Z (idx + W64 1) ≤ sint.Z c.TxOut'.len := by
          have : sint.nat c.TxOut'.len = (sint.Z c.TxOut'.len).toNat := rfl
          simp only [idxN] at hO
          omega
        have h0 : sint.Z (W64 0) = 0 := rfl
        rw [ite_eq_left ⟨by decide, by rw [hidx1, h0]; omega, hle1.trans HwfO.2⟩]
        wp_auto
        icases (ownSlice_slice (W64 0) (idx + W64 1) c.TxOut' DFrac.discard _
          ⟨by decide, by rw [hidx1, h0]; omega, hle1⟩).1 $$ HsOut with ⟨-, #Hmid, -⟩
        have hsub : subslice (sint.nat (W64 0)) (sint.nat (idx + W64 1)) (outRefs bOut os.length) =
            outRefs bOut (idxN + 1) := by
          have : sint.nat (idx + W64 1) = idxN + 1 := by
            simp only [idxN]
            have : sint.nat (idx + W64 1) = (sint.Z (idx + W64 1)).toNat := rfl
            omega
          rw [this, show sint.nat (W64 0) = 0 from rfl, subslice, List.drop_zero]
          simp only [outRefs, ← List.map_take, List.take_range]
          congr 1
          rw [min_eq_left (by omega)]
        rw [hsub]
        let fC : Nat → TxOut → TxOut := fun _ _ => Script.Sighash.blankOutput
        ihave HC : iprop(∃ (n : w64) (os2 : List wire.v2.TxOut),
            "HctrC" ∷ i_ptr ↦ n ∗ "HbOut" ∷ bOut ↦* os2 ∗
            "%HnC" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z idx ∧ os2.length = os.length⌝ ∗
            "#HosC" ∷ [∗list] x ∈ os2.zip (prefixMap fC (sint.Z n).toNat tx.body.outputs.val),
              txOutFacts (GF := GF) x.1 x.2)
          $$ [i HbOut]
        · iexists W64 0, os
          iframe
          isplitl []
          · ipureintro; exact ⟨by decide, hidx, rfl⟩
          · rw [h0, Int.toNat_zero, prefixMap_zero]
            iexact Hos
        wp_for HC
        by_cases liveC : sint.Z n < sint.Z idx
        · rw [decide_eq_true liveC]
          simp only [ite_true]
          wp_auto
          have hnO : (sint.Z n).toNat < os.length := by simp only [idxN] at hO; omega
          have hnI : (sint.Z n).toNat < idxN + 1 := by simp only [idxN]; omega
          obtain ⟨w, hw⟩ : ∃ w, os2[(sint.Z n).toNat]? = some w :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨o, ho⟩ : ∃ o, tx.body.outputs.val[(sint.Z n).toNat]? = some o :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have hnz : (((sint.Z n).toNat : Nat) : Int) = sint.Z n := Int.toNat_of_nonneg HnC.1
          have hlk : (outRefs bOut (idxN + 1))[(sint.Z n).toNat]? =
              some (sliceIndexRef wire.v2.TxOut (sint.Z n) bOut) := by
            rw [outRefs_getElem? _ _ _ hnI, hnz]
          have hb : sint.Z n < sint.Z (slice.slice c.TxOut' Loc (W64 0) (idx + W64 1)).len := by
            simp only [slice.slice]
            have : sint.Z (idx + W64 1 - W64 0) = sint.Z (idx + W64 1) := by word
            omega
          rw [ite_eq_left ⟨HnC.1, hb⟩]
          wp_apply wp_load_slice_index (slice.slice c.TxOut' Loc (W64 0) (idx + W64 1)) (sint.Z n)
            (outRefs bOut (idxN + 1)) DFrac.discard (sliceIndexRef wire.v2.TxOut (sint.Z n) bOut)
            HnC.1 $$ [] as -
          · iframe Hmid; ipureintro; exact hlk
          icases ownSlice_elem_acc (sint.Z n) w bOut _ os2 HnC.1 hw $$ HbOut with ⟨Hel, Hback⟩
          try wp_auto
          have hb' : sint.Z n < sint.Z (idx + W64 1 - W64 0) := by
            simpa only [slice.slice] using hb
          rw [ite_eq_left ⟨HnC.1, hb'⟩]
          wp_apply wp_load_slice_index (slice.slice c.TxOut' Loc (W64 0) (idx + W64 1)) (sint.Z n)
            (outRefs bOut (idxN + 1)) DFrac.discard (sliceIndexRef wire.v2.TxOut (sint.Z n) bOut)
            HnC.1 $$ [] as -
          · iframe Hmid; ipureintro; exact hlk
          try wp_auto
          ihave HbOut := Hback $$ Hel
          wp_for_post
          iframe
          iexists n + W64 1,
            os2.set (sint.Z n).toNat { Value' := W64 (-1), PkScript' := slice.nil }
          iframe
          have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
          rw [advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
            prefixMap_succ fC _ _ o ho]
          isplitl []
          · ipureintro
            refine ⟨by omega, by omega, by simp [HnC.2.2]⟩
          iapply bigSepL_zip_set _ _ _ _ _ _ $$ HosC
          unfold txOutFacts
          isplitl
          · rw [show ofU8 (fC (sint.Z n).toNat o).scriptPubKey.code.val = ([] : List w8) from rfl]
            iapply (ownSlice_nil (V := w8) DFrac.discard)
          · ipureintro; rfl
        · rw [decide_eq_false liveC]
          simp only [Bool.false_eq_true, ite_false]
          try wp_auto
          have hnC : (sint.Z n).toNat = idxN := by simp only [idxN]; omega
          have hos2 : os2.length = os.length := HnC.2.2
          rw [hnC]
          imod ownSlice_persist $$ HbOut with #HbOut
          let fB : Nat → TxIn → TxIn := fun j x =>
            if j = idxN then x else { x with sequence := 0 }
          have hmapZ : (fun i => fB i ∘ fA i) = fZ := by
            funext j x
            by_cases hj : j = idxN
            · simp [fB, fA, fZ, legacyCopyInput, hj, hzs]
            · simp [fB, fA, fZ, legacyCopyInput, hj, hzs]
          rename_i keyB_ptr
          irename i => HkeyB
          ihave HB : iprop(∃ (n k : w64) (ws2 : List wire.v2.TxIn),
              "HctrB" ∷ i_ptr ↦ n ∗ "HkeyB" ∷ keyB_ptr ↦ k ∗ "HbIn" ∷ bIn ↦* ws2 ∗
              "%HnB" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z c.TxIn'.len ∧ ws2.length = ws.length⌝ ∗
              "#HwsB" ∷ [∗list] x ∈ ws2.zip (prefixMap fB (sint.Z n).toNat
                (tx.body.inputs.val.mapIdx fA)), txInFacts (GF := GF) x.1 x.2)
            $$ [i HkeyB HbIn]
          · iexists W64 0, zero_val w64, ws'
            iframe
            ihave %Hwf := ownSlice_wf $$ HsIn
            isplitl []
            · ipureintro; exact ⟨by decide, Hwf.1, Hn.2.2⟩
            · rw [show (sint.Z (W64 0)).toNat = 0 from rfl, prefixMap_zero]
              iexact Hws
          wp_for HB
          by_cases liveB : sint.Z n < sint.Z c.TxIn'.len
          · rw [decide_eq_true liveB]
            simp only [ite_true]
            wp_auto
            have hnw : (sint.Z n).toNat < ws.length := by
              have : sint.nat c.TxIn'.len = (sint.Z c.TxIn'.len).toNat := rfl
              omega
            rw [ite_eq_left ⟨HnB.1, liveB⟩]
            wp_apply wp_load_slice_index c.TxIn' (sint.Z n) (inRefs bIn ws.length) DFrac.discard
              (sliceIndexRef wire.v2.TxIn (((sint.Z n).toNat : Nat) : Int) bIn) HnB.1 $$ [] as -
            · iframe HsIn; ipureintro
              exact inRefs_getElem? _ _ _ hnw
            try wp_auto
            obtain ⟨w, hw⟩ : ∃ w, ws2[(sint.Z n).toNat]? = some w :=
              ⟨_, List.getElem?_eq_getElem (by omega)⟩
            obtain ⟨inp, hinp⟩ : ∃ inp,
                (tx.body.inputs.val.mapIdx fA)[(sint.Z n).toNat]? = some inp :=
              ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
            have hpm : (prefixMap fB (sint.Z n).toNat
                (tx.body.inputs.val.mapIdx fA))[(sint.Z n).toNat]? = some inp := by
              rw [prefixMap_getElem?, hinp]; simp
            ihave #Hf := BigSepL.bigSepL_lookup (Φ := fun _ x => txInFacts (GF := GF) x.1 x.2)
              (i := (sint.Z n).toNat) (x := (w, inp)) (List.getElem?_zip_eq_some.mpr ⟨hw, hpm⟩)
              $$ HwsB
            have hnz : (((sint.Z n).toNat : Nat) : Int) = sint.Z n := Int.toNat_of_nonneg HnB.1
            have hlk : (inRefs bIn ws.length)[(sint.Z n).toNat]? =
                some (sliceIndexRef wire.v2.TxIn (sint.Z n) bIn) := by
              rw [inRefs_getElem? _ _ _ hnw, hnz]
            wp_join (iprop(idx_ptr ↦ idx ∗
                txCopy_ptr ↦ ({ c with TxOut' := slice.slice c.TxOut' Loc (W64 0) (idx + W64 1) } :
                  wire.v2.MsgTx) ∗ keyB_ptr ↦ n ∗
                ∃ w' : wire.v2.TxIn, bIn ↦* ws2.set (sint.Z n).toNat w' ∗
                txInFacts (GF := GF) w' (fB (sint.Z n).toNat inp)))
              with [HbIn idx txCopy HkeyB]
              as ⟨idx, txCopy, HkeyB, %w', HbIn, #Hw'⟩
            · subst Hif
              have hfb : fB (sint.Z n).toNat inp = inp := by simp [fB, idxN]
              have hset : ws2.set (sint.Z n).toNat w = ws2 := by
                obtain ⟨hlt, hweq⟩ := List.getElem?_eq_some_iff.mp hw
                rw [← hweq, List.set_getElem_self]
              iframe
              iexists w
              rw [hset, hfb]
              iframe
              iexact Hf
            · try wp_auto
              rw [ite_eq_left ⟨HnB.1, liveB⟩]
              wp_apply wp_load_slice_index c.TxIn' (sint.Z n) (inRefs bIn ws.length) DFrac.discard
                (sliceIndexRef wire.v2.TxIn (sint.Z n) bIn) HnB.1 $$ [] as -
              · iframe HsIn; ipureintro; exact hlk
              icases ownSlice_elem_acc (sint.Z n) w bIn _ ws2 HnB.1 hw $$ HbIn with ⟨Hel, Hback⟩
              try wp_auto
              ihave HbIn := Hback $$ Hel
              have hne : (sint.Z n).toNat ≠ idxN := by
                intro h; apply Hif; simp only [idxN] at h; word
              isplitl []
              · ipureintro; rfl
              iframe
              unfold txInFacts
              icases Hf with ⟨#Hs, %Hfp⟩
              simp only [fB, hne, ite_false]
              iframe Hs
              ipureintro
              exact ⟨Hfp.1, rfl⟩
            wp_for_post
            iframe
            iexists n + W64 1, n, ws2.set (sint.Z n).toNat w'
            iframe
            have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
            rw [advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
              prefixMap_succ fB _ _ inp hinp]
            isplitl []
            · ipureintro
              refine ⟨by omega, by omega, by simp [HnB.2.2]⟩
            iapply bigSepL_zip_set _ _ _ _ _ _ $$ HwsB Hw'
          · rw [decide_eq_false liveB]
            simp only [Bool.false_eq_true, ite_false]
            try wp_auto
            have hnNB : (sint.Z n).toNat = tx.body.inputs.val.length := by
              have : sint.nat c.TxIn'.len = (sint.Z c.TxIn'.len).toNat := rfl
              have : ws.length = tx.body.inputs.val.length := Hc.2.2.1
              omega
            rw [hnNB, prefixMap_all fB _ _ (by simp), List.mapIdx_mapIdx, hmapZ]
            obtain ⟨o, ho⟩ : ∃ o, tx.body.outputs.val[idxN]? = some o :=
              ⟨_, List.getElem?_eq_getElem hO⟩
            ihave #Hel := outputs_elems bOut os2 (prefixMap fC idxN tx.body.outputs.val)
              $$ HbOut HosC
            ihave #Ht := bigSepL_zip_take _ _ _ (idxN + 1) $$ Hel
            have hLO : LO = (prefixMap fC idxN tx.body.outputs.val).take (idxN + 1) := by
              rw [prefixMap_const_take _ _ _ o ho]
              simp [LO, legacyCopyOutputs, hnone, hsingle, ho]
            have hrefs : (outRefs bOut os2.length).take (idxN + 1) = outRefs bOut (idxN + 1) := by
              simp only [outRefs, ← List.map_take, List.take_range]
              congr 1
              rw [min_eq_left (by omega)]
            isplitl []
            · itrivial
            iexists _, ws2, outRefs bOut (idxN + 1)
            iframe
            isplitl []
            · ipureintro
              exact ⟨rfl, rfl, rfl, HnB.2.2, by rw [hLO]; simp; omega⟩
            isplitr
            · iexact HwsB
            isplitr
            · iexact Hmid
            rw [hLO, ← hrefs]
            iexact Ht
      · -- every other base type: `SIGHASH_ALL`, `SigHashOld` and undefined ones
        have hsingle : Script.Sighash.isSingle ht = false := by
          simp only [ht, isSingle_ofBitVec, decide_eq_false hs]
        have hzs : zs = false := by simp [zs, hsingle, hnone]
        have hosl' : os.length = tx.body.outputs.val.length := Hc.2.2.2
        rw [decide_eq_false hs]
        try wp_auto
        imod ownSlice_persist $$ HbOut with #HbOut
        ihave #Hel := outputs_elems bOut os tx.body.outputs.val $$ HbOut Hos
        have hLO : LO = tx.body.outputs.val := by
          simp [LO, legacyCopyOutputs, hnone, hsingle]
        have hfz : tx.body.inputs.val.mapIdx fA = tx.body.inputs.val.mapIdx fZ := by
          simp [fA, fZ, hzs]
        wp_if_destruct
        all_goals (try wp_if_destruct)
        all_goals
          try wp_auto
          isplitl []
          · itrivial
          iexists c, ws', outRefs bOut os.length
          iframe
          isplitl []
          · ipureintro
            exact ⟨rfl, rfl, rfl, Hn.2.2, by rw [hLO]; simp [hosl']⟩
          isplitr
          · rw [← hfz]; iexact Hws
          isplitr
          · iexact HsOut
          rw [hLO]
          iexact Hel
    -- the joined state: inputs blanked, outputs as the hash type asks
    obtain ⟨hJin, hJver, hJlock, hJws, hJout⟩ := HJ
    imod ownSlice_persist $$ HbIn with #HbIn
    ihave #Hall := inputs_elems bIn ws2 (tx.body.inputs.val.mapIdx fZ) $$ HbIn HJin
    rw [hJws]
    let LI := legacyCopyInputs sc tx.body.inputs.val idxN ht
    have hzip : tx.body.inputs.val.zipIdx.map (legacyCopyInput sc zs idxN) =
        tx.body.inputs.val.mapIdx fZ := by
      rw [List.mapIdx_eq_zipIdx_map]
    wp_join (iprop(∃ (c'' : wire.v2.MsgTx) (inPtrs : List Loc),
        txCopy_ptr ↦ c'' ∗ hashType_ptr ↦ hashType ∗
        ⌜c''.TxOut' = c'.TxOut' ∧ c''.Version' = c'.Version' ∧ c''.LockTime' = c'.LockTime' ∧
          inPtrs.length = LI.length⌝ ∗
        c''.TxIn' ↦*□ inPtrs ∗
        [∗list] x ∈ inPtrs.zip LI, txInBodyAt (GF := GF) DFrac.discard x.1 x.2))
      with [txCopy hashType idx]
      as ⟨%c'', %inPtrs, txCopy, hashType, %HJ2, #HinP, #HJin2⟩
    · -- without `SIGHASH_ANYONECANPAY`: every input
      have hacp : Script.Sighash.anyoneCanPay ht = false := by
        simp only [ht, anyoneCanPay_ofBitVec, decide_eq_true Hif, Bool.not_true]
      have hLI : LI = tx.body.inputs.val.mapIdx fZ := by
        simp only [LI, legacyCopyInputs, hacp, Bool.false_eq_true, ite_false]
        exact hzip
      iexists c', inRefs bIn ws.length
      iframe
      isplitl []
      · ipureintro
        exact ⟨rfl, rfl, rfl, by rw [hLI]; simp [Hc.2.2.1]⟩
      isplitr
      · rw [hJin]; iexact HsIn
      rw [hLI]
      iexact Hall
    · -- `SIGHASH_ANYONECANPAY`: only the signed input
      have hacp : Script.Sighash.anyoneCanPay ht = true := by
        simp only [ht, anyoneCanPay_ofBitVec, decide_eq_false Hif, Bool.not_false]
      obtain ⟨inp, hinp⟩ : ∃ inp, tx.body.inputs.val[idxN]? = some inp :=
        ⟨_, List.getElem?_eq_getElem hin⟩
      have hLI : LI = [fZ idxN inp] := by
        simp only [LI, legacyCopyInputs, hacp, ite_true, hinp]
        rfl
      ihave %HwfI := ownSlice_wf $$ HsIn
      ihave %HlI := ownSlice_len $$ HsIn
      simp only [inRefs_length] at HlI
      have hwsl : ws.length = tx.body.inputs.val.length := Hc.2.2.1
      have hidx1 : sint.Z (idx + W64 1) = sint.Z idx + 1 := by
        have : sint.nat c.TxIn'.len = (sint.Z c.TxIn'.len).toNat := rfl
        have : sint.Z c.TxIn'.len < 2 ^ 63 := by word
        word
      have hle1 : sint.Z (idx + W64 1) ≤ sint.Z c.TxIn'.len := by
        have : sint.nat c.TxIn'.len = (sint.Z c.TxIn'.len).toNat := rfl
        omega
      try wp_auto
      rw [hJin, ite_eq_left ⟨hidx, by omega, hle1.trans HwfI.2⟩]
      wp_auto
      icases (ownSlice_slice idx (idx + W64 1) c.TxIn' DFrac.discard _
        ⟨hidx, by omega, hle1⟩).1 $$ HsIn with ⟨-, #Hmid, -⟩
      have hsub : subslice (sint.nat idx) (sint.nat (idx + W64 1)) (inRefs bIn ws.length) =
          [sliceIndexRef wire.v2.TxIn (idxN : Int) bIn] := by
        have h1 : sint.nat (idx + W64 1) = idxN + 1 := by
          simp only [idxN]
          have : sint.nat (idx + W64 1) = (sint.Z (idx + W64 1)).toNat := rfl
          omega
        have h2 : sint.nat idx = idxN := rfl
        rw [h1, h2, subslice]
        apply List.ext_getElem?
        intro j
        rw [List.getElem?_drop, List.getElem?_take]
        by_cases hj : j = 0
        · subst hj
          simp only [Nat.add_zero, show idxN < idxN + 1 by omega, ite_true,
            inRefs_getElem? _ _ _ (by omega : idxN < ws.length)]
          rfl
        · simp [show ¬ idxN + j < idxN + 1 by omega, List.getElem?_eq_none (by simp; omega :
            [sliceIndexRef wire.v2.TxIn (idxN : Int) bIn].length ≤ j)]
      rw [hsub] at *
      ihave #Hone := BigSepL.bigSepL_lookup
        (Φ := fun _ x => txInBodyAt (GF := GF) DFrac.discard x.1 x.2)
        (i := idxN) (x := (sliceIndexRef wire.v2.TxIn (idxN : Int) bIn, fZ idxN inp))
        (List.getElem?_zip_eq_some.mpr ⟨inRefs_getElem? _ _ _ (by omega),
          by rw [List.getElem?_mapIdx, hinp]; rfl⟩) $$ Hall
      isplitl []
      · itrivial
      iexists _, [sliceIndexRef wire.v2.TxIn (idxN : Int) bIn]
      iframe
      isplitl []
      · ipureintro
        exact ⟨rfl, rfl, rfl, by rw [hLI]; rfl⟩
      isplitr
      · iexact Hmid
      rw [hLI]
      simp only [List.zip_cons_cons, List.zip_nil_left]
      iapply BigSepL.bigSepL_singleton.2
      iexact Hone
    -- the copy is now only read: it represents `legacyCopyBody`
    obtain ⟨hJout2, hJver2, hJlock2, hJin2⟩ := HJ2
    imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ txCopy with #txCopy
    imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ hashType with #hashType
    let bodyC := legacyCopyBody sc tx.body idxN ht
    ihave #HB : msgTxBodyAt (GF := GF) DFrac.discard txCopy_ptr bodyC $$ []
    · unfold msgTxBodyAt
      iexists c'', inPtrs, outPtrs
      isplitr
      · iexact txCopy
      isplitr
      · iexact HinP
      isplitr
      · rw [hJout2]; iexact HoutP
      isplitl []
      · ipureintro
        refine ⟨?_, ?_, hJin2, ?_⟩
        · rw [hJver2, hJver]; exact Hc.1
        · rw [hJlock2, hJlock]; exact Hc.2.1
        · exact hJout
      rw [show bodyC.inputs.val = LI from rfl, show bodyC.outputs.val = LO from rfl]
      isplitr
      · iexact HJin2
      unfold ownTxOut
      iexact HJout
    wp_apply (K.doubleHashRaw _ (iprop(True))
      (fun bs => iprop(⌜bs = ofU8 (Codec.encode bodyC) ++ ofU8 (Codec.encode ht)⌝))) $$ []
      as %bs %Hbs
    · isplitl []
      · itrivial
      iintro %ii %S #Hw HS -
      wp_auto
      wp_apply (K.serializeNoWitness ii S [] txCopy_ptr bodyC DFrac.discard) $$ [HS] as ⟨HS, -⟩
      · iframe Hw HS HB
      try wp_auto
      wp_apply (K.binaryWrite ii S _ le _ _ (BinaryWriteData.sigHashType hashType)) $$ [HS] as HS
      · iframe Hw HS
      try wp_auto
      iexists [] ++ ofU8 (Codec.encode bodyC) ++ ofU8 (Codec.encode (UInt32.ofBitVec hashType)),
        interface.nil
      iframe
      ipureintro
      exact ⟨rfl, by simp [ht]⟩
    ihave Hres := slice_array (GF := GF) sigHashBytes_ptr 32 _
      (by simp [Sha256.sha256d_length]) $$ sigHashBytes
    rw [slice_full_array]
    iapply HΦ
    have hout' : Script.Sighash.isSingle ht = true → idxN < tx.body.outputs.val.length := by
      intro h
      rw [isSingle_ofBitVec] at h
      exact hout (of_decide_eq_true h)
    have hsc : Codec.encode sc = Script.Sighash.serializeLegacyScriptCode (toU8 code) := by
      rw [← Script.Sighash.serializeScriptCode_eq_encode]
      exact serializeScriptCode_removeCodeSeparators _ hcode
    rw [Script.Sighash.legacy_eq_digest _ _ hin hout',
      legacyPreimage_eq_encode _ sc _ _ _ hsc hin hout', Hbs]
    simp only [Script.Sighash.digest, Hash256.bytes]
    rw [show toU8 (ofU8 (Codec.encode bodyC) ++ ofU8 (Codec.encode ht)) =
        Codec.encode bodyC ++ Codec.encode ht by simp [toU8, ofU8, Function.comp_def]]
    iexact Hres

variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]

/-- **`removeOpcodeRaw` meets its contract**: given the fork's opcode table and
the `LittleEndian.Uint16`/`Uint32` specs, `removeOpcodeRaw(script,
OP_CODESEPARATOR)` on a read-only script shorter than `2 ^ 31` bytes that
tokenizes to its end returns a read-only slice holding `removeCodeSeparators`
of the script (`RemoveOpcodeRawCodeSepContract` with the table as resource). -/
theorem removeOpcodeRawCodeSepContract
    [FuncUnfold txscript.v2.removeOpcodeRaw [] txscript.v2.removeOpcodeRaw.impl]
    [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
    [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
    (le16 : TxscriptTokenizer.LittleEndianUint16Spec (GF := GF))
    (le32 : TxscriptTokenizer.LittleEndianUint32Spec (GF := GF)) (tbl : Loc) :
    RemoveOpcodeRawCodeSepContract (GF := GF) (TxscriptTokenizer.isOpcodeTable tbl) := by
  intro s code hp hlen
  iintro %Φ ⟨#Htbl, #Hs⟩ HΦ
  iapply wp_fupd
  wp_apply (TxscriptFindAndDelete.wpRemoveOpcodeRaw le16 le32 tbl s code hlen
    (by rw [← parsesFully_eq_isSome_tokenize]; exact hp)) $$ [] as %out Hout
  · iframe Htbl Hs
  unfold TxscriptFindAndDelete.ownFindAndDelete
  icases Hout with (%Heq | ⟨Ho, -, -⟩)
  · obtain ⟨rfl, hres⟩ := Heq
    imodintro
    iapply HΦ
    rw [hres, ofU8_toU8]
    iexact Hs
  · imod ownSlice_persist $$ Ho with #Ho
    imodintro
    iapply HΦ
    iexact Ho

/-- **The legacy signature hash for an index naming an input**, for every hash
type: given the fork's opcode table, the `LittleEndian.Uint16`/`Uint32` specs,
the sighash contracts, a read-only script code shorter than `2 ^ 31` bytes
that tokenizes to its end, a represented transaction and the initialized
`LittleEndian` variable, `calcSignatureHash(script, hashType, tx, idx)` for a
non-negative `idx` below the number of inputs returns a fresh slice holding
the bytes of the Lean `Sighash.legacy` of the script code, and the
transaction stays represented. -/
theorem wpCalcSignatureHash
    [FuncUnfold txscript.v2.calcSignatureHash [] txscript.v2.calcSignatureHash.impl]
    [FuncUnfold txscript.v2.shallowCopyTx [] txscript.v2.shallowCopyTx.impl]
    [FuncUnfold txscript.v2.removeOpcodeRaw [] txscript.v2.removeOpcodeRaw.impl]
    [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
    [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
    (K : SighashContracts GF)
    (le16 : TxscriptTokenizer.LittleEndianUint16Spec (GF := GF))
    (le32 : TxscriptTokenizer.LittleEndianUint32Spec (GF := GF)) (tbl : Loc)
    (sub : GoSlice) (script : List w8) (hlen : script.length < 2 ^ 31)
    (htok : (Script.Token.tokenize (toU8 script)).isSome)
    (hashType : w32) (m : Loc) (tx : Tx) (idx : w64) (le : encoding.binary.littleEndian)
    (hidx : 0 ≤ sint.Z idx) (hin : (sint.Z idx).toNat < tx.body.inputs.val.length) :
    {{ (TxscriptTokenizer.isOpcodeTable tbl ∗ sub ↦*□ script ∗ ownMsgTx m tx ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (App (App (App (App (Val #(functions txscript.v2.calcSignatureHash []))
        (Val #sub)) (Val #hashType)) (Val #m)) (Val #idx))
    {{ (r : GoSlice), RET #r;
        r ↦* ofU8 (Script.Sighash.legacy (toU8 script) tx (sint.Z idx).toNat
          (UInt32.ofBitVec hashType)).bytes ∗ ownMsgTx m tx }} := by
  iintro %Φ ⟨#Htbl, #Hsub, #Htx, #Hle⟩ HΦ
  by_cases hno : hashType &&& W32 31 = W32 3 ∧
      tx.body.outputs.val.length ≤ (sint.Z idx).toNat
  · wp_apply (wpCalcSignatureHashSingleNoOutput sub (toU8 script) hashType m tx idx hidx
      hno.1 hno.2) $$ [] as %r Hr
    · iexact Htx
    iapply HΦ
    isplitl [Hr]
    · iexact Hr
    · iexact Htx
  · wp_apply (wpCalcSignatureHashMain K (TxscriptTokenizer.isOpcodeTable tbl)
      (removeOpcodeRawCodeSepContract le16 le32 tbl) sub script
      (by rw [parsesFully_eq_isSome_tokenize]; exact htok) hlen hashType m tx idx le hidx hin
      (fun hs => by have := not_and.mp hno hs; omega)) $$ [] as %r Hr
    · isplitr
      · iexact Htbl
      isplitr
      · iexact Hsub
      isplitr
      · iexact Htx
      · iexact Hle
    iapply HΦ
    isplitl [Hr]
    · iexact Hr
    · iexact Htx

end
end
end TxscriptSighash
end Perennial
