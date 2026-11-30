import Txscript.Sighash.Hashcache
import Txscript.Sighash.WitnessV0
import Txscript.Engine.StdBytesEqual

/-!
  # The hash cache `newTxSigHashes` builds

  `newTxSigHashes(tx, prevOuts)` (`hashcache.go`) first scans the inputs: an
  input whose outpoint is coinbase-shaped (index `0xffffffff`, all-zero hash)
  counts as a version-0 input and its previous output is not read; any other
  input counts as version 1 if its previous output's script is a P2TR
  program and as version 0 otherwise; the scan stops once both kinds are
  seen. It then always stores the three BIP341 sub-hashes of the inputs and
  outputs (`HashPrevOutsV1`, `HashSequenceV1`, `HashOutputsV1`), the three
  BIP143 midstates (the SHA-256 of those) only if some input counts as
  version 0, and the two spent-output sub-hashes (`HashInputAmountsV1`,
  `HashInputScriptsV1`) only if some input counts as version 1. A field it
  does not store keeps the zero hash.

  `ownTxSigHashes sh tx spent` states exactly that, field by field, for the
  cache at `sh`, read-only, with the previous outputs fully resolved
  (`spent`, one per input). It yields the precondition of the BIP143 triple
  (`sigHashesV0`) when some input counts as version 0, and that of the
  Taproot triple (`sigHashesV1`) when some input counts as version 1.

  The scan compares the outpoint's hash with the zero hash through
  `bytes.Equal(outpoint.Hash[:], zeroHash[:])`; the call is the
  standard-library body, through `bytesEqualContract_proved`
  (`Engine/StdBytesEqual.lean`).

  Checked claims:
  * `wpNewTxSigHashes`: from a represented transaction and fully resolved
    previous outputs, `newTxSigHashes` returns a pointer to a cache
    satisfying `ownTxSigHashes`.
  * `ownTxSigHashes_sigHashesV0`, `ownTxSigHashes_sigHashesV1`: the cache
    holds the BIP143 midstate when some input counts as version 0, and the
    BIP341 sub-hashes when some input counts as version 1.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash
noncomputable section

open TxscriptCrypto _root_.BtcVerified _root_.BtcVerified.Serialize

/-- Whether an outpoint is coinbase-shaped: index `0xffffffff` and the all-zero
txid. -/
def isNullOutPoint (op : OutPoint) : Bool :=
  op.vout == 0xffffffff && op.txid.bytes == List.replicate 32 0

/-- Whether an output's script is a P2TR program, as `IsPayToTaproot` reads
it. -/
def spendsTaproot [GooseExts] (out : TxOut) : Bool :=
  isP2TRProgram (ofU8 out.scriptPubKey.code.val)

/-- Whether an input (with the output it spends) counts as version 0 in
`newTxSigHashes`'s scan: a coinbase-shaped outpoint, or a spent script that is
not a P2TR program. -/
def countsAsV0 [GooseExts] (x : TxIn × TxOut) : Bool :=
  isNullOutPoint x.1.prevout || !spendsTaproot x.2

/-- Whether an input (with the output it spends) counts as version 1: not
coinbase-shaped, and spending a P2TR program. -/
def countsAsV1 [GooseExts] (x : TxIn × TxOut) : Bool :=
  !isNullOutPoint x.1.prevout && spendsTaproot x.2

/-- Whether some input of `body`, paired with its spent output, counts as
version 0. -/
def hasV0Inputs [GooseExts] (body : TxBody) (spent : List TxOut) : Bool :=
  (body.inputs.val.zip spent).any countsAsV0

/-- Whether some input of `body`, paired with its spent output, counts as
version 1. -/
def hasV1Inputs [GooseExts] (body : TxBody) (spent : List TxOut) : Bool :=
  (body.inputs.val.zip spent).any countsAsV1

/-- The 32 zero bytes of an unset `chainhash.Hash`. -/
def zeroHashBytes [GooseExts] : List w8 := List.replicate 32 (W8 0)

/-- For a Go outpoint related to a Lean one, Go's coinbase test (index
`0xffffffff` and hash bytes equal to the 32 zero bytes) is `isNullOutPoint`. -/
theorem isNullOutPoint_eq [GooseExts] (vop : wire.v2.OutPoint) (op : OutPoint)
    (h : OutPointRel vop op) :
    isNullOutPoint op = (decide (vop.Index' = W32 4294967295) &&
      decide (vop.Hash'.arr = zeroHashBytes)) := by
  obtain ⟨⟨arr⟩, idx⟩ := vop
  obtain ⟨hh, hi⟩ := h
  simp only at hh hi
  subst hh hi
  have e1 : (op.vout == 0xffffffff) = decide (op.vout.toBitVec = W32 4294967295) := by
    have hiff : op.vout.toBitVec = W32 4294967295 ↔ op.vout = 0xffffffff :=
      ⟨fun h => UInt32.toBitVec_inj.mp (h.trans rfl), fun h => h ▸ rfl⟩
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, hiff]
  have hz : zeroHashBytes = ofU8 (List.replicate 32 0) := rfl
  have e2 : (op.txid.bytes == List.replicate 32 0) =
      decide (ofU8 op.txid.bytes = ofU8 (List.replicate 32 0)) := by
    have hinj : Function.Injective (ofU8 : List UInt8 → List w8) :=
      List.map_injective_iff.mpr (fun a b h => UInt8.toBitVec_inj.mp h)
    simp only [hinj.eq_iff]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
  rw [isNullOutPoint, e1, e2, hz]

/-- The any of a prefix one longer is the any of the prefix or the test of
the next element. -/
theorem any_take_succ {α : Type} (l : List α) (p : α → Bool) (k : Nat) (x : α)
    (h : l[k]? = some x) : (l.take (k + 1)).any p = ((l.take k).any p || p x) := by
  simp [List.take_add_one, h, List.any_append]

/-- If some element of a prefix passes the test, some element of the list does. -/
theorem any_of_any_take {α : Type} (l : List α) (p : α → Bool) (k : Nat)
    (h : (l.take k).any p = true) : l.any p = true := by
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨x, List.mem_of_mem_take hx, hp⟩

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

/-- The BIP341 midstate of the hash cache at `sh` holds the Lean sub-hashes of
the transaction and its spent outputs `spent`: `sha_prevouts`,
`sha_sequences`, `sha_outputs`, `sha_amounts` and `sha_scriptpubkeys`.
Read-only. -/
def sigHashesV1 (sh : Loc) (body : TxBody) (spent : List TxOut) : IProp GF :=
  iprop(∃ tap : txscript.v2.TaprootSigHashMidState,
    structFieldRef txscript.v2.TxSigHashes go!"TaprootSigHashMidState" sh ↦□ tap ∗
    ⌜tap.HashPrevOutsV1'.arr = ofU8 (Script.Sighash.Taproot.shaPrevouts
        (Script.Sighash.inputCommitments body)) ∧
      tap.HashSequenceV1'.arr = ofU8 (Script.Sighash.Taproot.shaSequences
        (Script.Sighash.inputCommitments body)) ∧
      tap.HashOutputsV1'.arr = ofU8 (Script.Sighash.Taproot.shaOutputs body.outputs.val) ∧
      tap.HashInputAmountsV1'.arr = ofU8 (Script.Sighash.Taproot.shaAmounts spent) ∧
      tap.HashInputScriptsV1'.arr = ofU8 (Script.Sighash.Taproot.shaScriptPubKeys spent)⌝)

/-- The values `newTxSigHashes` leaves in the BIP143 midstate: the double
SHA-256 sub-hashes when some input counts as version 0, the zero hash
otherwise. -/
def V0Rel (seg : txscript.v2.SegwitSigHashMidstate) (body : TxBody) (v0 : Bool) : Prop :=
  seg.HashPrevOutsV0'.arr = (if v0 then ofU8 (Sha256.sha256d
      (encodeElems ((Script.Sighash.inputCommitments body).map Prod.fst))) else zeroHashBytes) ∧
    seg.HashSequenceV0'.arr = (if v0 then ofU8 (Sha256.sha256d
      (encodeElems ((Script.Sighash.inputCommitments body).map Prod.snd))) else zeroHashBytes) ∧
    seg.HashOutputsV0'.arr = (if v0 then ofU8 (Sha256.sha256d (encodeElems body.outputs.val))
      else zeroHashBytes)

/-- The values `newTxSigHashes` leaves in the BIP341 midstate: the input and
output sub-hashes always, the spent-output sub-hashes when some input counts
as version 1 and the zero hash otherwise. -/
def V1Rel (tap : txscript.v2.TaprootSigHashMidState) (body : TxBody) (spent : List TxOut)
    (v1 : Bool) : Prop :=
  tap.HashPrevOutsV1'.arr = ofU8 (Script.Sighash.Taproot.shaPrevouts
      (Script.Sighash.inputCommitments body)) ∧
    tap.HashSequenceV1'.arr = ofU8 (Script.Sighash.Taproot.shaSequences
      (Script.Sighash.inputCommitments body)) ∧
    tap.HashOutputsV1'.arr = ofU8 (Script.Sighash.Taproot.shaOutputs body.outputs.val) ∧
    tap.HashInputAmountsV1'.arr =
      (if v1 then ofU8 (Script.Sighash.Taproot.shaAmounts spent) else zeroHashBytes) ∧
    tap.HashInputScriptsV1'.arr =
      (if v1 then ofU8 (Script.Sighash.Taproot.shaScriptPubKeys spent) else zeroHashBytes)

/-- **The hash cache at `sh` is the one `newTxSigHashes` builds for `tx` and
the spent outputs `spent`**, read-only: the BIP143 midstate holds the double
SHA-256 sub-hashes exactly when some input counts as version 0
(`hasV0Inputs`), the BIP341 input and output sub-hashes are always present,
and its spent-output sub-hashes exactly when some input counts as version 1
(`hasV1Inputs`); every other field is the zero hash. -/
def ownTxSigHashes (sh : Loc) (tx : Tx) (spent : List TxOut) : IProp GF :=
  iprop(∃ (seg : txscript.v2.SegwitSigHashMidstate) (tap : txscript.v2.TaprootSigHashMidState),
    structFieldRef txscript.v2.TxSigHashes go!"SegwitSigHashMidstate" sh ↦□ seg ∗
    structFieldRef txscript.v2.TxSigHashes go!"TaprootSigHashMidState" sh ↦□ tap ∗
    ⌜V0Rel seg tx.body (hasV0Inputs tx.body spent) ∧
      V1Rel tap tx.body spent (hasV1Inputs tx.body spent)⌝)

instance ownTxSigHashes_persistent (sh : Loc) (tx : Tx) (spent : List TxOut) :
    Persistent (ownTxSigHashes (GF := GF) sh tx spent) := by
  unfold ownTxSigHashes; infer_instance

/-- When some input counts as version 0, the cache holds the BIP143 midstate
`calcWitnessSignatureHashRaw` reads. -/
theorem ownTxSigHashes_sigHashesV0 (sh : Loc) (tx : Tx) (spent : List TxOut)
    (h : hasV0Inputs tx.body spent = true) :
    ownTxSigHashes (GF := GF) sh tx spent ⊢ sigHashesV0 sh tx.body := by
  unfold ownTxSigHashes sigHashesV0
  iintro ⟨%seg, %tap, #Hseg, -, %Hrel⟩
  iexists seg
  iframe Hseg
  ipureintro
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Hrel
  simp only [h, ite_true] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- When some input counts as version 1, the cache holds every BIP341
sub-hash the Taproot signature hash reads. -/
theorem ownTxSigHashes_sigHashesV1 (sh : Loc) (tx : Tx) (spent : List TxOut)
    (h : hasV1Inputs tx.body spent = true) :
    ownTxSigHashes (GF := GF) sh tx spent ⊢ sigHashesV1 sh tx.body spent := by
  unfold ownTxSigHashes sigHashesV1
  iintro ⟨%seg, %tap, -, #Htap, %Hrel⟩
  iexists tap
  iframe Htap
  ipureintro
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := Hrel
  simp only [h, ite_true] at h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Field points-tos of a `SegwitSigHashMidstate` (at one fraction) make up the
struct's points-to, given that `l` is not `nil`. -/
theorem SegwitSigHashMidstate_of_fields (l : Loc) (x0 x1 x2 : chainhash.v2.Hash) (dq : DFrac)
    (h : l ≠ null) :
    ⊢ typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashPrevOutsV0" l)
        x0 dq -∗
      typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashSequenceV0" l)
        x1 dq -∗
      typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashOutputsV0" l)
        x2 dq -∗
      typedPointsto (GF := GF) l (txscript.v2.SegwitSigHashMidstate.mk x0 x1 x2) dq := by
  iintro H0 H1 H2
  iapply typedPointsto_combine _ _ _ h
  dsimp only [typedPointstoDef]
  iframe

/-- Field points-tos of a `TaprootSigHashMidState` (at one fraction) make up the
struct's points-to, given that `l` is not `nil`. -/
theorem TaprootSigHashMidState_of_fields (l : Loc) (x0 x1 x2 x3 x4 : chainhash.v2.Hash)
    (dq : DFrac) (h : l ≠ null) :
    ⊢ typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashPrevOutsV1" l)
        x0 dq -∗
      typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashSequenceV1" l)
        x1 dq -∗
      typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashOutputsV1" l)
        x2 dq -∗
      typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputScriptsV1" l)
        x3 dq -∗
      typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputAmountsV1" l)
        x4 dq -∗
      typedPointsto (GF := GF) l (txscript.v2.TaprootSigHashMidState.mk x0 x1 x2 x3 x4) dq := by
  iintro H0 H1 H2 H3 H4
  iapply typedPointsto_combine _ _ _ h
  dsimp only [typedPointstoDef]
  iframe

/-- `IsPayToTaproot(s)` returns whether the slice's bytes are a P2TR program. -/
theorem wpIsPayToTaproot
    [FuncUnfold txscript.v2.IsPayToTaproot [] txscript.v2.IsPayToTaproot.impl]
    (K : SighashContracts GF) (s : GoSlice) (d : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.IsPayToTaproot [])) (Val #s))
    {{ RET #(isP2TRProgram d); s ↦*{dq} d }} := by
  wp_start as Hs
  wp_auto
  wp_apply (K.isWitnessTaprootScript s d dq) $$ [Hs] as Hs
  · iexact Hs
  iapply HΦ $$ Hs

/-- From a represented transaction, fully resolved previous outputs `spent`
(one per input) and the initialized `LittleEndian` variable,
`newTxSigHashes` returns a pointer to a cache satisfying `ownTxSigHashes`. -/
theorem wpNewTxSigHashes [encoding.binary.ByteOrder.TypeAssumptions]
    [FuncUnfold txscript.v2.newTxSigHashes [] txscript.v2.newTxSigHashes.impl]
    [FuncUnfold txscript.v2.IsPayToTaproot [] txscript.v2.IsPayToTaproot.impl]
    [FuncUnfold txscript.v2.calcHashPrevOuts [] txscript.v2.calcHashPrevOuts.impl]
    [FuncUnfold txscript.v2.calcHashSequence [] txscript.v2.calcHashSequence.impl]
    [FuncUnfold txscript.v2.calcHashOutputs [] txscript.v2.calcHashOutputs.impl]
    [FuncUnfold txscript.v2.calcHashInputAmounts [] txscript.v2.calcHashInputAmounts.impl]
    [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
    [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]
    [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
    [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
    [FuncUnfold bytes.Equal [] bytes.Equal.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (m : Loc) (tx : Tx)
    (le : encoding.binary.littleEndian) (sl : GoSlice) (spent : List TxOut)
    (hspent : spent.length = tx.body.inputs.val.length) :
    {{ (ownMsgTx m tx ∗ ownPrevOuts sl (allPrevOuts spent) ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (App (App (Val #(functions txscript.v2.newTxSigHashes [])) (Val #m)) (Val #sl))
    {{ (sh : Loc), RET #sh; ownTxSigHashes sh tx spent ∗ ⌜sh ≠ null⌝ }} := by
  wp_start as ⟨#Htx, #Hprev, #Hle⟩
  ihave #Htx' := Htx
  ihave #Hprev' := Hprev
  unfold ownMsgTx ownPrevOuts
  icases Htx' with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  icases Hprev' with ⟨%ps, #Hps, %Hpslen, #Hpouts⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  wp_auto
  rename_i iv_ptr
  irename : (iv_ptr ↦ zero_val w64 : IProp GF) => iv
  ihave %Hlen := ownSlice_len $$ Hins
  ihave %Hplen := ownSlice_len $$ Hps
  have hpl : ps.length = ins.length := by
    rw [Hpslen, allPrevOuts, List.length_map, hspent, Hrel.2.2.1]
  let pairs := tx.body.inputs.val.zip spent
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ zeroHash with #zeroHash
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ prevOuts with #prevOuts
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ tx with #tx
  wp_join (iprop(hasV0Inputs_ptr ↦ hasV0Inputs tx.body spent ∗
      hasV1Inputs_ptr ↦ hasV1Inputs tx.body spent)) at next
    with [hasV0Inputs hasV1Inputs txIn i iv] as ⟨hasV0Inputs, hasV1Inputs⟩
  · ihave HI : iprop(∃ (n : w64) (cur : Loc) (k : w64) (b0 b1 : Bool),
        "i" ∷ i_ptr ↦ n ∗ "txIn" ∷ txIn_ptr ↦ cur ∗ "iv" ∷ iv_ptr ↦ k ∗
        "hasV0Inputs" ∷ hasV0Inputs_ptr ↦ b0 ∗ "hasV1Inputs" ∷ hasV1Inputs_ptr ↦ b1 ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.TxIn'.len⌝ ∗
        "%Hb" ∷ ⌜b0 = (pairs.take (sint.Z n).toNat).any countsAsV0 ∧
          b1 = (pairs.take (sint.Z n).toNat).any countsAsV1⌝)
        $$ [i txIn iv hasV0Inputs hasV1Inputs]
    · iexists _, _, _, _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      simp only [show (sint.Z (W64 0)).toNat = 0 from rfl, List.take_zero, List.any_nil]
      exact ⟨rfl, rfl⟩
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
      obtain ⟨o, ho⟩ : ∃ o, spent[(sint.Z n).toNat]? = some o :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hq' : (sint.Z n).toNat < ps.length := by omega
      obtain ⟨q, hq⟩ : ∃ q, ps[(sint.Z n).toNat]? = some q := ⟨_, List.getElem?_eq_getElem hq'⟩
      have hpair : pairs[(sint.Z n).toNat]? = some (inp, o) := by
        simp [pairs, List.getElem?_zip_eq_some, hinp, ho]
      ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
        (i := (sint.Z n).toNat) (x := (p, inp, w))
        (by simp [List.getElem?_zip_eq_some, hp, hinp, hw]) $$ Hinputs
      unfold ownTxIn
      icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
      ihave ⟨#Hprev, #HsigF, #HwitF, #Hseq⟩ := TxIn_fields p vi _ $$ Hp
      rw [ite_eq_left ⟨Hn.1, live⟩]
      wp_apply wp_load_slice_index v.TxIn' (sint.Z n) ins DFrac.discard p Hn.1 $$ [] as -
      · iframe Hins; ipureintro; exact hp
      imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ outpoint with #outpoint
      wp_join (v := #(isNullOutPoint inp.prevout)) at (if: _ then _ else #false) with [iv]
      · by_cases hI : vi.PreviousOutPoint'.Index' = W32 4294967295
        · rw [decide_eq_true hI]
          wp_auto
          ihave ⟨#Hoh, -⟩ := OutPoint_fields _ vi.PreviousOutPoint' _ $$ outpoint
          have hhl : vi.PreviousOutPoint'.Hash'.arr.length = 32 := by
            rw [Hvi.1.1]; simp [ofU8, inp.prevout.txid.property]
          ihave #Hs1 := slice_array_dq (GF := GF) _ 32 vi.PreviousOutPoint'.Hash' DFrac.discard
            (by omega) $$ Hoh
          ihave #Hs0 := slice_array_dq (GF := GF) _ 32 (zero_val (GoArray w8 32)) DFrac.discard
            (by decide) $$ zeroHash
          simp only [slice_full_array]
          wp_apply (TxscriptEngine.bytesEqualContract_proved (GF := GF)
            (slice.mk (structFieldRef wire.v2.OutPoint go!"Hash" outpoint_ptr) (W64 32) (W64 32))
            (slice.mk zeroHash_ptr (W64 32) (W64 32)) DFrac.discard DFrac.discard
            vi.PreviousOutPoint'.Hash'.arr (zero_val (GoArray w8 32)).arr) $$ [] as -
          · isplitl
            · iexact Hs1
            · iexact Hs0
          iframe
          ipureintro
          rw [isNullOutPoint_eq _ _ Hvi.1, decide_eq_true hI, Bool.true_and]
          rfl
        · rw [decide_eq_false hI]
          wp_auto
          iframe
          ipureintro
          rw [isNullOutPoint_eq _ _ Hvi.1, decide_eq_false hI, Bool.false_and]
      have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
      have hsucc : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by rw [advance]; omega
      cases hcb : isNullOutPoint inp.prevout
      · wp_auto
        rw [ite_eq_left ⟨Hn.1, by word⟩]
        wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard q Hn.1 $$ [] as -
        · iframe Hps; ipureintro; exact hq
        ihave Ho := BigSepL.bigSepL_lookup (Φ := fun _ x => (prevOutEntry (GF := GF) x.1 x.2))
          (i := (sint.Z n).toNat) (x := (q, some o))
          (by simp [List.getElem?_zip_eq_some, hq, ho, allPrevOuts]) $$ Hpouts
        unfold prevOutEntry ownTxOut txOutAt
        icases Ho with ⟨%vo, #Hq, #Hpk, %Hval⟩
        ihave ⟨#HvalF, #HpkF⟩ := TxOut_fields q vo _ $$ Hq
        wp_auto
        wp_apply (wpIsPayToTaproot K vo.PkScript' _ DFrac.discard) $$ [] as -
        · iexact Hpk
        generalize hst : isP2TRProgram (ofU8 o.scriptPubKey.code.val) = st
        wp_join (iprop(∃ c0 c1 : Bool, "hasV0Inputs" ∷ hasV0Inputs_ptr ↦ c0 ∗
            "hasV1Inputs" ∷ hasV1Inputs_ptr ↦ c1 ∗
            "%Hc" ∷ ⌜c0 = (pairs.take ((sint.Z n).toNat + 1)).any countsAsV0 ∧
              c1 = (pairs.take ((sint.Z n).toNat + 1)).any countsAsV1⌝))
          with [hasV0Inputs hasV1Inputs] as ⟨%c0, %c1, hasV0Inputs, hasV1Inputs, %Hc⟩
        · iexists _, _
          iframe
          ipureintro
          rw [any_take_succ _ _ _ _ hpair, any_take_succ _ _ _ _ hpair, ← Hb.1, ← Hb.2]
          simp [countsAsV0, countsAsV1, spendsTaproot, hcb, hst]
        · iexists _, _
          iframe
          ipureintro
          rw [any_take_succ _ _ _ _ hpair, any_take_succ _ _ _ _ hpair, ← Hb.1, ← Hb.2]
          simp [countsAsV0, countsAsV1, spendsTaproot, hcb, hst]
        cases c0 <;> cases c1 <;> wp_auto
        · wp_for_post
          iframe
          iexists _, _, _, _, _
          iframe
          ipureintro
          refine ⟨⟨by word, by word⟩, ?_⟩
          rw [hsucc]; exact Hc
        · wp_for_post
          iframe
          iexists _, _, _, _, _
          iframe
          ipureintro
          refine ⟨⟨by word, by word⟩, ?_⟩
          rw [hsucc]; exact Hc
        · wp_for_post
          iframe
          iexists _, _, _, _, _
          iframe
          ipureintro
          refine ⟨⟨by word, by word⟩, ?_⟩
          rw [hsucc]; exact Hc
        · wp_for_post
          have h0 : hasV0Inputs tx.body spent = true := any_of_any_take pairs _ _ Hc.1.symm
          have h1 : hasV1Inputs tx.body spent = true := any_of_any_take pairs _ _ Hc.2.symm
          rw [h0, h1]
          wp_join_done
      · wp_auto
        wp_for_post
        iframe
        iexists _, _, _, _, _
        iframe
        ipureintro
        refine ⟨⟨by word, by word⟩, ?_⟩
        rw [hsucc, any_take_succ _ _ _ _ hpair, any_take_succ _ _ _ _ hpair, ← Hb.1, ← Hb.2]
        simp [countsAsV0, countsAsV1, hcb]
    · rw [decide_eq_false live]
      simp only [Bool.false_eq_true, ite_false]
      (try wp_auto)
      have hpairs : pairs.length ≤ (sint.Z n).toNat := by
        simp only [pairs, List.length_zip, hspent, Nat.min_self]; word
      obtain ⟨rfl, rfl⟩ := Hb
      rw [List.take_of_length_le hpairs]
      wp_join_done
  icases typedPointsto_not_null_dup _ _ _ $$ sigHashes with ⟨sigHashes, %Hshnn⟩
  ihave ⟨Hseg, Htap⟩ := TxSigHashes_fields sigHashes_ptr _ _ $$ sigHashes
  icases typedPointsto_not_null_dup _ _ _ $$ Hseg with ⟨Hseg, %Hsegnn⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Htap with ⟨Htap, %Htapnn⟩
  ihave ⟨H0, H1, H2⟩ := SegwitSigHashMidstate_fields _ _ _ $$ Hseg
  ihave ⟨T0, T1, T2, T3, T4⟩ := TaprootSigHashMidState_fields _ _ _ $$ Htap
  wp_apply (wpCalcHashPrevOuts C K m tx le) $$ []
  · unfold ownMsgTx; iframe Htx Hle
  wp_apply (wpCalcHashSequence C K m tx le) $$ []
  · unfold ownMsgTx; iframe Htx Hle
  wp_apply (wpCalcHashOutputs C K m tx) $$ []
  · unfold ownMsgTx; iexact Htx
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ T0 with #T0
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ T1 with #T1
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ T2 with #T2
  generalize hv0 : hasV0Inputs tx.body spent = v0
  let segAt (f : GoString) : Loc := structFieldRef txscript.v2.SegwitSigHashMidstate f
    (structFieldRef txscript.v2.TxSigHashes go!"SegwitSigHashMidstate" sigHashes_ptr)
  wp_join (iprop(∃ x0 x1 x2 : chainhash.v2.Hash,
      "H0" ∷ segAt go!"HashPrevOutsV0" ↦ x0 ∗ "H1" ∷ segAt go!"HashSequenceV0" ↦ x1 ∗
      "H2" ∷ segAt go!"HashOutputsV0" ↦ x2 ∗
      "%Hx" ∷ ⌜V0Rel (txscript.v2.SegwitSigHashMidstate.mk x0 x1 x2) tx.body v0⌝))
    with [H0 H1 H2] as ⟨%x0, %x1, %x2, H0, H1, H2, %Hx⟩
  · iexists _, _, _
    iframe
    ipureintro
    simp only [V0Rel, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, rfl⟩
  · ihave #T0s := slice_array_dq (GF := GF) _ 32 _ DFrac.discard
      (by simp [ofU8, Sha256.sha256_length, Script.Sighash.Taproot.shaPrevouts]) $$ T0
    ihave #T1s := slice_array_dq (GF := GF) _ 32 _ DFrac.discard
      (by simp [ofU8, Sha256.sha256_length, Script.Sighash.Taproot.shaSequences]) $$ T1
    ihave #T2s := slice_array_dq (GF := GF) _ 32 _ DFrac.discard
      (by simp [ofU8, Sha256.sha256_length, Script.Sighash.Taproot.shaOutputs]) $$ T2
    rw [slice_full_array]
    wp_apply (wpHashH C _ _ DFrac.discard) $$ [] as -
    · iexact T0s
    rw [slice_full_array]
    wp_apply (wpHashH C _ _ DFrac.discard) $$ [] as -
    · iexact T1s
    rw [slice_full_array]
    wp_apply (wpHashH C _ _ DFrac.discard) $$ [] as -
    · iexact T2s
    wp_join_done
    iexists _, _, _
    iframe
    ipureintro
    simp only [V0Rel, ite_true, toU8_ofU8, Script.Sighash.Taproot.shaPrevouts,
      Script.Sighash.Taproot.shaSequences, Script.Sighash.Taproot.shaOutputs, Sha256.sha256d]
    exact ⟨by trivial, by trivial, by trivial⟩
  generalize hv1 : hasV1Inputs tx.body spent = v1
  let tapAt (f : GoString) : Loc := structFieldRef txscript.v2.TaprootSigHashMidState f
    (structFieldRef txscript.v2.TxSigHashes go!"TaprootSigHashMidState" sigHashes_ptr)
  wp_join (iprop(∃ y3 y4 : chainhash.v2.Hash,
      "T3" ∷ tapAt go!"HashInputScriptsV1" ↦ y3 ∗ "T4" ∷ tapAt go!"HashInputAmountsV1" ↦ y4 ∗
      "%Hy" ∷ ⌜y4.arr = (if v1 then ofU8 (Script.Sighash.Taproot.shaAmounts spent)
          else zeroHashBytes) ∧
        y3.arr = (if v1 then ofU8 (Script.Sighash.Taproot.shaScriptPubKeys spent)
          else zeroHashBytes)⌝))
    with [T3 T4]
  · iexists _, _
    iframe
    ipureintro
    try simp only [Bool.false_eq_true, ite_false]
    exact ⟨by trivial, by trivial⟩
  · wp_apply (wpCalcHashInputAmounts C K m tx le sl spent hspent) $$ []
    · unfold ownMsgTx ownPrevOuts; iframe Htx Hprev Hle
    wp_apply (wpCalcHashInputScripts C K m tx sl spent hspent) $$ []
    · unfold ownMsgTx ownPrevOuts; iframe Htx Hprev
    wp_join_done
    iexists _, _
    iframe
    ipureintro
    exact ⟨by trivial, by trivial⟩
  iintro ⟨%y3, %y4, T3, T4, %Hy⟩
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ H0 with #H0
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ H1 with #H1
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ H2 with #H2
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ T3 with #T3
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ T4 with #T4
  simp only [segAt, tapAt]
  ihave #Hseg := SegwitSigHashMidstate_of_fields _ x0 x1 x2 DFrac.discard Hsegnn $$ H0 H1 H2
  ihave #Htap := TaprootSigHashMidState_of_fields _ _ _ _ y3 y4 DFrac.discard Htapnn
    $$ T0 T1 T2 T3 T4
  wp_auto
  iapply HΦ
  isplitl []
  · unfold ownTxSigHashes
    iexists _, _
    iframe Hseg Htap
    ipureintro
    rw [hv0, hv1]
    exact ⟨Hx, rfl, rfl, rfl, Hy.1, Hy.2⟩
  ipureintro
  exact Hshnn

end
end
end TxscriptSighash
end Perennial
