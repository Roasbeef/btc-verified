import Txscript.Sighash.Hashcache
import Txscript.Sighash.WitnessV0
import Txscript.Engine.StdBytesEqual
import Txscript.Engine.Setup.PrevOuts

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

open TxscriptCrypto _root_.BtcLean _root_.BtcLean.Serialize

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

/-- Entry `i` of the previous outputs is resolved. -/
def EntryResolved (entries : List (Option TxOut)) (i : Nat) : Prop :=
  ∃ o, entries[i]? = some (some o)

/-- The previous output of every input of `body` that is not coinbase-shaped is
resolved. -/
def NonCoinbaseResolved (body : TxBody) (entries : List (Option TxOut)) : Prop :=
  ∀ i inp, body.inputs.val[i]? = some inp → isNullOutPoint inp.prevout = false →
    EntryResolved entries i

/-- **The previous outputs `newTxSigHashes` reads are resolved**: those of the
inputs that are not coinbase-shaped, and, when some input counts as version 1,
those of every input. -/
def SigHashesBuildable [GooseExts] (body : TxBody) (spent : List TxOut)
    (entries : List (Option TxOut)) : Prop :=
  NonCoinbaseResolved body entries ∧
    (hasV1Inputs body spent = true → ∀ i < body.inputs.val.length, EntryResolved entries i)

/-- Every entry of `allPrevOuts spent` within `spent` is resolved. -/
theorem entryResolved_allPrevOuts {spent : List TxOut} {i : Nat} (h : i < spent.length) :
    EntryResolved (allPrevOuts spent) i :=
  ⟨spent[i], by simp [allPrevOuts, h]⟩

/-- Fully resolved previous outputs, one per input, are buildable. -/
theorem sigHashesBuildable_allPrevOuts [GooseExts] (body : TxBody) (spent : List TxOut)
    (h : spent.length = body.inputs.val.length) :
    SigHashesBuildable body spent (allPrevOuts spent) := by
  have hall : ∀ i < body.inputs.val.length, EntryResolved (allPrevOuts spent) i :=
    fun i hi => entryResolved_allPrevOuts (by omega)
  exact ⟨fun i inp hinp _ => hall i (List.getElem?_eq_some_iff.mp hinp).1, fun _ => hall⟩

/-- Entries that agree with `spent` and are `allPrevOuts spent'` for a `spent'`
of the same length are `allPrevOuts spent`. -/
theorem spent_eq_of_agree {entries : List (Option TxOut)} {spent spent' : List TxOut}
    (hag : ∀ (i : Nat) (o : TxOut), entries[i]? = some (some o) → spent[i]? = some o)
    (hlen : spent'.length = spent.length) (he : entries = allPrevOuts spent') :
    spent' = spent := by
  subst he
  apply List.ext_getElem?
  intro i
  by_cases hi : i < spent'.length
  · have h := hag i spent'[i] (by simp [allPrevOuts, hi])
    rw [h, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Pointers `nil` exactly at the unresolved entries, with every one of the `n`
entries resolved, make `prevOutsResolved`'s Boolean true. -/
theorem resolvedB_of_resolved {n : Nat} {ps : List Loc} {entries : List (Option TxOut)}
    (hlen : ps.length = entries.length) (hn : entries.length = n)
    (hnil : ∀ (i : Nat) p o, ps[i]? = some p → entries[i]? = some o → (p = null ↔ o = none))
    (hall : ∀ i < n, EntryResolved entries i) :
    TxscriptEngine.Setup.resolvedB n ps = true := by
  unfold TxscriptEngine.Setup.resolvedB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ne_eq]
  refine ⟨by omega, fun p hp => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨o, ho⟩ := hall i (by omega)
  intro h
  exact Option.some_ne_none _ ((hnil i ps[i] (some o) (List.getElem?_eq_getElem hi) ho).mp h)

/-- The resolution facts of the inputs before `k` extend to `k + 1` when the
fact holds at `k`. -/
theorem nonCoinbase_step {body : TxBody} {entries : List (Option TxOut)} {k : Nat}
    {inp : TxIn}
    (hr : ∀ j < k, ∀ inp, body.inputs.val[j]? = some inp → isNullOutPoint inp.prevout = false →
      EntryResolved entries j)
    (hinp : body.inputs.val[k]? = some inp)
    (hk : isNullOutPoint inp.prevout = false → EntryResolved entries k) :
    ∀ j < k + 1, ∀ inp, body.inputs.val[j]? = some inp → isNullOutPoint inp.prevout = false →
      EntryResolved entries j := by
  intro j hj inp' hinp' hcb'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
  · exact hr j h inp' hinp' hcb'
  · rw [hinp] at hinp'; cases hinp'; exact hk hcb'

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
Read-only; `sh` is not `nil`. -/
def sigHashesV1 (sh : Loc) (body : TxBody) (spent : List TxOut) : IProp GF :=
  iprop(⌜sh ≠ null⌝ ∗ ∃ tap : txscript.v2.TaprootSigHashMidState,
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
(`hasV1Inputs`); every other field is the zero hash. The pointer is not
`nil`. -/
def ownTxSigHashes (sh : Loc) (tx : Tx) (spent : List TxOut) : IProp GF :=
  iprop(⌜sh ≠ null⌝ ∗
    ∃ (seg : txscript.v2.SegwitSigHashMidstate) (tap : txscript.v2.TaprootSigHashMidState),
    structFieldRef txscript.v2.TxSigHashes go!"SegwitSigHashMidstate" sh ↦□ seg ∗
    structFieldRef txscript.v2.TxSigHashes go!"TaprootSigHashMidState" sh ↦□ tap ∗
    ⌜V0Rel seg tx.body (hasV0Inputs tx.body spent) ∧
      V1Rel tap tx.body spent (hasV1Inputs tx.body spent)⌝)

instance sigHashesV1_persistent (sh : Loc) (body : TxBody) (spent : List TxOut) :
    Persistent (sigHashesV1 (GF := GF) sh body spent) := by
  unfold sigHashesV1; infer_instance

instance ownTxSigHashes_persistent (sh : Loc) (tx : Tx) (spent : List TxOut) :
    Persistent (ownTxSigHashes (GF := GF) sh tx spent) := by
  unfold ownTxSigHashes; infer_instance

/-- When some input counts as version 0, the cache holds the BIP143 midstate
`calcWitnessSignatureHashRaw` reads. -/
theorem ownTxSigHashes_sigHashesV0 (sh : Loc) (tx : Tx) (spent : List TxOut)
    (h : hasV0Inputs tx.body spent = true) :
    ownTxSigHashes (GF := GF) sh tx spent ⊢ sigHashesV0 sh tx.body := by
  unfold ownTxSigHashes sigHashesV0
  iintro ⟨-, %seg, %tap, #Hseg, -, %Hrel⟩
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
  iintro ⟨%hnn, %seg, %tap, -, #Htap, %Hrel⟩
  isplitr
  · ipureintro; exact hnn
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

/-- From a represented transaction, spent outputs `spent` (one per input),
previous-output entries `entries` (one per input) whose resolved entries are
the spent outputs, and the initialized `LittleEndian` variable,
`newTxSigHashes` returns `nil` when some previous output it reads is
unresolved (`SigHashesBuildable` fails), and otherwise a pointer to a cache
satisfying `ownTxSigHashes` for `spent`. -/
theorem wpNewTxSigHashes_entries [encoding.binary.ByteOrder.TypeAssumptions]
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
    [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (m : Loc) (tx : Tx)
    (le : encoding.binary.littleEndian) (sl : GoSlice) (spent : List TxOut)
    (entries : List (Option TxOut))
    (hspent : spent.length = tx.body.inputs.val.length)
    (hlenE : entries.length = tx.body.inputs.val.length)
    (hag : ∀ (i : Nat) (o : TxOut), entries[i]? = some (some o) → spent[i]? = some o) :
    {{ (ownMsgTx m tx ∗ ownPrevOuts sl entries ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (App (App (Val #(functions txscript.v2.newTxSigHashes [])) (Val #m)) (Val #sl))
    {{ (sh : Loc), RET #sh; (⌜sh = null ∧ ¬ SigHashesBuildable tx.body spent entries⌝ ∨
        ownTxSigHashes sh tx spent ∗ ⌜SigHashesBuildable tx.body spent entries⌝) }} := by
  wp_start as ⟨#Htx, #Hprev, #Hle⟩
  ihave #Htx' := Htx
  ihave #Hprev' := Hprev
  unfold ownMsgTx ownPrevOuts
  icases Htx' with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  icases Hprev' with ⟨%ps, #Hps, %Hpslen, #Hpouts⟩
  ihave %Hnil := prevOutEntries_nil_iff ps _ $$ Hpouts
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  wp_auto
  rename_i iv_ptr
  irename : (iv_ptr ↦ zero_val w64 : IProp GF) => iv
  ihave %Hlen := ownSlice_len $$ Hins
  ihave %Hplen := ownSlice_len $$ Hps
  have hpl : ps.length = ins.length := by
    rw [Hpslen, hlenE, Hrel.2.2.1]
  let pairs := tx.body.inputs.val.zip spent
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ zeroHash with #zeroHash
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ prevOuts with #prevOuts
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ tx with #tx
  wp_join (Q := fun v => iprop(
      (⌜v = executeVal⌝ ∗ «$res0_ptr» ↦ (null : Loc) ∗
        hasV0Inputs_ptr ↦ hasV0Inputs tx.body spent ∗
        hasV1Inputs_ptr ↦ hasV1Inputs tx.body spent ∗
        ⌜hasV1Inputs tx.body spent = false → NonCoinbaseResolved tx.body entries⌝) ∨
      (⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ (null : Loc) ∗
        ⌜¬ SigHashesBuildable tx.body spent entries⌝))) at next
    with [hasV0Inputs hasV1Inputs txIn i iv «$res0»]
  · ihave HI : iprop(∃ (n : w64) (cur : Loc) (k : w64) (b0 b1 : Bool),
        "i" ∷ i_ptr ↦ n ∗ "txIn" ∷ txIn_ptr ↦ cur ∗ "iv" ∷ iv_ptr ↦ k ∗
        "hasV0Inputs" ∷ hasV0Inputs_ptr ↦ b0 ∗ "hasV1Inputs" ∷ hasV1Inputs_ptr ↦ b1 ∗
        "«$res0»" ∷ «$res0_ptr» ↦ (null : Loc) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.TxIn'.len⌝ ∗
        "%Hb" ∷ ⌜b0 = (pairs.take (sint.Z n).toNat).any countsAsV0 ∧
          b1 = (pairs.take (sint.Z n).toNat).any countsAsV1⌝ ∗
        "%Hr" ∷ ⌜∀ j < (sint.Z n).toNat, ∀ inp, tx.body.inputs.val[j]? = some inp →
          isNullOutPoint inp.prevout = false → EntryResolved entries j⌝)
        $$ [i txIn iv hasV0Inputs hasV1Inputs «$res0»]
    · iexists _, _, _, _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_, fun j hj => absurd hj (by simp)⟩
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
      · obtain ⟨e, he⟩ : ∃ e, entries[(sint.Z n).toNat]? = some e :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hslen : ¬ sint.Z sl.len ≤ sint.Z n := by
          have h1 := Hplen.1; have h2 := Hlen.1; word
        rcases e with _ | o'
        · -- An unresolved previous output: return `nil`.
          ihave Ho := BigSepL.bigSepL_lookup (Φ := fun _ x => (prevOutEntry (GF := GF) x.1 x.2))
            (i := (sint.Z n).toNat) (x := (q, none))
            (by simp [List.getElem?_zip_eq_some, hq, he]) $$ Hpouts
          unfold prevOutEntry
          icases Ho with %Hqn
          wp_auto
          rw [decide_eq_false hslen]
          wp_auto
          rw [ite_eq_left ⟨Hn.1, by word⟩]
          wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard q Hn.1 $$ [] as -
          · iframe Hps; ipureintro; exact hq
          rw [decide_eq_true Hqn]
          wp_auto
          wp_for_post
          iright
          isplitr
          · ipureintro; first | rfl | trivial
          iframe
          ipureintro
          intro hb
          obtain ⟨o2, ho2⟩ := hb.1 _ inp hinp hcb
          rw [he] at ho2
          cases ho2
        have ho' : o' = o := by
          have := hag _ _ he
          rw [ho] at this
          exact (Option.some.inj this).symm
        subst ho'
        ihave Ho := BigSepL.bigSepL_lookup (Φ := fun _ x => (prevOutEntry (GF := GF) x.1 x.2))
          (i := (sint.Z n).toNat) (x := (q, some o'))
          (by simp [List.getElem?_zip_eq_some, hq, he]) $$ Hpouts
        unfold prevOutEntry ownTxOut txOutAt
        icases Ho with ⟨%vo, #Hq, #Hpk, %Hval⟩
        ihave %Hqnn := typedPointsto_not_null _ _ _ $$ Hq
        have hr' := nonCoinbase_step Hr hinp (fun _ => ⟨o', he⟩)
        wp_auto
        rw [decide_eq_false hslen]
        wp_auto
        rw [ite_eq_left ⟨Hn.1, by word⟩]
        wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard q Hn.1 $$ [] as -
        · iframe Hps; ipureintro; exact hq
        rw [decide_eq_false Hqnn]
        wp_auto
        rw [ite_eq_left ⟨Hn.1, by word⟩]
        wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard q Hn.1 $$ [] as -
        · iframe Hps; ipureintro; exact hq
        ihave ⟨#HvalF, #HpkF⟩ := TxOut_fields q vo _ $$ Hq
        wp_auto
        wp_apply (wpIsPayToTaproot K vo.PkScript' _ DFrac.discard) $$ [] as -
        · iexact Hpk
        generalize hst : isP2TRProgram (ofU8 o'.scriptPubKey.code.val) = st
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
          refine ⟨⟨by word, by word⟩, ?_, ?_⟩
          · rw [hsucc]; exact Hc
          · rw [hsucc]; exact hr'
        · wp_for_post
          iframe
          iexists _, _, _, _, _
          iframe
          ipureintro
          refine ⟨⟨by word, by word⟩, ?_, ?_⟩
          · rw [hsucc]; exact Hc
          · rw [hsucc]; exact hr'
        · wp_for_post
          iframe
          iexists _, _, _, _, _
          iframe
          ipureintro
          refine ⟨⟨by word, by word⟩, ?_, ?_⟩
          · rw [hsucc]; exact Hc
          · rw [hsucc]; exact hr'
        · wp_for_post
          have h0 : hasV0Inputs tx.body spent = true := any_of_any_take pairs _ _ Hc.1.symm
          have h1 : hasV1Inputs tx.body spent = true := any_of_any_take pairs _ _ Hc.2.symm
          rw [h0, h1]
          ileft
          wp_join_done
          iframe
          ipureintro
          intro h; cases h
      · wp_auto
        wp_for_post
        iframe
        iexists _, _, _, _, _
        iframe
        ipureintro
        refine ⟨⟨by word, by word⟩, ?_, ?_⟩
        · rw [hsucc, any_take_succ _ _ _ _ hpair, any_take_succ _ _ _ _ hpair, ← Hb.1, ← Hb.2]
          simp [countsAsV0, countsAsV1, hcb]
        · rw [hsucc]
          exact nonCoinbase_step Hr hinp (fun h => by rw [hcb] at h; cases h)
    · rw [decide_eq_false live]
      simp only [Bool.false_eq_true, ite_false]
      (try wp_auto)
      have hpairs : pairs.length ≤ (sint.Z n).toNat := by
        simp only [pairs, List.length_zip, hspent, Nat.min_self]; word
      obtain ⟨rfl, rfl⟩ := Hb
      rw [List.take_of_length_le hpairs]
      ileft
      wp_join_done
      iframe
      ipureintro
      intro _ i inp hinp hcb
      have hi := (List.getElem?_eq_some_iff.mp hinp).1
      have hpl2 : pairs.length = tx.body.inputs.val.length := by
        simp only [pairs, List.length_zip, hspent, Nat.min_self]
      exact Hr i (by omega) inp hinp hcb
  iintro HQ
  icases HQ with (⟨%Hv, «$res0», hasV0Inputs, hasV1Inputs, %Hnc⟩ | ⟨%Hv, «$res0», %Hnb⟩)
  rotate_left
  · subst Hv
    wp_auto
    iapply HΦ
    ileft
    ipureintro
    exact ⟨rfl, Hnb⟩
  subst Hv
  wp_auto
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
  wp_join (Q := fun v => iprop(
      (⌜v = executeVal⌝ ∗ «$res0_ptr» ↦ (null : Loc) ∗ ∃ y3 y4 : chainhash.v2.Hash,
        "T3" ∷ tapAt go!"HashInputScriptsV1" ↦ y3 ∗ "T4" ∷ tapAt go!"HashInputAmountsV1" ↦ y4 ∗
        "%Hy" ∷ ⌜y4.arr = (if v1 then ofU8 (Script.Sighash.Taproot.shaAmounts spent)
            else zeroHashBytes) ∧
          y3.arr = (if v1 then ofU8 (Script.Sighash.Taproot.shaScriptPubKeys spent)
            else zeroHashBytes)⌝ ∗
        "%HB" ∷ ⌜SigHashesBuildable tx.body spent entries⌝) ∨
      (⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ (null : Loc) ∗
        ⌜¬ SigHashesBuildable tx.body spent entries⌝)))
    with [T3 T4 «$res0»]
  · ileft
    isplitr
    · ipureintro; first | rfl | trivial
    iframe
    try iexists _, _
    try iframe
    ipureintro
    refine ⟨⟨by trivial, by trivial⟩, ⟨Hnc hv1, ?_⟩⟩
    intro h; rw [hv1] at h; cases h
  · wp_apply (TxscriptEngine.Setup.wpPrevOutsResolved m tx sl ps) $$ []
    · unfold ownMsgTx; iframe Htx Hps
    cases hrb : TxscriptEngine.Setup.resolvedB tx.body.inputs.val.length ps
    · wp_auto
      iright
      isplitr
      · ipureintro; first | rfl | trivial
      iframe
      ipureintro
      intro hb
      have := resolvedB_of_resolved (by rw [Hpslen]) hlenE Hnil (hb.2 hv1)
      rw [hrb] at this; cases this
    obtain ⟨spent', hsl', hent⟩ :=
      (TxscriptEngine.Setup.resolved_iff_allPrevOuts _ ps _ Hpslen Hnil).mp hrb
    have hsp : spent' = spent := spent_eq_of_agree hag (by omega) hent
    subst hsp
    wp_auto
    wp_apply (wpCalcHashInputAmounts C K m tx le sl spent' hspent) $$ []
    · rw [← hent]; unfold ownMsgTx ownPrevOuts; iframe Htx Hprev Hle
    wp_apply (wpCalcHashInputScripts C K m tx sl spent' hspent) $$ []
    · rw [← hent]; unfold ownMsgTx ownPrevOuts; iframe Htx Hprev
    ileft
    isplitr
    · ipureintro; first | rfl | trivial
    iframe
    try iexists _, _
    try iframe
    ipureintro
    refine ⟨⟨by trivial, by trivial⟩, ?_⟩
    rw [hent]; exact sigHashesBuildable_allPrevOuts _ _ hspent
  iintro HQ
  icases HQ with (⟨%Hv, «$res0», %y3, %y4, T3, T4, %Hy, %HB⟩ | ⟨%Hv, «$res0», %Hnb⟩)
  rotate_left
  · subst Hv
    wp_auto
    iapply HΦ
    ileft
    ipureintro
    exact ⟨rfl, Hnb⟩
  subst Hv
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
  iright
  isplitl []
  · unfold ownTxSigHashes
    isplitr
    · ipureintro; exact Hshnn
    iexists _, _
    iframe Hseg Htap
    ipureintro
    rw [hv0, hv1]
    exact ⟨Hx, rfl, rfl, rfl, Hy.1, Hy.2⟩
  ipureintro
  exact HB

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
    [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (m : Loc) (tx : Tx)
    (le : encoding.binary.littleEndian) (sl : GoSlice) (spent : List TxOut)
    (hspent : spent.length = tx.body.inputs.val.length) :
    {{ (ownMsgTx m tx ∗ ownPrevOuts sl (allPrevOuts spent) ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (App (App (Val #(functions txscript.v2.newTxSigHashes [])) (Val #m)) (Val #sl))
    {{ (sh : Loc), RET #sh; ownTxSigHashes sh tx spent ∗ ⌜sh ≠ null⌝ }} := by
  iintro %Φ Hpre HΦ
  iapply (wpNewTxSigHashes_entries C K m tx le sl spent (allPrevOuts spent) hspent
    (by rw [allPrevOuts, List.length_map, hspent])
    (fun i o h => by simpa [allPrevOuts] using h)) $$ [$Hpre]
  inext
  iintro %sh Hpost
  icases Hpost with (%Hn | ⟨#Hsh, -⟩)
  · exact absurd (sigHashesBuildable_allPrevOuts _ _ hspent) Hn.2
  ihave %Hnn : ⌜sh ≠ null⌝ $$ []
  · unfold ownTxSigHashes; icases Hsh with ⟨%h, -⟩; ipureintro; exact h
  iapply HΦ
  iframe Hsh
  ipureintro; exact Hnn

end
end
end TxscriptSighash
end Perennial
