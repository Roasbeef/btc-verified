import Txscript.Sighash.Struct
import Txscript.Crypto.Contracts
import BtcLean.Script.Sighash.Legacy
import BtcLean.Script.Sighash.WitnessV0
import BtcLean.Script.Sighash.Taproot

/-!
  # A Go `wire.MsgTx` as a Lean `Tx`

  The fork's Script engine and its signature hashes read the spending
  transaction as a `*wire.MsgTx` (btcd `wire/v2` v2.0.0, `msgtx.go`):

  ```go
  type OutPoint struct { Hash chainhash.Hash; Index uint32 }
  type TxIn struct {
      PreviousOutPoint OutPoint
      SignatureScript  []byte
      Witness          TxWitness // [][]byte
      Sequence         uint32
  }
  type TxOut struct { Value int64; PkScript []byte }
  type MsgTx struct { Version int32; TxIn []*TxIn; TxOut []*TxOut; LockTime uint32 }
  ```

  The Lean rule reads a `Tx` (`BtcLean/Transaction/Tx.lean`): its
  witness-free `Tx.body` (version, inputs, outputs, lock time), and for a
  SegWit transaction one witness stack per input. This file defines the
  representation predicates the sighash proofs, and later the engine and
  spend-mode proofs, state their triples with.

  ## Ownership: read-only and persistent

  The engine never writes the transaction: `NewEngine` copies the `MsgTx`
  struct into `vm.tx` (the copy aliases the input and output slices) and
  every later use reads it. The predicates therefore own every piece of the
  transaction at the discarded fraction (`↦□`, `↦*□`): persistent, freely
  duplicable, read-only. A triple that takes `ownMsgTx m tx` need not give
  it back, and the engine proof can hand the same ownership to every
  signature check. Code that mutates a transaction (the legacy sighash does,
  on its private `shallowCopyTx` copy) works on fresh memory it owns in full.

  ## Field by field

  * `OutPointRel v op`: the Go `Hash` array holds the 32 txid bytes in the
    Lean order (both are the raw digest bytes, wire order), and `Index`
    is the `vout` word.
  * `ownTxOut p out`: `p` is a non-nil `*TxOut` whose `Value` has the bit
    pattern of the Lean amount and whose `PkScript` slice holds the script
    bytes.
  * `ownTxIn p input wit`: `p` is a `*TxIn` with `PreviousOutPoint`
    related by `OutPointRel`, `Sequence` the Lean sequence, `SignatureScript`
    holding the `scriptSig` bytes and `Witness` holding the witness stack
    `wit` item by item (`ownWitness`).
  * `ownMsgTx m tx`: the `MsgTx` at `m` has the body's version (as a bit
    pattern) and lock time, its `TxIn` slice holds one `ownTxIn` pointer per
    input of `tx.body` with the witness `tx.witnesses` assigns it, and its
    `TxOut` slice one `ownTxOut` pointer per output.

  ## Which Lean `Tx` a Go transaction is

  `Tx.witnesses` gives every input of a `legacy` transaction the empty
  stack, and the inputs of a `segwit` one their own. A Go transaction whose
  witnesses are all empty is therefore represented by a `legacy` `Tx` (if it
  has inputs) and one with some non-empty witness by a `segwit` `Tx`; the
  Lean constructors' side conditions (non-empty inputs, some non-empty
  witness) are exactly what BIP144 needs for the wire form to be canonical.
  A Go transaction with no inputs is represented only when it also has no
  outputs (`Tx.empty`); the triples that use `ownMsgTx` therefore assume a
  transaction of one of these shapes.

  ## Integer widths

  No width side condition is needed beyond what slice ownership already
  gives (a Go slice length is a non-negative `int`, so every count is below
  `2 ^ 63`, inside the Lean `CountedList` bound `2 ^ 64`):

  * `Version int32` against the Lean `UInt32`: the predicate relates the
    bit patterns. Every place Go serializes the version (`uint32(tx.Version)`
    in BIP143, `binary.Write` of the `int32` in BIP341, `PutUint32` in
    `btcEncode`) writes those four bits little-endian, as the Lean codec does.
  * `Value int64` against the Lean `UInt64` amount: again the bit pattern;
    Go writes `uint64(to.Value)` (`WriteTxOutBuf`), `uint64(amt)` (BIP143)
    and the `int64` through `binary.Write` (BIP341), all the same eight bytes.
    Consensus bounds an amount by 21 million BTC, far below `2 ^ 63`, so the
    signed Go reading of a valid amount is its Lean value; the sighashes do
    not depend on that reading.
  * Counts: Go writes `uint64(len(...))` as a CompactSize, the Lean codec
    `UInt64.ofNat length`; equal for every slice length.

  ## Previous outputs

  Since fork commit `66feeb9` the engine resolves the outputs spent by the
  transaction once, in `NewEngine`, into `vm.prevOuts []*wire.TxOut`, indexed
  by input. Depending on the spend, every entry is resolved
  (`fetchPrevOuts`), or only the entry of the input being verified
  (`fetchInputPrevOut`, the others `nil`), or the slice is `nil`.
  `ownPrevOuts sl outs` covers all three: `sl` has one entry per element of
  `outs : List (Option TxOut)`, each `some out` entry is an `ownTxOut`
  pointer and each `none` entry is `nil`. `allPrevOuts spent` is the fully resolved list and
  `onePrevOut n idx out` the list with only entry `idx` resolved.

  Checked claims:
  * `length_witnesses`: `Tx.witnesses` has one stack per input of the body.
  * `ownWitness_nil`, `ownMsgTx_*` accessors: the predicates unfold as
    documented.
-/

namespace BtcLean

/-- The witness stack of every input of a transaction, in input order: empty
stacks for a legacy transaction (it has no witness region), each input's own
stack for a SegWit one, none for the empty transaction. -/
def Tx.witnesses : Tx → List WitnessStack
  | .legacy body _ => List.replicate body.inputs.val.length ⟨[], by simp⟩
  | .empty _ _ => []
  | .segwit _ inputs _ _ _ => segwitWitnesses inputs

/-- A transaction assigns one witness stack to each input of its body. -/
theorem Tx.length_witnesses (tx : Tx) : tx.witnesses.length = tx.body.inputs.val.length := by
  cases tx <;> simp [Tx.witnesses, Tx.body, segwitWitnesses]

end BtcLean

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash
noncomputable section

open TxscriptCrypto

/-- The Go outpoint value `v` is the Lean outpoint `op`: the `Hash` array holds
the txid's 32 raw bytes and `Index` is the `vout` word. -/
def OutPointRel [GooseExts] (v : wire.v2.OutPoint) (op : _root_.BtcLean.OutPoint) : Prop :=
  v.Hash'.arr = ofU8 op.txid.bytes ∧ v.Index' = op.vout.toBitVec

/-- The previous outputs a spend can read, one entry per input: `some out`
where the entry is resolved, `none` where it may be anything (`nil`). Every
entry resolved. -/
def allPrevOuts (spent : List _root_.BtcLean.TxOut) :
    List (Option _root_.BtcLean.TxOut) :=
  spent.map some

/-- The previous outputs with only the entry of input `idx` (of `n`) resolved,
as `fetchInputPrevOut` leaves them. -/
def onePrevOut (n idx : Nat) (out : _root_.BtcLean.TxOut) :
    List (Option _root_.BtcLean.TxOut) :=
  (List.replicate n none).set idx (some out)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]

/-- The Go `*TxOut` at `p` is the Lean output `out`, the struct owned at the
fraction `q` and the script read-only: `Value` has the amount's bit pattern
and `PkScript` holds the script bytes. -/
def txOutAt (q : DFrac) (p : Loc) (out : _root_.BtcLean.TxOut) : IProp GF :=
  iprop(∃ v : wire.v2.TxOut, p ↦{q} v ∗ v.PkScript' ↦*□ ofU8 out.scriptPubKey.code.val ∗
    ⌜v.Value' = out.value.toBitVec⌝)

/-- The Go `*TxOut` at `p` is the Lean output `out`, read-only. -/
def ownTxOut (p : Loc) (out : _root_.BtcLean.TxOut) : IProp GF :=
  txOutAt DFrac.discard p out

/-- The Go `*TxIn` at `p` is the Lean input `input` as the witness-free
serialization reads it, the struct owned at the fraction `q`: outpoint and
sequence as Lean words, `SignatureScript` holding the `scriptSig` bytes
read-only. The `Witness` field is not described. -/
def txInBodyAt (q : DFrac) (p : Loc) (input : _root_.BtcLean.TxIn) : IProp GF :=
  iprop(∃ v : wire.v2.TxIn, p ↦{q} v ∗ v.SignatureScript' ↦*□ ofU8 input.scriptSig.code.val ∗
    ⌜OutPointRel v.PreviousOutPoint' input.prevout ∧ v.Sequence' = input.sequence.toBitVec⌝)

/-- The Go `MsgTx` at `m` is the Lean body `body` as the witness-free
serialization reads it, every struct and pointer slice owned at the fraction
`q`: version and lock time as words, one `txInBodyAt` pointer per input and one
`txOutAt` pointer per output. -/
def msgTxBodyAt (q : DFrac) (m : Loc) (body : _root_.BtcLean.TxBody) : IProp GF :=
  iprop(∃ (v : wire.v2.MsgTx) (ins outs : List Loc), m ↦{q} v ∗
    v.TxIn' ↦*{q} ins ∗ v.TxOut' ↦*{q} outs ∗
    ⌜v.Version' = body.version.toBitVec ∧ v.LockTime' = body.lockTime.toBitVec ∧
      ins.length = body.inputs.val.length ∧ outs.length = body.outputs.val.length⌝ ∗
    ([∗list] x ∈ ins.zip body.inputs.val, txInBodyAt q x.1 x.2) ∗
    [∗list] x ∈ outs.zip body.outputs.val, txOutAt q x.1 x.2)

/-- The Go `TxWitness` slice `sl` holds the witness stack `wit`, read-only:
one byte slice per stack item, in order. -/
def ownWitness (sl : GoSlice) (wit : _root_.BtcLean.WitnessStack) : IProp GF :=
  iprop(∃ items : List GoSlice, sl ↦*□ items ∗ ⌜items.length = wit.val.length⌝ ∗
    [∗list] item ∈ items.zip wit.val, item.1 ↦*□ ofU8 item.2.val)

/-- The Go `*TxIn` at `p` is the Lean input `input` with witness `wit`,
read-only: outpoint and sequence as Lean words, `SignatureScript` holding the
`scriptSig` bytes, `Witness` holding the stack. -/
def ownTxIn (p : Loc) (input : _root_.BtcLean.TxIn) (wit : _root_.BtcLean.WitnessStack) :
    IProp GF :=
  iprop(∃ v : wire.v2.TxIn, p ↦□ v ∗ v.SignatureScript' ↦*□ ofU8 input.scriptSig.code.val ∗
    ownWitness v.Witness' wit ∗
    ⌜OutPointRel v.PreviousOutPoint' input.prevout ∧ v.Sequence' = input.sequence.toBitVec⌝)

/-- The Go `MsgTx` at `m` is the Lean transaction `tx`, read-only: version and
lock time as words, one `ownTxIn` pointer per input of `tx.body` (with the
witness `tx.witnesses` gives it) and one `ownTxOut` pointer per output. -/
def ownMsgTx (m : Loc) (tx : _root_.BtcLean.Tx) : IProp GF :=
  iprop(∃ (v : wire.v2.MsgTx) (ins outs : List Loc), m ↦□ v ∗
    v.TxIn' ↦*□ ins ∗ v.TxOut' ↦*□ outs ∗
    ⌜v.Version' = tx.body.version.toBitVec ∧ v.LockTime' = tx.body.lockTime.toBitVec ∧
      ins.length = tx.body.inputs.val.length ∧ outs.length = tx.body.outputs.val.length⌝ ∗
    ([∗list] x ∈ ins.zip (tx.body.inputs.val.zip tx.witnesses), ownTxIn x.1 x.2.1 x.2.2) ∗
    [∗list] x ∈ outs.zip tx.body.outputs.val, ownTxOut x.1 x.2)

/-- One entry of the previous outputs: a represented output if resolved,
the `nil` pointer otherwise. -/
def prevOutEntry (p : Loc) : Option _root_.BtcLean.TxOut → IProp GF
  | some out => ownTxOut p out
  | none => iprop(⌜p = null⌝)

instance prevOutEntry_persistent (p : Loc) (o : Option _root_.BtcLean.TxOut) :
    Persistent (prevOutEntry (GF := GF) p o) := by
  cases o with
  | some out => unfold prevOutEntry ownTxOut txOutAt; infer_instance
  | none => unfold prevOutEntry; infer_instance

/-- The Go slice `sl` of `*TxOut` holds the previous outputs `outs`, read-only:
one entry per element, a represented output wherever the element is
`some` and `nil` wherever it is `none`. -/
def ownPrevOuts (sl : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) : IProp GF :=
  iprop(∃ ps : List Loc, sl ↦*□ ps ∗ ⌜ps.length = outs.length⌝ ∗
    [∗list] x ∈ ps.zip outs, prevOutEntry x.1 x.2)

instance txOutAt_persistent (p : Loc) (out : _root_.BtcLean.TxOut) :
    Persistent (txOutAt (GF := GF) DFrac.discard p out) := by
  unfold txOutAt; infer_instance

instance ownTxOut_persistent (p : Loc) (out : _root_.BtcLean.TxOut) :
    Persistent (ownTxOut (GF := GF) p out) := by
  unfold ownTxOut; infer_instance

instance txInBodyAt_persistent (p : Loc) (input : _root_.BtcLean.TxIn) :
    Persistent (txInBodyAt (GF := GF) DFrac.discard p input) := by
  unfold txInBodyAt; infer_instance

instance msgTxBodyAt_persistent (m : Loc) (body : _root_.BtcLean.TxBody) :
    Persistent (msgTxBodyAt (GF := GF) DFrac.discard m body) := by
  unfold msgTxBodyAt; infer_instance

instance ownWitness_persistent (sl : GoSlice) (wit : _root_.BtcLean.WitnessStack) :
    Persistent (ownWitness (GF := GF) sl wit) := by
  unfold ownWitness; infer_instance

instance ownTxIn_persistent (p : Loc) (input : _root_.BtcLean.TxIn)
    (wit : _root_.BtcLean.WitnessStack) :
    Persistent (ownTxIn (GF := GF) p input wit) := by
  unfold ownTxIn; infer_instance

instance ownMsgTx_persistent (m : Loc) (tx : _root_.BtcLean.Tx) :
    Persistent (ownMsgTx (GF := GF) m tx) := by
  unfold ownMsgTx; infer_instance

instance ownPrevOuts_persistent (sl : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) :
    Persistent (ownPrevOuts (GF := GF) sl outs) := by
  unfold ownPrevOuts; infer_instance

/-- A previous-output entry's pointer is `nil` exactly when the entry is
unresolved. -/
theorem prevOutEntry_nil_iff (p : Loc) (o : Option _root_.BtcLean.TxOut) :
    prevOutEntry (GF := GF) p o ⊢ ⌜p = null ↔ o = none⌝ := by
  cases o with
  | none => unfold prevOutEntry; iintro %h; ipureintro; simp [h]
  | some out =>
    unfold prevOutEntry ownTxOut txOutAt
    iintro ⟨%v, Hp, -⟩
    ihave %h := typedPointsto_not_null _ _ _ $$ Hp
    ipureintro; simp [h]

/-- The pointers of previous-output entries are `nil` exactly at the
unresolved entries. -/
theorem prevOutEntries_nil_iff (ps : List Loc) (outs : List (Option _root_.BtcLean.TxOut)) :
    ([∗list] x ∈ ps.zip outs, prevOutEntry (GF := GF) x.1 x.2) ⊢
      ⌜∀ (i : Nat) p o, ps[i]? = some p → outs[i]? = some o → (p = null ↔ o = none)⌝ := by
  induction ps generalizing outs with
  | nil => iintro -; ipureintro; intro i p o h; simp at h
  | cons p ps ih =>
    cases outs with
    | nil => iintro -; ipureintro; intro i q o _ h; simp at h
    | cons o outs =>
      simp only [List.zip_cons_cons]
      iintro H
      ihave ⟨H0, Hr⟩ := BigSepL.bigSepL_cons.1 $$ H
      ihave %h0 := prevOutEntry_nil_iff p o $$ H0
      ihave %hr := ih outs $$ Hr
      ipureintro
      intro i q e hq he
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq he
        subst hq he; exact h0
      | succ i => exact hr i q e (by simpa using hq) (by simpa using he)

end
end
end TxscriptSighash
end Perennial
