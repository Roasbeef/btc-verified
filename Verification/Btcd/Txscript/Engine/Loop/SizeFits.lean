import Txscript.Engine.Setup.WitnessProgramContracts
import BtcLean.Script.Spend.SpendContext

/-!
  # The size bounds from the transaction's serialized size

  The engine theorems need two numeric bounds on the spend: the scriptSig is
  shorter than `2 ^ 31` bytes (the tokenizer's offsets and the script code
  lengths are `int32` in Go), and the witness's Go size
  (`TxWitness.SerializeSize()`, `Setup.goWitnessSize`) plus 50 is below
  `2 ^ 30` (the tapscript signature budget is an `int32`). Both are bounded by
  the length of the transaction's serialization with its witnesses, the
  rule's `Codec.encode`: the scriptSig and the witness of each input are parts
  of it.

  `TxFits tx` states that this serialization is at most `maxBlockPayload`
  bytes, the value of `wire.MaxBlockPayload` (4,000,000) that btcd's
  `MsgTx.MaxPayloadLength` and `MsgBlock.MaxPayloadLength` return. It is the
  one size fact the top-level theorems take, and it is the p2p message bound:
  a transaction decoded by `wire.ReadMessage` from a `tx` or `block` message
  meets it. Those two entry points establish it; the reader is not
  translated, so here it is a hypothesis.

  Checked claims:
  * `length_le_encodeElems`: an element's encoding is no longer than the
    concatenated encodings of a list holding it.
  * `encode_witness_length`: a witness stack's encoding has the length
    `goWitnessSize` gives its items.
  * `scriptSig_length_le_encode`: every input's scriptSig is no longer than
    the transaction's serialization.
  * `goWitnessSize_le_encode`: the Go size of any input's witness is at most
    the serialization's length plus one (the one covers the empty witness of
    an index naming no input).
  * `TxFits.scriptSig_lt`, `TxFits.scriptSig_at`, `TxFits.witness_lt`: under
    `TxFits` every scriptSig is shorter than `2 ^ 31` bytes and every
    witness's Go size plus 50 is below `2 ^ 30`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
namespace TxscriptEngine
namespace Exec

open _root_.BtcLean.Serialize (Codec encodeElems)
open _root_.BtcLean.Packed (encodeElems_uint8)

/-- `wire.MaxBlockPayload`, the largest payload btcd's p2p decoder reads for a
`tx` or `block` message. -/
def maxBlockPayload : Nat := 4000000

/-- The transaction's serialization with its witnesses (the rule's
`Codec.encode`) is at most `maxBlockPayload` bytes. -/
def TxFits (tx : _root_.BtcLean.Tx) : Prop :=
  (Codec.encode tx).length ≤ maxBlockPayload

/-- An element's encoding is no longer than the concatenated encodings of a
list holding it. -/
theorem length_le_encodeElems {α : Type} [Codec α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → (Codec.encode x).length ≤ (encodeElems xs).length
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [encodeElems, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := length_le_encodeElems h; omega

/-- A byte vector's encoding is its CompactSize count followed by its bytes. -/
theorem encode_bytes_length (b : _root_.BtcLean.Serialize.CountedList UInt8) :
    (Codec.encode b).length =
      (_root_.BtcLean.CompactSize.encode (UInt64.ofNat b.val.length)).length + b.val.length := by
  change (_root_.BtcLean.Serialize.encodeCountedList b).length = _
  unfold _root_.BtcLean.Serialize.encodeCountedList
  rw [List.length_append, encodeElems_uint8]

/-- The concatenated encodings of byte vectors have the length of their
CompactSize counts plus their bytes. -/
theorem encodeElems_bytes_length :
    ∀ l : List (_root_.BtcLean.Serialize.CountedList UInt8),
      (encodeElems l).length =
        ((l.map Subtype.val).map fun e =>
          Setup.goVarIntSize e.length + e.length).sum
  | [] => rfl
  | b :: l => by
    simp only [encodeElems, List.length_append, encode_bytes_length, List.map_cons,
      List.sum_cons, encodeElems_bytes_length l]
    rw [Setup.goVarIntSize_eq _ b.property]

/-- A witness stack's encoding has the length `goWitnessSize` gives its
items. -/
theorem encode_witness_length (w : _root_.BtcLean.WitnessStack) :
    (Codec.encode w).length = Setup.goWitnessSize (w.val.map Subtype.val) := by
  change (_root_.BtcLean.Serialize.encodeCountedList w).length = _
  unfold _root_.BtcLean.Serialize.encodeCountedList Setup.goWitnessSize
  rw [List.length_append, encodeElems_bytes_length, List.length_map,
    Setup.goVarIntSize_eq _ w.property]

/-- An input's scriptSig is no longer than the input list's encoding. -/
theorem scriptSig_length_le_inputs {inp : _root_.BtcLean.TxIn}
    (ins : _root_.BtcLean.Serialize.CountedList _root_.BtcLean.TxIn) (h : inp ∈ ins.val) :
    inp.scriptSig.code.val.length ≤ (Codec.encode ins).length := by
  have h1 := length_le_encodeElems (α := _root_.BtcLean.TxIn) h
  have h2 : (Codec.encode ins).length =
      (_root_.BtcLean.CompactSize.encode (UInt64.ofNat ins.val.length)).length +
        (encodeElems ins.val).length := by
    change (_root_.BtcLean.Serialize.encodeCountedList ins).length = _
    unfold _root_.BtcLean.Serialize.encodeCountedList
    rw [List.length_append]
  have h3 : inp.scriptSig.code.val.length ≤ (Codec.encode inp).length := by
    change _ ≤ (Codec.encode inp.prevout ++
      (Codec.encode inp.scriptSig.code ++ Codec.encode inp.sequence)).length
    simp only [List.length_append, encode_bytes_length]
    omega
  omega

/-- Every input's scriptSig is no longer than the transaction's
serialization. -/
theorem scriptSig_length_le_encode (tx : _root_.BtcLean.Tx) {inp : _root_.BtcLean.TxIn}
    (h : inp ∈ tx.body.inputs.val) :
    inp.scriptSig.code.val.length ≤ (Codec.encode tx).length := by
  cases tx with
  | legacy body _ =>
    have := scriptSig_length_le_inputs body.inputs h
    change _ ≤ (Codec.encode body.version ++ (Codec.encode body.inputs ++
      (Codec.encode body.outputs ++ Codec.encode body.lockTime))).length
    simp only [List.length_append]
    omega
  | empty version lockTime => simp [_root_.BtcLean.Tx.body] at h
  | segwit version ins outs lockTime _ =>
    have := scriptSig_length_le_inputs (_root_.BtcLean.segwitInputs ins) h
    change _ ≤ (Codec.encode version ++ 0x00 :: 0x01 ::
      _root_.BtcLean.encodeSegwitBody ins outs lockTime).length
    unfold _root_.BtcLean.encodeSegwitBody
    simp only [List.length_append, List.length_cons]
    omega

/-- The Go size of any input's witness is at most the length of the
transaction's serialization plus one. -/
theorem goWitnessSize_le_encode (tx : _root_.BtcLean.Tx) (i : Nat) :
    Setup.goWitnessSize (tx.inputWitness i) ≤ (Codec.encode tx).length + 1 := by
  have hnil : Setup.goWitnessSize [] = 1 := rfl
  cases tx with
  | legacy body _ => simp only [_root_.BtcLean.Tx.inputWitness, hnil]; omega
  | empty version lockTime => simp only [_root_.BtcLean.Tx.inputWitness, hnil]; omega
  | segwit version ins outs lockTime _ =>
    simp only [_root_.BtcLean.Tx.inputWitness]
    cases hi : ins.val[i]? with
    | none => simp only [Option.map_none, Option.getD_none, hnil]; omega
    | some input =>
      simp only [Option.map_some, Option.getD_some]
      rw [← encode_witness_length]
      have hmem : input.witness ∈ _root_.BtcLean.segwitWitnesses ins := by
        unfold _root_.BtcLean.segwitWitnesses
        exact List.mem_map.mpr ⟨input, List.mem_of_getElem? hi, rfl⟩
      have := length_le_encodeElems hmem
      change _ ≤ (Codec.encode version ++ 0x00 :: 0x01 ::
        _root_.BtcLean.encodeSegwitBody ins outs lockTime).length + 1
      unfold _root_.BtcLean.encodeSegwitBody
      simp only [List.length_append, List.length_cons]
      omega

/-- Under `TxFits`, every input's scriptSig is shorter than `2 ^ 31` bytes. -/
theorem TxFits.scriptSig_lt {tx : _root_.BtcLean.Tx} (hf : TxFits tx)
    {inp : _root_.BtcLean.TxIn} (h : inp ∈ tx.body.inputs.val) :
    inp.scriptSig.code.val.length < 2 ^ 31 := by
  have := scriptSig_length_le_encode tx h
  unfold TxFits maxBlockPayload at hf
  omega

/-- Under `TxFits`, the scriptSig of the input an index names is shorter than
`2 ^ 31` bytes. -/
theorem TxFits.scriptSig_at {tx : _root_.BtcLean.Tx} (hf : TxFits tx) {i : Nat}
    {inp : _root_.BtcLean.TxIn} (h : tx.body.inputs.val[i]? = some inp) :
    inp.scriptSig.code.val.length < 2 ^ 31 :=
  hf.scriptSig_lt (List.mem_of_getElem? h)

/-- Under `TxFits`, the Go size of any input's witness plus 50 is below
`2 ^ 30`. -/
theorem TxFits.witness_lt {tx : _root_.BtcLean.Tx} (hf : TxFits tx) (i : Nat) :
    Setup.goWitnessSize (tx.inputWitness i) + 50 < 2 ^ 30 := by
  have := goWitnessSize_le_encode tx i
  unfold TxFits maxBlockPayload at hf
  omega

end Exec
end TxscriptEngine
end Perennial
