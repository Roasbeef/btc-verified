import TxscriptGooseProof
import Perennial.Golang.Theory
import Txscript.Tokenizer.Table
import Txscript.Stack.SliceInt32

/-!
  # The fork's `ScriptTokenizer` as a Lean tokenizer state

  btcd's `ScriptTokenizer` (`txscript/tokenizer.go`) walks a script one opcode
  at a time. Its struct holds the script slice, the script version, the byte
  offset of the next opcode, the ordinal of the last opcode attempted
  (`opcodePos`, `-1` before the first), a pointer to the opcode table entry of
  the last token, the last token's data slice, and a sticky parse error.

  `TokenizerState` is the Lean side of that struct: the full script bytes, the
  version, the offset (so the unconsumed suffix is `script.drop offset`), the
  ordinal as an integer, the last token as its opcode byte and payload, and
  whether the sticky error is set. `ownTokenizer t st` says the struct at `t`
  represents `st`:

  * every field of the struct at `t` is owned in full, and holds the
    corresponding component (`offset` and `opcodePos` as `int32` words);
  * the script slice is owned read-only and persistently (`↦*□`), as in
    `TxscriptStack.lean`: the tokenizer never writes the script, and the data
    slices it hands out alias it;
  * the `err` field is the nil interface exactly when `failed` is false;
  * `op` points at the opcode table's entry for the last token's opcode byte,
    and `data` holds the last token's payload, read-only; before any token both
    are nil;
  * the opcode table is the fork's (`isOpcodeTable`), so the entry pointer is
    meaningful to `Opcode`;
  * the script is shorter than `2 ^ 31` bytes, the offset lies within it, and
    the ordinal lies between `-1` and the offset. The length bound keeps the
    `int32` offset arithmetic exact; consensus bounds every script far below
    it (a block is at most 4,000,000 weight units).

  The opcode table is the one part of the package state the snapshot does not
  contain: Goose's package initialiser is dropped (see `Table.lean`), so
  `isOpcodeTable` is a hypothesis on the heap, transcribed from `opcode.go`,
  and holds persistently once the package is initialised. Entry names are
  left arbitrary; only error strings read them.

  Checked claims: none in this module beyond the struct points-to instances;
  it fixes the representation the tokenizer triples share.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.btcsuite.btcd.txscript.v2

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

section opcode
variable [opcode.TypeAssumptions]

/-- An `opcode` struct is its three fields, laid out by `structFieldRef`. -/
noncomputable instance opcode_typed_pointsto :
    TypedPointsto (GF := GF) github_com.btcsuite.btcd.txscript.v2.opcode where
  typedPointstoDef l v dq := iprop(
    "value" ∷ typedPointsto (structFieldRef opcode go!"value" l) v.value' dq ∗
    "name" ∷ typedPointsto (structFieldRef opcode go!"name" l) v.name' dq ∗
    "length" ∷ typedPointsto (structFieldRef opcode go!"length" l) v.length' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- Goose's value typing of the `opcode` struct. -/
noncomputable instance opcode_into_val_typed :
    IntoValTypedUnderlying (GF := GF) github_com.btcsuite.btcd.txscript.v2.opcode
      github_com.btcsuite.btcd.txscript.v2.opcode.underlying := by
  solve_into_val_typed_struct

end opcode

section tokenizer
variable [ScriptTokenizer.TypeAssumptions]

/-- A `ScriptTokenizer` struct is its seven fields, laid out by `structFieldRef`. -/
noncomputable instance ScriptTokenizer_typed_pointsto :
    TypedPointsto (GF := GF) github_com.btcsuite.btcd.txscript.v2.ScriptTokenizer where
  typedPointstoDef l v dq := iprop(
    "script" ∷ typedPointsto (structFieldRef ScriptTokenizer go!"script" l) v.script' dq ∗
    "version" ∷ typedPointsto (structFieldRef ScriptTokenizer go!"version" l) v.version' dq ∗
    "offset" ∷ typedPointsto (structFieldRef ScriptTokenizer go!"offset" l) v.offset' dq ∗
    "opcodePos" ∷ typedPointsto (structFieldRef ScriptTokenizer go!"opcodePos" l) v.opcodePos' dq ∗
    "op" ∷ typedPointsto (structFieldRef ScriptTokenizer go!"op" l) v.op' dq ∗
    "data" ∷ typedPointsto (structFieldRef ScriptTokenizer go!"data" l) v.data' dq ∗
    "err" ∷ typedPointsto (structFieldRef ScriptTokenizer go!"err" l) v.err' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- Goose's value typing of the `ScriptTokenizer` struct. -/
noncomputable instance ScriptTokenizer_into_val_typed :
    IntoValTypedUnderlying (GF := GF) github_com.btcsuite.btcd.txscript.v2.ScriptTokenizer
      github_com.btcsuite.btcd.txscript.v2.ScriptTokenizer.underlying := by
  solve_into_val_typed_struct

end tokenizer

end
end github_com.btcsuite.btcd.txscript.v2

namespace TxscriptTokenizer
open github_com.btcsuite.btcd

/-- Two machine words built from integers in `[0, 2 ^ 63)` are equal exactly
when the integers are. -/
theorem W64_inj (a c : Int) (ha : 0 ≤ a ∧ a < 2 ^ 63) (hc : 0 ≤ c ∧ c < 2 ^ 63) :
    W64 a = W64 c ↔ a = c := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [W64, BitVec.toNat_ofInt] at this
    omega
  · rintro rfl; rfl

/-- A machine word built from an integer in the signed range has that signed value. -/
theorem sint_W64 (z : Int) (h : -2 ^ 63 ≤ z ∧ z < 2 ^ 63) : sint.Z (W64 z) = z := by
  simp only [sint.Z, W64, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

/-- A 32-bit word built from an integer in the signed range has that signed value. -/
theorem sint_W32 (z : Int) (h : -2 ^ 31 ≤ z ∧ z < 2 ^ 31) : sint.Z (W32 z) = z := by
  simp only [sint.Z, W32, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

/-- Go-semantics assumption completing `SliceInt32Semantics`
(`Txscript/Stack/SliceInt32.lean`) with the one shape it lacks: a slice
expression `s[low:high]` with an `int32` low bound and an `int` high bound,
which Goose emits for the fork's `t.script[t.offset:]` and
`t.script[t.offset+1:]` (the high bound is `len(s)`). It behaves as Perennial's
`slice_slice_step_pure` on the low bound sign-extended to `int`, the Go
specification's rule. Like `SliceInt32Semantics` it only gives behaviour to an
instruction Perennial leaves stuck; both go away once the snapshot moves to
fork commit `c0e786e`, which makes these bounds `int`. -/
class SliceInt32LowSemantics [GooseExts] [GoLocalContext] [GoGlobalContext]
    [GoSemanticsFunctions] : Prop where
  /-- `s[low:high]` with an `int32` low bound and an `int` high bound. -/
  slice_int32_int (elem_type : go.GoType) (s : GoSlice) (low : w32) (high : w64) {V : Type}
    {zv : ZeroVal V} [TypeRepr elem_type V] :
    ⟦Slice (go.SliceType elem_type), (#s, #low, #high)⟧ ⤳[under]
    (if 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ sint.Z s.cap then
       #(slice.slice s V (W64 (sint.Z low)) high)
     else Panic "slice bounds out of range")

attribute [instance] SliceInt32LowSemantics.slice_int32_int

/-- The `SliceInt32Semantics` step for an `int` low and an `int32` high bound,
with the sign extension of the high bound simplified away (an `int32` value
is always an `int` value). Preferred over the original, so the tokenizer
proofs see the simpler bound. -/
instance (priority := high + 1) instSliceIntInt32Simplified [GooseExts] [GoLocalContext]
    [GoGlobalContext] [GoSemanticsFunctions] [SliceInt32Semantics]
    (elem_type : go.GoType) (s : GoSlice) (low : w64) (high : w32) {V : Type}
    {zv : ZeroVal V} [TypeRepr elem_type V] :
    ⟦Slice (go.SliceType elem_type), (#s, #low, #high)⟧ ⤳[under]
    (if 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ sint.Z s.cap then
       #(slice.slice s V low (W64 (sint.Z high)))
     else Panic "slice bounds out of range") := by
  have h : sint.Z (W64 (sint.Z high)) = sint.Z high := by word
  have := SliceInt32Semantics.slice_int_int32 elem_type s low high (V := V)
  rw [h] at this
  exact this

/-- The Lean-side state of a `ScriptTokenizer`. -/
structure TokenizerState where
  /-- The whole script, as Go bytes. -/
  script : List w8
  /-- The script version passed to `MakeScriptTokenizer`. -/
  version : w16
  /-- The number of script bytes already consumed; the next opcode is at this offset. -/
  offset : Nat
  /-- The ordinal of the last opcode attempted, `-1` before the first. -/
  position : Int
  /-- The opcode byte and payload of the last successfully parsed token, if any. -/
  last : Option (w8 × List w8)
  /-- Whether the sticky parse error is set. -/
  failed : Bool

/-- The unconsumed suffix of the script. -/
def TokenizerState.remaining (st : TokenizerState) : List w8 := st.script.drop st.offset

/-- The payload of the last token, empty before any token. -/
def TokenizerState.lastData (st : TokenizerState) : List w8 :=
  match st.last with
  | none => []
  | some (_, d) => d

/-- The state `MakeScriptTokenizer` returns: nothing consumed, no token, and
the sticky error set exactly for a non-zero version. -/
def TokenizerState.init (version : w16) (script : List w8) : TokenizerState :=
  ⟨script, version, 0, -1, none, decide (version ≠ 0)⟩

/-- One `Next` on the Lean side. It returns false and changes nothing when the
sticky error is set or nothing remains. Otherwise it counts one more opcode
and reads one token with `Token.read`: on success it returns true and moves
past the token, recording its opcode and payload; on a truncated push it
returns false and sets the sticky error, leaving the offset and last token. -/
def TokenizerState.next (st : TokenizerState) : Bool × TokenizerState :=
  if st.failed then (false, st) else
  match st.remaining with
  | [] => (false, st)
  | op :: rest =>
    match BtcVerified.Script.Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) with
    | some (tok, rest') =>
      (true, { st with offset := st.script.length - rest'.length, position := st.position + 1,
                       last := some (op, tok.data.map UInt8.toBitVec) })
    | none => (false, { st with position := st.position + 1, failed := true })

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- Go-library assumption: `binary.LittleEndian.Uint16(b)` on a slice holding
exactly two bytes `bs` returns their little-endian value and leaves the slice
unchanged. The snapshot calls it through the global `LittleEndian` (the
pointer method that loads the global and calls the value method). Perennial
proves this shape for `Uint32` and `Uint64` (`wp_LittleEndian_Uint32_of` in
`Perennial/Proof/encoding/binary/PtrMethods.lean`) but not for `Uint16`, and
that proof module is not among the prebuilt packages here, so both widths are
hypotheses of the tokenizer triples. -/
def LittleEndianUint16Spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac), bs.length = 2 →
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (Val ((globalAddr encoding.binary.LittleEndian) @!!
        go.GoType.PointerType encoding.binary.littleEndian.ty @!! go!"Uint16")) (Val #b))
    {{ RET #(BitVec.ofNat 16 (LittleEndian.combine bs)); b ↦*{dq} bs }}

/-- Go-library assumption: `binary.LittleEndian.Uint32(b)` on a slice holding
exactly four bytes `bs` returns their little-endian value and leaves the slice
unchanged; see `LittleEndianUint16Spec`. -/
def LittleEndianUint32Spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac), bs.length = 4 →
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (Val ((globalAddr encoding.binary.LittleEndian) @!!
        go.GoType.PointerType encoding.binary.littleEndian.ty @!! go!"Uint32")) (Val #b))
    {{ RET #(BitVec.ofNat 32 (LittleEndian.combine bs)); b ↦*{dq} bs }}

/-- The fork's opcode table with entry names `names`: entry `i` has value `i`
and the `length` metadata `opcodeLength i` transcribed from `opcode.go`. -/
noncomputable def opcodeTableVal (names : Nat → GoString) : GoArray txscript.v2.opcode 256 :=
  array.mk 256 ((List.range 256).map fun (i : Nat) =>
    txscript.v2.opcode.mk (W8 i) (names i) (W64 (opcodeLength i)))

variable [txscript.v2.opcode.TypeAssumptions]

/-- The package-initialised opcode table: `opcodeArrayRef` holds `tbl`, and the
array at `tbl` is the fork's opcode table for some entry names. Both read-only. -/
noncomputable def isOpcodeTable (tbl : Loc) : IProp GF :=
  iprop(∃ names : Nat → GoString,
    globalAddr txscript.v2.opcodeArrayRef ↦□ tbl ∗
    typedPointsto tbl (opcodeTableVal names) DFrac.discard)

/-- The opcode table assertion is persistent. -/
instance instPersistentIsOpcodeTable (tbl : Loc) : Persistent (isOpcodeTable (GF := GF) tbl) := by
  unfold isOpcodeTable; infer_instance

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- Entry `i` of the table value is the opcode with value `i` and `length`
metadata `opcodeLength i`. -/
theorem opcodeTableVal_lookup (names : Nat → GoString) (b : w8) :
    (opcodeTableVal names).arr[(uint.Z b).toNat]? =
      some (txscript.v2.opcode.mk b (names b.toNat) (W64 (opcodeLength b.toNat))) := by
  have hb := b.isLt
  have hz : (uint.Z b).toNat = b.toNat := by simp [uint.Z]
  simp only [opcodeTableVal, hz, List.getElem?_map, List.getElem?_range hb, Option.map_some]
  congr
  apply BitVec.eq_of_toNat_eq
  simp [W8]

omit [txscript.v2.opcode.TypeAssumptions] in
/-- The opcode table gives read-only access to the global `opcodeArrayRef` and
to the fields of the entry for any byte `b`: its value is `b` and its `length`
is `opcodeLength b`. -/
theorem isOpcodeTable_entry (tbl : Loc) (b : w8) :
    isOpcodeTable (GF := GF) tbl ⊢
      ∃ name : GoString, globalAddr txscript.v2.opcodeArrayRef ↦□ tbl ∗
        structFieldRef txscript.v2.opcode go!"value"
          (arrayIndexRef txscript.v2.opcode (uint.Z b) tbl) ↦□ b ∗
        structFieldRef txscript.v2.opcode go!"name"
          (arrayIndexRef txscript.v2.opcode (uint.Z b) tbl) ↦□ name ∗
        structFieldRef txscript.v2.opcode go!"length"
          (arrayIndexRef txscript.v2.opcode (uint.Z b) tbl) ↦□ W64 (opcodeLength b.toNat) := by
  unfold isOpcodeTable
  iintro ⟨%names, #Hglob, #Harr⟩
  icases array_acc tbl (uint.Z b) DFrac.discard 256 (opcodeTableVal names) _
    (by simp [uint.Z]) (opcodeTableVal_lookup names b) $$ Harr with ⟨Hentry, -⟩
  iStructNamed Hentry
  iexists names b.toNat
  iframe Hglob value name length

omit [txscript.v2.opcode.TypeAssumptions] in
/-- A read-only slice gives read-only ownership of any in-bounds subslice: the
elements from `low` up to `high`. -/
theorem ownSlice_slice_discard (s : GoSlice) (vs : List w8) (low high : w64)
    (hb : 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ sint.Z s.len) :
    (s ↦*□ vs : IProp GF) ⊢
      slice.slice s w8 low high ↦*□ subslice (sint.nat low) (sint.nat high) vs := by
  iintro #H
  icases (ownSlice_slice low high s DFrac.discard vs hb).1 $$ H with ⟨-, H2, -⟩
  iexact H2

/-- A read-only slice gives read-only ownership of the elements from `low` to
`high`, for in-bounds natural-number indices. -/
theorem ownSlice_slice_nat (s : GoSlice) (vs : List w8) (low high : Nat)
    (hb : low ≤ high ∧ high ≤ vs.length) (hlen : vs.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len)
    (hsmall : vs.length < 2 ^ 63) :
    (s ↦*□ vs : IProp GF) ⊢
      slice.slice s w8 (W64 low) (W64 high) ↦*□ (vs.drop low).take (high - low) := by
  have hl : sint.Z (W64 (low : Int)) = low := sint_W64 _ ⟨by omega, by omega⟩
  have hh : sint.Z (W64 (high : Int)) = high := sint_W64 _ ⟨by omega, by omega⟩
  have hn : sint.nat s.len = (sint.Z s.len).toNat := rfl
  have e1 : sint.nat (W64 (low : Int)) = low := by
    change (sint.Z (W64 (low : Int))).toNat = low; omega
  have e2 : sint.nat (W64 (high : Int)) = high := by
    change (sint.Z (W64 (high : Int))).toNat = high; omega
  have e : (vs.drop low).take (high - low) =
      subslice (sint.nat (W64 (low : Int))) (sint.nat (W64 (high : Int))) vs := by
    rw [e1, e2, subslice, List.drop_take]
  rw [e]
  exact ownSlice_slice_discard s vs (W64 low) (W64 high) ⟨by omega, by omega, by omega⟩

/-- The `op` and `data` fields for the last token: both nil before any token;
afterwards `op` is the table entry of its opcode byte and `data` holds its
payload, read-only. -/
noncomputable def ownLastToken (tbl op : Loc) (data : GoSlice) (last : Option (w8 × List w8)) :
    IProp GF :=
  match last with
  | none => iprop(⌜op = null ∧ data = slice.nil⌝)
  | some (b, bytes) => iprop(⌜op = arrayIndexRef txscript.v2.opcode (uint.Z b) tbl⌝ ∗
      (data ↦*□ bytes : IProp GF))

variable [txscript.v2.ScriptTokenizer.TypeAssumptions]

local notation "tokField" => structFieldRef txscript.v2.ScriptTokenizer

/-- The pure side conditions of a represented tokenizer: `err` is nil exactly
when no error is recorded, the script is shorter than `2 ^ 31` bytes, the
offset lies within it, and the ordinal lies between `-1` and the offset, below
it while no error is recorded (each parsed token consumes a byte; a failed
parse counts an opcode without consuming one). -/
def TokenizerState.WellFormed (st : TokenizerState) (err : GoInterface) : Prop :=
  (err = interface.nil ↔ st.failed = false) ∧ st.script.length < 2 ^ 31 ∧
    st.offset ≤ st.script.length ∧ -1 ≤ st.position ∧ st.position ≤ st.offset ∧
    (st.failed = false → st.position < st.offset)

/-- The `ScriptTokenizer` at `t` represents `st`; see the module header. -/
noncomputable def ownTokenizer (t : Loc) (st : TokenizerState) : IProp GF :=
  iprop(∃ (sl : GoSlice) (tbl op : Loc) (data : GoSlice) (err : GoInterface),
    isOpcodeTable tbl ∗
    tokField go!"script" t ↦ sl ∗ sl ↦*□ st.script ∗
    tokField go!"version" t ↦ st.version ∗
    tokField go!"offset" t ↦ W32 st.offset ∗
    tokField go!"opcodePos" t ↦ W32 st.position ∗
    tokField go!"op" t ↦ op ∗
    tokField go!"data" t ↦ data ∗
    tokField go!"err" t ↦ err ∗
    ownLastToken tbl op data st.last ∗
    ⌜st.WellFormed err⌝)

end heap

end TxscriptTokenizer
end Perennial
