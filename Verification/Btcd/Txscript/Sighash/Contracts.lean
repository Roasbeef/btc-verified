import Txscript.Sighash.Repr

/-!
  # The trusted contracts of the signature-hash code

  The fork's `sighash.go` and `hashcache.go` serialize transaction data into
  writers and hash it. Their own bodies are in the snapshot and are proved in
  the neighbouring files; what they call falls into three groups, and this
  file states, for each callee the proofs cannot follow, a contract: a
  Texan triple about the callee, stated against the repository's `Codec`
  encoders and `Sha256.sha256`. `SighashContracts` bundles them so that a
  theorem takes one parameter. Nothing here is an `axiom`; every contract is a
  hypothesis, and every one is an addition to the trusted set of the Script
  proofs (alongside `ScriptCryptoContracts`, whose `Sum256Contract` and
  `ChainhashTaggedHashContract` the sighash proofs also use).

  ## Writers

  An `io.Writer` is an interface value; the code calls only its `Write`
  method. `writeSpec ii S` says that the writer `ii` accumulates bytes in a
  state `S bs` (the bytes written so far): `Write(p)` appends `p`'s bytes,
  returns `(len(p), nil)` and gives `p` back. The proofs never look inside
  `S`, so every serialization helper is specified for *any* writer, and holds
  for the two writers the code uses: a `*bytes.Buffer` (`S = ownBuffer l`,
  `buffer_writeSpec`) and a SHA-256 digest (`S = digest ii`, from
  `Sha256NewContract`). Neither ever fails, so every contract below assumes
  writes succeed, and a helper's error result is always `nil`.

  ## Group 1: Go standard library functions Perennial proves but does not
  build here

  * `bytes.Buffer.Write`, `.WriteByte`, `.Bytes`: Perennial proves exactly
    these specs (`Perennial/Proof/bytes/Buffer__Write.lean`, `…WriteByte`,
    `…Bytes`) about the predicate `ownBuffer`, which is copied here
    verbatim. Those proofs are not built in the shared package directory, so
    the specs are restated (`BufferWriteContract`, `BufferWriteByteContract`,
    `BufferBytesContract`), as `Txscript/Crypto` restates `Sum256`.

  ## Group 2: Go standard library functions Perennial does not translate

  * `crypto/sha256.New()` and the `hash.Hash` methods `Write` and
    `Sum(nil)` (`Sha256NewContract`, `DigestSumNilContract`): the digest
    object is opaque, so its state is an abstract predicate `digest ii bs`
    (a field of `SighashContracts`) meaning "the digest `ii` has absorbed
    `bs`"; `Write` appends to it and `Sum(nil)` returns a fresh slice holding
    `Sha256.sha256 bs`.
  * `encoding/binary.Write(w, binary.LittleEndian, x)` for the four
    fixed-size types the code passes (`uint32`, `int32`, `int64` and the
    named `SigHashType`, which Go encodes through reflection): writes `x`'s
    little-endian bytes (`BinaryWriteContract`). Its Perennial translation
    goes through `reflect`, which is not modelled.
  * `chainhash.DoubleHashRaw(serialize)`: its body is in the snapshot, but it
    calls `sha256.New()` and the `hash.Hash` methods (twice, with a `Sum`
    into a reused buffer), so it is assumed whole (`DoubleHashRawContract`),
    as `Txscript/Crypto` assumes `chainhash.TaggedHash`: it calls
    `serialize` once with a fresh writer and returns `sha256d` of the bytes
    `serialize` wrote. The contract is higher order: `serialize` must work
    for *every* writer, which is how the closures in `sighash.go` are
    written.

  ## Group 3: `wire/v2` workers and the free list

  The snapshot keeps the wrappers `WriteTxOut`, `WriteOutPoint` and
  `WriteVarBytes`, which borrow an 8-byte
  scratch buffer from the package's `binarySerializer` free list, call a
  `…Buf` worker and return the buffer in a `defer`. The snapshot also
  translates the three workers and `WriteVarIntBuf`, and `StdWire.lean`
  proves their contracts from the bodies; the free list is not translated.
  The contracts, checked against the `wire/v2` v2.0.0 source (`common.go`,
  `msgtx.go`):

  * `binaryFreeList.Borrow` returns a slice of 8 bytes the caller owns;
    `Return` takes it back (`BorrowContract`, `ReturnContract`).
  * `WriteTxOutBuf`: `PutUint64(buf, uint64(to.Value))`, `w.Write(buf)`,
    then `WriteVarBytesBuf(w, pver, to.PkScript, buf)`: the output's wire
    encoding (`Codec.encode out`).
  * `writeOutPointBuf`: `w.Write(op.Hash[:])`, then the index's four bytes:
    `Codec.encode op`.
  * `WriteVarBytesBuf`: `WriteVarIntBuf(w, pver, uint64(len(bytes)), buf)`
    then `w.Write(bytes)`: CompactSize length and bytes
    (`Sighash.serializeScriptCode`).
  * `MsgTx.SerializeNoWitness(w)`, that is `BtcEncode(w, 0, BaseEncoding)`
    (the wrapper is in the snapshot, but passes the opaque constant
    `BaseEncoding`, which the WP tactics cannot step, so the contract is on
    the wrapper): with `BaseEncoding` the witness test is short-circuited, so it writes the version, the input
    count, each input (`writeTxInBuf`: outpoint, `SignatureScript` as var
    bytes, sequence), the output count, each output, and the lock time: the
    witness-free encoding `Codec.encode body` of the represented `TxBody`.
    It does not read the inputs' `Witness` fields.

  All four are stated for any writer, any fraction of the struct memory, and
  scripts owned read-only, and give everything back.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash
noncomputable section

open TxscriptCrypto _root_.BtcLean _root_.BtcLean.Serialize

/-- Which fixed-size values the sighash code passes to `binary.Write`, and the
bytes Go writes for each: the little-endian encoding of the 32 or 64 bits. -/
inductive BinaryWriteData [GooseExts] [GoGlobalContext] : GoInterface → List w8 → Prop where
  /-- A `uint32`: its four bytes, low first. -/
  | uint32 (x : w32) :
      BinaryWriteData (interface.mkOk go.uint32 #x) (ofU8 (Codec.encode (UInt32.ofBitVec x)))
  /-- An `int32`: the four bytes of its bit pattern, low first. -/
  | int32 (x : w32) :
      BinaryWriteData (interface.mkOk go.int32 #x) (ofU8 (Codec.encode (UInt32.ofBitVec x)))
  /-- An `int64`: the eight bytes of its bit pattern, low first. -/
  | int64 (x : w64) :
      BinaryWriteData (interface.mkOk go.int64 #x) (ofU8 (Codec.encode (UInt64.ofBitVec x)))
  /-- A `SigHashType` (`uint32` underneath): its four bytes, low first. -/
  | sigHashType (x : w32) :
      BinaryWriteData (interface.mkOk txscript.v2.SigHashType.ty #x)
        (ofU8 (Codec.encode (UInt32.ofBitVec x)))

/-- Whether a script is a version-0 pay-to-witness-pubkey-hash program:
`OP_0 OP_DATA_20` and 20 bytes. -/
def isP2WPKHProgram [GooseExts] (s : List w8) : Bool :=
  s.length == 22 && s[0]? == some (W8 0) && s[1]? == some (W8 0x14)

/-- Whether a script is a version-1 (Taproot) witness program: `OP_1
OP_DATA_32` and 32 bytes. -/
def isP2TRProgram [GooseExts] (s : List w8) : Bool :=
  s.length == 34 && s[0]? == some (W8 0x51) && s[1]? == some (W8 0x20)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]

/-! ### Writers -/

/-- The writer `ii` accumulates bytes in the state `S`: called with the state
`S bs` and a slice of bytes `d` (at any fraction), `Write` appends `d`,
returns `(len(d), nil)` and gives the slice back. Persistent, since a writer
is called any number of times. -/
def writeSpec (ii : GoInterfaceOk) (S : List w8 → IProp GF) : IProp GF :=
  iprop(□ ∀ (bs d : List w8) (sl : GoSlice) (dq : DFrac) (Φ : val → IProp GF),
    S bs -∗ sl ↦*{dq} d -∗
    ▷ (S (bs ++ d) -∗ sl ↦*{dq} d -∗ Φ (PairV #(W64 (d.length : Int)) #interface.nil)) -∗
    WP (App (Val #(methods ii.ty go!"Write" ii.v)) (Val #sl)) {{ Φ }})

instance writeSpec_persistent (ii : GoInterfaceOk) (S : List w8 → IProp GF) :
    Persistent (writeSpec GF ii S) := by
  unfold writeSpec; infer_instance

variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]

/-- **The `*bytes.Buffer` at `l` holds the unread bytes `bs`** (exclusive):
Perennial's `bytes.ownBuffer` (`Perennial/Proof/bytes/BufferBasics.lean`),
copied verbatim. Its slice `buf` holds `all` with its spare capacity, the read
offset `off` is within it, and `bs = all[off:]`. -/
def ownBuffer (l : Loc) (bs : List w8) : IProp GF :=
  iprop(∃ (b : bytes.Buffer) (all : List w8), l ↦ b ∗ b.buf' ↦* all ∗
    ownSliceCap w8 b.buf' (DFrac.own 1) ∗
    ⌜0 ≤ sint.Z b.off' ∧ sint.nat b.off' ≤ all.length ∧ bs = all.drop (sint.nat b.off')⌝)

/-! ### Group 1: `bytes.Buffer` (proved in Perennial, restated) -/

/-- `b.Write(p)` appends `p`'s bytes to the buffer and returns `(len(p), nil)`;
Perennial's `bytes.Buffer.Write.spec`. -/
def BufferWriteContract : Prop :=
  ∀ (l : Loc) (bs : List w8) (p : GoSlice) (dq : DFrac) (d : List w8),
    {{ ownBuffer GF l bs ∗ p ↦*{dq} d }}
      (App (Val (l @!! go.GoType.PointerType bytes.Buffer.ty @!! go!"Write")) (Val #p))
    {{ RET (PairV #(W64 (d.length : Int)) #interface.nil);
        ownBuffer GF l (bs ++ d) ∗ p ↦*{dq} d }}

/-- `b.WriteByte(c)` appends `c` and returns `nil`; Perennial's
`bytes.Buffer.WriteByte.spec`. -/
def BufferWriteByteContract : Prop :=
  ∀ (l : Loc) (bs : List w8) (c : w8),
    {{ ownBuffer GF l bs }}
      (App (Val (l @!! go.GoType.PointerType bytes.Buffer.ty @!! go!"WriteByte")) (Val #c))
    {{ RET #interface.nil; ownBuffer GF l (bs ++ [c]) }}

/-- `b.Bytes()` returns a slice of the unread bytes, aliasing the buffer: the
buffer is given up for the slice and comes back with the slice; Perennial's
`bytes.Buffer.Bytes.spec`. -/
def BufferBytesContract : Prop :=
  ∀ (l : Loc) (bs : List w8),
    {{ ownBuffer GF l bs }}
      (App (Val (l @!! go.GoType.PointerType bytes.Buffer.ty @!! go!"Bytes")) (Val #()))
    {{ (s : GoSlice), RET #s; s ↦* bs ∗ (∀ bs' : List w8, s ↦* bs' -∗ ownBuffer GF l bs') }}

/-! ### Group 2: the SHA-256 digest object, `binary.Write`, `DoubleHashRaw` -/

/-- `sha256.New()` returns a digest `ii` (a `hash.Hash` interface value) that
has absorbed nothing, and `ii` is a writer whose state is `digest ii`.

Cross-check. Go (`crypto/sha256`): `New` returns a fresh `*sha256.Digest`
reset to the initial state; `Write` absorbs the bytes and never fails. Not
translated by Perennial (only `Sum256` is, as a trusted primitive). -/
def Sha256NewContract (digest : GoInterfaceOk → List w8 → IProp GF) : Prop :=
  {{ (True : IProp GF) }}
    (App (Val #(functions crypto.sha256.New [])) (Val #()))
  {{ (ii : GoInterfaceOk), RET #(interface.ok ii); digest ii [] ∗ writeSpec GF ii (digest ii) }}

/-- `h.Sum(nil)` of a digest that has absorbed `bs` returns a fresh slice
holding `SHA-256(bs)` and leaves the digest unchanged.

Cross-check. Go: `Sum(b)` appends the digest of the state so far to `b`
without changing the state; with `b = nil` the result is a new 32-byte
slice. -/
def DigestSumNilContract (digest : GoInterfaceOk → List w8 → IProp GF) : Prop :=
  ∀ (ii : GoInterfaceOk) (bs : List w8),
    {{ digest ii bs }}
      (App (Val #(methods ii.ty go!"Sum" ii.v)) (Val #slice.nil))
    {{ (r : GoSlice), RET #r; r ↦* ofU8 (Sha256.sha256 (toU8 bs)) ∗ digest ii bs }}

/-- `binary.Write(w, binary.LittleEndian, data)` for a `data` of one of the
fixed-size types the sighash code passes writes `data`'s little-endian bytes
to the writer and returns `nil`. The byte order argument is the
`littleEndian` value converted to `ByteOrder`.

Cross-check. Go (`encoding/binary`): for `uint32`, `int32` and `int64`
`intDataSize` gives 4, 4, 8 and `encodeFast` writes the value with
`order.PutUint32`/`PutUint64`; a named type (`SigHashType`) goes through
`reflect.Indirect`, `dataSize` (4) and `encoder.value`, which writes the
same four bytes; then one `w.Write` of the buffer. -/
def BinaryWriteContract : Prop :=
  ∀ (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (le : encoding.binary.littleEndian) (data : GoInterface) (enc : List w8),
    BinaryWriteData data enc →
    {{ writeSpec GF ii S ∗ S bs }}
      (App (App (App (Val #(functions encoding.binary.Write [])) (Val #(interface.ok ii)))
        (Val #(interface.mkOk encoding.binary.littleEndian.ty #le))) (Val #data))
    {{ RET #interface.nil; S (bs ++ enc) }}

/-- `chainhash.DoubleHashRaw(serialize)` calls `serialize` once, with a fresh
writer, and returns `SHA-256(SHA-256(bs))` of the bytes `bs` it wrote; the
error `serialize` returns is ignored.

The closure is specified for every writer: given any writer `ii` with state
`S` holding nothing, and the resource `P`, it returns with the writer holding
some `bs` and `Q bs`. The result is the double hash of that `bs`.

Cross-check. Go (`chainhash/hashfuncs.go`): `h := sha256.New();
_ = serialize(h); buf := make([]byte, 0, HashSize); first := h.Sum(buf);
h.Reset(); h.Write(first); res := h.Sum(buf); return *(*Hash)(res)`. -/
def DoubleHashRawContract : Prop :=
  ∀ (serialize : val) (P : IProp GF) (Q : List w8 → IProp GF),
    {{ P ∗ (∀ (ii : GoInterfaceOk) (S : List w8 → IProp GF), writeSpec GF ii S -∗ S [] -∗ P -∗
        WP (App (Val serialize) (Val #(interface.ok ii)))
          {{ v, ∃ (bs : List w8) (err : GoInterface), ⌜v = #err⌝ ∗ S bs ∗ Q bs }}) }}
      (App (Val #(functions chainhash.v2.DoubleHashRaw [])) (Val serialize))
    {{ (bs : List w8), RET #(array.mk 32 (ofU8 (Sha256.sha256d (toU8 bs))) : chainhash.v2.Hash);
        Q bs }}

/-! ### Group 3: the `wire/v2` workers and the free list -/

/-- `binarySerializer.Borrow()` returns an 8-byte slice the caller owns. -/
def BorrowContract : Prop :=
  {{ (True : IProp GF) }}
    (App (Val #(methods (go.GoType.PointerType wire.v2.binaryFreeList.ty) go!"Borrow"
      #(globalAddr wire.v2.binarySerializer))) (Val #()))
  {{ (buf : GoSlice) (scratch : List w8), RET #buf; buf ↦* scratch ∗ ⌜scratch.length = 8⌝ }}

/-- `binarySerializer.Return(buf)` takes the slice back. -/
def ReturnContract : Prop :=
  ∀ (buf : GoSlice) (scratch : List w8),
    {{ (buf ↦* scratch : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType wire.v2.binaryFreeList.ty) go!"Return"
        #(globalAddr wire.v2.binarySerializer))) (Val #buf))
    {{ RET #(); True }}

variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]

/-- `WriteTxOutBuf(w, pver, version, to, buf)` with an 8-byte scratch `buf`
writes the wire encoding of the output `to` points to and returns `nil`. -/
def WriteTxOutBufContract : Prop :=
  ∀ (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8) (pver : w32) (ver : w32)
    (pto : Loc) (out : _root_.BtcLean.TxOut) (q : DFrac) (buf : GoSlice) (scratch : List w8),
    scratch.length = 8 →
    {{ writeSpec GF ii S ∗ S bs ∗ txOutAt (GF := GF) q pto out ∗ buf ↦* scratch }}
      (App (App (App (App (App (Val #(functions wire.v2.WriteTxOutBuf []))
        (Val #(interface.ok ii))) (Val #pver)) (Val #ver)) (Val #pto)) (Val #buf))
    {{ RET #interface.nil; S (bs ++ ofU8 (Codec.encode out)) ∗ txOutAt (GF := GF) q pto out ∗
        ∃ scratch' : List w8, buf ↦* scratch' ∗ ⌜scratch'.length = 8⌝ }}

/-- `writeOutPointBuf(w, pver, version, op, buf)` with an 8-byte scratch `buf`
writes the wire encoding of the outpoint `op` points to and returns `nil`. -/
def WriteOutPointBufContract : Prop :=
  ∀ (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8) (pver : w32) (ver : w32)
    (op : Loc) (v : wire.v2.OutPoint) (lop : _root_.BtcLean.OutPoint) (q : DFrac)
    (buf : GoSlice) (scratch : List w8),
    scratch.length = 8 → OutPointRel v lop →
    {{ writeSpec GF ii S ∗ S bs ∗ op ↦{q} v ∗ buf ↦* scratch }}
      (App (App (App (App (App (Val #(functions wire.v2.writeOutPointBuf []))
        (Val #(interface.ok ii))) (Val #pver)) (Val #ver)) (Val #op)) (Val #buf))
    {{ RET #interface.nil; S (bs ++ ofU8 (Codec.encode lop)) ∗ op ↦{q} v ∗
        ∃ scratch' : List w8, buf ↦* scratch' ∗ ⌜scratch'.length = 8⌝ }}

/-- `WriteVarBytesBuf(w, pver, bytes, buf)` with an 8-byte scratch `buf`
writes the CompactSize length of `bytes` and the bytes, and returns `nil`. -/
def WriteVarBytesBufContract : Prop :=
  ∀ (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8) (pver : w32)
    (sl : GoSlice) (d : List w8) (dq : DFrac) (buf : GoSlice) (scratch : List w8),
    scratch.length = 8 →
    {{ writeSpec GF ii S ∗ S bs ∗ sl ↦*{dq} d ∗ buf ↦* scratch }}
      (App (App (App (App (Val #(functions wire.v2.WriteVarBytesBuf []))
        (Val #(interface.ok ii))) (Val #pver)) (Val #sl)) (Val #buf))
    {{ RET #interface.nil; S (bs ++ ofU8 (_root_.BtcLean.Script.Sighash.serializeScriptCode
          (toU8 d))) ∗ sl ↦*{dq} d ∗
        ∃ scratch' : List w8, buf ↦* scratch' ∗ ⌜scratch'.length = 8⌝ }}

/-- `msg.SerializeNoWitness(w)`, that is `msg.BtcEncode(w, 0, BaseEncoding)`,
writes the witness-free encoding of the transaction body `msg` represents and
returns `nil`. Stated for the method itself; `StdSerialize.lean` proves it
from the translated bodies of `SerializeNoWitness`, `BtcEncode`,
`btcEncode` and `writeTxInBuf` (`serializeNoWitnessContract_of`). -/
def SerializeNoWitnessContract : Prop :=
  ∀ (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (m : Loc) (body : _root_.BtcLean.TxBody) (q : DFrac),
    {{ writeSpec GF ii S ∗ S bs ∗ msgTxBodyAt (GF := GF) q m body }}
      (App (Val (m @!! go.GoType.PointerType wire.v2.MsgTx.ty @!! go!"SerializeNoWitness"))
        (Val #(interface.ok ii)))
    {{ RET #interface.nil; S (bs ++ ofU8 (Codec.encode body)) ∗ msgTxBodyAt (GF := GF) q m body }}

/-! ### Group 4: `txscript/standard.go` helpers

The script template matchers of `standard.go` that `script.go`
(`IsPayToTaproot`) and `sighash.go` call. They are byte comparisons, stated
here against `isP2WPKHProgram` and `isP2TRProgram`. The snapshot translates
them from fork commit `9c0c0db` on, and `ContractsProved.lean` proves the
three contracts from the bodies (`SighashContracts.ofSnapshot`).
Go (`standard.go`, fork ebe90b4):
`extractWitnessPubKeyHash(s)` is `s[2:22]` when `len(s) == 22 && s[0] == OP_0
&& s[1] == OP_DATA_20`, else `nil`; `isWitnessPubKeyHashScript(s)` is
`extractWitnessPubKeyHash(s) != nil`; `isWitnessTaprootScript(s)` is
`extractWitnessV1KeyBytes(s) != nil`, which is `s[2:34]` when `len(s) == 34 &&
s[0] == OP_1 && s[1] == OP_DATA_32`. -/

/-- `isWitnessPubKeyHashScript(s)` returns whether the slice's bytes are a
P2WPKH program, `OP_0 OP_DATA_20 <20 bytes>`. -/
def IsWitnessPubKeyHashScriptContract : Prop :=
  ∀ (s : GoSlice) (d : List w8) (dq : DFrac),
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.isWitnessPubKeyHashScript [])) (Val #s))
    {{ RET #(isP2WPKHProgram d); s ↦*{dq} d }}

/-- `extractWitnessPubKeyHash(s)` of a read-only P2WPKH program returns its
20-byte key hash, a read-only subslice. -/
def ExtractWitnessPubKeyHashContract : Prop :=
  ∀ (s : GoSlice) (d : List w8),
    isP2WPKHProgram d = true →
    {{ (s ↦*□ d : IProp GF) }}
      (App (Val #(functions txscript.v2.extractWitnessPubKeyHash [])) (Val #s))
    {{ (r : GoSlice), RET #r; r ↦*□ d.drop 2 }}

/-- `isWitnessTaprootScript(s)` returns whether the slice's bytes are a P2TR
program, `OP_1 OP_DATA_32 <32 bytes>`. -/
def IsWitnessTaprootScriptContract : Prop :=
  ∀ (s : GoSlice) (d : List w8) (dq : DFrac),
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.isWitnessTaprootScript [])) (Val #s))
    {{ RET #(isP2TRProgram d); s ↦*{dq} d }}

end

/-- The contracts the sighash proofs assume, in one structure: the digest
state predicate and the contracts of groups 1–4. -/
structure SighashContracts [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics]
    [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
    [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
    [wire.v2.TxWitness.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
    [wire.v2.TxOut.TypeAssumptions] [wire.v2.MsgTx.TypeAssumptions] where
  /-- What "the SHA-256 digest `ii` has absorbed `bs`" is; opaque. -/
  digest : GoInterfaceOk → List w8 → IProp GF
  /-- `bytes.Buffer.Write`. -/
  bufferWrite : BufferWriteContract GF
  /-- `bytes.Buffer.WriteByte`. -/
  bufferWriteByte : BufferWriteByteContract GF
  /-- `bytes.Buffer.Bytes`. -/
  bufferBytes : BufferBytesContract GF
  /-- `crypto/sha256.New`. -/
  sha256New : Sha256NewContract GF digest
  /-- `hash.Hash.Sum(nil)` of a SHA-256 digest. -/
  digestSumNil : DigestSumNilContract GF digest
  /-- `encoding/binary.Write` of the fixed-size values the code passes. -/
  binaryWrite : BinaryWriteContract GF
  /-- `chainhash.DoubleHashRaw`. -/
  doubleHashRaw : DoubleHashRawContract GF
  /-- `wire.binaryFreeList.Borrow`. -/
  borrow : BorrowContract GF
  /-- `wire.binaryFreeList.Return`. -/
  ret : ReturnContract GF
  /-- `wire.WriteTxOutBuf`. -/
  writeTxOutBuf : WriteTxOutBufContract GF
  /-- `wire.writeOutPointBuf`. -/
  writeOutPointBuf : WriteOutPointBufContract GF
  /-- `wire.WriteVarBytesBuf`. -/
  writeVarBytesBuf : WriteVarBytesBufContract GF
  /-- `wire.MsgTx.SerializeNoWitness`. -/
  serializeNoWitness : SerializeNoWitnessContract GF
  /-- `txscript.isWitnessPubKeyHashScript`. -/
  isWitnessPubKeyHashScript : IsWitnessPubKeyHashScriptContract GF
  /-- `txscript.extractWitnessPubKeyHash`. -/
  extractWitnessPubKeyHash : ExtractWitnessPubKeyHashContract GF
  /-- `txscript.isWitnessTaprootScript`. -/
  isWitnessTaprootScript : IsWitnessTaprootScriptContract GF

end
end TxscriptSighash
end Perennial
