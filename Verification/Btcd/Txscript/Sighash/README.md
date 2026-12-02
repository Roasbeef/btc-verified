# Signature hashes: the Go triples

Perennial triples for the fork's signature-hash code (`sighash.go`,
`hashcache.go`, commit `b2f0ec5`), each stated against the Lean signature
hashes of `BtcLean/Script/Sighash/` (`legacy`, `witnessV0`, `taproot`) and
the BIP341 sub-hashes. What the code calls and the proofs cannot follow is
bundled as `SighashContracts`; nothing here is an axiom. Finding numbers below
are those of the [findings register](../../findings.md).

| Module | Content |
| --- | --- |
| `Repr.lean`, `Struct.lean` | `ownMsgTx`, `ownPrevOuts` and the other predicates relating a Go `*wire.MsgTx` to a Lean `Tx`; struct points-to instances. |
| `Bytes.lean`, `Writer.lean`, `Serialize.lean` | Go words as codec bytes; writers, buffers and small hashing helpers; the `wire/v2` serialization wrappers. |
| `Contracts.lean` | `SighashContracts`: the trusted contracts for the writers, the standard library, `DoubleHashRaw` and the `wire/v2` workers. |
| `Hashcache.lean` | The five hash-cache helpers. |
| `WitnessV0.lean` | `calcWitnessSignatureHashRaw`, the BIP143 hash. |
| `NewTxSigHashes.lean` | `newTxSigHashes`, the cache constructor. |
| `TaprootOpts.lean`, `TaprootSighash.lean` | The Taproot options and `calcTaprootSignatureHashRaw`, the BIP341/BIP342 hash. |
| `ShallowCopy.lean` | `shallowCopyTx`, the legacy hash's private copy of the transaction. |
| `LegacyBody.lean` | The legacy copy as a Lean `TxBody`, and the proof that its encoding is the rule's legacy preimage. |
| `LegacySighash.lean` | `calcSignatureHash` for `SIGHASH_SINGLE` with no output at the index. |
| `LegacyHash.lean` | `calcSignatureHash` for every hash type. |
| `ContractsProved.lean` | `SighashContracts.ofSnapshot`: the structure with its three `standard.go` template tests proved from the translated bodies. |
| `StdBuffer.lean`, `StdBufferGrow.lean`, `StdAudit.lean` | The `bytes.Buffer` contracts proved from the standard library's bodies; axiom audit. |
| `StdWire.lean` | The `wire/v2` workers `WriteVarIntBuf`, `WriteVarBytesBuf`, `writeOutPointBuf`, `WriteTxOutBuf`, proved from their translated bodies. |
| `StdBinaryWrite.lean` | `binary.Write` of a `uint32`, `int32` or `int64`, proved from the standard library's bodies (the fast path): the whole `BinaryWriteContract`. |
| `StdSerialize.lean` | `MsgTx.SerializeNoWitness` (with `BtcEncode`, `btcEncode`, `writeTxInBuf`) proved from the translated bodies against the `TxBody` codec, given the free list. |
| `Residual.lean` | `SighashResidual`: the fields of `SighashContracts` with no proof, and the full structure built from them. |
| `Audit.lean` | Axiom audit. |

Checked claims:

* `SighashContracts.ofSnapshot` (`ContractsProved.lean`): the three
  `standard.go` fields of `SighashContracts` (`isWitnessPubKeyHashScript`,
  `extractWitnessPubKeyHash`, `isWitnessTaprootScript`) are proved from the
  translated bodies (`Engine/Setup/WitnessContractsProved.lean`).
* `wpCalcHashPrevOuts`, `wpCalcHashSequence`, `wpCalcHashOutputs`,
  `wpCalcHashInputAmounts`, `wpCalcHashInputScripts` (`Hashcache.lean`): each
  helper returns the BIP341 sub-hash of the Lean rule (`Taproot.shaPrevouts`,
  `shaSequences`, `shaOutputs`, `shaAmounts`, `shaScriptPubKeys`). The
  spent-output helpers assume one spent output per input.
* `wpCalcWitnessSignatureHashRaw`: for an input index naming an input,
  `calcWitnessSignatureHashRaw` returns the Lean `witnessV0` digest and `nil`
  from a cache holding the BIP143 midstate (`sigHashesV0`), and otherwise the
  package's `errSigHashInputIndex` value. It assumes a non-negative index, and
  the script code it serializes is `witnessScriptCode` of the one given
  (register 18 and 19). `ofU8_serializeScriptCode_p2wpkh` and
  `serializeScriptCode_not_p2wpkh` give the serialized script code byte by
  byte.
* `wpNewTxSigHashes`: from a represented transaction and fully resolved
  previous outputs, `newTxSigHashes` returns a pointer to a cache satisfying
  `ownTxSigHashes`. It assumes `ScriptCryptoContracts`, `SighashContracts`
  and one spent output per input; the null-outpoint test,
  `bytes.Equal(outpoint.Hash[:], zeroHash[:])`, goes through the
  standard-library body (`bytesEqualContract_proved`).
  `wpNewTxSigHashes_entries`: from previous-output entries that may be
  unresolved (one per input, agreeing with the spent outputs where
  resolved), `newTxSigHashes` returns `nil` exactly when a previous output it
  reads is unresolved (`SigHashesBuildable` fails: an input that is not
  coinbase-shaped, or any input when some input counts as version 1), and
  otherwise the same cache; `wpNewTxSigHashes` is its corollary for fully
  resolved entries. Since fork commit `713a2a4` the function checks each read
  instead of reading a `nil` entry. `prevOutEntry_nil_iff`,
  `prevOutEntries_nil_iff` (`Repr.lean`): an unresolved entry is the `nil`
  pointer and a resolved one is not.
  `ownTxSigHashes_sigHashesV0` and `ownTxSigHashes_sigHashesV1`: the cache
  holds the BIP143 midstate when some input counts as version 0, and the BIP341
  sub-hashes when some input counts as version 1.
* `wpCalcTaprootSignatureHashRaw`: `calcTaprootSignatureHashRaw` returns the
  Lean `Sighash.taproot` hash with the annex and extension the options
  describe, and `nil`; where the rule returns `none` it returns the error of
  the first failed check (`errInvalidTaprootSigHashType`,
  `errSigHashInputIndex`, `errSigHashSingleNoOutput`). It assumes a
  non-negative index, a hash type below 256, one spent output per input, a
  cache holding the BIP341 sub-hashes (`sigHashesV1`), and that `prevOuts`
  holds the signed input's spent output (register 21).
  `wpCalcTaprootSignatureHashRaw_any` drops the last two: with a cache that
  may be `nil` and entries that need not be resolved, the post above holds
  where `TapReady` does (what the hash type reads is present, or an earlier
  check fails), and otherwise the function returns the script error
  `ErrMissingPrevOut` (fork commit `713a2a4`).
* `wpShallowCopyTx`: on a represented transaction, `shallowCopyTx` returns a
  copy (`copyRepr`) of its body; `ownSlice_elems`, `bigSepL_zip_set` and
  `bigSepL_zip_snoc` are the supporting list facts.
* `legacyPreimage_eq_encode`, `serializeScriptCode_removeCodeSeparators`
  (`LegacyBody.lean`): for a script that tokenizes to its end, the encoding of
  the legacy copy followed by the hash type is the rule's `legacyPreimage`,
  and the script code with its `OP_CODESEPARATOR` tokens removed serializes as
  `serializeLegacyScriptCode`.
* `wpCalcSignatureHashSingleNoOutput`: for `SIGHASH_SINGLE` and a
  non-negative index with no output at it, `calcSignatureHash` returns a fresh
  slice holding the bytes of the Lean `Sighash.legacy`, which are
  `Sighash.one`.
* `wpCalcSignatureHashMain`, `wpCalcSignatureHash` (`LegacyHash.lean`): for
  every hash type, `calcSignatureHash` returns a fresh slice holding the bytes
  of the Lean `Sighash.legacy`, and the transaction stays represented.
  `removeOpcodeRawCodeSepContract` proves the `removeOpcodeRaw` call from
  `wpRemoveOpcodeRaw` (`../FindAndDelete/`). `wpCalcSignatureHash` assumes
  `SighashContracts`, the opcode table (`isOpcodeTable`), the
  `LittleEndian.Uint16` and `Uint32` specifications, a script code shorter
  than `2 ^ 31` bytes that tokenizes to its end, a non-negative index naming
  an input, and a represented transaction (register 20).

`SighashContracts` (`Contracts.lean`, hypotheses, no axioms) assumes: the
`Write` behavior of `bytes.Buffer` and of a SHA-256 digest; `binary.Write` of
the fixed-size types the code passes; `chainhash.DoubleHashRaw` returns
`sha256d` of the bytes its closure writes; the `wire/v2` workers
`WriteTxOutBuf`, `writeOutPointBuf`, `WriteVarBytesBuf` and the
`SerializeNoWitness` wrapper write the `Codec` encodings; and the free-list
`Borrow` and `Return`. They are added to the trusted set alongside
`ScriptCryptoContracts`.

Why it matters: the signature check of every spend hashes the transaction
with one of these three functions, so a Go signature handler can equal the
Lean rule only if each hash equals the rule's digest. These triples give that
equality for the BIP143, BIP341 and legacy hashes, and for the cache
constructor they read from, with each precondition stated, so the
engine-level proof knows what it still has to discharge.

## Standard-library facts: `bytes.Buffer`

The three `bytes.Buffer` fields of `SighashContracts` (`BufferWriteContract`,
`BufferWriteByteContract`, `BufferBytesContract`) restate Perennial's
`bytes.Buffer.Write.spec`, `WriteByte.spec` and `Bytes.spec` over the
predicate `ownBuffer`. `StdBuffer.lean` proves them from the translated bodies
(`Perennial.Code.bytes`, built), with Perennial's proofs
(`Perennial/Proof/bytes/Buffer__Write.lean`, `Buffer__WriteByte.lean`,
`Buffer__Bytes.lean`, not built here) copied. `Write` and `WriteByte` make
room with `tryGrowByReslice(n)` and, when that fails, `grow(n)`, which calls
`Len`, possibly `Reset`, and `growSlice`; `StdBufferGrow.lean` re-proves those
four specifications with the statements restated over this repository's copy
of `ownBuffer`. The only premise beyond the `TypeAssumptions` in scope is the
`FuncUnfold` instance of `growSlice`.

Checked claims:

* `bytesPointsto_pos`, `arrayElems_bytes_bounds`,
  `typedPointsto_byte_array_bounds`: a non-empty byte points-to lies at
  addresses in `(0, maxAddr]`.
* `ownSlice_bytes_len_le`, `ownSliceCap_bytes_le`, `ownSlice_bytes_cap_le`: an
  owned byte slice, its spare capacity, and its capacity are bounded by
  `maxAddr` (twice that for the capacity).
* `ownSlice_reslice`: reslicing `s[:high]` within the capacity keeps the owned
  prefix.
* `wpBufferLen`, `wpBufferTryGrowByReslice`, `wpGrowSlice`, `wpBufferGrow`: the
  specifications `BufferLenSpec`, `BufferTryGrowSpec`, `GrowSliceSpec` and
  `BufferGrowSpec` hold.
* `bufferBytesContract_proved`: `BufferBytesContract` holds.
* `bufferWriteContract_of`, `bufferWriteByteContract_of`: `Write` and
  `WriteByte` from the specifications of `tryGrowByReslice` and `grow`.
* `bufferWriteContract_proved`, `bufferWriteByteContract_proved`:
  `BufferWriteContract` and `BufferWriteByteContract` hold.
* `SighashContracts.ofStd`: the structure from the digest predicate and the
  remaining contracts of the groups for the standard library and `wire/v2`.

* `wpWriteVarIntBuf` (`StdWire.lean`): `WriteVarIntBuf` appends
  `CompactSize.encode` of the value (`ofU8_compactSize_lt`, `_16`, `_32`,
  `_64` for the four ranges); `writeVarBytesBufContract_of`,
  `writeOutPointBufContract_of`, `writeTxOutBufContract_of`: the three
  `wire/v2` worker contracts hold, given the read-only points-to of wire's
  package variable `littleEndian` (`littleEndian_at`: from its address
  being non-null).
* `wpIntDataSize_uint32`, `_int32`, `_int64`, `wpEncodeFast_uint32`,
  `_int32`, `_int64`, `wpBinaryWrite_of` (`StdBinaryWrite.lean`): Go's
  `binary.Write` fast path for the three plain integer types the code
  passes, from Perennial's translation of `encoding/binary`: `intDataSize`
  gives the width, `encodeFast` stores the little-endian bytes through
  `PutUint32`/`PutUint64` (`wpPutUint32Val`, `wpPutUint64Val`), and one
  `w.Write` writes them. `binaryWriteContract_proved`: `BinaryWriteContract`
  holds (the legacy hash type is passed as a `uint32` since fork commit
  `53dda0b`).
* `wpWriteTxInBuf`, `wpBtcEncodeBase`, `serializeNoWitnessContract_of`
  (`StdSerialize.lean`): `writeTxInBuf` appends an input's encoding,
  `btcEncode` with `BaseEncoding` the body's (the version, the input and
  output counts with the inputs and outputs, through `writeTxInBuf` and
  `WriteTxOutBuf`, and the lock time; the witness branch is not taken), and
  `SerializeNoWitness` (through `BtcEncode`, with its deferred `Return`)
  meets `SerializeNoWitnessContract`, given the free list's `Borrow` and
  `Return` contracts and wire's `littleEndian`.
* `doubleHashRawContract_of` (`StdDoubleHashRaw.lean`): since fork commit
  `28648f33`, `chainhash.DoubleHashRaw` is `h := sha256.New();
  _ = serialize(h); return Hash(sha256.Sum256(h.Sum(nil)))` (the fork's
  `chainhash`, which txscript's and the root `go.mod` use in place of
  `chainhash/v2 v2.0.0`), and meets `DoubleHashRawContract` given
  `Sha256NewContract`, `DigestSumNilContract` and `Sum256Contract`.
* `SighashResidual.contracts` (`Residual.lean`): the full structure from
  the fields with no proof (the digest predicate, the SHA-256 digest
  object, the free list), `Sum256Contract` and
  the address of `wire.littleEndian`, through `SighashContracts.ofStd`, the
  three worker proofs, `binaryWriteContract_proved`,
  `doubleHashRawContract_of` and
  `serializeNoWitnessContract_of`; `SighashResidual.contracts_digest`: its
  digest predicate is the residual's.

Not proved here: the digest object (`crypto/sha256.New` and the `hash.Hash`
methods) and the free list's
`Borrow` and `Return` (a channel); they are the fields of
`SighashResidual`, with the address of `wire.littleEndian` (package
initialisation). The top-level theorem
takes a `SighashResidual` (`ExecHyps.sighashStd`) and builds the structure
with `SighashResidual.contracts`, so the nine proved fields are not among its
assumptions.

Why each residual field stays assumed at the pinned Perennial:

* `sha256New`, `digestSumNil` (and the digest predicate): the bodies of
  `crypto/sha256.New` and of the digest's `Write` and `Sum` are in
  `crypto/internal/fips140/sha256`, which Perennial does not translate
  (`Perennial.Code.crypto.sha256` holds only the names). They are the
  SHA-256 leaf: with a proof of that package against a SHA-256 block
  function, both would follow.
* `doubleHashRaw` is no longer a field: the body up to fork commit
  `53dda0b` ended with `*(*Hash)(res)`, a conversion from a byte slice to an
  array pointer, for which Perennial has no semantic rule, and needed the
  digest's `Reset` and `Sum` into a non-nil buffer. Fork commit `28648f33`
  computes the second hash with `Sum256`, the same value, and the body is
  proved from `sha256New`, `digestSumNil` and `Sum256`.
* `borrow`, `ret`: `binaryFreeList` is a channel, and `Borrow` and `Return`
  are non-blocking `select`s on it. Perennial's channel specifications are
  stated for `HeapGS HasLC.hasLC`, while these proofs are generic in the
  later-credit parameter, and a channel invariant would need `Return`'s
  precondition to require a capacity of at least 8 bytes, which
  `ReturnContract` does not state.

Why it matters: the serialization helpers of the sighash code no longer rest
on an assumed `bytes.Buffer`.
