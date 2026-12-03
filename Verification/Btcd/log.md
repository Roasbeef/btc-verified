# Verification log

[Current handoff](../../docs/next.md) · [Decisions](decisions.md)

## 2026-12-02: SHA-256 wired into `ExecHyps`; `TaggedHash` proved

The top-level theorems no longer assume that any hash computes its
specification. Branch `sha256-wiring`, on `master` at `cc3fc75`.
[SHA-256](Txscript/Crypto/README.md#sha-256) · Findings 37 to 39

| Check | Observation |
| --- | --- |
| `ExecHyps` before | `state`, `globals`, `sigCache`, `cryptoStd : ScriptCryptoResidual` (with `sum256 : Sum256Contract` and `chainhashTaggedHash : ChainhashTaggedHashContract`), `sighashStd : SighashResidual` (`digest`, `sha256New`, `digestSumNil`, `borrow`, `ret`), `ops`, `schnorrPubKey`, `schnorrSig`. |
| `ExecHyps` after | `state`, `globals`, `sigCache`, `cryptoSha : ScriptCryptoSha256`, `borrow`, `ret`, `ops`, `schnorrPubKey`, `schnorrSig`. `ExecHyps.cryptoStd` (theorem) and `ExecHyps.sighashStd` (definition, digest predicate `sha256Digest`, `ExecHyps.sighashStd_digest`) are derived, so every downstream use is unchanged. |
| `ScriptCryptoSha256` | In place of `Sum256Contract` and `ChainhashTaggedHashContract`: `sha256Generic`, `recordApproved`, `sha256K`, `sha256Code`, `taggedHashUnfold`, `hashType`, `newHash`, `precomputedTags`; the other fields are those of `ScriptCryptoResidual`. |
| Tagged hash | `chainhashTaggedHashContract_of` (`Hash/TaggedHash.lean`) from the translated body: map lookup, `Sum256` fallback, two writes of the tag hash, the range loop over the messages, `Sum(nil)`, `NewHash`. |
| `_K` | `sha256K_eq_roundConstants`: the hypothesis says `_K` holds BtcLean's `Sha256.roundConstants`. A one-off script compared the `_K` literal of Go 1.26.9's `sha256block.go` with `S256.goK`: 64 of 64 equal (Go 1.26.11 is not installed here). |
| Block function | Read in Go 1.26.9: amd64's `block` uses SHA-NI or AVX2 when present and `blockGeneric` otherwise; Perennial's `crypto/sha1` is `sha1block_generic.go`'s, so SHA-1 carries the same assumption. Not provable from the translation (finding 38). |
| Gates | `lake build GoProof` passed after each of the four code commits. |

## 2026-12-02: the full asset run counts 4,252 checks, not 4,136

The full `script_assets_test.json` run was repeated with
`Tests/ScriptSpend/full-run.sh 12`: 2,244 of 2,244 entries and 4,252 of 4,252
checks agree with Core ([record](../../Tests/README.md#the-full-script_assets_testjson-run)).
The entries below and the READMEs had quoted 4,136 checks for the November 29
run over the same file (same sha256). The count was recomputed from the pinned
file by an independent script: 2,244 success checks under each entry's own
flags, 184 under all flags, 1,493 failure checks under own flags and 331
under all flags, 4,252 in total, equal to the sum of the twelve shard logs.
Neither the counting code (`runAssetRow`), the flag sets, the generator nor
the file changed between the two runs, and the 4,136 figure could not be
reproduced; the commit that introduced it (`119597b`) changed prose only. The
current-state documents now say 4,252. Dated entries below are left as written.

## 2026-12-02: fresh Bitcoin Core Taproot dumps through the spend rule

Bitcoin Core v28.0's `feature_taproot.py --dumptests` was run under three
new random seeds, and every dumped spend went through the Lean rule with
`Tests/ScriptSpend/core_diff.py` (issue #20). Every check agrees with Core.
[Differential runs](../../Tests/README.md#differential-runs-against-bitcoin-core)

| Seed | Entries | Checks | Agree | Final entries | Dump | Lean (16 shards) |
| --- | --- | --- | --- | --- | --- | --- |
| 2577365751180607262 | 2,751 | 5,435 | 5,435 | 709 | 109 s | 1,473 s |
| 5006026413241216933 | 2,751 | 5,435 | 5,435 | 707 | 65 s | 1,395 s |
| 6337051068682585509 | 2,751 | 5,435 | 5,435 | 710 | 115 s | 1,250 s |

| Check | Observation |
| --- | --- |
| Core | Tag `v28.0`, commit `110183746150428e6385880c79f8c5733b1361ba`, source tarball from the GitHub API, built in place with autotools (`--without-gui --disable-bench --disable-tests --disable-fuzz-binary --without-bdb --with-sqlite=yes --without-miniupnpc --without-natpmp --disable-zmq`, `make -C src bitcoind bitcoin-cli`); `bitcoind -version` reports v28.0.0. The test script is v28.0's. |
| Dumps | Each seed gave 2,751 entries (2,751 with a success side, 2,484 with a failure side), each with the keys of a `script_assets_test.json` entry and flags with WITNESS implying P2SH. The three dumps share no transaction; a rerun of the first seed shared none with its first run either, as the node's wallet funds the spends. |
| Checks | As in `AssetTests.lean`: success under the entry's flags, and under every flag when final; failure under the entry's flags and under every flag. |
| Stack | `ulimit -s unlimited` was refused in the sandbox, so these shards ran at the default 8 MB stack and all finished; `core_diff.py` now falls back to the hard limit. |
| Tree | btclean `67d1e06` plus `FullRun.lean`'s `--assets FILE` argument. The three seeds ran concurrently between 23:55 and 00:30 (about 35 minutes wall), so the per-seed times above share the machine. |

Historical mainnet spends (`Tests/ScriptSpend/mainnet_spends.py`): ten
recorded spends, each fetched with every transaction it spends from and
checked against its txid, verify under the flags Core applies at their
heights, and the pre-BIP66 non-strict-DER spend fails under DERSIG: 11
entries, 12 checks, 12 agree. As a control, flipping one hex digit
early in the scriptSig or first witness element of eight of the spends
makes each of the eight fail. No hybrid-key spend, legacy `SIGHASH_SINGLE` spend with its input
index past the last output, or scriptPubKey containing OP_CODESEPARATOR
was found in the blocks scanned.

## 2026-12-01: SHA-256 proved from Go's generic implementation

`Sum256Contract` and the SHA-256 digest object of the sighash contracts are
now theorems, under named hypotheses in place of the identification of
Perennial's opaque `sha256Hash` with FIPS 180-4.
[SHA-256](Txscript/Crypto/README.md#sha-256)

| Check | Observation |
| --- | --- |
| Translation | `generate_sha256.py` runs the pinned Goose with `purego` on Go 1.26.11's `crypto/internal/fips140/sha256` (the digest object, `_K`, `block`, `blockGeneric`), `crypto/internal/fips140deps/byteorder` (`BEPutUint32`, `BEPutUint64`) and the bodies of `crypto/sha256.New` and `Sum256` (namespace `crypto.sha256.generic`, as Perennial's model owns `crypto.sha256.Sum256.impl`). Goose rejects `crypto/internal/fips140`; only the name of `RecordApproved` is declared. The standard-library files are translated unchanged. |
| Block | `S256Go.wpBlockGeneric`: `blockGeneric(dig, p)` leaves `S256.compressAll h p` in `dig.h`; the 64-round loop computes the schedule as it goes and reads `_K`. `wpBlock`: `block` calls it. |
| Digest | `wpReset`, `wpNew`, `wpWrite` (including the 64 KiB pieces handed to `block`), `wpCheckSum`, `wpSum` (`Sum(in)` is `append(in, digest...)`), `wpSumNil`, `wpSumInto`; `wpHashNew`, `wpSum256` for `crypto/sha256`. |
| Bridge | `Sha256Bridge.sha256_bv`: the Go-shaped `S256.sha256` is `BtcLean.Sha256.sha256` on every byte string; `roundConstants_bv` checks `_K`. |
| Contracts | `sum256Contract_of` (`Sum256Contract`), `sha256NewContract_of` and `digestSumNilContract_of` (for the concrete digest state `sha256Digest`), and `digestWriteSpec`, `wpDigestReset`, `wpDigestSum` for `DoubleHashRaw`-style callers. `ScriptCryptoSha256.residual` and `.contracts` build `ScriptCryptoResidual` and `ScriptCryptoContracts` with `sum256` derived. `ExecHyps` is unchanged. |
| Hypotheses | `GenericSha256Executed` (the program's `Sum256`, `New` and `block` are the generic Go bodies, not Perennial's primitive or assembly), `RecordApprovedSpec` (the FIPS 140 service indicator), `⊢ sha256K` (`_K`'s initialisation) and `Sha256Code` (the translation runs). |
| Axioms | `Txscript/Crypto/Hash/Audit.lean`: the standard three only. |

The tagged hash (`ChainhashTaggedHashContract`) remains a contract: its body
reads the `precomputedTags` map.
## 2026-12-01: `ECDSAPubKeyParses` from the key parser contract

`scriptcrypto.ECDSAPubKeyParses` is proved from its body and btcec's
`ParsePubKey` wrapper, given `ParsePubKeyContract`
(`Txscript/Crypto/Secp/KeyParse.lean`). `ScriptCryptoContracts` and
`ScriptCryptoResidual` lose `ecdsaPubKeyParses`; `SecpEcdsaHyps` gains the
body's unfolding, and `C.ecdsaPubKeyParses` is a theorem. The proofs that call
it import the new module.

## 2026-12-01: the first field operation proved from `field.go`

`FieldVal.IsOdd` meets its contract from its translated body
(`wpFieldIsOdd`, `Txscript/Crypto/Secp/FieldBasic.lean`): the method reads the
low limb through the array of the struct field `n`, and `limbsNat_mod_two`
relates its low bit to the parity of the value. `SecpArith` loses the two
contracts no protocol proof uses (`FieldVal.IsOdd` and `SetByteSlice`), so
`SecpEcdsaHyps` assumes less. `Txscript/Crypto/Secp/Audit.lean` checks the new
theorems' axioms.

## 2026-12-01: the ECDSA leaf proved from secp256k1/v4

`ECDSAVerifyRS` is no longer an assumption of `ScriptCryptoContracts`.
[secp256k1 leaves](Txscript/Crypto/Secp/README.md)

| Check | Observation |
| --- | --- |
| Snapshot | `generate_secp.py` translates secp256k1/v4 v4.4.1 (`field.go`, `modnscalar.go`, `curve.go`, the table loader, `pubkey.go`, `error.go`), the ECDSA verifier of `secp256k1/v4/ecdsa`, the btcec/v2 v2.5.0 wrappers and Schnorr code, and the seven `scriptcrypto` bodies into `Txscript/Crypto/Secp/Goose/`. Goose's model check rejects `FieldVal.Set`, `ModNScalar.Set` (a struct copy between memory places) and the initialisers of `jacobianG` and `ecdsa.orderAsFieldVal`; these are left untranslated, as are bodies that need `math/big` (`ModNScalar.InverseValNonConst`) or `encoding/hex`. Type assumption fields naming untranslated types are left out of the classes. |
| Protocol | `wpVerify` proves dcrd's `Signature.Verify` returns `Ecdsa.verify` from contracts for the field, scalar and group operations (`Secp/Arith.lean`), `CurveFacts` and `orderAsFieldVal`; `wpECDSAVerifyRS` proves the `scriptcrypto` body from it and a contract for `secp256k1.ParsePubKey`. The `r·Z²`/`(r + n)·Z²` comparison is proved to decide `x mod n = r` (`ecdsa_xCheck`). |
| Structure | `ScriptCryptoContracts` loses `ecdsaVerifyRS` and gains `secpEcdsa : SecpEcdsaHyps`; `C.ecdsaVerifyRS` is a theorem. `toU8`/`ofU8` moved to `Txscript/Crypto/Bytes.lean`. |
| Axioms | `Txscript/Crypto/Secp/Audit.lean`: the standard three only. |

## 2026-12-01 — SHA-1 and RIPEMD-160 proved from Go source

Two of the hash contracts of `ScriptCryptoContracts` are now theorems.
[Hash leaves](Txscript/Crypto/README.md#hash-leaves)

| Check | Observation |
| --- | --- |
| `crypto/sha1.Sum` | Perennial's proof of the generic `crypto/sha1` (Goose with `purego`) against its pure FIPS 180-4 SHA-1 is not built in the shared package directory. It is copied into `Txscript/Crypto/Hash/`, with `isPkgInit` dropped and the GODEBUG premise replaced by a contract that `crypto/internal/fips140only.Enforced` returns `false`. The four standard-library leaves it calls are re-proved. `Sha1Bridge.sha1_bv` proves Perennial's pure SHA-1 equal to `BtcLean.Sha1.sha1` on every byte string. |
| `Ripemd160` | The generator now also translates `golang.org/x/crypto/ripemd160` (v0.57.0) into `TxscriptGoose/Ripemd160.lean`, so the wrapper keeps its body. `_Block` (80 steps of both lines), `Reset`, `New`, `Write` and `Sum` are proved, the wrapper's calls through the `hash.Hash` interface included. `Ripe.ripemd160_bv` proves the Go-shaped pure RIPEMD-160 equal to `BtcLean.Ripemd160.ripemd160` on every byte string. |
| Structure | `ScriptCryptoContracts` loses `sha1Sum` and `ripemd160` and gains `fips140OnlyOff`, `sha1Code`, `ripemd160Tables` (package initialisation of the four tables) and `ripemd160Code`. `C.sha1Sum` and `C.ripemd160` are theorems, so the proofs that use them are unchanged. |
| Snapshot | Regenerated: `TxscriptGoose/Ripemd160.lean` (new), `Scriptcrypto.lean` (the `Ripemd160` body), `Base.lean` (one import), `Dropped.txt`, `TxscriptGooseProof.lean` (the `digest` instances). The fork commit is unchanged. |
| Axioms | `Txscript/Crypto/Hash/Audit.lean`: the standard three only. |

The theorems cover the portable implementations as translated: SHA-1's
`blockGeneric` (a binary built without `purego` on amd64 or arm64 links an
assembly block instead) and `x/crypto/ripemd160`, which has no assembly.
HASH160 now rests on `Sum256Contract` alone; SHA-256 is the remaining assumed
hash.

## 2026-11-28 — unchanged btcd v0.26.0 finality helper

The experiment started from btclean `d16a5c3`, which already contained
`TxBody.isLockTimeSatisfied`. The word-level contract compiles under both
repositories’ Lean pins. The larger Go semantics lives in the separate replay
target. [Proof guide and pins](README.md)

| Check | Observation |
| --- | --- |
| Source regeneration | The pinned Goose translator loaded the release module and its dependencies. The selected declarations matched the snapshot byte for byte. The clock bodies and time representation in Perennial matched a fresh Goose translation of Go 1.26.11. btcd’s published main-module digest was `h1:yntnSshlG3+H7dTwIOR4LTFXDPojVBsFORBNN5y5c/c=`. |
| `Verification/Btcd/check.sh` | Both kernels accepted the common contract. The Bitcoin kernel accepted the equality to the existing rule. The Perennial kernel accepted the accessor, the translated helper, the Unix proofs and their axiom audit. The new Perennial files compiled with warnings treated as errors. Pinned upstream modules emitted existing linter warnings. |
| Axiom inspection | The translated helper and the public time constructor each depended only on `propext`, `Classical.choice` and `Quot.sound`. The semantic typeclasses are explicit hypotheses. [Go audit](Audit.lean) |
| Strict cutoff control | In a temporary copy, the signed comparison in the generated helper was changed from `GoLt` to `GoLe`. That declaration compiled. The unchanged proof failed at the early success return. The implementation branch supplied a non-strict inequality while the contract still required a strict one. At height 1, lock time 1 and sequence 0 the original returns false and the altered version would return true. |
| Repository checks | `lake build` passed, including the root axiom audit. `lake test` decoded block 481824, checked its header hash and round-tripped its bytes. `lake lint` passed. `lake exe module-audit` reported no violations. The historical block fixture exercises the repository codecs. |

The Unix proof uses the translated `Time.sec` result for both representations,
then establishes the exact epoch arithmetic. Perennial’s existing public
`Time.Unix` spec leaves the word unconstrained, which is too weak for lock
times exactly on the boundary. The reusable result is the stronger method
contract plus the public constructor theorem. [Existing Unix spec](https://github.com/mit-pdos/perennial/blob/4b18a8f4bb14e57a2eec31007f881afa45711f2e/Perennial/Spec/time/Time__Unix.lean) · [Exact contracts](Unix.lean)

The input proof uses a prefix invariant because btcd returns on the first
nonfinal sequence. The signed counter lemma discharges the increment in the
translated loop. Its well-founded relation separately records why the loop
cannot take infinitely many backedges. [Input proof](Proof.lean) · [Counter lemmas](../../BtcLean/Impl/Btcd/Finality.lean)

An independent in-workspace review traced both return paths, the Unix call, the range increment and the release pins. It found no blocking issues.

## 2026-11-28 — Linux/riscv64 executable

The first full btcd v0.26.0 build used Go 1.26.11, Linux/riscv64, the
rva20u64 profile, cgo disabled and trimpath. The ELF symbol starts at
`0x2f0d50` and spans 162 bytes. The compiler inlined the message accessor
and Unix conversion, including both wall-clock representations. The entry
stores the location pointer at `sp + 40`; the memory postcondition must
account for this write. The next check is to reproduce the complete ELF and
bind instruction fetch to its file-backed executable segment.

A second build started from the authenticated module archive in a separate
source directory with an empty build cache. Both builds used the same host,
compiler and module download cache and produced identical complete ELFs.
The byte extractor independently checked the symbol, the file-backed
executable segment, and the generated Lean image. [Pins and commands](RiscV/README.md)

The machine proof closes every branch with finite execution. It imports the
original Bitcoin rule in the same Lean environment. The register frame includes
x1 and x2; x10 returns the full Boolean word. The compiler uses x13 as scratch
for packed wall time. A local RV64I/C model gives checked fetch and decode
semantics for this symbol. The [architecture note](RiscV/architecture.md)
records the trust boundary, the Go ABI and the verified-garbage comparison.

A separate Unicorn 2.1.4 run exercised 15 cases, including the strict
boundary in both time representations, signed height/time extremes, and
1,025 inputs. Each returned to the supplied PC and wrote only the argument
spill. Changing the strict branch made the equality witness accept.
[Emulator and negative controls](RiscV/README.md#check-the-strict-boundary-independently)

The cutoff mutant also decoded after its proof annotation was updated. Lean
then rejected the verdict proof at the signed comparison. The final theorem
records a fetched RET instruction and its immediate successor for every exit.
`Time.unixSeconds_eq_words` ties the binary’s raw wall/extended register
formula to the exact Goose `Time.Unix` result across both representations.
[Shared clock definition](../../BtcLean/Impl/Btcd/Finality.lean) · [Go clock theorem](Unix.lean)

The full ELF replay, the Goose clock replay, `lake build`, the block 481824
fixture, module discipline and lint all passed. The two binary headline
theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
An independent in-workspace review followed all four return sites and checked
the heap domain, exact spill, decode annotations and clock bridge. The
architecture diagram rendered and the local documentation links resolved.

## 2026-11-28 — full Script VM goal

The chosen endpoint is the complete Linux/riscv64 spend verdict through
Taproot. The existing `ScriptCheck` already exposes ordered coins, an input
index and a transaction. The ELF contains `NewEngine` at `0x2c5e90`,
`(*Engine).Execute` at `0x2c4b98`, `(*Engine).Step` at `0x2c4650`
and `(*ScriptTokenizer).Next` at `0x2d5ca0`. The first opcode leaf selected
is the 32-byte executed `opcodeCodeSeparator` handler at `0x2cafe0`.
It records the next byte offset and, under Tapscript, the current opcode
position. Dispatcher eligibility, position derivation, and signature hash
consumption are separate obligations. [Goal and milestones](ScriptVM/README.md)

Lean checked all nine instructions of the separator handler, both possible
return paths and the exact memory and register frame. DWARF reported tokenizer
offsets 28 and 32 inside the engine field at 168. On four emulator inputs
the real instructions agreed with the two abstract positions. Substituting
the byte-offset load for the opcode-position load wrote 4 where Tapscript
requires 1. A separate native run against Bitcoin Core
`cf0368fb76e4ee07fc1a461d73eaff3e4ddb5e6b` confirmed ordinal 1 after a
multi-byte push, the sentinel in an inactive branch and ordinal 4 after it.
A fresh in-workspace review independently traced the bytes, frame and RET
and repeated the emulator check. The project build, block fixture, lint,
module and axiom audits passed. Next, connect the raw script to the tokenizer
positions and prove when btcd dispatch executes this handler.
[Replay and scope](ScriptVM/README.md#first-checked-handler)

The first lexical specification proves an exact partition of the input and a
strictly smaller suffix for each successful token. Ten Lean vectors exercise
the push widths and truncation. The ELF replay also checked all 256 opcode
lengths and followed the separator's function-value descriptor to the proved
entry. The pinned Go package passed eight Taproot separator reference subtests,
its five executed/unexecuted-branch cases and the unsupported tokenizer version
test. Its general `TestScriptTokenizer` has an unconditional upstream `t.Skip()`
and contributed no evidence. The RISC-V theorem for `Next` remains open.
[Tokenizer spec and linked table](ScriptVM/README.md#from-raw-bytes-to-the-tokenizer)

## 2026-11-28 — tokenizer entry and first ordinal store

The linked `Next` method checks Go's stack guard, saves its return address
twice at `sp-168`, and tests the error interface before loading the cursor.
The kernel now proves branch selection from the actual entry, false return
at EOF or after a previous error, and the first counter store on the live
path. The list-level statement identifies exhaustion with an empty script
suffix when the signed fields represent its length and cursor. The live
theorem stops at `0x2d5cee`, before loading the table pointer. Its frame
specifies the two changed memory regions and the surviving registers.
Both return and ordinal theorems use only the three standard Lean axioms.

The unchanged ELF replay bound the entire 1,408-byte symbol. Six independent
Unicorn cases covered the two outcomes. Changing the strict signed cursor
comparison to accept equality made the emulator increment at EOF and made
the kernel reject the classification proof after it decoded the new instruction.
Independent in-workspace review checked the disassembly, memory and register
frames, and both replay results. Full build, fixture, lint, module and axiom
audits passed. [Proof, domain and replay](ScriptVM/README.md#linked-tokenizer-entry)

For the following table proof, LLVM locates the tokenizer package initializer
at `txscript/v2.init.2`, `0x2d5c50` (76 bytes). It is the fourth function
pointer in the linked package init task at `0xa939e0`. Its common store at
`0x2d5c90` writes the table address `0xaf49a0` to the BSS slot
`0xaf75a0`. The AUIPC/LD pair at tokenizer offset 78 addresses that same
slot. The initializer branches on the Go write barrier before the common
store. These addresses are ELF observations; its execution and runtime
reachability are pending.

## 2026-11-28 — Script opcode lookup in the linked executable

The kernel now checks the trace from the live entry of `ScriptTokenizer.Next`
through its width branch. The byte index and opcode ordinal can differ. The
lookup reads the byte at the index and uses a 40-byte stride to select its
linked record. The independent parser and the table theorem share direct-push
and prefix-length decoding. The new one-byte theorem holds for any trailing
script bytes. The machine proof takes Go package initialization, mapped RAM,
sufficient stack and the stated disjointness conditions as premises.
[Theorem and replay instructions](ScriptVM/README.md#linked-opcode-lookup)

| Check | Result |
| --- | --- |
| Artifact and kernel | The rebuild reproduced the pinned full ELF. The extractor compared the 256 length words with the generated Lean array. The kernel checked the two machine theorems, the table equality and the one-byte reader theorem. |
| Independent execution | Unicorn ran the actual entry and table for every opcode at byte index three after a two-byte push. Each run checked the branch PC, record address, width, register frame and writes. |
| Negative controls | A 32-byte stride selected the wrong record and sent an executed lookup of byte `0xab` to `+206`. Lean rejected the altered width load after decoding the changed instruction. Changing the parser cutoff from 75 to 74 compiled the parser and failed its agreement with the unchanged table. The EOF and finality controls also passed. |
| Repository | The root build and axiom audit, block 481824 round trip, lint and module discipline checks passed. |
| Independent review | The reviewer checked the instructions against LLVM disassembly and identified duplicated direct-push classification. The parser and the table proof now use one definition. |

The next block increments the four-byte cursor and reads
`runtime.writeBarrier` at `0xb1c310`. The enabled branch calls
`runtime.gcWriteBarrier3-tramp1` at `0x28b6d0`. The paths join at
`Next+178` to set the opcode pointer and clear the token data slice.
The trampoline lands at `runtime.gcWriteBarrier3` (`0x81ad8`), which
requests 24 bytes in x24 and jumps to `gcWriteBarrier` (`0x7ff80`). Its
fast path advances the buffer pointer and returns the start of the three
slots. Insufficient room branches to a call of `runtime.wbBufFlush.abi0`.
The fast and flush paths have different frame obligations. These are
disassembly observations for the next proof.

Three Verified Garbage guides now have btclean versions on the fork.
They cover linking a proof to an executable, controlling symbolic-execution cost,
and profiling Lean. Their provenance and BSD terms are in the skills directory.
[Skills at the published commit](https://github.com/Roasbeef/btclean/tree/32bd5c7221d978fc3ab8ef3394fffa4fc8f1e0dc/.agents/skills)

## 2026-11-28 — One-byte returns and the Go runtime

The proof checkpoint is `28f6621`. The replay code is at `131b6c9`.
The one-byte branch now returns through the fetched RET at `Next+202` for
the disabled and non-flushing enabled barrier. Both proofs begin at the actual
function entry. For the enabled case the executable calls the trampoline,
requests 24 bytes, compares against the exclusive end and returns to the
tokenizer with x24 pointing at the reserved words. Exact fits succeed. The
heap readbacks use the separation between backing bytes, runtime writes and
metadata that the caller must establish. [Binary proof and replay](ScriptVM/README.md#one-byte-returns-and-gos-write-barrier)

| Check | Observation |
| --- | --- |
| Clean replay | An archive of commit `131b6c9` with a fresh Go build cache and empty project Lean output rebuilt the full pinned ELF, authenticated the six linked symbols and 256 opcode widths, then passed the headline axiom audit. The installed pinned toolchain, Go module cache and Lake dependency packages were reused. |
| Lean | Both one-byte results refine the independent reader. The enabled result checks the outgoing script representation, live buffer cursor and unchanged exclusive end. The axiom audit includes both the runtime and composed caller theorems. |
| ISA comparison | Unicorn ran all 178 one-byte opcodes with the barrier off, with an exact fit and with spare room. All 534 calls returned. With only 16 bytes free, the independent run stopped at the first flush instruction. |
| Controls | Incrementing the byte cursor by two skipped the next opcode. An inclusive capacity check sent an exact fit to the flush block. Both changed instructions decoded, and both semantic proofs failed. |
| Repository | The root build, block 481824 round trip, lint and module audit passed. All six semantic negative controls failed at their intended checks. |
| Independent review | The reviewer confirmed the two returns and identified two missing outgoing-heap guarantees. Allowing the log to overlap either the script or its own cursor would have invalidated reuse. The enabled theorem now takes the corresponding separation conditions and proves those readbacks. Record-byte and handler dereferences remain caller obligations. |

The next unproved runtime edge reaches `runtime.wbBufFlush.abi0` at
`0x82850`, a thunk for `runtime.wbBufFlush` at `0x4b5e8`. It may switch stacks
and call `runtime.wbBufFlush1`. Returning from that call and retrying with
room needs both a memory contract and a progress argument. The Go source
identifies the separate discard path for a dying machine.
[Go source](https://github.com/golang/go/blob/go1.26.11/src/runtime/mwbbuf.go#L166-L224) · [Current acceptance checks](../../docs/next.md#what-to-do-next)

The current handoff now lives at `docs/next.md`. It links proofs, test evidence,
next acceptance gates, extension candidates and durable decisions. The
inspected Loom handoff blob was `559e14412dd66813a88f600f71deff33d7e62716`,
identical in the local checkout and on main at the referenced revision.
[Loom model](https://github.com/Roasbeef/loom/blob/aee47b25cfe6ab22abba60859012bcec7035556a/docs/next.md) · [Decision register](decisions.md)

## 2026-11-28 — Short write-barrier reservation and Go replay

At `4958e92` the pinned btcd ELF still hashes to `58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`. The Go extractor checks eight code symbols, all 256 opcode widths, and the separator handler address. The two new symbols are the four-byte ABI thunk and 78-byte flush function. [Build and replay](RiscV/README.md) · [Artifact reader](RiscV/internal/artifact/)

| Experiment | Observed result |
| --- | --- |
| Short reservation | From the reservation entry the machine follows the capacity branch, saves 23 registers and reaches the flush body with the reload PC in x1. Starting separately at flush entry, the seven-instruction prologue reads the runtime thread's signed dying field and selects the discard or system-stack path. Both theorems passed the transitive axiom audit. [Proof](../../BtcLean/Impl/Btcd/RiscV/BarrierFlush.lean) |
| Clean replay | A source archive of `4958e92` rebuilt the same executable with a new Go build cache and no project Lean outputs. It checked all eight linked code symbols, the opcode table and the axiom audit. This run reused the installed compilers, Go module cache and pinned Lake dependency packages. |
| Native Unicorn 2.1.4 | The Go runners reproduced the Python baseline for 15 finality cases, four separator cases, six tokenizer cases, 256 opcode lookups and 534 one-byte returns. The short and exact-fit mutation cases also checked the 23 spills and all registers at the flush entry. New cases checked the branch PC, saved return address and all registers for dying values of 1, 0 and −1. [Worked one-byte fixture](RiscV/onebyte/main.go) · [Signed branch](RiscV/onebyte/flush.go) |
| Negative controls | Six controls changed an actual instruction or the Lean parser and failed at the intended semantic check. A trimmed Go build reproduced the six failures. The finality equality case changed the verdict from 0 to 1 in the independent emulator. [Controls](RiscV/negative/) · [Verdict case](RiscV/finality/) |
| Source and project gates | The separate pinned Goose replay regenerated the helper and clock declarations and checked the Perennial proof and its audit. The Go artifact rebuild, root Lean build, mainnet block fixture, linter, module audit and Go vet passed. [Source replay](README.md#replay) · [Machine replay](RiscV/README.md#rebuild-and-verify) |

The flush branch is the current proof boundary. Its normal path prepares a call on the system stack. Its positive dying path discards buffered pointers. The effects of those paths, register reloads and finite retry must be established before the one-byte tokenizer proof covers a short buffer. [Next acceptance check](../../docs/next.md#what-to-do-next)

The [code tour](../../docs/code-tour.md) traces one spend and one finality decision through the actual modules. The [wiki index](../../wiki/) organizes the underlying evidence by question. The [ISA comparison](../../wiki/isa-models.md) traces a compressed add and a Go stack frame against the pinned Verified Garbage source. The navigation follows two existing examples. [Loom code tour](https://github.com/Roasbeef/loom/blob/aee47b25cfe6ab22abba60859012bcec7035556a/docs/code-tour.md) · [Fermion research index](https://github.com/Roasbeef/fermion/blob/a7b8f3c941993dc22cd4ba80b2647e23116a94ed/wiki/index.md)

## 2026-11-28 — Discard return and normal flush call

Starting at the actual flush entry, the positive dying path resets `p.wbBuf.next` to the first buffer word, preserves the end, restores the stack pointer and retires RET. For a nonpositive dying field the linked instructions pass a function value at stack offset 8 and call `runtime.systemstack.abi0`. The artifact reader authenticates the callee and callback symbols and follows the eight-byte read-only descriptor. The checked theorem specifies the stack argument, its readable callback entry, x1 and the rest of the registers and memory. Execution on the system stack, processing the GC work and the outer retry remain open. [Discard return](../../BtcLean/Impl/Btcd/RiscV/FlushDiscard.lean#L87) · [Normal call](../../BtcLean/Impl/Btcd/RiscV/FlushSystemStack.lean#L49)

The positive Unicorn case observed exactly the reset and the two writes of the saved return address. It also checked that the separate queued pointers and script bytes stayed intact. The zero and negative cases reached the real linked callee and checked every register and store. A review found that an initial emulator fixture mapped only the stack argument. The replay now maps the authenticated read-only descriptor and reads its target back through the outgoing guest stack slot. [Independent emulator](RiscV/onebyte/flush.go) · [ELF checks](RiscV/internal/artifact/images.go)

## 2026-11-28 — Tapscript success scan and system-stack switch

The independent scan now has a stopping theorem for every byte list. In a committed base leaf, `50 4c` succeeds before the malformed suffix. In `01 50 4c`, the first push consumes the success byte as data. The linked scanner constructs a version-zero tokenizer, passes the current record byte and live map to the runtime, and examines the returned Boolean. The runtime lookup and the complete loop remain open. [Independent rule and linked proofs](ScriptVM/README.md#the-tapscript-success-scan)

| Experiment | Observation |
| --- | --- |
| Compare scanners | The Lean and pinned btcd scan checks agreed on 535 inputs, with 183 hits, 264 exhausted scripts and 88 malformed scripts. A second tokenizer pass distinguishes the latter two in btcd. [Replay](ScriptVM/opsuccess/) |
| Compare whole spends | btcd and Bitcoin Core agreed on seven deterministic Taproot spends. Recommitting the leaf after changing the leading success byte to OP_RETURN changed both verdicts. The malformed suffix and active consensus flags stayed the same. An unknown leaf version also exercised the upgrade case. [Native replay](ScriptVM/opsuccess/) |
| Change one RISC-V instruction | With identical initial state at the lookup return, changing the two-byte instruction at scanner +234 changed x10 from one to zero in Unicorn. Updating the corresponding decode annotation let Lean decode the replacement and fail at the original success return. [Emulator](RiscV/successscan/) · [Proof mutation](RiscV/negative/) |
| Follow the write-barrier callback | The linked runtime reaches the callback on the signal goroutine, the scheduler goroutine and after a real user-stack switch. The callback reads g.m.p and reaches the buffer processor. The two continuation proofs restore the caller from its represented frame. Unicorn independently checked all three routes to callback entry. [Machine path and remaining work](ScriptVM/README.md#one-byte-returns-and-gos-write-barrier) |

The next scanner proof needs the inline eleven-word tokenizer copy, a decreasing token loop, and the initialized runtime map. The binary represents the cursor and length comparison as signed 32-bit values. The enclosing Bitcoin caller must establish the bound and the separation between frame writes and script storage. [Current handoff](../../docs/next.md)

A clean archive of `94a0fc6` rebuilt btcd with a fresh Go build cache and empty project Lean output, reusing the pinned dependency caches. The ELF SHA-256 was `58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`. The executable replay, root build, headline axiom audit, block 481824 fixture, lint and module audit all passed. [Build flags and replay](RiscV/README.md#rebuild-and-verify)

## 2026-11-29 — Complete empty scan and opcode map hashing

`SuccessScan.returns_false_of_empty` starts at the linked `ScriptHasOpSuccess` entry. For any zero-length slice, it follows the constructor, the inline 88-byte copy, the stopping `Next` call and the scanner's own RET. The result is zero. The proof restores the stack pointer, return address and Go's goroutine register. Its memory guarantee covers every read outside the 416-byte range from entry `sp − 400` through `sp + 15`, inclusive. The stack guard comparison requires more than 272 bytes of slack. As elsewhere, the model assumes successful accesses to the represented RAM. [Return and hypotheses](../../BtcLean/Impl/Btcd/RiscV/SuccessScanEmpty.lean) · [Copy and field widths](../../BtcLean/Impl/Btcd/RiscV/SuccessScanCopy.lean)

| Experiment | Observation |
| --- | --- |
| Mutate the complete empty call | The authentic zero-length scanner returned false for a nil slice and for a nonnil slice whose backing array contained a success opcode. Replacing `C.LI x10,0` at +244 with `C.LI x10,1` made the complete nonnil call return true from the same entry state. The updated decode annotation passed and the original false-return proof failed. [Emulator](RiscV/successscan/) · [Lean control](RiscV/negative/) |
| Read the initializer’s keys | The read-only key literal is 87 bytes at `0x670cb0`. Lean checks every possible opcode against BIP342. At each index the real package initializer passes the corresponding address to `runtime.mapassign`. On return from assignment, indices 0 through 85 advance to the next iteration and index 86 reaches publication. A separate theorem follows the barrier-disabled store to the package global. Proving what the assignments write remains open. [Key equality](../../BtcLean/Impl/Btcd/RiscV/SuccessMapKeys.lean) · [Initializer](../../BtcLean/Impl/Btcd/RiscV/SuccessMapInit.lean) |
| Compute a lookup hash | From `runtime.mapaccess2` entry on a represented nonempty idle map, Lean follows the indirect call to `memhash8`, the fallback and both returns to lookup +102. Its result uses the original key byte, map seed, and process hash key. Unicorn reached the same PC and matched Go's independent full-width multiplication for all 256 opcodes under four seed/key profiles. [Machine theorem](../../BtcLean/Impl/Btcd/RiscV/SuccessMapHashReturn.lean) · [Go replay](RiscV/successscan/hash.go) |

For the next nonempty call, the proof must connect runtime insertion, the probe sequence and equality at the chosen table slot. The byte hash selects candidate slots. The comparison with the stored key determines membership. [Current handoff](../../docs/next.md)

A clean archive of `39809d2` rebuilt the Linux/riscv64 executable with a fresh Go build cache and fresh project Lean output. Only the pinned dependency caches were reused. The full ELF digest again matched `58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`. The executable replay, root build and headline axiom audit passed, as did the block 481824 fixture, lint and module audit. All eight negative controls failed at their intended semantic checks in the clean archive. [Replay commands](../../docs/next.md#how-to-verify-and-update)

## 2026-11-29 — Probing the opcode map

At the hash return, `mapaccess2+102`, the runtime has a 64-bit hash. Its high bits choose a directory entry when there is more than one. Bits above the low seven select the first group under the table mask. The low seven bits form the tag for the eight control bytes. Subtraction can set an extra candidate bit when it borrows across lanes. Two different full keys can also have the same tag. Both cases require comparing the full key. [Directory](../../BtcLean/Impl/Btcd/RiscV/SuccessDirectory.lean) · [Control-byte arithmetic](../../BtcLean/Impl/Btcd/RiscV/SuccessGroupMatch.lean)

| Experiment | Observation |
| --- | --- |
| Select a candidate | The linked code isolates the lowest marked bit and uses a 64-byte trailing-zero table to find a lane. The table lives in writable data, so the theorem requires its pinned bytes to remain present. The map type specifies a 24-byte group, two-byte slots and an element offset of one. [Pinned data](../../BtcLean/Impl/Btcd/RiscV/SuccessProbeData.lean) · [Candidate proof](../../BtcLean/Impl/Btcd/RiscV/SuccessProbeKey.lean) |
| Exhaust a group | A vacancy ends lookup. A group of occupied and deleted lanes advances the probe sequence. Every group in a 128-slot table occurs exactly once in the first sixteen visits. The first-group hit and miss proofs identify every write from the hash return through RET. [Miss instructions](../../BtcLean/Impl/Btcd/RiscV/SuccessProbeMiss.lean) · [Probe order](../../BtcLean/Impl/Btcd/RiscV/SuccessProbeSequence.lean) |
| Populate the live table | The driver starts at the package initializer's first instruction after `makemap` with an empty, preallocated 128-slot map, fixed seed and process keys. Each of the 87 linked assignments copies the expected one-byte key from the authenticated literal. The global stays clear until the publication store. The resulting controls and keys match an independent Go placement calculation. All 178 complete one-byte scripts return the expected scanner Boolean on this heap. The other 78 single-byte inputs are incomplete pushes. [Initializer](RiscV/successscan/initialize.go) · [Scanner replay](RiscV/successscan/nonempty.go) |
| Force a false positive | Both `0x89` and `0x54` reach resident key `0x89` with tag `0x49`. The genuine scanner returns true and false respectively. Replacing the four bytes at `memequal8+12`, `13 b5 12 00`, with `13 05 10 00` changes only equality's Boolean. The same scanner now returns true for `0x54`. Lean decodes the replacement and rejects the byte-equality claim. [Executable mutation](RiscV/successscan/nonempty.go) · [Proof mutation](RiscV/negative/) |

The initializer replay uses sufficient stack and a disabled write barrier. The machine proof of general membership still needs to cover insertion, arbitrary retries and the initialized table supplied by the production caller. The scanner Boolean answers only whether a success opcode occurs. [Spend verification boundary](ScriptVM/README.md#the-tapscript-success-scan)

The entry-to-RET hit and miss theorems compose the hasher, directory and first group using the original caller registers and memory. They restore the stack, return address and goroutine, identify the returned element or zero-value address, and preserve every read outside the combined 168-byte range. Repeated tag collisions and later groups still require a loop invariant. [Complete lookup returns](../../BtcLean/Impl/Btcd/RiscV/SuccessLookupReturn.lean)

For a case where the suffix matters to spending, the genuine scanner continues past `54` in `54 6a` and returns false. The same equality mutation makes it stop and return true. Independently, unmodified btcd and Bitcoin Core both reject a spend committed to `54 6a` at OP_RETURN and accept one committed to `89 6a`. Those two complete spends used the original engines. [Committed spends](ScriptVM/opsuccess/cmd/spends/)

A clean archive of `3f0473d` reproduced the complete ELF hash, `58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`, with a fresh Go build cache and fresh project Lean output. The pinned dependencies were cached. The root build, headline axiom audit, block 481824, lint and module audit passed. The eight instruction changes and the parser-cutoff change each failed at its intended check. Unicorn's live initializer and scanner runs passed, as did the 535 btcd/Lean scans and nine native committed spends. [Replay commands](../../docs/next.md#how-to-verify-and-update)

## 2026-11-29 — Scanner entry to lookup and collision return

Lean now carries an arbitrary represented first byte through the real scanner constructor, its tokenizer copy, `Next`, and the map trampoline. The generated opcode table was checked to have `record[0]` equal to its index for all 256 entries. The machine theorem reads that byte from the scanner's own stack slot rather than assuming it at the map boundary. [Token handoff](../../BtcLean/Impl/Btcd/RiscV/SuccessScanTokenCall.lean) · [ELF record check](RiscV/internal/artifact/images.go)

A first matching map slot holding a success byte returns true from the scanner's original entry through RET and agrees with the independent `.found` result for any represented suffix. For the pinned seed and process keys, `0x54` has the same seven-bit tag as resident `0x89`. The real `memequal8` call rejects it, the map lookup returns false, and a second `Next` reaches exhaustion for the singleton script. That scanner theorem returns false and agrees with `.exhausted`. Both paths restore the original link, stack, and goroutine and preserve reads outside their combined frames. [Success return](../../BtcLean/Impl/Btcd/RiscV/SuccessScanOneHit.lean) · [Collision return](../../BtcLean/Impl/Btcd/RiscV/SuccessScanCollision.lean)

A clean archive of `a29ad4d` rebuilt the pinned ELF with SHA-256 `58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`. The root Lean build, headline axiom audit, block 481824 fixture, lint and module audit passed. Nine negative controls failed at their intended checks. The linked initializer inserted all 87 keys, and the scanner agreed on all 178 complete one-byte tokens on that guest-built table. The equality mutation changed the scanner answer for both `54` and `54 6a`. The default btcd/Lean comparison matched 535 cases, and the native Bitcoin Core/btcd comparison passed nine committed spends. The later insertion-to-hasher theorem at `f124ff0` passed its targeted build, axiom audit and lint. [Replay instructions](RiscV/README.md#rebuild-and-verify)

The linked `runtime.mapassign` proof follows the idle nonnil map path from entry through the indirect `runtime.memhash8` call. It accounts for four frame writes and passes the key pointer and live map seed. The independent Unicorn replay executes all 87 actual insertions after a represented allocator return. Connecting the insertion machine to a general map invariant remains open. [Insertion hash call](../../BtcLean/Impl/Btcd/RiscV/SuccessAssignHash.lean) · [Executable initializer](RiscV/successscan/initialize.go)

The linked byte hasher, ABI thunk and fallback now return to `runtime.mapassign +96`. The entry-to-return theorem gives the exact 64-bit hash from the original byte, map seed and two live process-key words, plus the saved frame memory and preserved link, stack and goroutine. It includes a zero-used map because the insertion path has no used-count premise. [Insertion hash return](../../BtcLean/Impl/Btcd/RiscV/SuccessAssignHashReturn.lean)

The next local theorem executes the linked continuation from `runtime.mapassign +96` to +282. It stores the hash at `sp+88`, changes the map's writing byte at `owner+34` from zero to one, reads the nonnil one-entry directory and loads its first table into `x5`. Its final memory is exactly those two stores. The pre-toggle read and the later directory reads have separate disjointness premises: requiring the writing byte to be disjoint from its own store would make the theorem vacuous. The fixture supplies the stated map header and directory values. The proof does not yet reach the empty control group, `typedmemmove`, publication, or the 87-key invariant. [Table selection](../../BtcLean/Impl/Btcd/RiscV/SuccessAssignTableEntry.lean) · [Guest initializer replay](RiscV/successscan/initialize.go)

The root Lean build, block 481824 fixture, lint, module audit and Go vet passed with the new leaf. Artifact replay checked the unchanged pinned ELF and included the new theorem in its module list. The Unicorn scanner replay passed outside the macOS sandbox: it ran all 87 linked insertions, checked all 178 complete one-byte scripts, and observed the equality mutation. Inside the sandbox, the same host library raised SIGILL in `uc_mem_map` before executing guest code. The host restriction did not affect the Lean or artifact checks.

The initializer replay now stops at both `mapassign +96` and +282 for every inserted key. It checks the live hash against the independent byte hash, then checks the selected table, writing flag and the exact two stores from +96 to +282. It resumes the same guest VM for the key copy and publication checks. The updated replay and Go vet passed outside the sandbox. [Checkpoint code](RiscV/successscan/initialize.go)

For the first key, the selected group is empty. A new local machine theorem follows `runtime.mapassign +282` to +604. It reads the table's 16-group mask, the map type's 24-byte group stride and the selected eight-byte control word. The linked word-at-a-time computation produces zero occupied-key candidates and branches to vacancy search. The postcondition records eight exact stack stores and no heap store. Root build, block fixture, lint, module audit, Go vet and artifact replay passed. Unicorn stopped at +604 on the first insertion, checked the mask, group pointer, register values and eight writes, then resumed the same VM through the remaining 87 insertions. The proof has explicit all-empty-control and frame-separation premises; later occupied groups still need a separate path. [Empty-group theorem](../../BtcLean/Impl/Btcd/RiscV/SuccessAssignEmptyGroup.lean) · [Replay checkpoint](RiscV/successscan/initialize.go)

The +604 postcondition now also records `x13 = 0`, which the linked instruction set at +312 and the next vacancy path reads at +742. The pinned guest replay checks the same register. The targeted Lean build, Go vet and Unicorn replay passed after this strengthening; the entire root gate was last run before it. [Proof boundary](../../BtcLean/Impl/Btcd/RiscV/SuccessAssignEmptyGroup.lean)

The direct-push path exposed a decoder gap in the local ISA model. Its linked parcels at `Next +222`, +224 and +226 are `C.SRAI`, `C.AND` and `C.SUB`. The model now decodes the first and third and executes arithmetic right shift with `BitVec.sshiftRight`; the existing AND case covers the middle parcel. A named theorem checks all three exact decodings, and the targeted machine build passed. The direct-push path proof and its combined gates are still in progress. [ISA comparison](../../wiki/isa-models.md) · [Official compressed ISA](https://docs.riscv.org/reference/isa/v20260120/unpriv/c-st-ext.html)

## 2026-11-29 — Three local machine continuations

The direct-push theorem now executes `Next+206` to +238 for `02 aa bb` with
position zero and length and capacity three. It checks the two frame writes,
compressed arithmetic and resulting register file. The proof stops before
payload publication or cursor mutation. The processor theorem executes
`runtime.wbBufFlush1` from entry to its computed-word-count capacity branch
with threshold 512, including
its 96-byte frame, P cursor read and exact return-address spill; neither
successor's heap work nor the reservation retry is included. [Direct push](../../BtcLean/Impl/Btcd/RiscV/TokenizerDirectPush.lean) · [Processor](../../BtcLean/Impl/Btcd/RiscV/FlushWorkPrefix.lean)

The first empty map group continues from `runtime.mapassign+604` to +820.
The linked de Bruijn table selects lane zero and leaves 112 growth slots in
the preallocated fixture. This local theorem preserves memory. The preceding
leaf now states `x13=0` explicitly at +604. The guest initializer checks both
boundaries on its first key, then executes all 87 insertions; the complete
one-byte scanner checks still pass on the resulting heap. These local
theorems do not yet establish the inserted table invariant or compose a
single assignment entry theorem. [Vacancy proof](../../BtcLean/Impl/Btcd/RiscV/SuccessAssignVacancy.lean) · [Guest checkpoint](RiscV/successscan/initialize.go)

## 2026-11-29 — Cursor, copy-call and buffer-reset continuations

For the concrete three-byte script `02 aa bb`, the linked tokenizer proof now
composes the payload-bound fallthrough with its cursor store and reaches
`Next+244` with cursor three. It stops before the barrier flag read or token
publication. The pinned guest replay checks the two prior frame stores, the
cursor store, full register file, unchanged script bytes and no published
token. A legal mutation replaces `C.ADD x6,x12` at +238 with `C.ADD x6,x11`;
the altered decode compiles but the unchanged cursor theorem fails at its
postcondition. [Cursor theorem](../../BtcLean/Impl/Btcd/RiscV/TokenizerDirectPayload.lean) · [Replay](RiscV/tokenizer/direct_push.go) · [Negative control](RiscV/negative/main.go)

The first empty map insertion now has a composed +604-to-`typedmemmove` theorem.
The linked suffix chooses lane zero and passes the key type, inline destination
and original key pointer to the callee. It records two ordered stack writes
and stops before copy effects. The guest replay snapshots the map heap before
that call, checks its registers and writes, then resumes all 87 insertions and
complete scanner cases. The earlier assignment prefix and later insertion
invariant remain separate obligations. [Composed call](../../BtcLean/Impl/Btcd/RiscV/SuccessAssignFirstCopyCall.lean) · [Guest checkpoint](RiscV/successscan/initialize.go)

The ordinary GC processor suffix saves two registers and resets `P.wbBuf.next`.
A composed theorem reaches this reset at `wbBufFlush1+78` from entry for a
computed count at most 512, with explicit text, stack and P cursor separation.
The guest replay checks the reset after three supplied words; 513 words take
the other branch. A caller still must prove cursor validity before interpreting
the computed count as occupancy. The shading check, buffered-pointer scan and
reservation retry remain open. [Composed processor](../../BtcLean/Impl/Btcd/RiscV/FlushWorkThroughReset.lean) · [Guest checkpoint](RiscV/onebyte/flush.go)

The integrated second tranche passed `lake build` (1,095 jobs), `lake test`
(block 481824), `lake lint`, `lake exe module-audit`, Go vet, and the
artifact/Lean replay against ELF SHA-256
`58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`.
All ten negative controls passed, including the new direct-push C.ADD change.
The pinned Unicorn `onebyte`, `tokenizer` and `successscan` drivers passed with
the new +78, +244 and key-copy-call checkpoints. Independent review found no
actionable proof or replay defect. It prompted tighter wording: the map theorem
assumes only a selected empty group and growth count, and the GC theorem
computes a word count without proving its cursor is valid. Publication remains.

## 2026-11-29 — Independent Script Boolean rule

`ScriptCheck` is still only a function type, so the machine leaves need an
independent execution rule to refine. The first value leaf defines Script
Boolean interpretation over raw stack bytes: all-zero strings and negative
zero are false; any nonzero byte before the final position is true. A theorem
characterizes these as the only false encodings; six build-time vectors
separate `00 80` from `80 00`. Bitcoin Core's `CastToBool` and its script-test
corpus were inspected as external references; no native Core differential run
was made for this new leaf, and the complete conditional and spend verdict are
not claimed. [Lean rule](../../BtcLean/Script/Bool.lean) · [Core source](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/interpreter.cpp#L46-L63) · [Core script vectors](https://github.com/bitcoin/bitcoin/blob/v28.0/src/test/data/script_tests.json)

## 2026-11-29 — Typed-copy, shading and direct-push branch boundaries

The authenticated `internal/runtime/maps.typedmemmove` wrapper image is 48
bytes at `0x7a9f0`, with symbol SHA-256
`c6c58659c763d1073c76feda332ff576bbfaf2b95780b9471ab12d3314c3673e`.
Its normal-stack theorem checks the goroutine guard, the 32-byte frame, both
return-address stores and intact key-type, destination and source arguments
at `runtime.typedmemmove` entry `0x7a928`. The pinned guest's first insertion
reaches that same endpoint with an unchanged map heap, then resumes all 87
inserts. The copy body and map invariant remain open. [Wrapper proof](../../BtcLean/Impl/Btcd/RiscV/SuccessTypedCopy.lean) · [Guest replay](RiscV/successscan/initialize.go)

From `wbBufFlush1+78`, a local theorem reads the global shading flag and
reaches +100 for zero or +124 for nonzero, without writes. The guest replay
checks both values after the ordinary P cursor reset. From the concrete
`02 aa bb` direct-push cursor store at `Next+244`, another theorem reaches
the disabled successor +272 or the linked `gcWriteBarrier2` trampoline
`0x282080`, retaining the old opcode pointer and return PC. The guest replay
checks both flags and no further writes. The shading scan, direct-push token
publication and both eventual returns remain open. [Shading proof](../../BtcLean/Impl/Btcd/RiscV/FlushWorkShadeBranch.lean) · [Direct-push proof](../../BtcLean/Impl/Btcd/RiscV/TokenizerDirectBarrierChoice.lean)

The integrated third tranche passed `lake build` (1,100 jobs), `lake test`
(block 481824), `lake lint`, `lake exe module-audit`, Go vet and artifact
replay against ELF SHA-256
`58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`.
All ten negative controls and the pinned Unicorn `onebyte`, `tokenizer` and
`successscan` drivers passed. An independent review found no reachable proof
or replay defect and identified stale wording about the shading check, now
corrected in the code tour and handoff. The full Script spend theorem remains
open.

## 2026-11-29 — Copy, zero-shading and direct-push continuations

The pinned 92-byte `runtime.typedmemmove` symbol at `0x7a928` has SHA-256
`1a86e39ec93cc824d94d03f7de08530fdc0fad5a998a4f685b33fc00ec2a5081`.
On a distinct-pointer, disabled-barrier path, the linked theorem reads the
key type's size one and reaches `runtime.memmove` at `0x81c60` with exact
destination, source, length and 40-byte frame. The first-insertion guest
checks the same endpoint, two ordered return-address stores and unchanged
map heap, then resumes all 87 insertions. The byte copy and its return are
still open. [Runtime prefix](../../BtcLean/Impl/Btcd/RiscV/SuccessRuntimeTypedCopyPrefix.lean) · [Guest checkpoint](RiscV/successscan/initialize.go)

With the global shading byte zero, the linked processor continues from
`wbBufFlush1+100` to its common scan header at +184. It saves two words on
the stack and initializes scan registers without reading buffered pointers.
The guest checks those exact stores and registers. For the concrete
`02 aa bb` direct push, the disabled-barrier continuation stores the opcode
record, payload length, capacity and pointer, then returns true through the
linked epilogue. Lean proves three local segments; their representation
premises remain to be composed from the width branch. The guest executes
the full continuation on one VM and checks the return frame. [Zero-shading proof](../../BtcLean/Impl/Btcd/RiscV/FlushWorkZeroShade.lean) · [Push publication](../../BtcLean/Impl/Btcd/RiscV/TokenizerDirectPublishPrefix.lean)

The fourth tranche passed `lake build` (1,104 jobs), `lake test` (block
481824), `lake lint`, `lake exe module-audit`, Go vet and artifact replay
against the same pinned ELF. All ten negative controls and the pinned Unicorn
`onebyte`, `tokenizer` and `successscan` drivers passed. An independent review
checked the new theorem premises, decoded instruction paths, guest stop/resume
assertions, artifact binding and documentation, with no actionable finding.
The complete Script spend theorem remains open.

## 2026-11-29 — One-byte copy, zero-word scan and direct-push return

The pinned `runtime.memmove` symbol is 816 bytes at `0x81c60`, with SHA-256
`eb12a2bbfdb84c308645d95943b4959c8e8c3fe974b893f7ece4862b49480ebe`.
Two Lean theorems execute the linked one-byte path through RET. Each reads the
source byte and makes exactly one destination-byte store. The first initializer
insertion has destination `1,081,688` below source `6,753,456`, so its guest
execution takes the forward path, increments both pointers and returns with
zero remaining length. The backward-order theorem covers a separate path.
The typed-copy callers' returns, remaining assignment writes and 87-key table
invariant are still open. [Copy proof](../../BtcLean/Impl/Btcd/RiscV/SuccessMemmoveOneByte.lean) · [Guest checkpoint](RiscV/successscan/initialize.go)

From `wbBufFlush1+184`, a local theorem skips three represented zero buffered
words in finite iterations, leaving memory unchanged and reaching the exit
branch at +648. The guest checks the first iteration and then the remaining
two against exact registers, PC and stores. The caller still owes a valid P
cursor; nonzero pointer processing, flush return and reservation retry are
open. [Scan proof](../../BtcLean/Impl/Btcd/RiscV/FlushWorkScanFirst.lean) · [Guest checkpoint](RiscV/onebyte/flush.go)

For the concrete `02 aa bb` direct push, a composed theorem follows the
represented width branch through disabled-barrier publication and RET. It
states a true return, restored stack and exact final memory under explicit
post-store flag, record-width and saved-return readbacks. The independent
`Token.read` literal result is checked separately. The production-entry
readbacks, final heap-to-token bridge, enabled barrier and malformed pushes
remain open. [Composed proof](../../BtcLean/Impl/Btcd/RiscV/TokenizerDirectComplete.lean)

The integrated tranche passed `lake build` (1,108 jobs), `lake test` (block
481824), `lake lint`, `lake exe module-audit`, Go vet and artifact replay
against ELF SHA-256
`58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`.
All ten negative controls and the pinned Unicorn `onebyte`, `tokenizer` and
`successscan` drivers passed. The first guest checkpoint exposed an initial
backward-branch assumption: the actual destination is below source. The
forward theorem and guest register assertion now match that observed path.
An independent report-only review found no actionable defect in the proof
premises, guest checks, artifact binding or nearby address-order paths.

## 2026-11-29 — Typed-copy return, flush exit call and direct-push entry reads

The forward one-byte copy now composes with the linked
`runtime.typedmemmove` epilogue. After `runtime.memmove` returns at +72, the
epilogue reloads the wrapper return address, restores the 40-byte frame and
retires RET without a further store. The composed theorem carries the one
destination-byte write from the runtime entry to that return. The guest
checks the same return registers and zero new writes before resuming the
initializer. The wrapper and `mapassign` return paths remain open.
[Typed-copy return](../../BtcLean/Impl/Btcd/RiscV/SuccessTypedCopyReturn.lean) · [Guest checkpoint](RiscV/successscan/initialize.go)

With three zero buffered words and x9 zero, the linked scan exit at
`wbBufFlush1+648` passes its saved bounds to
`runtime.(*gcWork).putObjBatch` at `0x3fba0`. The theorem specifies the
complete call registers, link address, unchanged memory and readable frame
words. The guest maps the 340-byte target from the pinned ELF using symbol
SHA-256 `0125aebc7d2eae974e23c6274610bf70fd0bc6791a6e9b5c954da7c33acbe542`
and stops before executing the callee. Its body, nonzero pointers and the
reservation retry remain open. [Exit proof](../../BtcLean/Impl/Btcd/RiscV/FlushWorkZeroExit.lean) · [Guest checkpoint](RiscV/onebyte/flush.go)

The concrete disabled-barrier `02 aa bb` direct-push proof no longer needs
post-store flag, opcode-width or saved-return values as unrelated caller
assertions. A new entry theorem derives each readback from initial memory
and separation of the frame, cursor and publication stores. The caller still
owes those entry and separation premises, plus the represented width-branch
state. Reading the final heap back into the independent `Token.read` result
remains open. [Entry readbacks](../../BtcLean/Impl/Btcd/RiscV/TokenizerDirectReadbacks.lean)

The integrated tranche passed `lake build` (1,111 jobs), `lake test` (block
481824), `lake lint`, `lake exe module-audit`, Go vet, and artifact replay
against the same pinned ELF SHA-256
`58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`.
The pinned Unicorn `onebyte`, `tokenizer` and `successscan` drivers passed.
All ten negative controls rejected their altered implementations or parser
table as expected. Independent review found one missing axiom-audit
registration for the saved-frame composition. It is now registered, and
`lake build Tests.AxiomAudit` passes without warnings. The reviewer found
no remaining actionable defect.

## 2026-11-29: Parallel proof issues and static-allocation scope

The [Loom pilot](https://github.com/Roasbeef/btclean/issues/3) and
[two-track Script spend plan](https://github.com/Roasbeef/btclean/issues/4)
are filed. The pilot measures accepted proof packets from disjoint worktrees;
the two tracks build an independent executable `ScriptCheck` and a theorem
about the authenticated btcd instructions. Neither issue changes the full
spend acceptance gate.

The pinned ELF reports Go 1.26.11 and `txscript/v2` v2.0.0. In that module,
`successOpcodes` is a map of 87 byte keys, and `ScriptHasOpSuccess` queries it
after each successful tokenizer step. A static 256-bit lookup could remove this
particular map initialization and lookup from a rebuilt executable. The same
source still stores pointer-bearing tokenizer fields, appends to Script stacks,
dispatches through prevout and signature-verifier interfaces, and uses maps
for signature and sighash caches. These are source observations, not a measured
before/after call graph. [Static pilot](https://github.com/Roasbeef/btclean/issues/2) ·
[Go runtime write barrier](https://github.com/golang/go/blob/go1.26.11/src/runtime/mwbbuf.go)

The recommended first experiment is the static success lookup, followed by an
ELF rebuild and a comparison of reachable runtime symbols. If it cuts the
scanner proof surface, the next candidate is a tokenizer representation that
stores an opcode index and byte offsets. A broader fixed-storage engine needs
its own measurement and source-equivalence proof. The existing instruction
theorems remain bound to the unchanged ELF; a modified ELF needs separate
authentication and refinement, with reuse possible for unchanged symbols and
premises. [Artifact decision](decisions.md#d2--share-the-bitcoin-rule-and-verify-each-executable)

## 2026-11-29 — Goose spike and the strategy change

The one-byte and success-scan proofs had reached the write barrier, the GC
buffer flush and map insertion, and the finality helper had not predicted that
cost. Two measurements decided whether to continue.

A Goose spike on the `script-verify` branch of `roasbeef/btcd` (based on
v0.26.0, `280d4d2`) translated with Perennial pin `4b18a8f`. All of
`txscript/v2` v2.0.0 translated with zero errors: 347 function bodies and about
31.8K lines of output. `secp256k1/v4` was rejected for two overlapping struct
copies (`*f = *val`) and one function-literal initialiser. `secp256k1/v4/ecdsa`
was rejected for a package-variable initialiser. Perennial at that pin has no
model for 13 of the 28 imported packages and no total-correctness logic.

| Verified Garbage at `090a9df` | Lean lines |
| --- | --- |
| Total | 5.25M in 18,098 files |
| Proof | 4.74M, of which 156K is shared framework |
| Impl | 401K |
| Spec | 33.6K |
| Trusted base | 19.7K |
| RISC-V alone | 47K impl, 550K proof |

Against that, the btcd proofs here cost about 16 Lean lines per instruction
(about 650 steps in about 11.7K lines) and are tied to one build's offsets. The
comparison is a size measurement of another project, not a claim about our
proof effort for a full engine.

The independent-rule leaves landed on `ccr-5951c268-m40tlj` were checked
against external vectors. All 19 official BIP340 vectors pass for Schnorr
verification. All 500 rows of Bitcoin Core's `sighash.json` and every worked
BIP143 example agree with the legacy and BIP143 sighash definitions. The
interpreter core, ECDSA with strict and lax DER and BIP341 are in progress and
have no results yet. Fork refactors 1 to 4 are pushed (`4280bd2`, `7b28b5b`,
`f1ee5a7`, `42b28e3`); 5 to 10 are in progress.

The strategy changed: write the independent `ScriptCheck` first, move the
primary btcd claim to Go source of the fork, and treat the binary proofs as
later rungs with Go runtime paths as named contracts. The instruction level
remains the end claim. The Lean toolchain migration to Perennial's version is on
a separate branch and is not yet merged. [Verification ladder](../../wiki/verification-ladder.md) · [Decisions D7 to D13](decisions.md#d7--write-the-independent-rule-before-extending-machine-proofs) · [Fork route](ScriptVM/README.md#the-fork-route)

## 2026-11-29 — The complete rule, the fork corpus and one kernel

Later the same day, the independent rule, the fork and the Go proof setup all
advanced. The earlier entry recorded the interpreter core, ECDSA and BIP341 as
in progress; they have landed, with the spend modes.

**Complete rule against Bitcoin Core v28.0.** The rule agrees with Core on 750
of 750 runnable rows of `script_tests.json` (verdict and error name), 120 of
120 rows of `tx_valid.json`, 70 of 70 script-decided rows of `tx_invalid.json`,
and 4,136 of 4,136 checks over all 2,244 entries of `script_assets_test.json`
(Taproot script paths, annexes, Tapscript signatures). The interpreter layer
alone agrees on the 767 `script_tests.json` rows that need only it. ECDSA has
66 Wycheproof rows in the build. The BIP341 wallet vectors agree on every
entry. The build keeps a 22-entry asset sample; the full asset run is manual
and takes about an hour and a half. Not judged: 457 `script_tests.json` rows
that expect failure only under a policy flag. After the spend-modes
merge, `lake build` (1,494 jobs, with the axiom audit), `lake exe module-audit`
(66 types, no violations) and `lake test` passed on Lean 4.34.1.

**Fork corpus.** The fork's ten refactors and two specification alignments
are twelve commits ending at `ebe90b4`. A verdict corpus test records the exact verdict of all
6,735 spends in `script_tests.json`, `tx_valid.json`, `tx_invalid.json` and the
Taproot reference tests, against a golden file generated from untouched
v0.26.0. Every commit matches it, and txscript's own tests stayed green at each
step. Goose still translates the package with zero errors.

**Specification alignment at the boundary.** Exact accept and reject
contracts for the crypto boundary were tested against an independent reading
of BIP340 and BIP341. Where the library and the specification differed, the
fork follows the specification: `ef77b52`, range check on Schnorr `s` at the
boundary, per BIP340; `ebe90b4`, TapTweak range check at the boundary, per
BIP341. Behaviour is aligned with the specification; see the fork commits. The
decision is
[D14](decisions.md#d14--align-the-fork-with-the-bips-where-the-library-differs).

**One kernel.** `wpIsFinalizedTransaction_isLockTimeSatisfied` in
`EndToEnd.lean` checks the translated `IsFinalizedTransaction` against
`TxBody.isLockTimeSatisfied` in one kernel; its axioms are the standard three.
The Perennial subset of `lake build GoProof` took 1,503 jobs in about 9.3
minutes on 4 cores, with about 4.2 GB peak memory.

**Snapshot.** The Goose snapshot of the spend path at `ebe90b4` has about 25.3K
lines, 235 txscript function bodies and 18 modules. The generator drops 40
declarations (`TxscriptGoose/Dropped.txt`). Goose rejected nothing. Ten
boundary function bodies are absent because they call btcec, secp256k1 or
ripemd160. The first Script triples are proved: `wpAsBool`,
`wpCheckMinimalDataEncoding`, `wpMakeScriptNum` and `wpPushByteArray`. The
stack methods, the tokenizer and the cryptographic contracts are in progress.
[Decisions D14 to D16](decisions.md#d14--align-the-fork-with-the-bips-where-the-library-differs) · [Go proof setup](README.md#one-kernel-for-the-rule-and-the-go-proof)

## 2026-11-30 — Handlers, signature models, sighash and the lax parser

This entry records what is in the tree, counted from the source. No `lake`
build was run in the documentation change that wrote it; the build and axiom
status of each module is whatever its own commit recorded.

**Snapshot.** `Verification/Btcd/TxscriptGoose/` is the Goose translation of
the fork at `b2f0ec5`: about 26.3K lines, 238 txscript function bodies, 19
modules, 38 declarations dropped (`Dropped.txt`, 40 lines). Eight boundary
function bodies are absent (`Ripemd160`, `ECDSAPubKeyParses`,
`ECDSAVerifyRS`, `SchnorrPubKeyParse`, `SchnorrSignatureParse`,
`SchnorrVerify`, `TaprootOutputKey`, `taprootOutputKeyFromTweak`).

**Handlers.** Counting the distinct `theorem refines_opcode…` declarations
under `Verification/Btcd/Txscript/` gives 64 of the 69 handlers: 20 in the
top-level `Engine/` modules, 18 in `Engine/Arith/`, 16 in `Engine/Rearrange/`
and 10 in `Engine/Push/`. The signature opcodes are counted separately below. Two lifts were
added for the new families: `StackHandlerData` with `HandlerRefinesOn`
(`Push/Lift.lean`), for stack functions that depend on the opcode's data or
value byte, and the interface `LockTimeRep` (`Push/LockTime.lean`) for the two
lock-time handlers. `OP_0` is stated for empty data only. The lock-time
threshold constant is a hypothesis of the two lock-time theorems. The numeric
and lock-time theorems are for MINIMALDATA off.

**Signature opcodes.** `Engine/Sig/` (14 files, about 2.5K lines with its
audit) holds Go-order models of `OP_CHECKSIG`, `OP_CHECKSIGVERIFY`,
`OP_CHECKSIGADD`, `OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY` as pure Lean
functions, with `checkSig_agrees`, `checkMultiSig_agrees`,
`checkSigAdd_agrees` and `multiSigLoop_agrees` relating them to the rule. The
interface `SigRep` (`SigRep.lean`) lists what the engine extras must expose; it
states no triple. The orders of signature removal, encoding checks and the
dummy-element check are findings 16 and 17 of the
[register](findings.md).

**Sighash and crypto.** `Sighash/` has the transaction predicates
(`ownMsgTx`, `ownPrevOuts`), serialization helpers, the five hash-cache
helpers (`wpCalcHashPrevOuts`, `wpCalcHashSequence`, `wpCalcHashOutputs`,
`wpCalcHashInputAmounts`, `wpCalcHashInputScripts`) and the BIP143 sighash
`wpCalcWitnessSignatureHashRaw`, over the contracts bundled as
`SighashContracts`. `Crypto/LaxDer.lean` proves the Go `parseDERLax` returns
`Der.parseLax` for every input (`wpParseDERLax`); `wpECDSAVerify` follows from
the one leaf contract `ECDSAVerifyRSContract`. The hypotheses
`SliceInt32Semantics`, `SliceInt32LowSemantics`, `VerifyNegSInvariant` and
`DoubleHashHContract` no longer exist; `OP_HASH256` goes through the
translated `chainhash.DoubleHashH` (`wpDoubleHashH`). The fork follows Core's
lax DER parser (`06a0fee`) and Core's `FindAndDelete` (`b2f0ec5`).

**Later landings.** The `FindAndDelete/` triples: `wpPushEncoding`,
`wpScriptOpEnd`, `wpFindAndDelete`, `wpRemoveSignature` and
`wpRemoveOpcodeRaw`, so the Go `findAndDelete` equals the Lean one (register
12). The sighash triples in `Sighash/`: the BIP143 hash
(`wpCalcWitnessSignatureHashRaw`), the cache constructor `wpNewTxSigHashes`
(assumes `HashEqualsSemantics`), the Taproot hash
(`wpCalcTaprootSignatureHashRaw`) and the legacy hash for every hash type
(`wpCalcSignatureHash`, with `shallowCopyTx` and the legacy copy model under
it). The legacy-mode refinements `refines_opcodeCheckSig_legacy` and
`refines_opcodeCheckSigVerify_legacy`, their `…_legacyProved` variants, which
take signature removal and the legacy hash from the triples above, and the
witness v0 refinements `refines_opcodeCheckSig_witnessV0` and
`refines_opcodeCheckSigVerify_witnessV0`. Their preconditions are registered
as findings 18 to 24; [Sighash](Txscript/Sighash/README.md) and
[FindAndDelete](Txscript/FindAndDelete/README.md) list the claims.

**Open.** Tapscript `OP_CHECKSIG`, `OP_CHECKSIGADD` and `OP_CHECKMULTISIG`
(in progress); Taproot verification helpers; witness program verification;
`NewEngine`, `dispatchOpcode`, `executeOpcode`, `Step`, `Execute`; the
top-level theorem; discharging the stated preconditions at engine level; the
MINIMALDATA-on cases; the opcode tables as a heap hypothesis. [Engine guide](Txscript/Engine/README.md) · [Signature models](Txscript/Engine/Sig/README.md) · [Register](findings.md)

## 2026-11-30 — The Go-source statement for every spend

This entry lists what landed since the previous entry. No build was run for
the documentation change; the statements are in the tree, and each directory's
`Audit.lean` checks the axioms of its theorems. The count of the earlier entry
(64 of the 69 handlers with a `HandlerRefines` or `HandlerRefinesOn` theorem)
was not recounted.

**Fork commits.** `47c2e87`: `NewEngine` builds the sighash cache when none is
supplied. `a7338a8`: the spend path builds the canonical push of a nested
witness program and the P2PKH template directly. `9c0c0db`: witness programs
are recognised byte by byte. With the last two, the `standard.go` and
`taproot.go` declarations the spend path calls are translated with their
bodies.

**Snapshot.** The Goose snapshot was regenerated at `47c2e87` and again at
`9c0c0db`: about 26.8K lines, 251 txscript function bodies and 20 modules, with
38 declarations dropped and listed in `TxscriptGoose/Dropped.txt`. Goose
rejected nothing. The `standard.go` contracts and the control-block constants
and leaf-version byte of `taproot.go` are proved from the translated bodies
(`Engine/Setup/WitnessContractsProved.lean`, `Taproot/ContractsProved.lean`).

**Tapscript and multisig handlers.** Go triples for the remaining signature
handlers in `Engine/Sig/Go/`: tapscript `OP_CHECKSIG(VERIFY)` and
`OP_CHECKSIGADD` (`refines_opcodeCheckSig_tapscript`,
`refines_opcodeCheckSigAdd`), and `OP_CHECKMULTISIG(VERIFY)` in legacy, witness
v0 and tapscript scripts (`refines_opcodeCheckMultiSig_legacy`,
`…_witnessV0`, `…_tapscript`). In a taproot context the multisig handlers
return a non-nil error, as the rule does (BIP342). Each of the five signature
handlers now has a `SigHandlerRefines` or `HandlerRefines` theorem in every
script mode it runs in.

**Taproot commitment verification.** `Taproot/`: `wpTapLeafHash`,
`wpTapBranchHash`, `wpTapscriptRootHash`, `wpParseControlBlockFields`,
`wpVerifyTaprootLeafCommitmentFields` and `goScriptPath_iff` against the rule's
`verifyScriptPath`; the key-path `taprootSigVerifier.Verify`
(`wpTaprootSigVerifierVerify`) and the `verifyTaprootKeySpend` wrapper
(`wpVerifyTaprootKeySpend`, in `Engine/Setup/`).

**Dispatch, `executeOpcode` and `Step`.** `Engine/Loop/`: `wpDispatchOpcode`
(the 256-way switch calls `handlerOf n`, in eight modules of 32 bytes each),
`HandlerTable` and `handlerTable_of_proved`, `refines_executeOpcode` (the
fork's order of the generic checks gives the rule's verdict), `refines_step`
with the invariants `StepInv` and `CodeInv`, the end-of-script branch
`refines_step_end`, and, for a recorded witness program,
`refines_step_end_witness`.

**Engine setup and `wpNewEngine`.** `Engine/Setup/`: the concrete extras and
views over the fork's `Engine` struct, the previous-output helpers, and
`wpNewEngine`: `NewEngine` returns an error and the rule fails the spend, or
returns the engine representing the rule's initial state.

**`wpVerifyWitnessProgram`.** The witness-program method for witness v0,
Taproot and the versions without rules, with `witnessOutcome_rule` relating
each outcome to the rule's `verifyWitnessProgram`.

**Standard-library facts.** `Std*` modules prove from translated bodies:
`bytesEqualContract_proved`, `bytesCompareContract_proved`, the
`bytes.Buffer` contracts (`SighashContracts.ofStd`),
`littleEndianUint16Spec_of_global` and `littleEndianUint32Spec_of_global`,
`wpErrorsAsScript` and `wpErrorsAsEcdsa`, and `wpCheckSignature_nil` and
`wpCheckSignature_of_cache` (the last given `SigCacheMethodContract`).
`Txscript/Init/` reduces the `LittleEndian` specifications to the variable's
address being non-null. Package initialisation, the lock-time threshold
constant and array equality stay assumptions
([why](Txscript/Init/README.md)).

**MINIMALDATA on.** The `*Minimal*` modules: `HandlerRefinesStrict`
(accept-only: a nil error comes with the rule's result and a rule failure with
a non-nil error), the `…_minimal` and `…_strict` theorems of the numeric,
`OP_PICK`, `OP_ROLL`, lock-time, multisig and `OP_CHECKSIGADD` handlers,
`wpCheckMinimalDataPush`, `HandlerTableMinimal` with `DispatchCoverMinimal`,
`refines_executeOpcode_minimal` and `refines_executeOpcode_tableMinimal`. The
loop and the top-level theorems are not lifted to it.

**`wpExecute` and the top-level theorems.** `wpExecute`, and for every spend
`wpExecuteLoop_any` and `wpExecute_any`: `Execute` returns `nil` exactly when
the spend's engine-order verdict holds. `newEngine_execute_any`: for a spend
meeting the assumptions listed in the
[proof guide](README.md#the-go-source-statement), `NewEngine` returns an error
and `verifyScript` fails the spend, or returns an engine on which `Execute`
returns `nil` exactly when `verifyScript` accepts, for legacy, P2SH, native
and nested witness v0, Taproot key and script path, and witness versions
without rules. `newEngine_execute_any_scriptCheck` is the same against
`scriptCheck`. The assumptions not recorded before are findings 25 to 30 of
the [register](findings.md). The statements are partial correctness.

**Open.** The assumptions of the theorem (cryptographic contracts,
standard-library and package-state facts, caller facts, flag conditions, size
bounds, the recorded-program condition), MINIMALDATA on in the loop, and the
binary rung. [Issue #10](https://github.com/Roasbeef/btclean/issues/10) ·
[Issue #7](https://github.com/Roasbeef/btclean/issues/7)

## 2026-11-30 — Four assumptions proved at `730d3af`

**Fork commit.** `730d3af` writes `LockTimeThreshold` as the integer
`500000000`, tests the null outpoint's hash in `newTxSigHashes` with
`bytes.Equal(outpoint.Hash[:], zeroHash[:])`, and converts `Depth()` to `int`
before `make` in `getStack`.

**Snapshot.** Regenerated at `730d3af`: about 26.9K lines, 251 txscript
function bodies and 20 modules, 38 declarations dropped. The generator now
also translates `LockTimeThreshold` (`consensus.go`) and the body of
`wire.VarIntSerializeSize`.

**Proved.** `getStackContract_holds` and `varIntSerializeSizeContract_holds`
(`Engine/Setup/WitnessProgramContractsProved.lean`); `wpNewTxSigHashes`
through `bytesEqualContract_proved`; the lock-time handlers unfold the
translated constant. `ExecHyps` loses `threshold`, `hashEquals`, `getStack`
and `varIntSize`, and `HashEqualsSemantics` no longer exists.
`GetStackContract` now asks for a stack of fewer than `2 ^ 31` items, which
every caller has. `lake build GoProof` passes (3,097 jobs).

## 2026-11-30 — Fewer hypotheses on the Go-source statement

**Script builder.** `NewEngine` builds its canonical push with
`canonicalDataPushScript` and no longer reaches the script builder. The
`ScriptBuilderContract` structure, the `builder` and `builderSpec` fields of
`ExecHyps` and the matching parameters of `wpBuildWitnessProgram` and
`wpNewEngine` are removed. `lake build GoProof` passes (3,097 jobs).

**Recorded programs that read as false.** `hprog` no longer covers version 0
programs or the TAPROOT flag off. With the flag off, `verifyWitnessProgram`
returns early for an unwrapped 32-byte version 1 program and the final
`CheckErrorCondition` reads the program, as the rule's true-top check does
(`done_accept_top`, used in `witness_join`). For a version 0 program reading
as false the theorem now assumes `hcommit`: the SHA-256 and the HASH160 of
the witness's last element read as true. From it the rule rejects the program
(`okB_verifyWitnessProgram_v0`, through `run_payToWitnessKeyHashScript_error`
for P2WPKH), and the loop state carries `StageRel.falseProg` in place of
`progTrue`. `lake build GoProof` passes (3,097 jobs).

**Witness items.** `StepInv` and `NextOK` now admit a stage starting on up to
`2 ^ 30 - 4` elements instead of 1,000; a successful rule step still leaves at
most 1,000, and the handler template's `2 ^ 30` bound is unchanged. A version
0 witness script may therefore start on more than 1,000 witness items, and
the first step's stack-size check applies in Go as in the rule. `SpendKinds`
loses `items`, `refines_step_end_witness` and `witness_join` lose `hwl`, and
`newEngine_execute_any_scriptCheck` loses `hitems`. The witness size bound
becomes `goWitnessSize + 50 < 2 ^ 30` (it was `2 ^ 31`), which bounds the
item count below the `2 ^ 30` of the handler template. `lake build GoProof`
passes (3,097 jobs).

## 2026-11-30 — MINIMALDATA on, from `OP_CHECKSIG` to `NewEngine`

**What the rule says.** The Lean rule's `Flags` carries only consensus bits;
it reads every number with `ScriptNum.read false` and has no minimal-push
check. btcd with MINIMALDATA set also rejects non-minimal pushes and number
operands, so the statements with the bit set are accept-only.

**`OP_CHECKSIG(VERIFY)`.** The handlers pop byte arrays and never read the
bit. `wpOpcodeCheckSigLegacy(Proved)`, `wpOpcodeCheckSigWitnessV0`,
`wpOpcodeCheckSigTapscript` and `checkSig_agrees` now assume
`PolicyOffMinimal`. `refines_opcodeCheckSig(Verify)_{legacy,witnessV0,
tapscript}_minimal` are the exact refinements under the `…Minimal` covers
(`TapSigCoverMinimal` is new). `HandlerTableMinimal` gains these six fields;
no byte of `DispatchCoverMinimal` asks for the bit clear.

**`NewEngine`.** `Setup.wpNewEngine` assumes `PolicyOffMinimal`; with the bit
set it stores `true` in both stacks' minimal-data flags (a `wp_join` over the
`hasFlag` branch), and `NewEngineFrame.dstackMinimal`/`astackMinimal` record
the bit. `ExecTop`/`ExecWitnessTop` pass `hpol.toMinimal` and
`hpol.minimalData`.

**The loop and the top level.** `StepMinimal.lean` has the accept-only
`Step` (`refines_step_strict` and its `StepInv` and concrete forms). The
`Exec…Minimal` modules restate the loop in the namespace `Exec.Minimal`
over a `StageRel` with the minimal-data flags equal to the bit and
`PolicyOffMinimal`; the proofs are the originals with the accept-only
`executeOpcode`, one more branch where it fails on a rule success, the post
`EndPostStrict` and `DispatchCoverMinimal`. `Exec.Minimal.newEngine_execute_any`:
under the assumptions of `newEngine_execute_any` with `PolicyOffMinimal`,
`NewEngine` errs only when `verifyScript` fails, and `Execute` returns `nil`
only when `verifyScript` accepts; `…_scriptCheck` likewise;
`newEngine_execute_any_minimal_iff` adds the converse when the bit is clear.
`lake build GoProof` passes (3,117 jobs).

**Open.** Which spends btcd rejects with the bit set beyond the rule's
rejections (needs a Lean model of MINIMALDATA); the other policy bits (flag
table in the loop README).

## 2026-11-30 — Flag words beyond `PolicyOff`

**Survey.** The Lean rule models every btcd policy bit as off; each bit only
adds failures in btcd. The fork's `blockchain` package sets no policy bit
(P2SH, DERSIG, CLTV, CSV, WITNESS with STRICTMULTISIG, TAPROOT). The status
of each bit and of WITNESS without P2SH, and what lifting it needs, is the
flag table in `Txscript/Engine/Loop/README.md`.

**Proved.** `Setup.wpNewEngine_cleanStack_invalid`: with CLEANSTACK set and
P2SH and WITNESS clear, `NewEngine` returns a non-`nil` error (it rejects
the word before reading the scripts).
`Setup.wpNewEngine_witness_noP2sh_invalid`: under `PolicyOffMinimal`, with
WITNESS set and P2SH clear, `NewEngine` returns a non-`nil` error.

**Open.** SIGPUSHONLY and the handler-level bits; every bit but MINIMALDATA
also needs the loop's policy field generalised.

## 2026-12-01 — Unresolved previous outputs on the signature paths, at `713a2a4`

**Fork commit.** `713a2a4` adds the script error code `ErrMissingPrevOut`
(`81`, before `numErrorCodes`) and checks, where the signature paths read a
previous output or the sighash cache built from them, that it is present:
`newTxSigHashes` returns `nil` instead of reading an unresolved entry (a
non-coinbase-shaped input's in its scan, or any input's when some input
spends a Taproot output); the witness v0 `OP_CHECKSIG` and
`OP_CHECKMULTISIG` paths return `ErrMissingPrevOut` where the cache they
build is `nil`; `calcTaprootSignatureHashRaw` returns it where the hash type
reads a `nil` cache or an unresolved `prevOuts[idx]`, and the Taproot key
path and tapscript opcodes report it as a failed signature. Every execution
that returned before returns the same value. Go: `go build ./...` and each
of the package's 147 test functions pass (`missingprevout_test.go` adds
three); `go test .` as one process was stopped for lack of memory on the
shared machine, at the parent commit as well.

**Snapshot.** Regenerated at `713a2a4`: about 27.0K lines, 251 txscript
function bodies, 20 modules, 38 declarations dropped.

**Proved.** An unresolved previous-output entry is the `nil` pointer in
`ownPrevOuts` (`prevOutEntry`), and `ownTxSigHashes`/`sigHashesV1` record a
non-`nil` cache. Without the resolution precondition:
`wpNewTxSigHashes_entries` (`newTxSigHashes` returns `nil` exactly when
`SigHashesBuildable` fails), `wpCalcTaprootSignatureHashRaw_any` (the old
post where `TapReady` holds, `ErrMissingPrevOut` otherwise),
`wpOpcodeCheckSigWitnessV0_any` (the model's outcome or
`ErrMissingPrevOut`), `wpVerifyTapscript_any`, `wpVerifyTapscriptKind_any`,
`wpOpcodeCheckSigTapscript_any`, `wpOpcodeCheckSigAdd_any`,
`wpOpcodeCheckSigAdd_minimal_any` (for a `SigOps` whose tapscript sighash is
undefined where `TapReady` fails), `wpTaprootSigVerifierVerify_any` and
`wpVerifyTaprootKeySpend_any` (accept-only: `nil` only when the key-path
check accepts). The theorems without `_any` are their corollaries, except
`wpVerifyTapscriptKind` and `wpVerifyTaprootKeySpend`, which keep their
proofs. The witness v0 multisig handlers take the new guard as not taken
under their existing precondition.

**Open.** The witness v0 multisig handler without resolution (the guard
returns from inside the key walk, so its loop invariant needs a return
case), and the loops: both `newEngine_execute_any` statements still carry
readiness in `StageRel.ready`, so they assume resolution for safety too.

## 2026-12-01 — The top stack element before the witness program, at `24e83b1`

**Fork commit.** `24e83b1` makes `Step`, after the script that leaves a
witness program (the scriptPubKey of a native program, the redeem script of
a nested one), call `CheckErrorCondition(false)` before
`verifyWitnessProgram`, as it already does after the scriptPubKey of a P2SH
spend: the order of BIP 141, Core's `VerifyScript` and the rule. The check
pops the program; every outcome of `verifyWitnessProgram` then replaces the
stack, marks a taproot context to succeed, or reads only the version push.
`TestWitnessProgramTopChecked` runs native and nested version 0 programs,
version 1 programs with and without the TAPROOT flag and a version 2
program, each reading as false and as true. The verdict corpus
(`TestVerdictCorpus`) and the reference tests are unchanged. Go:
`go build ./...`, `go vet ./...` and each of the 122 test and example
functions `go test -list` names pass, run one at a time; `go test .` as one
process was stopped for lack of memory on the shared machine, as before.

**Snapshot.** Regenerated at `24e83b1`; only `Engine.Step` and the source
positions after it change.

**Proved.** `wpCheckErrorCondition` also gives, without a taproot context
and with a nil error, the stack without its top. `refines_step_end_witness`
steps through the check in both the native and the nested branch: a false
or empty top is an error with a false verdict (the rule's true-top check);
otherwise `verifyWitnessProgram` runs on the version push. `witness_join`
takes the call on that stack: `outcome_ne_rejectStack` (a version push
never gives `rejectStack`), `done_accept` and `done_keepBottom` on the one
element. The same in the `Exec.Minimal` copies.

**Removed.** The hypotheses `hprog` and `hcommit` of `newEngine_execute_any`,
`newEngine_execute_any_scriptCheck`, their `Exec.Minimal` versions and
`newEngine_execute_any_minimal_iff`; `StageRel.falseProg` (both copies) and
the `hprog` argument of `loopFacts_initial_any`; `okB_verifyWitnessProgram_v0`,
`run_payToWitnessKeyHashScript_error`, `outcome_rejectStack_of_false` and
`done_accept_top`. Finding 30 is resolved (decision D17). `lake build
GoProof` passes (3,118 jobs).

## 2026-12-01 — The fork on upstream btcd master, at `9c971df`

**Fork base.** The `script-verify` branch is rebased onto upstream btcd
master at `2c467023` (November 23, 2026). Its twenty-three commits keep their
messages and order; the last, `24e83b1` before the rebase, is now `9c971df`
(decision D18). `go build ./...` in `txscript` passes at the new tip; the
txscript tests were not rerun for this entry.

**Snapshot.** Regenerated at `9c971df`: about 27.1K lines, 252 txscript
function bodies, 20 modules, 38 declarations dropped. Upstream's changes on
the translated spend path: `opcodeCheckSig` tests CONST_SCRIPTCODE first
(with no witness program, empty signatures included), builds the verdict as
`err == nil && verifier.Verify().sigValid` so that a signature that does not
parse reaches the NULLFAIL test, guards the witness v0 `ErrMissingPrevOut`
test by `err == nil`, and checks tapscript keys with the new
`Engine.checkTapscriptPubKeyEncoding`; `opcodeCheckSigAdd` uses the same key
check; `opcodeCheckMultiSig` runs `checkPubKeyEncoding` on the key of an
empty signature; `newBaseTapscriptSigVerifier` no longer tests the key type;
`baseSigVerifier.Verify` ignores the removal's match, and `verifyResult` has
only `sigValid`; `verifyWitnessProgram` scans for OP_SUCCESSx only in a leaf
of version `0xc0`; `ErrInvalidSigHashSingleIndex` takes code `81`, so
`ErrMissingPrevOut` is `82`. In `script.go`, `removeOpcodeCanonical` is
renamed `removeMatchingDataPush` (no proof uses either).

**Proved.** The Go-order models follow the new order (`checkSig` with
`finishValid` and an optional verifier, `checkTapscriptPubKeyEncoding`,
`newBaseTapscriptSigVerifier` without the key-type tests, the multisig key
walk's key check, `VerifyResult` with one field); `checkSig_agrees`,
`checkSigAdd_agrees`, `checkSigAdd_agrees_minimal`, `multiSigLoop_agrees` and
the multisig theorems keep their statements, the new checks passing with the
policy bits clear. `wpCheckTapscriptPubKeyEncoding` (any flag word) is new;
`wpNewBaseTapscriptSigVerifier` drops its `SigEnv` argument. The legacy,
witness v0 and tapscript `opcodeCheckSig` triples, the `OP_CHECKSIGADD`
triples and the four multisig triples step through the new branches;
`ErrMissingPrevOut` is stated with code `82`. `goWitnessOutcome` scans only a
base-version leaf; `verifyWitnessProgram_of_outcome` and
`wpVerifyWitnessProgram_taproot` are reproved: a leaf of another version
succeeds without the scan, as in the rule's `verifyTaproot`, so the
outcome is the rule's on every input. The top-level statements keep their
hypotheses. `lake build GoProof` passes (3,118 jobs).

## 2026-12-01 — `ExecHyps` takes only the unproved contract fields

**Restructured.** `ExecHyps` no longer takes `SighashContracts`,
`TaprootVerifyContracts` and `SigDeps` whole. It takes `SighashResidual`
(`Sighash/Residual.lean`: the digest predicate, the SHA-256 digest object,
`binary.Write`, `chainhash.DoubleHashRaw`, the free list and the four
`wire/v2` workers), the two tweak errors with their shape, and
`SigDepsResidual` (`Init/SigDepsResidual.lean`: the `errors.New` pointer of
`errECDSAParse`, the values of `binary.LittleEndian` and
`errSigHashInputIndex` with their package variables, the `removeSignature`
and `calcSignatureHash` statements, and `SigCacheMethodContract`).
`ExecHyps.sighash`, `ExecHyps.taproot` and `ExecHyps.deps` build the full
structures with `SighashContracts.ofStd`,
`TaprootVerifyContracts.ofSnapshotStd` and `SigDepsResidual.deps`, so the
top-level theorems keep their proofs and no longer assume the `bytes.Buffer`
methods, the three `standard.go` template tests, `bytes.Compare`, the
control-block constants, the leaf-version byte, `errors.As` on either error
kind, or `checkSignature`.

**Restated.** `SigDeps.checkSignature` is stated over a Boolean result, the
statement of `wpCheckSignature_of_cache`; `wpCheckSignatureECDSA` and
`wpCheckSignatureSchnorr` are reproved against it.

**Not discharged.** `removeSignature` and `calcSignatureHash`: their triples
need a signature length bound, a tokenizing script code under `2 ^ 31`
bytes and the opcode table, which the legacy handlers the loop uses do not
carry. The remaining standard-library contracts, package initialisation and
the cryptographic leaves are assessed in `Init/README.md` and
`Crypto/README.md`.

## 2026-12-01 — The node's per-input check, `validateInput`

**Fork.** One commit on `9c971df`, `8971798` (`blockchain: run the per-input
script check in a sequential function`): the body of the script validator's
goroutine, `validateHandler`, becomes `validateInput(txVI, utxoView, flags,
sigCache) error`. The lookups, the engine call, the error codes and the
error descriptions (now built by `missingInputError` and
`inputScriptError`) are unchanged, and the goroutine sends its result and
stops after the first error, as before. `go build ./...` and
`go vet ./blockchain/...` pass. The `blockchain`, `mempool` and `mining`
tests pass, also with `txscript/v2` replaced by the fork's `txscript/`.
The new `TestValidateInput` covers block 277647's inputs, a missing output
and an `OP_FALSE` output. The commit is local to the clone that made it and
is not yet on the `script-verify` branch, so `check.sh` with a fork checkout
needs it there.

**Snapshot.** `generate_blockchain.py` writes `BlockchainGoose/`
(`Btcutil.lean`, 331 lines; `Blockchain.lean`, 2,539 lines; 20 declarations
dropped). It translates 9 function bodies: `validateInput`, its two error
builders, `ruleError`, `UtxoEntry.Amount` and `PkScript`,
`UtxoViewpoint.LookupEntry` and `FetchPrevOutput`, and `btcutil.Tx.MsgTx`.
`UtxoViewpoint.TypeAssumptions` is dropped because its method-set fields
name `database.DB` and `btcutil.Block`. `Blockchain/Struct.lean` restates
its other fields as `UtxoViewpointFacts`.

**Proved** ([Blockchain/](Blockchain/README.md)). `fetcherSpec_utxoView`:
the view meets the engine's fetcher contract. `wpValidateInput`: the item's
verdict is `scriptCheck` on the view's coins. The index, input, spent
outputs, fetcher agreement, amount, script, resolution and non-null outpoint
are derived from the item and the view. `policyOff_of_blockFlags`: the bits
`checkConnectBlock` sets keep the policy bits clear. New assumptions:
`OutPointKeyContract` (Go `==` on `wire.OutPoint` and the injectivity of its
encoding, which Perennial does not model for arrays) and `ErrorBuilders`
(the two error builders return). The hash cache when one is passed, the
witness-with-P2SH condition, the size bounds and the item loops stay
hypotheses. `lake build GoProof` passes (3,126 jobs).

## 2026-12-01 — Item builder, per-transaction check, flag word

**Fork.** `script-verify` is at `7243401` (`8971798` plus the root `go.mod`
`replace` of `txscript/v2` by `./txscript`). Two more commits, local to the
clone that made them: `0692037` (`txValidateItems`, `validateItems`,
`validateTxInputs`; `TestValidateTxInputs`) and `cf9cc61`
(`blockScriptFlags`; `TestBlockScriptFlags`). `go build ./...`,
`go vet ./blockchain/...` and the `blockchain`, `mempool` and `mining` tests
pass at `cf9cc61`.

**Snapshot.** `generate_blockchain.py` accepts commits on `9c971df` that
touch `blockchain/` or the root `go.mod`, checks the `replace` directive, and
regenerates `BlockchainGoose/` at `cf9cc61` (13 function bodies).

**Proved.** `wpNewTxSigHashes_view`: `NewTxSigHashes(tx, view)` builds a
cache for the view's coins, so the cache precondition holds for the midstate
`checkBlockScripts` builds without a `HashCache`. `wpTxValidateItems`: the
builder's items meet `ItemRep` and skip exactly the `0xffffffff` outpoint
indices. `wpValidateTxInputs`: the sequential per-transaction check returns
`nil` exactly when `scriptCheck` accepts every such input.
`wpBlockScriptFlags` and the `blockFlagWord` lemmas: the block flag word has
the policy bits clear, reads as the named consensus flags, and sets WITNESS
only with P2SH when `enforceSegWit → enforceBIP0016`, which stays a
hypothesis. The goroutine validator `txValidator.Validate` and a cache taken
from a `HashCache` are not proved.
## 2026-12-01 — The `wire/v2` serialization workers from their bodies

**Snapshot.** `generate_txscript.py` adds `WriteVarIntBuf`,
`WriteVarBytesBuf`, `writeOutPointBuf`, `WriteTxOutBuf` and wire's package
variable `littleEndian` to `WIRE_DECLS`; the regenerated snapshot changes
only `TxscriptGoose/Wire.lean`. The fork commit is unchanged (`9c971df`).

**Proved.** `Sighash/StdWire.lean`: `wpWriteVarIntBuf` (the CompactSize
encoding, in each of its four ranges), and the three worker contracts
`WriteVarBytesBufContract`, `WriteOutPointBufContract`,
`WriteTxOutBufContract` from the translated bodies, given the read-only
points-to of `wire.littleEndian`, which follows from its address being
non-null. `SighashResidual` drops the three worker fields and takes that
address instead; `SighashResidual.contracts` uses the proofs.

**Not proved.** `binary.Write` on the fast path was not attempted;
`MsgTx.SerializeNoWitness`, the free list and the SHA-256 digest object stay
contracts. `lake build GoProof` passes (3,121 jobs).

## 2026-12-01 — The spend path's package initialisation

**Snapshot.** `generate_txscript.py` writes, into its translated copy of the
module (not the fork), Go functions holding the initialiser expressions of
the package variables the spend path reads, copied verbatim:
`spendPathVarsInit` (txscript: the half order, the four `errors.New` errors,
the three `chainhash` tags; scriptcrypto: the group and half orders, the
two tweak errors), `spendPathSuccessInit` (the OP_SUCCESS table) and
`spendPathOpcodeInit` (the opcode table and `opcodeArrayRef`). It also emits
`TxscriptGoose/Alloc.lean`, the allocation steps of those variables copied
from each package's Goose `initialize'`. The fork is unchanged (`9c971df`).

**Proved.** `Init/SpendPath.lean`: `wpSpendPathInit`, the composed
allocation and store functions establish `SpendPathGlobals`, from which
`ownSigGlobals`, `ownTapGlobals`, the non-nil and shape facts of the errors
and wire's `littleEndian` address follow. `ExecHyps` replaces
`SigDepsResidual`'s package fields, `TapSigDeps`, the tweak errors and the
wire address with one field `globals : ⊢ SpendPathGlobals GF state`, and
builds the structures (`ExecHyps.sigDeps`, `deps`, `tapDeps`, `taproot`,
`sighash`) from it.

**Not proved.** The opcode table: `spendPathOpcodeInit` is translated, but
stepping its 256-entry literal ran out of memory; `isOpcodeTable` stays in
the precondition `Setup.ownWitnessGlobals`. The trusted step is that the Go
runtime runs the package initialisers, whose relevant part is
`spendPathInit`.
## 2026-12-01 — Witness v0 `OP_CHECKMULTISIG` and `verifyWitnessProgram` without resolution

**Proved.** `wpOpcodeCheckMultiSigWitnessV0_any`: under `PolicyOffMinimal`,
with a hash cache that is `nil` or built for the spend and, with no cache,
previous-output entries one per input that agree with the spent outputs
where resolved, the witness v0 `opcodeCheckMultiSig` returns the Go-order
model's outcome, or `ErrMissingPrevOut` (code `82`) with no cache when
`newTxSigHashes` finds an unresolved entry. The return comes from inside the
key walk: the cache branch is joined on either the cache or that return
(`wpNewTxSigHashes_entries`), and the return leaves the loop through the
handler's postcondition. `wpOpcodeCheckMultiSigWitnessV0` (under `PolicyOff`)
and `wpOpcodeCheckMultiSigWitnessV0_minimal` are its corollaries for fully
resolved entries, and the second copy of the proof is gone.

`wpVerifyWitnessProgram_any`: `verifyWitnessProgram` with previous-output
entries that need not be resolved and, on the key path, a hash cache that may
be `nil` (`VerifyWitnessProgramSpecAny`) returns the outcome of
`goWitnessOutcome` or a non-`nil` error. The Taproot case is proved once,
generic in the key path (`wpVerifyWitnessProgram_taproot_gen`, over
`VerifyWitnessProgramSpecWith`); `wpVerifyWitnessProgram_taproot` is its
instance with `wpVerifyTaprootKeySpend`, `wpVerifyWitnessProgram_taproot_any`
with `wpVerifyTaprootKeySpend_any`.

**Open.** The loops: both `newEngine_execute_any` statements still carry
readiness in `StageRel.ready`.

## 2026-12-01 — The accept-only statement without resolved previous outputs

**What changed.** `Exec.Minimal.newEngine_execute_any` and
`Exec.Minimal.newEngine_execute_any_scriptCheck` no longer assume that the
previous outputs resolve through the fetcher or that a hash cache is passed
(`hres`). Every `ErrMissingPrevOut` the signature paths return is a non-`nil`
error, which an accept-only statement allows.

**Loop state.** `Exec.Minimal.StageRel.ready` records only one
previous-output entry per spent output under a recorded program
(`Exec.Minimal.entries_of_frame` from `NewEngineFrame`), in place of a
non-`nil` cache and the signed input's resolved entry.

**Handlers.** `WitnessV0SigCoverMinimal` asks for one entry per spent output
without a cache in place of their resolution; `TapSigCoverMinimal` and
`CheckSigAddCoverMinimal` drop the signed input's resolution. The witness v0
and tapscript `OP_CHECKSIG(VERIFY)` fields of `HandlerTableMinimal` are now
accept-only (`SigHandlerRefinesStrict`), and all their refinements come from
the `_any` triples. For tapscript, `tapOpsAny` restricts the sighash to
`TapReady`, and `checkSig_restrictTap`, `checkSigVerify_restrictTap` and
`checkSigAdd_restrictTap` (`Sig/TapReadyMono.lean`) show that a success of
the restricted model is a success with the same state of the full one.
`SigRep` gains `view_agree` (resolved entries are the spent outputs).

**Hash cache under a taproot context.** `Setup.ownTapHashCache` now holds a
cache that is `nil` or built for the spend; `TapSigRep.hashCache_own` asks
for a cache that is not `nil`, which the exact covers `TapSigCover` and
`CheckSigAddCover` now record (`hashCache`) and the exact loop gives from its
readiness facts.

**Witness call.** `Exec.Minimal.wpWitnessCall` composes
`wpVerifyWitnessProgram_any`: no resolution, and on the key path only some
version 1 input; its post is `callPost` or a non-`nil` error, which
`witness_join` and `refines_step_end_witness` pass on.

**Kept.** The exact `newEngine_execute_any` keeps `hres`; so does
`newEngine_execute_any_minimal_iff`, for its converse. No other caller fact
becomes unnecessary for the accept-only statement: the agreement of resolved
entries, a passed cache built for the spend and the amount fix the sighash,
and `SpendKinds` and the size bounds are read by the midstates and the Go
arithmetic. `lake build GoProof` passes (3,120 jobs).

## 2026-12-01 — SIGPUSHONLY and DISCOURAGE_UPGRADABLE_NOPS free in the accept-only statement

**Survey.** Each policy bit was checked against the fork's source
(`engine.go`, `opcode.go`, `sigvalidate.go`) to only add failures: every read
returns a script error on a path that otherwise continues as with the bit
clear. The encoding bits (STRICTENC, LOW_S, WITNESS_PUBKEYTYPE) enable checks
whose failures are script errors, and the signature is parsed with the lax
parser whatever the flags; NULLFAIL, CONST_SCRIPTCODE, MINIMALIF, CLEANSTACK
and the DISCOURAGE bits likewise only return errors. So every flag word is a
candidate for the accept-only statement.

**How a bit is freed.** `PolicyOffMinimal` is the predicate the `Exec.Minimal`
loop and its handler covers read; a bit leaves `policyFlagsMinimal` once
every theorem that read it clear is restated accept-only.

**SIGPUSHONLY.** `Setup.wpNewEngine_policy`: with the bit set, `NewEngine`
returns an error for a scriptSig that is not push-only
(`SigPushOnlyRejects`) and otherwise continues as with the bit clear (the
P2SH push-only test is skipped as already made; the two values of the bit
are joined after the test). `wpNewEngine` is its corollary with the bit
clear. `Exec.Minimal.newEngine_execute_any` and its `scriptCheck` form now
say that a `NewEngine` error means the rule fails or `SigPushOnlyRejects`.

**DISCOURAGE_UPGRADABLE_NOPS.** `refines_opcodeNop_strict` and the lock-time
`…_strict` theorems hold with no cover: with the bit set an upgradable NOP,
and a lock-time opcode with its flag off, return an error where the rule's
NOP succeeds. `HandlerTableMinimal` gains `nop` and states the lock-time
fields with no cover; `DispatchCoverMinimal` asks nothing of the bit.

**Kept.** `newEngine_execute_any_minimal_iff` assumes SIGPUSHONLY clear and
states its converse for `PolicyOff` flag words.
`wpNewEngine_witness_noP2sh_invalid` assumes SIGPUSHONLY clear.

**Open.** CLEANSTACK (the loop's `cleanOff`; the end-of-script lemmas state
`checkErrorB` equal to the verdict and need a one-directional form),
CONST_SCRIPTCODE, the encoding bits, NULLFAIL, MINIMALIF and the
witness-program DISCOURAGE bits.

## 2026-12-01 — CLEANSTACK free in the accept-only statement

**Ported.** The three previous commits are rebased onto master at `e8dfc8c`
(the `ExecHyps` change and `Blockchain/`); only `log.md` needed merging.

**`NewEngine`.** `Setup.wpNewEngine_policy` now also lets CLEANSTACK be set:
without P2SH and WITNESS the word is rejected (`CleanStackRejects`);
otherwise the three bits' values are joined after the test. Its error
disjunct is `NewEnginePolicyRejects` (CLEANSTACK without P2SH and WITNESS,
or SIGPUSHONLY on a scriptSig that is not push-only). `wpNewEngine` assumes
both bits clear.

**The loop.** `Exec.Minimal.StageRel` loses `cleanOff`. The facts that state
the verdict as the final `CheckErrorCondition`'s decision (`Between`,
`ownDone`, `ownDoneAt`, restated in `Exec.Minimal`) use `cleanMode m`, the
mode with the bit cleared, for which the end-of-script lemmas apply
unchanged. `checkErrorB_cleanMode`: a passing check with the bit as set
passes with it cleared, so `Execute` returning `nil` still means the rule
accepts.

**Kept.** `newEngine_execute_any_minimal_iff` and
`wpNewEngine_witness_noP2sh_invalid` assume CLEANSTACK clear.

## 2026-12-01 — MINIMALIF and the witness-program DISCOURAGE bits free; per-input corollary

**MINIMALIF.** `refines_opcodeIf_strict`, `refines_opcodeNotIf_strict`
(`IfMinimal.lean`): accept-only refinement of `OP_IF`/`OP_NOTIF` under
`IfModeWeak` (the tapscript MINIMALIF condition only). The Minimal dispatch
table uses them for bytes 99 and 100, so the loop no longer reads the
MINIMALIF policy bit.

**Witness-program DISCOURAGE bits.** `wpVerifyWitnessProgram_other_gen` and
the taproot `…_gen` theorem take the policy facts only for the exact form;
the error branches of the three bits (unknown witness version, unknown
taproot leaf version, OP_SUCCESS) are allowed in the accept-only form.
`wpVerifyWitnessProgram_any` has no DISCOURAGE hypotheses.

**`PolicyOffMinimal`** now lists LOW_S, NULLFAIL, STRICTENC,
WITNESS_PUBKEYTYPE, DISCOURAGE_UPGRADEABLE_PUBKEYTYPE and CONST_SCRIPTCODE.

**`Blockchain/`.** `wpValidateInput_minimal`: for `PolicyOffMinimal` flags
with the witness bit only with P2SH, `validateInput` returns `nil` only
when `scriptCheck` accepts the input.

**Open.** CONST_SCRIPTCODE and the signature-encoding bits (STRICTENC,
LOW_S, NULLFAIL, WITNESS_PUBKEYTYPE, DISCOURAGE_UPGRADEABLE_PUBKEYTYPE):
the signature handler theorems read them clear, so their accept-only forms
are not yet stated. `StandardVerifyFlags` sets them, so its corollary waits
on them.

## 2026-12-01 — The opcode table from its translated initialisation

**Snapshot.** `generate_txscript.py` writes `spendPathOpcodeInit` as one
assignment `opcodeArray[K] = opcode{K, "NAME", LEN}` per keyed element of
the opcode table's literal, key and element copied verbatim in the
literal's order (the generator checks the literal has 256 keyed one-line
elements; its `initexprs` helper gains a `-keyed` mode), then
`opcodeArrayRef = &opcodeArray`. On the zero-valued variable this leaves
the array the literal denotes. The regenerated snapshot changes only
`TxscriptGoose/SpendpathInit.lean`; the fork commit is unchanged
(`9c971df`).

**Proved.** `Init/OpcodeInit.lean`: the translated body is 256 statements
of one shape. `wpEntryStmt` proves that shape once, with the key, name and
length expression as parameters; `spendPathOpcodeInit_impl` checks by `rfl`
that the body is the statements of `opcodeEntries` and the
`opcodeArrayRef` store; `wpEntryStmts` composes them by induction on the
list; `opcodeEntries_table` (`decide +kernel` on the field tuples) shows
the array left is `opcodeTableVal`, so the transcribed `opcodeLengths` are
checked against the translated literal. `wpTxscriptOpcodeInit`: from the
zero-valued variables, `spendPathOpcodeInit()` leaves the table and its
address. The module builds in about 20 seconds, where stepping the literal
symbolically ran out of memory. `spendPathInit` now runs it, and
`SpendPathGlobals` includes `isOpcodeTable` at the address of
`opcodeArray`.

**Restated.** `ExecHyps.opcodeTable` and `ExecHyps.witnessGlobals` derive
the opcode table and the whole of `Setup.ownWitnessGlobals` from
`ExecHyps.globals`. The top-level theorems (`newEngine_execute`,
`newEngine_execute_any`, their `scriptCheck` forms, the `Exec.Minimal`
versions and `newEngine_execute_any_minimal_iff`, and `wpValidateInput`,
`wpValidateInput_noCache`, `wpValidateItems`, `wpValidateTxInputs`) drop
the parameters `tbl`, `stagL`, `stagB` and take no package state in their
preconditions.

## 2026-12-01 — `binary.Write` on the fast path

**Proved.** `Sighash/StdBinaryWrite.lean`, from Perennial's translation of
`encoding/binary`: `intDataSize` of a `uint32`, `int32`, `int64` returns
`4`, `4`, `8` (`wpIntDataSize_*`), `encodeFast` with the little-endian
order stores the value's little-endian bytes (`wpEncodeFast_*`, through the
value methods `wpPutUint32Val`, `wpPutUint64Val`), and `Write` on that path
appends them to the writer and returns `nil` (`wpBinaryWrite_of`). The call
sites of the fork's sighash code pass `uint32` (code-separator position,
lock time, sequence, input index), `int32` (version), `int64` (output
value) and the named `SigHashType` (legacy hash type).
`binaryWriteContract_of` builds `BinaryWriteContract` from its
`SigHashType` case, `BinaryWriteSigHashContract`, which replaces the whole
contract as the field of `SighashResidual` (`binaryWriteSigHash`). A named
type has no case in `intDataSize`, so Go encodes it through `reflect`,
which Perennial does not model.

## 2026-12-01 — `MsgTx.SerializeNoWitness` from its translated body

**Snapshot.** `generate_txscript.py` adds `MsgTx.BtcEncode`,
`MsgTx.btcEncode`, `writeTxInBuf`, `MessageEncoding`, `BaseEncoding`,
`WitnessEncoding`, `TxFlagMarker` and `WitnessFlag` to `WIRE_DECLS`; the
regenerated snapshot changes only `TxscriptGoose/Wire.lean` (the constants
were opaque, `BaseEncoding` is now `W32 1` and `WitnessEncoding` `W32 2`).
The fork commit is unchanged (`9c971df`).

**Proved.** `Sighash/StdSerialize.lean`: `wpWriteTxInBuf` (outpoint,
CompactSize-prefixed `SignatureScript`, sequence), `wpBtcEncodeBase` (the
version, the two counted loops over the inputs and outputs, the lock time;
the witness branch is not taken since `BaseEncoding` is not
`WitnessEncoding`), against `Codec.encode` of the `TxBody`, and
`serializeNoWitnessContract_of`: `SerializeNoWitness`, through `BtcEncode`
with its borrowed scratch slice and deferred `Return`, meets
`SerializeNoWitnessContract`, given the free list's `Borrow` and `Return`
contracts and wire's `littleEndian`. `SighashResidual` drops the
`serializeNoWitness` field. Remaining fields: the digest predicate,
`sha256New`, `digestSumNil`, `binaryWriteSigHash`, `doubleHashRaw`,
`borrow`, `ret`.

## 2026-12-01 — The legacy hash type through `binary.Write`'s fast path

**Fork.** One commit on `cf9cc61`, `53dda0b` (`txscript: write the legacy
hash type to the sighash as a uint32`): `calcSignatureHash` passes
`uint32(hashType)` to `binary.Write`, the same four bytes through the
fixed-size path. `go build ./...`, `go vet` (txscript, blockchain) and the
121 txscript test functions, one per process, pass; the verdict corpus is
unchanged. The commit is local to the clone that made it.

**Snapshot.** Both generators pin `53dda0b`: `generate_blockchain.py` takes
its `FORK` from `generate_txscript.py` instead of checking a descendant
that differs only in `blockchain/` and `go.mod`. The regenerated snapshots
change only the recorded commit and, in `TxscriptGoose/Sighash.lean`, the
conversion of the hash type (`Convert go.uint32 go.any`).

**Proved.** `BinaryWriteData` loses its `SigHashType` case and
`binaryWriteContract_proved` proves `BinaryWriteContract` outright;
`SighashResidual` drops `binaryWriteSigHash`. Its fields: the digest
predicate, `sha256New`, `digestSumNil`, `doubleHashRaw`, `borrow`, `ret`.
`wpValidateInput_minimal` (`Blockchain/ValidateInputMinimal.lean`) also
takes no package state in its precondition.

## 2026-12-01 — Signature removal and the legacy sighash proved in the loop

**`SigDeps`.** The fields `removeSignature` and `calcSignatureHash` now
state the proved triples' statements with their side conditions
(`RemoveSignatureSpec`: a signature shorter than `2 ^ 63 - 5` bytes;
`CalcSignatureHashSpec`: a script code that tokenizes to its end with fewer
than `2 ^ 31` bytes). `removeSignatureSpec_of` and
`calcSignatureHashSpec_of` (`Sig/Go/DepsProved.lean`) prove them from
`BytesEqualContract`, the sighash contracts, the `LittleEndian` specs, and
the opcode table and `LittleEndian` variable as persistent facts.
`SigDepsResidual` loses both fields; `SigDepsResidual.deps` takes the two
specifications. `ExecHyps` loses both fields: `ExecHyps.deps` supplies them
with `bytesEqualContract_proved`, `ExecHyps.sighash`, `ExecHyps.opcodeTable`
and `ExecHyps.littleEndian` (from `globals`).

**Handlers.** `wpBaseVerify`/`wpVerifyBase` take the size and tokenization
conditions; `wpOpcodeCheckSigLegacy` takes `RemovalFits` for a non-empty
signature (the former `…Proved` copies, `CheckSigLegacyProved.lean` and
`RefinesCheckSigLegacyProved.lean`, are folded in and removed). The legacy
`OP_CHECKSIG(VERIFY)` refinements (exact and MINIMALDATA-free) take
`LegacySigPre` (`CodeSepInScript` and `LegacyCodeFits`: stack elements of
at most `0xffff` bytes, a script code shorter than `2 ^ 31` bytes that
tokenizes); `LegacyCodeFits.removal` gives `RemovalFits`. The legacy
multisig triples (`wpOpcodeCheckMultiSigLegacy` and its `_minimal` copy)
take the same three facts and derive, for the script code left after
removing every signature in turn, tokenization and the length bound
(`tokenize_foldl_findAndDelete`, `CodeReach.lean`); their refinements take
`MultiSigLegacyPre` (`MultiSigPre` and `LegacyCodeFits`). The handler
tables' legacy fields and `DispatchCover`/`DispatchCoverMinimal` use the new
preconditions.

**Loop.** `LoopFacts` (exact and `Exec.Minimal`) gains `fits`: in a script
of signature version `base` the rule's element-size invariant `StateFits`
holds (at most 1,000 elements of at most 520 bytes). It holds at each stage
start (`stateFits_of_facts`: the scriptSig starts empty, the scriptPubKey
and redeem script on the scriptSig's final stack, `run_fits`) and after
every step (`step_fits`). `dispatchCover_legacy` takes the frame relation
(for the signature version and the script length) and derives
`LegacyCodeFits` with `legacyCodeFits_of_count`. The top-level statements
are unchanged apart from `ExecHyps`, whose fields are now `state`,
`globals`, `sigCache`, `crypto`, `sighashStd`, `ops`, `schnorrPubKey` and
`schnorrSig`.

## 2026-12-01 — btcd's flag word decoded into the rule's flag set

**Decoding.** `Engine/FlagsDecode.lean`: `policyOf` reads btcd's fourteen
policy bits by meaning (btcd's positions differ from Core's) and
`verifyFlagsOf` pairs it with `flagsOf`. `policyOf_eq_none`: a `PolicyOff`
word decodes to `PolicyFlags.none`; `verifyScriptWith_policyOf`: the full
rule under the decoded word is then `verifyScript`. `standardVerifyFlags`
is `txscript.StandardVerifyFlags` (`standard.go`, `0x1ffbff`, every bit but
SIGPUSHONLY; opaque in the snapshot, written from the source);
`verifyFlagsOf_standard` decodes it.

**Exact statement.** `Exec.newEngine_execute_any_with`: the statement of
`newEngine_execute_any` against `verifyScriptWith (policyOf flags)
(flagsOf flags)`.

**Open.** Exact statements with a policy bit set; the six bits
`PolicyOffMinimal` still assumes clear (CONST_SCRIPTCODE and the
signature-encoding bits), whose handler triples read them clear, and with
them the `StandardVerifyFlags` corollaries.

## 2026-12-01 — every policy bit free in the accept-only statement

**Models.** `Engine/Sig/PolicyClear.lean`: the six policy bits the
signature models read (CONST_SCRIPTCODE, STRICTENC, LOW_S, NULLFAIL,
WITNESS_PUBKEYTYPE, DISCOURAGE_UPGRADEABLE_PUBKEYTYPE) only add failures:
a success of `checkSig`, `checkSigVerify`, `checkSigAdd`, `checkMultiSig`
or `checkMultiSigVerify` under a flag word is a success with the same
state under `sigClear` of the word (`FlagsMinimal.lean`), which keeps the
rule's flags. With the exact comparisons (now under `SigPolicyOff`) this
gives `checkSig_agrees_any`, `checkMultiSig_agrees_any` and
`checkSigAdd_agrees_any`: each model compares accept-only with the rule
for every flag word.

**Go triples.** The signature triples follow both values of each bit:
the CONST_SCRIPTCODE removal test in legacy `OP_CHECKSIG` and in the
multisig removal loop (whose invariant carries the model's
`removeSignatures` over the signatures not yet removed), the NULLFAIL test
in `OP_CHECKSIG` and the multisig scan over the signatures after a failed
key walk (the key walk's invariant records that the signature infos keep
their signatures), every encoding error of `parseBaseSigAndPubkey` and of
the multisig key walk, and the tapscript unknown-key-type error. The
triples no longer take a policy hypothesis. `executeOpcode` returns
`ErrCodeSeparator` for `OP_CODESEPARATOR` outside segwit with
CONST_SCRIPTCODE set (`refines_executeOpcode_minimal`), and the step
theorems drop their CONST_SCRIPTCODE hypothesis.

**Loop and top level.** `policyFlagsMinimal` is empty
(`policyOffMinimal_any`), and `Exec.Minimal.newEngine_execute_any` and
`newEngine_execute_any_scriptCheck` take no hypothesis on the policy
bits: for every flag word with the witness bit only with the P2SH bit,
`NewEngine` errs only when `verifyScript (flagsOf flags)` fails or for a
policy rejection the rule does not model, and `Execute` returns `nil` only
when `verifyScript` accepts. `Blockchain/ValidateInputStandard.lean`:
`wpValidateInput_standard`, under `StandardVerifyFlags` the node's
per-input check returns `nil` only when `scriptCheck` with all seven
consensus flags accepts.

**Open.** Exact statements with a policy bit set; the per-transaction check
under `StandardVerifyFlags`; removing the now trivial `PolicyOffMinimal`
from the loop state and the covers.

## 2026-12-01: the per-transaction check under `StandardVerifyFlags`

**Item loop.** `wpValidateItems_of` and `wpValidateTxInputs_of`
(`Blockchain/ValidateInput.lean`) state the item loop and the
per-transaction check once for any per-item specification: if
`validateInput` on the item for index `j` returns an error that is `nil`
only when `A j` holds and is `nil` when `B j` holds, `validateTxInputs`
returns an error that is `nil` only when `A` holds of every index of
`itemIndices tx`, and is `nil` when `B` does. They take no `ExecHyps`.
`wpValidateItems` and `wpValidateTxInputs` are now instances (`A` and `B`
both `scriptCheck`), with the same statements as before;
`itemIndices_facts` gives the index bounds from the transaction's
representation.

**Accept-only.** `wpValidateTxInputs_minimal`
(`ValidateInputMinimal.lean`, `B` false): for every flag word with the
witness bit only with the P2SH bit, `validateTxInputs` returns `nil` only
when `scriptCheck (flagsOf flags)` accepts every input of `itemIndices tx`.
`wpValidateTxInputs_standard` (`ValidateInputStandard.lean`): under
`StandardVerifyFlags`, with all seven consensus flags on.

## 2026-12-01: the RIPEMD-160 tables from the package initialiser

**Snapshot.** `generate_txscript.py` adds ripemd160 to `INIT_FUNCS`: it
copies the `golang.org/x/crypto` module (v0.57.0) into its work directory,
replaces the module with the copy in the translated `go.mod` after `go mod
verify`, and writes `spendPathVarsInit` there with the initialiser
expressions of `_n`, `_r`, `n_` and `r_` copied verbatim from
`ripemd160block.go`; `ALLOC_VARS` gains the four allocations. The
regenerated snapshot changes `TxscriptGoose/Ripemd160.lean` (the new
function) and `TxscriptGoose/Alloc.lean` (ripemd160's `spendPathAlloc`).
The fork commit is unchanged (`53dda0b`).

**Proved.** `Init/SpendPath.lean`: `wpRipemdAlloc` and `wpRipemdVarsInit`;
`spendPathInit` runs both, and `SpendPathGlobals` holds
`TxscriptHash.RipeGo.ripemdTables` (`SpendPathGlobals.ripemd`).
`ScriptCryptoResidual` (`Crypto/Contracts.lean`) is `ScriptCryptoContracts`
without `ripemd160Tables`; `ExecHyps` takes it as `cryptoStd`, and
`ExecHyps.crypto` builds the full structure with the tables from
`globals`. The top-level statements no longer assume the tables.

## 2026-12-01: the goroutine validator

**Snapshot.** `generate_blockchain.py` now translates the goroutine
validator (`txValidator`, `sendResult`, `validateHandler`, `Validate`,
`newTxValidator`), `ValidateTransactionScripts`, and `btcutil.Tx.Hash`,
`HasWitness` and `btcutil.Block`, from the same fork commit `53dda0b`.
`checkBlockScripts` is dropped (it logs through `btclog`). `Validate` calls
`runtime.NumCPU`, which Perennial's `runtime` translation leaves out: the
generator's EXTERNAL list names it in `BlockchainGoose/External.lean`
without a body, and the theorem takes `NumCPUSpec`.

**Proof.** `Blockchain/Validator.lean`: `wpTxValidatorValidate` proves, in
Perennial's concurrent separation logic, that `Validate(items)` returns
`nil` exactly when every item's `validateInput` returns `nil`, for any
number of handler goroutines. The item and result channels are bag
channels (`isChanBag`), the quit channel a broadcast channel; the main
loop's `select` sends on a `nil` channel once every item is sent
(`wp_select_blocking_nil`). Each item carries an exclusive ghost token of
its index, which the handler returns with its result; the main loop holds
the tokens of the unsent items and of the received results, so after
`len(items)` results, all `nil`, the received indices are all of them
(`all_mem_of_nodup`). Later credits for the channel invariants are carried
in the loop invariants. `ValidatorTx.lean`: `wpValidateItemsConcurrent`
instantiates it with `wpValidateInput`. Partial correctness only.

## 2026-12-01: segwit enforcement implies BIP16 enforcement

`Blockchain/Activation.lean`: `enforceBIP0016_of_enforceSegWit` derives
`node.timestamp >= 1333238400` from `enforceSegWit` for a block whose chain
meets the header rule (each timestamp after the parent's median time
past), given `SegwitStateFact` (the deployment state is active only when
forced or started at a window-end block at or below the parent) and
`SegwitParams` (no forced activation; a median-time starter with a start
time at or after `1333238400`). The median time past is `CalcPastMedianTime`
(the sorted timestamps of up to eleven blocks, at index `len / 2`);
`mtp_mono` proves it non-decreasing along such a chain by counting the
elements at or above the median. `wpValidateTxInputs_block` and
`wpValidateItemsConcurrent_block` take no flag hypothesis.

## 2026-12-01: the hash-cache entry invariant

`Blockchain/HashCache.lean`: `hashCacheEntry` states what an entry of a
`HashCache` is (a cache built for a transaction whose body has the key as
txid, with the outputs a global assignment names for its inputs).
`hashCacheEntry_of_built`: what `AddSigHashes` stores meets it.
`ownHashCache_of_entry`: an entry under the spend's txid meets the cache
precondition of `wpValidateInput`, given that bodies with equal txids are
equal. **Open.** The `HashCache` methods (embedded `RWMutex`, a map keyed by
`[32]byte`, `MsgTx.TxHash`), `ValidateTransactionScripts` and
`checkBlockScripts` end to end.

## 2026-12-01: one size fact for the engine's numeric bounds

**Proved.** `Engine/Loop/SizeFits.lean`: `TxFits tx` states that the
transaction's serialization with its witnesses (the rule's `Codec.encode`)
is at most 4,000,000 bytes, `wire.MaxBlockPayload`, the limit
`MsgTx.MaxPayloadLength` and `MsgBlock.MaxPayloadLength` return.
`scriptSig_length_le_encode` and `goWitnessSize_le_encode` (with
`encode_witness_length`: a witness stack's encoding has the length
`Setup.goWitnessSize` gives) bound every scriptSig and every input's witness
by the serialization; `TxFits.scriptSig_lt` and `TxFits.witness_lt` give the
engine's bounds (`2 ^ 31` bytes; Go size plus 50 below `2 ^ 30`).
`Engine/Loop/ExecWitnessKinds.lean`: `SpendVersions` (the version 0 and
version 1 input facts of `SpendKinds`), `toNat_sint_lt` (the index bound
holds of every signed index) and `SpendVersions.kinds`.

**Statements.** `newEngine_execute_any`, `newEngine_execute_any_with`,
`newEngine_execute_any_scriptCheck`, their `Exec.Minimal` forms,
`newEngine_execute_any_minimal_iff`, and the `Blockchain` theorems
(`wpValidateInput`, `_noCache`, `_minimal`, `_standard`, `wpValidateItems`,
`wpValidateTxInputs`, `_minimal`, `_standard`, `wpValidateItemsConcurrent`,
`wpValidateTxInputs_block`, `wpValidateItemsConcurrent_block`) take
`hfits : TxFits tx` in
place of `hsiglen` and `hsize`; the engine theorems take `SpendVersions` in
place of `SpendKinds`. The caller facts `hpos`, `hinp` and `hamount` are
unchanged (the `Blockchain` theorems derive them from the work item and the
view). The translated code does not establish `TxFits`: the p2p message
reader that enforces the limit is not translated.

## 2026-12-01: `fips140only.Enforced` from the `fips140` setting

**Proved.** `Crypto/Hash/Fips140.lean`, from Perennial's translations of
`crypto/internal/fips140only` and `crypto/fips140` (bodies reached through
`crypto.sha1.Assumptions`) and its trusted model of `enabled`'s initialiser:
`wpFips140EnabledInit` (the initialiser leaves `enabled` holding a Boolean
that is `true` only if the setting is `only`), `wpFips140Enforced`,
`wpFips140OnlyEnforced`, and `wpFips140OnlyEnforced_false` (with the
setting not `only`, `Enforced()` returns `false`).
`fips140OnlyOffContract_of` (`Crypto/Contracts.lean`) proves
`Fips140OnlyOffContract` from them.

**Hypotheses.** `ScriptCryptoResidual` replaces `fips140OnlyOff` by
`godebugFips140NotOnly : GodebugFips140NotOnly`, the one fact about the
process environment (`crypto.fips140.godebugFips140 ≠ "only"`; Perennial's
`GodebugFips140Off` implies it, `godebugFips140NotOnly_of_off`), and
`fips140Enabled : ⊢ Fips140EnabledInit`, the package state the initialiser
leaves; so does `ScriptCryptoSha256` (`Crypto/Hash/Sha256Contracts.lean`).
The top-level statements change only through `ExecHyps.cryptoStd`.

leaves. The top-level statements change only through `ExecHyps.cryptoStd`.

## 2026-12-01: termination, at the model and as an inventory

**Proved.** `Engine/Loop/RunSteps.lean`: `runFuel` is the rule's `run`
allowed at most `n` calls of `step`; `runFuel_eq` shows it returns `run`'s
result whenever `n` is at least the number of bytes left, and
`runFuel_script` that a whole script runs within as many steps as it has
bytes. `runWithFuel_eq` is the same for `runWith` under any policy flags.

**Recorded.** [D20](decisions.md#d20--state-termination-as-partial-correctness-with-a-loop-inventory):
Perennial at `4b18a8f` has no total weakest precondition for GooseLang
(Iris-Lean's generic one is not instantiated, and the time receipts bound
the executions the adequacy theorem considers), so the Go triples stay
partial-correctness statements. The decision lists every loop reachable from
`NewEngine` and `Execute` with a variant read off the source; the variants
are not proved.

## 2026-12-01: `chainhash.DoubleHashRaw` from its translated body

**Fork.** One commit on `53dda0b`, `28648f33` (`chainhash: compute
DoubleHashRaw's second hash with Sum256`), on the `script-verify` branch:
`DoubleHashRaw` returns
`Hash(sha256.Sum256(h.Sum(nil)))` instead of resetting the digest, writing
the first digest and converting the result slice to a `*Hash` (Perennial at
the pin has no rule for that conversion). The root module and `txscript`
replace `chainhash/v2` with the in-tree `./chainhash`, which equals
`chainhash/v2 v2.0.0` apart from the change (its `go.mod` names a newer Go
version). `go build ./...`, the `chainhash` tests and the 121 `txscript`
test functions, one per process, pass.

**Snapshot.** `generate_txscript.py` pins `28648f33` and archives
`chainhash` with `txscript`, as does `generate_secp.py`. The regenerated
snapshots change the recorded commit and, in `TxscriptGoose/Chainhash.lean`,
the body of `DoubleHashRaw`; `BlockchainGoose/` and `Txscript/Crypto/Secp/Goose/`
change only the recorded commit.

**Proved.** `Sighash/StdDoubleHashRaw.lean`: `doubleHashRawContract_of`,
`DoubleHashRawContract` from `Sha256NewContract`, `DigestSumNilContract`
and `Sum256Contract`. The contract's closure is now a Go function value
(`serialize : GoFunc`, passed as `#serialize`): the body stores it in a
function-typed variable, which needs a typed value; the call sites in
`WitnessV0.lean` pass the closures the translated code builds. `SighashResidual` drops `doubleHashRaw`;
`SighashResidual.contracts` takes `Sum256Contract`, which `ExecHyps.sighash`
passes from `cryptoStd`. Remaining fields: the digest predicate,
`sha256New`, `digestSumNil`, `borrow`, `ret`.
## 2026-12-02: the Schnorr leaves from btcec and secp256k1/v4

**Proved.** `Crypto/Secp/KeyParse.lean`: btcec's `schnorr.ParsePubKey`
(`wpSchnorrParsePubKey`, the nil-slice, wrong-length and 32-byte paths, the
last through the 33-byte array `0x02 ‖ x` and btcec's `ParsePubKey`) and
`scriptcrypto.SchnorrPubKeyParse` (`wpSchnorrPubKeyParse`).
`Crypto/Secp/Schnorr.lean`: btcec's `ParseSignature`, `NewSignature`,
`SerializePubKey`, `schnorrVerify` and `Signature.Verify`, secp256k1/v4's
`isOnCurve`, `PublicKey.IsOnCurve`, `SerializeCompressed` and
`JacobianPoint.ToAffine`, and the leaves `SchnorrSignatureParse` and
`SchnorrVerify`; `schnorrPubKeyParseContract_of`,
`schnorrSignatureParseContract_of` and `schnorrVerifyContract_of` give the
three contracts of `Contracts.lean` from `SecpEcdsaHyps`, `SecpSchnorrHyps`
(`SchnorrHyps.lean`) and the tagged-hash contract.

**Assumed.** `SecpSchnorrArith` (`SchnorrArith.lean`): in-place `Mul`,
`AddInt`, `Inverse`, `PutBytesUnchecked`, `SetByteSlice`, `ModNScalar.Set` and
`Negate`, `fmt.Errorf` and `fmt.Sprintf`; `SchnorrFacts`: `p` prime and
`((n - e) mod n)⋅P = -(e⋅P)` on the curve; package state (`groupOrder`,
`errSchnorrSTooBig`, `TagBIP0340Challenge`); the translated bodies.
`ScriptCryptoContracts` and `ScriptCryptoResidual` (`Contracts.lean`) hold
`secpSchnorr : SecpSchnorrHyps` in place of the three contracts, and
`ScriptCryptoContracts.schnorrPubKeyParse`, `.schnorrSignatureParse` and
`.schnorrVerify` are theorems; the taproot output-key leaves remain fields.

## 2026-12-02: patched dcrd secp256k1/v4; the copies and the taproot output-key leaves

**Forks.** Branch `secp256k1-goose` of Roasbeef/dcrd, three commits on
`dcrec/secp256k1/v4.4.1` (`af55f957`): `FieldVal.Set` and `ModNScalar.Set`
copy through a local (Goose rejects `*f = *val`);
`ModNScalar.InverseValNonConst` computes `a^(n-2)` by binary exponentiation
with `Square` and `Mul` in place of `math/big.Int.ModInverse` (the same result
for every input, 0 included; about 155 us per inverse against 0.7 us on a
loaded M4 Max, so ECDSA verification slows by that much); `jacobianG` and
`ecdsa.orderAsFieldVal` are set by `makeJacobianG` and `makeOrderAsFieldVal`
from constant bytes. `goose_equiv_test.go` compares each with the code it
replaces (100,000 random scalars and the edge values for the inverse). Branch
`script-verify-goose` of the btcd fork, one commit on `28648f33`
(`82c9fa45`): every module that requires secp256k1/v4 replaces it with
`github.com/roasbeef/dcrd/dcrec/secp256k1/v4
v4.0.0-20261202081654-af55f957610f`. `go test` of btcec, txscript (the
verdict corpus: 6,735 spends) and blockchain passes in a clean clone.

**Snapshot.** The generators pin `82c9fa45`; the txscript and blockchain
snapshots change only the recorded commit. The secp256k1 snapshot gains the
bodies of `FieldVal.Set`, `ModNScalar.Set`, `ModNScalar.InverseValNonConst`,
`makeJacobianG` and `ecdsa.makeOrderAsFieldVal`; `Dropped.txt` no longer
lists the first three. The initialisers of `jacobianG` and `orderAsFieldVal`
stay untranslated: Goose's model check rejects a named call in a package
variable's initialiser too. btcec's `NewPublicKey` was already translated
correctly (`*PublicKey` throughout; the `GoStore Error.ty` the draft of the
taproot proof read is `makeError`'s, just above it), so btcec needed no
change.

**Proved.** `Crypto/Secp/Copy.lean`: `wpFieldSet`, `wpScalarSet` (so
`SecpArith.fieldSet` and `SecpSchnorrArith.scalarSet` are removed),
`wpSecpNewPublicKey`, `wpBtcecNewPublicKey`.
`Crypto/Secp/Taproot.lean`: `scriptcrypto.taprootOutputKeyFromTweak`
(`wpTaprootOutputKeyFromTweak`: the tweak range check through
`ScalarBelowOrder`, the key parse, `t⋅G` and `P + t⋅G` through btcec's
wrappers, Go's infinity test, `ToAffine`, `NewPublicKey`, the copy of
`SerializePubKey` into the result and the parity from `SerializeCompressed`)
and `scriptcrypto.TaprootOutputKey` (`wpTaprootOutputKey`, through
`wpTapTweakHash`); `taprootOutputKeyFromTweakContract_of` and
`taprootOutputKeyContract_of` give the two contracts of `Contracts.lean`.
`ScriptCryptoContracts`, `ScriptCryptoResidual` and `ScriptCryptoSha256` hold
`secpTaproot : SecpTaprootHyps` in place of the two contracts, and
`ScriptCryptoContracts.taprootOutputKey` and `.taprootOutputKeyFromTweak`
are theorems. None of the seven `scriptcrypto` leaves is assumed any more.

**Assumed.** `SecpTaprootHyps`: the translated bodies of `TaprootOutputKey`,
`taprootOutputKeyFromTweak`, `TapTweakHash`, `TaggedHash` and btcec's and
secp256k1/v4's `NewPublicKey`, and package state (`chainhash.TagTapTweak`).
`ModNScalar.InverseValNonConst` is still assumed
(`ScalarInverseValNonConstContract`): its loop calls `Mul2` with the receiver
as an argument, which `ScalarMul2Contract` does not cover.

**Contracts changed.** On a key that does not parse, both taproot contracts
state only that the error is not nil (finding 32). `TaprootOutputKeyContract`
gains `len(merkleRoot) + 32 < 2^63` (finding 31);
`wpVerifyTaprootLeafCommitmentFields` discharges it from the 32-byte root.

## 2026-12-02: the checked scalar inverse

**Fork.** Roasbeef/dcrd `secp256k1-goose` gains `8d142b5d`
(`secp256k1: Check a math/big inverse before falling back to Fermat.`):
`ModNScalar.InverseValNonConst` writes the input's bytes with `PutBytes`,
takes a candidate from `inverseCandidate` (`math/big.Int.ModInverse`),
and `inverseValChecked` keeps it only when `w·a = 1` (`SetBytes`, `Mul2`,
`SetInt`, `Equals`), else calls `inverseFermat`, which multiplies into a
temporary and copies back with `Set`, so no `Mul2` has its receiver as an
argument. New tests: `inverseFermat` alone against the `math/big` oracle,
and `inverseValChecked` fed zero, one, random bytes, the true inverse plus
one, values at or above `n` and the true inverse, also in place. The btcd
fork's `script-verify-goose` gains `528b8f3f`, which moves every replace to
`v4.0.0-20261202093919-8d142b5d6f72`; in a clean clone the btcec, txscript
(verdict corpus: 6,735 spends), and blockchain tests pass.

**Benchmarks.** Apple M4 Max, Go 1.26.11, `-count=10`, `benchstat`; load
average 7 to 10 on 16 cores during the run, so ratios matter more than the
absolute times. `orig` is dcrd v4.4.1, `fermat` the previous fork head
`af55f957`, `checked` `8d142b5d`.

| Benchmark | orig | fermat | checked |
| --- | --- | --- | --- |
| `ModNScalarMul` | 117.5 ns ± 1% | 119.7 ns ± 1% | 119.3 ns ± 2% (~) |
| `ModNScalarInverse` | 201.5 ns ± 0% | 55,460 ns ± 1% (×275) | 332.2 ns ± 2% (+65%) |
| `SigVerify` (ECDSA) | 79.80 µs ± 1% | 135.10 µs ± 5% (+69%) | 83.79 µs ± 16% (+5%) |

**Snapshot.** The generators pin `528b8f3f`; `inverseCandidate` is left
untranslated (`UNTRANSLATED` in `generate_secp.py`), and `inverseFermat`
and `ModNScalar.inverseValChecked` are translated.

**Proved.** `Crypto/Secp/ScalarInverse.lean`: `wpScalarEquals`,
`wpScalarZero`, `wpScalarSetInt` from their bodies (with `limbs8_split` and
`limbs8_combine`, the limb points-to at Goose's indices); `wpInverseFermat`
(loop invariant: after `k` steps the accumulator is `a ^ fermatPrefix k mod
n`; `fermatWords_index` and `fermatWords_bit` check Go's word index and bit
test for all 256 steps by kernel evaluation); `wpInverseValChecked` (the
candidate path by `eq_scalarInv_of_mul`, uniqueness of inverses modulo the
prime `n` through `Ecdsa.natCast_scalarInv`); `wpInverseValNonConst`:
`ScalarInverseValNonConstContract` for every input.

**Assumed.** `SecpArith.inverseCandidate : InverseCandidateContract` (the
helper returns some 32 bytes and gives its argument back, finding 35) in
place of `SecpArith.scalarInverseValNonConst`; `SecpEcdsaHyps` gains
`inverseFermat_unfold`, the translated body of `inverseFermat`.


## 2026-12-02: the named initialisers proved; the byte-point table computed and proved

**Forks.** Roasbeef/dcrd `secp256k1-goose` gains two commits on `8d142b5d`.
`61b34b6d` (`secp256k1: Build G and the order as a field value where they are
used.`) removes the package variables `jacobianG` and `ecdsa.orderAsFieldVal`:
`Signature.Verify` and `RecoverCompact` call `makeOrderAsFieldVal()` where they
add `n` to `r`, and `scalarBaseMultNonConstSlow` calls `makeJacobianG()`. New
tests: `TestGooseVerifyROverflow` (signatures whose nonce point has `x > n`,
built by solving for the public key; `Verify` accepts them, rejects a changed
`r` or hash, and `RecoverCompact` with the overflow bit recovers the key) and
`TestGooseScalarBaseMultSlow` (the slow path against the table on the edge and
1,000 random scalars). `0331d2c0` (`secp256k1: Compute the byte point table on
first use.`) replaces the base64, zlib-compressed table constant with
`computeBytePoints` (`computeWindow`, `windowToAffine`) under the same
`sync.Once`; `compress/zlib` and `encoding/base64` leave the package, the
constant moves to `compressedbytepoints_test.go` (written by `genprecomps.go`),
and `TestGooseBytePointsEquiv` checks all 8,192 entries of the computed table,
and the table `s256BytePoints` returns, against the old loader's output limb for
limb. The btcd fork's `script-verify-goose` gains `4024e569`, which moves every
replace to `v4.0.0-20261203000656-0331d2c0bbe5`. In a clean clone (fetched
through the Go proxy, `GOFLAGS=-mod=readonly`) the root module builds and the
btcec, txscript (the verdict corpus: 6,735 spends, `TestVerdictCorpus` and
`TestVerdictCorpusSharedCache`) and blockchain tests pass. Both branches were
pushed fast-forward.

A first version of the table code converted each entry with its own
`ToAffine`: 8,191 field inversions, about 100 ms against 6 ms to decode the
constant. `windowToAffine` uses one inversion per window (Montgomery's trick);
a later restructuring keeps the running sum in a local so that every step
touches one entry, which is what the proof below needs.

**Benchmarks.** Apple M4 Max, Go 1.27.3, `benchstat`. `before` is the dcrd fork
at `8d142b5d`, `after` at `0331d2c0`; the test binaries were built once and run
interleaved, ten rounds of `-test.count 1` each, so load changes hit both
sides alike. Load average 7 to 11 on 16 cores during the interleaved runs and
about 17 during the table benchmark, so read the ratios.

| Benchmark | before | after |
| --- | --- | --- |
| `SigVerify` (ECDSA) | 81.37 µs ± 2% | 81.50 µs ± 1% (~, p = 0.58) |
| `RecoverCompact` | 97.20 µs ± 8% | 97.19 µs ± 6% (~) |
| `SigVerify` (Schnorr, dcrd) | 87.77 µs ± 2% | 87.84 µs ± 6% (~) |
| `ScalarBaseMultNonConst` | 12.85 µs ± 26% | 12.87 µs ± 2% (~) |
| `ScalarBaseMultNonConstSlow` (tinygo path) | 64.11 µs ± 1% | 64.02 µs ± 8% (~) |

| One-time table cost (`-count=10`) | time | allocated |
| --- | --- | --- |
| decode the constant (old loader, kept in the test) | 3.99 ms ± 4% | 2.24 MiB, 97 allocations |
| `computeBytePoints` | 6.63 ms ± 23% | 0.94 MiB, 1 allocation |

The ecdsa test binary shrinks from 5.98 MB to 5.24 MB, the schnorr one from
5.93 MB to 5.17 MB.

**Snapshot.** The generators pin `4024e569`. `generate_secp.py` no longer lists
`jacobianG` and `orderAsFieldVal` as untranslated, nor `orderAsFieldVal` among
the ECDSA declarations. The secp256k1 snapshot gains `computeBytePoints`,
`computeWindow`, `windowToAffine`, `loadBytePoints`, the named
`s256BytePoints` and the two package variables behind it (`import
Perennial.Code.sync`), and `Dropped.txt` no longer lists the table constant's
or the two variables' initialisers. The txscript and blockchain snapshots
change only the recorded commit.

**Proved.** `Crypto/Secp/Init.lean`: `wpMakeJacobianG` (a point with
normalized coordinates and `Z = 1` representing `Point.generator`) and
`wpMakeOrderAsFieldVal` (`n`, normalized), from their bodies and the `SetBytes`
and `SetInt` contracts. `wpVerify` steps through the call to
`makeOrderAsFieldVal`, and `SecpEcdsaHyps.orderAsFieldVal` (package state) is
replaced by `makeOrderAsFieldVal_unfold` (the translated body).
`Crypto/Secp/Table.lean`: `wpComputeBytePoints` (from a zero table, entry `i`
of window `w` is Go's affine form of `(i·256^(31-w))⋅G`, entry 0 is
`X = Y = 0`, `Z = 1`), `wpComputeWindow`, `wpWindowToAffine` (prefix products
of the `Z` values and one backward pass; `prodZ`, `affine_of_zinv`),
`wpToAffineZ`, `wpJacobianSet`, `window_ne_infinity`. Relative to
`AddNonConstContract` and the field contracts, which stay assumed; the group
facts are `smul_add`, `smul_one`, `smul_mul`.

**Assumed, unchanged.** `ScalarBaseMultNonConst` is still
`SecpGroup.scalarBaseMult`: connecting the table theorem to it needs the
`sync.Once` behind `s256BytePoints` and a contract for the aliased
`AddNonConst(result, pt, result)` that reads entry 0 as the point at infinity
(finding 41).
