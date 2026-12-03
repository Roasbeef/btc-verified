# Proving btcd transaction finality

For btcd v0.26.0, the translated `blockchain.IsFinalizedTransaction` returns
the same Boolean as `TxBody.isLockTimeSatisfied` on a represented transaction
and context, whenever the call returns. Its input loop can take at most one
backedge per slice entry. The Go proof follows the release helper and its
`MsgTx()` accessor. The Go standard library proof follows `Time.Unix()` to the
seconds stored in the receiver. [Original helper](https://github.com/btcsuite/btcd/blob/280d4d2db6400136f284f121189d9c2942425a78/blockchain/validate.go#L150-L183) · [Proof in Perennial](Proof.lean) · [Equality to the Bitcoin rule](../../BtcLean/Impl/Btcd/Refinement.lean)

## Replay

From the root of btclean, with Git, Python 3, Go and elan available,
prepare a clean checkout of Perennial. Its Goose translator and Go standard
library translation are pinned together. Go needs access to its toolchain
and module cache. Lake needs the dependencies for both projects.

```sh
git clone https://github.com/mit-pdos/perennial.git ../perennial-finality
git -C ../perennial-finality checkout --detach 4b18a8f4bb14e57a2eec31007f881afa45711f2e
lake exe cache get
Verification/Btcd/check.sh ../perennial-finality
```

The script builds Goose with Go 1.26.11, verifies the pinned btcd module
and its dependencies, and regenerates the selected declarations into a temporary
directory. It compares them to the snapshot, including the struct definitions,
field descriptors and the two function bodies. In the same run, it translates
the original Go standard library and compares the `time.Time` representation
and all five clock function bodies to the Perennial module used by the proof.
Goose loads Linux/amd64 code
with cgo disabled and the `goose,purego` build tags. The root module is
v0.26.0. Its go.mod selects the v2.0.0 wire, btcutil, chainhash and txscript
modules. [Generator](generate.py) · [Generated declarations](BtcdGoose.lean) · [Release go.mod](https://github.com/btcsuite/btcd/blob/280d4d2db6400136f284f121189d9c2942425a78/go.mod)

Two Lean environments check the same contract source, both on Lean 4.34.1.
btclean’s checks equality to the consensus predicate. Perennial’s checks
the translated program against the contract. The replay compiles the same
`Finality.lean` file in both environments. This remains a source-level link:
each build elaborates the file separately, against its own dependencies, and
the link assumes both elaborate it to the same definitions. Each environment
audits the axioms of its headline theorems. The normal root build checks
the consensus side. Run the replay script for the Go side. [Shared contract](../../BtcLean/Impl/Btcd/Finality.lean) · [Root audit](../../Tests/AxiomAudit.lean) · [Perennial audit](Audit.lean)

## One kernel for the rule and the Go proof

Perennial is now a Lake dependency of btclean, pinned to the same commit
as the replay. Its batteries and Qq revisions equal mathlib's, so Lake
resolves one copy of each and the mathlib cache stays valid. The Go proofs
build as the `GoProof` library. It is not a default target: Perennial has no
build cache, and its first build compiles about 1,500 Perennial and Iris jobs
from source, including Perennial's natively compiled tactic library (about
ten minutes on four cores, measured on November 29, 2026).

```sh
lake build GoProof
Verification/Btcd/check.sh ../perennial-finality ../btcd   # snapshots, both kernels
```

`EndToEnd.lean` imports `Proof.lean` and the mathlib-based
`Refinement.lean` together. Its theorem
`wpIsFinalizedTransaction_isLockTimeSatisfied` states the Go triple with
the consensus predicate `TxBody.isLockTimeSatisfied` as the return value,
under explicit representation hypotheses for the lock time, the sequences, the
height and the clock. One kernel checks the whole chain, so the earlier
assumption that two builds elaborate `Finality.lean` alike is no longer
needed for this theorem. `GoAudit.lean` audits it, and `ScriptAudit.lean`
the Script triples, against the repository's axiom allowlist. They are
separate because the finality snapshot `BtcdGoose.lean` (btcd v0.26.0) and
the spend-path snapshot both declare `wire/v2` and `chainhash/v2`; no module
may import both. [End-to-end theorem](EndToEnd.lean) · [Audit](GoAudit.lean) · [Script audit](ScriptAudit.lean)

The spend-path snapshot covers every top-level declaration of the fork's
`engine.go`, `opcode.go`, `opcode_dispatch.go`, `stack.go`, `scriptnum.go`,
`tokenizer.go`, `script.go`, `sigvalidate.go`, `taproot_verify.go`,
`sighash.go`, `hashcache.go`, `error.go` and `findanddelete.go`, the whole
`internal/scriptcrypto` package (`scriptcrypto.go` and `ecdsalax.go`), and the `wire/v2`, `chainhash/v2` and `encoding/hex` declarations
those name, with the body of `wire.VarIntSerializeSize`, which
`TxWitness.SerializeSize` calls. Goose's declarations are kept verbatim and in order; a
declaration is left out only when it names a package with no Lean model here,
or a left-out declaration, and `TxscriptGoose/Dropped.txt` lists each with the
name that caused it. The `scriptcrypto` functions that call btcec or secp256k1
keep their names but lose their bodies, so proofs give them
trusted contracts as hypotheses over `#(functions scriptcrypto.F [])`: this is
the cryptographic boundary of D10. `TxscriptGoose/` holds one module per
dependency package, `Base` (names, type descriptors, constants), one module of
function bodies per Go file, and `Types` (structures and per-type
assumptions); `TxscriptGoose.lean` is the umbrella. [Snapshot](TxscriptGoose.lean) · [Left out](TxscriptGoose/Dropped.txt)

The snapshot is of the fork at `4024e569` (branch `script-verify-goose`),
four commits on `53dda0b`. `28648f33` computes `chainhash.DoubleHashRaw`'s
second hash with `Sum256`, and the root and txscript `go.mod` replace
`chainhash/v2` with the fork's `./chainhash`. `82c9fa45`, `528b8f3f` and
`4024e569` replace `dcrd/dcrec/secp256k1/v4` with branch `secp256k1-goose` of the
Roasbeef/dcrd fork (v4.4.1 and six commits that let Goose translate the verify path,
[Secp/README.md](Txscript/Crypto/Secp/README.md#patched-dcrd)) in every
module of the fork that requires it; `txscript/` is unchanged.
`53dda0b` is the branch based on upstream btcd
master at `2c467023` (November 23, 2026); its `txscript/` is that of
`9c971df` except one line of `sighash.go` (`53dda0b`: the legacy hash type
is written as a `uint32`), and the commits between hold the node-side
changes below: about 27.1K lines, 252 txscript
function bodies and 20 modules, with 38 declarations dropped by the generator
and listed in `Dropped.txt`. Besides the spend-path files, the generator
translates the `standard.go`, `pkscript.go`, `consensus.go` and `taproot.go`
declarations the spend path calls or names (`SPEND_PATH_DECLS`), and every
top-level declaration of `golang.org/x/crypto/ripemd160` at the version
`txscript/go.mod` requires (`TxscriptGoose/Ripemd160.lean`; its `init`, which
registers the hash with `crypto`, is dropped). Goose rejected nothing. Exactly seven boundary
function bodies are absent because they call btcec or secp256k1:
`ECDSAPubKeyParses`, `ECDSAVerifyRS`, `SchnorrPubKeyParse`,
`SchnorrSignatureParse`, `SchnorrVerify`, `TaprootOutputKey` and
`taprootOutputKeyFromTweak`. These are the trusted leaves of decision D10,
now each proved from a second snapshot of the btcec and secp256k1 code under
them ([secp256k1 leaves](Txscript/Crypto/Secp/README.md)); the
ECDSA signature parser (`parseDERLax`), the range checks and the low-S
normalisation have bodies and are proved
([cryptographic boundary](Txscript/Crypto/README.md)). The
snapshot is generated once and shared by every proof, so parallel proofs never
regenerate it ([D16](decisions.md#d16--snapshot-the-spend-path-once)). The
Perennial subset builds in 1,503 jobs in about 9.3 minutes on four cores, with
about 4.2 GB peak memory.

The proved Script triples are listed below. The statements are in the tree;
each directory has an `Audit.lean` that checks the axioms of its theorems, and
no build was run for this documentation change.

* Stack and numbers: `wpAsBool`, `wpCheckMinimalDataEncoding`,
  `wpMakeScriptNum` and `wpPushByteArray`, described below, and the stack
  methods in [`Txscript/Stack/`](Txscript/Stack/) (`wpPopByteArray`,
  `wpPopInt`, `wpPopBool`, `wpPushInt`, `wpDropN`, `wpDupN`, `wpNipN`,
  `wpPickN`, `wpRollN`, `wpRotN`, `wpSwapN`, `wpOverN`, `wpTuck`, `wpDepth`
  and others).
* Tokenizer ([`Txscript/Tokenizer/`](Txscript/Tokenizer/)): `wpNext` against
  `Token.read` (given the little-endian width specifications as hypotheses),
  and its loop clients `wpCheckScriptParses`, `wpScriptHasOpSuccess`,
  `wpIsPushOnlyScript` and `wpCountSigOpsV0`.
* Cryptographic boundary and sighash
  ([`Txscript/Crypto/`](Txscript/Crypto/README.md),
  [`Txscript/Sighash/`](Txscript/Sighash/)): `wpParseDERLax` shows the Go
  `parseDERLax` returns what the Lean `Der.parseLax` returns for every input;
  `wpECDSAVerify` shows the ECDSA path returns `Ecdsa.verifyEncoded false`
  given one leaf contract, `ECDSAVerifyRSContract`; `wpDoubleHashH`,
  `wpHash160`, `wpHash256`, `wpNormalizeS`, `wpScalarInRange` and
  `wpScalarBelowOrder` are proved. For the sighash
  ([README](Txscript/Sighash/README.md)), the five hash-cache helpers
  (`wpCalcHashPrevOuts` and four more), the cache constructor
  `wpNewTxSigHashes`, the BIP143 sighash `wpCalcWitnessSignatureHashRaw`, the
  Taproot sighash `wpCalcTaprootSignatureHashRaw` and the legacy sighash
  `wpCalcSignatureHash` for all hash types, over the contracts bundled in
  `SighashContracts`; each states its preconditions.
* Signature removal ([`Txscript/FindAndDelete/`](Txscript/FindAndDelete/README.md)):
  `wpPushEncoding`, `wpScriptOpEnd`, `wpFindAndDelete`, `wpRemoveSignature`
  and `wpRemoveOpcodeRaw` against the Lean `findAndDelete` and
  `removeCodeSeparators`.
* The hypotheses `SliceInt32Semantics`, `SliceInt32LowSemantics`,
  `VerifyNegSInvariant` and `DoubleHashHContract` no longer exist.
* `getStack`, `wire.VarIntSerializeSize`, the null-outpoint test of
  `newTxSigHashes` and `LockTimeThreshold` are proved from the snapshot at
  `713a2a4` (`getStackContract_holds`, `varIntSerializeSizeContract_holds`,
  `wpNewTxSigHashes` through `bytes.Equal`, and the translated constant); the
  hypotheses `HashEqualsSemantics`, the threshold value, `GetStackContract`
  and `VarIntSerializeSizeContract` are no longer assumed by the top-level
  theorems.
* Opcode handlers ([`Txscript/Engine/`](Txscript/Engine/README.md)): 64 of
  the 69 handlers have a `HandlerRefines` or `HandlerRefinesOn` theorem
  against the rule (18 numeric handlers in `Arith/`, 16 rearrangements and
  inspections in `Rearrange/`, 10 pushes, hashes and lock-time handlers in
  `Push/`, and 20 earlier ones). The five signature opcodes have Go-order
  models proved equal to the rule
  ([`Engine/Sig/`](Txscript/Engine/Sig/README.md)), given that the fork's
  signature calls answer the rule's checker on the queries that opcode
  asks (`SigLinkOn`; the Lean transaction checker is answered on every
  query, `sigLink_ofSpend`), and `SigHandlerRefines`
  theorems against the Go source in the legacy, witness v0 and tapscript
  modes (`OP_CHECKSIG(VERIFY)`, `OP_CHECKSIGADD`,
  `OP_CHECKMULTISIG(VERIFY)`; [Go triples](Txscript/Engine/Sig/Go/README.md)).
  With MINIMALDATA on, the numeric, `OP_PICK`/`OP_ROLL`, lock-time,
  multisig and `OP_CHECKSIGADD` handlers have accept-only theorems
  (`HandlerRefinesStrict`: a nil error comes with the rule's result, and a
  rule failure with a non-nil error). With the signature policy bits
  (CONST_SCRIPTCODE, STRICTENC, LOW_S, NULLFAIL, WITNESS_PUBKEYTYPE,
  DISCOURAGE_UPGRADEABLE_PUBKEYTYPE) set, every signature handler is
  accept-only: its Go triple follows the bit and the Go-order model compares
  with the rule for any flag word (`Sig.checkSig_agrees_any` and its
  multisig and `OP_CHECKSIGADD` forms).
* Taproot verification ([`Txscript/Taproot/`](Txscript/Taproot/README.md)):
  `tapLeafHash`, `tapBranchHash`, `tapscriptRootHash`,
  `parseControlBlockFields`, `verifyTaprootLeafCommitmentFields` and the
  key-path `Verify` against the rule's `verifyScriptPath` and BIP340 check.
* Engine setup and witness programs
  ([`Txscript/Engine/Setup/`](Txscript/Engine/Setup/README.md)):
  `wpNewEngine`, `NewEngine` against `verifyScript`, and
  `wpVerifyWitnessProgram`.
* Dispatch and execution
  ([`Txscript/Engine/Loop/`](Txscript/Engine/Loop/README.md)):
  `dispatchOpcode`, `executeOpcode`, `Step`, `execute` and `Execute`, and the
  top-level theorems `newEngine_execute_any` and
  `newEngine_execute_any_scriptCheck`.
* The node's per-input check ([`Blockchain/`](Blockchain/README.md)):
  `wpValidateInput` proves the fork's `validateInput`, the sequential per-item
  body of the script validator (fork commit `8971798`, `9c971df` plus one
  commit), against `scriptCheck` on the coins the utxo view holds. It derives
  the engine theorem's caller facts from the work item and the view: the
  index and input, the spent outputs, the fetcher contract and its agreement,
  the amount and script, resolution, and the non-null outpoint.
  `wpTxValidatorValidate` proves the goroutine validator `txValidator.Validate`
  (goroutines and channels, in Perennial's concurrent logic) against the
  per-item check, and `wpValidateTxInputs_block` and
  `wpValidateItemsConcurrent_block` state the per-transaction check under a
  block's flag word with no flag hypothesis: segwit enforcement implies BIP16
  enforcement is proved from the header rule, given the segwit deployment
  facts `Activation.SegwitStateFact` and `Activation.SegwitParams`.
* Standard-library and package-state facts proved from the translated bodies:
  `bytes.Equal`, `bytes.Compare`, `bytes.Buffer.Write`, `WriteByte` and
  `Bytes`, `binary.LittleEndian.Uint16` and `Uint32`, `errors.As` on the two
  error kinds the signature handlers use, and `checkSignature` with a `nil`
  signature cache ([`Txscript/Init/`](Txscript/Init/README.md) and the `Std*`
  modules of each directory).
* The hypotheses `SliceInt32Semantics`, `SliceInt32LowSemantics`,
  `VerifyNegSInvariant` and `DoubleHashHContract` no longer exist.

## The Go-source statement

`newEngine_execute_any` ([`Engine/Loop/ExecWitnessTop.lean`](Txscript/Engine/Loop/ExecWitnessTop.lean))
states, for the fork at `4024e569`, that for a spend meeting the assumptions
below, `NewEngine` either returns a non-nil error and the Lean rule
`verifyScript` fails the spend, or returns `nil` and an engine on which
`vm.Execute()` returns `nil` exactly when `verifyScript` accepts it. The spend
may be legacy, P2SH, native or nested witness v0 (P2WPKH, P2WSH), Taproot key
path or script path, or a witness version without rules.
`newEngine_execute_any_scriptCheck` is the same against `scriptCheck`, for
coins matching the inputs one for one. Both are in
`Engine/Loop/ExecWitnessAudit.lean`, which checks their axioms.

Since fork commit `9c971df` (`24e83b1` before the fork was rebased) the
engine checks the top stack element after the
script that leaves a witness program (the scriptPubKey of a native program,
the redeem script of a nested one) before it verifies the program, with
`CheckErrorCondition(false)`, in the order of BIP 141 and of the rule's
`verifyScript`. The theorems therefore make no assumption about a recorded
program whose bytes read as false.

**MINIMALDATA allowed on.** The Lean rule models MINIMALDATA as off: it has
no minimal-push check and reads numbers without the minimality requirement
(`ScriptNum.read false`). btcd with the bit set also rejects an executed push
that is not minimal (`checkMinimalDataPush`) and a number operand that is not
minimally encoded. The other policy bits likewise only add failures in
btcd. `Exec.Minimal.newEngine_execute_any`
([`ExecWitnessTopMinimal.lean`](Txscript/Engine/Loop/ExecWitnessTopMinimal.lean))
holds for every flag word with the witness bit only with the P2SH bit, any
of the fourteen policy bits set, and is accept-only against the consensus
rule `verifyScript (flagsOf flags)`: `NewEngine` returns an error only when
`verifyScript` fails or for a policy rejection the rule does not model
(`Setup.NewEnginePolicyRejects`), and `Execute` returns `nil` only when
`verifyScript` accepts. It does not assume that the previous outputs
resolve. For btcd's `StandardVerifyFlags`, the mempool's word, the node's
per-input check returns `nil` only when `scriptCheck` with every consensus
flag accepts (`Blockchain.wpValidateInput_standard`), and its sequential
per-transaction check `validateTxInputs` returns `nil` only when
`scriptCheck` accepts every input it checks
(`Blockchain.wpValidateTxInputs_standard`).
`Exec.Minimal.newEngine_execute_any_minimal_iff` adds the converse when the
bit is clear, with the resolution assumption. Both take the other
assumptions below unchanged and are audited in
`Engine/Loop/ExecMinimalAudit.lean`.

The theorems assume the following. Each item is a hypothesis of the theorem or
a field of the structure `ExecHyps`
([`ExecHyps.lean`](Txscript/Engine/Loop/ExecHyps.lean)); none is an axiom.

* **Cryptographic contracts.** `ScriptCryptoSha256` (field
  `ExecHyps.cryptoSha`; `ExecHyps.cryptoStd` builds `ScriptCryptoResidual`
  from it): for the seven boundary functions named above, the
  structures `SecpEcdsaHyps` (the translated secp256k1/v4 and btcec code
  under `ECDSAVerifyRS` and `ECDSAPubKeyParses`, contracts for its field,
  scalar and group operations (the scalar inverse is proved; only its
  `math/big` helper is assumed, to return some 32 bytes, finding 35), the
  key parser as `parseSec1`; no package variable since the dcrd fork
  builds `n` as a field value where `Verify` uses it, finding 40), `SecpSchnorrHyps` (btcec's
  schnorr code under `SchnorrPubKeyParse`, `SchnorrSignatureParse` and
  `SchnorrVerify`, further field, scalar and `fmt` contracts, and three package
  variables; no fact about the curve is assumed, since primality of `p`,
  closure of `add` and the cofactor fact `n⋅P = O` (issue 21) are proved in
  `BtcLean`) and `SecpTaprootHyps` (the bodies of `TaprootOutputKey`,
  `taprootOutputKeyFromTweak`, `TapTweakHash`, `TaggedHash` and btcec's and
  secp256k1/v4's `NewPublicKey`, and the package variable `TagTapTweak`), from which the seven contracts are proved
  ([secp256k1 leaves](Txscript/Crypto/Secp/README.md)); the hypotheses
  Go's generic SHA-256 is proved from (below); for `chainhash.TaggedHash`,
  whose contract is proved from its translated body
  (`chainhashTaggedHashContract_of`), the `FuncUnfold`s of `TaggedHash`
  and `NewHash` and the type facts of `chainhash.Hash` (`NewHashContract`
  is proved from the bodies of `NewHash` and `SetBytes`, finding 39); one
  fact about the process environment, `GodebugFips140NotOnly`
  (the run's `fips140` GODEBUG setting is not `only`), from which, with the
  package state of `crypto/fips140` that its initialiser leaves
  (`Fips140EnabledInit`, `wpFips140EnabledInit`),
  `crypto/internal/fips140only.Enforced` is proved to return `false`
  ([Fips140.lean](Txscript/Crypto/Hash/Fips140.lean)); and the code
  assumptions of Goose's
  `crypto/sha1` and `x/crypto/ripemd160` translations. The four RIPEMD-160
  tables of `x/crypto/ripemd160` holding their initialisers' values, SHA-256's
  round-constant table `_K` (`sha256K`, finding 37) and chainhash's tag cache
  `precomputedTags` holding the SHA-256 of each key (`precomputedTagsSha256`,
  finding 39) are package state, proved with the rest of it
  (`wpSpendPathInit`, below), and `ExecHyps.cryptoStd` and `ExecHyps.crypto`
  build `ScriptCryptoResidual` and the full `ScriptCryptoContracts` from
  them and `cryptoSha`. From these, `crypto/sha1.Sum` and
  `scriptcrypto.Ripemd160` are proved to compute `Sha1.sha1` and
  `Ripemd160.ripemd160` (`Txscript/Crypto/Hash/`). `Sum256Contract`, the
  tagged hash and the digest object's contracts are proved from Go's
  generic SHA-256 (`Txscript/Crypto/Hash/Sha256.lean`), so no hash is
  assumed to compute its specification. What the SHA-256 proofs assume
  instead: that the generic implementation is the one executed
  (`GenericSha256Executed`; its `block` field is not provable from the
  translation, finding 38, and the SHA-1 proof assumes the same of SHA-1's
  `block` inside `crypto.sha1.Assumptions`), the FIPS service indicator's
  specification (`RecordApprovedSpec`) and the code assumptions
  (`Sha256Code`), with `_K`'s contents from the package state above
  (stated with BtcLean's FIPS 180-4 constants by
  `sha256K_eq_roundConstants`). `ScriptCryptoSha256.residual` and
  `.contracts` build `ScriptCryptoResidual` and `ScriptCryptoContracts`
  from them, and `ExecHyps` takes `ScriptCryptoSha256`. The Taproot key path's two parse checks (`schnorrPubKey`,
  `schnorrSig`) are assumed to be the rule's.
* **Standard-library and package-state facts still assumed.** `ExecHyps`
  carries only the parts of the contract structures that have no proof, and
  builds the structures with the proved parts
  (`ExecHyps.deps`, `ExecHyps.tapDeps`, `ExecHyps.sighash`,
  `ExecHyps.taproot`):
  * The free list's `Borrow` and `Return` (fields `ExecHyps.borrow` and
    `ExecHyps.ret`). `ExecHyps.sighashStd` builds `SighashResidual` from
    them, with the SHA-256 digest object (`crypto/sha256.New`,
    `Sum(nil)`) proved from `cryptoSha` and `sha256Digest` as its digest
    predicate (`ExecHyps.sighashStd_digest`). `chainhash.DoubleHashRaw` is
    proved from the digest object and `Sum256`
    (`Sighash/StdDoubleHashRaw.lean`, for the body of fork commit
    `28648f33`, which computes the second hash with `Sum256`). The
    `bytes.Buffer` methods, the three `standard.go` template tests, the
    `wire/v2` workers `WriteTxOutBuf`, `writeOutPointBuf` and
    `WriteVarBytesBuf`, `binary.Write` (`Sighash/StdBinaryWrite.lean`; the
    legacy hash type is passed as a `uint32` since fork commit `53dda0b`) and `MsgTx.SerializeNoWitness`
    (`Sighash/StdSerialize.lean`, given the free list) are proved
    (`SighashResidual.contracts`).
  * The residual signature contract: the signature cache's method
    (`SigCacheMethodContract`). `errors.As` on a script `Error` and
    on `errECDSAParse`, and `checkSignature`, are proved
    (`SigDepsResidual.deps`), and so are `removeSignature` and
    `calcSignatureHash` (`removeSignatureSpec_of`,
    `calcSignatureHashSpec_of`): the loop supplies their conditions (a
    signature of at most 520 bytes, from the rule's element-size invariant
    `LoopFacts.fits`; a script code that tokenizes with fewer than `2 ^ 31`
    bytes, from `CodeInv` and `NewEngine`'s parse check) and the opcode
    table from the globals.
  * Package initialisation, as one field `ExecHyps.globals`: the package
    variables the spend path reads hold what the translated `spendPathInit`
    leaves in them (`Init/SpendPath.lean`, `wpSpendPathInit`: the order
    constants, the OP_SUCCESS table, the opcode table and `opcodeArrayRef`,
    the BIP341 tags, the six `errors.New` errors, `binary.LittleEndian`,
    wire's `littleEndian`, the four RIPEMD-160 tables of
    `x/crypto/ripemd160`, SHA-256's `_K` and chainhash's tag cache, whose
    store runs `sha256.Sum256`, so `wpSpendPathInit` takes the SHA-256
    hypotheses; `Init/HashInit.lean`). From it `ExecHyps` derives the signature and
    Taproot globals, the non-nil and shape facts of the errors, the address
    of wire's `littleEndian`, the opcode table (`ExecHyps.opcodeTable`) and
    the whole package state of the witness path
    (`ExecHyps.witnessGlobals`), so the top-level theorems take no package
    state in their preconditions. What stays trusted is that the Go runtime
    runs the package initialisers and that their relevant part is
    `spendPathInit`, whose stores are the variables' own initialiser
    expressions, copied by the generator (the opcode table's literal one
    keyed element per statement, `Init/OpcodeInit.lean`).
* **Caller facts.** The represented transaction and the script bytes; an index
  that is not negative and names input `inp`; one spent output per input; a
  non-nil previous-output fetcher meeting `FetcherSpec` and agreeing with the
  spent outputs (`FetcherAgrees`); a hash cache that is `nil` or built for the
  represented transaction and spent outputs (`ownHashCache`); `inputAmount`
  equal to the spent amount. With a recorded witness program, the hash cache
  is passed or every previous output resolves through the fetcher, and the
  signed input's resolves. This assumption is used for the agreement with
  the rule. Since fork commit `713a2a4` the signature paths check each read of
  a previous output or of the sighash cache and return the script error
  `ErrMissingPrevOut` instead of reading what is missing; at those read sites
  the triples hold without it (`wpNewTxSigHashes_entries`,
  `wpCalcTaprootSignatureHashRaw_any`, `wpOpcodeCheckSigWitnessV0_any`,
  `wpOpcodeCheckMultiSigWitnessV0_any`, the tapscript
  `wpOpcodeCheckSigTapscript_any`, `wpOpcodeCheckSigAdd_any` and
  `wpOpcodeCheckSigAdd_minimal_any`, the key path's
  `wpVerifyTaprootKeySpend_any`, and `wpVerifyWitnessProgram_any`). The
  accept-only loop and `Exec.Minimal.newEngine_execute_any` (and its
  `scriptCheck` form) do not assume it: they record only one previous-output
  entry per spent output, and every `ErrMissingPrevOut` is an error they
  allow. The exact theorems `newEngine_execute_any` and
  `newEngine_execute_any_scriptCheck` keep it, for `Execute` returning `nil`
  whenever the rule accepts. `SpendKinds`: for a
  version 0 program some input
  counts as version 0, and for an unwrapped 32-byte version 1 program some
  input counts as version 1. For the node's own call site, `validateInput` in
  `blockchain/scriptval.go`, these facts are proved from the work item and
  the utxo view, except the hash cache when one is passed, for which the
  entry invariant is proved at both ends but the `HashCache` methods are not
  ([`Blockchain/`](Blockchain/README.md)).
* **Flag conditions.** `PolicyOff`: the fourteen policy bits of the flag word
  are clear, MINIMALDATA and CONST_SCRIPTCODE among them (the `Exec.Minimal`
  theorems: no condition on the policy bits; with SIGPUSHONLY or CLEANSTACK
  set, `NewEngine` may also return an error for a scriptSig that is not
  push-only or for CLEANSTACK without P2SH and WITNESS,
  `Setup.NewEnginePolicyRejects`). The witness bit is set
  only with the P2SH bit. The fork's `blockchain` package only builds flag
  words from P2SH, DERSIG, CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY, WITNESS,
  STRICTMULTISIG (NULLDUMMY) and TAPROOT, so its words satisfy `PolicyOff`;
  the per-flag status is in the
  [loop README](Txscript/Engine/Loop/README.md#flag-words-beyond-policyoff).
* **Size bound.** One hypothesis, `TxFits tx`
  ([`SizeFits.lean`](Txscript/Engine/Loop/SizeFits.lean)): the
  transaction's serialization with its witnesses, the rule's `Codec.encode`,
  is at most 4,000,000 bytes, the value of `wire.MaxBlockPayload` that
  btcd's `MsgTx.MaxPayloadLength` and `MsgBlock.MaxPayloadLength` return.
  The engine's numeric bounds are proved from it: every scriptSig is shorter
  than `2 ^ 31` bytes (`TxFits.scriptSig_lt`) and every input's witness has
  a Go size (`TxWitness.SerializeSize()`) plus 50 below `2 ^ 30`
  (`TxFits.witness_lt`), since both are parts of the serialization. The
  input index bound (below `2 ^ 63`) holds of every signed index
  (`toNat_sint_lt`). `TxFits` is the p2p message bound: a transaction that
  arrives in a `tx` message, or inside a `block` message, was decoded by
  `wire.ReadMessage` from a payload of at most `MaxBlockPayload` bytes
  (`MsgTx.MaxPayloadLength`, `MsgBlock.MaxPayloadLength`), so its
  serialization is no longer. These two p2p entry points are the ones that
  establish it; the reader is not translated, so the fact is a hypothesis of
  the theorems, and for transactions that reach validation by other entry
  points it is an assumption. A version 0 witness may hold
  more than 1,000 items: the witness script then starts on an over-full
  stack, and the first step's stack-size check applies in Go as in the
  rule.
* **The Go semantics.** Perennial's Go instruction semantics and the type and
  `FuncUnfold` assumptions are typeclass parameters, and Goose's translation is
  trusted, as for the finality proof.

Not proved:

* **Termination.** The triples are Iris weakest-precondition statements, which
  give partial correctness: the postcondition holds if the call returns.
  Perennial at the pin has no total-correctness logic for Go programs
  ([D20](decisions.md#d20--state-termination-as-partial-correctness-with-a-loop-inventory),
  which also lists every loop of the spend path with its variant, not
  proved). The Lean rule is total; its script loop calls `step` at most once
  per byte of the script (`runFuel_eq`,
  [`RunSteps.lean`](Txscript/Engine/Loop/RunSteps.lean)).
* **That btcd with MINIMALDATA on accepts every spend the rule accepts.** It
  does not: it rejects non-minimal pushes and numbers, which the rule does
  not model. With the bit on, the top-level statement is accept-only
  (`Exec.Minimal.newEngine_execute_any`), and nothing characterises the
  spends btcd rejects beyond the rule's rejections.
  The Lean rule now models every policy flag as well
  ([`BtcLean/Script/`](../../BtcLean/Script/README.md#every-script-verification-flag)):
  `verifyScriptWith` takes the policy bits, equals `verifyScript` with them
  off (`verifyScriptWith_none`), and every bit only adds failures
  (`verifyScriptWith_mono`). The one-directional MINIMALDATA and other
  flag theorems here can therefore later be strengthened to exact
  statements against `verifyScriptWith` under the full flag word.
  `Exec.newEngine_execute_any_with` states the exact theorem against
  `verifyScriptWith (policyOf flags) (flagsOf flags)`, where `policyOf`
  decodes btcd's policy bits by meaning (`Engine/FlagsDecode.lean`), for
  words with every policy bit clear; no policy bit set has an exact
  statement yet (the
  [flag table](Txscript/Engine/Loop/README.md#flag-words-beyond-policyoff)
  lists each bit's accept-only theorems).
* **Unresolved previous outputs in the exact statement.** The accept-only
  statement (`Exec.Minimal.newEngine_execute_any`) holds without the
  resolution assumption; the exact `newEngine_execute_any` keeps it, so that
  `Execute` returning `nil` whenever the rule accepts is claimed only for
  spends whose previous outputs resolve (or whose cache is passed).
* **The witness bit without P2SH.** `NewEngine` rejects that word
  (`Setup.wpNewEngine_witness_noP2sh_invalid`); the top-level theorems
  assume it absent. Every policy bit may be set in the accept-only
  statements; see the
  [flag table](Txscript/Engine/Loop/README.md#flag-words-beyond-policyoff).
* **Exact statements with a policy bit set.** With a policy bit set the
  statements are accept-only against `verifyScript`; whether btcd rejects
  exactly what `verifyScriptWith` under the decoded policy flags rejects is
  not claimed.
* **The assumptions above.** Each is a hypothesis; the stretch goals that
  would discharge them are in
  [issue #10](https://github.com/Roasbeef/btclean/issues/10): the
  cryptographic leaves, the standard-library facts, the caller obligations,
  the flag conditions, MINIMALDATA on in the loop, the standing hypotheses
  (package initialisation, the signature cache).
* **The binary.** Nothing here concerns a compiled executable
  ([issue #7](https://github.com/Roasbeef/btclean/issues/7)).

`OP_0` on non-empty data and the opcode tables, which the handler theorems
take as hypotheses, are handled in the loop by `lastData_of_zero` and
`CountedNoData`, and by the opcode-table assumption above. The register lists
each precondition ([findings](findings.md)). The full `lake lint` runs out of
memory on the shared machine and passes module by module
([issue #9](https://github.com/Roasbeef/btclean/issues/9)).

`TxscriptAsBool.lean` is the first triple about the fork's Script engine.
Given ownership of a byte slice holding `bs`, the translated `asBool` returns
`castToBool` of those bytes and returns the ownership. The loop invariant
says every byte before the range counter is zero; the counter's distance to
the slice length decreases on each backedge. The translation is the
`TxscriptGoose` snapshot, generated by `generate_txscript.py` from the fork's
nested `txscript/` module at the commit recorded there; the generator reads
that commit with `git archive`, so the fork checkout's own HEAD does not
matter. `TxscriptGooseProof.lean` holds the `Error` struct's points-to
instances, copied from Goose's `proofgen` output by the same script. [Script Boolean triple](TxscriptAsBool.lean) · [Generator](generate_txscript.py) · [Lean rule](../../BtcLean/Script/Bool.lean)

The per-input check of the node's script validator has its own snapshot,
`BlockchainGoose/`, generated by `generate_blockchain.py` from the fork's root
module at the same commit as `TxscriptGoose/`, `4024e569` (the generator
takes the commit from `generate_txscript.py`, so both snapshots translate
one tree).
Since fork commit `7243401`, the root `go.mod` replaces `txscript/v2` by the
in-tree `./txscript` module, so the node packages in the fork build against
the engine the `TxscriptGoose` snapshot translates, and the theorems about
`validateInput` are about it composed with that engine. The snapshot holds
the work item, the utxo view types and accessors, `validateInput` and its
error builders, the item builder `txValidateItems`, the sequential checks
`validateItems` and `validateTxInputs`, the flag word `blockScriptFlags`,
the goroutine validator `txValidator` and `ValidateTransactionScripts`, and
`btcutil.Tx` with its accessors. It imports `TxscriptGoose` for the engine, `wire`
and `chainhash`. `check.sh` with a fork checkout regenerates and
compares both snapshots. [Generator](generate_blockchain.py) · [Proofs](Blockchain/README.md)

Go's generic SHA-256 has a third translation,
`Txscript/Crypto/Hash/Sha256Goose.lean`, generated by `generate_sha256.py`
from the Go 1.26.11 standard library (`crypto/internal/fips140/sha256`,
`crypto/internal/fips140deps/byteorder` and the bodies of `crypto/sha256.New`
and `Sum256`) with the `purego` tag, so `block` is the generic one, and
`spendPathVarsInit`, the store of `_K`'s initialiser, added to the package
through a Goose overlay. `check.sh` regenerates and compares it. [Generator](generate_sha256.py) · [Proofs](Txscript/Crypto/README.md#sha-256)

`TxscriptScriptNum.lean` proves the fork's number decoding. The translated
`checkMinimalDataEncoding` returns nil exactly when `ScriptNum.IsMinimal`
holds. `MakeScriptNum` returns `(n, nil)` with the signed value of `n` equal
to `k` when `ScriptNum.read` returns `some k`, and `(0, err)` with a non-nil
`err` when it returns `none`. The triple assumes a length limit of at most
eight bytes, which covers consensus's four and five; above eight Go's shifts
wrap and the `int64` accumulator no longer holds the Lean integer. The decode
loop's invariant is the little-endian value of the bytes read so far. The
error's code is not part of the claim. The calls to `scriptError` and
`checkMinimalDataEncoding` resolve through explicit `FuncUnfold` parameters. [Script number triple](TxscriptScriptNum.lean) · [Lean rule](../../BtcLean/Script/Num.lean)

`TxscriptStack.lean` defines the representation predicate the engine proof
will reuse. `ownStack s minimal items` says the Go `stack` at `s` holds the
Lean list `items`, top first: its `stk` slice holds slot slices in reverse
order, owned with spare capacity, and each slot points to its item's bytes
read-only, since btcd's items alias the script and each other and are never
written. `PushByteArray` takes a stack representing `items` to one
representing `bs :: items`. `PopByteArray` goes through `nipN`'s reslicing
and is the next stack triple. [Stack representation](TxscriptStack.lean)

## What the proofs cover

| Obligation | Checked result |
| --- | --- |
| Lock time | Zero succeeds immediately. Below 500,000,000 the helper widens the signed height. At or above it the helper uses signed Unix seconds. Equality with either cutoff falls through to the input scan. |
| Time | The value method and pointer wrapper read the same seconds. With a monotonic reading, Go extracts the wall seconds from the packed field. Otherwise it reads the extended seconds. Epoch adjustment uses 64-bit arithmetic. The public constructor `time.Unix(s, 0)` round-trips every signed seconds word, including negative values. [Clock proofs](Unix.lean) · [Go implementation](https://github.com/golang/go/blob/go1.26.11/src/time/time.go#L181-L189) · [Perennial seconds proof](https://github.com/mit-pdos/perennial/blob/4b18a8f4bb14e57a2eec31007f881afa45711f2e/Perennial/Proof/time/Time__sec.lean) |
| Inputs | The invariant says each earlier sequence equals `0xffffffff`. The first other sequence returns false. Reaching the end returns true, including on an empty slice. Ownership of the wrapper field, message fields, slice and sequence fields is returned on every exit. |
| Loop termination | Goose’s range starts at zero, guards on signed `i < len` and increments by one. The WP uses the non-overflow lemma at the actual loop increment. The natural measure `(len.toInt - i.toInt).toNat` strictly decreases on every backedge. There is no fuel parameter or fixed test length. [Range semantics](https://github.com/mit-pdos/perennial/blob/4b18a8f4bb14e57a2eec31007f881afa45711f2e/Perennial/Golang/Defn/Slice.lean#L49-L60) |
| Bitcoin domain | The Go proof covers signed heights and times as words. The consensus theorem requires their signed values to equal the natural-valued height and chosen clock in the Lean context. The caller supplies the mapping from input pointers to the transaction’s sequence list in order. |

## Where the claim ends

The WP requires ownership of fields in valid, stable Go objects. It assumes
Perennial’s Go instruction semantics, the generated mapping from named Go
types to struct layouts, dispatch of the accessor to its generated body,
and the time package semantics. The public time constructor also requires
an initialized time package. Axiom auditing detects hidden proof admissions.
The semantic hypotheses above remain explicit parameters of the theorem.
Goose itself and its translation of Go into GooseLang are trusted.
[Go theorem](Proof.lean) · [Pinned Perennial](https://github.com/mit-pdos/perennial/tree/4b18a8f4bb14e57a2eec31007f881afa45711f2e)

Perennial’s ordinary weakest precondition establishes safety and the
postcondition upon return. The decreasing counter rules out an infinite
sequence of input-loop iterations. Whole-call termination for every modeled
execution is a stronger statement. In particular, the semantics permits a
struct-allocation choice that enters the self-looping `AngelicExit`.
[Allocation and exit semantics](https://github.com/mit-pdos/perennial/blob/4b18a8f4bb14e57a2eec31007f881afa45711f2e/Perennial/Golang/Defn/PostLang.lean#L498-L512) · [Exit step](https://github.com/mit-pdos/perennial/blob/4b18a8f4bb14e57a2eec31007f881afa45711f2e/Perennial/Golang/Defn/PostLang.lean#L429)

The caller still has to establish the heap relation and select the right
cutoff under BIP113. The compiled helper now has a separate
finite-return proof for the pinned Linux/riscv64 ELF. Its ABI and memory
preconditions are explicit. The published Linux/amd64 executable remains
the next architecture target. [RISC-V proof and replay](RiscV/README.md) · [Consensus roadmap](../../reports/Bitcoin%20consensus%20verification%20roadmap.md) · [Verification log](log.md)

## What another Go project can reuse

Start with a second ordinary Go function that iterates over a slice or uses
a standard-library time. Reuse the Unix lemmas and signed range measure,
then write the new function’s input ownership and return predicate. A shared
Go proof repository would own those reusable lemmas, a pinned Goose replay
and axiom checks. btclean would continue to own the Bitcoin rule and
its representation relation. A second consumer tells us which interfaces
deserve a package of their own. Perennial’s distributed and crash logics
are available for callers that actually need them.
