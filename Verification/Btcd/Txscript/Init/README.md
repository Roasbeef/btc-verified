# Package state and the standard-library facts that stay assumed

The Script proofs take facts about package variables and about a few Go
standard-library functions. This directory proves what holds without a
package initialiser: the `binary.LittleEndian` variable and the tokenizer's
`LittleEndian` width specifications. It also records, in one place, which of
those facts are proved elsewhere from translated bodies and which stay
assumptions of the top-level theorem, and why.

| Module | Content |
| --- | --- |
| `LittleEndian.lean` | The read-only points-to of `binary.LittleEndian` from its address being non-null; the tokenizer's two width specifications from that fact. |
| `SigDeps.lean` | The two width specifications from a `SigDeps` value. |
| `SigDepsResidual.lean` | `SigDepsResidual`: the fields of `SigDeps` with no proof; `SigDeps` built from them with `errors.As` and `checkSignature` proved. |
| `SpendPathState.lean` | `SpendPathState`: the pointers and slices the package initialisation allocates. |
| `OpcodeInit.lean` | The opcode table's initialisation `spendPathOpcodeInit`: one statement shape proved once, the 256 statements by induction, the resulting array against `opcodeTableVal`. |
| `HashInit.lean` | The initialisation of SHA-256's `_K` and of chainhash's tags and tag cache `precomputedTags`: `wpSha256Alloc`, `wpSha256VarsInit`, `wpChainhashVarsInit`. |
| `SpendPath.lean` | `spendPathInit`, the spend path's package initialisation, and its triple `wpSpendPathInit`; what its postcondition `SpendPathGlobals` gives. |
| `Audit.lean` | Axiom audit (`lake build Txscript.Init.Audit`). |

The proofs of the specifications themselves are in
[`../Tokenizer/StdLittleEndian.lean`](../Tokenizer/StdLittleEndian.lean).

## The `LittleEndian` specifications

The tokenizer reads the length field of `OP_PUSHDATA2` and `OP_PUSHDATA4` with
`binary.LittleEndian.Uint16` and `Uint32`, called through the package
variable `LittleEndian`: the pointer method loads the variable and calls the
value method. `LittleEndianUint16Spec` and `LittleEndianUint32Spec`
(`Tokenizer/State.lean`) state the result as `LittleEndian.combine` of the
bytes. `Tokenizer/StdLittleEndian.lean` proves both from the bodies of
Perennial's translation of `encoding/binary` (`Perennial.Code.encoding.binary`,
built), reached through the `MethodUnfold` instances of
`littleEndian.TypeAssumptions`. The proofs follow Perennial's
`littleEndian.Uint32.wp_proof` and `wp_LittleEndian_Uint32_of`
(`Perennial/Proof/encoding/binary/`, not built here), with the bit arithmetic
re-proved locally. The one premise left is the persistent points-to of the
variable `LittleEndian`.

`binary.LittleEndian` is a variable of a struct type with no fields
(`littleEndian struct{}`). Its typed points-to is the empty conjunction
together with the address being non-null, so the read-only points-to at any
value follows from the address of the variable alone.

Checked claims:

* `toNat_or_shl`, `leToU16_2`, `leToU32_4` (`Tokenizer/StdLittleEndian.lean`):
  `x ||| (b <<< k)` is `x + b * 2 ^ k` when `x` fits in `k` bits, and the
  little-endian value of two (four) bytes is the shift-and-or expression of
  the Go body.
* `littleEndianUint16Spec_of_global`, `littleEndianUint32Spec_of_global`
  (`Tokenizer/StdLittleEndian.lean`): given the points-to of `LittleEndian`,
  both specifications hold.
* `littleEndian_global`: if the address of `LittleEndian` is non-null, the
  variable holds any `littleEndian` value read-only.
* `littleEndianUint16Spec_of_ne_null`, `littleEndianUint32Spec_of_ne_null`:
  if the address of `LittleEndian` is non-null, the two specifications hold.
* `SigDeps.littleEndian_global`, `SigDeps.littleEndianUint16Spec`,
  `SigDeps.littleEndianUint32Spec`: a `SigDeps` value gives the points-to of
  `LittleEndian` and both specifications, so a theorem that takes a `SigDeps`
  value needs neither as a separate hypothesis.
* `errorString_ne_nil`: an `errors.New` value is not the nil interface.
* `SigDepsResidual.deps`: the full `SigDeps` from `SigDepsResidual`, with
  `errorsAsScript` (`wpErrorsAsScript`), `errorsAsEcdsa` (`wpErrorsAsEcdsa`
  on the `errors.New` value at the residual's pointer), `ecdsaErr_ne_nil`
  and `checkSignature` (`wpCheckSignature_of_cache`, given the cache's method
  contract) proved. `SigDepsResidual.deps_ecdsaErr`, `deps_le`,
  `deps_errIdx`: its values are the residual's.

## What stays assumed, and why

* **That Go runs the package initialisers.** The package state the
  top-level theorem assumes (`ExecHyps.globals`) is exactly the
  postcondition of the proved `spendPathInit` (below). What is trusted is
  that the Go runtime runs each package's initialiser before the spend path
  is called, and that the relevant part of that initialiser is
  `spendPathInit`: Goose's allocation steps, copied by the generator, and the
  variables' own initialiser expressions, copied verbatim into the
  translated functions (the opcode table's literal one keyed element per
  statement, below).
* **The signature cache.** `checkSignature` is proved with a `nil` cache
  (`wpCheckSignature_nil`); the cache's method is declared in `sigcache.go`,
  which the snapshot does not translate, so its behaviour is the hypothesis
  `SigCacheMethodContract` ([`../Engine/Sig/Go/`](../Engine/Sig/Go/README.md)).

Not proved here: any of the items above. They are the standing
hypotheses of
[issue #10](https://github.com/Roasbeef/btclean/issues/10).

## Package initialisation: `spendPathInit`

Goose emits one `initialize'` per package: it allocates every package
variable (`go.GlobalAlloc`), runs the initialisers of the imported packages,
then stores the variables' initial values. The snapshot drops those
functions, because txscript, scriptcrypto, wire and chainhash import
packages with no Lean model here (`bufio`, `encoding/base32`,
`encoding/json`, `btcec/v2/ecdsa`). `generate_txscript.py` therefore keeps
the parts the spend path needs, without a fork change:

* `TxscriptGoose/Alloc.lean`: per package, `spendPathAlloc`, the
  allocation steps of the variables below, copied from Goose's
  `initialize'`.
* `spendPathVarsInit` (txscript, scriptcrypto, ripemd160, chainhash) and
  `spendPathSuccessInit` (txscript): Go functions the generator writes into
  its translated copies of the module and of `golang.org/x/crypto` (never
  into the fork or the module cache) with the variables' initialiser
  expressions copied verbatim from the source. Goose translates them like
  any other function. Chainhash's stores the seven tags and then the map
  literal of `precomputedTags`, whose values are `sha256.Sum256` of each tag,
  in the order of `hash.go`'s `var` block.
* `generate_sha256.py` does the same for Go's
  `crypto/internal/fips140/sha256`: `spendPathVarsInit` (`_K = ...`, the
  round-constant literal copied verbatim), added to the toolchain's package
  through a Goose `-overlay` rather than a copy, and `spendPathAlloc`, the
  allocation of `_K` (both in `Crypto/Hash/Sha256Goose.lean`).
* `spendPathOpcodeInit` (txscript): the opcode table's literal
  `[256]opcode{K: {K, "NAME", LEN}, ...}` lists all 256 keys (the generator
  checks the count), so the generator writes it as one assignment
  `opcodeArray[K] = opcode{K, "NAME", LEN}` per keyed element, key and
  element copied verbatim in the literal's order, into the zero-valued
  variable, then `opcodeArrayRef = &opcodeArray` from `tokenizer.go`'s
  `init`, which the generator checks is exactly that assignment. In Go the
  assignments leave the array the literal denotes.

`spendPathInit` (`SpendPath.lean`) is the allocation of `binary.LittleEndian`
(Perennial's `encoding/binary` initialiser, that one step), the six
`spendPathAlloc`s and the seven proved store functions, SHA-256's first and
chainhash's second, as Go orders the initialisers of imported packages.
Chainhash's store calls `sha256.Sum256`, so `wpSpendPathInit` takes the
hypotheses of the SHA-256 proofs (`Sha256Code`, `GenericSha256Executed`,
`RecordApprovedSpec`). `wpSpendPathInit`:
from nothing, it returns with `SpendPathGlobals`, read-only, which gives
`ownSigGlobals`, `ownTapGlobals`, `isSuccessTable`, `isOpcodeTable` at the
address of `opcodeArray`, the BIP341 tags, the group and half orders, the
six `errors.New` errors with the two tweak errors at different pointers,
the address of wire's `littleEndian`, the four RIPEMD-160 tables, `_K`
(`sha256K`) and the tag cache (`precomputedTagsSha256`). `ExecHyps.witnessGlobals`
(`Engine/Loop/ExecHyps.lean`) derives from it the whole package state the
top-level theorems used to take in their precondition
(`Setup.ownWitnessGlobals`).

The opcode table's proof (`OpcodeInit.lean`) does not step the 256
statements symbolically, which ran out of memory on the literal. The
translated body is 256 statements of one shape: `entryStmt` is that shape
with the key, the name and the length expression as parameters, and
`wpEntryStmt` its triple, proved once with `wp_auto`. `opcodeEntries` lists
the 256 parameters, and `spendPathOpcodeInit_impl` checks by `rfl` that the
translated body is exactly those statements followed by the
`opcodeArrayRef` store. `wpEntryStmts` applies `wpEntryStmt` by induction on
the list, and `opcodeEntries_table` checks with `decide +kernel` that the
array left in the zero array is `opcodeTableVal` (value `i` and `length`
`opcodeLength i` at entry `i`): the `length` metadata transcribed in
`Tokenizer/Table.lean` is now checked against the translated literal. The
module builds in about 20 seconds.

| Variable | Go initialiser | Status |
| --- | --- | --- |
| `opcodeArray`, `opcodeArrayRef` (`isOpcodeTable`) | 256-entry `[256]opcode` literal; `init()` stores `&opcodeArray` | proved (`wpTxscriptOpcodeInit`) |
| `successOpcodes` (`isSuccessTable`) | `[256]bool` literal | proved (`wpTxscriptSuccessInit`) |
| `halfOrder` (txscript), `groupOrder`, `halfOrder` (scriptcrypto) | `[32]byte` literals | proved (`wpTxscriptVarsInit`, `wpScriptcryptoVarsInit`) |
| six `errors.New` errors | `errors.New(...)` | proved, with `wpErrorsNew` |
| `chainhash.TagTapLeaf`, `TagTapBranch`, `TagTapSighash` and the four other tags | `[]byte("...")` | proved (`wpChainhashVarsInit`) |
| `chainhash.precomputedTags` (`precomputedTagsSha256`) | `map[string]Hash{string(Tag): sha256.Sum256(Tag), ...}`, seven entries | proved: each entry is the SHA-256 of its key (`wpChainhashVarsInit`, with `wpSum256`) |
| `binary.LittleEndian`, `wire.littleEndian` | `struct{}` values | allocated by `spendPathInit` |
| `_n`, `_r`, `n_`, `r_` of `x/crypto/ripemd160` (`ripemdTables`) | `[80]uint` literals | proved (`wpRipemdVarsInit`) |
| `_K` of `crypto/internal/fips140/sha256` (`sha256K`) | `[...]uint32` literal of 64 words | proved (`wpSha256VarsInit`) |

No fork change was made: every variable above has a route through the
generator. The RIPEMD-160 tables live in `golang.org/x/crypto`, not in the
fork: the generator copies that module (at the version `txscript/go.mod`
requires) into its work directory, points the translated copy's `go.mod`
at the copy with a `replace` directive after `go mod verify`, and writes
ripemd160's `spendPathVarsInit` there, so the module cache is never
written. `ripemdTables` was a field of `ScriptCryptoContracts`; it now
follows from `ExecHyps.globals` (`SpendPathGlobals.ripemd`), and
`ExecHyps` takes `ScriptCryptoResidual`, the structure without it. `_K`
lives in the toolchain's standard library, which is never written either:
the generator hands Goose an overlay that adds the store function's file to
the package, and runs the toolchain's own `go` with an empty module cache,
since the go command refuses an overlay of a file beneath `GOMODCACHE`,
where `GOTOOLCHAIN` installs the toolchain. `sha256K` and
`precomputedTagsSha256` were fields of `ScriptCryptoSha256` (findings 37
and 39); they now follow from `ExecHyps.globals`
(`SpendPathGlobals.sha256K`, `.precomputedTags`).

Checked claims:

* `wpErrorsNew`, `errorString_ne`: `errors.New` returns a fresh
  `*errorString` holding its message; two with different messages are
  different pointers.
* `wpWireAlloc`, `wpChainhashAlloc`, `wpScriptcryptoAlloc`,
  `wpTxscriptAlloc`, `wpRipemdAlloc`: the generated allocations give
  zero-valued points-tos.
* `wpRipemdVarsInit`: ripemd160's generated store function leaves the four
  RIPEMD-160 tables holding their initialisers' values.
* `wpScriptcryptoVarsInit`, `wpTxscriptVarsInit`, `wpTxscriptSuccessInit`:
  the generated store functions leave the stated values.
* `wpSha256Alloc`, `wpSha256VarsInit` (`HashInit.lean`): the allocation
  leaves `_K` zero, and the generated store leaves it holding `S256.goK`.
* `tagCache_insert`, `wpChainhashVarsInit` (`HashInit.lean`): inserting a
  key with its SHA-256 keeps every entry the SHA-256 of its key; with `_K`
  stored and the SHA-256 hypotheses, chainhash's generated store leaves the
  three BIP341 tags holding their strings and `precomputedTags` holding a
  map each of whose entries is the SHA-256 of its key.
* `wpEntryStmt`, `wpEntryStmts`, `spendPathOpcodeInit_impl`,
  `opcodeEntries_fields`, `opcodeEntries_table`, `wpTxscriptOpcodeInit`
  (`OpcodeInit.lean`): one statement of the opcode table's initialisation,
  the statements of a list of entries, the translated body as those
  statements, the resulting array, and the whole function: from the
  zero-valued variables it leaves the fork's opcode table in `opcodeArray`
  and its address in `opcodeArrayRef`.
* `wpSpendPathInit`: `spendPathInit()` establishes `SpendPathGlobals`.
* `SpendPathGlobals.sig`, `.tap`, `.pure`, `.pure_of`, `.opcodeTable`,
  `.witness`, `.ripemd`, `.sha256K`, `.precomputedTags`: the globals give
  `ownSigGlobals`, `ownTapGlobals`, the
  different tweak-error pointers, the address of wire's `littleEndian`,
  the opcode table and the tables, tags and tweak errors of
  `Setup.ownWitnessGlobals`, the RIPEMD-160 tables (`ripemdTables`), `_K`
  (`sha256K`) and the tag cache (`precomputedTagsSha256`).

Why it matters: the assumptions the Go-source statement takes about package
state and the standard library are few and named, and the ones that follow
from a translated body are proved, so what remains to discharge is a
short list.
