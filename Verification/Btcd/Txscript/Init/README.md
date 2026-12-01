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

* **The opcode table.** `isOpcodeTable` (the 256-entry `opcodeArray` and
  `opcodeArrayRef`) stays a hypothesis of the top-level theorem. The
  generator translates its store (`spendPathOpcodeInit`), but stepping the
  translated 256-entry literal exceeds the memory the shared build machine
  allows; see below.
* **That Go runs the package initialisers.** The package state the
  top-level theorem assumes (`ExecHyps.globals`) is exactly the
  postcondition of the proved `spendPathInit` (below). What is trusted is
  that the Go runtime runs each package's initialiser before the spend path
  is called, and that the relevant part of that initialiser is
  `spendPathInit`: Goose's allocation steps, copied by the generator, and the
  variables' own initialiser expressions, copied verbatim into the
  translated functions.
* **`removeSignature` and `calcSignatureHash`.** Their triples are proved
  (`wpRemoveSignatureRO`, `wpCalcSignatureHashRO`), but under a signature
  length bound, a script code that tokenizes with fewer than `2 ^ 31` bytes
  and the opcode table, which the `SigDeps` fields do not carry; the legacy
  `OP_CHECKSIG` and `OP_CHECKMULTISIG` handlers the loop uses consume the
  unconditional fields. `SigDepsResidual` keeps them.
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
* `spendPathVarsInit` (txscript, scriptcrypto), `spendPathSuccessInit` and
  `spendPathOpcodeInit` (txscript): Go functions the generator writes into
  its translated copy of the module (never into the fork) with the
  variables' initialiser expressions copied verbatim from the source, and
  `opcodeArrayRef = &opcodeArray` from `tokenizer.go`'s `init`, which the
  generator checks is exactly that assignment. Goose translates them like
  any other function.

`spendPathInit` (`SpendPath.lean`) is the allocation of `binary.LittleEndian`
(Perennial's `encoding/binary` initialiser, that one step), the four
`spendPathAlloc`s and the three proved store functions. `wpSpendPathInit`:
from nothing, it returns with `SpendPathGlobals`, read-only, which gives
`ownSigGlobals`, `ownTapGlobals`, `isSuccessTable`, the BIP341 tags, the
group and half orders, the six `errors.New` errors with the two tweak
errors at different pointers, and the address of wire's `littleEndian`.

| Variable | Go initialiser | Status |
| --- | --- | --- |
| `opcodeArray`, `opcodeArrayRef` (`isOpcodeTable`) | 256-entry `[256]opcode` literal; `init()` stores `&opcodeArray` | translated (`spendPathOpcodeInit`), not proved: the proof runs out of memory |
| `successOpcodes` (`isSuccessTable`) | `[256]bool` literal | proved (`wpTxscriptSuccessInit`) |
| `halfOrder` (txscript), `groupOrder`, `halfOrder` (scriptcrypto) | `[32]byte` literals | proved (`wpTxscriptVarsInit`, `wpScriptcryptoVarsInit`) |
| six `errors.New` errors | `errors.New(...)` | proved, with `wpErrorsNew` |
| `chainhash.TagTapLeaf`, `TagTapBranch`, `TagTapSighash` | `[]byte("...")` | proved (`wpTxscriptVarsInit`) |
| `binary.LittleEndian`, `wire.littleEndian` | `struct{}` values | allocated by `spendPathInit` |

No fork change was made: every variable above has a route through the
generator, and the opcode table's obstacle is the proof's size, not its
initialiser.

Checked claims:

* `wpErrorsNew`, `errorString_ne`: `errors.New` returns a fresh
  `*errorString` holding its message; two with different messages are
  different pointers.
* `wpWireAlloc`, `wpChainhashAlloc`, `wpScriptcryptoAlloc`,
  `wpTxscriptAlloc`: the generated allocations give zero-valued points-tos.
* `wpScriptcryptoVarsInit`, `wpTxscriptVarsInit`, `wpTxscriptSuccessInit`:
  the generated store functions leave the stated values.
* `wpSpendPathInit`: `spendPathInit()` establishes `SpendPathGlobals`.
* `SpendPathGlobals.sig`, `.tap`, `.pure`, `.pure_of`: the globals give
  `ownSigGlobals`, `ownTapGlobals`, the different tweak-error pointers and
  the address of wire's `littleEndian`.

Why it matters: the assumptions the Go-source statement takes about package
state and the standard library are few and named, and the ones that follow
from a translated body are proved, so what remains to discharge is a
short list.
