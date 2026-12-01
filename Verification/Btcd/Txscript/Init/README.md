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

* **Package initialisation.** The snapshot holds no package initialiser for
  txscript, scriptcrypto, wire or chainhash. Goose's `initialize'`
  declarations of those packages are listed in
  [`TxscriptGoose/Dropped.txt`](../../TxscriptGoose/Dropped.txt), because each
  calls the initialiser of a package with no Lean model here (`bufio`,
  `encoding/base32`, `encoding/json`, `btcec/v2/ecdsa`). The facts the Script
  proofs take about package state (`isOpcodeTable`, `isSuccessTable`,
  `ownSigGlobals`, `ownTapGlobals`, `ownParseGlobals`, `ownWitnessGlobals`,
  and the values of the error variables) are therefore hypotheses with no
  program to prove them against. The theorem takes them through
  `SigDepsResidual.globals`, `TapSigDeps.globals` and
  `Setup.ownWitnessGlobals` ([findings 13](../../findings.md)).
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

## Package initialisation: routes per variable

The variables the spend path reads, how each is initialised in Go, and the
cheapest route to a proof. None is taken yet.

| Variable | Go initialiser | Cheapest route |
| --- | --- | --- |
| `opcodeArray`, `opcodeArrayRef` (`isOpcodeTable`) | a 256-entry composite literal of `opcode{value, name, length}`; `init()` in `tokenizer.go` stores `&opcodeArray` | translate the two stores as an init function and prove the typed points-to of the literal; mechanical but long (256 entries) |
| `successOpcodes` (`isSuccessTable`) | a `[256]bool` literal read only by `script.go` | a fork change to a `switch` function, proved against `isOpSuccess` as the dispatch was; or the store, as above |
| `halfOrder` (txscript), `groupOrder`, `halfOrder` (scriptcrypto) | `[32]byte` literals | the stores, as an init function; small |
| `errECDSAParse`, `errSigHashInputIndex`, `errInvalidTaprootSigHashType`, `errSigHashSingleNoOutput`, `ErrTapTweakOutOfRange`, `ErrTapTweakInfinity` | `errors.New(...)` | the `errors.New` calls (Perennial's translation of `errors`), giving fresh `*errorString` pointers: the non-nil facts, the `errors.New` shape of `errECDSAParse` and the two different tweak-error pointers |
| `chainhash.TagTapLeaf`, `TagTapBranch`, `TagTapSighash` | `[]byte("...")` | the string-to-bytes conversions; small |
| `binary.LittleEndian` | a `struct{}` value | proved from the variable's address being non-null (`littleEndian_global`) |

The obstacle common to the init-function routes is the generator: Goose
emits one `initialize'` per package, which first runs the initialisers of
the package's imports (`bufio`, `encoding/base32`, `encoding/json`,
`btcec/v2/ecdsa`), and the snapshot drops it. A route that keeps the
per-variable stores needs the generator to split those stores out of
`initialize'`, or a fork change that moves them into functions the snapshot
translates.

Why it matters: the assumptions the Go-source statement takes about package
state and the standard library are few and named, and the ones that follow
from a translated body are proved, so what remains to discharge is a
short list.
