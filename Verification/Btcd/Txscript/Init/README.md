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
  `SigDeps.globals`, `TapSigDeps.globals` and `Setup.ownWitnessGlobals`
  ([findings 13](../../findings.md)).
* **The lock-time threshold constant.** `LockTimeThreshold` is an opaque
  value in the snapshot (`TxscriptGoose/Base.lean`), because Goose does not
  translate the untyped constant `5e8`. `ExecHyps.threshold` assumes it is
  `500000000`.
* **Array equality.** `HashEqualsSemantics` says `==` on two `[32]byte` values
  returns whether they are equal (the Go specification's rule for array
  comparison). Perennial's semantics class leaves this step unspecified, so
  the triples that compare hashes take it as a hypothesis
  (`Sighash/NewTxSigHashes.lean`).
* **The signature cache.** `checkSignature` is proved with a `nil` cache
  (`wpCheckSignature_nil`); the cache's method is declared in `sigcache.go`,
  which the snapshot does not translate, so its behaviour is the hypothesis
  `SigCacheMethodContract` ([`../Engine/Sig/Go/`](../Engine/Sig/Go/README.md)).

Not proved here: any of the four items above. They are the standing
hypotheses of
[issue #10](https://github.com/Roasbeef/btc-verified/issues/10).

Why it matters: the assumptions the Go-source statement takes about package
state and the standard library are few and named, and the ones that follow
from a translated body are proved, so what remains to discharge is a
short list.
