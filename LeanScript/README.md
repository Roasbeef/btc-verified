# LeanScript

A language for Bitcoin spending conditions designed for Lean, whose
compilation to raw Script is proved against this repository's executable
interpreter (`BtcLean.Script`). A condition is written once; the library
compiles it to script bytes, computes its resource use, builds satisfying
witnesses from signatures and secrets, and comes with a theorem that the
real spend rule accepts a witness exactly when the condition means it
should. Properties of a concrete script are then ordinary theorems.

This is layer (a) of a three-layer plan: (a) single-script conditions,
(b) Taproot trees of them, (c) on-chain state machines. Layers (b) and (c)
build on the leaf interface described at the end.

## Using it

`LeanScript` is its own Lake library (`lean_lib LeanScript`, root
`LeanScript.lean`, namespace `LeanScript`) and depends on `BtcLean` for the
interpreter, signature hashes, Taproot and secp256k1. A downstream Lake
project requires this repository and imports the library alone:

```lean
-- lakefile.lean
require btclean from git "https://github.com/Roasbeef/btclean" @ "<commit>"
```

```lean
import LeanScript
open LeanScript

def vault (cold hot : List UInt8) : Policy .bool :=
  .orIf (Policy.pk cold) (.andThen (Policy.older 144) (Policy.pk hot))

#eval (vault cold hot).compile        -- tapscript bytes
#eval (vault cold hot).size           -- 76
```

## The language

`Cond P o` (`Cond.lean`) is a condition over a primitive family `P`,
indexed by what its compiled fragment leaves on the stack (`Out.lean`):
`.verify` leaves nothing and aborts unless the condition holds; `.bool`
leaves `[0x01]` or the empty string. Combinators:

| constructor | bytes | witness (top first) |
|---|---|---|
| `prim p` | the primitive's | the primitive's |
| `andThen a b` (`a : .verify`) | `a b` | `a`'s items, then `b`'s |
| `orIf a b` | `OP_IF a OP_ELSE b OP_ENDIF` | `[0x01]` then `a`'s, or empty then `b`'s |
| `cast a` (`.verify → .bool`) | `a OP_1` | `a`'s |
| `verify a` (`.bool → .verify`) | `a OP_VERIFY` | `a`'s |

The standard primitives (`Std/Prim.lean`), with `Policy o := Cond Prim o`
and the smart constructors in `Policy.lean`:

| primitive | tapscript bytes | shape |
|---|---|---|
| `pk key` | `<key> OP_CHECKSIG` | `.bool` |
| `sha256`/`hash256`/`ripemd160`/`hash160 d` | `OP_SIZE <32> OP_EQUALVERIFY OP_H <d> OP_EQUAL` | `.bool` |
| `after n` | `<n> OP_CHECKLOCKTIMEVERIFY OP_DROP` | `.verify` |
| `older n` | `<n> OP_CHECKSEQUENCEVERIFY OP_DROP` | `.verify` |
| `thresh k keys` | `<k₁> OP_CHECKSIG <k₂> OP_CHECKSIGADD … <k> OP_NUMEQUAL` | `.bool` |

Differences from the design sketch on issue #11, and why:

* Primitives are a parameter. The sketch's single closed inductive becomes
  combinators over any `P : Out → Type` with a `Primitive P` record
  (`Primitive.lean`). The combinator proofs are written once; a new leaf
  (a covenant opcode, say) is one more record and touches nothing else.
* `orIf` branches may be of either shape, and the `.verify` forms of
  primitives are `verify (prim p)` instead of separate `pkv`-style
  constructors, so every primitive needs one run lemma, not two. The price
  is one byte (`OP_CHECKSIG OP_VERIFY` for `OP_CHECKSIGVERIFY`); a peephole
  pass with its own equivalence lemma can recover it later.
* The meaning has two levels. `Cond.Eval env c w v` is positional: exactly
  which witness items (top first) the fragment consumes and the Boolean it
  yields, under the spend's answers (`Env`). `Cond.Holds offer c` is the
  stack-free meaning over an `Offer` (who signed, what is revealed, which
  lock times hold). The interpreter theorem is an exact iff with `Eval`;
  `Holds` follows from `Eval` for the offer of the witness, and the
  satisfier is complete for `Holds`. The sketch's single iff with `Holds`
  of the witness's offer is false for choices: a witness may contain a
  valid signature for the branch it did not select.
* Hash locks require a 32-byte preimage (`OP_SIZE`), as in Miniscript,
  so a satisfaction cannot be malleated.

## What is proved

Checked claims (tapscript):

- `Cond.executeWitnessScript_iff` (`Correctness.lean`), the main theorem:
  for a well-formed `.bool` condition `c` compiled for tapscript,
  `executeWitnessScript flags .tapscript checker weight c.compile w = .ok ()`
  (Core's `ExecuteWitnessScript`: the `OP_SUCCESSx` pre-scan, the initial
  1,000-element and 520-byte limits, the run, the clean-stack and truth
  checks) holds exactly when `c.Eval (Env.tapscript checker) w true`, under
  explicit side conditions: CLTV and CSV active; every signature the
  checker accepts is 50 to 520 bytes; `w.length + c.peak ≤ 1000`; and
  `weightOf w ≤ weight`. Invalid non-empty signatures, which abort in
  tapscript, are excluded by `Eval` itself (`SigAllowed`), and MINIMALIF is
  part of `Eval` (`Env.selects`). Keys must be 32 bytes and lock times below
  `2 ^ 31` (`wellFormed`): a key of another length is an unknown key type
  that any non-empty signature satisfies.
- `Cond.eval_of_accepted`: the accepted direction needs none of the
  resource conditions or signature sizes.
- `Cond.holds_of_accepted`: an accepted witness makes the condition hold for
  the offer it makes.
- `Cond.run_complete`, `Cond.run_sound` (`CondRun.lean`): the Hoare-style
  lemmas behind it, for a fragment on a stack with a frame underneath.
  Proved once by induction from each primitive's `run_complete` and
  `run_sound` (`Std/PkRun.lean`, `HashRun.lean`, `LockRun.lean`,
  `ThreshRun.lean`), the token-run facts in `Run.lean` and the single-step
  interpreter facts added to `BtcLean/Script/Interpreter/Properties.lean`
  (`step_tapscript_exec`, `step_if_exec`, `checkSignature_tapscript`, …).
- `Cond.compile_tokenizes`, `Cond.tokens_direct`: compiled scripts read back
  token by token to the end and contain no `OP_SUCCESSx` or
  `OP_CODESEPARATOR`.
- Satisfier: `Cond.satisfy_sound` (its items make the condition true),
  `Cond.satisfy_complete` (it succeeds whenever the condition holds for the
  material's offer), `Cond.accepted_of_satisfy`, `Cond.accepted_of_holds`.
- Resource bounds by computation: `Cond.size` equals the compiled length
  (`Cond.size_eq_length`); a successful run spends at most 50 validation
  weight per `Cond.sigChecks` (`Cond.run_sound`,
  `Policy.weight_le_of_accepted`); with `w.length + Cond.peak ≤ 1000` the
  run never hits the stack limit (`Cond.run_complete`). For a concrete
  policy these close by `decide +kernel` (`Tests/LeanScript.lean`).
- Taproot leaf (`Leaf.lean`): `Leaf.verifyTaproot_iff` — `verifyTaproot`
  on a witness revealing the compiled leaf with any control block of leaf
  version `0xc0` that proves it against the program accepts exactly when
  the condition evaluates to true under the spend's own checker for that
  leaf. The spend discharges the signature-size and weight side conditions
  itself (`signatureSize_spend`, `weightOf_le_witnessSerializedSize`).
  `Leaf.verifyScriptPath_singleLeaf` builds and proves the single-leaf
  control block.
- Signing (`Sign.lean`): `signedMaterial` asks a signing oracle for the
  leaf's BIP342 signature hash (`leafSighash`: `SIGHASH_DEFAULT`, the
  tapleaf hash, no code separator, no annex) per key; `signed_of_signer`
  turns a verifying oracle signature into a signed key, and
  `accepted_of_signed` gives an accepted complete witness whenever the
  policy holds for the signed material.

Worked examples (`Examples/`), each with a theorem about every spend the
Taproot rule accepts through the leaf:

- `vault_spend`: signed by `cold`, or signed by `hot` in a version ≥ 2
  transaction whose input sequence is a BIP68 block count ≥ `delay`.
- `twoOfThree_spend`: a length-two sublist of the keys all signed.
- `htlc_spend`: a 32-byte SHA-256 preimage revealed and the recipient
  signed, or the lock time reached and the sender signed.

`Tests/LeanScript.lean` runs all three through `verifyScript` with every
consensus flag, on single-leaf Taproot outputs, with real BIP340 signatures
(`Bip340.lean`, a transcription of the BIP340 signer, checked by the
repository's verifier) produced through the signing interface and placed by
the satisfier, plus failing spends for each guard.

## Compile targets

1. **Tapscript**: compiled, proved (everything above).
2. **Witness version 0 (P2WSH)**: compiled (`Policy.compileWitnessV0`:
   33-byte keys, the threshold as `<k₁> OP_CHECKSIG OP_SWAP <k₂>
   OP_CHECKSIG OP_ADD …`), with `Env.backend` carrying the dialect's meaning
   (non-minimal selectors read as Booleans, invalid signatures yielding
   false). No run lemmas yet: the 201-opcode limit, the sigop count and
   DERSIG's abort on non-DER signatures must enter `Eval` and the bounds.
   Legacy is not a target.
3. **Whole spends**: the complete witness of a single-leaf Taproot spend
   (`Leaf.witness`, `Leaf.singleLeafControl`) from oracle-signed material.
   Inserting witnesses into a transaction and the multi-input bookkeeping
   are left to the state-machine layer; the signature hash depends only on
   the transaction body, so signing the unsigned transaction is sound.

## The leaf interface for the tree layer

A leaf is: compiled bytes (`c.compile`), its meaning (`Eval`, `Holds`), its
correctness theorem (`Leaf.verifyTaproot_iff`, parameterised by any
verifying control block), its satisfier and signer (`satisfy`,
`signedMaterial`, `accepted_of_signed`) and its bounds (`size`,
`sigChecks`, `peak`). The tree layer must supply, per leaf, a control block
with `ControlBlock.parse control = some cb`, `cb.leafVersion = 0xc0` and
`verifyScriptPath program control leaf = true`, which is exactly what a
merkle path in a tree gives.

## Extending it

A new primitive supplies a `Primitive` record: tokens per backend,
well-formedness, `eval`, `holds`, a satisfier, `peak` and `sigChecks`, and
the local facts (`tokens_plain`, `eval_holds`, `satisfy_sound`/`_complete`,
`run_complete`/`run_sound`). The run lemmas may use `runTokens` and
`run_encodeTokens` (`Run.lean`) and the step facts in the interpreter's
`Properties` (`step_tapscript_exec`, `step_of_execute`, `step_ok_inv`, …).
The combinators' proofs use only `step_if_exec`/`_inv`, `step_if_skip`,
`step_else`, `step_endif`, `step_one`/`_inv`, `step_verify`/`_inv`,
`step_tapscript_skip` and `step_nextByte`; an extended interpreter must
re-prove that list.

`OP_CHECKCONTRACTVERIFY` (BIP443), which layertree's state machines use, is
not modelled. Adding it needs: (1) an interpreter that executes it — today
`BtcLean`'s tapscript rule treats every `OP_SUCCESSx` byte, `0xbb` among
them, as immediate success in the pre-scan (`OpSuccessScan`), so a
CCV-aware interpreter is a deliberate extension of the consensus rule, not
a change to it; (2) `Offer` and `Env` fields for the spending
transaction's outputs and the input's own output (amounts, scriptPubKeys,
internal key and taptree), filled from the `SpendContext`; (3) a primitive
record whose run lemmas are proved against that interpreter, and the
`Run.lean` facts re-proved for it.

## Not yet

- Witness v0 run lemmas and correctness; legacy scripts.
- `OP_CHECKSIGVERIFY`-style fused opcodes (peephole optimisation).
- Thresholds over sub-conditions (only over keys), and Boolean
  combinators that need dissatisfactions (`OP_BOOLAND`, `OP_BOOLOR`).
- The full `verifyScript`-level iff for a Taproot output (key path or this
  leaf): the leaf theorem is at `verifyTaproot`; the key path and the
  scriptPubKey glue are exercised by the tests, not yet proved.
- A proof that the BIP340 signer produces verifying signatures (it is test
  tooling; nothing proved depends on it).
