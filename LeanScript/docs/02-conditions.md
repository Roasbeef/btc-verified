# 2. Conditions

This chapter covers layer (a): a condition on a single script. A condition
is written once. The library compiles it, gives it a meaning, builds
witnesses for it, signs them, and proves that the compiled script is
accepted by the real spend rule exactly when the meaning holds.

## Start from an example

A hash-time-locked contract, or HTLC (`LeanScript/Examples/Htlc.lean`): the recipient spends with the
preimage of a payment hash, or after a lock time the sender takes the coins
back.

```lean
def htlc (payment recipient sender : List UInt8) (timeout : Nat) : Policy .bool :=
  .orIf (.andThen (.verify (Policy.sha256 payment)) (Policy.pk recipient))
        (.andThen (Policy.after timeout) (Policy.pk sender))
```

Its tapscript is

```
OP_IF OP_SIZE <32> OP_EQUALVERIFY OP_SHA256 <payment> OP_EQUAL OP_VERIFY
<recipient> OP_CHECKSIG OP_ELSE <timeout> OP_CHECKLOCKTIMEVERIFY OP_DROP
<sender> OP_CHECKSIG OP_ENDIF
```

The sections below explain each piece of that term.

## The shape of a condition: `Out`

`Out` (`Out.lean`) says what a compiled fragment leaves on the stack.

| `Out` | Leaves | Use |
|---|---|---|
| `.verify` | nothing; the script aborts unless the condition holds | the left part of a sequence |
| `.bool` | one element, `[0x01]` for true or the empty string for false | a whole tapscript leaf |

Indexing conditions by `Out` makes composition type-safe. Sequencing needs a
`.verify` left part, so no stray Boolean is left under the next fragment. A
leaf must be `.bool`, so it leaves the single element the clean-stack rule
requires.

## Conditions: `Cond`

`Cond P o` (`Cond.lean`) is a tree over a primitive family `P : Out → Type`.

| Constructor | Bytes | Witness items (top first) |
|---|---|---|
| `prim p` | the primitive's | the primitive's |
| `andThen a b` (`a : .verify`) | `a b` | `a`'s items, then `b`'s |
| `orIf a b` | `OP_IF a OP_ELSE b OP_ENDIF` | `[0x01]` then `a`'s, or empty then `b`'s |
| `cast a` (`.verify` to `.bool`) | `a OP_1` | `a`'s |
| `verify a` (`.bool` to `.verify`) | `a OP_VERIFY` | `a`'s |

`orIf` branches may have either shape. The `.verify` form of a primitive is
`verify (prim p)`, so a primitive needs one run lemma, not two. The cost is
one byte: `OP_CHECKSIG OP_VERIFY` instead of `OP_CHECKSIGVERIFY`.

## Primitives and `Policy`

`Policy o` is `Cond Prim o`, a condition over the standard primitives
(`Std/Prim.lean`). The smart constructors are in `Policy.lean`.

| Primitive | Tapscript bytes | Shape |
|---|---|---|
| `pk key` | `<key> OP_CHECKSIG` | `.bool` |
| `sha256`, `hash256`, `ripemd160`, `hash160` `d` | `OP_SIZE <32> OP_EQUALVERIFY OP_H <d> OP_EQUAL` | `.bool` |
| `after n` | `<n> OP_CHECKLOCKTIMEVERIFY OP_DROP` | `.verify` |
| `older n` | `<n> OP_CHECKSEQUENCEVERIFY OP_DROP` | `.verify` |
| `thresh k keys` | `<k₁> OP_CHECKSIG <k₂> OP_CHECKSIGADD … <k> OP_NUMEQUAL` | `.bool` |

Hash locks require a 32-byte preimage (`OP_SIZE`), as in Miniscript, so a
satisfaction cannot be malleated by a longer preimage.

Primitives are a parameter. The combinator proofs are written once over any
`P` that supplies a `Primitive P` record (`Primitive.lean`). A new leaf, such
as a covenant opcode, is one more record and no combinator proof changes. A
record supplies: tokens per backend, a well-formedness test, `eval`, `holds`,
a satisfier, `peak`, `sigChecks`, and the local facts `tokens_plain`,
`eval_holds`, `satisfy_sound`, `satisfy_complete`, `run_complete` and
`run_sound`. The last two are the only facts about the interpreter a
primitive supplies (chapter 5).

`Examples/Multisig.lean` gives `twoOfThree a b c := Policy.thresh 2 [a, b, c]`.

## Two meanings

A condition has two meanings. The split is the main design choice of layer (a).

**`Cond.Eval env c w v`** is positional. It says exactly which witness items
`w` (top first) the fragment consumes and that it yields `v`, under the
spend's answers `env : Env`. `Env` (`Env.lean`) holds four answers: does this
non-empty signature verify for this key, does the transaction satisfy this
absolute lock time, does it satisfy this relative lock time, and which
backend runs (which decides whether a selector must be minimal and whether an
invalid signature aborts). `Env.tapscript` takes them from the interpreter's
`SignatureChecker`. The interpreter theorem is an exact iff with `Eval`.

**`Cond.Holds offer c`** is stack-free. It is stated over an `Offer`
(`Offer.lean`): which keys signed, which byte strings are revealed, which
absolute and relative lock times hold. `Offer.ofWitness env w` computes an offer
from a witness. `Holds` follows from `Eval` for the offer of the witness
(`Cond.eval_holds`).

Why two. A single iff with `Holds` of the witness's offer is false for
choices: a witness may contain a valid signature for the branch it did not
select, so `Holds` can be true while the script's selected branch fails. So
the exact statement uses `Eval`, and `Holds` is what other proofs consume. In
a theorem about a vault, `Holds` is the sentence "signed by `cold`, or signed
by `hot` and the delay holds".

## Compile

`Cond.tokens` produces a token list for a backend. `Cond.compile` encodes it
to bytes. `Policy.compile` is the tapscript backend. `Policy.compileWitnessV0`
produces P2WSH bytes (33-byte keys, the threshold as `<k₁> OP_CHECKSIG
OP_SWAP <k₂> OP_CHECKSIG OP_ADD …`) and `Env` can describe that dialect
(`Env.backend`), but there are no witness v0 run lemmas, so nothing is proved
for it. Legacy is not a target.

`Cond.compile_tokenizes` and `Cond.tokens_direct` prove that compiled bytes
read back token by token to the end and contain no `OP_SUCCESSx` and no
`OP_CODESEPARATOR`. Without that, the pre-scan of BIP342 could end the run
early.

## The main theorem

`Cond.executeWitnessScript_iff` (`Correctness.lean`), specialised as
`Policy.executeWitnessScript_iff`: for a well-formed `.bool` condition `c`
compiled for tapscript,

```
executeWitnessScript flags .tapscript checker weight c.compile w = .ok ()
  ↔ c.Eval (Env.tapscript checker) w true
```

under the hypotheses listed in chapter 1. Notes on each:

- Invalid non-empty signatures abort a tapscript run. `Eval` excludes them
  (`SigAllowed`), so a witness with a bad signature in a branch it does not
  use is not accepted.
- MINIMALIF (BIP342's rule that an `OP_IF` selector is `[0x01]` or empty) is part of `Eval` (`Env.selects`, `Env.selects_tapscript`): only
  `[0x01]` and the empty string select a branch.
- `wellFormed` requires 32-byte keys. A key of another length is an unknown
  key type, and any non-empty signature satisfies it.

The accepted direction needs fewer hypotheses. `Cond.eval_of_accepted` needs
no resource condition or signature size. `Cond.holds_of_accepted` says an
accepted witness makes the condition hold for the offer it makes.

## The satisfier

`Cond.satisfy env material c` returns witness items (top first) that make `c`
true, or `none`. `Material` (`Material.lean`) is what a signer holds: at most
one signature per key and a list of preimages. For `orIf` the satisfier tries
the first branch and falls back to the second.

| Theorem | Statement |
|---|---|
| `Cond.satisfy_sound` | the items it returns make the condition true |
| `Cond.satisfy_complete` | it succeeds whenever the condition holds for the material's offer |
| `Cond.accepted_of_satisfy` | the items are accepted by `executeWitnessScript` |
| `Cond.accepted_of_holds` | if the condition holds for the material's offer, the satisfier returns an accepted witness |

## Signing

`Sign.lean` keeps signing apart from satisfying. A signing oracle is
`Signer := key → msg → Option signature`. For a spend (`SpendContext`: the
transaction, the input index, the spent outputs) and a compiled leaf script,
`leafSighash` is the BIP342 signature hash (`SIGHASH_DEFAULT`, the leaf's
tapleaf hash, no code separator, no annex), and `signedMaterial` calls the
oracle for a signature on it, for each key.

`sigOk_of_signer` shows that a 64-byte signature verifying under the key on
that hash is accepted by the spend's checker. `signed_of_signer` says the
material then counts the key as signed. `accepted_of_signed` is the
composition: when the condition holds for the offer of the signed material,
the satisfier returns stack items whose complete witness `verifyTaproot`
accepts.

The signature hash depends on the transaction only through its body, so
signing the unsigned transaction and then inserting the witness is sound.
Layer (b) uses this.

## Check it on a spend

The test harness in `Tests/LeanScript.lean` runs the HTLC
(and the vault and the two-of-three) through `verifyScript` with every
consensus flag, using real BIP340 signatures from `Bip340.sign`:

```lean
def key (sk : Nat) : List UInt8 := Bip340.publicKey sk

def oracle (sks : List Nat) : Signer := fun k msg =>
  match sks.find? (fun sk => key sk == k) with
  | some sk => Bip340.sign sk msg (List.replicate 32 0)
  | none => none

def secret : List UInt8 := List.replicate 32 0x5a
def theHtlc : Policy .bool := htlc (Sha256.sha256 secret) (key 31) (key 32) 800000

#guard theHtlc.wellFormed
#guard run theHtlc [31] [secret] "feffffff" "00000000" == some true   -- recipient
#guard run theHtlc [31] [] "feffffff" "ff340c00" == none              -- no preimage
#guard run theHtlc [32] [] "feffffff" "00350c00" == some true         -- after timeout
```

`run` builds the single-leaf Taproot output, the spend, the signed material,
the satisfier's stack and the witness, then calls `verifyScript Flags.all`.
Negative vectors check a premature hot spend, a non-minimal selector, a
forged signature and three signatures where exactly two are required.

## The worked theorems

Each example has a theorem about every spend the Taproot rule accepts
through its leaf:

| Theorem | Statement |
|---|---|
| `vault_spend` | signed by `cold`, or signed by `hot` in a version at least 2 transaction whose input sequence is a BIP68 block count at least `delay` |
| `twoOfThree_spend` | a length-two sublist of the keys all signed |
| `htlc_spend` | a 32-byte SHA-256 preimage of `payment` revealed and the recipient signed, or the lock time `timeout` reached and the sender signed |

`vault_spend` assumes 32-byte keys, `delay < 2 ^ 16`, CLTV and CSV active, a
control block that parses with leaf version `0xc0`, and a control block that
proves the leaf against the program. Chapter 3 removes the last assumption
by building the control block.

Next: [3. Taproot outputs](03-taproot.md).
