# 8. Trust and limits

This chapter lists what a LeanScript theorem depends on, which hypotheses
each layer takes, and what is not done.

## What the theorems rest on

| Item | Role |
|---|---|
| Lean's kernel and the three standard axioms | `Tests/AxiomAudit.lean` registers every headline theorem of the library with `#assert_axioms`, which fails elaboration if a constant depends on anything beyond `propext`, `Classical.choice`, `Quot.sound` and the checked certificates of `bv_decide` |
| `BtcLean`'s spend rule | the specification. Theorems say a script is accepted by this rule. The rule is written from the BIPs and Bitcoin Core's behaviour and is run against Core's script, transaction and Taproot test vectors (see the top-level README) |
| `BtcLean`'s hash and curve code | SHA-256, secp256k1 and BIP340 verification are executable Lean definitions, not axioms |
| `BtcLean/Script/Ext` | for layer (c) only. A model of BIP 347 (`OP_CAT`), BIP 348 (`OP_CHECKSIGFROMSTACK`), BIP 443 (`OP_CHECKCONTRACTVERIFY`) and part of a draft `OP_TX` BIP. It is a model of proposals, not consensus, and its README lists the documented choices |
| `decide +kernel` | closes bound statements for concrete policies by kernel computation |
| Test code | `Bip340.sign` and `Bip340.tweakSecretKey` are transcribed, not proved. Nothing proved depends on them: the satisfier checks every signature it uses. Test vectors and layertree's dumps are inputs to `#guard`s, not to theorems |

The Go-source proofs of the top-level README are a separate effort. LeanScript
does not depend on them.

## Hypotheses by class

| Class | Where it appears |
|---|---|
| Hash collisions | never assumed. Layer (b) theorems either carry `CommitmentCollision` as a disjunct (`mem_controls_or_collision`, `accepted_cases`) or take `CommitmentBinding` as a hypothesis (`mem_controls_of_verifyScriptPath`, `verifyScript_iff`). Layer (c) theorems carry the instance's `Collision` and the Taproot commitment collision in `SpendCollision`. `ccvSpk_eq_extract` splits the CCV one into SHA-256, `TapTweak` and key-map collisions. The key-map disjunct stands for the elliptic-curve part (a discrete-logarithm relation for NUMS, or a linear relation among hash outputs) |
| Key path unspendability | `NoKeyPathSpend`, stated per spend (`¬ KeyPathAccepts ctx witness q`). A statement over all witnesses would be false, since valid signatures exist for every point |
| Opcode semantics | layer (c) is stated for an opcode table such as `ExtOpcodes.layertree` |
| Signers | completeness takes an oracle that returns verifying 64-byte signatures (`Authorised`) |
| Flags | WITNESS and TAPROOT active; CLTV and CSV active for condition leaves (`Pre`); BIP65 for layertree's `EXIT_1` |
| Bookkeeping | the coins are the transaction's inputs' (`coins.length` equals the input count); the output key casts to true as a stack element |
| Well-formedness | 32-byte keys, lock times below `2 ^ 31` for conditions; for layertree, `WellFormedD`, depth at most 100, sums below `2 ^ 31` |

Signature hash type. The guard of a machine says who signed the leaf's
signature hash under whatever hash type the signature carries. The scripts do
not force a hash type that commits to all outputs. Binding a payout to a
signature is a signer policy, not a theorem. The library's own signer uses
`SIGHASH_DEFAULT`.

## Not yet

Layer (a):

- Witness version 0 (P2WSH) backend proofs. The bytes are generated
  (`Policy.compileWitnessV0`) and `Env.backend` carries the dialect, but there
  are no run lemmas. The 201-opcode limit, the signature operation count and
  `DERSIG`'s abort on non-DER signatures must first enter `Eval` and the
  bounds. Legacy scripts are not a target.
- Fused opcodes such as `OP_CHECKSIGVERIFY` (a peephole pass with its own
  equivalence lemma could recover the byte).
- Thresholds over sub-conditions (only over keys), and Boolean combinators
  that need dissatisfactions (`OP_BOOLAND`, `OP_BOOLOR`).
- Annexes in produced witnesses. The satisfier never adds one. Accepted spends
  with an annex are covered by the output-level theorem.
- A proof that `Bip340.sign` and `tweakSecretKey` produce verifying
  signatures.

The surface syntax (`policy`, `taproot`, `requires`):

- The tree shape of a `taproot` block is balanced, in the order written.
  Weights (`TapTree.huffman`) are not available from the block; write the
  `TapOutput` by hand for a weighted tree.
- A `taproot` leaf is always a compiled policy. Raw leaves and hand-proved
  program leaves are written as `TapOutput` terms.
- `key := musig [...]` is rejected: MuSig2 key aggregation (BIP327) is not
  in the specification. The key line takes a given x-only key or
  `unspendable`.
- Keys and digests are `List UInt8` and lock times `Nat`, so the 32-byte
  and range side conditions stay in theorem statements (`hwf`, or a `none`
  output). Typed keys, digests and time values would remove them.
- The generated spend theorems conclude `Holds` of a branch. Unfolding it to
  the facts about the spend (as `htlc_spend` and `vault_spend` do) is still
  written by hand.
- Each block generates an inductive type, so the module audit's
  one-type-per-module rule allows one block per module of the library
  (test files are not audited).
- Parameters are `(x : T)` or `{x : T}` binders; instance binders and
  default values are rejected.
- `#explain` prints a requirement it does not recognise as `… holds`, and
  `#script` prints an expression it cannot reduce to tokens as `<…>`.
- A `machine` block generates its own label type, so a machine whose
  labels are an existing inductive (layertree's `LayerOp`) is written by
  hand; the block version is then checked against it transition by
  transition (`Tests/LeanScriptMachineSurface.lean`).
- The `machine` guard is the model. A transition marked `script
  external` has a leaf script written separately and tied to the guard by
  `Compiled` proofs for that machine. `script compiled` generates the leaf
  and its proofs (`ScalarSpec.compiled`) for one shape only: one
  transition over a count and an amount, one signature, an optional
  absolute lock time, a constant step, the amount kept. A `compiled`
  block fills only the leaves, the tree and its depth bound; the
  collisions, witness builder and the `refines` and `complete` proofs are
  the author's.
- `#explain` of a `machine` or `compiled` block prints text recorded from
  the source when the block was elaborated, not read off the elaborated
  term as it is for policies.

Layer (b):

- P2WSH as a second output kind (needs the witness v0 run lemmas).
- `CommitmentBinding` and `NoKeyPathSpend` remain hypotheses. They are the
  honest form of "hashes bind" and "this key has no known discrete log".

Layer (c):

- The clause compiler covers one shape (above). Not covered: several
  signatures, relative lock times, comparisons on fields and arguments,
  arguments at all, several transitions, payouts and value reduced by a
  payout (`pays a to k at i`), next states other than a constant step.
  Its witness is the signature and the commitment, like the hand-written
  counter's; the script is one byte longer for a step of 1. The open list
  is tracked in [issue #18](https://github.com/Roasbeef/btclean/issues/18).
- A Merkle-sum tree state combinator (a dense tree of depth `d`, one
  position replaced per transition) packaged from the depth-independent
  lemmas, for such compiled machines.
- Joint transitions. `Compiled.refinement_inputs` gives each protocol input
  its own transition, but no machine transition takes several protocol coins
  as its source.
- The hash events of layertree's `ExitCollisionD` are existence statements
  about colliding messages, not pinned to the spend's items.
- Exit of a leaf inserted by `JOIN_0`, and `JOIN` above height 0 as a
  machine transition.
- `JOINK_2` and `UPDATE` are generated and byte-checked but not proved.
  `EVICT_SUBTREE_1` and `EVICT_SUBTREE_2` are not generated.
- The abstract interpreter in `Abs/` is not yet used for whole leaves
  (chapter 5).
- Not modelled in `BtcLean/Script/Ext`: BIP 441's restored opcodes and
  arbitrary-length numerics, BIP 440's varops budget, `OP_TX` selectors other
  than the two modelled, `OP_TWEAKADD` and the elliptic-curve opcodes,
  `OP_INTERNALKEY`, any cost for `OP_CHECKCONTRACTVERIFY` (a TODO in BIP 443),
  and policy rules such as MINIMALDATA.

## Roadmap

The following are the natural next steps that follow from the lists above.
None is scheduled.

1. Witness v0 run lemmas, then P2WSH outputs.
2. An exit transition for leaves inserted by `JOIN_0`, which needs an exit
   argument that carries the opened leaf.
3. Proofs for `JOINK_2` and `UPDATE`, which need joint-transition semantics.
4. Pinning layertree's hash events to the spend's items.
5. Using the abstract interpreter for whole leaves, which needs a cheaper
   kernel check of the accumulated rewriting.

## Design notes on layer (a)

Differences from the early design sketch on issue #11:

- Primitives are a parameter. The sketch had one closed inductive.
- `orIf` branches may have either shape, and the `.verify` forms of
  primitives are `verify (prim p)`.
- The meaning has two levels (`Eval` and `Holds`). The sketch's single iff
  with `Holds` of the witness's offer is false for choices: a witness may
  contain a valid signature for the branch it did not select.
- Hash locks require a 32-byte preimage, as in Miniscript.

## Design notes on the surface syntax

- The surface elaborates to the core terms, not to a new type, so every
  theorem about `Cond`, `Policy` and `TapOutput` applies unchanged.
  `htlc_eq_core`, `vault_eq_core`, `twoOfThree_eq_core` and
  `treeVaultOut_eq` keep the hand-written forms as theorems.
- Per-definition facts are instances of generic lemmas over a list of
  branch names (`Branches.lean`, `TapBranches.lean`). The command proves
  nothing by tactic beyond a case split showing every branch is listed.
- Alternatives use `|`, as in `inductive`. A requirement is a term, and a
  term never contains a bare `|`, so no other separator was needed.

Back to the [book index](README.md).
