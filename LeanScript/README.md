# LeanScript

A language for Bitcoin spending conditions designed for Lean, whose
compilation to raw Script is proved against this repository's executable
interpreter (`BtcLean.Script`). A condition is written once; the library
compiles it to script bytes, computes its resource use, builds satisfying
witnesses from signatures and secrets, and comes with a theorem that the
real spend rule accepts a witness exactly when the condition means it
should. Properties of a concrete script are then ordinary theorems.

It is built in three layers: (a) single-script conditions, (b) whole
Taproot outputs as trees of leaves, with their satisfier and a transaction
assembler, (c) on-chain state machines over the extended rule set of
`BtcLean/Script/Ext` (a model of proposed opcodes, not consensus). Layers
(a) and (b) are complete; layer (c) is described in "Layer (c)" below,
with what it does not yet cover.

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
3. **Whole outputs and transactions**: layer (b) below.

## Layer (b): Taproot outputs

### The pieces

* **Leaf execution rule** (`TaprootRule.lean`). `verifyTaprootWith exec` is
  BIP341's Taproot rule with the execution of a revealed leaf as a
  parameter `exec : LeafExec`; the key path, annex removal, control-block
  parsing and the commitment check do not depend on it. `stockExec` (run a
  `0xc0` leaf with `ExecuteWitnessScript`, accept other leaf versions) gives
  the repository's rule: `verifyTaproot_eq_verifyTaprootWith` is `rfl`. An
  interpreter with extra opcodes is another `exec`, and every theorem below
  is stated for any `exec`.
* **Leaf interface** (`LeafSpec.lean`). A `LeafSpec exec` is: the leaf
  version and script; an acceptance predicate `Accepts flags ctx annex
  weight stack`; `sound` (an accepting `exec` run satisfies it, under the
  flag precondition `Pre`) and `complete` (it makes `exec` accept, under
  `Pre` and a resource side condition `Side`); a stack-free meaning
  `Holds` implied by `Accepts`; and an optional satisfier with
  `satisfy_sound` and `satisfy_complete`. Instances (`CondLeaf.lean`):
  `LeafSpec.cond L c hwf` / `LeafSpec.policy c hwf` (a compiled layer-(a)
  condition: `Accepts` is `Cond.Eval`, `Holds` is `Cond.Holds`, `Pre` is
  CLTV and CSV, `Side` is room for the peak and weight for the items, the
  satisfier signs through the oracle), `LeafSpec.cond?`/`policy?` (the same
  with well-formedness checked by computation), and `LeafSpec.raw v s hv`
  (foreign bytes, meaning "the stock run accepts"). A hand-proved program
  leaf is built directly.
* **Trees** (`TapTree.lean`, `Huffman.lean`). `TapTree α` is any binary
  tree; `root`, `paths` (each leaf with its sibling hashes) and `hashInputs`
  (every tagged-hash input of the root computation) take the leaf's
  committed version and script. `TapTree.huffman` builds a weight-ordered
  shape; nothing proved depends on the shape.
* **Output descriptions** (`TapOutput.lean`). `TapOutput exec` is an
  internal key and an optional tree. `compile` gives the parity and output
  key (`tweakPubKey`, the same executable tweak the spend rule checks
  against), when the key is 32 bytes, the tree at most 128 deep, the tweak
  succeeds and the key is a true stack element; `scriptPubKey q` is
  `OP_1 <q>`; `controls odd` lists every leaf with its control block.
  `numsKey` is BIP341's nothing-up-my-sleeve point, `numsTweakedKey data` is
  `x(H + int(data)⋅G)`, and `unspendable data tree` builds an output whose
  internal key depends on protocol state while its tree, and so its merkle
  root, does not (`merkleRoot_unspendable`).
* **Satisfier** (`OutputSatisfy.lean`). `TapOutput.satisfy d ctx signer
  secrets` lists the key path (the oracle's signature on the key-path
  signature hash under the output key, kept only when the spend's checker
  accepts it; the oracle must hold the tweaked secret, which
  `Bip340.tweakSecretKey` computes) and every leaf its satisfier completes,
  and returns the cheapest complete witness by serialized size. It never
  adds an annex.
* **Transactions** (`InputPlan.lean`, `Assemble.lean`). An `InputPlan` is an
  outpoint, a sequence, the spent output and a witness producer
  (`SpendContext → Option witness`); `InputPlan.ofOutput` makes one from a
  compiled output and the satisfier, and any other input (fees, anchors,
  foreign protocols) brings its own producer. `assemble version lockTime
  plans outputs` builds the unsigned transaction (empty scriptSigs, the
  outputs in the caller's order, so a protocol output from
  `TapOutput.txOut` sits at whatever index the caller chooses), runs each
  producer on it, and returns the signed SegWit `Tx`, serialisable with the
  repository's codec (`encodeTx`).

### What is proved

Checked claims (all registered in `Tests/AxiomAudit.lean`):

- `verifyTaprootWith_eq_ok_iff`: the parameterised rule accepts exactly on
  the key path (`KeyPathAccepts`: after annex removal, one signature that
  `checkSchnorrSignature` accepts under the output key with the witness's
  annex and no extension — so over the key-path signature hash, which
  commits to the annex) or when the stack items, script and control block
  pass parsing and `verifyScriptPath` and `exec` accepts.
- `TapOutput.verifyScriptPath_of_mem_controls`, `parse_of_mem_controls`:
  for every tree shape, every leaf's generated control block parses to the
  leaf version, parity, internal key and the leaf's path, and proves the
  leaf script against the output key.
- **Completeness of the description, by collision extraction**
  (`TapOutput.mem_controls_or_collision`, from
  `TapTree.exists_mem_paths_or_collision`): a control block that proves a
  script against the compiled output key is the generated control block of
  a leaf committed as that script, or it exhibits a `CommitmentCollision`:
  a different (internal key, merkle root) pair tweaking to the same output
  key (`Collision tweakedKeyOf` at the two named pairs), or a tagged-hash
  collision between an input the control block's merkle walk hashes
  (`TapTree.pathInputs`) and an input the tree hashes (`hashInputs`). The
  hypothesis form `mem_controls_of_verifyScriptPath` takes
  **`TapOutput.CommitmentBinding d`**: no other pair tweaks to the output
  key, and no tagged-hash input of the tree has a second preimage. This is
  the only cryptographic hypothesis of layer (b); it is never an axiom, and
  is stated only about the output's own hash inputs, following
  `BtcLean/Crypto/README.md`.
- `TapOutput.accepted_cases`: with no hypothesis beyond the leaves' flag
  preconditions, an accepted spend is a key-path spend, a script-path spend
  of a leaf of the tree (`ScriptPathAccepts`: stack items, the leaf's script
  and its generated control block, and the leaf `Accepts` the items under
  the witness's annex and serialized size plus 50 as weight), or reveals a
  script and control block exhibiting a `CommitmentCollision`.
- **The output-level theorem**, `TapOutput.verifyTaprootWith_iff` for any
  `exec` and `TapOutput.verifyScript_iff` for the stock rule:
  `verifyScript flags ctx [] (scriptPubKey q) witness = .ok ()` iff
  `KeyPathAccepts ctx witness q ∨ ScriptPathAccepts d odd flags ctx witness`,
  given `d.compile = some (odd, q)`, `CommitmentBinding`, WITNESS and
  TAPROOT, every leaf's `Pre` (CLTV and CSV for condition leaves), and every
  leaf's `Side` for the stack items a witness of that leaf would carry (for
  condition leaves: those items plus the leaf's peak fit in 1,000
  elements). This closes what layer (a) left open: the leaf theorem
  stopped at `verifyTaproot`.
- `TapOutput.holds_of_verifyScript`: an accepted spend is a key-path spend
  or makes some leaf's stack-free meaning `Holds`; for condition leaves
  that is `Cond.Holds`, the layer-(a) meaning. `scriptPath_of_verifyScript`:
  when the key path is unspendable (a hypothesis: the witness is not a
  `KeyPathAccepts` spend, as for a nothing-up-my-sleeve internal key), an
  accepted spend is a script-path spend of a leaf.
- Satisfier: `TapOutput.satisfy_sound` (every returned witness is accepted by
  `verifyTaprootWith exec`, given the leaves' `Pre`; no other condition:
  the satisfier checks key-path signatures and leaf room itself),
  `verifyScript_of_satisfy` (the same through `verifyScript`),
  `satisfy_complete` (a witness is returned when the oracle's key-path
  signature is accepted or some leaf is `Satisfiable` — for a condition
  leaf, when the condition holds for the oracle-signed material and the
  satisfier's items leave room for its peak), `satisfy_cheapest`.
- Transactions: `Sighash.Taproot.taproot_eq_of_body_eq`,
  `SpendContext.signatureChecker_eq_of_body_eq` and
  `verifyScript_eq_of_body_eq` (in `BtcLean`): signature hashes and the
  whole spend verdict depend on the transaction only through its body, for
  every hash type, so signing the unsigned transaction is sound.
  `body_assemble`, `inputWitness_assemble`, and **`scriptCheck_assemble`**:
  every input of an assembled transaction passes the consensus judgment
  `scriptCheck flags` against coins whose outputs are the plans' spent
  outputs, when every plan is `Sound` (its producer only returns witnesses
  `verifyScript` accepts); `InputPlan.sound_ofOutput`: plans built from
  compiled outputs are sound under WITNESS, TAPROOT and the leaves' `Pre`.
- `TapTree.leaves_huffman`, `huffman_isSome`: the Huffman builder keeps
  exactly the given leaves.

Worked example (`Examples/TreeVault.lean`): the vault as a Taproot output,
internal key `cold`, a hot leaf (`hot` after `delay` blocks) and a recovery
leaf. `treeVault_spend`: under `CommitmentBinding`, every spend
`verifyScript` accepts is a key-path spend under the output key (cold
tweaked by the tree), or signed by `hot` in a version ≥ 2 transaction whose
input sequence is a BIP68 block count ≥ `delay`, or signed by `recovery`.
`Tests/LeanScript.lean` spends it each way in assembled transactions with
real BIP340 signatures through `verifyScript Flags.all`, round-trips the
transaction through the codec, and checks that the untweaked cold key, the
recovery script with the hot leaf's control block, and a leaf not in the
tree all fail, and that holding both the key path and a leaf key the
satisfier picks the cheaper key path.

### The interface layer (c) consumes

An output is a `TapOutput exec` with `d.compile = some (odd, q)`; its
on-chain form is `TapOutput.scriptPubKey q` (or `d.txOut amount`). Its
per-path meanings are `KeyPathAccepts` and each leaf's `Accepts`/`Holds`.
Protocol reasoning uses `holds_of_verifyScript` (or `accepted_cases` with
collisions kept, or `scriptPath_of_verifyScript` for unspendable key paths),
under `CommitmentBinding`; producing spends uses `InputPlan.ofOutput` (or a
custom producer) and `assemble`, with `scriptCheck_assemble` for the whole
transaction. Program leaves for an extended interpreter supply a
`LeafSpec exec` for that interpreter's `exec`, and the tree theorems apply
once the extended rule is shown equal to `verifyTaprootWith exec`.

## The leaf interface (layer a)

A leaf is: compiled bytes (`c.compile`), its meaning (`Eval`, `Holds`), its
correctness theorem (`Leaf.verifyTaproot_iff`, parameterised by any
verifying control block), its satisfier and signer (`satisfy`,
`signedMaterial`, `accepted_of_signed`) and its bounds (`size`,
`sigChecks`, `peak`). Layer (b) packages exactly this as
`LeafSpec.cond`, and supplies the control blocks
(`TapOutput.parse_of_mem_controls`, `verifyScriptPath_of_mem_controls`).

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

`OP_CHECKCONTRACTVERIFY` (BIP 443) and the other proposed opcodes are
modelled by the separate rule set of `BtcLean/Script/Ext`; layer (c) below
builds on it.

## Layer (c): on-chain state machines

**The opcodes involved are proposals, not consensus.** Under Bitcoin's
tapscript rule (and `BtcLean`'s) every leaf below is accepted whatever its
witness, because its proposed opcodes are `OP_SUCCESSx` bytes. Every
theorem here is about the extended rule set (`xTxCheck`, under an opcode
table such as `ExtOpcodes.layertree`) and says so in its statement.

### The pieces

* **The tree layer under the extended rule** (`TaprootRun.lean`,
  `XLeafSpec.lean`, `XOutput.lean`). `verifyTaprootRun lift run` is BIP341's
  rule with a leaf run that sees the parsed control block and returns a
  result; the stock `verifyTaprootWith exec` and the extended
  `xVerifyTaproot ops` are both instances, by `rfl`
  (`verifyTaprootWith_eq_verifyTaprootRun`,
  `xVerifyTaproot_eq_verifyTaprootRun`). An `XLeafSpec ops` is a tapscript
  leaf of the extended rule whose acceptance predicate relates the spend,
  the input's internal key and Merkle root, the stack items and the log of
  `OP_CHECKCONTRACTVERIFY` checks (`sound`, `complete`). An `XOutput ops`
  commits exactly as the stock output with the same bytes (`toStock`, via
  `TapTree.map`), so layer (b)'s commitment theorems apply unchanged.
* **Machines** (`Machine/Machine.lean`). A `Machine` is states, labels,
  per-label argument types, guards over the spend's `Offer` (signatures,
  lock times), next states (`none` = terminal: output 0 is then
  unconstrained), required outputs by index, a value and a commitment (the
  CCV data). A coin `Encodes` a state under a Merkle root `m` when its
  scriptPubKey is `ccvSpk (commit s) m` and its value the state's;
  `Realises` says a transaction's outputs carry a transition; `Step`,
  `Reachable`, `reachable_inv`.
* **Compilations** (`Machine/Compiled.lean`). A `Compiled ops M` gives a
  program leaf per label, a script tree over labels (its root is the same in
  every state), an instance-specific `Collision` predicate, a witness
  builder with its `Authorised` condition and the transition's log, and two
  obligations per leaf: `refines` (an accepted leaf run on a coin encoding
  `s` is a guarded transition realised by the outputs, or the named
  collision) and `complete` (a realised, authorised transition has stack
  items the leaf accepts). `SpendStep` and `Chain` describe lineages.
* **Program-leaf proofs** (`XRun.lean`, `XSteps.lean`, `Abs/`). Token runs
  of the extended interpreter, reading a leaf's acceptance off a token run
  (`xExecuteWitnessScript_eq_ok_iff`), and per-opcode step equations usable
  in both directions (`xstep_shuffle`, `xstep_pickOrRoll`,
  `xstep_ccv_nums_eq_ok`, `xstep_txOutput`, …). `Abs/` adds an abstract
  interpreter over small records, proved exact for every opcode a
  layertree-style leaf uses (`astep_spec`, `arun_spec`,
  `xExecuteWitnessScript_eq_ok_iff_arun`); its rewriting evaluation is fast,
  but the kernel proofs it builds grow quickly with the number of
  data-dependent steps, so it is not yet used for whole leaves.
* **Macro proofs over a general state** (`XMacro.lean`,
  `Machine/Layertree/`). A macro's lemma talks about an arbitrary state
  described only by hypotheses (its stack, that it executes and has not
  halted) and returns `xmk s stack alt conds k`: the state with a new stack,
  altstack and open conditionals and the position advanced. Each macro has
  a soundness lemma (a successful run through it implies its checks, and
  extends the known stack prefix where it reads deeper) and a completeness
  lemma (its checks make the run equal to the run of the rest from the
  post-state). Proof terms stay the size of one macro; the depth-2
  `EXIT_1` leaf (474 tokens) is about a minute of elaboration in all.

### What is proved

Checked claims (registered in `Tests/AxiomAudit.lean`):

- **The output-level theorem for extended outputs**
  (`XOutput.accepted_cases`, `xScriptCheck_cases`): a spend accepted with a
  log is a key-path spend with the empty log, a script-path spend of a leaf
  of the tree accepted with that log under the output's internal key and
  Merkle root, or a commitment collision of the Taproot tree. Converse:
  `accepted_of_scriptPath`. `xVerifyScript_p2tr`: an accepted spend of
  `OP_1 <q>` has an empty scriptSig and a key that is true as a number.
- **Refinement** (`Compiled.refinement`): if input `i` spends a coin that
  `Encodes` state `s`, the transaction passes `xTxCheck flags ops`, WITNESS
  and TAPROOT are active, every leaf's `Pre` holds, the coins are the
  inputs' (`coins.length` = input count), and the witness is not a key-path
  spend (`NoKeyPathSpend`), then the witness reveals some label's leaf with
  stack items for which some argument makes the guard true for their offer
  and the outputs realise the transition — or `SpendCollision`: the
  instance's named collision for that leaf and those items, or a commitment
  collision of the state's output.
- **Completeness** (`Compiled.completeness`): for every label in the tree,
  state encoded by the spent coin and argument, if the outputs realise the
  transition and `Authorised` holds, the builder's stack items with the
  leaf script and its control block are accepted by `xVerifyScript` on the
  coin with the transition's log (given an output key that is true as a
  number).
- **Children and several inputs** (`Machine.children`,
  `Compiled.lineageAt`, `Compiled.refinement_inputs`): a transition may
  create child coins of the machine at given outputs (`Realises` requires
  each to be encoded there, and `Step` includes them); `lineageAt` follows
  any chosen output along a chain (an escape is then a step whose chosen
  output is no protocol coin of the transition); `refinement_inputs` is the
  refinement for every protocol input of one transaction at once.
- **Lineage** (`Compiled.lineage`, `lineage_inv`): along any `Chain` of
  accepted spends from a coin encoding `s₀`, the last coin encodes a state
  reachable from `s₀`, or some step of the chain made a terminal transition
  from a reachable state or exhibits a `SpendCollision` for a reachable
  state its spent coin encodes; so an invariant of the abstract machine
  holds of every protocol coin, with those two escapes.
- **The counter, end to end** (`Machine/Examples/`): a key-authorised
  counter whose coin commits to `n + 1`. `counter_sound` and
  `counter_complete` prove its leaf (input check, default-mode output check
  of the next commitment, `OP_TX` amount equality) against the extended
  interpreter; `counter` discharges the obligations, with the collision of
  `d ↦ ccvSpk d m` at the witness's data and the state's commitment;
  `counter_lineage`: every coin of an accepted chain has a count at least
  the start's and the start's amount, unless a step exhibits that collision.
  `Tests/LeanScriptMachine.lean` assembles two successive spends with real
  BIP340 signatures and checks them with `xTxCheck`.
- **layertree, CCV0 tier, dense, depth 2, taptree `{EXIT_1}`**
  (`Machine/Layertree/`): the script generator transcribes layertree's Go
  builders and equals `script.CCV0ExitScript(depth, 1, false)` byte for
  byte at depths 2 and 4 (`exit1Script_depth2`, `exit1Script_depth4`; the
  latter is `spec/golden.json`'s vector); the abstract model has
  layertree's leaves, Merkle-sum nodes and `EXIT_1` (owner, or evictor
  after `evict_after`; exact payout to `P2TR(exit_key)` at output 1;
  terminal when the tree empties) with `exit_conservation`. Tests check the
  model's empty subtrees against the script constants and the dumped
  depth-4 spends' verdicts with the generator's bytes.
- **layertree's depth-2 `EXIT_1` leaf against the extended interpreter**
  (`Machine/Layertree/ExitLeaf.lean`): `exit_sound` (an accepting run under
  `ExtOpcodes.layertree` satisfies `ExitAccepts` with the log it returns)
  and `exit_complete` (`ExitAccepts`, with 32-byte sibling hashes, makes the
  run return the log), composed from the macros' lemmas: `exitAuth_sound`,
  `exitAuth_complete_evict`, `exitAuth_complete_owner` (`midExitAuth`),
  `pay_sound`, `pay_complete` (`ccv0Pay 1`), `leafJoin_sound`,
  `leafJoin_complete`, `level_sound`, `level_complete` (`midLevel`, dense),
  `checkOld_sound`, `checkOld_complete`, `final_sound`,
  `final_complete_empty`, `final_complete_output` (`ccv0FinalMode`), and
  `padz_*`, `nonneg_*`, `le64_*`, `enc64_*`, `condSwap_*`. `ExitAccepts`
  names the 37 stack items and states the authorisation, output 1's key and
  exact amount, the leaf record's fields, both levels' encodings, the old
  root (`exitOldRoot`) against the input's `ccvSpk` and the old sum against
  its amount, and the new root (`exitNewRoot`): `E_2` (terminal) or output
  0's `ccvSpk` with the new sum; and the log.
- **layertree's depth-2 `EXIT_1`, compiled** (`Machine/Layertree/Path.lean`,
  `Bridge.lean`, `ExitCompiled.lean`): `exitCompiled` discharges both
  `Compiled` obligations for `exitMachine`, whose states are well-formed
  trees (`WellFormed2`: 32-byte keys, and `evict_after` none of `2^7`,
  `2^15`, `2^23`, `2^31`). `exit_refines`: an accepted spend (BIP65 active)
  of a coin encoding tree `t` removes the leaf at the position the
  witness's directions name, guarded by the owner's signature or the
  evictor's signature and `evict_after`, pays the leaf's exact amount to
  `P2TR(exit_key)` at output 1, and unless the emptied tree is empty
  carries it (root hash and total) at output 0 — or `ExitCollision`: a
  collision of `d ↦ ccvSpk d m` at the witness's old root and `t`'s,
  `NodeCollision`, `LeafCollision` (two messages under the node or leaf
  tag with the same SHA-256), or `EmptyLeafHash` (a leaf record hashing to
  the empty leaf's 32 zero bytes). `exit_complete_machine`: a realised
  transition with `ExitAuthorised` (the tree's total and `evict_after`
  below `2^31`, a verifying 64-byte signature by the authorising key on the
  leaf's signature hash, and for eviction the lock time met) has a witness
  the leaf accepts with `exitLog`. `exit_refinement` instantiates
  `Compiled.refinement`; `exit_lineage` is the chain-level corollary: along
  any chain of accepted spends from a coin encoding `t₀`, the last coin's
  value is the total of a reachable tree whose total is at most `t₀`'s, or
  a step made a terminal exit or exhibits one of the named events. The
  bridge lemmas: the script's encodings are the model's for sums below
  `2^31` (`pad4_encode_le64`, `enc9_encode`), a level is a parent
  (`levelHash_up`), equal folds give equal siblings or a node collision
  (`path_match`, `up_hash_inj`), a record determines a well-formed leaf
  (`joinRecord_eq_serialize`), and a passing lock-time check meets
  `evict_after` (`lockTime_of_cltv`). `Tests/LeanScriptMachine.lean` runs
  depth-2 spends built and signed by layertree's Go builder
  (`Tests/ExtInterpreter/VectorsDepth2.lean`: owner, eviction, terminal,
  two mutated stacks, and an eviction whose lock-time item is the negative
  zero `[0x80]`) against `exitScript2` and checks the verdicts and logs.
- **`EXIT_1` at any depth** (`Levels.lean`, `ExitLeafD.lean`, `TreeD.lean`,
  `BridgeD.lean`, `ExitCompiledD.lean`). `levels_sound` and
  `levels_complete` compose `midLevel` over `levels d` by induction; a
  path's witness is a list of `(sibling hash, direction, sibling sum)`
  (`levelsWitness`) and the accumulators are folded by `levelsAcc`.
  `exit_soundD` and `exit_completeD` (`d ≤ 100`, 32-byte sibling hashes)
  prove `exitScriptD d` (the generated script with `E_d` from the model)
  against `ExitAcceptsD d`. The model is a function from positions to
  `Slot`s (`Slot.lean`: empty, a leaf, or an opaque node known by hash and
  sum; `nodeAt`, `rootD`, `exitMachineD d` over `WellFormedD d` trees);
  the root is a position's path fold (`rootD_path`, `rootD_set_path`,
  `rootD_remove_path`), and equal folds give equal siblings or a node
  collision (`path_matchD`). An exit is guarded at a position holding a
  leaf, and it is terminal exactly when the emptied tree's root hash is the
  empty tree's, the script's own test (`nextTree`; `nodeAt_hash_eq_empty`
  relates that to emptiness). `exitCompiledD d hd` discharges the
  `Compiled` obligations (`exit_refinesD`, `exit_complete_machineD`, both
  under any Merkle root) with the named events of `ExitCollisionD`: the
  depth-2 ones and `OpaqueLeafHash`, a witness opening an opaque position
  as a leaf (not a collision: it is how a leaf joined by `JOIN_0` exits,
  which the model does not grant); `exit_refinementD` and `exit_lineageD`
  instantiate them. At depth 2 the script is `exitScript2`
  (`exitScriptD_two`); the tests check that `exitScriptD 4` is the dumped
  depth-4 script and gives the dumped spends their verdicts.
- **layertree's `JOIN` leaf (dense, one join)** (`JoinScript.lean`,
  `JoinLeaf.lean`). `joinScript d h key` transcribes
  `CCV0JoinScript(d, h, key, false, 1)`: a signature by the pushed
  operator key, `midJoinBlock` (the new subtree's sum a minimal
  non-negative number, its hash 32 bytes, the old start node the empty
  subtree `E_h`), the levels from `h` to `d`, and `EXIT_1`'s input check
  and final step. `join0Script_depth2` and `join0Script_depth4` check
  `JOIN_0` (`h = 0`) byte for byte against layertree's assembled scripts.
  `join_soundD` and `join_completeD` (`d ≤ 100`, a 32-byte key, 32-byte
  sibling hashes) prove `joinScriptD d h key` against `JoinAcceptsD`: the
  signature passes for the key, the old root folded from `E_h` is the
  input's with the input's amount as its sum, and the new root folded from
  the new subtree `(nh, m)` is the empty tree's or output 0's with the new
  sum; `joinLeafD` packages the leaf.
- **The tree coin with `EXIT_1` and `JOIN_0`** (`JoinCompiled.lean`,
  `LayerOp.lean`, `LayertreeD.lean`). A join (`JoinGuard`, `joinNext`)
  replaces a position whose node hash is the empty leaf's by the opaque
  node `(nh, m)` the witness gives, guarded by the operator key's
  signature; `join_conservationD`: joining at an empty position adds the
  node's sum to the total. `join_refinesD` (a 32-byte key): an accepted
  `JOIN_0` spend under any Merkle root is that join with output 0 encoding
  the joined tree, or a collision of the CCV tweak map or a node collision
  (`JoinCollisionD`). `join_complete_machineD`: a join into an empty
  position with a 32-byte node hash, the joined total below `2^31` and a
  verifying 64-byte operator signature (`JoinAuthorisedD`) has a witness
  the leaf accepts with `joinLogD`. `layertreeCompiledD d hd key hk`
  compiles `layertreeMachineD d key` (labels `LayerOp.exit`,
  `LayerOp.join`) to the taptree `{EXIT_1, JOIN_0}`;
  `layertree_refinementD` and `layertree_lineageD` (BIP65 active): along
  any chain of joins and exits from a coin encoding a well-formed tree, the
  last coin encodes a reachable tree and its value is that tree's total,
  or a step was terminal or exhibits a named event.
  `Tests/LeanScriptMachine.lean` runs `JOIN_0` spends built and signed by
  layertree's builder at depths 2 and 4
  (`Tests/ExtInterpreter/VectorsJoin.lean`: joins into a populated and the
  empty tree, and mutated sum, hash and direction) against
  `joinScriptD d 0 key` and checks the verdicts and logs.
- **The rest of the reference taptree, generated** (`RefScripts.lean`).
  layertree's reference option set compiles `EXIT_1`, `JOIN_0`, `JOINK_2`,
  `UPDATE`, `EVICT_SUBTREE_1` and `EVICT_SUBTREE_2`. `joinKTokens`
  (`CCV0JoinScript(d, 0, key, false, k)`: `k` joins in one spend, each
  later one's old root checked against the previous new root by
  `checkPrev`) and `updateTokens` (`CCV0UpdateScript(d, key, false)`: a
  leaf rewrite signed by the operator and the leaf's owner, ending in
  `finalSel`) are transcribed; the tests check their bytes against
  layertree's at depths 2 and 4. Neither is proved yet.

### Hypotheses, by class

- **Hash / collision**: never assumed; every theorem keeps a named
  collision disjunct pinned to the spend's own inputs (`CommitmentCollision`
  of the Taproot tree; the instance's `Collision`, e.g. of the CCV data
  tweak, which `Ext.Collision.ccvSpk_eq_extract` splits into SHA-256,
  `TapTweak` and key-map collisions).
- **Discrete logarithm of NUMS**: `NoKeyPathSpend`, stated per spend. A
  statement over all witnesses would be false (valid signatures exist for
  every point) and would make theorems vacuous.
- **Opcode semantics**: the extended rule set at an opcode table.
- **Signers**: completeness takes an oracle that returns verifying 64-byte
  signatures (`Authorised`). Refinement's guard says who signed the leaf's
  signature hash, under whatever hash type the signature carries; scripts do
  not enforce a hash type that commits to all outputs, so binding a payout
  to a signature is a signer policy, not a theorem.
- **Bookkeeping**: the coins are the transaction's inputs'; WITNESS and
  TAPROOT are active; the output key reads as a true number.

### Not yet (layer c)

- Exits of opaque positions: a leaf joined by `JOIN_0` is an opaque node in
  the model, and its exit is the event `OpaqueLeafHash` rather than a
  transition; granting it needs an exit argument carrying the opened leaf.
- `JOIN` at heights above 0 as a machine transition (the leaf is proved for
  any height).
- Joint semantics for transitions that consume several protocol coins at
  once (`JOINK`-style): `Compiled.refinement_inputs` gives each protocol
  input its own transition, but no machine transition yet takes several
  states as its source.
- `ExitCollision`'s hash events are stated as existence of colliding
  messages under the node or leaf tag, not pinned to the spend's items.

## Not yet

- Witness v0 run lemmas and correctness; legacy scripts.
- `OP_CHECKSIGVERIFY`-style fused opcodes (peephole optimisation).
- Thresholds over sub-conditions (only over keys), and Boolean
  combinators that need dissatisfactions (`OP_BOOLAND`, `OP_BOOLOR`).
- P2WSH outputs as a second output kind (needs the witness v0 run lemmas).
- Annexes in produced witnesses: the satisfier never adds one (accepted
  spends with an annex are covered by the output-level theorem).
- A proof that the BIP340 signer and `tweakSecretKey` produce verifying
  signatures (test tooling; nothing proved depends on them, since the
  satisfier checks every signature it uses).
