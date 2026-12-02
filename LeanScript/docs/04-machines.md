# 4. State machines

Layer (c) describes a protocol as a state machine, compiles it to a tree of
program leaves, and proves that the chain of accepted spends of a coin is a
run of the machine.

**The opcodes involved are proposals, not consensus.** Under Bitcoin's
tapscript rule (and `BtcLean`'s) every leaf in this layer is accepted
whatever its witness, because its proposed opcodes are `OP_SUCCESSx` bytes.
Every theorem here is about the extended rule set in `BtcLean/Script/Ext`
(`xTxCheck`, under an opcode table such as `ExtOpcodes.layertree`) and says
so in its statement.

## Policies and machines are proved differently

A `policy` or `taproot` block needs no proof from you: its script comes
from a compiler that is proved once for every condition. A `machine` block
describes the protocol (the model), and every transition says where its
script comes from. There are two routes.

- `script external` works for any machine and is the route the library's
  machine theorems use: the counter, and layertree's tree coin (chapter 6),
  with `EXIT_1` at any depth, `JOIN_0`, and the lineage theorem that the
  last coin of any chain of spends carries its tree's total. You write the
  program leaf and prove once, for that machine, that it accepts exactly
  the spends the guard allows (the `refines` and `complete` obligations of
  `Compiled`).
- `script compiled` is the automatic route: the leaf is generated from the
  clauses and the obligations come from one generic theorem
  (`ScalarSpec.compiled`, section "Compiled machines" below). It covers one
  shape today: one transition over a count and an amount, guarded by one
  signature and optionally an absolute lock time, adding a constant to the
  count and keeping the amount. The block rejects anything else under
  `script compiled`.

**Editing a guard breaks the link.** The proofs relate this guard to this
script. Change a requirement, the next state or an output in the block and
the `refines` and `complete` proofs must be checked again, and usually the
script changed to match: the build fails until a script and its proofs
agree with the new guard.

## Start from an example: a counter

The smallest machine: a coin carries a count and an amount. A key holder
may spend it to a coin with the next count and the same amount. From
`Machine/Examples/Counter.lean`:

```lean4
machine counterMachine (key : List UInt8) where
  state (count : Nat) (amount : UInt64)
  value := amount
  commit := counterCommit (count, amount)
  | bump =>
      requires sig key, count + 1 < 2 ^ 31
      next (count + 1, amount)
      script external
```

Read it top to bottom:

- `state` names the fields of a state. A coin of the machine is in one
  state.
- `value` is the amount a coin of the state carries, and `commit` the data
  it commits to in its scriptPubKey. `counterCommit (count, amount)` is the
  script number `count + 1`, never empty.
- Each `| label =>` is a transition. `bump` takes no arguments.
- `requires` is the guard. It uses the requirement vocabulary of chapter 2
  where it applies (`sig key`: the spend carries a signature by `key`) and
  any proposition over the fields and arguments otherwise
  (`count + 1 < 2 ^ 31`: the next count fits the four-byte script number).
- `next` is the state of the coin the transition creates at output 0.
- `script external` says which guarantee the transition has. The guard is
  the model. The script that enforces it is a program written separately
  (here `CounterLeaf.lean`), and it is tied to the guard by proofs written
  for this machine: the `Compiled` obligations below. Every transition must
  say this. The counter could also be written `script compiled` (section
  "Compiled machines" below); this file keeps the hand-proved leaf as a
  cross-check of the compiler.

`#explain counterMachine` prints the block back (from
`Tests/LeanScriptMachineSurface.lean`):

```lean4
/--
info: state: (count : Nat) (amount : UInt64)
value: amount
commit: counterCommit (count, amount)
bump [external script]: key signs; count + 1 < 2 ^ 31; next (count + 1, amount)
-/
#guard_msgs in
#explain Machine.Examples.counterMachine
```

The block describes the protocol, not the script. The leaf that enforces
it is a separate program (`Machine/Examples/CounterLeaf.lean`):

```
<key> OP_CHECKSIGVERIFY                        -- authorised by key
OP_DUP -1 0 -1 -1 OP_CHECKCONTRACTVERIFY       -- the input is ccvSpk(x, m)
OP_1ADD 0 0 -1 0 OP_CHECKCONTRACTVERIFY        -- output 0 is ccvSpk(x+1, m),
                                               --   default amount semantic
0x010800 OP_TX                                 -- the input's amount
0 0x4300 OP_TX OP_DROP OP_EQUAL                -- equals output 0's amount
```

The witness is `[sig, x]` (top first). The coin's state lives in its
scriptPubKey: it is data for `OP_CHECKCONTRACTVERIFY` (CCV, BIP 443). The
input check proves the spent coin is `ccvSpk x m`, where `m` is the Merkle
root of the script tree. The second CCV forces output 0 to be
`ccvSpk (x+1) m`.

`ccvSpk data m` is P2TR (pay-to-Taproot) of the NUMS point tweaked by
`data` with BIP 443's data tweak and then by `m` with BIP341's tweak. For
empty data it is the NUMS point tweaked by `m` only.

The guard and the script are tied together by proofs, not by generation:
the `Compiled` obligations below say that the script accepts exactly the
spends the guard allows. Generating CCV scripts from guards is future work.

## The machine

The block elaborates to a `Machine` (`Machine/Machine.lean`), the structure
every theorem of this layer is stated about:

| Field | Meaning | From the block |
|---|---|---|
| `State` | the states | the product of the `state` fields |
| `Label` | the transition labels | a generated inductive, `counterMachine.Label`, with one constructor per `|` line |
| `Arg ℓ` | the argument of transition `ℓ` | the product of its arguments, or `Unit` |
| `Guard ℓ s a offer` | transition `ℓ` with argument `a` is allowed from `s` for a spend making `offer` (signatures, lock times) | the conjunction of `requires` |
| `next ℓ s a` | the next state, or `none` for a terminal transition (output 0 is then unconstrained) | `next e`, `next? e` or `terminal` |
| `outs ℓ s a` | outputs the transaction must have, by index (payouts) | `pays o at i` and `outs l` |
| `value s`, `commit s` | the amount a coin of the state carries, and the data it commits to | `value`, `commit` |
| `children ℓ s a` | further coins of the machine the transition creates, by output index | `spawns s at i` |

A policy requirement `r` in `requires` states `Policy.Holds offer r`, which
unfolds to the fact about the offer: `sig key` is `offer.signed key`. A
proposition may name the offer directly as `offer`. The fields and
arguments are bound with `let` to projections of the state and argument,
so the elaborated machine unfolds to the hand-written one. For the counter
that is, field by field (`Counter.lean`, by `Iff.rfl` and `rfl`):

```lean4
theorem counterMachine_guard (s : Nat × UInt64) (offer : Offer) :
    (counterMachine key).Guard .bump s () offer ↔ offer.signed key ∧ s.1 + 1 < 2 ^ 31 :=
  Iff.rfl

theorem counterMachine_next (s : Nat × UInt64) :
    (counterMachine key).next .bump s () = some (s.1 + 1, s.2) := rfl
```

Each clause of a transition starts its own line, and a clause's term ends
at the next line that starts at the clause's column. A `match` inside a
clause must be in parentheses.

Definitions on a machine `M`:

| Name | Meaning |
|---|---|
| `M.Encodes m c s` | coin `c` encodes state `s` under Merkle root `m`: its scriptPubKey is `ccvSpk (commit s) m` and its value is `value s` |
| `M.Realises m ℓ s a outputs` | output 0 encodes the next state (unless terminal), the required outputs are present, and each child is encoded at its index |
| `M.Step s s'` | some guarded transition goes to `s'` (next state or a child) |
| `M.Reachable` | reflexive-transitive closure of `Step` |
| `Machine.reachable_inv` | an invariant preserved by every step holds of every reachable state |

## Compile: `Compiled`

A `compiled` block names the program leaf of each label:

```lean4
compiled counterLeaves (key : List UInt8) (hk : key.length = 32) for counterMachine key where
  | bump => counterLeaf key hk
```

It generates `counterLeaves.leaf key hk` (the leaf of each label),
`counterLeaves.tree` (the labels in a balanced tree, in order),
`counterLeaves.depth_le`, and `counterLeaves.compiled key hk`, which is
`Compiled.mk` applied to those three, awaiting the fields only the author
can supply: the named collisions, the witness builder and the two proof
obligations. `Counter.lean` writes the `Compiled` value as a structure
and takes the tree and its depth bound from the block (abridged here; the
proofs are in the file):

```
def counter : Compiled ExtOpcodes.layertree (counterMachine key) where
  leaf _ := counterLeaf key hk
  tree := counterTree            -- counterLeaves.tree
  depth_le := counterLeaves.depth_le
  Collision _ s _ stack := ∃ sig x, stack = [sig, x] ∧
    Collision (fun d => ccvSpk d (counterRoot key hk)) x (counterCommit s)
  witness _ s _ ctx signer := counterWitness key s ctx signer
  Authorised _ s _ ctx signer := CounterAuthorised key s ctx signer
  log _ _ _ ctx := counterLog ctx
  refines := by ...
  complete := by ...
```

`Machine/Compiled.lean`. A `Compiled ops M` realises `M` on chain:

- `leaf ℓ`: a program leaf per label (an `XLeafSpec ops`);
- `tree`: a script tree over labels, with `depth_le : tree.depth ≤ 128`; its
  Merkle root `merkleRoot` is the same in every state;
- `Collision ℓ s ctx stack`: the named hash collisions a spend can exhibit,
  instance specific;
- `witness`, `Authorised`, `log`: the witness builder, when it is guaranteed
  to succeed (who signs, lock times), and the log of CCV checks the
  transition returns;
- two obligations per leaf, which the instance proves:
  - `refines`: if the leaf accepts stack items with a log, for a spend of a
    coin that encodes `s`, then some argument makes the guard true for the
    spend's offer and the outputs realise the transition, or `Collision`
    holds;
  - `complete`: a realised, authorised transition has stack items the leaf
    accepts, with the transition's log.

The counter discharges them in `counter`. Its one named collision is: the
data the witness proves the input against differs from the state's
commitment while `ccvSpk` agrees, a collision of `d ↦ ccvSpk d m`.
`Ext.Collision.ccvSpk_eq_extract` splits it into SHA-256, `TapTweak` and
key-map collisions (`KeyMapCollision`, which stands for the elliptic-curve
part).

The state's output is the `XOutput` with internal key
`tweakEmbedData NUMS (commit s)` and the tree (`Compiled.output`).
`Compiled.encodes_compile` shows a coin encoding `s` is that output's
`OP_1 <q>`, given that `q` is a true stack element.

### The tree layer under the extended rule

The tree layer under the extended rule is in `TaprootRun.lean`,
`XLeafSpec.lean` and `XOutput.lean`. `verifyTaprootRun lift run` is BIP341's
rule with a leaf run that receives the parsed control block, so the leaf can use
the internal key and Merkle root. The stock `verifyTaprootWith exec` and the
extended `xVerifyTaproot ops` are both instances, by `rfl`
(`verifyTaprootWith_eq_verifyTaprootRun`, `xVerifyTaproot_eq_verifyTaprootRun`).
An `XLeafSpec ops` is a tapscript leaf of the extended rule whose acceptance
predicate relates the spend, the input's internal key and Merkle root, the
stack items and the log of CCV checks.

An `XOutput ops` commits exactly as
the stock output with the same bytes (`toStock`, via `TapTree.map`), so
chapter 3's commitment theorems apply unchanged.
`XOutput.accepted_cases` and `xScriptCheck_cases` are the output-level
theorem for extended outputs: a spend accepted with a log is a key-path spend
with the empty log, a script-path spend of a leaf accepted with that log, or
a commitment collision.

## The generic theorems

### Refinement

`Compiled.refinement`. Suppose input `i` spends a coin that `Encodes` state
`s`, and:

- the transaction passes `xTxCheck flags ops` (every input under the
  extended rule, and BIP 443's transaction-wide amount rule over all inputs'
  logs);
- WITNESS and TAPROOT are active, and every leaf's `Pre` holds;
- `coins.length` equals the input count, and the coins are the inputs';
- the witness is not a key-path spend (`NoKeyPathSpend`).

Then the witness reveals the leaf of some label with stack items for which
some argument makes the guard true for their offer and the outputs realise
the transition (`Compiled.Transition`), or the spend exhibits
`Compiled.SpendCollision`: the instance's `Collision` for that leaf and
those items, or a commitment collision of the state's output.

### Completeness

`Compiled.completeness`. For every label in the tree, state encoded by the
spent coin and argument: if the outputs realise the transition and
`Authorised` holds, the builder's stack items with the leaf script and its
control block are accepted by `xVerifyScript` on the coin, returning the
transition's log, given an output key that is true as a number (an output key
that casts to false makes the coin unspendable under Bitcoin Core's rule).

### Lineage

`Machine/Lineage.lean`. `Chain ops flags c steps c'` says `steps` is a chain
of transactions from the coin `c` to the coin `c'`: each step's input spends
the current coin, the transaction passes `xTxCheck`, the input's witness is
not a key-path spend, the coins are the transaction's inputs', and the next
coin is output 0.

`Compiled.lineage`: from a coin encoding `s₀`, along any such chain, the last
coin encodes a state reachable from `s₀`; or some step made a terminal
transition from a reachable state; or some step exhibits a `SpendCollision`
for a reachable state its spent coin encodes. These two escapes form
`Compiled.Escape`. Every disjunct is pinned to the chain's own transactions.

`Compiled.lineage_inv`: an invariant of the abstract machine (true of `s₀`,
preserved by every step) holds of the state the last coin encodes, with the
same two escapes.

```mermaid
flowchart TB
    subgraph abs["abstract machine"]
        s0["s0"] -->|"Step"| s1["s1"]
        s1 -->|"Step"| s2["s2"]
    end
    subgraph chain["chain of accepted spends"]
        c0["coin c0"] -->|"tx 1: xTxCheck passes"| c1["coin c1 = output 0"]
        c1 -->|"tx 2: xTxCheck passes"| c2["coin c2 = output 0"]
    end
    c0 -. "Encodes" .-> s0
    c1 -. "Encodes" .-> s1
    c2 -. "Encodes" .-> s2
    c2 --> esc["or: terminal step, or SpendCollision"]
```

### Children and several inputs

A transition may create child coins of the machine at given outputs
(`Machine.children`; `Realises` requires each to be encoded there, and `Step`
includes them). `Compiled.lineageAt` follows any chosen output along a
`ChainAt`; an escape is then a step whose chosen output is no protocol coin
of the transition (`EscapeAt`). `Compiled.refinement_inputs` is the
refinement for every protocol input of one transaction at once.

## The counter, end to end

`Machine/Examples/` proves:

| Theorem | Statement |
|---|---|
| `counter_sound`, `counter_complete` | the leaf against the extended interpreter (input check, default-mode output check of the next commitment, `OP_TX` amount equality) |
| `counter` | the `Compiled` obligations, with the collision of `d ↦ ccvSpk d m` at the witness's data and the state's commitment |
| `counter_reachable` | in the abstract machine every reachable state has a count at least the start's and the start's amount |
| `counter_refinement` | `Compiled.refinement`, instantiated (completeness is available as `Compiled.completeness` of `counter`; there is no separate `counter_completeness` theorem) |
| `counter_lineage` | along any chain of accepted spends from a coin encoding `(n₀, v₀)`, the last coin encodes a state with count at least `n₀` and amount `v₀`, or some step exhibits a collision for a reachable state its spent coin encodes |

`counter_lineage` has no terminal escape because the counter has no terminal
transition. Its proof is the generic lineage theorem plus `counter_reachable`.

Using it from another file:

```lean4
import LeanScript
open BtcLean.Script.Ext LeanScript LeanScript.Machine.Examples

example (key : List UInt8) (hk : key.length = 32) :
    Compiled ExtOpcodes.layertree (counterMachine key) := counter key hk
```

## Check it on chain

`Tests/LeanScriptMachine.lean` builds a coin of the counter at `(0, 100000)`
(its `ccvSpk` under the counter tree's root, with a real BIP 443 data tweak
and BIP341 tweak) and spends it with an assembled transaction whose witness
carries a real BIP340 signature over the leaf's signature hash, the
commitment, the leaf script and its control block. Output 0 is the coin of
`(1, 100000)`. A second transaction spends that output to `(2, 100000)`:

```lean4
#guard verdict tx1 == some true
#guard verdict tx2 == some true
-- Skipping a count is rejected.
#guard verdict (do let out ← stateOut (2, 100000); step (0, 100000) ⟨0, 0⟩ [41] out) == some false
-- Changing the amount is rejected.
#guard verdict (do let out ← stateOut (1, 99000); step (0, 100000) ⟨0, 0⟩ [41] out) == some false
```

`verdict` runs `xTxCheck Flags.all ExtOpcodes.layertree`. A foreign signer is
rejected too. Under the consensus rule (`ExtOpcodes.none`) the same spend is
accepted whatever its witness.

## Compiled machines

`Machine/ScalarSpec.lean`, `ScalarLeaf.lean` and `ScalarCompiled.lean`
compile one shape of machine with one generic proof. A `ScalarSpec` is the
clause list of one transition, as data: a key whose signature is required,
an optional absolute lock time, and a step added to the count. The
compiler (`ScalarSpec.tokens`) and the meaning (`ScalarSpec.Accepts`) are
both functions of it. `ScalarSpec.sound` and `ScalarSpec.complete` prove the
compiled leaf against the extended interpreter once, for every well-formed
clause list (a 32-byte key, a step and a lock time below `2 ^ 31`).
`ScalarSpec.compiled sp hwf offset` is then the `Compiled` value of the
clause list's machine (`ScalarSpec.machine`, whose coin commits to the
script number `count + offset`), so refinement, completeness and lineage
hold for it with no proof of its own.

The `machine` block uses it when a transition says `script compiled`:

```lean4
machine ratchetMachine (k : List UInt8) where
  state (n : Nat) (amount : UInt64)
  value := amount
  commit := n
  | advance =>
      requires sig k, after 500000
      next (n + 3, amount)
      script compiled
```

The block checks the clauses fit the shape and defines `ratchetMachine k`
as `ScalarSpec.machine`, with `ratchetMachine.spec` the clause list and
`ratchetMachine.compiled k hwf` the generic `Compiled` value. Anything else
under `script compiled` is an error naming the shape it expects.

`Tests/LeanScriptScalar.lean` checks two instances through `xTxCheck` with
real BIP 443 tweaks and BIP340 signatures. The counter, as clauses, has the
hand-written counter's model (equal fields, an equivalent guard), and its
compiled script is one byte longer than `CounterLeaf.lean`'s: the compiler
emits `OP_1 OP_ADD` where the hand-written leaf has `OP_1ADD`. The
time-locked ratchet above advances 7 to 10 to 13, and rejects an early lock
time, a wrong step, a changed amount and a foreign signer.

What the compiler does not cover is listed in chapter 8.

## Where the hard part is

The generic theorems take two obligations per leaf. For the counter they are
a few dozen lines. For a leaf of several hundred opcodes they are the work of
chapters 5 and 6: proving the script, opcode by opcode and macro by macro,
against the extended interpreter.

Next: [5. Proving](05-proving.md).
