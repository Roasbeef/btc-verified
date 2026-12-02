# 6. A case study: layertree's tree coin

This chapter applies layer (c) to a real protocol:
[layertree](https://github.com/roasbeef/layertree), a covenant design in which
one coin holds a dense Merkle-sum tree of leaves. The Lean code is in
`LeanScript/Machine/Layertree/`. It models the tree, transcribes layertree's Go
script builders, proves the scripts against the extended interpreter, and
compiles the machines to `Compiled` values.

**layertree is `external`.** Its scripts are layertree's own, transcribed
from its Go builders and checked byte for byte against them. The theorems
here are refinement and completeness proofs of those scripts against the
model, written for this machine (chapter 4 explains the difference from
policies, whose scripts the compiler generates).

**The opcodes are proposals, not consensus** (chapter 4). Every theorem here
is about the extended rule under `ExtOpcodes.layertree`.

## What is modelled

A tree coin of depth `d` carries one output. The output commits (as CCV data)
to the root hash of a Merkle-sum tree with `2 ^ d` positions, and carries
the tree's total as its value.

| Object | Lean | Meaning |
|---|---|---|
| `Leaf` | `Leaf.lean` | layertree's 116-byte record: `amount`, `exitKey`, `ownerKey`, `evictorKey`, `evictAfter`, `nonce`, `seq` |
| `Node` | `Node.lean` | a 32-byte hash and a sum. The empty leaf `E_0` is 32 zero bytes with sum 0. A leaf's node is `H_leaf(record)`. A parent is `H_node(lh ‖ enc64 ls ‖ rh ‖ enc64 rs)` with the sum of its children. `Node.emptyAt h` is the empty subtree `E_h` |
| `Slot` | `Slot.lean` | a position: `empty`, a `leaf` whose record is known, or an opaque `node` known only by hash and sum |
| tree | `TreeD.lean` | a function from positions to `Slot`s, empty from `2 ^ d` on. `nodeAt`, `rootD`, `totalD`, `setD`, `removeD`, `pathOf`, `foldPath` |

`Leaf.WellFormed` requires 32-byte `exitKey`, `ownerKey` and `evictorKey`, and
an `evictAfter` that is none of `2 ^ 7`, `2 ^ 15`, `2 ^ 23` or `2 ^ 31`. This
is a condition of the theorems: the script interprets the leaf's `evict_after`
field as a script number, and those four values, as four little-endian bytes,
are the padding of `0x80`, `0x0080`, and so on, which a script number decodes
to zero. `WellFormedD d t` says every position of `t` is well formed and
positions from `2 ^ d` on are empty. The machine's states are the trees with
`WellFormedD d`.

The two transitions (`LayerOp.exit`, `LayerOp.join`):

```mermaid
flowchart LR
    t["tree t, coin value = total t"]
    t -->|"EXIT_1 at position p"| t1["t with p emptied"]
    t -->|"EXIT_1, tree becomes empty"| term["terminal: output 0 free"]
    t -->|"JOIN_0 at empty position p"| t2["t with opaque node at p"]
    t1 -.-> pay["output 1: leaf amount to P2TR of exit_key"]
```

**`EXIT_1`** (`exitMachineD d`, `Exit.lean` for depth 2). The argument is a
position `p` below `2 ^ d` and an evict flag. The position must hold a leaf
`l`. The guard is:

- owner exit (flag false): the owner key `l.ownerKey` signed;
- eviction (flag true): the evictor key `l.evictorKey` signed and the
  absolute lock time `l.evictAfter` holds.

The transition removes the leaf and requires output 1 to pay exactly
`l.amount` to `P2TR(l.exitKey)`. Output 0 must encode the emptied tree. The
transition is terminal, with output 0 unconstrained, exactly when the emptied
tree's root hash is the empty tree's (`nextTree`). That is the script's own
test.

**`JOIN_0`** (`JoinCompiled.lean`). The argument is a position `p` and a node
`n`. The guard (`JoinGuard`) is: the operator key signed, the position's node
hash is the empty leaf's, `n.hash` has 32 bytes and `n.sum < 2 ^ 31`. The
next state replaces the position with the opaque node `n` (`joinNext`).

**The combined machine** (`layertreeMachineD d key`, `LayertreeD.lean`) has
both labels and the taptree `{EXIT_1, JOIN_0}` (`layertreeTree`). A state's
value is `UInt64.ofNat (totalD d t.1)` and its commitment is `(rootD d t.1).hash`.

## The tree coin in the surface syntax

The same coin reads at two levels: as a machine (what each transition
allows and produces) and as a tree of leaves (which program enforces each
transition). Both are blocks in `Tests/LeanScriptMachineSurface.lean`.

### The machine view

```lean4
machine treeCoin (d : Nat) (key : List UInt8) where
  state (t : {t : Nat → Slot // WellFormedD d t})
  value := UInt64.ofNat (totalD d t.1)
  commit := (rootD d t.1).hash
  | exit (pos : Fin (2 ^ d)) (evict : Bool) =>
      requires ∃ l, t.1 pos = .leaf l ∧
        if evict then offer.signed l.evictorKey ∧ offer.absolute l.evictAfter.toNat
        else offer.signed l.ownerKey
      outs (match t.1 pos with
        | .leaf l => [(1, payout l.amount l.exitKey)]
        | _ => [])
      next? nextTree d ⟨removeD t.1 pos, wellFormedD_remove t.2 pos⟩
      script external
  | join (pos : Fin (2 ^ d)) (node : Node) =>
      requires sig key, (t.1 pos).toNode.hash = Node.empty.hash, node.hash.length = 32,
        node.sum < 2 ^ 31
      next? joinNext d t (pos, node)
      script external
```

`exit` is `EXIT_1`: the position holds a leaf `l`, and either the owner
signed or (for an eviction) the evictor signed and the lock time
`l.evictAfter` holds. Output 1 pays the leaf's amount to its exit key.
`next?` takes an `Option`: `nextTree` is `none`, a terminal transition,
exactly when the emptied tree's root hash is the empty tree's. `join` is
`JOIN_0`: the operator signed, the position is empty, and the node is
well formed. The exit guard names the spend's offer as `offer`, because
which key must sign depends on the leaf found at the position. Both
transitions are `script external`: the `EXIT_1` and `JOIN_0` scripts are
transcribed from layertree's Go builders, and the theorems below are what
tie each to its transition.

The block elaborates to a `Machine` whose label type is the generated
`treeCoin.Label`. The library's own `layertreeMachineD d key`
(`LayertreeD.lean`) uses the label type `LayerOp`, which the compiled
machine and every theorem below are stated for, so the hand definition is
the one used. The test file shows the two agree transition by transition,
each by `Iff.rfl` or `rfl`:

```lean4
example (a : Fin (2 ^ d) × Bool) :
    (treeCoin d key).Guard treeCoin.Label.exit t a offer ↔
      (layertreeMachineD d key).Guard LayerOp.exit t a offer :=
  Iff.rfl
example (a : Fin (2 ^ d) × Node) :
    (treeCoin d key).next treeCoin.Label.join t a =
      (layertreeMachineD d key).next LayerOp.join t a := rfl
```

### The tree view

The coin's scriptPubKey has no key path: its internal key is the NUMS point
tweaked by the state's commitment (BIP 443), the same for every machine,
so the tree view has no key line. It names the program leaf of each
transition:

```lean4
compiled treeCoinLeaves (d : Nat) (hd : d ≤ 100) (key : List UInt8) (hk : key.length = 32)
    for treeCoin d key where
  | exit => exitLeafD d hd
  | join => joinLeafD d 0 hd key hk
```

`exitLeafD d hd` is the `EXIT_1` script (`exitScriptD d`) with its proofs
against the extended interpreter, and `joinLeafD d 0 hd key hk` the
`JOIN_0` script. The leaves and the Merkle root are the hand-written
compilation's (`layertreeLeaf`, `layertreeRootD`), by `rfl`:

```lean4
example (hd : d ≤ 100) (hk : key.length = 32) :
    treeCoinLeaves.tree.root (fun ℓ => (treeCoinLeaves.leaf d hd key hk ℓ).key) =
      layertreeRootD d hd key hk := rfl
```

`treeCoinLeaves.compiled d hd key hk` is the `Compiled` skeleton for
`treeCoin d key`, awaiting the collisions, witness builder and the two
proof obligations. `layertreeCompiledD` discharges those obligations for
`layertreeMachineD`, with the theorems of the next sections:
`exit_refinesD`, `exit_complete_machineD`, `join_refinesD` and
`join_complete_machineD`. The leaf scripts are transcribed from layertree's
Go builders, not generated from the guards; the proofs are what tie each
script to its transition.

## The scripts

`Script.lean` and the files beside it transcribe layertree's Go builders
(`script/mid.go`, `script/ccv.go`: `midExitAuth`, `midLevel`, `ccv0Pay`,
`ccv0CheckOld`, `ccv0FinalMode`, `CCV0ExitScript`, and the rest) token for
token, with layertree's assembler rules for pushes (`ltPush`) and numbers
(`ltNum`). The script depends on the depth and on three constants: the tag
prefixes of `LayerTree/leaf` and `LayerTree/node` and the empty subtree's hash.

### Byte identity with the Go generators

| Check | Kind | Against |
|---|---|---|
| `exit1Script_depth2`, `exit1Script_depth4` | theorem | `script.CCV0ExitScript(depth, 1, false)`; at depth 4 also `spec/golden.json`'s `CCV0/D/D4/EXIT_1` |
| `exitScriptD_two` | theorem | `exitScriptD 2 = exitScript2` |
| `exitScriptD 4` | `#guard` | the depth-4 script in layertree's transaction dump |
| `join0Script_depth2`, `join0Script_depth4` | theorem | `JOIN_0` (`h = 0`) as assembled by layertree at depths 2 and 4 |
| `joinScriptD 2 0 goJoinKey`, `joinScriptD 4 0 goJoinKey` | `#guard` | `goJoin0Depth2`, `goJoin0Depth4` |
| `joinKTokens`, `updateTokens` at depths 2 and 4 | `#guard` | layertree's assembled `JOINK_2` and `UPDATE` scripts |
| tag prefixes, `Node.emptyAt 2`, `Node.emptyAt 4` | `#guard` | BIP340 tag prefixes of the tags; `emptyHash2`, `emptyHash4` |

The `#guard`s are in `Tests/LeanScriptMachine.lean` and run whenever the test
library is elaborated.

## Theorems

### The leaf against the interpreter

At depth 2 (`ExitLeaf.lean`): `exit_sound` (an accepting run under
`ExtOpcodes.layertree` satisfies `ExitAccepts` with the log it returns) and
`exit_complete`. `ExitAccepts` names the 37 stack items and states the
authorisation, output 1's key and exact amount, the leaf record's fields,
both levels' encodings, the old root against the input's `ccvSpk` and the old
sum against its amount, and the new root: `E_2` (terminal) or output 0's
`ccvSpk` with the new sum; and the log.

At any depth (`Levels.lean`, `ExitLeafD.lean`): `levels_sound` and
`levels_complete` compose `midLevel` over `levels d` by induction. `exit_soundD`
and `exit_completeD` (`d ≤ 100`, sibling hashes of 32 bytes) prove
`exitScriptD d` against `ExitAcceptsD d`, which has `19 + 9 d` stack items.
A path's witness is a list of `(sibling hash, direction, sibling sum)`
(`levelsWitness`), and the accumulators are folded by `levelsAcc`.

For `JOIN_0` (`JoinScript.lean`, `JoinLeaf.lean`): `join_soundD` and
`join_completeD` (`d ≤ 100`, a 32-byte key) prove `joinScriptD d h key`
against `JoinAcceptsD`: the signature passes for the key, the old root folded
from `E_h` is the input's with the input's amount as its sum, and the new root
folded from the new subtree `(nh, m)` is the empty tree's or output 0's with
the new sum. `joinLeafD` packages the leaf.

### The bridge from script to tree

The script talks about stack items, the machine about trees. `BridgeD.lean`
and `TreeD.lean` connect them: the root is a position's path fold
(`rootD_path`, `rootD_set_path`, `rootD_remove_path`); a level is a parent
(`levelHash_up`, depth 2); equal folds give equal siblings or a node
collision (`path_matchD`, `up_hash_inj`); a record with the script's field
sizes that equals a well-formed leaf's serialisation has that leaf's fields
(`joinRecord_eq_serialize`); a passing lock-time check meets `evict_after`
(`lockTime_of_cltv`); a subtree whose hash is the empty subtree's has only
empty positions and opaque nodes with the empty leaf's hash, or a hash event
occurred (`nodeAt_hash_eq_empty`).

### Conservation

- `exit_conservationD`: emptying a leaf's position takes exactly its amount
  out of the total: `totalD d (removeD t p) + l.amount.toNat = totalD d t`.
- `reachable_totalD`: along the exit machine's own steps the total only
  decreases.
- `join_conservationD`: joining at an empty position adds the node's sum:
  `totalD d (setD t p (.node n)) = totalD d t + n.sum`.

### Refinement and completeness per leaf

`exit_refinesD`. For a well-formed depth-`d` tree `t`, BIP65 (`OP_CHECKLOCKTIMEVERIFY`) active, an
accepted spend, under any Merkle root `mr`, of a coin whose scriptPubKey is
`ccvSpk (rootD d t).hash mr`, is `exitMachineD d`'s transition at the
position the witness's directions name, evicting exactly when the witness's
selector is `[0x01]`, or it exhibits one of the events of `ExitCollisionD`:

| Event | Meaning |
|---|---|
| a collision of `x ↦ ccvSpk x mr` | at the witness's old root and `t`'s root hash |
| `NodeCollision` | two distinct messages under the node tag with the same SHA-256 |
| `LeafCollision` | the same under the leaf tag |
| `EmptyLeafHash` | a leaf record hashing to the empty leaf's 32 zero bytes |
| `OpaqueLeafHash t` | a witness opens an opaque position of `t` as a leaf |

`OpaqueLeafHash` is not a collision. It is how a leaf joined by `JOIN_0` is
exited: the model gives it no exit transition, so the script's acceptance of
it appears as this event.

`exit_complete_machineD`. A realised transition with `ExitAuthorisedD` has a
witness the leaf accepts with `exitLogD`. `ExitAuthorisedD` requires: the
position holds a leaf, `totalD d t < 2 ^ 31`, `l.evictAfter.toNat < 2 ^ 31`, a
verifying 64-byte signature by the authorising key on the leaf's signature
hash, and for eviction that the lock time is met.

`join_refinesD` (a 32-byte key). An accepted `JOIN_0` spend under any Merkle
root is the join, with output 0 encoding the joined tree, or `JoinCollisionD`
(a collision of the CCV tweak map, or `NodeCollision`).
`join_complete_machineD`. A join into an empty position with a 32-byte node
hash, the joined total below `2 ^ 31` and a verifying 64-byte operator
signature (`JoinAuthorisedD`) has a witness the leaf accepts with `joinLogD`.

### Compiled machines and lineage

| Value or theorem | Statement |
|---|---|
| `exitCompiledD d hd` | `Compiled` for `exitMachineD d` (`d ≤ 100`) |
| `exit_refinementD`, `exit_lineageD` | along any chain of accepted spends (BIP65 active) from a coin encoding well-formed `t₀`, the last coin encodes a reachable tree whose total is at most `t₀`'s and whose value is that total, or some step made a terminal exit from a reachable tree or exhibits a named event |
| `layertreeCompiledD d hd key hk` | `Compiled` for `layertreeMachineD d key` (`d ≤ 100`, a 32-byte key), leaves `LayerOp.exit` and `LayerOp.join` |
| `layertree_refinementD` | `Compiled.refinement` for it, BIP65 active |
| `layertree_lineageD` | along any chain of joins and exits, in any order, from a coin encoding well-formed `t₀`, the last coin encodes a tree reachable from `t₀` by the machine's joins and exits and its value is that tree's total as a 64-bit amount (`c'.value = UInt64.ofNat (totalD d t.1)`), or some step made a terminal transition from a reachable tree or exhibits a named event |

The "named events" are the `Escape` of chapter 4: a terminal step, or a
`SpendCollision` whose instance event is `LayertreeCollisionD`, which is
`ExitCollisionD` for `exit` and `JoinCollisionD` for `join` under the combined
Merkle root `layertreeRootD`.

The statement "coin value equals tree total" is the one the machine is built
to give. It is stated on the last coin of the chain. Intermediate coins carry
the same fact through `Encodes`.

## What is exercised against layertree's own spends

`Tests/LeanScriptMachine.lean`:

- depth-2 spends built and signed by layertree's Go builder (`txn.BuildExit`)
  and dumped (`Tests/ExtInterpreter/VectorsDepth2.lean`): owner, eviction,
  terminal, two mutated stacks, and an eviction whose lock-time item is the
  negative zero `[0x80]`, run against `exitScript2` with checks of verdict and
  log;
- depth-2 and depth-4 `JOIN_0` spends from `txn.BuildJoin`
  (`Tests/ExtInterpreter/VectorsJoin.lean`): joins into a populated and the
  empty tree, and mutated sum, hash and direction, run against
  `joinScriptD d 0 key`;
- the dumped depth-4 `EXIT_1` spends run with the generator's bytes;
- the accepted spends log what the meaning says: for `EXIT_1` a deduct
  (output 1), the input check and, unless terminal, output 0's default check;
  for `JOIN_0` the input check and output 0's default check.

## What is not done

| Item | Detail |
|---|---|
| Exit of a joined leaf | A leaf joined by `JOIN_0` is an opaque node. Exiting it needs an exit argument carrying the opened leaf. Today it is the event `OpaqueLeafHash` |
| `JOIN` above height 0 | The leaf script is proved for any height (`JoinAcceptsD d h`), but only height 0 is a machine transition |
| `JOINK_2` | `joinKTokens` generates the script and its bytes match layertree's at depths 2 and 4. It is not proved |
| `UPDATE` | `updateTokens` likewise: generated and byte-checked, not proved |
| `EVICT_SUBTREE_1`, `EVICT_SUBTREE_2` | Not generated |
| Joint transitions | `Compiled.refinement_inputs` gives each protocol input its own transition. No machine transition takes several protocol coins as its source, so `JOINK`-style joint semantics are not modelled |
| Pinning of hash events | `ExitCollisionD`'s `NodeCollision`, `LeafCollision`, `EmptyLeafHash` are existence statements about colliding messages, not tied to the spend's items |
| Depth | `d ≤ 100` in the leaf and compile theorems |
| Signature hash type | The guard says who signed the leaf's signature hash under whatever hash type the signature carries. The scripts do not force a hash type that commits to all outputs. Binding a payout to a signature is a signer policy |
| Key path | Every theorem takes `NoKeyPathSpend` per spend |
| Other layertree tiers | Only the CCV0 tier, dense, with the reference taptree's first two leaves |
| `evict_after` and sums | Trees with a leaf whose `evict_after` is one of the four excluded values are outside the theorems; sums are below `2 ^ 31` where the encodings are compared |

Next: [7. Architecture](07-architecture.md).
