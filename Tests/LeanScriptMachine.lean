import LeanScript
import Tests.Taproot
import BtcLean.Transaction.Txid
import Tests.ExtInterpreter.Vectors
import Tests.ExtInterpreter.VectorsDepth2
import Tests.ExtInterpreter.VectorsJoin

/-!
  # Layer (c) state machines, through the extended transaction rule

  **The opcodes exercised here are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  The counter machine (`LeanScript/Machine/Examples/Counter.lean`) on chain:
  a coin of the counter at `(0, 100000)` (its `ccvSpk` under the counter
  tree's root, with a real BIP 443 data tweak and BIP341 tweak) is spent by
  an assembled transaction whose witness carries a real BIP340 signature by
  the counter key over the leaf's signature hash, the commitment, the leaf
  script and its control block; output 0 is the coin of `(1, 100000)`. The
  next transaction spends that output to `(2, 100000)`. Both pass
  `xTxCheck` under layertree's opcode table with every consensus flag. A
  wrong next state, a changed amount and a foreign signer are rejected.

  Also: the layertree `EXIT_1` script generator agrees with the depth-4
  script the extended-interpreter tests load from layertree's dump, and
  the depth-2 spends dumped from layertree's Go builder
  (`Tests/ExtInterpreter/VectorsDepth2.lean`) run against `exitScript2`,
  the script `exit_sound` and `exit_complete` are about, with the
  simulator's verdicts.
-/

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Ext _root_.LeanScript
  _root_.LeanScript.Machine.Examples

namespace Tests.LeanScriptMachine

set_option linter.hashCommand false

/-- An x-only key from a small secret. -/
def key (sk : Nat) : List UInt8 := Bip340.publicKey sk

/-- The signing oracle holding the secrets `sks`. -/
def oracle (sks : List Nat) : Signer := fun k msg =>
  match sks.find? (fun sk => key sk == k) with
  | some sk => Bip340.sign sk msg (List.replicate 32 0)
  | none => none

/-- The counter key. -/
def counterKey : List UInt8 := key 41

/-- The counter tree's Merkle root (its single leaf). -/
def root : List UInt8 := Taproot.tapLeafHash tapscriptLeafVersion (counterScript counterKey)

/-- A transaction output from an amount and a script. -/
def mkOut (amount : UInt64) (spk : List UInt8) : Option TxOut :=
  if h : spk.length < 2 ^ 64 then some ⟨amount, ⟨⟨spk, h⟩⟩⟩ else none

/-- The coin of a counter state. -/
def stateOut (s : Nat × UInt64) : Option TxOut :=
  (ccvSpk (counterCommit s) root).bind (mkOut s.2)

/-- The control block of the counter leaf for a state. -/
def control (s : Nat × UInt64) : Option (List UInt8) := do
  let ik ← tweakEmbedData numsKey (counterCommit s)
  let (odd, _) ← Taproot.tweakPubKey ik root
  pure (TapOutput.controlBlock tapscriptLeafVersion odd ik [])

/-- The plan spending the coin of `s` at an outpoint, signed by `sks`. -/
def plan (s : Nat × UInt64) (prevout : OutPoint) (sks : List Nat) : Option InputPlan := do
  let spent ← stateOut s
  let ctl ← control s
  pure ⟨prevout, 0xfffffffd, spent, fun ctx => do
    let stack ← counterWitness counterKey s ctx (oracle sks)
    pure (stack.reverse ++ [counterScript counterKey, ctl])⟩

/-- The transaction moving the coin of `s` (at an outpoint) to an output. -/
def step (s : Nat × UInt64) (prevout : OutPoint) (sks : List Nat) (out : TxOut) :
    Option (Tx × Coin) := do
  let p ← plan s prevout sks
  let tx ← assemble 2 0 [p] [out]
  pure (tx, ⟨p.spent, ⟨0, false⟩⟩)

/-- The extended transaction verdict of a spend. -/
def verdict (r : Option (Tx × Coin)) : Option Bool :=
  r.map fun (tx, coin) => xTxCheck Flags.all ExtOpcodes.layertree [coin] tx

/-- The first transaction: `(0, 100000)` to `(1, 100000)`. -/
def tx1 : Option (Tx × Coin) := do
  let out ← stateOut (1, 100000)
  step (0, 100000) ⟨0, 0⟩ [41] out

/-- The second transaction spends the first's output 0 to `(2, 100000)`. -/
def tx2 : Option (Tx × Coin) := do
  let (t1, _) ← tx1
  let out ← stateOut (2, 100000)
  step (1, 100000) ⟨t1.txid, 0⟩ [41] out

#guard (stateOut (0, 100000)).isSome
#guard verdict tx1 == some true
#guard verdict tx2 == some true
-- The first transaction's output 0 is the coin the second spends.
#guard (do
    let (t1, _) ← tx1
    let o ← stateOut (1, 100000)
    pure (t1.body.outputs.val[0]? == some o)) == some true
-- Skipping a count is rejected.
#guard verdict (do let out ← stateOut (2, 100000); step (0, 100000) ⟨0, 0⟩ [41] out) == some false
-- Changing the amount is rejected.
#guard verdict (do let out ← stateOut (1, 99000); step (0, 100000) ⟨0, 0⟩ [41] out) == some false
-- A foreign key's signature is rejected (the witness is the oracle's, under another key).
#guard (do
    let out ← stateOut (1, 100000)
    let spent ← stateOut (0, 100000)
    let ctl ← control (0, 100000)
    let p : InputPlan := ⟨⟨0, 0⟩, 0xfffffffd, spent, fun ctx => do
      let h ← leafSighash ctx (counterScript counterKey)
      let sig ← Bip340.sign 42 h.bytes (List.replicate 32 0)
      pure ([sig, counterCommit (0, 100000)].reverse ++ [counterScript counterKey, ctl])⟩
    let tx ← assemble 2 0 [p] [out]
    pure (xTxCheck Flags.all ExtOpcodes.layertree [⟨spent, ⟨0, false⟩⟩] tx)) == some false
-- Under the consensus rule (no opcode enabled) the leaf's `OP_SUCCESSx` bytes accept anything.
#guard (do
    let out ← stateOut (2, 100000)
    let (tx, coin) ← step (0, 100000) ⟨0, 0⟩ [41] out
    pure (xTxCheck Flags.all ExtOpcodes.none [coin] tx)) == some true

/-! ## layertree's `EXIT_1` -/

open _root_.LeanScript.Layertree in
/-- Lowercase hex of bytes. -/
def toHex (b : List UInt8) : String :=
  let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList (b.flatMap fun x => [d (x.toNat / 16), d (x.toNat % 16)])

open _root_.LeanScript.Layertree

-- The tag prefixes are BIP340's `sha256(tag) ‖ sha256(tag)`.
#guard leafPrefix == Sha256.sha256 "LayerTree/leaf".toUTF8.toList ++
  Sha256.sha256 "LayerTree/leaf".toUTF8.toList
#guard nodePrefix == Sha256.sha256 "LayerTree/node".toUTF8.toList ++
  Sha256.sha256 "LayerTree/node".toUTF8.toList
-- The model's empty subtrees are the script constants.
#guard (Node.emptyAt 2).hash == emptyHash2
#guard (Node.emptyAt 4).hash == emptyHash4
-- The generator's depth-4 script is the one in layertree's transaction dump.
#guard exit1Script 4 emptyHash4 == Tests.ExtInterpreter.XCase.bytes
  Tests.ExtInterpreter.exit1Owner.script
-- The dumped depth-4 EXIT_1 spends (owner, evict, terminal, mutated path) get the same
-- verdicts with the generator's bytes.
#guard [Tests.ExtInterpreter.exit1Owner, Tests.ExtInterpreter.exit1Evict,
    Tests.ExtInterpreter.exit1Terminal, Tests.ExtInterpreter.exit1OwnerMutated].all fun c =>
  ({ c with script := toHex (exit1Script 4 emptyHash4) }).verdict == c.expect &&
    ({ c with script := toHex (exit1Script 4 emptyHash4) }).verdict == c.verdict
-- Depth 4: the general-depth script (`exitScriptD`, with `E_4` computed from the model) is the
-- dumped one, and the dumped depth-4 spends get their verdicts with it.
#guard exitScriptD 4 == Tests.ExtInterpreter.XCase.bytes Tests.ExtInterpreter.exit1Owner.script
#guard [Tests.ExtInterpreter.exit1Owner, Tests.ExtInterpreter.exit1Evict,
    Tests.ExtInterpreter.exit1Terminal, Tests.ExtInterpreter.exit1OwnerMutated].all fun c =>
  ({ c with script := toHex (exitScriptD 4) }).verdict == c.expect
-- `JOIN_0`: the leaf's script with `E_0` and `E_d` from the model is layertree's at depths 2
-- and 4.
#guard joinScriptD 2 0 goJoinKey == goJoin0Depth2
#guard joinScriptD 4 0 goJoinKey == goJoin0Depth4
-- `JOIN_0` spends built and signed by layertree's builder at depths 2 and 4: the script is the
-- proved leaf's, every case is consistent, the extended verdict is the expected one, and the
-- accepted joins log the input check and output 0's default check.
#guard [Tests.ExtInterpreter.j2Join, Tests.ExtInterpreter.j2JoinEmpty,
    Tests.ExtInterpreter.j2JoinSumMutated, Tests.ExtInterpreter.j2JoinHashMutated,
    Tests.ExtInterpreter.j2JoinDirFlipped].all fun c =>
  Tests.ExtInterpreter.XCase.bytes c.script == joinScriptD 2 0 goJoinKey && c.consistent &&
    c.verdict == c.expect
#guard [Tests.ExtInterpreter.j4Join, Tests.ExtInterpreter.j4JoinEmpty,
    Tests.ExtInterpreter.j4JoinSumMutated, Tests.ExtInterpreter.j4JoinHashMutated,
    Tests.ExtInterpreter.j4JoinDirFlipped].all fun c =>
  Tests.ExtInterpreter.XCase.bytes c.script == joinScriptD 4 0 goJoinKey && c.consistent &&
    c.verdict == c.expect
#guard [Tests.ExtInterpreter.j2Join, Tests.ExtInterpreter.j2JoinEmpty,
    Tests.ExtInterpreter.j4Join, Tests.ExtInterpreter.j4JoinEmpty].all fun c =>
  (c.run ExtOpcodes.layertree).map (fun r => match r with
    | .ok log => log.map (·.mode) | .error _ => []) ==
    some [CcvMode.checkInput, CcvMode.default]
-- `JOINK_2` and `UPDATE` (generated, not yet proved): the generators give layertree's bytes.
#guard encodeTokens (joinKTokens 2 goJoinKey (List.replicate 32 0) (Node.emptyAt 2).hash 2) ==
  Tests.ExtInterpreter.XCase.bytes Tests.ExtInterpreter.goJoinK2Depth2
#guard encodeTokens (joinKTokens 4 goJoinKey (List.replicate 32 0) (Node.emptyAt 4).hash 2) ==
  Tests.ExtInterpreter.XCase.bytes Tests.ExtInterpreter.goJoinK2Depth4
#guard encodeTokens (updateTokens 2 goJoinKey (Node.emptyAt 2).hash) ==
  Tests.ExtInterpreter.XCase.bytes Tests.ExtInterpreter.goUpdateDepth2
#guard encodeTokens (updateTokens 4 goJoinKey (Node.emptyAt 4).hash) ==
  Tests.ExtInterpreter.XCase.bytes Tests.ExtInterpreter.goUpdateDepth4
-- Depth 2: the dumped spends' script is the proved leaf's, every case is consistent (tapleaf
-- hash, tree input's key), and the extended verdict is the expected one.
#guard [Tests.ExtInterpreter.d2Owner, Tests.ExtInterpreter.d2Evict,
    Tests.ExtInterpreter.d2Terminal, Tests.ExtInterpreter.d2EvictNegZero,
    Tests.ExtInterpreter.d2OwnerMutated, Tests.ExtInterpreter.d2OwnerSelector].all fun c =>
  Tests.ExtInterpreter.XCase.bytes c.script == exitScript2 && c.consistent &&
    c.verdict == c.expect
-- The accepted ones log what `ExitAccepts` says: output 1's deduction, the input check and (not
-- for the terminal exit) output 0's default check.
#guard (Tests.ExtInterpreter.d2Owner.run ExtOpcodes.layertree).map (fun r => match r with
  | .ok log => log.map (·.mode) | .error _ => []) ==
    some [CcvMode.deduct, CcvMode.checkInput, CcvMode.default]
#guard (Tests.ExtInterpreter.d2Terminal.run ExtOpcodes.layertree).map (fun r => match r with
  | .ok log => log.map (·.mode) | .error _ => []) == some [CcvMode.deduct, CcvMode.checkInput]
-- A depth-2 tree: the model's root, value and an exit's conservation, computed.
/-- A sample leaf. -/
def leafA : Leaf := ⟨5000, key 1, key 2, key 3, 800000, 0, 0⟩
/-- Another sample leaf. -/
def leafB : Leaf := ⟨7000, key 4, key 5, key 3, 800000, 1, 0⟩
/-- A depth-2 tree with two leaves. -/
def tree : Tree2 := fun q => if q = 0 then some leafA else if q = 2 then some leafB else none
#guard total2 tree == 12000
#guard total2 (remove tree 0) == 7000
#guard (root2 (remove (remove tree 0) 2)).hash == emptyHash2

end Tests.LeanScriptMachine
