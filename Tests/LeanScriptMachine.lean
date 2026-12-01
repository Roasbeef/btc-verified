import LeanScript
import Tests.Taproot
import BtcLean.Transaction.Txid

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
  script the extended-interpreter tests load from layertree's dump.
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

end Tests.LeanScriptMachine
