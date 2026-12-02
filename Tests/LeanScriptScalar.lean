import LeanScript
import Tests.Taproot
import BtcLean.Transaction.Txid

/-!
  # Compiled scalar-state machines, through the extended transaction rule

  **The opcodes exercised here are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  Machines written with the scalar clauses (`ScalarSpec`) get their leaf
  and their `Compiled` obligations from the compiler, proved once
  (`ScalarSpec.compiled`). These tests run the generated leaves through
  `xTxCheck` with every consensus flag, real BIP 443 tweaks and real BIP340
  signatures:

  * the counter as an instance: the same model as the hand-written
    `counterMachine`, and a script that differs from the hand-written one
    by one byte (`OP_1 OP_ADD` where the hand-written leaf has `OP_1ADD`);
  * a second machine, a time-locked ratchet: a key may advance a number by
    3, and only once the transaction's lock time reaches 500,000. Correct
    spends pass; a wrong step, an early lock time, a changed amount and a
    foreign signer are rejected.
-/

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Ext _root_.LeanScript
  _root_.LeanScript.Machine.Examples

namespace Tests.LeanScriptScalar

set_option linter.hashCommand false

/-- An x-only key from a small secret. -/
def key (sk : Nat) : List UInt8 := Bip340.publicKey sk

/-- Every key from a secret is 32 bytes. -/
theorem key_length (sk : Nat) : (key sk).length = 32 := by
  unfold key Bip340.publicKey
  generalize Bip340.publicPoint sk = p
  cases p <;> simp [Secp256k1.serializeXOnly]

/-- The signing oracle holding the secrets `sks`. -/
def oracle (sks : List Nat) : Signer := fun k msg =>
  match sks.find? (fun sk => key sk == k) with
  | some sk => Bip340.sign sk msg (List.replicate 32 0)
  | none => none

/-- A transaction output from an amount and a script. -/
def mkOut (amount : UInt64) (spk : List UInt8) : Option TxOut :=
  if h : spk.length < 2 ^ 64 then some ⟨amount, ⟨⟨spk, h⟩⟩⟩ else none

/-- The coin of a state of a compiled scalar machine. -/
def stateOut (sp : ScalarSpec) (offset : Nat) (s : Nat × UInt64) : Option TxOut :=
  (ccvSpk (ScalarSpec.commitOf offset s) (Taproot.tapLeafHash tapscriptLeafVersion sp.script)).bind
    (mkOut s.2)

/-- The control block of the leaf for a state. -/
def control (sp : ScalarSpec) (offset : Nat) (s : Nat × UInt64) : Option (List UInt8) := do
  let ik ← tweakEmbedData numsKey (ScalarSpec.commitOf offset s)
  let (odd, _) ← Taproot.tweakPubKey ik (Taproot.tapLeafHash tapscriptLeafVersion sp.script)
  pure (TapOutput.controlBlock tapscriptLeafVersion odd ik [])

/-- The transaction moving the coin of `s` to an output, signed by `sks`,
with a lock time. -/
def step (sp : ScalarSpec) (offset : Nat) (s : Nat × UInt64) (sks : List Nat) (out : TxOut)
    (lockTime : UInt32) : Option (Tx × Coin) := do
  let spent ← stateOut sp offset s
  let ctl ← control sp offset s
  let p : InputPlan := ⟨⟨0, 0⟩, 0xfffffffd, spent, fun ctx => do
    let stack ← ScalarSpec.witness sp offset s ctx (oracle sks)
    pure (stack.reverse ++ [sp.script, ctl])⟩
  let tx ← assemble 2 lockTime [p] [out]
  pure (tx, ⟨spent, ⟨0, false⟩⟩)

/-- The extended transaction verdict of a spend. -/
def verdict (r : Option (Tx × Coin)) : Option Bool :=
  r.map fun (tx, coin) => xTxCheck Flags.all ExtOpcodes.layertree [coin] tx

/-! ## The counter as an instance -/

/-- The counter's clauses: a signature of the key, step 1, no lock time. -/
def counterSpec (k : List UInt8) : ScalarSpec := ⟨k, none, 1⟩

/-- The counter key. -/
def counterKey : List UInt8 := key 41

-- The compiled machine is the hand-written counter's model: the same state,
-- next state, outputs, value and commitment, and an equivalent guard.
example (k : List UInt8) : ((counterSpec k).machine 1).State = (counterMachine k).State := rfl
example (k : List UInt8) (s : Nat × UInt64) :
    ((counterSpec k).machine 1).next () s () = (counterMachine k).next .bump s () := rfl
example (k : List UInt8) (s : Nat × UInt64) :
    ((counterSpec k).machine 1).commit s = (counterMachine k).commit s := rfl
example (k : List UInt8) (s : Nat × UInt64) :
    ((counterSpec k).machine 1).value s = (counterMachine k).value s := rfl
example (k : List UInt8) (s : Nat × UInt64) (offer : Offer) :
    ((counterSpec k).machine 1).Guard () s () offer ↔ (counterMachine k).Guard .bump s () offer :=
  ⟨fun ⟨hs, _, hr⟩ => ⟨hs, hr⟩, fun ⟨hs, hr⟩ => ⟨hs, (fun _ ht => by cases ht), hr⟩⟩

-- The scripts differ by one byte: `OP_1 OP_ADD` (0x51 0x93) for `OP_1ADD` (0x8b).
#guard (counterSpec counterKey).script.length == (counterScript counterKey).length + 1
#guard (counterSpec counterKey).script ==
  (counterScript counterKey).take 40 ++ [0x51, 0x93] ++ (counterScript counterKey).drop 41

-- The compiled counter spends `(0, 100000)` to `(1, 100000)`, and not to `(2, 100000)`.
#guard verdict (do
    let out ← stateOut (counterSpec counterKey) 1 (1, 100000)
    step (counterSpec counterKey) 1 (0, 100000) [41] out 0) == some true
#guard verdict (do
    let out ← stateOut (counterSpec counterKey) 1 (2, 100000)
    step (counterSpec counterKey) 1 (0, 100000) [41] out 0) == some false

/-! ## A time-locked ratchet -/

/-- The ratchet's clauses: a signature of key 51, the lock time 500,000,
step 3. -/
def ratchet : ScalarSpec := ⟨key 51, some 500000, 3⟩

/-- The ratchet's clauses are in range. -/
theorem ratchet_wellFormed : ratchet.WellFormed := by
  refine ⟨key_length 51, by decide, fun t ht => ?_⟩
  · simp only [ratchet, Option.some.injEq] at ht
    omega

/-- The ratchet, compiled: its `Compiled` value comes from the generic
theorem, with no script proof of its own. -/
def ratchetCompiled : Compiled ExtOpcodes.layertree (ratchet.machine 0) :=
  ScalarSpec.compiled ratchet_wellFormed 0

-- Advancing 7 to 10 after the lock time passes.
#guard verdict (do
    let out ← stateOut ratchet 0 (10, 50000)
    step ratchet 0 (7, 50000) [51] out 500000) == some true
-- And again, from the output it created: 10 to 13.
#guard verdict (do
    let out ← stateOut ratchet 0 (13, 50000)
    step ratchet 0 (10, 50000) [51] out 600000) == some true
-- Too early: the lock time 499,999 is rejected.
#guard verdict (do
    let out ← stateOut ratchet 0 (10, 50000)
    step ratchet 0 (7, 50000) [51] out 499999) == some false
-- A wrong step (7 to 9) is rejected.
#guard verdict (do
    let out ← stateOut ratchet 0 (9, 50000)
    step ratchet 0 (7, 50000) [51] out 500000) == some false
-- A changed amount is rejected.
#guard verdict (do
    let out ← stateOut ratchet 0 (10, 40000)
    step ratchet 0 (7, 50000) [51] out 500000) == some false
-- A foreign signer produces no witness (the oracle holds no key 51).
#guard verdict (do
    let out ← stateOut ratchet 0 (10, 50000)
    step ratchet 0 (7, 50000) [52] out 500000) == none
-- Under the consensus rule (no opcode enabled) the leaf's `OP_SUCCESSx` bytes accept anything.
#guard (do
    let out ← stateOut ratchet 0 (9, 50000)
    let (tx, coin) ← step ratchet 0 (7, 50000) [51] out 0
    pure (xTxCheck Flags.all ExtOpcodes.none [coin] tx)) == some true

/-! ## The `machine` block with `script compiled` -/

/-- The counter, written as a compiled machine. -/
machine compiledCounter (k : List UInt8) where
  state (count : Nat) (amount : UInt64)
  value := amount
  commit := count + 1
  | bump =>
      requires sig k
      next (count + 1, amount)
      script compiled

example (k : List UInt8) : compiledCounter k = (counterSpec k).machine 1 := rfl
example (k : List UInt8) (hwf : (compiledCounter.spec k).WellFormed) :
    Compiled ExtOpcodes.layertree (compiledCounter k) := compiledCounter.compiled k hwf

/-- The time-locked ratchet, written as a compiled machine. -/
machine ratchetMachine (k : List UInt8) where
  state (n : Nat) (amount : UInt64)
  value := amount
  commit := n
  | advance =>
      requires sig k, after 500000
      next (n + 3, amount)
      script compiled

example : ratchetMachine (key 51) = ratchet.machine 0 := rfl

/--
info: state: (count : Nat) (amount : UInt64)
value: amount
commit: the script number count + 1
bump [compiled script]: k signs; next (count + 1, amount); the commitment fits four bytes
-/
#guard_msgs in
#explain compiledCounter

/--
info: state: (n : Nat) (amount : UInt64)
value: amount
commit: the script number n
advance [compiled script]: k signs; the lock time is at least 500000; next (n + 3, amount); the commitment fits four bytes
-/
#guard_msgs in
#explain ratchetMachine

end Tests.LeanScriptScalar
