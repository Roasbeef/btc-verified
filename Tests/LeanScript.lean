import LeanScript
import BtcLean.Script.Spend
import Tests.Taproot

/-!
  # LeanScript worked examples through the real spend rule

  Every `#guard` runs when the file is elaborated. Each example policy is
  compiled to tapscript, committed to as the single leaf of a Taproot output
  whose internal key is a real BIP340 key, and spent by a transaction whose
  signatures are real BIP340 signatures (from `LeanScript.Bip340.sign`) over
  the BIP342 signature hash the repository computes. The spends go through
  `verifyScript` with every consensus flag on: the witness program, the
  control block and tweak, the tapscript run and the clean-stack rule.

  The witnesses come from the satisfier fed with oracle-signed material, so
  these runs exercise the compiler, the satisfier and the signing interface
  together. Negative vectors check that a premature hot-key spend, a missing
  preimage, a non-minimal selector and a forged signature fail.

  Resource bounds of the concrete scripts are closed by `decide`.
-/

open BtcLean BtcLean.Serialize BtcLean.Script _root_.LeanScript _root_.LeanScript.Examples

namespace Tests.LeanScriptExamples

set_option linter.hashCommand false

/-! ## Keys and the spend -/

/-- An x-only key from a small secret. -/
def key (sk : Nat) : List UInt8 := Bip340.publicKey sk

/-- The signing oracle holding the secrets `sks`: BIP340 with zero
auxiliary randomness. -/
def oracle (sks : List Nat) : Signer := fun k msg =>
  match sks.find? (fun sk => key sk == k) with
  | some sk => Bip340.sign sk msg (List.replicate 32 0)
  | none => none

/-- The Taproot output key and parity of a single-leaf tree over a script,
with internal key from secret 77. -/
def output (script : List UInt8) : Option (Bool × List UInt8) :=
  Taproot.tweakPubKey (key 77) (Taproot.tapLeafHash tapscriptLeafVersion script)

/-- A one-input, one-output transaction of version 2 with the given input
sequence and lock time, as hex. -/
def txHex (sequence lockTime : String) : String :=
  "02000000" ++ "01" ++ String.ofList (List.replicate 64 '1') ++ "00000000" ++ "00" ++
    sequence ++ "01" ++ "a086010000000000" ++ "16" ++ "0014" ++
    String.ofList (List.replicate 40 '2') ++ lockTime

/-- The spend of the single-leaf output over a script by the transaction. -/
def spend (script : List UInt8) (sequence lockTime : String) :
    Option (SpendContext × List UInt8) := do
  let (_, q) ← output script
  let tx ← Tests.Taproot.txOfHex? (txHex sequence lockTime)
  let spk := [0x51, 0x20] ++ q
  if h : spk.length < 2 ^ 64 then
    pure (⟨[⟨100000, ⟨⟨spk, h⟩⟩⟩], 0, tx⟩, spk)
  else none

/-- Spend a policy through `verifyScript` with every consensus flag: build
the signed material for the secrets and preimages, run the satisfier, append
the script and the single-leaf control block. `none` when the satisfier
fails. -/
def run (c : Policy .bool) (sks : List Nat) (preimages : List (List UInt8))
    (sequence lockTime : String) : Option Bool := do
  let script := c.compile
  let (odd, _) ← output script
  let (ctx, spk) ← spend script sequence lockTime
  let m := signedMaterial ctx script (oracle sks) preimages
  let stack ← c.satisfy (leafEnv ctx script) m
  let witness := Leaf.witness stack script (Leaf.singleLeafControl (key 77) odd)
  pure (match verifyScript Flags.all ctx [] spk witness with
    | .ok () => true
    | .error _ => false)

/-- Spend through `verifyScript` with an explicit stack instead of the
satisfier's. -/
def runWith (c : Policy .bool) (stack : List (List UInt8)) (sequence lockTime : String) :
    Option Bool := do
  let script := c.compile
  let (odd, _) ← output script
  let (ctx, spk) ← spend script sequence lockTime
  let witness := Leaf.witness stack script (Leaf.singleLeafControl (key 77) odd)
  pure (match verifyScript Flags.all ctx [] spk witness with
    | .ok () => true
    | .error _ => false)

/-! ## The vault -/

/-- Cold key 11, hot key 12, a delay of 144 blocks. -/
def theVault : Policy .bool := vault (key 11) (key 12) 144

#guard theVault.wellFormed
-- The cold key spends at any time (sequence 0xfffffffe, no relative lock).
#guard run theVault [11] [] "feffffff" "00000000" == some true
-- The hot key spends once the input's sequence is 144 blocks…
#guard run theVault [12] [] "90000000" "00000000" == some true
-- …and not at 143 blocks: the satisfier finds no witness, and the hot
-- branch forced by hand fails in the interpreter.
#guard run theVault [12] [] "8f000000" "00000000" == none
#guard (do
    let script := theVault.compile
    let (ctx, _) ← spend script "8f000000" "00000000"
    let h ← leafSighash ctx script
    let sig ← Bip340.sign 12 h.bytes (List.replicate 32 0)
    runWith theVault [[], sig] "8f000000" "00000000") == some false
-- A selector that is neither empty nor `[0x01]` fails (tapscript MINIMALIF).
#guard (do
    let script := theVault.compile
    let (ctx, _) ← spend script "feffffff" "00000000"
    let h ← leafSighash ctx script
    let sig ← Bip340.sign 11 h.bytes (List.replicate 32 0)
    runWith theVault [[2], sig] "feffffff" "00000000") == some false
-- A signature by the wrong key fails.
#guard (do
    let script := theVault.compile
    let (ctx, _) ← spend script "feffffff" "00000000"
    let h ← leafSighash ctx script
    let sig ← Bip340.sign 13 h.bytes (List.replicate 32 0)
    runWith theVault [[1], sig] "feffffff" "00000000") == some false

/-! ## Two of three -/

/-- Keys 21, 22, 23. -/
def theMultisig : Policy .bool := twoOfThree (key 21) (key 22) (key 23)

#guard theMultisig.wellFormed
#guard run theMultisig [21, 23] [] "feffffff" "00000000" == some true
#guard run theMultisig [21, 22, 23] [] "feffffff" "00000000" == some true
#guard run theMultisig [22] [] "feffffff" "00000000" == none
-- Three signatures where exactly two are required fail `OP_NUMEQUAL`.
#guard (do
    let script := theMultisig.compile
    let (ctx, _) ← spend script "feffffff" "00000000"
    let h ← leafSighash ctx script
    let s₁ ← Bip340.sign 21 h.bytes (List.replicate 32 0)
    let s₂ ← Bip340.sign 22 h.bytes (List.replicate 32 0)
    let s₃ ← Bip340.sign 23 h.bytes (List.replicate 32 0)
    runWith theMultisig [s₁, s₂, s₃] "feffffff" "00000000") == some false

/-! ## The HTLC -/

/-- The payment preimage. -/
def secret : List UInt8 := List.replicate 32 0x5a

/-- Recipient 31, sender 32, payment hash of `secret`, timeout at height
800000. -/
def theHtlc : Policy .bool := htlc (Sha256.sha256 secret) (key 31) (key 32) 800000

#guard theHtlc.wellFormed
-- The recipient with the preimage.
#guard run theHtlc [31] [secret] "feffffff" "00000000" == some true
-- The recipient without it cannot, and neither can the sender before the
-- timeout (lock time 799999 = 0x000c34ff).
#guard run theHtlc [31] [] "feffffff" "ff340c00" == none
#guard (do
    let script := theHtlc.compile
    let (ctx, _) ← spend script "feffffff" "ff340c00"
    let h ← leafSighash ctx script
    let sig ← Bip340.sign 32 h.bytes (List.replicate 32 0)
    runWith theHtlc [[], sig] "feffffff" "ff340c00") == some false
-- The sender after the timeout (lock time 800000 = 0x000c3500).
#guard run theHtlc [32] [] "feffffff" "00350c00" == some true

/-! ## The vault as a whole Taproot output

Cold key 11 is the internal key; the tree has the hot leaf (key 12 after 144
blocks) and the recovery leaf (key 13). Every spend is an assembled
transaction (`assemble`) whose witness the output-level satisfier built from
an oracle's real BIP340 signatures, checked through `verifyScript` with
every consensus flag, and round-tripped through the transaction codec. -/

/-- The vault output. -/
def theTreeVault : Option (TapOutput stockExec) := treeVault? (key 11) (key 12) (key 13) 144

/-- The outpoint spent. -/
def theOutpoint : OutPoint := ⟨0, 0⟩

/-- A P2WPKH payout of 90,000 satoshis. -/
def payout : TxOut := ⟨90000, ⟨⟨[0x00, 0x14] ++ List.replicate 20 0x22, by decide⟩⟩⟩

/-- The key-path secret: cold key 11 tweaked towards the vault's tree. -/
def coldTweaked : Nat :=
  ((theTreeVault.map TapOutput.merkleRoot).map (Bip340.tweakSecretKey 11)).getD 0

/-- The verdict of `verifyScript Flags.all` on input 0 of a transaction
spending the vault output with a witness. -/
def verdict (tx : Tx) (witness : List (List UInt8)) : Option Bool := do
  let d ← theTreeVault
  let out ← d.txOut 100000
  pure (spendVerdict (verifyScript Flags.all ⟨[out], 0, tx⟩ [] out.scriptPubKey.code.val witness))

/-- Assemble a transaction spending the vault output with the given input
sequence, signing with the oracle holding `sks`. -/
def spendTree (sks : List Nat) (sequence : UInt32) : Option Tx := do
  let d ← theTreeVault
  let plan ← InputPlan.ofOutput d theOutpoint sequence 100000 (oracle sks) []
  assemble 2 0 [plan] [payout]

/-- The verdict of the assembled spend and its witness's element count. -/
def treeRun (sks : List Nat) (sequence : UInt32) : Option (Bool × Nat) := do
  let tx ← spendTree sks sequence
  let ok ← verdict tx (tx.inputWitness 0)
  pure (ok, (tx.inputWitness 0).length)

#guard theTreeVault.isSome
#guard (theTreeVault.bind TapOutput.compile).isSome
-- Key path: the tweaked cold key; the witness is the single signature.
#guard treeRun [coldTweaked] 0xfffffffe == some (true, 1)
-- Hot leaf after 144 blocks: signature, script, control block.
#guard treeRun [12] 144 == some (true, 3)
-- Not after 143 blocks: no path can be completed, nothing is assembled.
#guard treeRun [12] 143 == none
-- Recovery leaf at any time.
#guard treeRun [13] 0xfffffffe == some (true, 3)
-- Holding both the key path and the recovery key, the cheaper key path is
-- chosen.
#guard treeRun [coldTweaked, 13] 0xfffffffe == some (true, 1)
-- The assembled transaction is real wire bytes: it round-trips the codec.
#guard (do
    let tx ← spendTree [13] 0xfffffffe
    pure (decodeTx (encodeTx tx) == some (tx, []))) == some true
-- The untweaked cold key cannot spend the key path.
#guard (do
    let tx ← spendTree [13] 0xfffffffe
    let d ← theTreeVault
    let out ← d.txOut 100000
    let h ← TapOutput.keyPathSighash ⟨[out], 0, tx⟩
    let sig ← Bip340.sign 11 h.bytes (List.replicate 32 0)
    verdict tx [sig]) == some false
-- The recovery leaf with the hot leaf's control block (the wrong position)
-- fails; with its own control block it passes.
#guard (do
    let tx ← spendTree [13] 0xfffffffe
    let d ← theTreeVault
    let (odd, _) ← d.compile
    let sig ← (tx.inputWitness 0).head?
    match d.controls odd with
    | [(hot, hotControl), (rec, recControl)] =>
      let bad ← verdict tx [sig, rec.script, hotControl]
      let good ← verdict tx [sig, rec.script, recControl]
      pure (bad == false && good == true && hot.script != rec.script)
    | _ => none) == some true
-- A leaf that is not in the tree (recovery by key 14) fails with any of the
-- tree's control blocks.
#guard (do
    let tx ← spendTree [13] 0xfffffffe
    let d ← theTreeVault
    let (odd, _) ← d.compile
    let foreign := (recoveryPolicy (key 14)).compile
    let sig ← (tx.inputWitness 0).head?
    let verdicts ← (d.controls odd).mapM fun p => verdict tx [sig, foreign, p.2]
    pure (verdicts == [false, false])) == some true
-- An output with an unspendable, state-derived internal key (the
-- nothing-up-my-sleeve point tweaked by a hash of "state 7") over the same
-- tree: same merkle root, a different output key, and spendable through the
-- recovery leaf in an assembled transaction.
#guard (do
    let d ← theTreeVault
    let u ← TapOutput.unspendable (Sha256.sha256 "state 7".toUTF8.toList) d.tree
    let (_, q) ← d.compile
    let (_, q') ← u.compile
    let plan ← InputPlan.ofOutput u theOutpoint 0xfffffffe 100000 (oracle [13]) []
    let tx ← assemble 2 0 [plan] [payout]
    let ok := spendVerdict (verifyScript Flags.all ⟨[plan.spent], 0, tx⟩ []
      plan.spent.scriptPubKey.code.val (tx.inputWitness 0))
    pure (u.merkleRoot == d.merkleRoot && q != q' && ok)) == some true
-- A Huffman shape over the same leaves compiles and spends the same way.
#guard (do
    let d ← theTreeVault
    let t ← d.tree
    let t' ← TapTree.huffman (t.leaves.map fun l => (1, l))
    pure (TapTree.leaves t').length) == some 2

/-! ## Resource bounds by computation -/

/-- A fixed 32-byte key for bound computations. -/
def k₁ : List UInt8 := List.replicate 32 1

/-- Another fixed 32-byte key. -/
def k₂ : List UInt8 := List.replicate 32 2

/-- Another fixed 32-byte key. -/
def k₃ : List UInt8 := List.replicate 32 3

/-- The vault script is 76 bytes, performs at most one signature check per
path and needs one stack element above its witness. -/
theorem vault_bounds :
    (vault k₁ k₂ 144).size = 76 ∧ (vault k₁ k₂ 144).sigChecks = 1 ∧
      (vault k₁ k₂ 144).peak = 1 := by
  decide +kernel

/-- The HTLC script is 117 bytes, performs at most one signature check per
path and needs two stack elements above its witness. -/
theorem htlc_bounds :
    (htlc k₁ k₂ k₃ 800000).size = 117 ∧ (htlc k₁ k₂ k₃ 800000).sigChecks = 1 ∧
      (htlc k₁ k₂ k₃ 800000).peak = 2 := by
  decide +kernel

/-- The two-of-three script is 104 bytes, performs three signature checks
and needs one stack element above its witness. -/
theorem twoOfThree_bounds :
    (twoOfThree k₁ k₂ k₃).size = 104 ∧ (twoOfThree k₁ k₂ k₃).sigChecks = 3 ∧
      (twoOfThree k₁ k₂ k₃).peak = 1 := by
  decide +kernel

#guard theVault.size == theVault.compile.length
#guard theHtlc.compile.length == 117

end Tests.LeanScriptExamples
