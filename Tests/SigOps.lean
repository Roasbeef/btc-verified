import Tests.GoldenVectors
import Tests.ScriptSpend.Harness

/-!
  # Signature-operation counting vectors

  1. Bitcoin Core v28.0 `src/test/sigopcount_tests.cpp`, transcribed case by
     case: every `GetSigOpCount` check of the `GetSigOpCount` test and every
     `GetTransactionSigOpCost` check of the `GetTxSigOpCost` test, with the
     same scripts and the same transaction shapes (`BuildTxs`: a crediting
     transaction with a null-prevout input and one output, a spending
     transaction with one input and one empty output). Core draws random
     keys; any 33 bytes serve here, since counting reads no key. Hashes are
     the real HASH160 and SHA-256 of the scripts.
  2. Edge cases of the scan: truncated pushes, the previous-opcode rule and
     the starting `OP_INVALIDOPCODE`.
  3. Real mainnet data already embedded in `Tests/GoldenVectors.lean`:
     block 170 with the block-9 coin its payment spends, the SegWit
     activation coinbase, and the first SegWit spend with the P2SH output it
     spends (`a914 2928f43a…3339 87`, output 1 of `42f7d054…d440`).

  Every expected value was also computed by a separate Python transcription
  of Core's C++ (`GetScriptOp`, `GetSigOpCount`, `CountWitnessSigOps`,
  `GetTransactionSigOpCost`); the values agree. For the mainnet
  transactions the costs also equal the `sigops` field mempool.space
  reports (12 for block 170 in total, 1 for the first SegWit spend, 4 for
  the activation coinbase).
-/

namespace Tests.SigOps

open BtcLean BtcLean.Script Tests.GoldenVectors Tests.ScriptSpend

set_option linter.hashCommand false

/-! ## `GetSigOpCount` (`sigopcount_tests.cpp:31-66`) -/

/-- `uint160 dummy`: twenty zero bytes. -/
def dummy : List UInt8 := List.replicate 20 0

/-- `GetScriptForDestination(ScriptHash(s))`: `OP_HASH160 <HASH160(s)>
OP_EQUAL`. -/
def payToScriptHash (s : List UInt8) : List UInt8 := [0xa9, 0x14] ++ Hash160.hash160 s ++ [0x87]

/-- `OP_1 <dummy> <dummy> OP_2 OP_CHECKMULTISIG`. -/
def s1 : List UInt8 := [0x51] ++ pushEncoding dummy ++ pushEncoding dummy ++ [0x52, 0xae]

/-- `s1` followed by `OP_IF OP_CHECKSIG OP_ENDIF`. -/
def s1Extended : List UInt8 := s1 ++ [0x63, 0xac, 0x68]

/-- Three 33-byte stand-ins for Core's random public keys. -/
def keys : List (List UInt8) :=
  [0x02 :: List.replicate 32 0x11, 0x03 :: List.replicate 32 0x22, 0x02 :: List.replicate 32 0x33]

/-- `GetScriptForMultisig(1, keys)`. -/
def s2 : List UInt8 := multiSigScript 1 keys

#guard sigOpCount false [] == 0
#guard sigOpCount true [] == 0
#guard sigOpCount true s1 == 2
#guard sigOpCount true s1Extended == 3
#guard sigOpCount false s1Extended == 21
#guard payToScriptHashSigOpCount (payToScriptHash s1Extended)
  ([0x00] ++ pushEncoding s1Extended) == 3
#guard s2 == [0x51] ++ (keys.map pushEncoding).flatten ++ [0x53, 0xae]
#guard sigOpCount true s2 == 3
#guard sigOpCount false s2 == 20
#guard sigOpCount true (payToScriptHash s2) == 0
#guard sigOpCount false (payToScriptHash s2) == 0
-- `s2` is 105 bytes, so its push is `OP_PUSHDATA1`.
#guard (pushEncoding s2).take 2 == [0x4c, 105]
#guard payToScriptHashSigOpCount (payToScriptHash s2)
  ([0x51] ++ pushEncoding dummy ++ pushEncoding dummy ++ pushEncoding s2) == 3

/-! ## `GetTransactionSigOpCost` (`sigopcount_tests.cpp:107-232`) -/

/-- Core's default flags in the test: `SCRIPT_VERIFY_WITNESS |
SCRIPT_VERIFY_P2SH`. -/
def testFlags : Flags := { Flags.none with p2sh := true, witness := true }

/-- The same flags without `SCRIPT_VERIFY_WITNESS`. -/
def testFlagsNoWitness : Flags := { testFlags with witness := false }

/-- Core's `BuildTxs` crediting transaction: version 1, one input with the
null prevout and an empty scriptSig, one output of value 1. -/
def creationTx (scriptPubKey : List UInt8) : Option Tx :=
  decodeTxExact (serializeTx 1 [(List.replicate 32 0 ++ le 4 0xffffffff, [], 0xffffffff)]
    (le 8 1 ++ prefixed scriptPubKey) 1 [[]] 0)

/-- `GetTransactionSigOpCost` of `BuildTxs`' spending transaction, spending
output 0 of the crediting transaction. -/
def spendingCost (flags : Flags) (scriptPubKey scriptSig : List UInt8)
    (witness : List (List UInt8)) : Option Nat := do
  let credit ← creationTx scriptPubKey
  let spend ← spendingTx credit scriptSig witness 1
  let output ← credit.body.outputs.val.head?
  return spend.sigOpCost flags [coinOf output]

/-- `GetTransactionSigOpCost` of the crediting transaction itself, a
coinbase. -/
def creationCost (flags : Flags) (scriptPubKey : List UInt8) : Option Nat :=
  (creationTx scriptPubKey).map (Tx.sigOpCost flags [])

/-- A 33-byte stand-in for Core's random public key. -/
def pubkey : List UInt8 := 0x02 :: List.replicate 32 0x5a

/-- `1 <pubkey> <pubkey> 2 OP_CHECKMULTISIGVERIFY`. -/
def multiSigVerify : List UInt8 :=
  [0x51] ++ pushEncoding pubkey ++ pushEncoding pubkey ++ [0x52, 0xaf]

/-- `GetScriptForDestination(WitnessV0KeyHash(pubkey))`. -/
def payToWitnessKeyHash : List UInt8 := [0x00, 0x14] ++ Hash160.hash160 pubkey

/-- `GetScriptForDestination(WitnessV0ScriptHash(multiSigVerify))`. -/
def payToWitnessScriptHash : List UInt8 := [0x00, 0x20] ++ Sha256.sha256 multiSigVerify

-- Multisig script (legacy counting).
#guard spendingCost testFlags multiSigVerify [0x00, 0x00] [] == some 0
#guard creationCost testFlags multiSigVerify == some (20 * 4)
-- Multisig nested in P2SH.
#guard spendingCost testFlags (payToScriptHash multiSigVerify)
  ([0x00, 0x00] ++ pushEncoding multiSigVerify) [] == some (2 * 4)
-- P2WPKH witness program.
#guard spendingCost testFlags payToWitnessKeyHash [] [[], []] == some 1
#guard spendingCost testFlagsNoWitness payToWitnessKeyHash [] [[], []] == some 0
-- Witness version 1 (first byte `0x51`): cost 0.
#guard spendingCost testFlags (0x51 :: payToWitnessKeyHash.tail) [] [[], []] == some 0
-- The same input with a null prevout makes a coinbase: its witness is not counted.
#guard (decodeTxExact (serializeTx 1 [(List.replicate 32 0 ++ le 4 0xffffffff, [], 0xffffffff)]
  (le 8 1 ++ prefixed []) 1 [[[], []]] 0)).map
    (Tx.sigOpCost testFlags [coinOf ⟨1, ⟨⟨payToWitnessKeyHash, by decide⟩⟩⟩]) == some 0
-- P2WPKH nested in P2SH.
#guard spendingCost testFlags (payToScriptHash payToWitnessKeyHash)
  (pushEncoding payToWitnessKeyHash) [[], []] == some 1
-- P2WSH witness program.
#guard spendingCost testFlags payToWitnessScriptHash [] [[], [], multiSigVerify] == some 2
#guard spendingCost testFlagsNoWitness payToWitnessScriptHash [] [[], [], multiSigVerify]
  == some 0
-- P2WSH nested in P2SH.
#guard spendingCost testFlags (payToScriptHash payToWitnessScriptHash)
  (pushEncoding payToWitnessScriptHash) [[], [], multiSigVerify] == some 2

/-! ## Edge cases of the scan -/

-- The count so far is kept at a truncated push: `OP_CHECKSIG OP_PUSHDATA1`.
#guard sigOpCount true [0xac, 0x4c] == 1
-- A truncated direct push hides the `OP_CHECKSIG` bytes it would cover.
#guard sigOpCount true [0x05, 0xac, 0xac] == 0
-- A leading `OP_CHECKMULTISIG` follows `OP_INVALIDOPCODE`: 20.
#guard sigOpCount true [0xae] == 20
-- `OP_16` before it counts 16; `OP_0` and `OP_1NEGATE` are outside `OP_1..OP_16`.
#guard sigOpCount true [0x60, 0xae] == 16
#guard sigOpCount true [0x00, 0xae] == 20
#guard sigOpCount true [0x4f, 0xaf] == 20
-- Only the immediately preceding opcode counts.
#guard sigOpCount true [0x52, 0x61, 0xae] == 20
-- Unexecuted branches and bytes after `OP_RETURN` are counted.
#guard sigOpCount true [0x00, 0x63, 0xac, 0x68, 0x6a, 0xad] == 2
-- A redeem script left by a scriptSig ending in a small-integer push is empty.
#guard payToScriptHashSigOpCount (payToScriptHash []) ([0x01, 0xac, 0x51]) == 0
-- A scriptSig that is not push-only gives 0 for a P2SH output.
#guard payToScriptHashSigOpCount (payToScriptHash [0xac]) ([0x01, 0xac, 0x61]) == 0
#guard payToScriptHashSigOpCount (payToScriptHash [0xac]) (pushEncoding [0xac]) == 1

/-! ## Mainnet data -/

/-- A coin for a spent output; the provenance is irrelevant to counting. -/
def outputCoin (tx : Tx) (vout : Nat) : Option Coin :=
  (tx.body.outputs.val[vout]?).map coinOf

/-- Block 170: the coinbase pays to a P2PK output (1), the first payment's
two P2PK outputs count 2 and its scriptSig 0; the payment spends the
block-9 coinbase's P2PK output. Total cost 12 under every flag set, the
legacy count 3 under the `CheckBlock` rule. -/
def block170Costs (flags : Flags) : Option (List Nat × Nat × Bool × Bool) := do
  let bytes ← hexBytes? block170Hex
  let (block, _) ← Serialize.Codec.decode (α := Block) bytes
  let block9 ← hexBytes? block9CoinbaseHex >>= decodeTxExact
  let coin ← outputCoin block9 0
  let spent := [[], [coin]]
  return (block.txs.val.map Tx.legacySigOpCount,
    Consensus.blockSigOpCost (coreSigOpCost flags) spent block.txs.val,
    (Consensus.blockSigOpCostRule (coreSigOpCost flags)).check (spent, block.txs.val),
    (Consensus.legacySigOpCountRule Tx.legacySigOpCount).check block.txs.val)

#guard block170Costs Flags.none == some ([1, 2], 12, true, true)
#guard block170Costs Flags.all == some ([1, 2], 12, true, true)

-- The SegWit activation coinbase: its P2PKH output counts 1; its scriptSig
-- (pool data read as opcodes) and its commitment output count 0; cost 4.
#guard ((hexBytes? segwitCoinbaseHex >>= decodeTxExact).map fun tx =>
  (tx.legacySigOpCount, tx.sigOpCost Flags.all [])) == some (1, 4)

/-- The output the first SegWit spend spends: output 1 of `42f7d054…d440`,
`OP_HASH160 <2928f43a…3339> OP_EQUAL` (from blockstream.info). -/
def firstSegwitSpendCoin : Coin :=
  let hash := hex "2928f43af18d2d60e8a843540d8086b305341339"
  coinOf ⟨100200000, ⟨⟨[0xa9, 0x14] ++ hash ++ [0x87], by decide⟩⟩⟩

-- Its scriptSig pushes the P2WPKH redeem script whose HASH160 that output
-- commits to; the spend costs 1 (the witness count of the nested P2WPKH),
-- 0 without WITNESS, and the redeem script's legacy and P2SH counts are 0.
#guard (hexBytes? firstSegwitSpendHex >>= decodeTxExact).map (fun tx =>
  (tx.body.inputs.val.map fun input =>
      payToScriptHash ((pushOnlyLastData input.scriptSig.code.val []).getD []) ==
        firstSegwitSpendCoin.output.scriptPubKey.code.val,
    tx.legacySigOpCount, tx.payToScriptHashSigOpCount [firstSegwitSpendCoin],
    tx.sigOpCost Flags.all [firstSegwitSpendCoin],
    tx.sigOpCost testFlagsNoWitness [firstSegwitSpendCoin]))
  == some ([true], 0, 0, 1, 0)

end Tests.SigOps
