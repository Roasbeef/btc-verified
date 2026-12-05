import BtcLean.Script.Spend.Block
import Tests.GoldenVectors
import Tests.ScriptSpend.Harness

/-!
  # The script rule of a block on mainnet block 170

  `connectBlockScriptsRule ScriptFlagParams.mainnet 170` on block 170
  (2009-01-12), the block of the first Bitcoin payment, with the coins its
  transactions spend. Both inputs are already in the tree
  (`Tests/GoldenVectors.lean`): the block's raw bytes and the block-9
  coinbase whose only output the payment spends. Nothing is fetched.

  Block 170 has two transactions: its coinbase, and the payment, whose one
  input spends a P2PK output with an ECDSA signature. At height 170 the
  block's flags are P2SH, WITNESS and TAPROOT, so the payment's input runs
  through `verifyScript` with a real signature check.

  Cases:
  * the block with the coin the payment really spends passes;
  * the block with the payment paired with a different P2PK coin (block
    170's own coinbase output) fails, because the signature does not verify
    under that key;
  * a coin list of the wrong length for the payment fails without running a
    script, and so does a coin-list list one entry short;
  * the coinbase is skipped: its coin list is empty, under which
    `scriptCheck` rejects it, and the block still passes; giving it a coin
    list makes no difference.
-/

namespace Tests.BlockScripts

open BtcLean BtcLean.Consensus BtcLean.Script Tests.GoldenVectors Tests.ScriptSpend

set_option linter.hashCommand false

/-- Block 170, decoded from its raw bytes. -/
def block170 : Option Block := do
  let bytes ← hexBytes? block170Hex
  let (block, _) ← Serialize.Codec.decode (α := Block) bytes
  pure block

/-- The coin the payment of block 170 spends: output 0 of the block-9
coinbase. -/
def paymentCoin : Option Coin := do
  let coinbase ← hexBytes? block9CoinbaseHex >>= decodeTxExact
  (coinbase.body.outputs.val[0]?).map coinOf

/-- A P2PK coin under a different key: output 0 of block 170's own
coinbase. -/
def otherCoin : Option Coin := do
  let block ← block170
  let coinbase ← block.txs.val[0]?
  (coinbase.body.outputs.val[0]?).map coinOf

/-- The mainnet rule's verdict on block 170 at height 170, with the coin
lists built from the payment's real coin and the other coin. -/
def block170Verdict (spentCoins : Coin → Coin → List (List Coin)) : Option Bool := do
  let block ← block170
  let paid ← paymentCoin
  let other ← otherCoin
  pure ((connectBlockScriptsRule ScriptFlagParams.mainnet 170).check
    (spentCoins paid other, block))

-- Block 170's hash is neither exception hash, and its flags are P2SH,
-- WITNESS and TAPROOT.
#guard block170.map (fun block =>
  (block.header.hash != ScriptFlagParams.bip16ExceptionHash,
    block.header.hash != ScriptFlagParams.taprootExceptionHash,
    ScriptFlagParams.mainnet.blockScriptFlags 170 block.header.hash ==
      ScriptFlagParams.defaultFlags)) == some (true, true, true)

-- The block with the coin the payment really spends passes.
#guard block170Verdict (fun paid _ => [[], [paid]]) == some true

-- The payment paired with a coin under a different key fails its signature
-- check, and the block fails.
#guard block170Verdict (fun _ other => [[], [other]]) == some false

-- A coin list of the wrong length for the payment fails, and so does a list
-- with no coin list for the payment.
#guard block170Verdict (fun _ _ => [[], []]) == some false
#guard block170Verdict (fun paid _ => [[], [paid, paid]]) == some false
#guard block170Verdict (fun _ _ => [[]]) == some false

-- The coinbase is skipped. Under its empty coin list `scriptCheck` rejects
-- its input, yet the block passes; a coin list for it changes nothing.
#guard block170.map (fun block =>
  (block.txs.val.map fun tx => decide tx.Coinbase,
    block.txs.val[0]?.map fun coinbase =>
      scriptCheck (ScriptFlagParams.mainnet.blockScriptFlags 170 block.header.hash) [] 0
        coinbase)) == some ([true, false], some false)
#guard block170Verdict (fun paid _ => [[paid], [paid]]) == some true

end Tests.BlockScripts
