import BtcVerified.Script.Spend.VerifyScript
import BtcVerified.Consensus.ScriptCheck

/-!
  # The executable script judgment

  `scriptCheck flags` is the consensus layer's `ScriptCheck` parameter made
  concrete: input `i` of the transaction is verified with `verifyScript`
  against coin `i`'s scriptPubKey, with input `i`'s scriptSig and witness
  (a transaction in legacy form has no witness), and with every coin's
  output as the spent outputs BIP341 signature hashes commit to. A coin list
  whose length differs from the input count, or an index with no input or no
  coin, fails — Core's `PrecomputedTransactionData` and `CCoinsViewCache`
  never present such a spend.

  Checked claims:
  * `scriptCheck_of_length_ne`: a coin list whose length is not the input
    count fails every input.
  * `scriptCheck_of_length_le_index`: an index naming no input fails.
  * `scriptCheck_eq`: otherwise the verdict is `verifyScript` on the input's
    scriptSig, coin's scriptPubKey and input's witness.
-/

namespace BtcVerified.Script

/-- The verdict of a spend: whether it verified. -/
def spendVerdict (result : Except SpendError Unit) : Bool :=
  match result with
  | .ok () => true
  | .error _ => false

/-- The script judgment under the given consensus flags: `verifyScript` on
input `i`, spending coin `i`, with all the coins as spent outputs. -/
def scriptCheck (flags : Flags) : ScriptCheck := fun coins i tx =>
  if coins.length ≠ tx.body.inputs.val.length then false else
  match tx.body.inputs.val[i]?, coins[i]? with
  | some input, some coin =>
    spendVerdict (verifyScript flags ⟨coins.map Coin.output, i, tx⟩ input.scriptSig.code.val
      coin.output.scriptPubKey.code.val (tx.inputWitness i))
  | _, _ => false

/-- A coin list whose length is not the transaction's input count fails the
judgment for every input. -/
theorem scriptCheck_of_length_ne (flags : Flags) {coins : List Coin} {tx : Tx}
    (h : coins.length ≠ tx.body.inputs.val.length) (i : Nat) :
    scriptCheck flags coins i tx = false := by
  simp [scriptCheck, h]

/-- An index naming no input fails the judgment. -/
theorem scriptCheck_of_length_le_index (flags : Flags) (coins : List Coin) {tx : Tx} {i : Nat}
    (h : tx.body.inputs.val.length ≤ i) : scriptCheck flags coins i tx = false := by
  unfold scriptCheck
  split_ifs
  · rfl
  · rw [List.getElem?_eq_none h]

/-- When the coin list matches the inputs one for one and the index names
input `input` spending coin `coin`, the judgment is the `verifyScript`
verdict on that input's scriptSig and witness and that coin's scriptPubKey,
with every coin's output as the spent outputs. -/
theorem scriptCheck_eq (flags : Flags) {coins : List Coin} {tx : Tx} {i : Nat} {input : TxIn}
    {coin : Coin} (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin) :
    scriptCheck flags coins i tx =
      spendVerdict (verifyScript flags ⟨coins.map Coin.output, i, tx⟩ input.scriptSig.code.val
        coin.output.scriptPubKey.code.val (tx.inputWitness i)) := by
  simp [scriptCheck, hlen, hinput, hcoin]

end BtcVerified.Script
