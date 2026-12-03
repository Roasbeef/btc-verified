import Tests.ScriptSpend.Harness
import BtcLean.Script.Spend.SpendQueries

/-!
  # The queries a whole spend asks

  `verifyScriptQueries` and `scriptCheckQueries`
  (`BtcLean/Script/Spend/SpendQueries.lean`) list the checks a spend asks
  of its transaction. That each listed query is one the rule really asks is
  by construction, not a theorem; these cases pin the list down for one
  spend of every kind the rule covers (bare legacy, P2SH, P2WPKH, P2WSH,
  P2SH-wrapped P2WPKH and P2WSH, the Taproot key path with and without an
  annex, a tapscript leaf), for spends that ask nothing, for a list that
  depends on the answers, and through `scriptCheck` on a real transaction.

  Most cases use `testChecker`, a stand-in whose answers are easy to
  arrange: an ECDSA signature verifies when it equals the key, a Schnorr
  signature when its first 32 bytes are the key. The flags are every
  consensus flag but DERSIG, so that short ECDSA signatures reach the
  checker.
-/

namespace Tests.ScriptSpendQueries

open BtcLean BtcLean.Script Tests.ScriptSpend

set_option linter.hashCommand false

/-- Every consensus flag but DERSIG. -/
def testFlags : Flags := { Flags.all with derSig := false }

/-- ECDSA accepts a signature equal to the key; Schnorr accepts a signature
whose first 32 bytes are the key; every lock time and sequence passes. -/
def testChecker : SpendChecker where
  checkEcdsa sig pubkey _ _ := sig == pubkey
  checkSchnorr _ _ sig pubkey := if sig.take 32 == pubkey then .ok () else .error .schnorrSig
  checkLockTime _ := true
  checkSequence _ := true

/-- Rejects every signature, lock time and sequence. -/
def rejectChecker : SpendChecker :=
  ⟨fun _ _ _ _ => false, fun _ _ _ _ => .error .schnorrSig, fun _ => false, fun _ => false⟩

/-- The queries of a spend under the test flags. -/
def spendQueries (sc : SpendChecker) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) (flags : Flags := testFlags) : List SpendQuery :=
  verifyScriptQueries flags sc scriptSig scriptPubKey witness

/-- Core's result name for a spend under the test flags. -/
def spendResult (sc : SpendChecker) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) (flags : Flags := testFlags) : String :=
  resultName (verifyScriptBy flags sc scriptSig scriptPubKey witness)

/-- The P2SH scriptPubKey of a redeem script. -/
def payToScriptHash (redeemScript : List UInt8) : List UInt8 :=
  [0xa9, 0x14] ++ Hash160.hash160 redeemScript ++ [0x87]

/-! ## Legacy and P2SH -/

/-- A two-byte key, so its push is a direct push. -/
def key : List UInt8 := [7, 7]

/-- `<key> OP_CHECKSIG`. -/
def checkSigScript : List UInt8 := pushEncoding key ++ [0xac]

-- Bare: one ECDSA query; the script code has the signature's push deleted.
#guard spendQueries testChecker (pushEncoding key) checkSigScript [] ==
  [.ecdsa key key [0xac] .base]
#guard spendResult testChecker (pushEncoding key) checkSigScript [] == "OK"
#guard spendQueries rejectChecker (pushEncoding key) checkSigScript [] ==
  [.ecdsa key key [0xac] .base]
#guard spendResult rejectChecker (pushEncoding key) checkSigScript [] == "EVAL_FALSE"
-- The list depends on the answers: a failed CHECKSIGVERIFY ends the run
-- before the second check.
#guard (spendQueries testChecker (pushEncoding key)
  (pushEncoding key ++ [0xad] ++ pushEncoding [8, 8] ++ pushEncoding [8, 8] ++ [0xac]) []).length
  == 2
#guard (spendQueries rejectChecker (pushEncoding key)
  (pushEncoding key ++ [0xad] ++ pushEncoding [8, 8] ++ pushEncoding [8, 8] ++ [0xac]) []).length
  == 1
-- P2SH: the scriptSig and scriptPubKey runs ask nothing; the redeem script
-- asks one ECDSA query.
#guard spendQueries testChecker (pushEncoding key ++ pushEncoding checkSigScript)
  (payToScriptHash checkSigScript) [] == [.ecdsa key key [0xac] .base]
#guard spendResult testChecker (pushEncoding key ++ pushEncoding checkSigScript)
  (payToScriptHash checkSigScript) [] == "OK"
-- A redeem script that does not match the hash fails the legacy rule, so the
-- P2SH step is never reached.
#guard spendQueries testChecker (pushEncoding key ++ pushEncoding (checkSigScript ++ [0x51]))
  (payToScriptHash checkSigScript) [] == []
#guard spendResult testChecker (pushEncoding key ++ pushEncoding (checkSigScript ++ [0x51]))
  (payToScriptHash checkSigScript) [] == "EVAL_FALSE"
-- Without P2SH the redeem script never runs.
#guard spendQueries testChecker (pushEncoding key ++ pushEncoding checkSigScript)
  (payToScriptHash checkSigScript) [] (flags := { testFlags with p2sh := false }) == []
#guard spendResult testChecker (pushEncoding key ++ pushEncoding checkSigScript)
  (payToScriptHash checkSigScript) [] (flags := { testFlags with p2sh := false }) == "OK"

/-! ## Witness version 0 -/

/-- A 33-byte key. -/
def witnessKey : List UInt8 := List.replicate 33 2

/-- The P2WPKH program of `witnessKey`. -/
def keyHashProgram : List UInt8 := Hash160.hash160 witnessKey

/-- The P2WPKH scriptPubKey of `witnessKey`. -/
def keyHashOutput : List UInt8 := [0x00, 0x14] ++ keyHashProgram

/-- The P2WSH scriptPubKey of `checkSigScript`. -/
def scriptHashOutput : List UInt8 := [0x00, 0x20] ++ Sha256.sha256 checkSigScript

/-- The one query of a P2WPKH spend of `witnessKey` signed with
`witnessKey`. -/
def keyHashQuery : SpendQuery :=
  .ecdsa witnessKey witnessKey (payToWitnessKeyHashScript keyHashProgram) .witnessV0

-- P2WPKH: one ECDSA query under the implied script, no FindAndDelete.
#guard spendQueries testChecker [] keyHashOutput [witnessKey, witnessKey] == [keyHashQuery]
#guard spendResult testChecker [] keyHashOutput [witnessKey, witnessKey] == "OK"
-- A P2WPKH witness of the wrong size asks nothing.
#guard spendQueries testChecker [] keyHashOutput [witnessKey] == []
-- A non-empty scriptSig on a native witness program asks nothing of it.
#guard spendQueries testChecker [0x51] keyHashOutput [witnessKey, witnessKey] == []
#guard spendResult testChecker [0x51] keyHashOutput [witnessKey, witnessKey] ==
  "WITNESS_MALLEATED"
-- P2WSH: one ECDSA query with the whole witness script as script code.
#guard spendQueries testChecker [] scriptHashOutput [key, checkSigScript] ==
  [.ecdsa key key checkSigScript .witnessV0]
#guard spendResult testChecker [] scriptHashOutput [key, checkSigScript] == "OK"
-- A witness script that does not match the program asks nothing.
#guard spendQueries testChecker [] scriptHashOutput [key, checkSigScript ++ [0x51]] == []
-- Without WITNESS the program is never run.
#guard spendQueries testChecker [] keyHashOutput [witnessKey, witnessKey]
  (flags := { testFlags with witness := false }) == []
#guard spendResult testChecker [] keyHashOutput [witnessKey, witnessKey]
  (flags := { testFlags with witness := false }) == "OK"
-- P2SH-wrapped P2WPKH and P2WSH: the redeem script asks nothing, the
-- program asks as a native one does.
#guard spendQueries testChecker (pushEncoding keyHashOutput) (payToScriptHash keyHashOutput)
  [witnessKey, witnessKey] == [keyHashQuery]
#guard spendResult testChecker (pushEncoding keyHashOutput) (payToScriptHash keyHashOutput)
  [witnessKey, witnessKey] == "OK"
#guard spendQueries testChecker (pushEncoding scriptHashOutput)
  (payToScriptHash scriptHashOutput) [key, checkSigScript] ==
  [.ecdsa key key checkSigScript .witnessV0]

/-! ## Taproot -/

/-- A 32-byte output key for key-path spends. -/
def outputKey : List UInt8 := List.replicate 32 3

/-- A key-path signature `testChecker` accepts under `outputKey`. -/
def keyPathSig : List UInt8 := outputKey ++ List.replicate 32 0

/-- An annex. -/
def annex : List UInt8 := [0x50, 1]

-- Key path: one Schnorr query with no extension, with the annex when there
-- is one.
#guard spendQueries testChecker [] ([0x51, 0x20] ++ outputKey) [keyPathSig] ==
  [.schnorr none none keyPathSig outputKey]
#guard spendResult testChecker [] ([0x51, 0x20] ++ outputKey) [keyPathSig] == "OK"
#guard spendQueries testChecker [] ([0x51, 0x20] ++ outputKey) [keyPathSig, annex] ==
  [.schnorr (some annex) none keyPathSig outputKey]
#guard spendResult rejectChecker [] ([0x51, 0x20] ++ outputKey) [keyPathSig] == "SCHNORR_SIG"
-- Without TAPROOT a version 1 program asks nothing.
#guard spendQueries testChecker [] ([0x51, 0x20] ++ outputKey) [keyPathSig]
  (flags := { testFlags with taproot := false }) == []
#guard spendResult testChecker [] ([0x51, 0x20] ++ outputKey) [keyPathSig]
  (flags := { testFlags with taproot := false }) == "OK"
-- A P2SH-wrapped version 1 program asks nothing.
#guard spendQueries testChecker (pushEncoding ([0x51, 0x20] ++ outputKey))
  (payToScriptHash ([0x51, 0x20] ++ outputKey)) [keyPathSig] == []
#guard spendResult testChecker (pushEncoding ([0x51, 0x20] ++ outputKey))
  (payToScriptHash ([0x51, 0x20] ++ outputKey)) [keyPathSig] == "OK"

/-- The x-only generator, a key that lifts. -/
def generatorKey : List UInt8 :=
  hex "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"

/-- The leaf `<generatorKey> OP_CHECKSIG`. -/
def checkSigLeaf : List UInt8 := [0x20] ++ generatorKey ++ [0xac]

/-- The output key and control block of the single-leaf tree over
`checkSigLeaf` with `generatorKey` as internal key. -/
def checkSigLeafOutput : Option (List UInt8 × List UInt8) :=
  (Taproot.tweakPubKey generatorKey (tapleafHash tapscriptLeafVersion checkSigLeaf).bytes).map
    fun (odd, outputKey) =>
      (outputKey, (tapscriptLeafVersion ||| (if odd then 1 else 0)) :: generatorKey)

/-- A tapscript signature `testChecker` accepts under `generatorKey`. -/
def leafSig : List UInt8 := generatorKey ++ List.replicate 32 0

/-- The queries and result of spending `checkSigLeaf` with a witness built
from its control block. -/
def leafSpend (sc : SpendChecker) (witness : List UInt8 → List (List UInt8)) :
    Option (List SpendQuery × String) :=
  checkSigLeafOutput.map fun (output, control) =>
    (spendQueries sc [] ([0x51, 0x20] ++ output) (witness control),
      spendResult sc [] ([0x51, 0x20] ++ output) (witness control))

/-- The Schnorr query `checkSigLeaf` asks with an annex. -/
def leafQuery (annex : Option (List UInt8)) : SpendQuery :=
  .schnorr annex
    (some { tapleafHash := tapleafHash tapscriptLeafVersion checkSigLeaf,
            codeSeparatorPosition := 0xffffffff })
    leafSig generatorKey

-- Tapscript: one Schnorr query with the leaf's extension, and the annex when
-- there is one.
#guard leafSpend testChecker (fun control => [leafSig, checkSigLeaf, control]) ==
  some ([leafQuery none], "OK")
#guard leafSpend testChecker (fun control => [leafSig, checkSigLeaf, control, annex]) ==
  some ([leafQuery (some annex)], "OK")
#guard leafSpend rejectChecker (fun control => [leafSig, checkSigLeaf, control]) ==
  some ([leafQuery none], "SCHNORR_SIG")
-- An empty signature pushes false without asking.
#guard leafSpend testChecker (fun control => [[], checkSigLeaf, control]) ==
  some ([], "EVAL_FALSE")
-- A control block that does not commit to the leaf asks nothing.
#guard leafSpend testChecker (fun control => [leafSig, checkSigLeaf ++ [0x51], control]) ==
  some ([], "WITNESS_PROGRAM_MISMATCH")

/-! ## `scriptCheck` on a transaction -/

/-- The crediting and spending transactions of a P2WPKH spend of
`witnessKey`, and the coin the spend spends. -/
def keyHashSpend : Option (Tx × List Coin) := do
  let credit ← creditingTx keyHashOutput 1000
  let spend ← spendingTx credit [] [witnessKey, witnessKey] 1000
  let output ← credit.body.outputs.val[0]?
  pure (spend, [⟨output, ⟨1, false⟩⟩])

-- Input 0 asks what its `verifyScript` asks; an index naming no input and a
-- coin list of the wrong length ask nothing.
#guard (keyHashSpend.map fun (tx, coins) =>
  (scriptCheckQueries testFlags testChecker coins 0 tx,
    scriptCheckQueries testFlags testChecker coins 1 tx,
    scriptCheckQueries testFlags testChecker [] 0 tx,
    scriptCheckBy testFlags testChecker coins 0 tx)) ==
  some ([keyHashQuery], [], [], true)
-- Under the transaction's own checks the same query is asked, and the
-- signature (the key's bytes) does not verify.
#guard (keyHashSpend.map fun (tx, coins) =>
  (scriptCheckQueries testFlags (SpendContext.spendChecker ⟨coins.map Coin.output, 0, tx⟩)
      coins 0 tx,
    scriptCheck testFlags coins 0 tx)) ==
  some ([keyHashQuery], false)

end Tests.ScriptSpendQueries
