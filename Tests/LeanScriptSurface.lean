import LeanScript
import BtcLean.Script.Spend

/-!
  # LeanScript's surface syntax

  Checks that the surface syntax elaborates to exactly the core terms, and
  that the generated satisfiers, plans and reader views work:

  * requirement lists (`requires a, b, c`) are the nested `andThen` with
    `verify` inserted where a hand-written term has it;
  * `policy` definitions are the hand-written `orIf` terms of
    `LeanScript/Examples/`;
  * `taproot` definitions build the outputs `TapOutput` describes by hand,
    with one leaf per branch;
  * the branch satisfiers and branch plans spend through the chosen branch;
  * `#explain` and `#script` print the expected text.

  Every example in the book's chapters on the surface syntax is copied
  from this file.
-/

open BtcLean BtcLean.Script _root_.LeanScript

namespace Tests.LeanScriptSurface

set_option linter.hashCommand false

/-! ## Requirement lists -/

/-- A preimage then a signature: the claim path of an HTLC. -/
def claimPath (payment recipient : List UInt8) : Policy .bool :=
  requires sha256 payment, sig recipient

example (payment recipient : List UInt8) :
    claimPath payment recipient =
      .andThen (.verify (Policy.sha256 payment)) (Policy.pk recipient) := rfl

-- A `.verify` requirement (a time lock) needs no `verify`.
example (timeout : Nat) (sender : List UInt8) :
    (requires after timeout, sig sender : Policy .bool) =
      .andThen (Policy.after timeout) (Policy.pk sender) := rfl

-- The result has the shape of the last requirement.
example (key : List UInt8) (delay : Nat) :
    (requires sig key, older delay : Policy .verify) =
      .andThen (.verify (Policy.pk key)) (Policy.older delay) := rfl

-- Three requirements nest to the right; `multi` is `thresh`; any `Policy`
-- term is a requirement.
example (a b c digest : List UInt8) :
    (requires multi 2 [a, b, c], hash160 digest, Policy.ripemd160 digest : Policy .bool) =
      .andThen (.verify (Policy.thresh 2 [a, b, c]))
        (.andThen (.verify (Policy.hash160 digest)) (Policy.ripemd160 digest)) := rfl

-- The aliases are replaced by the constructors they name, so the elaborated
-- term mentions only the core vocabulary.
/--
info: def Tests.LeanScriptSurface.claimPath : List UInt8 → List UInt8 → Policy Out.bool :=
fun payment recipient => (Cond.verify (Policy.sha256 payment)).andThen (Policy.pk recipient)
-/
#guard_msgs in
#print claimPath

/-! ## The `policy` command -/

policy htlc (payment recipient sender : List UInt8) (timeout : Nat) where
  | claim  => sha256 payment, sig recipient
  | refund => after timeout, sig sender

-- The same term as the hand-written core form.
example (payment recipient sender : List UInt8) (timeout : Nat) :
    htlc payment recipient sender timeout =
      .orIf (.andThen (.verify (Policy.sha256 payment)) (Policy.pk recipient))
        (.andThen (Policy.after timeout) (Policy.pk sender)) := rfl

-- The generated branch type and branch function.
example : [htlc.Branch.claim, htlc.Branch.refund].length = 2 := rfl
example (payment recipient sender : List UInt8) (timeout : Nat) :
    htlc.branch payment recipient sender timeout .refund =
      .andThen (Policy.after timeout) (Policy.pk sender) := rfl

policy vault (cold hot : List UInt8) (delay : Nat) where
  | cold => sig cold
  | hot  => older delay, sig hot

example (cold hot : List UInt8) (delay : Nat) :
    vault cold hot delay =
      .orIf (Policy.pk cold) (.andThen (Policy.older delay) (Policy.pk hot)) := rfl

-- Three branches nest to the right; a branch ending in a `.verify`
-- requirement is cast to `.bool`.
policy recover (a b : List UInt8) (delay : Nat) where
  | first  => sig a
  | second => sig b
  | late   => older delay

example (a b : List UInt8) (delay : Nat) :
    recover a b delay =
      .orIf (Policy.pk a) (.orIf (Policy.pk b) (.cast (Policy.older delay))) := rfl

-- A single branch is the branch itself.
policy twoOfThree (a b c : List UInt8) where
  | signed => multi 2 [a, b, c]

example (a b c : List UInt8) : twoOfThree a b c = Policy.thresh 2 [a, b, c] := rfl

-- Byte-level agreement with the examples, on concrete keys.
/-- A test key: 32 bytes of 1. -/
def k₁ : List UInt8 := List.replicate 32 1
/-- A test key: 32 bytes of 2. -/
def k₂ : List UInt8 := List.replicate 32 2
/-- A test key: 32 bytes of 3. -/
def k₃ : List UInt8 := List.replicate 32 3

#guard (htlc k₁ k₂ k₃ 800000).compile ==
  (Examples.htlc k₁ k₂ k₃ 800000).compile
#guard (vault k₁ k₂ 144).compile == (Examples.vault k₁ k₂ 144).compile
#guard (twoOfThree k₁ k₂ k₃).compile == (Examples.twoOfThree k₁ k₂ k₃).compile

/-! ## The `taproot` command -/

taproot htlcOut (payment recipient sender : List UInt8) (timeout : Nat) where
  key := unspendable
  | claim  => sha256 payment, sig recipient
  | refund => after timeout, sig sender

-- One leaf per branch, in order, under the unspendable key.
#guard (htlcOut k₁ k₂ k₃ 800000).map TapOutput.internalKey == some TapOutput.numsKey
#guard ((htlcOut k₁ k₂ k₃ 800000).map fun d => d.leaves.map LeafSpec.script) ==
  some [(htlc.branch k₁ k₂ k₃ 800000 .claim).compile,
    (htlc.branch k₁ k₂ k₃ 800000 .refund).compile]
-- A branch that is not well formed (a 3-byte key) gives no output.
#guard (htlcOut k₁ [1, 2, 3] k₃ 800000).isNone

-- A given key, and a leaf holding a whole policy.
taproot vaultOut (cold hot recovery : List UInt8) (delay : Nat) where
  key := cold
  | spend   => vault cold hot delay
  | recover => sig recovery

#guard ((vaultOut k₁ k₂ k₃ 144).map TapOutput.internalKey) == some k₁
#guard ((vaultOut k₁ k₂ k₃ 144).map fun d => d.leaves.map LeafSpec.script) ==
  some [(vault k₁ k₂ 144).compile, (Policy.pk k₃).compile]

/-! ## Branch satisfiers and branch plans -/

/-- An x-only key from a small secret. -/
def key (sk : Nat) : List UInt8 := Bip340.publicKey sk

/-- The signing oracle holding the secrets `sks`. -/
def oracle (sks : List Nat) : Signer := fun k msg =>
  match sks.find? (fun sk => key sk == k) with
  | some sk => Bip340.sign sk msg (List.replicate 32 0)
  | none => none

/-- A preimage. -/
def secret : List UInt8 := List.replicate 32 0x5a

/-- The HTLC output of the tests: unspendable key path, two leaves. -/
def theOut : Option (TapOutput stockExec) :=
  htlcOut (Sha256.sha256 secret) (key 31) (key 32) 800000

/-- The outpoint spent. -/
def theOutpoint : OutPoint := ⟨0, 0⟩

/-- A P2WPKH payout of 90,000 satoshis. -/
def payout : TxOut := ⟨90000, ⟨⟨[0x00, 0x14] ++ List.replicate 20 0x22, by decide⟩⟩⟩

/-- Spend the HTLC output through one branch, with the given signers,
secrets and lock time, and check the assembled input with every consensus
flag. -/
def spendBy (br : htlcOut.Branch) (sks : List Nat) (secrets : List (List UInt8))
    (lockTime : UInt32) : Option Bool := do
  let d ← theOut
  let plan ← htlcOut.plan (Sha256.sha256 secret) (key 31) (key 32) 800000 br theOutpoint
    0xfffffffe 100000 (oracle sks) secrets
  let tx ← assemble 2 lockTime [plan] [payout]
  let out ← d.txOut 100000
  pure (spendVerdict
    (verifyScript Flags.all ⟨[out], 0, tx⟩ [] out.scriptPubKey.code.val (tx.inputWitness 0)))

#guard spendBy .claim [31] [secret] 0 == some true
#guard spendBy .claim [31] [] 0 == none
#guard spendBy .refund [32] [] 800000 == some true
#guard spendBy .refund [32] [] 799999 == none
-- The recipient's signature does not open the refund leaf.
#guard spendBy .refund [31] [secret] 800000 == none

/-! ## Reader views -/

/--
info: claim: reveal the SHA-256 preimage of payment; recipient signs
refund: the lock time is at least timeout; sender signs
-/
#guard_msgs in
#explain htlc

/--
info: script: OP_IF OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <payment> OP_EQUAL OP_VERIFY <recipient> OP_CHECKSIG OP_ELSE <timeout> OP_CHECKLOCKTIMEVERIFY OP_DROP <sender> OP_CHECKSIG OP_ENDIF
branch claim: OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <payment> OP_EQUAL OP_VERIFY <recipient> OP_CHECKSIG
branch refund: <timeout> OP_CHECKLOCKTIMEVERIFY OP_DROP <sender> OP_CHECKSIG
-/
#guard_msgs in
#script htlc

/--
info: key path: none: the internal key is the unspendable point H
claim: reveal the SHA-256 preimage of payment; recipient signs
refund: the lock time is at least timeout; sender signs
-/
#guard_msgs in
#explain htlcOut

/--
info: key: unspendable
leaf claim: OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <payment> OP_EQUAL OP_VERIFY <recipient> OP_CHECKSIG
leaf refund: <timeout> OP_CHECKLOCKTIMEVERIFY OP_DROP <sender> OP_CHECKSIG
-/
#guard_msgs in
#script htlcOut

/--
info: cold: cold signs
hot: the input's relative lock time is at least delay; hot signs
-/
#guard_msgs in
#explain vault

/--
info: script: OP_IF <cold> OP_CHECKSIG OP_ELSE <delay> OP_CHECKSEQUENCEVERIFY OP_DROP <hot> OP_CHECKSIG OP_ENDIF
branch cold: <cold> OP_CHECKSIG
branch hot: <delay> OP_CHECKSEQUENCEVERIFY OP_DROP <hot> OP_CHECKSIG
-/
#guard_msgs in
#script vault

/--
info: first: a signs
second: b signs
late: the input's relative lock time is at least delay
-/
#guard_msgs in
#explain recover

/--
info: script: OP_IF <a> OP_CHECKSIG OP_ELSE OP_IF <b> OP_CHECKSIG OP_ELSE <delay> OP_CHECKSEQUENCEVERIFY OP_DROP OP_1 OP_ENDIF OP_ENDIF
branch first: <a> OP_CHECKSIG
branch second: <b> OP_CHECKSIG
branch late: <delay> OP_CHECKSEQUENCEVERIFY OP_DROP OP_1
-/
#guard_msgs in
#script recover

/--
info: signed: 2 of [a, b, c] sign
-/
#guard_msgs in
#explain twoOfThree

/--
info: key path: cold signs (tweaked by the tree)
spend: either (cold signs) or (the input's relative lock time is at least delay; hot signs)
recover: recovery signs
-/
#guard_msgs in
#explain vaultOut

/--
info: key: cold
leaf spend: OP_IF <cold> OP_CHECKSIG OP_ELSE <delay> OP_CHECKSEQUENCEVERIFY OP_DROP <hot> OP_CHECKSIG OP_ENDIF
leaf recover: <recovery> OP_CHECKSIG
-/
#guard_msgs in
#script vaultOut

end Tests.LeanScriptSurface
