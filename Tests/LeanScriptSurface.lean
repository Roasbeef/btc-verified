import LeanScript
import BtcLean.Script.Spend

/-!
  # LeanScript's surface syntax

  Checks that the surface syntax elaborates to exactly the core terms:

  * requirement lists (`requires a, b, c`) are the nested `andThen` with
    `verify` inserted where a hand-written term has it;
  * `policy` definitions are the hand-written `orIf` terms of
    `LeanScript/Examples/`;
  * `taproot` definitions build the outputs `TapOutput` describes by hand,
    with one leaf per branch.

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
policy recover (a b c : List UInt8) (delay : Nat) where
  | first  => sig a
  | second => sig b
  | late   => older delay

example (a b c : List UInt8) (delay : Nat) :
    recover a b c delay =
      .orIf (Policy.pk a) (.orIf (Policy.pk b) (.cast (Policy.older delay))) := rfl

-- A single branch is the branch itself.
policy twoOfThree (a b c : List UInt8) where
  | signed => multi 2 [a, b, c]

example (a b c : List UInt8) : twoOfThree a b c = Policy.thresh 2 [a, b, c] := rfl

-- Byte-level agreement with the examples, on concrete keys.
def k₁ : List UInt8 := List.replicate 32 1
def k₂ : List UInt8 := List.replicate 32 2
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

end Tests.LeanScriptSurface
