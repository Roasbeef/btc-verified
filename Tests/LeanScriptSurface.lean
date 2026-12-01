import LeanScript

/-!
  # LeanScript's surface syntax

  Checks that the surface syntax elaborates to exactly the core terms:

  * requirement lists (`requires a, b, c`) are the nested `andThen` with
    `verify` inserted where a hand-written term has it;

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

end Tests.LeanScriptSurface
