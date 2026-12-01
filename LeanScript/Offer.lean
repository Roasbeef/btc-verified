import LeanScript.Env

/-!
  # What a spend offers

  The meaning of a condition (`Cond.Holds`) is stated over an `Offer`, never
  over the stack: which keys have signed this spend, which byte strings are
  revealed, and which absolute and relative lock times the transaction
  satisfies. `Offer.ofWitness` reads an offer off a witness: a key has signed
  when some non-empty witness item is a signature the spend accepts for it,
  and a byte string is revealed when it is a witness item. The lock-time
  fields are the spend's own `CheckLockTime` and `CheckSequence` answers.

  This is the extension point for covenant-style primitives: an
  `OP_CHECKCONTRACTVERIFY`-like condition constrains the spending
  transaction's outputs and the input's own output, so it would add fields
  such as the outputs' amounts and scriptPubKeys or the input's internal key
  and taptree here, filled from the `SpendContext`.

  Checked claims:
  * `Offer.ofWitness_le_append_left`, `Offer.ofWitness_le_append_right`,
    `Offer.ofWitness_le_cons`: an offer read off part of a witness is
    contained in the offer of the whole witness.
-/

namespace LeanScript

/-- What a spend offers to the conditions it must satisfy. -/
structure Offer where
  /-- The key has signed this spend. -/
  signed : List UInt8 → Prop
  /-- The byte string is revealed. -/
  revealed : List UInt8 → Prop
  /-- The transaction satisfies this absolute lock time (`CheckLockTime`). -/
  absolute : Int → Prop
  /-- The input satisfies this relative lock time (`CheckSequence`). -/
  relative : Int → Prop

namespace Offer

/-- One offer is contained in another: every signer, revealed string and
satisfied lock time of the first is one of the second. -/
def Le (a b : Offer) : Prop :=
  (∀ k, a.signed k → b.signed k) ∧ (∀ x, a.revealed x → b.revealed x) ∧
    (∀ n, a.absolute n → b.absolute n) ∧ (∀ n, a.relative n → b.relative n)

/-- Containment is reflexive. -/
theorem Le.refl (a : Offer) : a.Le a :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- Containment is transitive. -/
theorem Le.trans {a b c : Offer} (h₁ : a.Le b) (h₂ : b.Le c) : a.Le c :=
  ⟨fun k h => h₂.1 k (h₁.1 k h), fun x h => h₂.2.1 x (h₁.2.1 x h),
    fun n h => h₂.2.2.1 n (h₁.2.2.1 n h), fun n h => h₂.2.2.2 n (h₁.2.2.2 n h)⟩

/-- The offer of a witness under a spend: a key has signed when a non-empty
item is a signature the spend accepts for it; the items are revealed; the
lock times are the spend's answers. -/
def ofWitness (env : Env) (w : List (List UInt8)) : Offer where
  signed key := ∃ sig ∈ w, sig ≠ [] ∧ env.sigOk sig key = true
  revealed x := x ∈ w
  absolute n := env.lockTimeOk n = true
  relative n := env.sequenceOk n = true

/-- Offers read off witnesses grow with the witness: the offer of `w` is
contained in that of any witness containing all of `w`'s items. -/
theorem ofWitness_le_of_subset (env : Env) {w w' : List (List UInt8)}
    (h : ∀ x ∈ w, x ∈ w') : (ofWitness env w).Le (ofWitness env w') :=
  ⟨fun _ ⟨sig, hm, hne, hok⟩ => ⟨sig, h _ hm, hne, hok⟩, fun x hx => h x hx,
    fun _ h => h, fun _ h => h⟩

/-- The offer of a witness prefix is contained in the offer of the whole. -/
theorem ofWitness_le_append_left (env : Env) (w w' : List (List UInt8)) :
    (ofWitness env w).Le (ofWitness env (w ++ w')) :=
  ofWitness_le_of_subset env fun _ h => List.mem_append_left _ h

/-- The offer of a witness suffix is contained in the offer of the whole. -/
theorem ofWitness_le_append_right (env : Env) (w w' : List (List UInt8)) :
    (ofWitness env w').Le (ofWitness env (w ++ w')) :=
  ofWitness_le_of_subset env fun _ h => List.mem_append_right _ h

/-- The offer of a witness tail is contained in the offer of the whole. -/
theorem ofWitness_le_cons (env : Env) (x : List UInt8) (w : List (List UInt8)) :
    (ofWitness env w).Le (ofWitness env (x :: w)) :=
  ofWitness_le_of_subset env fun _ h => List.mem_cons_of_mem _ h

end Offer

end LeanScript
