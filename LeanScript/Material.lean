import LeanScript.Offer

/-!
  # Satisfaction material

  What a signer holds when it builds a witness: at most one signature per
  key, and a list of secrets (hash preimages). `Offer.ofMaterial` is the
  offer that material makes under a spend: a key has signed when the
  material's signature for it is non-empty and accepted, the secrets are
  revealed, and the lock times are the spend's answers. The satisfier's
  completeness theorem is stated against this offer.
-/

namespace LeanScript

/-- Signatures and secrets available to build a witness. -/
structure Material where
  /-- The signature held for a key, if any. -/
  signature : List UInt8 → Option (List UInt8)
  /-- The secrets held, candidates for every hash lock. -/
  preimages : List (List UInt8)

/-- The offer that material makes under a spend: keys with an accepted
non-empty signature, the held secrets, and the spend's lock-time answers. -/
def Offer.ofMaterial (env : Env) (m : Material) : Offer where
  signed key := ∃ sig, m.signature key = some sig ∧ sig ≠ [] ∧ env.sigOk sig key = true
  revealed x := x ∈ m.preimages
  absolute n := env.lockTimeOk n = true
  relative n := env.sequenceOk n = true

end LeanScript
