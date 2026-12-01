import LeanScript.Sign

/-!
  # Policies with named branches

  The `policy` command (`Surface/Command.lean`) writes a policy as a list of
  named branches, each a list of requirements. It defines the policy as the
  nested `orIf` a hand-written term would use, and states every fact about
  it through the generic definitions here, proved once for any list of
  branch names:

  * `Policy.ofBranches f b bs`: the branches `f b`, `f c` for `c ∈ bs`,
    joined by `orIf` nested to the right (`OP_IF f b OP_ELSE … OP_ENDIF`).

  Checked claims:
  * `Policy.holds_ofBranches`: the policy holds for an offer exactly when
    some branch does.
  * `Policy.holds_ofBranches_iff`: the same, quantified over the branch
    type when every name is listed.
-/

namespace LeanScript

open BtcLean BtcLean.Script

namespace Policy

variable {β : Type}

/-- The policy choosing among branches: `f b` and the `f c` for `c ∈ bs`,
in order, joined by `orIf` nested to the right. -/
def ofBranches (f : β → Policy .bool) : β → List β → Policy .bool
  | b, [] => f b
  | b, c :: cs => .orIf (f b) (ofBranches f c cs)

/-- The policy of named branches holds for an offer exactly when one of
the listed branches does. -/
theorem holds_ofBranches (f : β → Policy .bool) {offer : Offer} :
    ∀ (b : β) (bs : List β), (ofBranches f b bs).Holds offer ↔ ∃ c ∈ b :: bs, (f c).Holds offer
  | b, [] => by simp [ofBranches]
  | b, c :: cs => by
    have ih := holds_ofBranches f (offer := offer) c cs
    simp only [ofBranches, Policy.Holds, Cond.Holds] at ih ⊢
    rw [ih]
    simp

/-- When every branch name is listed, the policy of named branches holds for
an offer exactly when some branch does. -/
theorem holds_ofBranches_iff (f : β → Policy .bool) {b : β} {bs : List β}
    (hall : ∀ c, c ∈ b :: bs) {offer : Offer} :
    (ofBranches f b bs).Holds offer ↔ ∃ c, (f c).Holds offer := by
  rw [holds_ofBranches]
  exact ⟨fun ⟨c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨c, hall c, h⟩⟩

end Policy

end LeanScript
