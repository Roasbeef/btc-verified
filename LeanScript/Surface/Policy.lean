import LeanScript.Surface.Command

/-!
  # The `policy` command

  ```
  policy htlc (payment recipient sender : List UInt8) (timeout : Nat) where
    | claim  => sha256 payment, sig recipient
    | refund => after timeout, sig sender
  ```

  defines one tapscript policy whose branches are chosen by the spender. It
  generates, besides the branch type and function of `Surface/Command.lean`:

  * `htlc params : Policy .bool`, the branches joined by `orIf` nested to
    the right: the same term as the hand-written
    `.orIf (.andThen (.verify (Policy.sha256 payment)) (Policy.pk recipient))
    (.andThen (Policy.after timeout) (Policy.pk sender))`;
  * `htlc.eq_ofBranches`: `htlc params = Policy.ofBranches (htlc.branch
    params) .claim [.refund]`, by `rfl`;
  * `htlc.holds_iff`: the policy holds for an offer exactly when some
    branch does.
  Every theorem is an instance of a generic lemma of `Branches.lean`, proved
  once for any list of branch names.
-/

namespace LeanScript

/-- A policy with named branches: `policy n params where | b => r, … | …`
defines `n params : Policy .bool`, the branches joined by `orIf`, and its
branch type and branch function. -/
scoped syntax (name := policyCmd) (docComment)? "policy " ident (ppSpace bracketedBinder)*
  " where" lsBranchAlt+ : command

namespace Surface

open Lean Elab Command Term Meta
open BtcLean BtcLean.Script

/-- Generate the theorems relating a policy of named branches to its branches. -/
def genPolicyApi (n : Ident) (imps : Array (TSyntax ``Parser.Term.bracketedBinder))
    (args : Array Ident) (cs : Array Term) : CommandElabM Unit := do
  let branchFn := sub n `branch
  let first := cs[0]!
  let rest := cs.extract 1
  let pol ← `(@$n $args*)
  let fn ← `(@$branchFn $args*)
  let eqName := sub n `eq_ofBranches
  let memName := sub n `mem_branches
  elabCommand (← `(theorem $eqName:ident $imps* :
      $pol = Policy.ofBranches $fn $first [$rest,*] := rfl))
  addDoc eqName s!"`{n.getId}` is its branches joined by `orIf`, nested to the right."
  let holdsName := sub n `holds_iff
  elabCommand (← `(theorem $holdsName:ident $imps* {offer : Offer} :
      ($pol).Holds offer ↔ ∃ br, ($fn br).Holds offer :=
    Policy.holds_ofBranches_iff $fn $memName))
  addDoc holdsName s!"`{n.getId}` holds for an offer exactly when one of its branches does."

/-- Elaborate a `policy` command. -/
@[command_elab policyCmd] def elabPolicy : CommandElab := fun stx => do
  let doc? : Option (TSyntax ``Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let n : Ident := ⟨stx[2]⟩
  let binders : Array (TSyntax ``Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let alts ← branchAlts stx[5].getArgs
  let (args, imps) ← paramInfo binders
  genBranches n binders alts
  let bodies ← alts.mapM fun (_, rs) => `(ls_branch% ($rs,*))
  let mut body := bodies.back!
  for b in bodies.pop.reverse do
    body ← `(Cond.orIf $b $body)
  elabCommand (← `($[$doc?:docComment]? def $n:ident $binders* : Policy .bool := $body))
  if doc?.isNone then
    addDoc n s!"The policy `{n.getId}`: one of its named branches, chosen by the spender."
  genPolicyApi n imps args (ctorTerms n alts)

end Surface

end LeanScript
