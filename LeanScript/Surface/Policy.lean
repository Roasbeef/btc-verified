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
    branch does;
  * `htlc.satisfy params env m br`: the witness items spending the policy
    through branch `br` (`Policy.satisfyBranch`), with `htlc.eval_of_satisfy`
    (they make the policy evaluate to true) and `htlc.satisfy_isSome` (it
    succeeds when the branch holds for the material's offer);
  * `htlc.spend`: an accepted leaf spend makes some branch hold for the
    offer of its stack items;
  * `htlc.verifyTaproot_of_satisfy`: the branch satisfier's items on
    oracle-signed material, as a leaf witness, are accepted by
    `verifyTaproot`.

  Every theorem is an instance of a generic lemma of `Branches.lean`, proved
  once for any list of branch names.
-/

namespace LeanScript

/-- A policy with named branches: `policy n params where | b => r, … | …`
defines `n params : Policy .bool`, the branches joined by `orIf`, and its
branch type, branch function, branch satisfier and spend theorems. -/
scoped syntax (name := policyCmd) (docComment)? "policy " ident (ppSpace bracketedBinder)*
  " where" lsBranchAlt+ : command

namespace Surface

open Lean Elab Command Term Meta
open BtcLean BtcLean.Script

/-- Generate the satisfier and theorems of a policy of named branches. -/
def genPolicyApi (n : Ident) (binders imps : Array (TSyntax ``Parser.Term.bracketedBinder))
    (args : Array Ident) (cs : Array Term) : CommandElabM Unit := do
  let branchTy := sub n `Branch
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
  let satName := sub n `satisfy
  elabCommand (← `(def $satName:ident $binders* (env : Env) (m : Material) (br : $branchTy) :
      Option (List (List UInt8)) :=
    Policy.satisfyBranch $fn env m $first [$rest,*] br))
  addDoc satName s!"The witness items (top first) spending `{n.getId}` through one branch: \
    the selectors reaching it above the satisfier's items for that branch."
  let evalName := sub n `eval_of_satisfy
  elabCommand (← `(theorem $evalName:ident $imps* {env : Env} {m : Material} {br : $branchTy}
      {w : List (List UInt8)} (h : @$satName $args* env m br = some w) :
      ($pol).Eval env w true :=
    Policy.eval_of_satisfyBranch $fn env m br (b := $first) (bs := [$rest,*]) h))
  addDoc evalName s!"The items the branch satisfier of `{n.getId}` returns make the policy \
    evaluate to true."
  let someName := sub n `satisfy_isSome
  elabCommand (← `(theorem $someName:ident $imps* {env : Env} {m : Material} {br : $branchTy}
      (h : ($fn br).Holds (Offer.ofMaterial env m)) :
      (@$satName $args* env m br).isSome = true :=
    Policy.satisfyBranch_isSome $fn env m h ($memName br)))
  addDoc someName s!"The branch satisfier of `{n.getId}` succeeds when the branch holds for \
    the offer of the material."
  let spendName := sub n `spend
  elabCommand (← `(theorem $spendName:ident $imps* (hwf : ($pol).wellFormed = true)
      {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
      (hcsv : flags.checkSequenceVerify = true) (ctx : SpendContext)
      {program control : List UInt8} {cb : Taproot.ControlBlock}
      (hcb : Taproot.ControlBlock.parse control = some cb)
      (hversion : cb.leafVersion = tapscriptLeafVersion)
      (hpath : Taproot.verifyScriptPath program control ($pol).compile = true)
      {stack : List (List UInt8)}
      (h : verifyTaproot flags ctx (Leaf.witness stack ($pol).compile control) program =
        .ok ()) :
      ∃ br, ($fn br).Holds (Offer.ofWitness (leafEnv ctx ($pol).compile) stack) :=
    Policy.branch_of_verifyTaproot $fn (b := $first) (bs := [$rest,*]) hwf hcltv hcsv ctx hcb
      hversion hpath h))
  addDoc spendName s!"**The spend theorem of `{n.getId}`, by branch.** Every script-path \
    spend the Taproot rule (with TAPROOT, CLTV and CSV) accepts through the well-formed \
    leaf makes some branch hold for the offer of its stack items."
  let accName := sub n `verifyTaproot_of_satisfy
  elabCommand (← `(theorem $accName:ident $imps* (hwf : ($pol).wellFormed = true)
      {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
      (hcsv : flags.checkSequenceVerify = true) (ctx : SpendContext)
      {program control : List UInt8} {cb : Taproot.ControlBlock}
      (hcb : Taproot.ControlBlock.parse control = some cb)
      (hversion : cb.leafVersion = tapscriptLeafVersion)
      (hpath : Taproot.verifyScriptPath program control ($pol).compile = true)
      (signer : Signer) (preimages : List (List UInt8)) (br : $branchTy)
      {stack : List (List UInt8)}
      (hs : @$satName $args* (leafEnv ctx ($pol).compile)
        (signedMaterial ctx ($pol).compile signer preimages) br = some stack)
      (hroom : stack.length + ($pol).peak ≤ 1000) :
      verifyTaproot flags ctx (Leaf.witness stack ($pol).compile control) program = .ok () :=
    Policy.verifyTaproot_of_satisfyBranch $fn (b := $first) (bs := [$rest,*]) hwf hcltv hcsv ctx
      hcb hversion hpath signer preimages br hs hroom))
  addDoc accName s!"**Branch spends of `{n.getId}` are accepted.** The branch satisfier's \
    items on oracle-signed material, with room for the peak, make a leaf witness the \
    Taproot rule (with TAPROOT, CLTV and CSV) accepts."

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
  genPolicyApi n binders imps args (ctorTerms n alts)

end Surface

end LeanScript
