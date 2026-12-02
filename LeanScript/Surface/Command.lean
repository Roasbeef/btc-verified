import Batteries.Tactic.Lint.Basic
import LeanScript.Surface.Requirements
import LeanScript.Branches

/-!
  # Named branches: the shared part of `policy` and `taproot`

  Both commands take a name, parameters and a list of named branches,

  `| claim => sha256 payment, sig recipient`

  each a requirement list (`Surface/Requirements.lean`). For a command named
  `n` with branches `b₁ … bₖ` this module generates

  * `n.Branch`, an inductive with one constructor per branch name, in order;
  * `n.branch params : n.Branch → Policy .bool`, each branch's requirement
    list as a `.bool` policy (elaborated exactly as `requires` does, then
    `cast` if the last requirement is `.verify`);
  * `n.mem_branches`: every branch name is in the list `[b₁, …, bₖ]`.

  The alternatives start with `|`, as in `inductive` and `match`. A term
  never contains a bare `|`, so a requirement list ends where the next
  alternative starts.

  Parameters are binders `(x : T)` or `{x : T}`. Generated theorems take
  them as implicit binders. The branch function takes every parameter, even
  one only the key line uses, so it is marked `nolint unusedArguments`.
-/

namespace LeanScript

/-- One named branch: `| name => requirement, …`. -/
syntax lsBranchAlt := ppLine "| " ident " => " sepBy1(term, ", ")

namespace Surface

open Lean Elab Command Term Meta

/-- The parameter names of a command's binders, and the same binders made
implicit (for generated theorems). -/
def paramInfo (bs : Array (TSyntax ``Parser.Term.bracketedBinder)) :
    CommandElabM (Array Ident × Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  let mut ids := #[]
  let mut imps := #[]
  for b in bs do
    let k := b.raw.getKind
    unless k == ``Parser.Term.explicitBinder || k == ``Parser.Term.implicitBinder ||
        k == ``Parser.Term.strictImplicitBinder do
      throwErrorAt b "a parameter must have the form `(x : T)` or `\{x : T}`"
    let tyNode := b.raw[2]
    if tyNode.getNumArgs < 2 then throwErrorAt b "a parameter needs a type"
    if k == ``Parser.Term.explicitBinder && !b.raw[3].isNone then
      throwErrorAt b "a parameter cannot have a default value"
    let ty : Term := ⟨tyNode[1]⟩
    for a in b.raw[1].getArgs do
      unless a.isIdent do throwErrorAt a "a parameter needs a name"
      let x : Ident := ⟨a⟩
      ids := ids.push x
      imps := imps.push (← `(bracketedBinder| {$x:ident : $ty}))
  return (ids, imps)

/-- Attach a doc-string to a generated declaration. -/
def addDoc (id : Ident) (doc : String) : CommandElabM Unit := do
  let n ← liftTermElabM (resolveGlobalConstNoOverload id)
  addDocStringCore n doc

/-- The parsed named branches of a command: each name with its requirement
list. -/
def branchAlts (alts : Array Syntax) :
    CommandElabM (Array (Ident × Syntax.TSepArray `term ",")) := do
  let mut seen : Array Name := #[]
  let mut out := #[]
  for a in alts do
    let n : Ident := ⟨a[1]⟩
    if seen.contains n.getId then throwErrorAt n "duplicate branch name {n.getId}"
    seen := seen.push n.getId
    out := out.push (n, ⟨a[3].getArgs⟩)
  return out

/-- The identifier `n.suffix` for a command named `n`. -/
def sub (n : Ident) (suffix : Name) : Ident := mkIdent (n.getId ++ suffix)

/-- The constructor identifiers of a command's branch type, as terms. -/
def ctorTerms (n : Ident) (alts : Array (Ident × Syntax.TSepArray `term ",")) : Array Term :=
  alts.map fun (b, _) => ⟨(mkIdent (n.getId ++ `Branch ++ b.getId)).raw⟩

/-- Generate the branch type `n.Branch`, the branch function `n.branch` and
`n.mem_branches`. -/
def genBranches (n : Ident) (binders : Array (TSyntax ``Parser.Term.bracketedBinder))
    (alts : Array (Ident × Syntax.TSepArray `term ",")) : CommandElabM Unit := do
  let branchTy := sub n `Branch
  let ctors ← alts.mapM fun (b, _) => `(Parser.Command.ctor| | $b:ident)
  elabCommand (← `(inductive $branchTy:ident where $ctors:ctor* deriving DecidableEq, Repr))
  addDoc branchTy s!"The branch names of `{n.getId}`."
  for (b, rs) in alts do
    let reqs := ", ".intercalate (rs.getElems.toList.map fun r => toString r.raw.prettyPrint)
    addDoc (mkIdent (n.getId ++ `Branch ++ b.getId))
      s!"The branch `{b.getId}` of `{n.getId}`: {reqs.trimAscii.toString}."
  let cs := ctorTerms n alts
  let matchAlts ← (alts.zip cs).mapM fun ((_, rs), c) =>
    `(Parser.Term.matchAltExpr| | $c => ls_branch% ($rs,*))
  let branchFn := sub n `branch
  elabCommand (← `(@[nolint unusedArguments] def $branchFn:ident $binders* :
      $branchTy → Policy .bool :=
    fun br => match br with $matchAlts:matchAlt*))
  addDoc branchFn s!"The requirements of each branch of `{n.getId}`, as a `.bool` policy."
  let memName := sub n `mem_branches
  elabCommand (← `(theorem $memName:ident (br : $branchTy) : br ∈ [$cs,*] := by
    cases br <;> decide))
  addDoc memName s!"Every branch of `{n.getId}` is listed."

end Surface

end LeanScript
