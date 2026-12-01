import Lean.Elab.Term
import LeanScript.Policy

/-!
  # Requirement lists

  The surface syntax writes a spending path as a comma-separated list of
  requirements, `requires sha256 payment, sig recipient`, read as "all of
  these, in order". It elaborates to exactly the `Policy` term a hand-written
  definition would use: nested `andThen`, with `verify` inserted after every
  requirement but the last that leaves a Boolean (a `.verify` requirement
  such as `after n` is already in sequencing form), and the result shaped
  like the last requirement:

  `requires sha256 payment, sig recipient` is
  `.andThen (.verify (Policy.sha256 payment)) (Policy.pk recipient)`.

  A requirement is any `Policy` term, elaborated with the namespace
  `LeanScript.Policy` open, so the vocabulary is the smart constructors:
  `sig k` (an alias of `pk k`), `pk k`, `sha256 h`, `hash256 h`,
  `ripemd160 h`, `hash160 h`, `after n`, `older n`, `thresh k keys` and its
  alias `multi k keys`. Any other `Policy` term is a requirement too, a
  whole policy included. The aliases are replaced by the constructors they
  name, so the elaborated term mentions only the core vocabulary.

  The syntax is scoped to the namespace `LeanScript`: it is active inside
  `namespace LeanScript…` and after `open LeanScript`.
-/

namespace LeanScript

namespace Policy

/-- A signature by an x-only key: the requirement vocabulary's name for
`pk`. -/
def sig (key : List UInt8) : Policy .bool := pk key

/-- Exactly `k` of the keys sign: the requirement vocabulary's name for
`thresh`. -/
def multi (k : Nat) (keys : List (List UInt8)) : Policy .bool := thresh k keys

end Policy

namespace Surface

open Lean Elab Term Meta

/-- The vocabulary aliases and the core constructors they stand for. -/
def aliases : List (Name × Name) :=
  [(``Policy.sig, ``Policy.pk), (``Policy.multi, ``Policy.thresh)]

/-- Replace every vocabulary alias in a term by the constructor it names. -/
def unalias (e : Expr) : Expr :=
  e.replace fun e =>
    match e with
    | .const n us => (aliases.lookup n).map (mkConst · us)
    | _ => none

/-- Elaborate one requirement, a `Policy` of either shape, with the namespace
`LeanScript.Policy` open. Returns the term and whether it is `.bool` (as
opposed to `.verify`). -/
def elabRequirement (stx : Term) : TermElabM (Expr × Bool) := do
  let o ← mkFreshExprMVar (mkConst ``Out)
  let ty := mkApp2 (mkConst ``Cond) (mkConst ``Prim) o
  let e ← withTheReader Core.Context
      (fun ctx => { ctx with openDecls := .simple `LeanScript.Policy [] :: ctx.openDecls }) do
    let e ← elabTermEnsuringType stx ty
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let o ← whnf (← instantiateMVars o)
  if o.isConstOf ``Out.bool then return (unalias e, true)
  else if o.isConstOf ``Out.verify then return (unalias e, false)
  else throwErrorAt stx "cannot tell whether this requirement leaves a Boolean: {e}"

/-- The sequence of elaborated requirements: nested `andThen`, each
requirement but the last made `.verify` (by `verify` when it is `.bool`).
Returns the term and whether it is `.bool`. -/
def mkSequence : List (Expr × Bool) → MetaM (Expr × Bool)
  | [] => throwError "a requirement list needs at least one requirement"
  | [r] => pure r
  | (e, isBool) :: rest => do
    let (re, rb) ← mkSequence rest
    let v ← if isBool then mkAppM ``Cond.verify #[e] else pure e
    return (← mkAppM ``Cond.andThen #[v, re], rb)

/-- An elaborated requirement as a `.bool` policy: `cast` when it is
`.verify`. -/
def toBool (r : Expr × Bool) : MetaM Expr :=
  if r.2 then pure r.1 else mkAppM ``Cond.cast #[r.1]

/-- Elaborate a requirement list to its sequence. -/
def elabRequirements (rs : Array Term) : TermElabM (Expr × Bool) := do
  mkSequence (← rs.toList.mapM elabRequirement)

end Surface

/-- A requirement list: `requires a, b, c` is `a`, then `b`, then `c`, all
required, as nested `andThen` with `verify` inserted where a requirement
before the last leaves a Boolean. The result has the shape of the last
requirement. -/
scoped syntax (name := requiresTerm) "requires " sepBy1(term, ", ") : term

/-- A requirement list as a `.bool` policy (internal: the right-hand side of
a named branch). -/
scoped syntax (name := branchTerm) "ls_branch% " "(" sepBy1(term, ", ") ")" : term

namespace Surface

open Lean Elab Term Meta

/-- Elaborate `requires a, b, c`. -/
@[term_elab requiresTerm] def elabRequiresTerm : TermElab := fun stx _ => do
  let rs : Array Term := stx[1].getSepArgs.map (⟨·⟩)
  return (← elabRequirements rs).1

/-- Elaborate `ls_branch% (a, b, c)`. -/
@[term_elab branchTerm] def elabBranchTerm : TermElab := fun stx _ => do
  let rs : Array Term := stx[2].getSepArgs.map (⟨·⟩)
  toBool (← elabRequirements rs)

end Surface

end LeanScript
