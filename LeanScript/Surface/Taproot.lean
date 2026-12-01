import LeanScript.Surface.Command
import LeanScript.TapBranches

/-!
  # The `taproot` command

  ```
  taproot htlcOut (payment recipient sender : List UInt8) (timeout : Nat) where
    key := unspendable
    | claim  => sha256 payment, sig recipient
    | refund => after timeout, sig sender
  ```

  defines a Taproot output with one tapscript leaf per branch, in a
  balanced tree, in order. The key line gives the internal key:

  * `key := unspendable`: BIP341's nothing-up-my-sleeve point `H`
    (`TapOutput.numsKey`), so the output has no usable key path;
  * `key := unspendable data`: `H` tweaked by 32 bytes of data
    (`TapOutput.numsTweakedKey`);
  * `key := k`: the given 32-byte x-only key `k`.

  `key := musig [...]` is rejected: MuSig2 key aggregation (BIP327) is not
  in the repository's specification.

  A branch's requirement list may be a whole policy (`| coop => htlc …`),
  which puts several `OP_IF` branches in one leaf.

  Besides the branch type and function of `Surface/Command.lean` it
  generates

  * `htlcOut params : Option (TapOutput stockExec)`, which is
    `TapOutput.ofBranches key (htlcOut.branch params) .claim [.refund]`:
    `none` when a branch is not well formed (checked by computation).
  Its facts are generic lemmas of `TapBranches.lean`.
-/

namespace LeanScript

/-- A Taproot output with named branches, one leaf each:
`taproot n params where key := k | b => r, … | …`. -/
scoped syntax (name := taprootCmd) (docComment)? "taproot " ident (ppSpace bracketedBinder)*
  " where" ppLine &"key" " := " term lsBranchAlt+ : command

namespace Surface

open Lean Elab Command Term Meta
open BtcLean BtcLean.Script

/-- The internal-key expression of a key line: `some k`, or the
nothing-up-my-sleeve key, optionally tweaked. -/
def keyTerm (k : Term) : CommandElabM Term := do
  let (f, args) := match k with
    | `($f:ident $as*) => (some f, as)
    | `($f:ident) => (some f, #[])
    | _ => (none, #[])
  match f with
  | some f =>
    if f.getId == `musig then
      throwErrorAt k "`musig` key aggregation (BIP327) is not in the specification; \
        give an x-only key or `unspendable`"
    if f.getId == `unspendable then
      match args with
      | #[] => return ← `(some TapOutput.numsKey)
      | #[d] => return ← `(TapOutput.numsTweakedKey $d)
      | _ => throwErrorAt k "`unspendable` takes at most one argument, the tweak data"
    `(some $k)
  | none => `(some $k)

/-- Elaborate a `taproot` command. -/
@[command_elab taprootCmd] def elabTaproot : CommandElab := fun stx => do
  let doc? : Option (TSyntax ``Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let n : Ident := ⟨stx[2]⟩
  let binders : Array (TSyntax ``Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let key ← keyTerm ⟨stx[7]⟩
  let alts ← branchAlts stx[8].getArgs
  let (args, _) ← paramInfo binders
  genBranches n binders alts
  let cs := ctorTerms n alts
  let first := cs[0]!
  let rest := cs.extract 1
  let branchFn := sub n `branch
  elabCommand (← `($[$doc?:docComment]? def $n:ident $binders* : Option (TapOutput stockExec) :=
    TapOutput.ofBranches $key (@$branchFn $args*) $first [$rest,*]))
  if doc?.isNone then
    addDoc n s!"The Taproot output `{n.getId}`: one tapscript leaf per named branch, in a \
      balanced tree; `none` when a branch is not well formed."

end Surface

end LeanScript
