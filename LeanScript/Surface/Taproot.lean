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
    `none` when a branch is not well formed (checked by computation);
  * `htlcOut.plan params br prevout sequence amount signer secrets`: the
    input plan spending the output through the leaf of branch `br`
    (`InputPlan.ofBranch`);
  * `htlcOut.spend`: under `CommitmentBinding`, an accepted spend is a
    key-path spend or makes some branch hold for the offer of its stack
    items; `htlcOut.spend_or_collision`: the same with a commitment
    collision as a third case instead of the hypothesis;
  * `htlcOut.plan_sound`: every plan is sound (its witnesses pass
    `verifyScript`); `htlcOut.plan_witness_isSome`: a plan produces a
    witness when its branch holds for the oracle-signed material.

  Every theorem is an instance of a generic lemma of `TapBranches.lean`.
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

/-- Generate the plan and theorems of a Taproot output of named branches. -/
def genTaprootApi (n : Ident) (binders imps : Array (TSyntax ``Parser.Term.bracketedBinder))
    (args : Array Ident) (cs : Array Term) (key : Term) : CommandElabM Unit := do
  let branchTy := sub n `Branch
  let branchFn := sub n `branch
  let first := cs[0]!
  let rest := cs.extract 1
  let out ← `(@$n $args*)
  let fn ← `(@$branchFn $args*)
  let memName := sub n `mem_branches
  let planName := sub n `plan
  elabCommand (← `(def $planName:ident $binders* (br : $branchTy) (prevout : OutPoint)
      (sequence : UInt32) (amount : UInt64) (signer : Signer) (secrets : List (List UInt8)) :
      Option InputPlan :=
    InputPlan.ofBranch $key $fn $first [$rest,*] br prevout sequence amount signer secrets))
  addDoc planName s!"The input plan spending `{n.getId}` through the leaf of one branch, of \
    an amount at an outpoint, with a signing oracle and secrets."
  let spendName := sub n `spend
  elabCommand (← `(theorem $spendName:ident $imps* {d : TapOutput stockExec}
      (hd : $out = some d) {odd : Bool} {q : List UInt8} (hc : d.compile = some (odd, q))
      (hbind : d.CommitmentBinding) {flags : Flags} (hwitness : flags.witness = true)
      (htaproot : flags.taproot = true) (hcltv : flags.checkLockTimeVerify = true)
      (hcsv : flags.checkSequenceVerify = true) {ctx : SpendContext}
      {witness : List (List UInt8)}
      (h : verifyScript flags ctx [] (TapOutput.scriptPubKey q) witness = .ok ()) :
      KeyPathAccepts ctx witness q ∨
        ∃ br stack, ($fn br).Holds (Offer.ofWitness
          (leafEnvAt ctx (Taproot.annex? witness) ($fn br).compile) stack) :=
    TapOutput.branch_of_verifyScript (key := $key) (f := $fn) (b := $first) (bs := [$rest,*])
      hd hc hbind hwitness htaproot hcltv hcsv h))
  addDoc spendName s!"**The spend theorem of `{n.getId}`, by branch.** Under the compiled \
    output's `CommitmentBinding`, with WITNESS, TAPROOT, CLTV and CSV active, every spend \
    `verifyScript` accepts is a key-path spend or makes some branch hold for the offer of the \
    spend's stack items under that branch's leaf checker."
  let colName := sub n `spend_or_collision
  elabCommand (← `(theorem $colName:ident $imps* {d : TapOutput stockExec}
      (hd : $out = some d) {odd : Bool} {q : List UInt8} (hc : d.compile = some (odd, q))
      {flags : Flags} (hwitness : flags.witness = true)
      (htaproot : flags.taproot = true) (hcltv : flags.checkLockTimeVerify = true)
      (hcsv : flags.checkSequenceVerify = true) {ctx : SpendContext}
      {witness : List (List UInt8)}
      (h : verifyScript flags ctx [] (TapOutput.scriptPubKey q) witness = .ok ()) :
      KeyPathAccepts ctx witness q ∨
        (∃ br stack, ($fn br).Holds (Offer.ofWitness
          (leafEnvAt ctx (Taproot.annex? witness) ($fn br).compile) stack)) ∨
        ∃ (control script : List UInt8) (stack : List (List UInt8)),
          Taproot.stripAnnex witness = stack.reverse ++ [script, control] ∧
          TapOutput.CommitmentCollision d control script :=
    TapOutput.branch_or_collision_of_verifyScript (key := $key) (f := $fn) (b := $first)
      (bs := [$rest,*]) hd hc hwitness htaproot hcltv hcsv h))
  addDoc colName s!"**The spend theorem of `{n.getId}`, with collisions.** With WITNESS, \
    TAPROOT, CLTV and CSV active, every spend `verifyScript` accepts is a key-path spend, \
    makes some branch hold for the offer of the spend's stack items, or exhibits a \
    commitment collision."
  let soundName := sub n `plan_sound
  elabCommand (← `(theorem $soundName:ident $imps* {br : $branchTy} {prevout : OutPoint}
      {sequence : UInt32} {amount : UInt64} {signer : Signer} {secrets : List (List UInt8)}
      {plan : InputPlan}
      (h : @$planName $args* br prevout sequence amount signer secrets = some plan)
      {flags : Flags} (hwitness : flags.witness = true) (htaproot : flags.taproot = true)
      (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true) :
      plan.Sound flags :=
    InputPlan.sound_ofBranch (key := $key) (f := $fn) (b := $first) (bs := [$rest,*]) h
      hwitness htaproot hcltv hcsv))
  addDoc soundName s!"Every plan spending `{n.getId}` through a branch is sound under \
    WITNESS, TAPROOT, CLTV and CSV: `verifyScript` accepts each witness it produces."
  let someName := sub n `plan_witness_isSome
  elabCommand (← `(theorem $someName:ident $imps* {d : TapOutput stockExec}
      (hd : $out = some d) {odd : Bool} {q : List UInt8} (hc : d.compile = some (odd, q))
      {br : $branchTy} {prevout : OutPoint} {sequence : UInt32} {amount : UInt64}
      {signer : Signer} {secrets : List (List UInt8)} {plan : InputPlan}
      (h : @$planName $args* br prevout sequence amount signer secrets = some plan)
      (ctx : SpendContext)
      (hholds : ($fn br).Holds (Offer.ofMaterial (leafEnv ctx ($fn br).compile)
        (signedMaterial ctx ($fn br).compile signer secrets)))
      (hroom : ∀ stack, ($fn br).satisfy (leafEnv ctx ($fn br).compile)
        (signedMaterial ctx ($fn br).compile signer secrets) = some stack →
        stack.length + ($fn br).peak ≤ 1000) :
      (plan.witness ctx).isSome = true :=
    InputPlan.witness_ofBranch_isSome (key := $key) (f := $fn) $memName hd hc h ctx hholds
      hroom))
  addDoc someName s!"A plan spending `{n.getId}` through a branch produces a witness when \
    the branch holds for the offer of the oracle-signed material for its leaf and the \
    satisfier's items leave room for its peak."

/-- Elaborate a `taproot` command. -/
@[command_elab taprootCmd] def elabTaproot : CommandElab := fun stx => do
  let doc? : Option (TSyntax ``Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let n : Ident := ⟨stx[2]⟩
  let binders : Array (TSyntax ``Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let key ← keyTerm ⟨stx[7]⟩
  let alts ← branchAlts stx[8].getArgs
  let (args, imps) ← paramInfo binders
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
  genTaprootApi n binders imps args cs key

end Surface

end LeanScript
