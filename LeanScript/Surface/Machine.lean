import LeanScript.Surface.Command
import LeanScript.Machine.ScalarCompiled

/-!
  # The `machine` and `compiled` commands

  Layer (c) gets the same treatment as `policy` and `taproot`: a block of
  named transitions that elaborates to exactly the existing `Machine`
  structure, so `Compiled`, refinement, completeness and lineage apply to
  it unchanged.

  ```
  machine counterMachine (key : List UInt8) where
    state (count : Nat) (amount : UInt64)
    value := amount
    commit := counterCommit (count, amount)
    | bump =>
        requires sig key, count + 1 < 2 ^ 31
        next (count + 1, amount)
        script external
  ```

  * `state` names the state's fields; the state type is their product,
    nested to the right (`Nat × UInt64`), or the one field's type.
  * `value` and `commit` give the coin's amount and the data it commits to,
    over the fields.
  * Each `| label (args) =>` is a transition: the label becomes a
    constructor of the generated inductive `n.Label` and the arguments the
    transition's `Arg` (their product, or `Unit` without arguments).
  * `requires r, …` is the guard: the conjunction of the requirements. A
    requirement is first read as a policy requirement (`sig k`, `after n`,
    `older n`, …), which states `Policy.Holds offer r`, a fact about the
    spend's offer; otherwise it is a `Prop` over the parameters, the fields,
    the arguments and the offer, which is in scope as `offer`.
  * `next e` (the next state), `next? e` (an `Option` of it) or `terminal`
    fill `next`; `pays o at i` and `outs l` fill `outs`; `spawns s at i`
    fills `children`.
  * `script external` says which guarantee the transition has: its script
    is a program leaf supplied separately (by a `compiled` block) and tied
    to the guard by per-machine soundness and completeness proofs.
    `script compiled` generates the leaf from the clauses instead
    (`ScalarSpec`, proved once by `ScalarSpec.compiled`), for one shape: a
    single transition over `(count : Nat) (amount : UInt64)` with
    `value := amount`, `commit := count + k`, `requires sig key` and
    optionally `after t`, and `next (count + step, amount)`.

  Each clause starts its own line. A clause's term ends at the next line
  that starts at the clause's column. A `match` inside a clause must be
  parenthesised, since its alternatives would otherwise absorb the next
  transition.

  The fields are bound with `let` to projections of the state (`s.1`,
  `s.2`), and the arguments to projections of the argument, so the
  elaborated `Machine` unfolds to the hand-written one. With one transition
  the fields do not match on the label at all.

  The guard is the model. Under `script external` the leaf script that
  enforces it is written separately and tied to the guard by a `Compiled`'s
  soundness and completeness proofs for that machine. Under `script
  compiled` the block defines the machine as `ScalarSpec.machine` of its
  clauses, `n.spec` the clauses, and `n.compiled` the generic `Compiled`
  value (`ScalarSpec.compiled`). For `script external`, the `compiled`
  block names each label's program leaf:

  ```
  compiled counterLeaves (key : List UInt8) (hk : key.length = 32) for counterMachine where
    | bump => counterLeaf key hk
  ```

  It generates `n.leaf params` (the leaf of each label), `n.tree` (the
  labels in a balanced tree, in order), `n.depth_le`, and `n.compiled
  params machine`, which is `Compiled.mk` applied to those three: a
  function of the remaining fields (`Collision`, `witness`, `Authorised`,
  `log`) and the two proof obligations (`refines`, `complete`), which the
  user supplies by name from the leaf theorems.

  Both blocks record a plain-text description, `n.explanation`, which
  `#explain n` prints.
-/

namespace LeanScript

/-- One clause of a machine transition. -/
declare_syntax_cat lsClause (behavior := both)

/-- The guard: every requirement holds. -/
scoped syntax withPosition("requires " sepBy1(term, ", ")) : lsClause
/-- The next state. -/
syntax withPosition(&"next " term) : lsClause
/-- The next state as an `Option` (`none` is terminal). -/
syntax withPosition(&"next? " term) : lsClause
/-- The transition is terminal. -/
syntax &"terminal" : lsClause
/-- A required output at an index. -/
syntax withPosition(&"pays " term " at " term) : lsClause
/-- The required outputs, as a list of index and output. -/
syntax withPosition(&"outs " term) : lsClause
/-- A child coin of the machine at an index. -/
syntax withPosition(&"spawns " term " at " term) : lsClause
/-- Which guarantee ties the transition's script to it: `external` (a
program leaf supplied separately and tied to the guard by per-machine
proofs) or `compiled` (generated from the clauses; not available yet). -/
syntax &"script " (&"external" <|> &"compiled") : lsClause

/-- One transition: `| label (args) => clauses`. -/
syntax lsTransition := ppLine "| " ident (ppSpace bracketedBinder)* " =>" (ppLine lsClause)+

/-- The value line of a machine. -/
syntax lsValue := ppLine withPosition(&"value" " := " term)

/-- The commitment line of a machine. -/
syntax lsCommit := ppLine withPosition(&"commit" " := " term)

/-- A state machine with named transitions, elaborating to a `Machine`. -/
scoped syntax (name := machineCmd) (docComment)? "machine " ident (ppSpace bracketedBinder)*
  " where" ppLine &"state" (ppSpace bracketedBinder)+ lsValue lsCommit lsTransition+ : command

/-- One label's program leaf: `| label => leaf`. -/
syntax lsProgram := ppLine "| " ident " => " term

/-- The program leaves of a machine's labels, elaborating to the leaf map,
the tree and a `Compiled` skeleton. -/
scoped syntax (name := compiledCmd) (docComment)? "compiled " ident (ppSpace bracketedBinder)*
  " for " term " where" lsProgram+ : command

namespace Surface

open Lean Elab Command Term Meta

/-- The `Prop` of one guard requirement: `Policy.Holds offer r` when `r`
elaborates as a policy requirement, otherwise `r` itself as a `Prop`. -/
def elabGuardRequirement (offer : Expr) (stx : Term) : TermElabM Expr := do
  let saved ← saveState
  try
    let (e, _) ← withoutErrToSorry (elabRequirement stx)
    mkAppM ``Cond.Holds #[mkConst ``Prim.spec, offer, e]
  catch _ =>
    saved.restore
    let e ← elabTermEnsuringType stx (mkSort .zero)
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

/-- `ls_guard% offer (r, …)`: the conjunction of the requirements, nested to
the right (internal). -/
scoped syntax (name := guardTerm) "ls_guard% " ident " (" sepBy(term, ", ") ")" : term

/-- Elaborate `ls_guard% offer (r, …)`. -/
@[term_elab guardTerm] def elabGuardTerm : TermElab := fun stx _ => do
  let offer ← elabTerm stx[1] none
  let rs : Array Term := stx[3].getSepArgs.map (⟨·⟩)
  let ps ← rs.mapM (elabGuardRequirement offer)
  match ps.toList.reverse with
  | [] => return mkConst ``True
  | p :: ps => ps.foldlM (fun acc q => mkAppM ``And #[q, acc]) p

/-- Whether a syntax tree mentions an identifier. -/
def mentions (stx : Syntax) (x : Name) : Bool :=
  (stx.find? fun t => t.isIdent && x.isPrefixOf t.getId).isSome

/-- `let` bindings of the names the body mentions to the projections of a
value of their product (of type `ty`): `x₁ := v.1`, `x₂ := v.2.1`, …, the
last `v.2.….2`. -/
def bindFields (v ty : Term) (names : Array Ident) (body : Term) : MacroM Term := do
  let mut projs : Array Term := #[]
  let mut cur ← `(($v : $ty))
  for i in [0:names.size] do
    if i + 1 == names.size then
      projs := projs.push cur
    else
      projs := projs.push (← `(($cur).1))
      cur ← `(($cur).2)
  let mut out := body
  for (x, p) in (names.zip projs).reverse do
    if mentions out x.getId then
      out ← `(let $x:ident := $p; $out)
  return out

/-- The product of types, nested to the right, or `Unit` for none. -/
def productType (tys : Array Term) : MacroM Term := do
  match tys.toList.reverse with
  | [] => `(Unit)
  | t :: ts => ts.foldlM (fun acc u => `($u × $acc)) t

/-- The names and types of a list of binders `(x y : T) …`. -/
def binderFields (bs : Array (TSyntax ``Parser.Term.bracketedBinder)) :
    CommandElabM (Array Ident × Array Term) := do
  let mut names := #[]
  let mut tys := #[]
  for b in bs do
    unless b.raw.getKind == ``Parser.Term.explicitBinder do
      throwErrorAt b "a field or argument must have the form `(x : T)`"
    let tyNode := b.raw[2]
    if tyNode.getNumArgs < 2 then throwErrorAt b "a field or argument needs a type"
    for a in b.raw[1].getArgs do
      unless a.isIdent do throwErrorAt a "a field or argument needs a name"
      names := names.push ⟨a⟩
      tys := tys.push ⟨tyNode[1]⟩
  return (names, tys)

/-- A term as a reader sees it, from its syntax. -/
def showStx (stx : Syntax) : CommandElabM String := do
  let f ← liftCoreM (PrettyPrinter.ppTerm ⟨stx⟩)
  return " ".intercalate (((toString f).splitOn "\n").map (·.trimAscii.toString))

/-- Source text with its whitespace collapsed (for binders). -/
def showSource (stx : Syntax) : String :=
  let step (acc : String × Bool) (c : Char) : String × Bool :=
    if c.isWhitespace then (acc.1, true)
    else ((if acc.2 && !acc.1.isEmpty then acc.1.push ' ' else acc.1).push c, false)
  ((stx.reprint.getD "").toList.foldl step ("", false)).1

/-- A guard requirement as a clause, from its syntax: the policy vocabulary
as words, anything else as written. -/
def requirementText (r : Term) : CommandElabM String := do
  match r with
  | `($f:ident $x:term) =>
    let a ← showStx x
    match f.getId with
    | `sig | `pk => return s!"{a} signs"
    | `after => return s!"the lock time is at least {a}"
    | `older => return s!"the input's relative lock time is at least {a}"
    | `sha256 => return s!"reveal the SHA-256 preimage of {a}"
    | `hash160 => return s!"reveal the HASH160 preimage of {a}"
    | _ => showStx r
  | _ => showStx r

/-- The parsed transitions of a machine: label, argument binders, clauses. -/
def transitions (alts : Array Syntax) :
    CommandElabM
      (Array (Ident × Array (TSyntax ``Parser.Term.bracketedBinder) × Array Syntax)) := do
  let mut seen : Array Name := #[]
  let mut out := #[]
  for a in alts do
    let n : Ident := ⟨a[1]⟩
    if seen.contains n.getId then throwErrorAt n "duplicate transition label {n.getId}"
    seen := seen.push n.getId
    out := out.push (n, a[2].getArgs.map (⟨·⟩), a[4].getArgs)
  return out

/-- Whether a clause is `script compiled`. -/
def isCompiledClause (c : Syntax) : Bool :=
  c[0].isAtom && c[0].getAtomVal == "script" && showSource c[1] == "compiled"

/-- Whether a term is the identifier `x`. -/
def isIdentOf (t : Syntax) (x : Ident) : Bool := t.isIdent && t.getId == x.getId

/-- Elaborate a `machine` block whose transition is `script compiled`: the
clauses must be the scalar vocabulary (`ScalarSpec`), and the machine is
`ScalarSpec.machine` of them, so its `Compiled` value is the generic one. -/
def elabScalarMachine (doc? : Option (TSyntax ``Parser.Command.docComment)) (n : Ident)
    (binders : Array (TSyntax ``Parser.Term.bracketedBinder)) (fields : Array Ident)
    (fieldTys : Array Term) (valueE commitE : Term)
    (ts : Array (Ident × Array (TSyntax ``Parser.Term.bracketedBinder) × Array Syntax)) :
    CommandElabM Unit := do
  let shapeErr (ref : Syntax) (what : String) : CommandElabM Unit :=
    throwErrorAt ref "a `script compiled` machine uses the scalar clauses: {what}"
  unless ts.size == 1 do
    shapeErr n "exactly one transition"
  let (l, argBs, clauses) := ts[0]!
  unless argBs.isEmpty do shapeErr argBs[0]! "a transition without arguments"
  unless fields.size == 2 && showSource fieldTys[0]! == "Nat" &&
      showSource fieldTys[1]! == "UInt64" do
    shapeErr n "the state `(count : Nat) (amount : UInt64)`"
  let count := fields[0]!
  let amount := fields[1]!
  unless isIdentOf valueE amount do shapeErr valueE s!"`value := {amount.getId}`"
  let offset : Term ← match commitE with
    | `($c:ident + $k) => if isIdentOf c count then pure k else
        throwErrorAt commitE "a `script compiled` machine commits to `{count.getId} + k`"
    | `($c:ident) => if isIdentOf c count then `(0) else
        throwErrorAt commitE "a `script compiled` machine commits to `{count.getId} + k`"
    | _ => throwErrorAt commitE "a `script compiled` machine commits to `{count.getId} + k`"
  let mut key? : Option Term := none
  let mut lock? : Option Term := none
  let mut step? : Option Term := none
  let mut words : Array String := #[]
  for c in clauses do
    if c[0].isAtom && c[0].getAtomVal == "requires" then
      for r in c[1].getSepArgs do
        let (f?, x?) : Option Name × Option Term := match (⟨r⟩ : Term) with
          | `($f:ident $x) => (some f.getId, some x)
          | _ => (none, none)
        match f?, x? with
        | some `sig, some k =>
          if key?.isSome then shapeErr r "one `sig k`"
          key? := some k
          words := words.push s!"{← showStx k} signs"
        | some `after, some t =>
          if lock?.isSome then shapeErr r "at most one `after t`"
          lock? := some t
          words := words.push s!"the lock time is at least {← showStx t}"
        | _, _ => shapeErr r "requirements `sig k` and optionally `after t`"
    else
      let kw := if c[0].isIdent then c[0].getId.toString else c[0].getAtomVal
      match kw with
      | "next" =>
        match (⟨c[1]⟩ : Term) with
        | `(($c':ident + $st, $a:ident)) =>
          unless isIdentOf c' count && isIdentOf a amount do
            shapeErr c[1] s!"`next ({count.getId} + step, {amount.getId})`"
          step? := some st
        | `(($c':ident, $a:ident)) =>
          unless isIdentOf c' count && isIdentOf a amount do
            shapeErr c[1] s!"`next ({count.getId} + step, {amount.getId})`"
          step? := some (← `(0))
        | _ => shapeErr c[1] s!"`next ({count.getId} + step, {amount.getId})`"
        words := words.push s!"next {← showStx c[1]}"
      | "script" => pure ()
      | _ => shapeErr c "only `requires`, `next` and `script` clauses"
  let some key := key? | shapeErr l "a `sig k` requirement"; return
  let some step := step? | shapeErr l "a `next` clause"; return
  let lockT : Term ← match lock? with
    | some t => `(some $t)
    | none => `(none)
  let (args, _) ← paramInfo binders
  let specName := sub n `spec
  elabCommand (← `(def $specName:ident $binders* : ScalarSpec := ⟨$key, $lockT, $step⟩))
  addDoc specName s!"The clauses of `{n.getId}`'s transition `{l.getId}`, as data."
  elabCommand (← `($[$doc?:docComment]? def $n:ident $binders* : Machine :=
    ScalarSpec.machine (@$specName $args*) $offset))
  if doc?.isNone then
    addDoc n s!"The state machine `{n.getId}`: one transition compiled from its clauses."
  let compName := sub n `compiled
  elabCommand (← `(def $compName:ident $binders* (hwf : (@$specName $args*).WellFormed) :
      Compiled BtcLean.Script.Ext.ExtOpcodes.layertree (@$n $args*) :=
    ScalarSpec.compiled hwf $offset))
  addDoc compName s!"`{n.getId}` compiled: the generic leaf and obligations of \
    `ScalarSpec.compiled`, with no script proof of its own."
  let lines := [s!"state: ({count.getId} : Nat) ({amount.getId} : UInt64)",
    s!"value: {amount.getId}",
    s!"commit: the script number {← showStx commitE}",
    s!"{l.getId} [compiled script]: {"; ".intercalate words.toList}; the commitment fits \
      four bytes"]
  let strs : Array Term := lines.toArray.map fun l => ⟨Syntax.mkStrLit l⟩
  let explName := sub n `explanation
  elabCommand (← `(def $explName:ident : List String := [$strs,*]))
  addDoc explName s!"`{n.getId}` in words: its state, value, commitment and transition."

/-- Elaborate a `machine` command. -/
@[command_elab machineCmd] def elabMachine : CommandElab := fun stx => do
  let doc? : Option (TSyntax ``Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let n : Ident := ⟨stx[2]⟩
  let binders : Array (TSyntax ``Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let _ ← paramInfo binders
  let (fields, fieldTys) ← binderFields (stx[6].getArgs.map (⟨·⟩))
  if fields.isEmpty then throwErrorAt stx[5] "a machine needs at least one state field"
  let valueE : Term := ⟨stx[7][2]⟩
  let commitE : Term := ⟨stx[8][2]⟩
  let ts ← transitions stx[9].getArgs
  if ts.any fun (_, _, cs) => cs.any isCompiledClause then
    elabScalarMachine doc? n binders fields fieldTys valueE commitE ts
    return
  -- The label type.
  let labelTy := sub n `Label
  let ctors ← ts.mapM fun (l, _, _) => `(Parser.Command.ctor| | $l:ident)
  elabCommand (← `(inductive $labelTy:ident where $ctors:ctor* deriving DecidableEq, Repr))
  addDoc labelTy s!"The transition labels of `{n.getId}`."
  for (l, _, _) in ts do
    addDoc (mkIdent (n.getId ++ `Label ++ l.getId)) s!"The transition `{l.getId}` of `{n.getId}`."
  -- Per-transition pieces.
  let s := mkIdent `s
  let a := mkIdent `a
  let offer := mkIdent `offer
  let single := ts.size == 1
  let stateTy ← liftMacroM (productType fieldTys)
  let mut argTys : Array Term := #[]
  let mut guards : Array Term := #[]
  let mut nexts : Array Term := #[]
  let mut outss : Array Term := #[]
  let mut kids : Array Term := #[]
  let mut texts : Array String := #[]
  for (l, argBs, clauses) in ts do
    let (argNames, argTysL) ← binderFields argBs
    argTys := argTys.push (← liftMacroM (productType argTysL))
    let mut reqs : Array Term := #[]
    let mut next? : Option Term := none
    let mut pays : Array Term := #[]
    let mut outLists : Array Term := #[]
    let mut spawns : Array Term := #[]
    let mut words : Array String := #[]
    let mut status : Option String := none
    for c in clauses do
      if c[0].isAtom && c[0].getAtomVal == "requires" then
        for r in c[1].getSepArgs do
          reqs := reqs.push ⟨r⟩
          words := words.push (← requirementText ⟨r⟩)
      else
        let kw := if c[0].isIdent then c[0].getId.toString else c[0].getAtomVal
        match kw with
        | "next" =>
          next? := some (← `(some $(⟨c[1]⟩)))
          words := words.push s!"next {← showStx c[1]}"
        | "next?" =>
          next? := some ⟨c[1]⟩
          words := words.push s!"next {← showStx c[1]}, if any (else the coin ends)"
        | "terminal" =>
          next? := some (← `(none))
          words := words.push "the coin ends"
        | "pays" =>
          pays := pays.push (← `(($(⟨c[3]⟩), $(⟨c[1]⟩))))
          words := words.push s!"pays {← showStx c[1]} at output {← showStx c[3]}"
        | "outs" =>
          outLists := outLists.push ⟨c[1]⟩
          words := words.push s!"requires the outputs {← showStx c[1]}"
        | "script" =>
          if status.isSome then throwErrorAt c "transition `{l.getId}` has two `script` clauses"
          status := some (showSource c[1])
        | "spawns" =>
          spawns := spawns.push (← `(($(⟨c[3]⟩), $(⟨c[1]⟩))))
          words := words.push s!"creates {← showStx c[1]} at output {← showStx c[3]}"
        | _ => throwErrorAt c "unknown clause"
    let some nx := next?
      | throwErrorAt l "transition `{l.getId}` needs `next`, `next?` or `terminal`"
    let some st := status
      | throwErrorAt l "transition `{l.getId}` needs `script external`: the block must say \
          how its script is tied to the guard"
    let argTy ← liftMacroM (productType argTysL)
    let bind (body : Term) : CommandElabM Term := liftMacroM do
      let body ← bindFields s stateTy fields body
      if argNames.isEmpty then return body else bindFields a argTy argNames body
    guards := guards.push (← bind (← `(ls_guard% $offer ($reqs,*))))
    nexts := nexts.push (← bind nx)
    let mut outsT ← `([$pays,*])
    if pays.isEmpty && outLists.size == 1 then outsT := outLists[0]!
    else for o in outLists do outsT ← `($outsT ++ $o)
    outss := outss.push (← bind outsT)
    kids := kids.push (← bind (← `([$spawns,*])))
    let argText := " ".intercalate (argBs.toList.map fun b => showSource b)
    let head := if argBs.isEmpty then l.getId.toString else s!"{l.getId} {argText}"
    let head := s!"{head} [{st} script]"
    texts := texts.push s!"{head}: {"; ".intercalate words.toList}"
  -- Fields of the machine.
  let labelCs : Array Term :=
    ts.map fun (l, _, _) => ⟨(mkIdent (n.getId ++ `Label ++ l.getId)).raw⟩
  let byLabel (xs : Array Term) (withArg : Bool) : CommandElabM Term := do
    if single then return xs[0]!
    let alts ← (labelCs.zip xs).mapM fun (c, x) =>
      if withArg then `(Parser.Term.matchAltExpr| | $c, $a:ident => $x)
      else `(Parser.Term.matchAltExpr| | $c => $x)
    let ℓ := mkIdent `ℓ
    if withArg then `(match $ℓ:ident, $a:ident with $alts:matchAlt*)
    else `(match $ℓ:ident with $alts:matchAlt*)
  let argT ← byLabel argTys false
  let guardT ← byLabel guards true
  let nextT ← byLabel nexts true
  let outsT ← byLabel outss true
  let kidsT ← byLabel kids true
  let valueT ← liftMacroM (bindFields s stateTy fields valueE)
  let commitT ← liftMacroM (bindFields s stateTy fields commitE)
  let ℓ := mkIdent `ℓ
  elabCommand (← `($[$doc?:docComment]? def $n:ident $binders* : Machine where
    State := $stateTy
    Label := $labelTy
    Arg $ℓ:ident := $argT
    Guard $ℓ:ident $s:ident $a:ident $offer:ident := $guardT
    next $ℓ:ident $s:ident $a:ident := $nextT
    outs $ℓ:ident $s:ident $a:ident := $outsT
    value $s:ident := $valueT
    commit $s:ident := $commitT
    children $ℓ:ident $s:ident $a:ident := $kidsT))
  if doc?.isNone then
    addDoc n s!"The state machine `{n.getId}`, defined by its named transitions."
  -- The description `#explain` prints.
  let fieldText := " ".intercalate (stx[6].getArgs.toList.map showSource)
  let lines := [s!"state: {fieldText}", s!"value: {← showStx valueE}",
    s!"commit: {← showStx commitE}"] ++ texts.toList
  let strs : Array Term := lines.toArray.map fun l => ⟨Syntax.mkStrLit l⟩
  let explName := sub n `explanation
  elabCommand (← `(def $explName:ident : List String := [$strs,*]))
  addDoc explName s!"`{n.getId}` in words: its state, value, commitment and transitions."

/-- The balanced tree over a non-empty list of leaves, as syntax. -/
partial def balancedTreeStx (xs : Array Term) : MacroM Term := do
  if xs.size == 1 then `(TapTree.leaf $(xs[0]!))
  else
    let k := xs.size / 2
    `(TapTree.branch $(← balancedTreeStx (xs.extract 0 k)) $(← balancedTreeStx (xs.extract k)))

/-- Elaborate a `compiled` command. -/
@[command_elab compiledCmd] def elabCompiled : CommandElab := fun stx => do
  let doc? : Option (TSyntax ``Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let n : Ident := ⟨stx[2]⟩
  let binders : Array (TSyntax ``Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let (args, _) ← paramInfo binders
  let mTerm : Term := ⟨stx[5]⟩
  let m : Ident ← match mTerm with
    | `($f:ident $_*) => pure f
    | `($f:ident) => pure f
    | _ => throwErrorAt mTerm "expected a machine, applied to its parameters"
  let progs := stx[7].getArgs
  let labelTy := sub m `Label
  let labels : Array Ident := progs.map (⟨·[1]⟩)
  let cs : Array Term := labels.map fun l => ⟨(mkIdent (m.getId ++ `Label ++ l.getId)).raw⟩
  let alts ← (progs.zip cs).mapM fun (p, c) =>
    `(Parser.Term.matchAltExpr| | $c => $(⟨p[3]⟩))
  let leafName := sub n `leaf
  let body ← if progs.size == 1 then `(fun (_ : $labelTy) => $(⟨progs[0]![3]⟩))
    else `(fun (ℓ : $labelTy) => match ℓ with $alts:matchAlt*)
  elabCommand (← `($[$doc?:docComment]? @[nolint unusedArguments]
      def $leafName:ident $binders* := $body))
  if doc?.isNone then
    addDoc leafName s!"The program leaf of each label of `{m.getId}`."
  let treeName := sub n `tree
  let tree ← liftMacroM (balancedTreeStx cs)
  elabCommand (← `(def $treeName:ident : TapTree $labelTy := $tree))
  addDoc treeName s!"The labels of `{m.getId}` in a balanced tree, in the order written."
  let depthName := sub n `depth_le
  elabCommand (← `(theorem $depthName:ident : ($treeName).depth ≤ 128 := by decide))
  addDoc depthName "The tree is at most 128 levels deep."
  let compName := sub n `compiled
  elabCommand (← `(def $compName:ident $binders* :=
    Compiled.mk (M := $mTerm) (@$leafName $args*) $treeName $depthName))
  addDoc compName s!"The `Compiled` skeleton of `{m.getId}` from its program leaves: \
    `Compiled.mk` applied to the leaves, the tree and its depth bound, awaiting the \
    collisions, witness builder, authorisation, log and the `refines` and `complete` \
    proofs."
  let lines := "key: unspendable, tweaked by the state's commitment (BIP 443)" ::
    (← (labels.zip progs).toList.mapM fun (l, p) => do
      return s!"leaf {l.getId}: {← showStx p[3]}")
  let strs : Array Term := lines.toArray.map fun l => ⟨Syntax.mkStrLit l⟩
  let explName := sub n `explanation
  elabCommand (← `(def $explName:ident : List String := [$strs,*]))
  addDoc explName s!"`{n.getId}` in words: its key and the program leaf of each label."

end Surface

end LeanScript
