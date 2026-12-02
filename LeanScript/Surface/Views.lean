import LeanScript.Surface.Policy
import LeanScript.Surface.Taproot
import LeanScript.Surface.Machine

/-!
  # Reader views: `#explain` and `#script`

  For a definition made by `policy` or `taproot`:

  * `#explain n` prints each branch as a sentence, read off the elaborated
    branch policy (not the source text), for example
    `claim: reveal the SHA-256 preimage of payment; recipient signs`. For a
    `taproot` output it first prints the key path.
  * `#script n` prints the opcodes the compiler emits, computed by
    `Cond.tokens` on the branch policies with the parameters left symbolic:
    a push of a parameter prints as `<name>`, a push of known bytes as
    their hex. For a `policy` it prints the whole script, then each
    branch's fragment; for a `taproot` output, the key and each leaf.

  Both views unfold the generated `n.branch` function, so they show what
  the theorems are about.

  For a `machine` or `compiled` block, `#explain n` prints the description
  the block recorded (`n.explanation`): the state, value and commitment,
  then each transition's requirements, outputs and next state; or the
  program leaf of each label.
-/

namespace LeanScript

namespace Surface

open Lean Elab Command Term Meta
open BtcLean BtcLean.Script

/-- The plain-language name of a hash opcode. -/
def hashName (fn : Name) : String :=
  if fn == ``HashFn.sha256 then "SHA-256"
  else if fn == ``HashFn.hash256 then "HASH256 (double SHA-256)"
  else if fn == ``HashFn.ripemd160 then "RIPEMD-160"
  else if fn == ``HashFn.hash160 then "HASH160"
  else toString fn

/-- A term as the reader sees it. -/
def render (e : Expr) : MetaM String := return toString (← ppExpr e)

/-- The requirement a primitive states, as a clause. -/
def primClause (p : Expr) : MetaM String := do
  let p ← whnf p
  let args := p.getAppArgs
  match p.getAppFn.constName? with
  | some ``Prim.pk => return s!"{← render args[0]!} signs"
  | some ``Prim.hash =>
    let fn ← whnf args[0]!
    return s!"reveal the {hashName (fn.constName?.getD .anonymous)} preimage of \
      {← render args[1]!}"
  | some ``Prim.after => return s!"the lock time is at least {← render args[0]!}"
  | some ``Prim.older => return s!"the input's relative lock time is at least {← render args[0]!}"
  | some ``Prim.thresh => return s!"{← render args[0]!} of {← render args[1]!} sign"
  | _ => return s!"{← render p} holds"

/-- The clauses of a policy, in order: what each requirement asks. -/
partial def clauses (e : Expr) : MetaM (List String) := do
  let e ← whnf e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Cond.andThen => return (← clauses args[2]!) ++ (← clauses args[3]!)
  | some ``Cond.verify => clauses args[1]!
  | some ``Cond.cast => clauses args[1]!
  | some ``Cond.orIf =>
    let a := "; ".intercalate (← clauses args[2]!)
    let b := "; ".intercalate (← clauses args[3]!)
    return [s!"either ({a}) or ({b})"]
  | some ``Cond.prim => return [← primClause args[2]!]
  | _ => return [s!"{← render e} holds"]

/-- The name of an opcode byte the compiler emits. -/
def opName (b : UInt8) : String :=
  match b.toNat with
  | 0x00 => "OP_0"
  | 0x63 => "OP_IF"
  | 0x67 => "OP_ELSE"
  | 0x68 => "OP_ENDIF"
  | 0x69 => "OP_VERIFY"
  | 0x75 => "OP_DROP"
  | 0x7c => "OP_SWAP"
  | 0x82 => "OP_SIZE"
  | 0x87 => "OP_EQUAL"
  | 0x88 => "OP_EQUALVERIFY"
  | 0x93 => "OP_ADD"
  | 0x9c => "OP_NUMEQUAL"
  | 0xa6 => "OP_RIPEMD160"
  | 0xa8 => "OP_SHA256"
  | 0xa9 => "OP_HASH160"
  | 0xaa => "OP_HASH256"
  | 0xac => "OP_CHECKSIG"
  | 0xb1 => "OP_CHECKLOCKTIMEVERIFY"
  | 0xb2 => "OP_CHECKSEQUENCEVERIFY"
  | 0xba => "OP_CHECKSIGADD"
  | n => if 0x51 ≤ n ∧ n ≤ 0x60 then s!"OP_{n - 0x50}" else s!"OP_UNKNOWN_{n}"

/-- Two hex digits of a byte. -/
def hexByte (b : UInt8) : String :=
  let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

/-- A token with known bytes, as it reads in a script listing. -/
def showToken (opcode : UInt8) (data : List UInt8) : String :=
  if data.isEmpty then opName opcode else s!"<0x{String.join (data.map hexByte)}>"

/-- Evaluate a closed token to its opcode and payload. -/
unsafe def evalTokenUnsafe (t : Expr) : MetaM (UInt8 × List UInt8) := do
  let e ← mkAppM ``Prod.mk #[← mkAppM ``Token.opcode #[t], ← mkAppM ``Token.data #[t]]
  evalExpr (UInt8 × List UInt8) (← inferType e) e

/-- Evaluate a closed token to its opcode and payload. -/
@[implemented_by evalTokenUnsafe]
opaque evalToken (t : Expr) : MetaM (UInt8 × List UInt8)

/-- A token as it reads in a script listing: known bytes by name or hex, a
push of a parameter as `<name>`. -/
def renderToken (t : Expr) : MetaM String := do
  let t ← instantiateMVars t
  if !t.hasFVar then
    let (op, data) ← evalToken t
    return showToken op data
  match t.getAppFn.constName? with
  | some ``pushToken => return s!"<{← render t.appArg!}>"
  | some ``pushNum => return s!"<{← render t.appArg!}>"
  | _ => return s!"<{← render t}>"

/-- The tokens of a token list, read off its spine. -/
partial def renderTokens (e : Expr) : MetaM (List String) := do
  let e ← whnf e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``List.nil => return []
  | some ``List.cons => return (← renderToken args[1]!) :: (← renderTokens args[2]!)
  | _ => return [s!"<{← render e}>"]

/-- The tapscript opcodes of a policy, as one line. -/
def scriptLine (c : Expr) : MetaM String := do
  let ts ← mkAppM ``Cond.tokens #[mkConst ``Prim.spec, mkConst ``Backend.tapscript, c]
  return " ".intercalate (← renderTokens ts)

/-- The branch names of a definition made by `policy` or `taproot`, with its
branch function applied to the symbolic parameters of each branch. -/
def withBranches {α : Type} (n : Name)
    (k : Array Expr → List (Name × Expr) → MetaM α) : MetaM α := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? (n ++ `Branch)
    | throwError "{n} was not defined by `policy` or `taproot`"
  let fnInfo ← getConstInfo (n ++ `branch)
  forallTelescope fnInfo.type fun xs _ => do
    let params := xs.pop
    let fn := mkAppN (mkConst (n ++ `branch)) params
    k params (ind.ctors.map fun c => (c.componentsRev.head!, mkApp fn (mkConst c)))

/-- The key line of a definition made by `taproot`, as the reader sees it, or
none for a `policy`. -/
def keyLine (n : Name) (params : Array Expr) : MetaM (Option (String × String)) := do
  let info ← getConstInfo n
  let some value := info.value? | return none
  let body ← instantiateLambda value params
  unless body.isAppOf ``TapOutput.ofBranches do return none
  let key := body.getAppArgs[1]!
  if key.isAppOf ``Option.some && key.appArg!.isConstOf ``TapOutput.numsKey then
    return some ("none: the internal key is the unspendable point H", "unspendable")
  if key.isAppOf ``TapOutput.numsTweakedKey then
    let d ← render key.appArg!
    return some (s!"none: the internal key is the unspendable point H tweaked by {d}",
      s!"unspendable, tweaked by {d}")
  if key.isAppOf ``Option.some then
    let k ← render key.appArg!
    return some (s!"{k} signs (tweaked by the tree)", k)
  let k ← render key
  return some (s!"the key {k} signs (tweaked by the tree)", k)

/-- Evaluate a recorded description. -/
unsafe def evalLinesUnsafe (n : Name) : MetaM (List String) :=
  evalConst (List String) n

/-- Evaluate a recorded description. -/
@[implemented_by evalLinesUnsafe]
opaque evalLines (n : Name) : MetaM (List String)

/-- Print each branch of a `policy` or `taproot` definition as a sentence,
or the recorded description of a `machine` or `compiled` block. -/
def explain (n : Name) : MetaM MessageData := do
  if (← getEnv).contains (n ++ `explanation) then
    return m!"{"\n".intercalate (← evalLines (n ++ `explanation))}"
  withBranches n fun params bs => do
    let mut lines := #[]
    if let some (keyPath, _) ← keyLine n params then
      lines := lines.push s!"key path: {keyPath}"
    for (b, e) in bs do
      lines := lines.push s!"{b}: {"; ".intercalate (← clauses e)}"
    return m!"{"\n".intercalate lines.toList}"

/-- Print the opcodes of a `policy` (whole script, then each branch) or of a
`taproot` output (key, then each leaf). -/
def script (n : Name) : MetaM MessageData :=
  withBranches n fun params bs => do
    let mut lines := #[]
    match ← keyLine n params with
    | some (_, k) =>
      lines := lines.push s!"key: {k}"
      for (b, e) in bs do
        lines := lines.push s!"leaf {b}: {← scriptLine e}"
    | none =>
      lines := lines.push s!"script: {← scriptLine (mkAppN (mkConst n) params)}"
      for (b, e) in bs do
        lines := lines.push s!"branch {b}: {← scriptLine e}"
    return m!"{"\n".intercalate lines.toList}"

end Surface

/-- `#explain n`: each branch of a `policy` or `taproot` definition as a
sentence, or a `machine` or `compiled` block in words. -/
syntax (name := explainCmd) "#explain " ident : command

/-- `#script n`: the opcodes of a `policy` or `taproot` definition, per branch
or leaf, with parameters left symbolic. -/
syntax (name := scriptCmd) "#script " ident : command

namespace Surface

open Lean Elab Command Term Meta

/-- Elaborate `#explain n`. A `compiled` block declares no constant of its
own name, so `n` is also found through `n.explanation`. -/
@[command_elab explainCmd] def elabExplain : CommandElab := fun stx => do
  let msg ← liftTermElabM do
    let n ← try realizeGlobalConstNoOverloadWithInfo stx[1] catch _ => do
      let e ← realizeGlobalConstNoOverloadWithInfo (mkIdent (stx[1].getId ++ `explanation))
      pure e.getPrefix
    explain n
  logInfoAt stx msg

/-- Elaborate `#script n`. -/
@[command_elab scriptCmd] def elabScript : CommandElab := fun stx => do
  let msg ← liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
    script n
  logInfoAt stx msg

end Surface

end LeanScript
