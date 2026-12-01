import LeanScript.Leaf
import LeanScript.Std.Spec

/-!
  # Policies: conditions over the standard primitives

  The everyday surface of the language: `Policy o` is a condition over the
  standard primitives, with constructors named for what they require and
  the compiler, meanings, satisfier and bounds specialised to
  `Prim.spec`. Every generic theorem (`Cond.executeWitnessScript_iff`,
  `Cond.holds_of_accepted`, `Leaf.verifyTaproot_iff`, …) applies with
  `L := Prim.spec`.

  Resource bounds are computed by recursion on the term, so for a concrete
  policy they close by `decide`: `Policy.size` (script bytes, equal to the
  compiled length, `Policy.size_eq`), `Policy.sigChecks` (signature checks
  on any path; a successful run spends at most 50 validation weight per
  check, `Cond.run_sound`) and `Policy.peak` (stack elements above the
  witness; with `w.length + peak ≤ 1000` the run never hits the stack
  limit, `Cond.run_complete`).

  Checked claims:
  * `Policy.size_eq`: the computed size is the compiled script's length.
  * `Policy.executeWitnessScript_iff`: the main theorem for policies.
  * `Policy.weight_le_of_accepted`: an accepted run of the compiled policy
    spends at most 50 validation weight per possible signature check.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

/-- A condition over the standard primitives. -/
abbrev Policy (o : Out) := Cond Prim o

namespace Policy

/-- A signature by an x-only key (`<key> OP_CHECKSIG`). -/
def pk (key : List UInt8) : Policy .bool := .prim (.pk key)

/-- A 32-byte SHA-256 preimage of a digest. -/
def sha256 (digest : List UInt8) : Policy .bool := .prim (.hash .sha256 digest)

/-- A 32-byte double-SHA-256 preimage of a digest. -/
def hash256 (digest : List UInt8) : Policy .bool := .prim (.hash .hash256 digest)

/-- A 32-byte RIPEMD-160 preimage of a 20-byte digest. -/
def ripemd160 (digest : List UInt8) : Policy .bool := .prim (.hash .ripemd160 digest)

/-- A 32-byte HASH160 preimage of a 20-byte digest. -/
def hash160 (digest : List UInt8) : Policy .bool := .prim (.hash .hash160 digest)

/-- The transaction's lock time is at least `n` (`OP_CHECKLOCKTIMEVERIFY`). -/
def after (n : Nat) : Policy .verify := .prim (.after n)

/-- The input's relative lock time is at least `n` (`OP_CHECKSEQUENCEVERIFY`). -/
def older (n : Nat) : Policy .verify := .prim (.older n)

/-- Exactly `k` of the keys sign (`OP_CHECKSIGADD` chain). -/
def thresh (k : Nat) (keys : List (List UInt8)) : Policy .bool := .prim (.thresh k keys)

/-- The tapscript bytes of a policy. -/
abbrev compile {o : Out} (c : Policy o) : List UInt8 := Cond.compile Prim.spec .tapscript c

/-- The witness version 0 bytes of a policy (no correctness proof yet). -/
abbrev compileWitnessV0 {o : Out} (c : Policy o) : List UInt8 :=
  Cond.compile Prim.spec .witnessV0 c

/-- Whether a policy is well formed for tapscript. -/
abbrev wellFormed {o : Out} (c : Policy o) : Bool := Cond.wellFormed Prim.spec .tapscript c

/-- The compiled size of a policy, by recursion. -/
abbrev size {o : Out} (c : Policy o) : Nat := Cond.size Prim.spec .tapscript c

/-- Signature checks a policy may perform on one path. -/
abbrev sigChecks {o : Out} (c : Policy o) : Nat := Cond.sigChecks Prim.spec c

/-- Stack elements a policy needs above its witness. -/
abbrev peak {o : Out} (c : Policy o) : Nat := Cond.peak Prim.spec c

/-- The stack-free meaning of a policy. -/
abbrev Holds {o : Out} (offer : Offer) (c : Policy o) : Prop := Cond.Holds Prim.spec offer c

/-- The positional meaning of a policy. -/
abbrev Eval {o : Out} (env : Env) (c : Policy o) (w : List (List UInt8)) (v : Bool) : Prop :=
  Cond.Eval Prim.spec env c w v

/-- The satisfier of a policy. -/
abbrev satisfy {o : Out} (env : Env) (m : Material) (c : Policy o) :
    Option (List (List UInt8)) :=
  Cond.satisfy Prim.spec env m c

/-- The computed size of a policy is the length of its compiled script. -/
theorem size_eq {o : Out} (c : Policy o) : c.size = c.compile.length :=
  Cond.size_eq_length Prim.spec .tapscript c

/-- **The main theorem for policies.** A well-formed `.bool` policy's
compiled tapscript is accepted by `ExecuteWitnessScript` on a witness stack
exactly when the policy evaluates to true on it, given CLTV and CSV,
accepted signatures of 50 to 520 bytes, room for the policy's peak and
weight at least the witness's bytes. -/
theorem executeWitnessScript_iff (c : Policy .bool) (hwf : c.wellFormed = true)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) {checker : SignatureChecker}
    (henv : (Env.tapscript checker).SignatureSize) {weight : Int} {w : List (List UInt8)}
    (hroom : w.length + c.peak ≤ 1000) (hweight : (weightOf w : Int) ≤ weight) :
    executeWitnessScript flags .tapscript checker weight c.compile w = .ok () ↔
      c.Eval (Env.tapscript checker) w true :=
  Cond.executeWitnessScript_iff Prim.spec c hwf hcltv hcsv henv hroom hweight

/-- A successful run of a well-formed policy's compiled tapscript from a
ready state spends at most 50 validation weight per possible signature
check. -/
theorem weight_le_of_accepted {o : Out} (c : Policy o) (hwf : c.wellFormed = true)
    {ctx : Context} (hctx : TapContext ctx) {s s' : ExecState} (hs : Ready s)
    (hroom : s.stack.length + s.altStack.length ≤ 1000)
    (h : runTokens ctx (Cond.tokens Prim.spec .tapscript c) s = .ok s') :
    s.validationWeight ≤ s'.validationWeight + 50 * c.sigChecks := by
  obtain ⟨_, _, _, _, _, _, _, hw⟩ := Cond.run_sound Prim.spec hctx c hwf hs hroom h
  exact hw

end Policy

end LeanScript
