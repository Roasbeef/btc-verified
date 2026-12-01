import LeanScript.Primitive

/-!
  # Conditions

  A condition is a tree of primitives under four combinators, indexed by
  what its compiled fragment leaves on the stack:

  * `prim p` — a primitive leaf;
  * `andThen a b` — `a` (a `.verify` condition) then `b`: both must hold;
    the witness is `a`'s items above `b`'s;
  * `orIf a b` — `OP_IF a OP_ELSE b OP_ENDIF`: a selector item on top of the
    chosen branch's items picks `a` (`[0x01]`) or `b` (empty);
  * `cast a` — `a OP_1`: a `.verify` condition as a `.bool` one;
  * `verify a` — `a OP_VERIFY`: a `.bool` condition as a `.verify` one.

  Each definition here is a structural recursion that defers to the
  `Primitive` record at the leaves: the tokens and bytes (`tokens`,
  `compile`), well-formedness, the positional meaning `Eval` (exactly which
  witness items, top first, the fragment consumes and what it yields), the
  stack-free meaning `Holds` over an `Offer`, the satisfier, and the
  resource bounds `peak`, `sigChecks` and `size`.

  The sketch's `orIf` needed both branches to be `.bool`; here the branches
  may have either shape (the `ENDIF` merges like results), and `verify`
  replaces separate `…VERIFY` forms of every primitive.
-/

namespace LeanScript

open BtcLean.Script

/-- Conditions over a primitive family `P`, indexed by what they leave on the
stack. -/
inductive Cond (P : Out → Type) : Out → Type where
  /-- A primitive leaf. -/
  | prim {o : Out} (p : P o) : Cond P o
  /-- Run a `.verify` condition, then another condition. -/
  | andThen {o : Out} (a : Cond P .verify) (b : Cond P o) : Cond P o
  /-- Choose one of two conditions with a witness selector
  (`OP_IF a OP_ELSE b OP_ENDIF`). -/
  | orIf {o : Out} (a b : Cond P o) : Cond P o
  /-- A `.verify` condition that then pushes true (`a OP_1`). -/
  | cast (a : Cond P .verify) : Cond P .bool
  /-- A `.bool` condition that must be true (`a OP_VERIFY`). -/
  | verify (a : Cond P .bool) : Cond P .verify

namespace Cond

variable {P : Out → Type} (L : Primitive P)

/-- The tokens a condition compiles to on a backend. -/
def tokens (b : Backend) : {o : Out} → Cond P o → List Token
  | _, .prim p => L.tokens b p
  | _, .andThen a c => tokens b a ++ tokens b c
  | _, .orIf a c =>
    opToken 0x63 :: (tokens b a ++ (opToken 0x67 :: (tokens b c ++ [opToken 0x68])))
  | _, .cast a => tokens b a ++ [opToken 0x51]
  | _, .verify a => tokens b a ++ [opToken 0x69]

/-- The script bytes a condition compiles to on a backend. -/
def compile (b : Backend) {o : Out} (c : Cond P o) : List UInt8 :=
  encodeTokens (tokens L b c)

/-- Whether every primitive of a condition is well formed for a backend. -/
def wellFormed (b : Backend) : {o : Out} → Cond P o → Bool
  | _, .prim p => L.wellFormed b p
  | _, .andThen a c => wellFormed b a && wellFormed b c
  | _, .orIf a c => wellFormed b a && wellFormed b c
  | _, .cast a => wellFormed b a
  | _, .verify a => wellFormed b a

/-- The positional meaning: on witness items `w` (top first, exactly those
the fragment consumes) the condition yields `v` under the spend. -/
def Eval (env : Env) : {o : Out} → Cond P o → List (List UInt8) → Bool → Prop
  | _, .prim p, w, v => L.eval env p w v
  | _, .andThen a c, w, v => ∃ wa wc, w = wa ++ wc ∧ Eval env a wa true ∧ Eval env c wc v
  | _, .orIf a c, w, v => ∃ sel rest, w = sel :: rest ∧
      ((env.selects sel = some true ∧ Eval env a rest v) ∨
        (env.selects sel = some false ∧ Eval env c rest v))
  | _, .cast a, w, v => Eval env a w true ∧ v = true
  | _, .verify a, w, v => Eval env a w true ∧ v = true

/-- The stack-free meaning: the condition holds for an offer. -/
def Holds (offer : Offer) : {o : Out} → Cond P o → Prop
  | _, .prim p => L.holds offer p
  | _, .andThen a c => Holds offer a ∧ Holds offer c
  | _, .orIf a c => Holds offer a ∨ Holds offer c
  | _, .cast a => Holds offer a
  | _, .verify a => Holds offer a

/-- The satisfier: witness items (top first) making the condition true,
built from material. It prefers the first branch of a choice. -/
def satisfy (env : Env) (m : Material) : {o : Out} → Cond P o → Option (List (List UInt8))
  | _, .prim p => L.satisfy env m p
  | _, .andThen a c => do
    let wa ← satisfy env m a
    let wc ← satisfy env m c
    pure (wa ++ wc)
  | _, .orIf a c =>
    match satisfy env m a with
    | some wa => some ([1] :: wa)
    | none => (satisfy env m c).map (List.cons [])
  | _, .cast a => satisfy env m a
  | _, .verify a => satisfy env m a

/-- Stack elements a condition needs above its starting depth while it runs
(an upper bound). -/
def peak : {o : Out} → Cond P o → Nat
  | _, .prim p => L.peak p
  | _, .andThen a c => max (peak a) (peak c)
  | _, .orIf a c => max (peak a) (peak c)
  | _, .cast a => max (peak a) 1
  | _, .verify a => peak a

/-- Signature checks a condition may perform on any one execution path. -/
def sigChecks : {o : Out} → Cond P o → Nat
  | _, .prim p => L.sigChecks p
  | _, .andThen a c => sigChecks a + sigChecks c
  | _, .orIf a c => max (sigChecks a) (sigChecks c)
  | _, .cast a => sigChecks a
  | _, .verify a => sigChecks a

/-- The compiled size in bytes, computed by recursion. -/
def size (b : Backend) : {o : Out} → Cond P o → Nat
  | _, .prim p => (encodeTokens (L.tokens b p)).length
  | _, .andThen a c => size b a + size b c
  | _, .orIf a c => size b a + size b c + 3
  | _, .cast a => size b a + 1
  | _, .verify a => size b a + 1

end Cond

end LeanScript
