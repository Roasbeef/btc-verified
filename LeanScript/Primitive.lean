import LeanScript.Out
import LeanScript.Backend
import LeanScript.Material
import LeanScript.Run

/-!
  # The primitive interface

  LeanScript separates the leaves of a condition (signatures, hash locks,
  time locks, thresholds, and later covenant opcodes) from the combinators
  that compose them (sequencing, branching, casts). The combinators and
  their proofs are written once, over any primitive family `P : Out → Type`
  that supplies a `Primitive P`: its tokens per backend, its well-formedness
  test, its positional meaning on witness items (`eval`), its stack-free
  meaning over an offer (`holds`), its satisfier, its resource bounds, and
  the local facts tying them together. Adding a primitive means supplying
  one more such record (or extending a primitive family and its record);
  no combinator proof changes.

  The two run lemmas are the only facts about the interpreter a primitive
  supplies. `run_complete` says that from a ready state whose stack starts
  with items the primitive evaluates on, the tokens run and leave the
  result on the rest of the stack; `run_sound` says every successful run
  arose that way. Both are stated for tapscript; a backend is added by
  adding its pair.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

/-- Everything the combinators need to know about a family of primitive
conditions `P`, indexed by what each leaves on the stack. -/
structure Primitive (P : Out → Type) where
  /-- The tokens a primitive compiles to on a backend. -/
  tokens : {o : Out} → Backend → P o → List Token
  /-- Whether the primitive is well formed for a backend (key and digest
  lengths, operand ranges). -/
  wellFormed : {o : Out} → Backend → P o → Bool
  /-- The positional meaning: the primitive consumes exactly these witness
  items (top first) and yields this result under the spend. -/
  eval : {o : Out} → Env → P o → List (List UInt8) → Bool → Prop
  /-- The stack-free meaning: the primitive holds for an offer. -/
  holds : {o : Out} → Offer → P o → Prop
  /-- Witness items satisfying the primitive from material, if possible. -/
  satisfy : {o : Out} → Env → Material → P o → Option (List (List UInt8))
  /-- Stack elements needed above the starting depth while it runs. -/
  peak : {o : Out} → P o → Nat
  /-- Signature checks it may perform. -/
  sigChecks : {o : Out} → P o → Nat
  /-- Well-formed primitives emit only plain tokens. -/
  tokens_plain : ∀ {o : Out} {b : Backend} (p : P o), wellFormed b p = true →
    ∀ t ∈ tokens b p, tokenIsPlain t = true
  /-- A `.verify` primitive only ever yields true. -/
  eval_verify : ∀ {env : Env} {w : List (List UInt8)} {v : Bool} (p : P .verify),
    eval env p w v → v = true
  /-- Items a primitive evaluates on in tapscript fit the 520-byte element
  limit when every accepted signature does. -/
  eval_size : ∀ {o : Out} {env : Env} {w : List (List UInt8)} {v : Bool} (p : P o),
    env.backend = .tapscript → env.SignatureSize → eval env p w v → ∀ x ∈ w, x.length ≤ 520
  /-- A primitive yielding true on items holds for the offer of those items. -/
  eval_holds : ∀ {o : Out} {env : Env} {w : List (List UInt8)} (p : P o),
    eval env p w true → holds (Offer.ofWitness env w) p
  /-- The stack-free meaning is monotone in the offer. -/
  holds_mono : ∀ {o : Out} {a b : Offer} (p : P o), a.Le b → holds a p → holds b p
  /-- What the satisfier returns makes the primitive yield true. -/
  satisfy_sound : ∀ {o : Out} {env : Env} {m : Material} {w : List (List UInt8)} (p : P o),
    satisfy env m p = some w → eval env p w true
  /-- The satisfier succeeds whenever the primitive holds for the material's
  offer. -/
  satisfy_complete : ∀ {o : Out} {env : Env} {m : Material} (p : P o),
    holds (Offer.ofMaterial env m) p → (satisfy env m p).isSome = true
  /-- Tapscript run, completeness: from a ready state whose stack is the
  items the primitive evaluates on above `rest`, with room for its peak and
  validation weight for its items, the tokens run and leave the result on
  `rest`, spending at most the items' byte length in weight. -/
  run_complete : ∀ {o : Out} {ctx : Context} {s : ExecState} {w rest : List (List UInt8)}
    {v : Bool} (p : P o), TapContext ctx → wellFormed .tapscript p = true →
    (Env.tapscript ctx.checker).SignatureSize → eval (Env.tapscript ctx.checker) p w v →
    Ready s → s.stack = w ++ rest → s.stack.length + s.altStack.length + peak p ≤ 1000 →
    (weightOf w : Int) ≤ s.validationWeight →
    ∃ s', runTokens ctx (tokens .tapscript p) s = .ok s' ∧ Frame s s' ∧
      s'.stack = o.push v ++ rest ∧ s.validationWeight ≤ s'.validationWeight + weightOf w
  /-- Tapscript run, soundness: every successful run from a ready state
  consumed items the primitive evaluates on and left the result, spending at
  most 50 weight per signature check. -/
  run_sound : ∀ {o : Out} {ctx : Context} {s s' : ExecState} (p : P o), TapContext ctx →
    wellFormed .tapscript p = true → Ready s → runTokens ctx (tokens .tapscript p) s = .ok s' →
    ∃ w rest v, s.stack = w ++ rest ∧ eval (Env.tapscript ctx.checker) p w v ∧
      s'.stack = o.push v ++ rest ∧ Frame s s' ∧
      s.validationWeight ≤ s'.validationWeight + 50 * sigChecks p

end LeanScript
