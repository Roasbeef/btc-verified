import LeanScript.LeafSpec

/-!
  # Stock leaves: compiled conditions and raw scripts

  The two instances of the leaf interface for the repository's own
  interpreter (`stockExec`):

  * `LeafSpec.cond L c hwf`: a well-formed `.bool` condition compiled for
    tapscript (leaf version `0xc0`). Its meaning is `Cond.Eval` under the
    spend's tapscript checker for the leaf (with the witness's annex), its
    stack-free meaning `Cond.Holds` of the offer of the stack items, its
    flag precondition CLTV and CSV, and its side condition room for the
    condition's peak above the stack items plus weight for their bytes.
    The proofs are layer (a)'s `Cond.eval_of_accepted` and
    `Cond.accepted_of_eval`. Its satisfier signs the leaf's signature hash
    through the oracle (`signedMaterial`), runs `Cond.satisfy`, and keeps
    the result only when it leaves room for the condition's peak.
  * `LeafSpec.raw v s hv`: foreign script bytes under a usable leaf version,
    whose meaning is the stock run itself and which has no satisfier.

  Checked claims: the fields `sound`, `complete`, `holds_of_accepts`,
  `satisfy_sound` and `satisfy_complete` of both instances.
-/

namespace LeanScript

open BtcLean BtcLean.Script

namespace LeafSpec

variable {P : Out → Type} (L : Primitive P)

/-- The tapscript leaf version is usable. -/
theorem validLeafVersion_tapscript : validLeafVersion tapscriptLeafVersion = true := by decide

/-- The stack items a compiled condition's satisfier offers: those of
`Cond.satisfy` on the oracle-signed material for the leaf, when they leave
room for the condition's peak. -/
def condSatisfy (c : Cond P .bool) (ctx : SpendContext) (signer : Signer)
    (secrets : List (List UInt8)) : Option (List (List UInt8)) :=
  match c.satisfy L (leafEnv ctx (c.compile L .tapscript))
      (signedMaterial ctx (c.compile L .tapscript) signer secrets) with
  | some stack => if stack.length + c.peak L ≤ 1000 then some stack else none
  | none => none

/-- A well-formed `.bool` condition compiled as a tapscript leaf. -/
def cond (c : Cond P .bool) (hwf : c.wellFormed L .tapscript = true) : LeafSpec stockExec where
  version := tapscriptLeafVersion
  script := c.compile L .tapscript
  validVersion := validLeafVersion_tapscript
  Pre flags := flags.checkLockTimeVerify = true ∧ flags.checkSequenceVerify = true
  Accepts _ ctx annex _ stack := c.Eval L (Env.tapscript (ctx.signatureChecker annex
    (some (tapleafHash tapscriptLeafVersion (c.compile L .tapscript))))) stack true
  Side _ _ _ weight stack := stack.length + c.peak L ≤ 1000 ∧ (weightOf stack : Int) ≤ weight
  Holds ctx annex stack := c.Holds L (Offer.ofWitness (Env.tapscript (ctx.signatureChecker annex
    (some (tapleafHash tapscriptLeafVersion (c.compile L .tapscript))))) stack)
  sound hpre h := by
    simp only [stockExec, ite_true] at h
    exact Cond.eval_of_accepted L c hwf hpre.1 hpre.2 h
  complete {_ ctx annex _ _} hpre hside h := by
    simp only [stockExec, ite_true]
    exact Cond.accepted_of_eval L c hwf hpre.1 hpre.2 (signatureSize_spend ctx annex _)
      hside.1 hside.2 h
  holds_of_accepts h := Cond.eval_holds L _ c h
  satisfy := condSatisfy L c
  Satisfiable ctx signer secrets :=
    c.Holds L (Offer.ofMaterial (leafEnv ctx (c.compile L .tapscript))
      (signedMaterial ctx (c.compile L .tapscript) signer secrets)) ∧
    ∀ stack, c.satisfy L (leafEnv ctx (c.compile L .tapscript))
      (signedMaterial ctx (c.compile L .tapscript) signer secrets) = some stack →
      stack.length + c.peak L ≤ 1000
  satisfy_sound {_ ctx _ _ _ _} hpre h hweight := by
    simp only [condSatisfy] at h
    split at h
    · rename_i stack hs
      split_ifs at h with hroom
      cases h
      simp only [stockExec, ite_true]
      exact Cond.accepted_of_satisfy L c hwf hpre.1 hpre.2 (signatureSize_spend ctx none _) hs
        hroom hweight
    · cases h
  satisfy_complete := by
    rintro ctx signer secrets ⟨hholds, hroom⟩
    obtain ⟨stack, hs⟩ := Option.isSome_iff_exists.mp (Cond.satisfy_complete L _ _ c hholds)
    simp [condSatisfy, hs, hroom stack hs]

/-- Foreign script bytes under a usable leaf version: their meaning is the
stock run itself; they have no satisfier. -/
def raw (version : UInt8) (script : List UInt8) (hv : validLeafVersion version = true) :
    LeafSpec stockExec where
  version := version
  script := script
  validVersion := hv
  Pre _ := True
  Accepts flags ctx annex weight stack :=
    stockExec flags ctx annex weight version script stack = .ok ()
  Side _ _ _ _ _ := True
  Holds _ _ _ := True
  sound _ h := h
  complete _ _ h := h
  holds_of_accepts _ := trivial
  satisfy _ _ _ := none
  Satisfiable _ _ _ := False
  satisfy_sound _ h := by cases h
  satisfy_complete h := h.elim

/-- A well-formed `.bool` policy compiled as a tapscript leaf. -/
abbrev policy (c : Policy .bool) (hwf : c.wellFormed = true) : LeafSpec stockExec :=
  cond Prim.spec c hwf

/-- A condition as a tapscript leaf, when it is well formed (checked by
computation). -/
def cond? (c : Cond P .bool) : Option (LeafSpec stockExec) :=
  if hwf : c.wellFormed L .tapscript = true then some (cond L c hwf) else none

/-- A policy as a tapscript leaf, when it is well formed (checked by
computation). -/
abbrev policy? (c : Policy .bool) : Option (LeafSpec stockExec) := cond? Prim.spec c

end LeafSpec

end LeanScript
