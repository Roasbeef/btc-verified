import LeanScript.TaprootRule
import LeanScript.Sign

/-!
  # The leaf interface of the tree layer

  A Taproot output's tree is built from `LeafSpec exec`s: everything the
  tree layer needs to know about one leaf, against a leaf execution rule
  `exec` (`stockExec` for the repository's interpreter; an extended
  interpreter supplies its own). A leaf is

  * its committed bytes: leaf `version` (usable: even, not `0x50`) and
    `script`;
  * its meaning: `Accepts flags ctx annex weight stack`, an acceptance
    predicate over the spend and the stack items (top first), with
    `sound` (an accepting run of `exec` satisfies it, under the flag
    precondition `Pre`) and `complete` (it makes `exec` accept, under `Pre`
    and the resource side condition `Side`);
  * its stack-free meaning `Holds`, implied by `Accepts`, which protocol
    reasoning consumes;
  * an optional satisfier: stack items for a spend from a signing oracle
    and secrets, `satisfy_sound` (they make `exec` accept under any weight
    covering their bytes, with no annex) and `satisfy_complete` (it
    succeeds when `Satisfiable` holds). A leaf without one returns `none`
    and is never `Satisfiable`.

  Compiled conditions (`LeafSpec.cond`) and foreign raw leaves
  (`LeafSpec.raw`) are the two stock instances (`CondLeaf.lean`); a
  hand-proved program leaf is a third kind, built directly.
-/

namespace LeanScript

open BtcLean BtcLean.Script

/-- One leaf of a Taproot tree with its meaning and proofs, against a leaf
execution rule. -/
structure LeafSpec (exec : LeafExec) where
  /-- The leaf version the script is committed under. -/
  version : UInt8
  /-- The leaf script bytes. -/
  script : List UInt8
  /-- The leaf version is usable in a control block. -/
  validVersion : validLeafVersion version = true
  /-- The flags the leaf's proofs need (e.g. CLTV and CSV active). -/
  Pre : Flags → Prop
  /-- The meaning of a revealed leaf on its stack items (top first), given
  the flags, the spend, the annex and the validation weight. -/
  Accepts : Flags → SpendContext → Option (List UInt8) → Int → List (List UInt8) → Prop
  /-- The resource side condition under which the meaning suffices for
  acceptance (stack room, weight). -/
  Side : Flags → SpendContext → Option (List UInt8) → Int → List (List UInt8) → Prop
  /-- The stack-free meaning of a revealed leaf. -/
  Holds : SpendContext → Option (List UInt8) → List (List UInt8) → Prop
  /-- An accepting run satisfies the meaning. -/
  sound : ∀ {flags ctx annex weight stack}, Pre flags →
    exec flags ctx annex weight version script stack = .ok () →
    Accepts flags ctx annex weight stack
  /-- The meaning, with the side condition, makes the run accept. -/
  complete : ∀ {flags ctx annex weight stack}, Pre flags →
    Side flags ctx annex weight stack → Accepts flags ctx annex weight stack →
    exec flags ctx annex weight version script stack = .ok ()
  /-- The meaning implies the stack-free meaning. -/
  holds_of_accepts : ∀ {flags ctx annex weight stack},
    Accepts flags ctx annex weight stack → Holds ctx annex stack
  /-- Stack items (top first) spending the leaf, from a signing oracle and
  secrets. -/
  satisfy : SpendContext → Signer → List (List UInt8) → Option (List (List UInt8))
  /-- When the satisfier is guaranteed to succeed. -/
  Satisfiable : SpendContext → Signer → List (List UInt8) → Prop
  /-- What the satisfier returns runs successfully, without annex, under any
  validation weight covering its bytes. -/
  satisfy_sound : ∀ {flags ctx signer secrets stack} {weight : Int}, Pre flags →
    satisfy ctx signer secrets = some stack → (weightOf stack : Int) ≤ weight →
    exec flags ctx none weight version script stack = .ok ()
  /-- The satisfier succeeds when the leaf is satisfiable. -/
  satisfy_complete : ∀ {ctx signer secrets}, Satisfiable ctx signer secrets →
    (satisfy ctx signer secrets).isSome = true

namespace LeafSpec

variable {exec : LeafExec}

/-- The leaf version and script a leaf is committed as. -/
def key (leaf : LeafSpec exec) : UInt8 × List UInt8 := (leaf.version, leaf.script)

end LeafSpec

end LeanScript
