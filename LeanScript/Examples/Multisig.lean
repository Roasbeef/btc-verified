import LeanScript.Sign
import LeanScript.Surface.Policy

/-!
  # Example: two of three

  `<a> OP_CHECKSIG <b> OP_CHECKSIGADD <c> OP_CHECKSIGADD <2> OP_NUMEQUAL`

  Checked claims:
  * `twoOfThree_eq_core`: `twoOfThree` is `Policy.thresh 2 [a, b, c]`.
  * `twoOfThree_wellFormed`: well formed for 32-byte keys.
  * `twoOfThree_spend`: every spend the Taproot rule accepts through the
    leaf is signed by two of the three keys, taken in order (a sublist of
    `[a, b, c]` of length two whose keys all have a non-empty witness item
    verifying under the spend).
-/

namespace LeanScript.Examples

open BtcLean BtcLean.Script

/-- The two-of-three policy. -/
policy twoOfThree (a b c : List UInt8) where
  | signed => multi 2 [a, b, c]

/-- Two of three is the core threshold term. -/
theorem twoOfThree_eq_core (a b c : List UInt8) :
    twoOfThree a b c = Policy.thresh 2 [a, b, c] := rfl

/-- Two of three is well formed for 32-byte keys. -/
theorem twoOfThree_wellFormed {a b c : List UInt8} (ha : a.length = 32) (hb : b.length = 32)
    (hc : c.length = 32) : (twoOfThree a b c).wellFormed = true := by
  simp [twoOfThree, Policy.thresh, Policy.wellFormed, Cond.wellFormed, Prim.spec,
    Prim.wellFormed, keyLength, ha, hb, hc]

/-- **The two-of-three theorem.** Every spend the Taproot rule (with
TAPROOT, CLTV and CSV) accepts through the two-of-three leaf, for 32-byte
keys, is signed by two of the keys: some sublist of `[a, b, c]` of length
two has, for each key, a non-empty witness item verifying under the
spend. -/
theorem twoOfThree_spend {a b c : List UInt8} (ha : a.length = 32) (hb : b.length = 32)
    (hc : c.length = 32) {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) (ctx : SpendContext)
    {program control : List UInt8} {cb : Taproot.ControlBlock}
    (hcb : Taproot.ControlBlock.parse control = some cb)
    (hversion : cb.leafVersion = tapscriptLeafVersion)
    (hpath : Taproot.verifyScriptPath program control (twoOfThree a b c).compile = true)
    {stack : List (List UInt8)}
    (h : verifyTaproot flags ctx (Leaf.witness stack (twoOfThree a b c).compile control)
      program = .ok ()) :
    ∃ signers : List (List UInt8), signers.Sublist [a, b, c] ∧ signers.length = 2 ∧
      ∀ key ∈ signers, ∃ sig ∈ stack, sig ≠ [] ∧
        (leafEnv ctx (twoOfThree a b c).compile).sigOk sig key = true :=
  holds_of_verifyTaproot (twoOfThree a b c) (twoOfThree_wellFormed ha hb hc) hcltv hcsv ctx hcb
    hversion hpath h

end LeanScript.Examples
