import LeanScript.Correctness

/-!
  # A compiled condition as a Taproot leaf

  The interface the tree layer builds on. `verifyTaproot` (BIP341/BIP342
  script-path spending) on a witness that reveals a compiled condition and
  a control block proving it is committed to by the output key accepts
  exactly when the condition evaluates to true on the remaining witness
  items, under the spend's own signature checker for that leaf. Any control
  block that verifies will do: a single-leaf tree (built here) or a path in
  a larger tree (the next stage).

  The spend's checker meets every side condition of the main theorem by
  itself: a BIP340 signature it accepts is 64 or 65 bytes
  (`signatureSize_spend`), and the initial validation weight, the
  witness's serialized size plus 50, covers the witness items' bytes
  (`weightOf_le_witnessSerializedSize`). Only the stack room for the
  condition's peak remains.

  Checked claims:
  * `signatureSize_spend`: the tapscript checker of a spend accepts only
    64- or 65-byte signatures.
  * `weightOf_le_witnessSerializedSize`: a witness's serialized size is at
    least the total length of its items.
  * `Leaf.verifyTaproot_eq`: a script-path spend revealing a committed
    tapscript leaf is `ExecuteWitnessScript` on it with the spend's checker.
  * `Leaf.verifyTaproot_iff`, `Leaf.eval_of_verifyTaproot`: the script-path
    spend of a committed compiled leaf is accepted exactly when the
    condition evaluates to true (the accepted direction needs no room).
  * `Leaf.verifyScriptPath_singleLeaf`: the single-leaf control block
    proves the leaf against the tweaked output key.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Interpreter

/-- The tapscript checker of a spend accepts only 64- or 65-byte signatures,
so every accepted signature is between 50 and 520 bytes. -/
theorem signatureSize_spend (ctx : SpendContext) (annex : Option (List UInt8))
    (leaf : Hash256) : (Env.tapscript (ctx.signatureChecker annex (some leaf))).SignatureSize := by
  intro sig key h
  change (match ctx.checkSchnorrSignature annex _ sig key with
    | .ok () => true
    | .error _ => false) = true at h
  split at h
  · rename_i hok
    by_cases h64 : sig.length = 64
    · omega
    · by_cases h65 : sig.length = 65
      · omega
      · rw [SpendContext.checkSchnorrSignature_of_length_ne ctx annex _ key h64 h65] at hok
        cases hok
  · cases h

/-- A witness's serialized size is at least the total length of its
items. -/
theorem weightOf_le_witnessSerializedSize (w : List (List UInt8)) :
    weightOf w ≤ witnessSerializedSize w := by
  unfold weightOf witnessSerializedSize
  have : (w.map List.length).sum ≤
      (w.map fun e => (CompactSize.encode (UInt64.ofNat e.length)).length + e.length).sum := by
    apply List.sum_le_sum
    intro e _
    omega
  omega

/-- Reversing the items does not change their total length. -/
theorem weightOf_reverse (w : List (List UInt8)) : weightOf w.reverse = weightOf w := by
  simp [weightOf, List.map_reverse, List.sum_reverse]

namespace Leaf

/-- The witness (wire order, bottom first) of a script-path spend: the
condition's stack items (given top first), the leaf script, the control
block. -/
def witness (stack : List (List UInt8)) (script control : List UInt8) : List (List UInt8) :=
  stack.reverse ++ [script, control]

private theorem leafVersion_ne_annex {first : UInt8} (h : first &&& 0xfe = 0xc0) :
    first ≠ 0x50 := by
  rintro rfl
  revert h
  decide

/-- A script-path spend that reveals a script with a control block of leaf
version `0xc0` proving it against the program, and whose control block is
the last witness element, runs `ExecuteWitnessScript` on the script with the
spend's tapscript checker for that leaf, no annex, the witness's serialized
size plus 50 as validation weight, and the remaining items (top first). -/
theorem verifyTaproot_eq {flags : Flags} (ctx : SpendContext) {program control script : List UInt8}
    {cb : Taproot.ControlBlock} (hcb : Taproot.ControlBlock.parse control = some cb)
    (hversion : cb.leafVersion = tapscriptLeafVersion)
    (hpath : Taproot.verifyScriptPath program control script = true)
    (stack : List (List UInt8)) :
    verifyTaproot flags ctx (witness stack script control) program =
      executeWitnessScript flags .tapscript
        (ctx.signatureChecker none (some (tapleafHash tapscriptLeafVersion script)))
        (witnessSerializedSize (witness stack script control) + 50) script stack := by
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, control = first :: rest := by
    cases control with
    | nil => simp [Taproot.ControlBlock.parse] at hcb
    | cons first rest => exact ⟨first, rest, rfl⟩
  have hfirst : first &&& 0xfe = 0xc0 := by
    unfold Taproot.ControlBlock.parse at hcb
    split at hcb
    · simp only [Option.some.injEq] at hcb
      rw [← hcb] at hversion
      exact hversion
    · cases hcb
  have hannex : Taproot.annex? (witness stack script (first :: rest)) = none := by
    unfold Taproot.annex?
    simp [witness, Taproot.annexTag, leafVersion_ne_annex hfirst]
  have hstrip : Taproot.stripAnnex (witness stack script (first :: rest)) =
      witness stack script (first :: rest) := by
    simp [Taproot.stripAnnex, hannex]
  unfold verifyTaproot
  simp only [hannex, hstrip]
  have hrev : (witness stack script (first :: rest)).reverse =
      (first :: rest) :: script :: stack := by
    simp [witness]
  rw [hrev]
  simp only [hcb, hpath, Bool.not_true, Bool.false_eq_true, ite_false, hversion, ite_true]

private theorem weight_le (stack : List (List UInt8)) (script control : List UInt8) :
    (weightOf stack : Int) ≤ witnessSerializedSize (witness stack script control) + 50 := by
  have h₁ := weightOf_le_witnessSerializedSize (witness stack script control)
  have h₂ : weightOf stack ≤ weightOf (witness stack script control) := by
    rw [witness, weightOf_append, weightOf_reverse]
    omega
  omega

/-- **A compiled condition as a Taproot leaf.** With TAPROOT, CLTV and CSV
active, a control block of leaf version `0xc0` that proves the compiled
well-formed `.bool` condition is committed to by the 32-byte program, and
room for the condition's peak above the stack items, `verifyTaproot` accepts
the witness revealing the leaf exactly when the condition evaluates to true
on the stack items under the spend's checker for that leaf (no annex). -/
theorem verifyTaproot_iff {P : Out → Type} (L : Primitive P) (c : Cond P .bool)
    (hwf : c.wellFormed L .tapscript = true) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {program control : List UInt8} {cb : Taproot.ControlBlock}
    (hcb : Taproot.ControlBlock.parse control = some cb)
    (hversion : cb.leafVersion = tapscriptLeafVersion)
    (hpath : Taproot.verifyScriptPath program control (c.compile L .tapscript) = true)
    {stack : List (List UInt8)} (hroom : stack.length + c.peak L ≤ 1000) :
    verifyTaproot flags ctx (witness stack (c.compile L .tapscript) control) program = .ok () ↔
      c.Eval L (Env.tapscript (ctx.signatureChecker none
        (some (tapleafHash tapscriptLeafVersion (c.compile L .tapscript))))) stack true := by
  rw [verifyTaproot_eq ctx hcb hversion hpath]
  exact Cond.executeWitnessScript_iff L c hwf hcltv hcsv (signatureSize_spend ctx none _) hroom
    (weight_le _ _ _)

/-- An accepted script-path spend of a committed compiled leaf makes the
condition evaluate to true on its stack items, with no resource side
condition. -/
theorem eval_of_verifyTaproot {P : Out → Type} (L : Primitive P) (c : Cond P .bool)
    (hwf : c.wellFormed L .tapscript = true) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {program control : List UInt8} {cb : Taproot.ControlBlock}
    (hcb : Taproot.ControlBlock.parse control = some cb)
    (hversion : cb.leafVersion = tapscriptLeafVersion)
    (hpath : Taproot.verifyScriptPath program control (c.compile L .tapscript) = true)
    {stack : List (List UInt8)}
    (h : verifyTaproot flags ctx (witness stack (c.compile L .tapscript) control) program =
      .ok ()) :
    c.Eval L (Env.tapscript (ctx.signatureChecker none
      (some (tapleafHash tapscriptLeafVersion (c.compile L .tapscript))))) stack true := by
  rw [verifyTaproot_eq ctx hcb hversion hpath] at h
  exact Cond.eval_of_accepted L c hwf hcltv hcsv h

/-- The control block of a single-leaf tree: leaf version `0xc0` with the
output key's parity bit, then the internal key, and no path. -/
def singleLeafControl (internalKey : List UInt8) (odd : Bool) : List UInt8 :=
  (if odd then 0xc1 else 0xc0) :: internalKey

/-- The single-leaf control block parses to leaf version `0xc0`, the given
parity and internal key, and an empty path. -/
theorem parse_singleLeafControl {internalKey : List UInt8} (hk : internalKey.length = 32)
    (odd : Bool) :
    Taproot.ControlBlock.parse (singleLeafControl internalKey odd) =
      some ⟨0xc0, odd, internalKey, []⟩ := by
  have hvalid : Taproot.ControlBlock.ValidLength (singleLeafControl internalKey odd).length := by
    simp [singleLeafControl, hk, Taproot.ControlBlock.ValidLength]
  unfold Taproot.ControlBlock.parse
  simp only [singleLeafControl, List.length_cons, hk]
  cases odd <;> simp +decide [List.take_of_length_le (by omega : internalKey.length ≤ 32)]

/-- In a single-leaf tree whose internal key tweaked by the leaf's hash is
the output key `q` with parity `odd`, the single-leaf control block proves
the leaf script against `q`. -/
theorem verifyScriptPath_singleLeaf {internalKey script q : List UInt8} {odd : Bool}
    (hk : internalKey.length = 32)
    (htweak : Taproot.tweakPubKey internalKey (Taproot.tapLeafHash tapscriptLeafVersion script) =
      some (odd, q)) :
    Taproot.verifyScriptPath q (singleLeafControl internalKey odd) script = true := by
  rw [Taproot.verifyScriptPath_eq_true_iff]
  refine ⟨Taproot.tweakPubKey_outputKey_length htweak, _, parse_singleLeafControl hk odd, ?_⟩
  simpa [Taproot.ControlBlock.merkleRoot, Taproot.merkleRootOfPath, tapscriptLeafVersion]
    using htweak

end Leaf

end LeanScript
