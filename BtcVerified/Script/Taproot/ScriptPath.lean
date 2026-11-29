import BtcVerified.Script.Taproot.ControlBlock
import BtcVerified.Script.Taproot.Tweak
/-!
  # BIP341 script-path commitment check

  When a Taproot spend reveals a script `s` and a control block `c`, BIP341
  ("Script validation rules") checks that `s` is committed to by the output
  key `q` (the 32-byte witness program):

  1. `c` parses (`ControlBlock.parse`): length `33 + 32m`, `m ≤ 128`; this
     gives the leaf version `v`, the parity bit, the internal key `p` and the
     path `e_0 … e_{m-1}`;
  2. `k_0 = hash_TapLeaf(v ‖ compact_size(size of s) ‖ s)`, and
     `k_{j+1} = hash_TapBranch` of `k_j` and `e_j` in sorted order; the root
     is `k_m`;
  3. `P = lift_x(int(p))` (fail if it does not lift), `t = int(hash_TapTweak(p ‖ k_m))`
     (fail if `t ≥ n`), `Q = P + t⋅G`;
  4. fail unless `x(Q) = q` and `y(Q) mod 2` equals `c[0] & 1`.

  Steps 3–4 reuse `tweakPubKey`. The output key must itself be 32 bytes — a
  v1 witness program of any other length is not a Taproot output at all.

  Checked claims:

  * `verifyScriptPath_eq_false_of_parse_eq_none`, in particular
    `verifyScriptPath_eq_false_of_length`: a control block that does not
    parse (any length not `33 + 32m` with `m ≤ 128`) never verifies.
  * `verifyScriptPath_eq_false_of_outputKey_length_ne`: an output key that is
    not 32 bytes never verifies.
  * `verifyScriptPath_eq_true_iff`: verification succeeds exactly when the
    control block parses and the internal key tweaked towards the recomputed
    root is the output key with the advertised parity.
-/

namespace BtcVerified.Script.Taproot

/-- The merkle root a control block and a revealed script commit to: the
script's `TapLeaf` hash under the block's leaf version, walked up the block's
path. -/
def ControlBlock.merkleRoot (cb : ControlBlock) (script : List UInt8) : List UInt8 :=
  merkleRootOfPath (tapLeafHash cb.leafVersion script) cb.path

/-- BIP341 script-path verification: whether the control block proves that
`script` is committed to by the 32-byte x-only `outputKey`. -/
def verifyScriptPath (outputKey controlBlock script : List UInt8) : Bool :=
  if outputKey.length = 32 then
    match ControlBlock.parse controlBlock with
    | none => false
    | some cb =>
      match tweakPubKey cb.internalKey (cb.merkleRoot script) with
      | none => false
      | some (odd, q) => q == outputKey && odd == cb.outputKeyOddY
  else false

/-- A control block that does not parse never verifies a script path. -/
theorem verifyScriptPath_eq_false_of_parse_eq_none (outputKey : List UInt8)
    {controlBlock : List UInt8} (script : List UInt8) (h : ControlBlock.parse controlBlock = none) :
    verifyScriptPath outputKey controlBlock script = false := by
  simp [verifyScriptPath, h]

/-- A control block whose length is not `33 + 32m` for any `m ≤ 128` never
verifies a script path. -/
theorem verifyScriptPath_eq_false_of_length (outputKey : List UInt8) {controlBlock : List UInt8}
    (script : List UInt8)
    (h : ∀ m, m ≤ ControlBlock.maxPathLength → controlBlock.length ≠ 33 + 32 * m) :
    verifyScriptPath outputKey controlBlock script = false :=
  verifyScriptPath_eq_false_of_parse_eq_none _ _ (ControlBlock.parse_eq_none_of_length h)

/-- An output key that is not 32 bytes never verifies a script path. -/
theorem verifyScriptPath_eq_false_of_outputKey_length_ne {outputKey : List UInt8}
    (controlBlock script : List UInt8) (h : outputKey.length ≠ 32) :
    verifyScriptPath outputKey controlBlock script = false := by
  simp [verifyScriptPath, h]

/-- Script-path verification succeeds exactly when the output key is 32
bytes, the control block parses, and tweaking its internal key towards the
root recomputed from the script and path yields the output key with the
parity the control block advertises. -/
theorem verifyScriptPath_eq_true_iff (outputKey controlBlock script : List UInt8) :
    verifyScriptPath outputKey controlBlock script = true ↔
      outputKey.length = 32 ∧ ∃ cb, ControlBlock.parse controlBlock = some cb ∧
        tweakPubKey cb.internalKey (cb.merkleRoot script) = some (cb.outputKeyOddY, outputKey) := by
  unfold verifyScriptPath
  split_ifs with hlen
  · simp only [hlen, true_and]
    split
    · simp_all
    · rename_i cb hcb
      split
      · simp_all
      · rename_i odd q htw
        simp only [hcb, Option.some.injEq, exists_eq_left', htw, Bool.and_eq_true, beq_iff_eq,
          Prod.mk.injEq]
        tauto
  · simp [hlen]

end BtcVerified.Script.Taproot
