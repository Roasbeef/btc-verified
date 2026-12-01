import LeanScript.Sign
import LeanScript.Surface.Policy

/-!
  # Example: a hot/cold vault

  `cold` may spend at any time; `hot` may spend once the input's relative
  lock time reaches `delay` blocks:

  `OP_IF <cold> OP_CHECKSIG OP_ELSE <delay> OP_CHECKSEQUENCEVERIFY OP_DROP
  <hot> OP_CHECKSIG OP_ENDIF`

  It is written with named branches (`policy`); `vault_eq_core` keeps the
  hand-written core term it stands for.

  Checked claims:
  * `vault_eq_core`: `vault` is the hand-written `orIf` term.
  * `vault_wellFormed`: the vault is well formed for 32-byte keys and a
    delay below `2 ^ 31`.
  * `vault_spend`: every spend the Taproot rule accepts through the vault
    leaf is signed by `cold`, or is signed by `hot` in a transaction of
    version at least 2 whose input sequence, as a BIP68 block count, is at
    least `delay`.
-/

namespace LeanScript.Examples

open BtcLean BtcLean.Script

/-- The vault policy. -/
policy vault (cold hot : List UInt8) (delay : Nat) where
  | cold => sig cold
  | hot  => older delay, sig hot

/-- The vault is the hand-written core term. -/
theorem vault_eq_core (cold hot : List UInt8) (delay : Nat) :
    vault cold hot delay =
      .orIf (Policy.pk cold) (.andThen (Policy.older delay) (Policy.pk hot)) := rfl

/-- The vault is well formed for 32-byte keys and a delay below `2 ^ 31`. -/
theorem vault_wellFormed {cold hot : List UInt8} {delay : Nat} (hc : cold.length = 32)
    (hh : hot.length = 32) (hd : delay < 2 ^ 31) : (vault cold hot delay).wellFormed = true := by
  simp [vault, Policy.pk, Policy.older, Policy.wellFormed, Cond.wellFormed, Prim.spec,
    Prim.wellFormed, keyLength, hc, hh, show delay < 2147483648 by omega]

/-- A block-count delay is unchanged by the BIP68 mask. -/
theorem land_mask_of_lt {d : Nat} (hd : d < 2 ^ 16) :
    d &&& SpendContext.sequenceLockTimeMask = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 16
  · have hbits : ∀ j < 16, SpendContext.sequenceLockTimeMask.testBit j = true := by
      unfold SpendContext.sequenceLockTimeMask
      decide
    simp [hbits i hi]
  · have : d.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

/-- A relative lock time of `delay < 2 ^ 16` blocks is satisfied only by a
transaction of version at least 2 whose input's sequence is a block count of
at least `delay`. -/
theorem checkSequence_blocks {ctx : SpendContext} {delay : Nat} (hd : delay < 2 ^ 16)
    (h : ctx.checkSequence delay = true) :
    ∃ input, ctx.input = some input ∧ 2 ≤ ctx.tx.body.version ∧
      input.sequence.toNat &&& SpendContext.sequenceLockTimeMask <
        SpendContext.sequenceLockTimeTypeFlag ∧
      delay ≤ input.sequence.toNat &&& SpendContext.sequenceLockTimeMask := by
  unfold SpendContext.checkSequence at h
  split at h
  · cases h
  · rename_i input hin
    simp only [Int.toNat_natCast, land_mask_of_lt hd, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.or_eq_true] at h
    obtain ⟨⟨⟨hv, -⟩, htype⟩, hle⟩ := h
    refine ⟨input, hin, hv, ?_, hle⟩
    rcases htype with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h1
    · unfold SpendContext.sequenceLockTimeTypeFlag at h2; omega

/-- **The vault theorem.** Every spend the Taproot rule (with TAPROOT, CLTV
and CSV) accepts through the vault leaf, for 32-byte keys and a delay below
`2 ^ 16` blocks, is signed by `cold` (a non-empty witness item verifies for
it under the spend), or is signed by `hot` in a transaction of version at
least 2 whose input sequence, as a BIP68 block count, is at least
`delay`. -/
theorem vault_spend {cold hot : List UInt8} {delay : Nat} (hc : cold.length = 32)
    (hh : hot.length = 32) (hd : delay < 2 ^ 16) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {program control : List UInt8} {cb : Taproot.ControlBlock}
    (hcb : Taproot.ControlBlock.parse control = some cb)
    (hversion : cb.leafVersion = tapscriptLeafVersion)
    (hpath : Taproot.verifyScriptPath program control (vault cold hot delay).compile = true)
    {stack : List (List UInt8)}
    (h : verifyTaproot flags ctx (Leaf.witness stack (vault cold hot delay).compile control)
      program = .ok ()) :
    (∃ sig ∈ stack, sig ≠ [] ∧ (leafEnv ctx (vault cold hot delay).compile).sigOk sig cold) ∨
      ((∃ sig ∈ stack, sig ≠ [] ∧ (leafEnv ctx (vault cold hot delay).compile).sigOk sig hot) ∧
        ∃ input, ctx.input = some input ∧ 2 ≤ ctx.tx.body.version ∧
          input.sequence.toNat &&& SpendContext.sequenceLockTimeMask <
            SpendContext.sequenceLockTimeTypeFlag ∧
          delay ≤ input.sequence.toNat &&& SpendContext.sequenceLockTimeMask) := by
  have hholds := holds_of_verifyTaproot (vault cold hot delay)
    (vault_wellFormed hc hh (by omega)) hcltv hcsv ctx hcb hversion hpath h
  rcases hholds with hcold | ⟨hrel, hhot⟩
  · exact .inl hcold
  · exact .inr ⟨hhot, checkSequence_blocks hd hrel⟩

end LeanScript.Examples
