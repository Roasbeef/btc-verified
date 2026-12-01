import LeanScript.Assemble
import LeanScript.Huffman
import LeanScript.CondLeaf
import LeanScript.Examples.Vault
import LeanScript.Surface.Taproot

/-!
  # Example: a vault as a whole Taproot output

  The cold key is the internal key, so the key path is the cold spend. The
  tree has two leaves:

  * the hot leaf, `<delay> OP_CHECKSEQUENCEVERIFY OP_DROP <hot>
    OP_CHECKSIG`: the hot key after a relative delay;
  * the recovery leaf, `<recovery> OP_CHECKSIG`.

  `treeVault` builds the description from proofs that the keys are 32 bytes
  and the delay is in range; `treeVault?` checks those by computation (for
  concrete keys, as in `Tests/LeanScript.lean`, where the output is spent
  each way through `verifyScript Flags.all` in assembled transactions with
  real BIP340 signatures).

  `treeVaultOut` writes the same output with the `taproot` command, one
  named branch per leaf; `treeVaultOut_eq` shows it is `treeVault`.

  Checked claims:
  * `treeVaultOut_eq`: for 32-byte hot and recovery keys and a delay below
    `2 ^ 31`, the output written with `taproot` is `treeVault`.
  * `hotPolicy_wellFormed`, `recoveryPolicy_wellFormed`: the leaves are
    well formed.
  * `leaves_treeVault`: the output's leaves are the hot and recovery leaves.
  * `treeVault_spend`: **the vault property at output level.** Under the
    output's `CommitmentBinding`, every spend of the compiled output that
    `verifyScript` accepts (WITNESS, TAPROOT, CLTV and CSV active, empty
    scriptSig) is a key-path spend (a signature valid under the output key,
    the cold key tweaked by the tree), or is signed by `hot` in a
    transaction of version at least 2 whose input sequence, as a BIP68 block
    count, is at least `delay`, or is signed by `recovery`.
-/

namespace LeanScript.Examples

open BtcLean BtcLean.Script

/-- The hot leaf: the hot key after a relative delay. -/
def hotPolicy (hot : List UInt8) (delay : Nat) : Policy .bool :=
  requires older delay, sig hot

/-- The recovery leaf: the recovery key. -/
def recoveryPolicy (recovery : List UInt8) : Policy .bool := Policy.pk recovery

/-- The hot leaf is well formed for a 32-byte key and a delay below
`2 ^ 31`. -/
theorem hotPolicy_wellFormed {hot : List UInt8} {delay : Nat} (hh : hot.length = 32)
    (hd : delay < 2 ^ 31) : (hotPolicy hot delay).wellFormed = true := by
  simp [hotPolicy, Policy.pk, Policy.older, Policy.wellFormed, Cond.wellFormed, Prim.spec,
    Prim.wellFormed, keyLength, hh, show delay < 2147483648 by omega]

/-- The recovery leaf is well formed for a 32-byte key. -/
theorem recoveryPolicy_wellFormed {recovery : List UInt8} (hr : recovery.length = 32) :
    (recoveryPolicy recovery).wellFormed = true := by
  simp [recoveryPolicy, Policy.pk, Policy.wellFormed, Cond.wellFormed, Prim.spec,
    Prim.wellFormed, keyLength, hr]

/-- The vault output: internal key `cold`, a hot leaf and a recovery leaf. -/
def treeVault (cold hot recovery : List UInt8) (delay : Nat) (hh : hot.length = 32)
    (hr : recovery.length = 32) (hd : delay < 2 ^ 31) : TapOutput stockExec where
  internalKey := cold
  tree := some (.branch
    (.leaf (LeafSpec.policy (hotPolicy hot delay) (hotPolicy_wellFormed hh hd)))
    (.leaf (LeafSpec.policy (recoveryPolicy recovery) (recoveryPolicy_wellFormed hr))))

/-- The vault output, with key lengths and the delay checked by
computation. -/
def treeVault? (cold hot recovery : List UInt8) (delay : Nat) : Option (TapOutput stockExec) :=
  if h : hot.length = 32 ∧ recovery.length = 32 ∧ delay < 2 ^ 31 then
    some (treeVault cold hot recovery delay h.1 h.2.1 h.2.2)
  else none

/-- The vault output's leaves are the hot leaf and the recovery leaf. -/
theorem leaves_treeVault {cold hot recovery : List UInt8} {delay : Nat} (hh : hot.length = 32)
    (hr : recovery.length = 32) (hd : delay < 2 ^ 31) :
    (treeVault cold hot recovery delay hh hr hd).leaves =
      [LeafSpec.policy (hotPolicy hot delay) (hotPolicy_wellFormed hh hd),
        LeafSpec.policy (recoveryPolicy recovery) (recoveryPolicy_wellFormed hr)] := rfl

/-- The vault output written with named branches: the cold key as the
internal key, a hot leaf and a recovery leaf. -/
taproot treeVaultOut (cold hot recovery : List UInt8) (delay : Nat) where
  key := cold
  | hot      => older delay, sig hot
  | recovery => sig recovery

/-- For 32-byte hot and recovery keys and a delay below `2 ^ 31`, the output
written with named branches is `treeVault`. -/
theorem treeVaultOut_eq {cold hot recovery : List UInt8} {delay : Nat} (hh : hot.length = 32)
    (hr : recovery.length = 32) (hd : delay < 2 ^ 31) :
    treeVaultOut cold hot recovery delay = some (treeVault cold hot recovery delay hh hr hd) := by
  have e₁ : LeafSpec.policy? (hotPolicy hot delay) =
      some (LeafSpec.policy (hotPolicy hot delay) (hotPolicy_wellFormed hh hd)) := by
    simp [LeafSpec.policy?, LeafSpec.cond?, hotPolicy_wellFormed hh hd]
  have e₂ : LeafSpec.policy? (recoveryPolicy recovery) =
      some (LeafSpec.policy (recoveryPolicy recovery) (recoveryPolicy_wellFormed hr)) := by
    simp [LeafSpec.policy?, LeafSpec.cond?, recoveryPolicy_wellFormed hr]
  change (do
    let k ← some cold
    let leaves ← policyLeaves [hotPolicy hot delay, recoveryPolicy recovery]
    let tree ← TapTree.balanced leaves
    pure (⟨k, some tree⟩ : TapOutput stockExec)) = _
  simp [policyLeaves, e₁, e₂, TapTree.balanced, TapTree.build, treeVault]

/-- The spend's tapscript answers for a revealed leaf script, with the
witness's annex. -/
def leafEnvWith (ctx : SpendContext) (annex : Option (List UInt8)) (script : List UInt8) : Env :=
  Env.tapscript (ctx.signatureChecker annex (some (tapleafHash tapscriptLeafVersion script)))

/-- **The vault property at output level.** For 32-byte hot and recovery
keys and a delay below `2 ^ 16` blocks, under the compiled output's
`CommitmentBinding`, every spend that `verifyScript` (WITNESS, TAPROOT, CLTV
and CSV active, empty scriptSig) accepts under the output's scriptPubKey is
a key-path spend under the output key `q` (the cold key tweaked towards the
tree); or carries a non-empty item verifying for `hot` under the hot leaf,
in a transaction of version at least 2 whose input sequence is a BIP68 block
count of at least `delay`; or carries a non-empty item verifying for
`recovery` under the recovery leaf. -/
theorem treeVault_spend {cold hot recovery : List UInt8} {delay : Nat} (hh : hot.length = 32)
    (hr : recovery.length = 32) (hd : delay < 2 ^ 16) {odd : Bool} {q : List UInt8}
    (hc : (treeVault cold hot recovery delay hh hr (by omega)).compile = some (odd, q))
    (hbind : (treeVault cold hot recovery delay hh hr (by omega)).CommitmentBinding)
    {flags : Flags} (hwitness : flags.witness = true) (htaproot : flags.taproot = true)
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    {ctx : SpendContext} {witness : List (List UInt8)}
    (h : verifyScript flags ctx [] (TapOutput.scriptPubKey q) witness = .ok ()) :
    KeyPathAccepts ctx witness q ∨
      (∃ stack : List (List UInt8),
        (∃ sig ∈ stack, sig ≠ [] ∧ (leafEnvWith ctx (Taproot.annex? witness)
          (hotPolicy hot delay).compile).sigOk sig hot) ∧
        ∃ input, ctx.input = some input ∧ 2 ≤ ctx.tx.body.version ∧
          input.sequence.toNat &&& SpendContext.sequenceLockTimeMask <
            SpendContext.sequenceLockTimeTypeFlag ∧
          delay ≤ input.sequence.toNat &&& SpendContext.sequenceLockTimeMask) ∨
      (∃ stack : List (List UInt8), ∃ sig ∈ stack, sig ≠ [] ∧
        (leafEnvWith ctx (Taproot.annex? witness) (recoveryPolicy recovery).compile).sigOk sig
          recovery) := by
  have hpre : ∀ leaf ∈ (treeVault cold hot recovery delay hh hr (by omega)).leaves,
      leaf.Pre flags := by
    rw [leaves_treeVault]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro leaf (rfl | rfl) <;> exact ⟨hcltv, hcsv⟩
  rcases TapOutput.holds_of_verifyScript hc hbind hwitness htaproot hpre h with
    hkey | ⟨leaf, hl, stack, hholds⟩
  · exact .inl hkey
  · rw [leaves_treeVault] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · obtain ⟨hrel, hsig⟩ := hholds
      exact .inr (.inl ⟨stack, hsig, checkSequence_blocks hd hrel⟩)
    · exact .inr (.inr ⟨stack, hholds⟩)

end LeanScript.Examples
