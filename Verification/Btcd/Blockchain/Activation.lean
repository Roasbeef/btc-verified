import Blockchain.FlagWord

/-!
  # Segwit enforcement implies BIP16 enforcement

  `checkConnectBlock` (fork `blockchain/validate.go`) computes the two
  activation tests independently:

  ```go
  enforceBIP0016 := node.timestamp >= txscript.Bip16Activation.Unix()
  segwitState, err := b.deploymentState(node.parent, chaincfg.DeploymentSegwit)
  enforceSegWit := segwitState == ThresholdActive
  ```

  `txscript.Bip16Activation` is `time.Unix(1333238400, 0)`. This module
  proves `enforceSegWit → enforceBIP0016` for a block whose chain meets the
  header rule, under two hypotheses about the segwit deployment, and so
  discharges the flag condition "witness only with P2SH" of the block-level
  theorems.

  The argument:

  1. The state `deploymentState(parent, segwit)` is `ThresholdActive` only if
     the deployment is forced active (`AlwaysActiveHeight`) or the deployment
     starter reports "started" at the last block `E` of the confirmation
     window before the parent's (`E` an ancestor of the parent, or the parent
     itself). In `thresholdState` the state of `E`'s window is `Defined`
     whenever `checker.HasStarted(E)` is false (it is cached as `Defined`
     and never computed by a transition), and any other state is computed
     only after `HasStarted(E)` held. This is `SegwitStateFact`, a
     hypothesis: `thresholdState` is a method of `BlockChain`, whose type
     Goose's snapshot cannot represent (its fields name packages with no
     Lean model, `BlockchainGoose/Dropped.txt`), and the result is read from
     a cache filled by earlier calls.
  2. The chain parameters: segwit is not forced active
     (`AlwaysActiveHeight` is zero) and its starter is a
     `MedianTimeDeploymentStarter` with a start time `s` that is not the zero
     time, so `HasStarted(E)` is `MTP(E) >= s`, with
     `s >= 1333238400`. This is `SegwitParams`. Mainnet (`s = 1479168000`)
     and testnet3 (`s = 1462060800`) meet it.
  3. The header rule: every block's timestamp is after the median time past
     of its parent (`checkBlockHeaderContext`, `ErrTimeTooOld`). From it,
     the median time past is non-decreasing along the chain
     (`mtp_mono`), so the block's timestamp exceeds `MTP(parent) >= MTP(E)
     >= s >= 1333238400`.

  `mtp ts h` is `CalcPastMedianTime` of the block at height `h` of a chain
  with timestamps `ts`: the timestamps of the block and its up to ten
  ancestors, sorted, at index `len / 2`.

  Checked claims:
  * `countGe_med`, `le_med_of_countGe`: the median of a list against the
    number of its elements at or above a bound.
  * `mtp_step`, `mtp_mono`: the median time past does not decrease along a
    chain meeting the header rule.
  * `bip16_of_started`: a block whose window-end ancestor `E` has
    `MTP(E) >= s >= 1333238400` has a timestamp at or above `1333238400`.
  * `enforceBIP0016_of_enforceSegWit`: the implication of the two tests,
    from `SegwitStateFact`, `SegwitParams` and the header rule.
  * `witness_bip16_blockFlagWord_of_chain`: the flag word
    `blockScriptFlags` returns for such a block sets the witness bit only
    with the P2SH bit.
-/

namespace Perennial
namespace BlockchainCheck
namespace Activation

/-! ### Medians -/

/-- The number of elements of `l` at or above `m`. -/
def countGe (m : Int) (l : List Int) : Nat := l.countP (fun x => decide (m ≤ x))

/-- `l` sorted in non-decreasing order. -/
def sortInt (l : List Int) : List Int := l.mergeSort (fun a b => decide (a ≤ b))

/-- The element at index `len / 2` of the sorted list, as `CalcPastMedianTime`
picks it (`0` for the empty list). -/
def med (l : List Int) : Int := (sortInt l).getD (l.length / 2) 0

theorem sortInt_perm (l : List Int) : (sortInt l).Perm l := List.mergeSort_perm _ _

theorem sortInt_sorted (l : List Int) : (sortInt l).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b))
    (fun a b c hab hbc => by simp at *; omega) (fun a b => by simp; omega) l
  simpa [sortInt] using h

theorem countGe_perm {l l' : List Int} (m : Int) (h : l.Perm l') : countGe m l = countGe m l' :=
  h.countP_eq _

theorem length_sortInt (l : List Int) : (sortInt l).length = l.length := (sortInt_perm l).length_eq

theorem countGe_le_length (m : Int) (l : List Int) : countGe m l ≤ l.length :=
  List.countP_le_length

theorem countGe_append (m : Int) (l l' : List Int) :
    countGe m (l ++ l') = countGe m l + countGe m l' := List.countP_append

/-- At least `len - len / 2` elements of a non-empty list are at or above its
median. -/
theorem countGe_med (l : List Int) (hl : l ≠ []) :
    l.length - l.length / 2 ≤ countGe (med l) l := by
  rw [← countGe_perm _ (sortInt_perm l)]
  have hs := sortInt_sorted l
  have hlen := length_sortInt l
  set s := sortInt l
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  have hi : l.length / 2 < s.length := by omega
  have hmed : med l = s[l.length / 2] := by
    simp [med, s, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hmed]
  have hall : ∀ x ∈ s.drop (l.length / 2), s[l.length / 2] ≤ x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop]
    rcases Nat.eq_zero_or_pos j with h0 | hpos'
    · subst h0; simp
    · exact List.pairwise_iff_getElem.1 hs _ _ hi (by simp at hj; omega) (by omega)
  have hc : countGe s[l.length / 2] (s.drop (l.length / 2)) = (s.drop (l.length / 2)).length := by
    unfold countGe
    rw [List.countP_eq_length]
    intro x hx; simpa using hall x hx
  have hsplit := countGe_append s[l.length / 2] (s.take (l.length / 2)) (s.drop (l.length / 2))
  rw [List.take_append_drop] at hsplit
  rw [hsplit, hc, List.length_drop]
  omega

/-- If at least `len - len / 2` elements of a non-empty list are at or above
`m`, its median is at or above `m`. -/
theorem le_med_of_countGe (l : List Int) (m : Int) (hl : l ≠ [])
    (h : l.length - l.length / 2 ≤ countGe m l) : m ≤ med l := by
  rw [← countGe_perm _ (sortInt_perm l)] at h
  have hs := sortInt_sorted l
  have hlen := length_sortInt l
  set s := sortInt l
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  have hi : l.length / 2 < s.length := by omega
  have hmed : med l = s[l.length / 2] := by
    simp [med, s, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hmed]
  by_contra hlt
  rw [Int.not_le] at hlt
  have hnone : countGe m (s.take (l.length / 2 + 1)) = 0 := by
    unfold countGe
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_take]
    have hj' : j ≤ l.length / 2 := by simp at hj; omega
    rcases Nat.lt_or_eq_of_le hj' with hlt' | heq
    · have := List.pairwise_iff_getElem.1 hs j (l.length / 2) (by omega) hi hlt'
      simp; omega
    · subst heq; simp; omega
  have hsplit := countGe_append m (s.take (l.length / 2 + 1)) (s.drop (l.length / 2 + 1))
  rw [List.take_append_drop] at hsplit
  have hd := countGe_le_length m (s.drop (l.length / 2 + 1))
  rw [List.length_drop] at hd
  omega

/-! ### Median time past -/

/-- The timestamps `CalcPastMedianTime` reads for the block at height `h`:
those of heights `h - 10` (or `0`) through `h`. -/
def mtpWindow (ts : List Int) (h : Nat) : List Int := (ts.take (h + 1)).drop (h + 1 - 11)

/-- `CalcPastMedianTime` of the block at height `h`. -/
def mtp (ts : List Int) (h : Nat) : Int := med (mtpWindow ts h)

theorem mtpWindow_ne_nil (ts : List Int) (h : Nat) (hh : h < ts.length) :
    mtpWindow ts h ≠ [] := by
  intro he
  have := congrArg List.length he
  simp [mtpWindow] at this
  omega

theorem length_mtpWindow (ts : List Int) (h : Nat) (hh : h < ts.length) :
    (mtpWindow ts h).length = min (h + 1) 11 := by
  simp [mtpWindow]; omega

/-- One step of the header rule: when the timestamp of block `h + 1` is
after `MTP(h)`, `MTP(h + 1) >= MTP(h)`. -/
theorem mtp_step (ts : List Int) (h : Nat) (hh : h + 1 < ts.length)
    (hx : mtp ts h < ts[h + 1]) : mtp ts h ≤ mtp ts (h + 1) := by
  set W := mtpWindow ts h
  set m := mtp ts h
  have hW : W ≠ [] := mtpWindow_ne_nil ts h (by omega)
  have hcnt : W.length - W.length / 2 ≤ countGe m W := countGe_med W hW
  have htake : ts.take (h + 2) = ts.take (h + 1) ++ [ts[h + 1]] := by
    rw [show h + 2 = (h + 1) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hh]
    rfl
  have hW'ne := mtpWindow_ne_nil ts (h + 1) hh
  apply le_med_of_countGe _ _ hW'ne
  have hxm : countGe m [ts[h + 1]] = 1 := by
    simp [countGe, show m ≤ ts[h + 1] by omega]
  have hlenW := length_mtpWindow ts h (by omega)
  by_cases hsmall : h + 1 < 11
  · have hW' : mtpWindow ts (h + 1) = W ++ [ts[h + 1]] := by
      simp only [mtpWindow, W]
      rw [htake, show h + 1 + 1 - 11 = 0 by omega, show h + 1 - 11 = 0 by omega]
      simp
    rw [hW', countGe_append, hxm, List.length_append]
    simp only [List.length_singleton]
    omega
  · have hW' : mtpWindow ts (h + 1) = W.tail ++ [ts[h + 1]] := by
      simp only [mtpWindow, W]
      rw [htake, show h + 1 + 1 - 11 = (h + 1 - 11) + 1 by omega, List.drop_append_of_le_length
        (by simp; omega), ← List.drop_drop, List.drop_one]
    have htl : countGe m W ≤ countGe m W.tail + 1 := by
      cases hc : W with
      | nil => exact absurd hc hW
      | cons a t =>
        simp only [countGe, List.tail_cons, List.countP_cons]
        split <;> omega
    rw [hW', countGe_append, hxm, List.length_append, List.length_tail]
    simp only [List.length_singleton]
    omega

/-- The median time past does not decrease from `E` to `p` along a chain
meeting the header rule. -/
theorem mtp_mono (ts : List Int) (E p : Nat) (hp : p < ts.length) (hE : E ≤ p)
    (hhdr : ∀ j (hj : j + 1 < ts.length), E ≤ j → j < p → mtp ts j < ts[j + 1]) :
    mtp ts E ≤ mtp ts p := by
  induction p with
  | zero => have : E = 0 := by omega
            subst this; exact le_refl _
  | succ p ih =>
    rcases Nat.lt_or_eq_of_le hE with hlt | heq
    · have h1 := ih (by omega) (by omega) (fun j hj h1 h2 => hhdr j hj h1 (by omega))
      have h2 := mtp_step ts p hp (hhdr p hp (by omega) (by omega))
      exact le_trans h1 h2
    · subst heq; exact le_refl _

/-- `txscript.Bip16Activation.Unix()`. -/
def bip16Activation : Int := 1333238400

/-- A block after the parent at height `p`, with timestamp `t` after
`MTP(p)`, whose window-end ancestor `E` has `MTP(E) >= s >= 1333238400`, has
`t >= 1333238400`. -/
theorem bip16_of_started (ts : List Int) (p E : Nat) (t s : Int) (hp : p < ts.length)
    (hE : E ≤ p) (hhdr : ∀ j (hj : j + 1 < ts.length), j < p → mtp ts j < ts[j + 1])
    (ht : mtp ts p < t) (hstart : s ≤ mtp ts E) (hs : bip16Activation ≤ s) :
    bip16Activation ≤ t := by
  have := mtp_mono ts E p hp hE (fun j hj _ h2 => hhdr j hj h2)
  omega

/-! ### The activation tests -/

/-- **The segwit deployment state** (module header, 1): `deploymentState(parent,
segwit)` is `ThresholdActive` only when segwit is forced active at the next
height or the deployment starter reports "started" at the window-end block
`E` (height `endHeight`, at most the parent's). -/
structure SegwitStateFact (enforceSegWit forced : Bool) (startedAt : Nat → Prop) (p : Nat) :
    Prop where
  active : enforceSegWit = true → forced = true ∨ ∃ E ≤ p, startedAt E

/-- **The segwit parameters** (module header, 2): no forced activation, and a
median-time starter with start time `s >= 1333238400`: "started" at `E` is
`MTP(E) >= s`. -/
structure SegwitParams (ts : List Int) (forced : Bool) (startedAt : Nat → Prop) (s : Int) :
    Prop where
  not_forced : forced = false
  started : ∀ E, startedAt E → s ≤ mtp ts E
  start_ge : bip16Activation ≤ s

/-- **Segwit enforcement implies BIP16 enforcement** (module header). For a
block with timestamp `t` after the parent at height `p` (`ts` the chain's
timestamps through the parent), with the header rule on the chain and the
two facts above, `enforceSegWit` implies `enforceBIP0016 = (t >= 1333238400)`. -/
theorem enforceBIP0016_of_enforceSegWit (ts : List Int) (p : Nat) (t s : Int)
    (enforceSegWit forced : Bool) (startedAt : Nat → Prop) (hp : p < ts.length)
    (hhdr : ∀ j (hj : j + 1 < ts.length), j < p → mtp ts j < ts[j + 1])
    (ht : mtp ts p < t)
    (hstate : SegwitStateFact enforceSegWit forced startedAt p)
    (hparams : SegwitParams ts forced startedAt s) :
    enforceSegWit = true → decide (bip16Activation ≤ t) = true := by
  intro hseg
  rcases hstate.active hseg with hf | ⟨E, hE, hst⟩
  · rw [hparams.not_forced] at hf; cases hf
  · exact decide_eq_true (bip16_of_started ts p E t s hp hE hhdr ht
      (hparams.started E hst) hparams.start_ge)

/-- The flag word `blockScriptFlags` returns for such a block, with
`enforceBIP0016 = (t >= 1333238400)`, sets the witness bit only with the P2SH
bit. -/
theorem witness_bip16_blockFlagWord_of_chain (ts : List Int) (p : Nat) (t s : Int)
    (derSig cltv csv enforceSegWit taproot forced : Bool) (startedAt : Nat → Prop)
    (hp : p < ts.length)
    (hhdr : ∀ j (hj : j + 1 < ts.length), j < p → mtp ts j < ts[j + 1])
    (ht : mtp ts p < t)
    (hstate : SegwitStateFact enforceSegWit forced startedAt p)
    (hparams : SegwitParams ts forced startedAt s) :
    TxscriptEngine.hasFlagBit
        (blockFlagWord (decide (bip16Activation ≤ t)) derSig cltv csv enforceSegWit taproot)
        TxscriptEngine.flagWitness = true →
      TxscriptEngine.hasFlagBit
        (blockFlagWord (decide (bip16Activation ≤ t)) derSig cltv csv enforceSegWit taproot)
        TxscriptEngine.flagBip16 = true :=
  witness_bip16_blockFlagWord _ _ _ _ _ _
    (enforceBIP0016_of_enforceSegWit ts p t s enforceSegWit forced startedAt hp hhdr ht
      hstate hparams)

end Activation
end BlockchainCheck
end Perennial
