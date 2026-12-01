import Mathlib.Data.Nat.Bitwise
import BtcLean.Script.Interpreter.Flags
import BtcLean.Script.Interpreter.PolicyFlags
import BtcLean.Script.Interpreter.VerifyFlag

/-!
  # The full flag word

  Bitcoin Core passes `VerifyScript` one flag word whose bits 0 to 20 are the
  21 `SCRIPT_VERIFY_*` flags (`src/script/interpreter.h:45-149`, v28.0).
  `VerifyFlags` is that word split into the consensus flags (`Flags`, the
  structure every consensus definition takes) and the policy flags
  (`PolicyFlags`). `ofWord` decodes a word bit by bit, `toWord` encodes, and
  `ofList`/`ofNames` build a flag set from flags or from Core's test-data
  names. Bits above 20 name no flag; Core never tests them.

  `ValidCombination` is the pair of assertions Core's `VerifyScript` makes
  on its flags (`interpreter.cpp:2056-2060, 2066-2070`): WITNESS needs P2SH,
  and CLEANSTACK needs P2SH and WITNESS. The definitions here are total and
  follow Core's code on every flag set; the assertion is a precondition only
  for agreement with a Core binary that would otherwise abort.

  Checked claims:
  * `VerifyFlags.has_ofWord`: a decoded flag is on exactly when its bit is
    set.
  * `VerifyFlags.ofWord_toWord`: decoding an encoded flag set returns it.
  * `VerifyFlags.toWord_lt`: an encoded flag set is below `2 ^ 21`.
  * `VerifyFlags.toWord_ofWord`: a word below `2 ^ 21` is the encoding of
    its decoding.
  * `VerifyFlags.has_ofList`: a flag is on in `ofList l` exactly when it is
    in `l`.
  * `VerifyFlags.ext`: two flag sets with the same flags on are equal.
  * `VerifyFlags.le_insert`, `VerifyFlags.insert_consensus`: turning a flag on
    gives a larger flag set, with the same consensus flags if it is a policy
    flag.
-/

namespace BtcLean.Script

/-- A script verification flag word: the consensus flags and the policy
flags. -/
structure VerifyFlags where
  /-- The seven consensus flags. -/
  consensus : Flags
  /-- The fourteen policy flags. -/
  policy : PolicyFlags
  deriving DecidableEq

namespace VerifyFlags

/-- The consensus flags with every policy flag off. -/
def ofConsensus (flags : Flags) : VerifyFlags := ⟨flags, .none⟩

/-- Whether a flag is on. -/
def has (v : VerifyFlags) : VerifyFlag → Bool
  | .p2sh => v.consensus.p2sh
  | .strictEnc => v.policy.strictEnc
  | .derSig => v.consensus.derSig
  | .lowS => v.policy.lowS
  | .nullDummy => v.consensus.nullDummy
  | .sigPushOnly => v.policy.sigPushOnly
  | .minimalData => v.policy.minimalData
  | .discourageUpgradableNops => v.policy.discourageUpgradableNops
  | .cleanStack => v.policy.cleanStack
  | .checkLockTimeVerify => v.consensus.checkLockTimeVerify
  | .checkSequenceVerify => v.consensus.checkSequenceVerify
  | .witness => v.consensus.witness
  | .discourageUpgradableWitnessProgram => v.policy.discourageUpgradableWitnessProgram
  | .minimalIf => v.policy.minimalIf
  | .nullFail => v.policy.nullFail
  | .witnessPubkeyType => v.policy.witnessPubkeyType
  | .constScriptcode => v.policy.constScriptcode
  | .taproot => v.consensus.taproot
  | .discourageUpgradableTaprootVersion => v.policy.discourageUpgradableTaprootVersion
  | .discourageOpSuccess => v.policy.discourageOpSuccess
  | .discourageUpgradablePubkeyType => v.policy.discourageUpgradablePubkeyType

/-- The flag set whose flags are on exactly when `on` says so. -/
def ofPredicate (on : VerifyFlag → Bool) : VerifyFlags :=
  ⟨⟨on .p2sh, on .derSig, on .nullDummy, on .checkLockTimeVerify, on .checkSequenceVerify,
      on .witness, on .taproot⟩,
    ⟨on .strictEnc, on .lowS, on .sigPushOnly, on .minimalData, on .discourageUpgradableNops,
      on .cleanStack, on .discourageUpgradableWitnessProgram, on .minimalIf, on .nullFail,
      on .witnessPubkeyType, on .constScriptcode, on .discourageUpgradableTaprootVersion,
      on .discourageOpSuccess, on .discourageUpgradablePubkeyType⟩⟩

/-- The flags of `ofPredicate on` are those `on` selects. -/
@[simp] theorem has_ofPredicate (on : VerifyFlag → Bool) (f : VerifyFlag) :
    (ofPredicate on).has f = on f := by
  cases f <;> rfl

/-- Two flag sets with the same flags on are equal. -/
theorem ext {a b : VerifyFlags} (h : ∀ f, a.has f = b.has f) : a = b := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩ := a
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩ := b
  have := h .p2sh; have := h .strictEnc; have := h .derSig; have := h .lowS
  have := h .nullDummy; have := h .sigPushOnly; have := h .minimalData
  have := h .discourageUpgradableNops; have := h .cleanStack; have := h .checkLockTimeVerify
  have := h .checkSequenceVerify; have := h .witness
  have := h .discourageUpgradableWitnessProgram
  have := h .minimalIf; have := h .nullFail; have := h .witnessPubkeyType
  have := h .constScriptcode; have := h .taproot; have := h .discourageUpgradableTaprootVersion
  have := h .discourageOpSuccess; have := h .discourageUpgradablePubkeyType
  simp_all [has]

/-- A flag set is the set of its own flags. -/
theorem ofPredicate_has (v : VerifyFlags) : ofPredicate v.has = v := ext fun f => by simp

/-- Decode a flag word: flag `f` is on exactly when bit `f.bit` is set
(`(flags & SCRIPT_VERIFY_…) != 0`). -/
def ofWord (word : Nat) : VerifyFlags := ofPredicate fun f => word.testBit f.bit

/-- A decoded flag is on exactly when its bit is set. -/
@[simp] theorem has_ofWord (word : Nat) (f : VerifyFlag) :
    (ofWord word).has f = word.testBit f.bit := by
  simp [ofWord]

/-- The number whose bits, from bit 0 up, are the given Booleans. -/
def ofBits : List Bool → Nat
  | [] => 0
  | b :: bs => Nat.bit b (ofBits bs)

/-- Bit `i` of `ofBits l` is entry `i` of `l`, or clear past its end. -/
theorem testBit_ofBits (l : List Bool) (i : Nat) : (ofBits l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [ofBits]
  | cons b bs ih =>
    cases i with
    | zero => simp [ofBits]
    | succ i => simp [ofBits, Nat.testBit_bit_succ, ih]

/-- `ofBits l` is below `2 ^ l.length`. -/
theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons b bs ih =>
    simp only [ofBits, List.length_cons, Nat.bit_val, pow_succ]
    cases b <;> simp <;> omega

/-- Encode a flag set as Core's flag word. -/
def toWord (v : VerifyFlags) : Nat := ofBits (VerifyFlag.all.map v.has)

/-- Bit `f.bit` of an encoded flag set says whether `f` is on. -/
theorem testBit_toWord (v : VerifyFlags) (f : VerifyFlag) :
    v.toWord.testBit f.bit = v.has f := by
  simp [toWord, testBit_ofBits, List.getD_eq_getElem?_getD, VerifyFlag.all_getElem?_bit]

/-- Decoding an encoded flag set returns it. -/
theorem ofWord_toWord (v : VerifyFlags) : ofWord v.toWord = v :=
  ext fun f => by rw [has_ofWord, testBit_toWord]

/-- An encoded flag set is below `2 ^ 21`. -/
theorem toWord_lt (v : VerifyFlags) : v.toWord < 2 ^ 21 := by
  have := ofBits_lt (VerifyFlag.all.map v.has)
  simpa [toWord, VerifyFlag.all] using this

/-- Every bit below 21 is the bit of some flag. -/
theorem exists_bit_eq {i : Nat} (h : i < 21) : ∃ f : VerifyFlag, f.bit = i := by
  have : ∀ i < 21, ∃ f ∈ VerifyFlag.all, f.bit = i := by decide
  obtain ⟨f, -, hf⟩ := this i h
  exact ⟨f, hf⟩

/-- A word below `2 ^ 21` is the encoding of its own decoding. -/
theorem toWord_ofWord {word : Nat} (h : word < 2 ^ 21) : (ofWord word).toWord = word := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 21
  · obtain ⟨f, rfl⟩ := exists_bit_eq hi
    rw [testBit_toWord, has_ofWord]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (toWord_lt _) (Nat.pow_le_pow_right
      (by omega) (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h
      (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- The flag set with exactly the listed flags on. -/
def ofList (flags : List VerifyFlag) : VerifyFlags := ofPredicate fun f => flags.contains f

/-- A flag is on in `ofList l` exactly when it is in `l`. -/
@[simp] theorem has_ofList (flags : List VerifyFlag) (f : VerifyFlag) :
    (ofList flags).has f = flags.contains f := by
  simp [ofList]

/-- The flag set named by Core's test-data flag names (`NONE` and empty names
are no flag), or `none` if a name is unknown (`ParseScriptFlags`,
`transaction_tests.cpp:74-87`). -/
def ofNames (names : List String) : Option VerifyFlags :=
  (names.filter fun n => n ≠ "" ∧ n ≠ "NONE").mapM VerifyFlag.ofName? |>.map ofList

/-- The names of the flags that are on, in bit order. -/
def names (v : VerifyFlags) : List String := (VerifyFlag.all.filter v.has).map VerifyFlag.name

/-- The flag set with one flag turned on. -/
def insert (v : VerifyFlags) (f : VerifyFlag) : VerifyFlags :=
  ofPredicate fun g => g == f || v.has g

/-- The flag set with one flag turned off. -/
def erase (v : VerifyFlags) (f : VerifyFlag) : VerifyFlags :=
  ofPredicate fun g => g != f && v.has g

/-- `a ≤ b`: every flag on in `a` is on in `b`. -/
def Le (a b : VerifyFlags) : Prop := ∀ f, a.has f = true → b.has f = true

/-- Flag sets ordered by inclusion of the flags that are on. -/
instance instLEVerifyFlags : LE VerifyFlags := ⟨Le⟩

/-- Every flag set is below itself. -/
theorem le_refl (v : VerifyFlags) : v ≤ v := fun _ h => h

/-- Inclusion of flag sets is transitive. -/
theorem le_trans {a b c : VerifyFlags} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  fun f h => h₂ f (h₁ f h)

/-- With the same consensus flags, the policy order is the flag-set order. -/
theorem le_of_policy_le {flags : Flags} {p q : PolicyFlags} (h : p ≤ q) :
    (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags, q⟩ := by
  change PolicyFlags.Le p q at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  intro f hf
  cases f <;> first | exact hf | (simp only [has] at hf ⊢; simp_all)

/-- The consensus flags with every policy flag off are below the same
consensus flags with any policy flags. -/
theorem ofConsensus_le (flags : Flags) (p : PolicyFlags) :
    ofConsensus flags ≤ ⟨flags, p⟩ :=
  le_of_policy_le (PolicyFlags.none_le p)

/-- Turning a flag on gives a larger flag set. -/
theorem le_insert (v : VerifyFlags) (f : VerifyFlag) : v ≤ v.insert f := by
  intro g hg
  simp [insert, hg]

/-- Turning a policy flag on leaves the consensus flags unchanged. -/
theorem insert_consensus {f : VerifyFlag} (hf : f.isConsensus = false) (v : VerifyFlags) :
    (v.insert f).consensus = v.consensus := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, _⟩ := v
  cases f <;> first | rfl | (simp [VerifyFlag.isConsensus] at hf)

/-- Core's assertions on the flags `VerifyScript` is called with
(`interpreter.cpp:2056-2060, 2066-2070`): WITNESS needs P2SH, and CLEANSTACK
needs P2SH and WITNESS. -/
def ValidCombination (v : VerifyFlags) : Prop :=
  (v.consensus.witness → v.consensus.p2sh) ∧
    (v.policy.cleanStack → v.consensus.p2sh ∧ v.consensus.witness)

/-- The flag-combination assertions are decidable. -/
instance instDecidableValidCombination (v : VerifyFlags) : Decidable v.ValidCombination :=
  inferInstanceAs (Decidable (_ ∧ _))

end VerifyFlags

end BtcLean.Script
