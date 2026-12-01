import Perennial.Golang.Theory
import Perennial.Proof.ProofPrelude
import Perennial.Code.crypto.internal.fips140only

/-!
  # `crypto/internal/fips140only.Enforced` from the `fips140` setting

  `crypto/sha1.Sum` calls `crypto/internal/fips140only.Enforced()` and
  computes the digest only when it returns `false`. In Go 1.26.11
  (`fips140only.go`, `crypto/fips140/enforcement.go`):

  ```go
  func Enforced() bool { return fips140.Enforced() }          // fips140only
  var enabled = godebug.New("fips140").Value() == "only"      // crypto/fips140
  func Enforced() bool { return enabled && !isBypassed() }    // crypto/fips140
  ```

  `enabled` is unexported and written only by its initialiser, so after
  package initialisation it holds whether the run's `fips140` GODEBUG
  setting read as `only`. `internal/godebugs` lists the setting as
  `Immutable: true`.

  Both `Enforced` bodies are Perennial's translations (`Perennial.Code.crypto.
  internal.fips140only`, `Perennial.Code.crypto.fips140`, built), reached
  through the `FuncUnfold` instances of `crypto.fips140.Assumptions`, which
  `crypto.sha1.Assumptions` contains. The initialiser of `enabled` and
  `isBypassed` (a `go:linkname` into the runtime) have no Go body in the
  package; Perennial's trusted models (`Perennial/TrustedCode/crypto/
  fips140.lean`) store `godebugFips140 == "only"` or `false` into `enabled`,
  and return an arbitrary Boolean for `isBypassed`. `godebugFips140` is
  Perennial's opaque value of the setting: the text of the last `fips140=`
  entry of the process's `GODEBUG` variable, else the binary's default
  GODEBUG (from the main module's `go.mod` and `//go:debug` lines), without a
  `#`-pattern.

  Perennial proves the same two triples in `Perennial/Proof/crypto/fips140/`
  and `Perennial/Proof/crypto/internal/fips140only/` under its `isPkgInit`;
  those modules are not built in the shared package directory, so the proofs
  are restated here with the package state as an explicit precondition,
  `Fips140EnabledInit`.

  What stays assumed is one fact about the process environment,
  `GodebugFips140NotOnly`: `godebugFips140` is not `only`. It is weaker than
  Perennial's `GodebugFips140Off` (unset or `off`), which
  `godebugFips140NotOnly_of_off` derives it from.

  Checked claims:
  * `wpFips140EnabledInit`: the trusted initialiser of `enabled` leaves it
    holding a Boolean that is `true` only if the setting is `only`.
  * `wpFips140Enforced`: with that package state, `crypto/fips140.Enforced()`
    returns a Boolean that is `true` only if the setting is `only`.
  * `wpFips140OnlyEnforced`: the same for `crypto/internal/fips140only.Enforced()`.
  * `wpFips140OnlyEnforced_false`: with the setting not `only`, it returns
    `false`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptHash

/-- **The process environment: the `fips140` GODEBUG setting is not `only`.**
`crypto.fips140.godebugFips140` is the setting's text as Perennial models it
(the last `fips140=` entry of the `GODEBUG` environment variable, else the
binary's default GODEBUG, without a `#`-pattern). The run is then not in
FIPS 140-only mode. -/
def GodebugFips140NotOnly : Prop :=
  crypto.fips140.godebugFips140 ≠ go!"only"

/-- Perennial's premise `GodebugFips140Off` (the setting is unset or `off`)
gives `GodebugFips140NotOnly`. -/
theorem godebugFips140NotOnly_of_off (h : crypto.fips140.GodebugFips140Off) :
    GodebugFips140NotOnly := by
  unfold GodebugFips140NotOnly
  rcases h with h | h <;> rw [h] <;> decide

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The package state of `crypto/fips140`.** The variable `enabled` holds,
read-only, a Boolean that is `true` only if the `fips140` setting is `only`
(Perennial's `crypto.fips140.isInit`). -/
noncomputable def Fips140EnabledInit : IProp GF :=
  iprop(∃ b : Bool, globalAddr crypto.fips140.enabled ↦□ b ∗
    ⌜b = true → crypto.fips140.godebugFips140 = go!"only"⌝)

instance fips140EnabledInit_persistent : Persistent (Fips140EnabledInit (GF := GF)) := by
  unfold Fips140EnabledInit; infer_instance

/-- The trusted initialiser of `enabled` allocates it and stores a Boolean
that is `true` only if the `fips140` setting is `only`. -/
theorem wpFips140EnabledInit :
    {{ (True : IProp GF) }} (App (Val crypto.fips140.enabled.init) (Val #()))
    {{ RET #(); ∃ b : Bool, globalAddr crypto.fips140.enabled ↦ b ∗
        ⌜b = true → crypto.fips140.godebugFips140 = go!"only"⌝ }} := by
  wp_start
  wp_apply_core wp_GlobalAlloc (V := Bool) _ go.bool
  iintro He
  wp_pures
  wp_apply wp_ArbitraryInt as %x -
  wp_join (Q := fun v => iprop(⌜∃ b : Bool, v = #b ∧
      (b = true → crypto.fips140.godebugFips140 = go!"only")⌝))
    at (if: _ then _ else _) with []
  · wp_if_destruct
    · ipureintro; exact ⟨_, rfl, fun h => by simpa using h⟩
    · ipureintro; exact ⟨false, rfl, fun h => by cases h⟩
  iintro %Hv
  obtain ⟨b, hb, Hb⟩ := Hv
  subst hb
  wp_pures
  wp_store
  iapply HΦ
  unfold crypto.fips140.enabled
  iexists b
  isplitl [He]
  · iexact He
  ipureintro
  exact Hb

/-- With `enabled` initialised, `crypto/fips140.Enforced()` returns a Boolean
that is `true` only if the `fips140` setting is `only`. -/
theorem wpFips140Enforced [crypto.fips140.Assumptions] :
    {{ (Fips140EnabledInit : IProp GF) }}
      (App (Val (@! crypto.fips140.Enforced)) (Val #()))
    {{ (b : Bool), RET #b; ⌜b = true → crypto.fips140.godebugFips140 = go!"only"⌝ }} := by
  wp_start as Hinit
  unfold Fips140EnabledInit
  icases Hinit with ⟨%b, #He, %Hb⟩
  wp_auto
  cases b
  · wp_auto
    wp_end
  · wp_auto
    wp_func_call
    wp_call
    wp_apply wp_ArbitraryInt as %x -
    iapply HΦ
    ipureintro
    intro _
    exact Hb rfl

/-- With `enabled` initialised, `crypto/internal/fips140only.Enforced()`
returns a Boolean that is `true` only if the `fips140` setting is `only`. -/
theorem wpFips140OnlyEnforced [crypto.internal.fips140only.Assumptions] :
    {{ (Fips140EnabledInit : IProp GF) }}
      (App (Val (@! crypto.internal.fips140only.Enforced)) (Val #()))
    {{ (b : Bool), RET #b; ⌜b = true → crypto.fips140.godebugFips140 = go!"only"⌝ }} := by
  wp_start as Hinit
  wp_auto
  wp_apply wpFips140Enforced $$ [Hinit] as %b %Hb
  · iexact Hinit
  wp_end

/-- With `enabled` initialised and the `fips140` setting not `only`,
`crypto/internal/fips140only.Enforced()` returns `false`. -/
theorem wpFips140OnlyEnforced_false [crypto.internal.fips140only.Assumptions]
    (hoff : GodebugFips140NotOnly) :
    {{ (Fips140EnabledInit : IProp GF) }}
      (App (Val (@! crypto.internal.fips140only.Enforced)) (Val #()))
    {{ RET #false; True }} := by
  iintro %Φ Hinit HΦ
  wp_apply wpFips140OnlyEnforced $$ [Hinit] as %b %Hb
  · iexact Hinit
  cases b
  · iapply HΦ; itrivial
  · exact absurd (Hb rfl) hoff

end
end TxscriptHash
end Perennial
