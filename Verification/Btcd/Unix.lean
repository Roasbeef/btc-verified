import Perennial.Proof.time.Time__sec
import Perennial.Spec.time.Unix
import BtcVerified.Impl.Btcd.Finality

/-!
  # Unix seconds in the translated Go time package

  Go stores seconds relative to January 1 of year 1. The translated method
  obtains those seconds and adds the signed offset to the Unix epoch.

  Checked claims:
  * Both the value method and its pointer wrapper return those exact seconds.
  * A non-monotonic time carrying a Unix timestamp round-trips that timestamp.
  * The raw-word clock used by the RISC-V binary equals these Unix seconds.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace time
section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [time.Assumptions]

/-- Go returns the wall-clock seconds with the Unix epoch offset. -/
abbrev Time.unixSeconds (t : time.Time) : w64 := t.secOf + W64 (-62135596800)

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- For both Go time representations, the translated Unix method's seconds
equal the shared contract on the two RV64 argument registers. -/
theorem Time.unixSeconds_eq_words (t : time.Time) :
    t.unixSeconds = _root_.BtcVerified.Impl.Btcd.unixSecondsOfWords t.wall' t.ext' := by
  unfold Time.unixSeconds Time.secOf _root_.BtcVerified.Impl.Btcd.unixSecondsOfWords
  by_cases h : t.wall' &&& (0x8000000000000000 : w64) = 0
  · have flag : t.hasMono = false := decide_eq_false (not_not_intro h)
    rw [flag, ite_eq_right (by decide : false ≠ true), ite_eq_left h]
    exact BitVec.add_comm _ _
  · have flag : t.hasMono = true := decide_eq_true h
    rw [flag, ite_eq_left rfl, ite_eq_right h]
    change ((59453308800 : w64) + ((t.wall' <<< 1) >>> 31)) + (-62135596800 : w64) =
      (-62135596800 : w64) + (((t.wall' <<< 1) >>> 31) + 59453308800)
    ac_rfl

/-- The internal pointer method reads the stored time and preserves it. -/
theorem Time.wp_unixSec_exact (l : Loc) (t : time.Time) :
    {{ (l ↦ t : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType time.Time.ty @!! go!"unixSec")) (Val #()))
    {{ RET #(t.unixSeconds); l ↦ t }} := by
  wp_start as Ht
  wp_auto
  wp_apply time.Time.sec.wp_proof $$ [$Ht] as Ht
  iapply HΦ $$ Ht

/-- The translated value receiver returns the time's Unix seconds. -/
theorem Time.wp_Unix_exact (t : time.Time) :
    {{ (True : IProp GF) }}
      (App (Val (t @!! time.Time.ty @!! go!"Unix")) (Val #()))
    {{ RET #(t.unixSeconds); True }} := by
  wp_start
  wp_auto
  wp_apply Time.wp_unixSec_exact $$ [$t] as t
  wp_end

/-- Calling the lifted method on a pointer returns the same seconds and leaves
the caller's time intact. -/
theorem Time.wp_ptr_Unix_exact (l : Loc) (t : time.Time) :
    {{ (l ↦ t : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType time.Time.ty @!! go!"Unix")) (Val #()))
    {{ RET #(t.unixSeconds); l ↦ t }} := by
  wp_start as Ht
  wp_auto
  wp_apply Time.wp_Unix_exact
  iapply HΦ $$ Ht

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- A time with zero nanoseconds and the stored epoch offset reads back its
original seconds, independently of the location pointer. -/
theorem Time.unixSeconds_wire (sec : w64) (loc : Loc) :
    (show time.Time from ⟨0, sec + W64 62135596800, loc⟩).unixSeconds = sec := by
  simp [Time.unixSeconds, Time.secOf, Time.hasMono]
  word

/-- Constructing a Go time with zero nanoseconds initializes the wall clock to
the supplied Unix seconds. Location selection cannot affect the result. -/
theorem wpUnixTime_zero (sec : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.time }}
      (App (App (Val (@! unixTime)) (Val #sec)) (Val #(W32 0)))
    {{ (t : time.Time), RET #t; ⌜t.unixSeconds = sec⌝ }} := by
  wp_start as #Hpkg
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨⟨%sn, #Hsn⟩, ⟨%loc, #Hloc⟩, -⟩
  wp_auto
  iapply HΦ
  ipureintro
  exact Time.unixSeconds_wire sec loc

/-- For any signed seconds word, Go's public constructor with zero nanoseconds
produces a time whose Unix method returns that word. -/
theorem wpUnix_zero (sec : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.time }}
      (App (App (Val (@! Unix)) (Val #sec)) (Val #(W64 0)))
    {{ (t : time.Time), RET #t; ⌜t.unixSeconds = sec⌝ }} := by
  wp_start as #Hpkg
  repeat' (first | wp_if_destruct | wp_auto)
  rw [show W32 (sint.Z (W64 0)) = W32 0 by decide]
  wp_apply (wpUnixTime_zero sec) as %t %Ht
  iapply HΦ
  ipureintro; exact Ht

end
end time
end Perennial
