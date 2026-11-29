import BtcVerified.Script.Interpreter.FindAndDelete
import BtcVerified.Script.Interpreter.SignatureEncoding
import BtcVerified.Script.Sighash.Legacy
import BtcVerified.Crypto.Secp256k1.Der

/-!
  # Reconciling duplicate definitions

  Two consensus functions were written twice, independently: Core's
  `FindAndDelete` (`src/script/interpreter.cpp:228-254`, v28.0) as the
  interpreter's `Script.findAndDelete` and as `Sighash.findAndDelete`, and
  BIP66's `IsValidSignatureEncoding` (`interpreter.cpp:97-170`) as the
  interpreter's `Script.isValidSignatureEncoding` and as
  `Secp256k1.Der.isValidSignatureEncoding`. The spend layer uses the
  interpreter's copies (inside `eval`). This module proves each pair equal on
  every input, so either may stand for the other.

  Checked claims:
  * `findAndDelete_eq_sighash_findAndDelete`: the two `FindAndDelete`
    definitions agree on every script and pattern.
  * `isValidSignatureEncoding_eq_der`: the two BIP66 definitions agree on
    every byte string.
-/

namespace BtcVerified.Script

/-- For a non-empty pattern, the signature-hash scan gives the same result
after the back-to-back copies at the front are dropped. -/
theorem sighash_findAndDeleteFrom_dropRepeatedPrefix {pattern : List UInt8}
    (hne : pattern ≠ []) (bytes : List UInt8) :
    Sighash.findAndDeleteFrom pattern (dropRepeatedPrefix pattern bytes) =
      Sighash.findAndDeleteFrom pattern bytes := by
  induction bytes using dropRepeatedPrefix.induct pattern with
  | case1 bytes h ih =>
    rw [dropRepeatedPrefix, dite_eq_left h, ih]
    have hpre := List.isPrefixOf_iff_prefix.mp h.2
    match bytes, hpre with
    | op :: rest, hpre =>
      conv => rhs; rw [Sighash.findAndDeleteFrom]
      rw [ite_eq_left ⟨hne, hpre⟩]
    | [], hpre =>
      exact absurd (List.prefix_nil.mp hpre) hne
  | case2 bytes h =>
    rw [dropRepeatedPrefix, dite_eq_right h]

/-- What is left after dropping the back-to-back copies of a non-empty
pattern does not start with the pattern. -/
theorem not_prefix_dropRepeatedPrefix {pattern : List UInt8} (hne : pattern ≠ [])
    (bytes : List UInt8) : ¬ pattern <+: dropRepeatedPrefix pattern bytes := by
  induction bytes using dropRepeatedPrefix.induct pattern with
  | case1 bytes h ih =>
    rw [dropRepeatedPrefix, dite_eq_left h]
    exact ih
  | case2 bytes h =>
    rw [dropRepeatedPrefix, dite_eq_right h]
    intro hpre
    exact h ⟨hne, List.isPrefixOf_iff_prefix.mpr hpre⟩

/-- For a non-empty pattern, the interpreter's token-aligned deletion and the
signature-hash one agree on every byte string. -/
theorem findAndDeleteFrom_eq_sighash {pattern : List UInt8} (hne : pattern ≠ [])
    (bytes : List UInt8) :
    findAndDeleteFrom pattern bytes = Sighash.findAndDeleteFrom pattern bytes := by
  induction h : bytes.length using Nat.strongRecOn generalizing bytes with
  | _ n ih =>
    have hlen := dropRepeatedPrefix_length_le pattern bytes
    have hnot := not_prefix_dropRepeatedPrefix hne bytes
    rw [← sighash_findAndDeleteFrom_dropRepeatedPrefix hne, findAndDeleteFrom]
    split
    · rename_i hdrop
      rw [hdrop, Sighash.findAndDeleteFrom]
    · rename_i op tail hdrop
      rw [hdrop] at hnot hlen
      rw [hdrop, Sighash.findAndDeleteFrom, ite_eq_right (fun hc => hnot hc.2)]
      split
      · rename_i hread
        split
        · rfl
        · rename_i hread'
          rw [hread] at hread'
          cases hread'
      · rename_i t rest hread
        split
        · rename_i hread'
          rw [hread] at hread'
          cases hread'
        · rename_i t' rest' hread'
          rw [hread] at hread'
          cases hread'
          have hc := Token.read_consumes hread
          have hp := Token.read_progress hread
          rw [ih rest.length (by simp only [List.length_cons] at hlen hp; omega) rest rfl]
          congr 2
          simp only [List.length_cons] at hc ⊢
          omega

/-- The interpreter's `findAndDelete` and the signature-hash layer's
`Sighash.findAndDelete` agree on every script and pattern. -/
theorem findAndDelete_eq_sighash_findAndDelete (script pattern : List UInt8) :
    findAndDelete script pattern = Sighash.findAndDelete script pattern := by
  by_cases hne : pattern = []
  · subst hne
    rw [findAndDelete_nil, Sighash.findAndDelete_nil]
  · rw [findAndDelete, ite_eq_right hne, Sighash.findAndDelete]
    exact findAndDeleteFrom_eq_sighash hne script

/-- The interpreter's BIP66 check and `Secp256k1.Der`'s literal transcription
of it agree on every byte string. -/
theorem isValidSignatureEncoding_eq_der (sig : List UInt8) :
    isValidSignatureEncoding sig = Secp256k1.Der.isValidSignatureEncoding sig := by
  have ite_false (c : Prop) [Decidable c] (x : Bool) :
      (if c then false else x) = (!decide c && x) := by
    by_cases h : c <;> simp [h]
  unfold isValidSignatureEncoding Secp256k1.Der.isValidSignatureEncoding
  simp only [List.getD_eq_getElem?_getD, ite_false]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, ne_eq, Bool.and_true]
  simp only [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_not]
  omega

end BtcVerified.Script
