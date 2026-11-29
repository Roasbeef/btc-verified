import BtcVerified.Script.Token

/-!
  # Signature removal from legacy script code (`FindAndDelete`)

  Before a legacy (`SigVersion.base`) signature check, Bitcoin Core deletes
  from the script code every occurrence of the signature's canonical push,
  `CScript() << sig` (`src/script/interpreter.cpp:228-254, 324-332`, v28.0).
  The deletion is token-aligned: it looks for the pattern only at opcode
  boundaries, deletes back-to-back repetitions, and copies each surviving
  token whole. When the script stops tokenizing the rest is copied
  unchanged.

  `pushEncoding` is the serialization `CScript::operator<<` gives a byte
  vector (`src/script/script.h:466-492`): note that an empty signature
  becomes `OP_0`, so an empty signature deletes every `OP_0`.

  Checked claims:
  * `findAndDelete_nil`: an empty pattern deletes nothing.
  * `findAndDelete_length_le`: deletion never lengthens the script.
-/

namespace BtcVerified.Script

/-- The canonical push of a byte string, as `CScript() << data` serializes
it: a direct push below 76 bytes, then `OP_PUSHDATA1`, `OP_PUSHDATA2` and
`OP_PUSHDATA4` with a little-endian length. -/
def pushEncoding (data : List UInt8) : List UInt8 :=
  let n := data.length
  if n < 0x4c then UInt8.ofNat n :: data
  else if n ≤ 0xff then 0x4c :: UInt8.ofNat n :: data
  else if n ≤ 0xffff then 0x4d :: UInt8.ofNat n :: UInt8.ofNat (n / 0x100) :: data
  else 0x4e :: UInt8.ofNat n :: UInt8.ofNat (n / 0x100) :: UInt8.ofNat (n / 0x10000) ::
    UInt8.ofNat (n / 0x1000000) :: data

/-- Drop every back-to-back copy of a non-empty pattern from the front of the
bytes (Core's inner `while` loop, `interpreter.cpp:239-243`). -/
def dropRepeatedPrefix (pattern : List UInt8) (bytes : List UInt8) : List UInt8 :=
  if _h : pattern ≠ [] ∧ pattern.isPrefixOf bytes = true then
    dropRepeatedPrefix pattern (bytes.drop pattern.length)
  else bytes
termination_by bytes.length
decreasing_by
  have hl := (List.isPrefixOf_iff_prefix.mp _h.2).length_le
  have hp : 0 < pattern.length := List.length_pos_iff.mpr _h.1
  simp only [List.length_drop]
  omega

/-- Dropping repeated copies of a pattern leaves a suffix no longer than the
input. -/
theorem dropRepeatedPrefix_length_le (pattern bytes : List UInt8) :
    (dropRepeatedPrefix pattern bytes).length ≤ bytes.length := by
  induction bytes using dropRepeatedPrefix.induct pattern with
  | case1 bytes h ih =>
    rw [dropRepeatedPrefix, dite_eq_left h]
    have := List.length_drop (l := bytes) (i := pattern.length)
    omega
  | case2 bytes h =>
    rw [dropRepeatedPrefix, dite_eq_right h]
    omega

/-- Token-aligned deletion starting at an opcode boundary: drop the copies of
the pattern found here, copy the next token whole, and continue after it;
once the bytes stop tokenizing, copy them unchanged. -/
def findAndDeleteFrom (pattern : List UInt8) (bytes : List UInt8) : List UInt8 :=
  match _h : dropRepeatedPrefix pattern bytes with
  | [] => []
  | op :: tail =>
    match _hr : Token.read op tail with
    | none => op :: tail
    | some (_, rest) =>
      (op :: tail).take ((op :: tail).length - rest.length) ++ findAndDeleteFrom pattern rest
termination_by bytes.length
decreasing_by
  have := Token.read_progress _hr
  have := dropRepeatedPrefix_length_le pattern bytes
  rw [_h] at this
  omega

/-- `FindAndDelete(script, pattern)`: remove every token-aligned occurrence of
the pattern from the script. An empty pattern deletes nothing
(`interpreter.cpp:231`). -/
def findAndDelete (script pattern : List UInt8) : List UInt8 :=
  if pattern = [] then script else findAndDeleteFrom pattern script

/-- An empty pattern deletes nothing. -/
theorem findAndDelete_nil (script : List UInt8) : findAndDelete script [] = script := by
  simp [findAndDelete]

/-- Token-aligned deletion from an opcode boundary never lengthens the bytes. -/
theorem findAndDeleteFrom_length_le (pattern bytes : List UInt8) :
    (findAndDeleteFrom pattern bytes).length ≤ bytes.length := by
  induction h : bytes.length using Nat.strongRecOn generalizing bytes with
  | _ n ih =>
    have hd := dropRepeatedPrefix_length_le pattern bytes
    rw [findAndDeleteFrom]
    split
    · simp
    · rename_i op tail hdrop
      rw [hdrop] at hd
      split
      · omega
      · rename_i t rest hread
        have hp := Token.read_progress hread
        have := ih rest.length (by omega) rest rfl
        simp only [List.length_append, List.length_take, List.length_cons] at hp hd ⊢
        omega

/-- Deleting a pattern never lengthens the script. -/
theorem findAndDelete_length_le (script pattern : List UInt8) :
    (findAndDelete script pattern).length ≤ script.length := by
  unfold findAndDelete
  split
  · omega
  · exact findAndDeleteFrom_length_le pattern script

end BtcVerified.Script
