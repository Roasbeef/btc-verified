import Perennial.Golang.Defn

/-!
  # Go bytes and the Lean rule's bytes

  Go bytes are `w8`; the Lean rule's are `UInt8`, related by `toU8` and
  `ofU8`. The contracts of `Contracts.lean` and the secp256k1 contracts of
  `Secp/` are stated with them.

  Checked claims:
  * `toU8_ofU8`, `ofU8_toU8`: the two byte conversions are inverse.
-/

namespace Perennial
namespace TxscriptCrypto

/-- Go bytes as the Lean rule's bytes. -/
abbrev toU8 (bytes : List w8) : List UInt8 := bytes.map UInt8.ofBitVec

/-- Lean-rule bytes as Go bytes. -/
abbrev ofU8 (bytes : List UInt8) : List w8 := bytes.map UInt8.toBitVec

/-- Converting Lean bytes to Go bytes and back returns them. -/
@[simp] theorem toU8_ofU8 (bytes : List UInt8) : toU8 (ofU8 bytes) = bytes := by
  simp [toU8, ofU8, List.map_map, Function.comp_def]

/-- Converting Go bytes to Lean bytes and back returns them. -/
@[simp] theorem ofU8_toU8 (bytes : List w8) : ofU8 (toU8 bytes) = bytes := by
  simp [toU8, ofU8, List.map_map, Function.comp_def]

/-- The conversion of a concatenation is the concatenation of the conversions. -/
theorem toU8_append (a b : List w8) : toU8 (a ++ b) = toU8 a ++ toU8 b := List.map_append

/-- The conversion keeps the length. -/
@[simp] theorem length_toU8 (bytes : List w8) : (toU8 bytes).length = bytes.length := by
  simp [toU8]

end TxscriptCrypto
end Perennial
