import BtcLean.Crypto.Secp256k1.Der

/-!
  # The encoding tests behind the policy flags

  The byte-level predicates Bitcoin Core v28.0 applies when a policy flag is
  on, each restated from its C++ source:

  * `checkMinimalPush` is `CheckMinimalPush` (`src/script/script.cpp:366-389`):
    the push opcode a MINIMALDATA script must use for its data.
  * `isLowS` is `IsLowDERSignature` after its DER check
    (`src/script/interpreter.cpp:172-186`), that is `CPubKey::CheckLowS`
    (`src/pubkey.cpp:417-423`): the lax DER parse of the signature without
    its hash-type byte must succeed and its `S` must not exceed half the
    group order. The lax parser turns an overflowing `R` or `S` into `(0, 0)`
    (`Secp256k1.Der.parseLax`), which counts as low.
  * `isDefinedHashtypeSignature` is `IsDefinedHashtypeSignature`
    (`interpreter.cpp:188-197`): the last byte without `ANYONECANPAY`
    (`0x80`) is `ALL`, `NONE` or `SINGLE`.
  * `isCompressedOrUncompressedPubKey` and `isCompressedPubKey` are the key
    shape tests of `CheckPubKeyEncoding` (`interpreter.cpp:63-95, 217-226`).

  Checked claims:
  * `checkMinimalPush_pushEncoding`: the push `CScript() << data` emits is
    minimal for data that is not a small number.
  * `isCompressedPubKey_isCompressedOrUncompressedPubKey`: a compressed key
    passes the STRICTENC key test.
-/

namespace BtcLean.Script

/-- `CheckMinimalPush`: whether pushing `data` with push opcode `opcode`
(`0x00..0x4e`) is the minimal way to push it. Empty data must use `OP_0`,
the one-byte values `1..16` and `0x81` must use `OP_1..OP_16` and
`OP_1NEGATE` (so no push opcode is minimal for them), up to 75 bytes a
direct push, up to 255 bytes `OP_PUSHDATA1`, up to 65,535 bytes
`OP_PUSHDATA2`. -/
def checkMinimalPush (data : List UInt8) (opcode : UInt8) : Bool :=
  if data.isEmpty then opcode == 0
  else if data.length == 1 && (decide (1 ≤ (data.headD 0).toNat ∧ (data.headD 0).toNat ≤ 16))
  then false
  else if data == [0x81] then false
  else if data.length ≤ 75 then opcode.toNat == data.length
  else if data.length ≤ 255 then opcode == 0x4c
  else if data.length ≤ 65535 then opcode == 0x4d
  else true

/-- `CPubKey::CheckLowS` on a signature with its hash-type byte: the lax DER
parse of the bytes before the last one succeeds and its `S` is at most half
the group order (`secp256k1_ecdsa_signature_normalize` would leave it
unchanged). -/
def isLowS (sig : List UInt8) : Bool :=
  match Secp256k1.Der.parseLax sig.dropLast with
  | none => false
  | some (_, s) => !(Secp256k1.groupOrder / 2 < s)

/-- `IsDefinedHashtypeSignature`: the signature is non-empty and its last
byte, `ANYONECANPAY` (`0x80`) cleared, is `SIGHASH_ALL` (1), `SIGHASH_NONE`
(2) or `SIGHASH_SINGLE` (3). -/
def isDefinedHashtypeSignature (sig : List UInt8) : Bool :=
  match sig.getLast? with
  | none => false
  | some last =>
    let base := (last &&& 0x7f).toNat
    1 ≤ base && base ≤ 3

/-- `IsCompressedOrUncompressedPubKey`: 33 bytes starting `0x02` or `0x03`, or
65 bytes starting `0x04`. -/
def isCompressedOrUncompressedPubKey (pubkey : List UInt8) : Bool :=
  match pubkey with
  | 0x04 :: _ => pubkey.length == 65
  | 0x02 :: _ | 0x03 :: _ => pubkey.length == 33
  | _ => false

/-- `IsCompressedPubKey`: 33 bytes starting `0x02` or `0x03`. -/
def isCompressedPubKey (pubkey : List UInt8) : Bool :=
  match pubkey with
  | 0x02 :: _ | 0x03 :: _ => pubkey.length == 33
  | _ => false

/-- A compressed key passes the STRICTENC key test. -/
theorem isCompressedPubKey_isCompressedOrUncompressedPubKey {pubkey : List UInt8}
    (h : isCompressedPubKey pubkey = true) : isCompressedOrUncompressedPubKey pubkey = true := by
  unfold isCompressedPubKey at h
  unfold isCompressedOrUncompressedPubKey
  split at h <;> simp_all

/-- The push `CScript() << data` emits for data that is longer than one byte,
or one byte outside `1..16` and `0x81`, is minimal: a direct push up to 75
bytes, then `OP_PUSHDATA1` and `OP_PUSHDATA2`. -/
theorem checkMinimalPush_pushEncoding {data : List UInt8} (hne : data ≠ [])
    (hsmall : ∀ b, data = [b] → ¬ (1 ≤ b.toNat ∧ b.toNat ≤ 16) ∧ b ≠ 0x81)
    (hlen : data.length ≤ 65535) :
    checkMinimalPush data
      (if data.length < 0x4c then UInt8.ofNat data.length
        else if data.length ≤ 0xff then 0x4c else 0x4d) = true := by
  have hsingle : ¬ (data.length = 1 ∧ 1 ≤ (data.headD 0).toNat ∧ (data.headD 0).toNat ≤ 16) := by
    rintro ⟨h1, h2⟩
    match data, h1 with
    | [b], _ => exact (hsmall b rfl).1 h2
  have hneg : data ≠ [0x81] := fun h => (hsmall 0x81 h).2 rfl
  have hempty : data.isEmpty = false := by simpa using hne
  unfold checkMinimalPush
  simp only [hempty, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (by simpa using hsingle), ite_eq_right (by simpa using hneg)]
  by_cases h75 : data.length ≤ 75
  · simp only [h75, ite_true, show data.length < 0x4c by omega]
    simp
    omega
  · have h76 : ¬ data.length < 0x4c := by omega
    by_cases h255 : data.length ≤ 255 <;> simp [h75, h255, hlen, h76]

end BtcLean.Script
