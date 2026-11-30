import Txscript.Engine.Sig.Error
import Txscript.Engine.Sig.Env
import BtcVerified.Script.Spend.Reconcile
import BtcVerified.Crypto.Secp256k1.Ecdsa
import Mathlib.Tactic.IntervalCases

/-!
  # The engine's signature and public-key encoding checks

  Three engine methods of the fork (`txscript/engine.go`, commit `bfb9708`)
  that the ECDSA signature opcodes call before any cryptography, transcribed
  check for check:

  * `checkHashTypeEncoding(hashType)`: under STRICTENC (policy) the hash type
    without `SIGHASH_ANYONECANPAY` must be `ALL`, `NONE` or `SINGLE`.
  * `checkPubKeyEncoding(pubKey)`: under WITNESS_PUBKEYTYPE (policy) and an
    active v0 program, a compressed key; under STRICTENC (policy) a
    compressed or uncompressed key.
  * `checkSignatureEncoding(sig)`, on the signature **without** its hash-type
    byte: when DERSIG, LOW_S or STRICTENC is set, the BIP66 shape, checked
    in Go's order with Go's offsets (`minSigLen = 8`, `maxSigLen = 72`,
    `rOffset = 4`, `sTypeOffset = rOffset + rLen`, `sLenOffset`, `sOffset`),
    then under LOW_S (policy) `isHighS` of the `s` bytes. Bytes are read with
    `getD … 0`; every Go read is in bounds after the checks before it, so the
    default is never observed. A set sign bit is `b &&& 0x80 ≠ 0`, as Go
    writes it. `isHighS` is the engine's (`wpIsHighS`): the value of the bytes
    exceeds `⌊n / 2⌋`.

  ## The BIP66 shape is the Lean rule's

  The Lean rule checks BIP66 on the signature **with** its hash-type byte
  (`Script.isValidSignatureEncoding`, BIP66's own indices). The Go check is
  stated on the signature without it, one byte shorter, so every offset and
  bound moves by one: `9..73` becomes `8..72`, `sig[1] = size - 3` becomes
  `sig[1] = len - 2`, `lenR + lenS + 7 = size` becomes `sOffset + sLen =
  len`. Go also checks `sLenOffset < len` separately, which the length
  equation implies. `derShape_iff` proves the two agree for every hash-type
  byte, by reading each index the rule reads inside the shorter list.

  Checked claims:
  * `and_0x80_ne_zero_iff`, `and_0x80_eq_zero_iff`: for a byte value,
    `b &&& 0x80 ≠ 0` is `0x80 ≤ b`, and `b &&& 0x80 = 0` is `b < 0x80`.
  * `derShape_iff`: BIP66 on the signature followed by any hash-type byte
    holds exactly when the signature without it has Go's DER shape.
  * `checkSignatureEncoding_eq`: with LOW_S clear and DERSIG or STRICTENC set,
    the Go check succeeds exactly when BIP66 accepts the signature followed
    by any hash-type byte, and fails with a DER error otherwise.
  * `checkSignatureEncoding_of_gate_off`: with DERSIG, LOW_S and STRICTENC all
    clear the check succeeds.
  * `checkSignatureEncoding_of_policyOff`: under `PolicyOff` the check fails
    exactly when DERSIG is set and BIP66 rejects the full signature.
  * `checkHashTypeEncoding_of_strictEncoding_off`,
    `checkPubKeyEncoding_of_policy_off` (and their `_of_policyOff` forms):
    with their policy bits clear both checks succeed.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcVerified.Secp256k1 (groupOrder natOfBytes)

/-- `checkHashTypeEncoding(hashType)`: under STRICTENC the hash type without
`SIGHASH_ANYONECANPAY` (`0x80`) must lie in `[SIGHASH_ALL, SIGHASH_SINGLE]`. -/
def checkHashTypeEncoding (flags : BitVec 32) (hashType : UInt32) : Except SigError Unit :=
  if !hasFlagBit flags flagStrictEncoding then .ok ()
  else
    let sigHashType := hashType &&& ~~~0x80
    if sigHashType < 1 ∨ sigHashType > 3 then .error .invalidSigHashType else .ok ()

/-- `isCompressedPubKey(pubKey)`: 33 bytes starting with `0x02` or `0x03`. -/
def isCompressedPubKey (pubKey : List UInt8) : Bool :=
  pubKey.length == 33 && (pubKey.getD 0 0 &&& ~~~1) == 0x02

/-- `checkPubKeyEncoding(pubKey)`: under WITNESS_PUBKEYTYPE with an active v0
program a compressed key; then under STRICTENC a compressed key or a 65-byte
key starting with `0x04`. -/
def checkPubKeyEncoding (flags : BitVec 32) (witnessV0Active : Bool) (pubKey : List UInt8) :
    Except SigError Unit :=
  if hasFlagBit flags flagWitnessPubKeyType && witnessV0Active && !isCompressedPubKey pubKey then
    .error .witnessPubKeyType
  else if !hasFlagBit flags flagStrictEncoding then .ok ()
  else if pubKey.length = 33 ∧ (pubKey.getD 0 0 = 0x02 ∨ pubKey.getD 0 0 = 0x03) then .ok ()
  else if pubKey.length = 65 ∧ pubKey.getD 0 0 = 0x04 then .ok ()
  else .error .pubKeyType

/-- The engine's `isHighS(s)`: the big-endian value exceeds `⌊n / 2⌋`
(`wpIsHighS`). -/
def isHighS (s : List UInt8) : Bool := decide (groupOrder / 2 < natOfBytes s)

/-- `checkSignatureEncoding(sig)` on the signature without its hash-type byte,
check for check in Go's order (module header). -/
def checkSignatureEncoding (flags : BitVec 32) (sig : List UInt8) : Except SigError Unit :=
  if !hasFlagBit flags flagDERSignatures && !hasFlagBit flags flagLowS &&
      !hasFlagBit flags flagStrictEncoding then .ok ()
  else
    let at_ (i : Nat) : Nat := (sig.getD i 0).toNat
    let sigLen := sig.length
    if sigLen < 8 then .error .sigDer
    else if sigLen > 72 then .error .sigDer
    else if at_ 0 ≠ 0x30 then .error .sigDer
    else if at_ 1 ≠ sigLen - 2 then .error .sigDer
    else
      let rLen := at_ 3
      let sTypeOffset := 4 + rLen
      let sLenOffset := sTypeOffset + 1
      if sTypeOffset ≥ sigLen then .error .sigDer
      else if sLenOffset ≥ sigLen then .error .sigDer
      else
        let sOffset := sLenOffset + 1
        let sLen := at_ sLenOffset
        if sOffset + sLen ≠ sigLen then .error .sigDer
        else if at_ 2 ≠ 0x02 then .error .sigDer
        else if rLen = 0 then .error .sigDer
        else if at_ 4 &&& 0x80 ≠ 0 then .error .sigDer
        else if rLen > 1 ∧ at_ 4 = 0 ∧ at_ 5 &&& 0x80 = 0 then .error .sigDer
        else if at_ sTypeOffset ≠ 0x02 then .error .sigDer
        else if sLen = 0 then .error .sigDer
        else if at_ sOffset &&& 0x80 ≠ 0 then .error .sigDer
        else if sLen > 1 ∧ at_ sOffset = 0 ∧ at_ (sOffset + 1) &&& 0x80 = 0 then .error .sigDer
        else if hasFlagBit flags flagLowS ∧ isHighS ((sig.drop sOffset).take sLen) then
          .error .sigHighS
        else .ok ()

/-- For a byte value, the sign bit test `b &&& 0x80 ≠ 0` is `0x80 ≤ b`. -/
theorem and_0x80_ne_zero_iff {b : Nat} (hb : b < 256) : b &&& 0x80 ≠ 0 ↔ 0x80 ≤ b := by
  interval_cases b <;> decide

/-- Reading the signature followed by its hash-type byte at an index inside
the signature reads the signature. -/
private theorem read_append_of_lt {sig : List UInt8} {i : Nat} (h : UInt8) (hi : i < sig.length) :
    (((sig ++ [h])[i]?).getD 0).toNat = (sig.getD i 0).toNat := by
  rw [List.getElem?_append_left hi, List.getD_eq_getElem?_getD]

/-- A byte value is below 256. -/
private theorem getD_toNat_lt (sig : List UInt8) (i : Nat) : (sig.getD i 0).toNat < 256 :=
  UInt8.toNat_lt _

/-- The BIP66 shape as Go checks it on the signature without its hash-type
byte (every condition of `checkSignatureEncoding` but the gate and LOW_S). -/
def derShape (sig : List UInt8) : Prop :=
  let at_ (i : Nat) : Nat := (sig.getD i 0).toNat
  let rLen := at_ 3
  let sLen := at_ (5 + rLen)
  8 ≤ sig.length ∧ sig.length ≤ 72 ∧ at_ 0 = 0x30 ∧ at_ 1 = sig.length - 2 ∧
    4 + rLen < sig.length ∧ 5 + rLen < sig.length ∧ 6 + rLen + sLen = sig.length ∧
    at_ 2 = 0x02 ∧ rLen ≠ 0 ∧ at_ 4 < 0x80 ∧ ¬ (rLen > 1 ∧ at_ 4 = 0 ∧ at_ 5 < 0x80) ∧
    at_ (4 + rLen) = 0x02 ∧ sLen ≠ 0 ∧ at_ (6 + rLen) < 0x80 ∧
    ¬ (sLen > 1 ∧ at_ (6 + rLen) = 0 ∧ at_ (7 + rLen) < 0x80)

/-- BIP66 on the signature followed by any hash-type byte holds exactly when
the signature without it has the shape Go checks. -/
theorem derShape_iff (sig : List UInt8) (h : UInt8) :
    _root_.BtcVerified.Script.isValidSignatureEncoding (sig ++ [h]) = true ↔ derShape sig := by
  unfold _root_.BtcVerified.Script.isValidSignatureEncoding derShape
  simp only [List.length_append, List.length_singleton]
  by_cases hlen : sig.length + 1 < 9 ∨ 73 < sig.length + 1
  · rw [ite_eq_left hlen]
    simp only [Bool.false_eq_true, false_iff]
    omega
  · rw [ite_eq_right hlen]
    have h0 := read_append_of_lt (sig := sig) (i := 0) h (by omega)
    have h1 := read_append_of_lt (sig := sig) (i := 1) h (by omega)
    have h2 := read_append_of_lt (sig := sig) (i := 2) h (by omega)
    have h3 := read_append_of_lt (sig := sig) (i := 3) h (by omega)
    have h4 := read_append_of_lt (sig := sig) (i := 4) h (by omega)
    simp only [h0, h1, h2, h3, h4]
    generalize hr : (sig.getD 3 0).toNat = rLen
    have hrl := hr ▸ getD_toNat_lt sig 3
    simp only [show rLen + 4 = 4 + rLen from Nat.add_comm _ _,
      show rLen + 6 = 6 + rLen from Nat.add_comm _ _,
      show rLen + 7 = 7 + rLen from Nat.add_comm _ _]
    have h4' : 4 + rLen < sig.length ∨ ¬ 4 + rLen < sig.length := Classical.em _
    have h5' : 5 + rLen < sig.length ∨ ¬ 5 + rLen < sig.length := Classical.em _
    have h6' : 6 + rLen < sig.length ∨ ¬ 6 + rLen < sig.length := Classical.em _
    have h7' : 7 + rLen < sig.length ∨ ¬ 7 + rLen < sig.length := Classical.em _
    rcases h4' with h4' | h4' <;> rcases h5' with h5' | h5' <;> rcases h6' with h6' | h6' <;>
      rcases h7' with h7' | h7' <;>
      (try simp (disch := omega) only [read_append_of_lt]) <;>
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq,
        bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
        gt_iff_lt] <;>
      omega

/-- The sign bit is clear exactly when the byte value is below `0x80`. -/
theorem and_0x80_eq_zero_iff {b : Nat} (hb : b < 256) : b &&& 0x80 = 0 ↔ b < 0x80 := by
  have := and_0x80_ne_zero_iff hb
  omega

/-- With LOW_S clear and DERSIG or STRICTENC set, Go's `checkSignatureEncoding`
on the signature without its hash-type byte succeeds exactly when BIP66
accepts the signature followed by any hash-type byte `h`, and otherwise fails
with a DER error. -/
theorem checkSignatureEncoding_eq (flags : BitVec 32) (sig : List UInt8) (h : UInt8)
    (hlow : hasFlagBit flags flagLowS = false)
    (hgate : hasFlagBit flags flagDERSignatures = true ∨
      hasFlagBit flags flagStrictEncoding = true) :
    checkSignatureEncoding flags sig =
      if _root_.BtcVerified.Script.isValidSignatureEncoding (sig ++ [h]) then .ok ()
      else .error .sigDer := by
  have hb : ∀ i, (sig.getD i 0).toNat < 256 := fun i => getD_toNat_lt sig i
  have e1 := and_0x80_eq_zero_iff (hb 4)
  have e2 := and_0x80_eq_zero_iff (hb 5)
  have e3 := and_0x80_eq_zero_iff (hb (6 + (sig.getD 3 0).toNat))
  have e4 := and_0x80_eq_zero_iff (hb (7 + (sig.getD 3 0).toNat))
  have hd := derShape_iff sig h
  dsimp only [derShape] at hd
  have g : (!hasFlagBit flags flagDERSignatures && !hasFlagBit flags flagLowS &&
      !hasFlagBit flags flagStrictEncoding) = false := by
    rcases hgate with hg | hg <;> rw [hg] <;> simp
  unfold checkSignatureEncoding
  simp only [g, Bool.false_eq_true, ite_false]
  simp only [hlow, Bool.false_eq_true, false_and, ite_false,
    show ∀ a : Nat, 4 + a + 1 = 5 + a from fun a => by omega,
    show ∀ a : Nat, 5 + a + 1 = 6 + a from fun a => by omega,
    show ∀ a : Nat, 6 + a + 1 = 7 + a from fun a => by omega]
  simp only [← ite_or]
  clear g
  by_cases hv : _root_.BtcVerified.Script.isValidSignatureEncoding (sig ++ [h]) = true
  · have hs := hd.mp hv
    simp only [hv, ite_true]
    clear hd hb hv
    rw [ite_eq_right (by omega)]
  · have hs := mt hd.mpr hv
    have hv' : _root_.BtcVerified.Script.isValidSignatureEncoding (sig ++ [h]) = false := by
      simpa only [Bool.not_eq_true] using hv
    simp only [hv', Bool.false_eq_true, ite_false]
    clear hd hb hv hv'
    rw [ite_eq_left (by omega)]

/-- With DERSIG, LOW_S and STRICTENC all clear, `checkSignatureEncoding`
succeeds. -/
theorem checkSignatureEncoding_of_gate_off {flags : BitVec 32} (sig : List UInt8)
    (hder : hasFlagBit flags flagDERSignatures = false) (hlow : hasFlagBit flags flagLowS = false)
    (hstrict : hasFlagBit flags flagStrictEncoding = false) :
    checkSignatureEncoding flags sig = .ok () := by
  unfold checkSignatureEncoding
  rw [hder, hlow, hstrict]
  rfl

/-- Under `PolicyOff`, `checkSignatureEncoding` on the signature without its
hash-type byte fails exactly when DERSIG is set and BIP66 rejects the
signature followed by any hash-type byte `h`. -/
theorem checkSignatureEncoding_of_policyOff {flags : BitVec 32} (hpol : PolicyOff flags)
    (sig : List UInt8) (h : UInt8) :
    checkSignatureEncoding flags sig =
      if hasFlagBit flags flagDERSignatures &&
          !_root_.BtcVerified.Script.isValidSignatureEncoding (sig ++ [h]) then .error .sigDer
      else .ok () := by
  have hlow : hasFlagBit flags flagLowS = false := hpol _ (by decide)
  have hstrict : hasFlagBit flags flagStrictEncoding = false := hpol _ (by decide)
  cases hder : hasFlagBit flags flagDERSignatures
  · rw [checkSignatureEncoding_of_gate_off sig hder hlow hstrict]
    rfl
  · rw [checkSignatureEncoding_eq flags sig h hlow (.inl hder)]
    cases _root_.BtcVerified.Script.isValidSignatureEncoding (sig ++ [h]) <;> rfl

/-- With STRICTENC clear, `checkHashTypeEncoding` succeeds. -/
theorem checkHashTypeEncoding_of_strictEncoding_off {flags : BitVec 32}
    (h : hasFlagBit flags flagStrictEncoding = false) (hashType : UInt32) :
    checkHashTypeEncoding flags hashType = .ok () := by
  unfold checkHashTypeEncoding
  rw [h]
  rfl

/-- With WITNESS_PUBKEYTYPE and STRICTENC clear, `checkPubKeyEncoding`
succeeds. -/
theorem checkPubKeyEncoding_of_policy_off {flags : BitVec 32}
    (hw : hasFlagBit flags flagWitnessPubKeyType = false)
    (hs : hasFlagBit flags flagStrictEncoding = false) (witnessV0Active : Bool)
    (pubKey : List UInt8) : checkPubKeyEncoding flags witnessV0Active pubKey = .ok () := by
  unfold checkPubKeyEncoding
  rw [hw, hs]
  rfl

/-- Under `PolicyOff`, `checkHashTypeEncoding` succeeds. -/
theorem checkHashTypeEncoding_of_policyOff {flags : BitVec 32} (hpol : PolicyOff flags)
    (hashType : UInt32) : checkHashTypeEncoding flags hashType = .ok () :=
  checkHashTypeEncoding_of_strictEncoding_off (hpol _ (by decide)) hashType

/-- Under `PolicyOff`, `checkPubKeyEncoding` succeeds. -/
theorem checkPubKeyEncoding_of_policyOff {flags : BitVec 32} (hpol : PolicyOff flags)
    (witnessV0Active : Bool) (pubKey : List UInt8) :
    checkPubKeyEncoding flags witnessV0Active pubKey = .ok () :=
  checkPubKeyEncoding_of_policy_off (hpol _ (by decide)) (hpol _ (by decide)) witnessV0Active pubKey

end Sig
end TxscriptEngine
end Perennial
