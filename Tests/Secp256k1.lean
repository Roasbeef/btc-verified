import BtcVerified.Crypto.Secp256k1
/-!
  # secp256k1 and BIP340 vectors

  Checks the executable secp256k1 / BIP340 specification against published
  data:

  - The BIP340 verification vectors: all 19 rows of
    `bip-0340/test-vectors.csv` in the `bitcoin/bips` repository (fetched
    from `raw.githubusercontent.com/bitcoin/bips/master/bip-0340/`,
    SHA-256 `34c9d1d9c3a88d524bc80778540dc43f8306ec249a7485293063c376db851c2d`;
    rows transcribed by script, not by hand). Each row's verification result
    must match, and for rows that publish a secret key `d`, the x-only
    encoding of `d⋅G` must equal the published public key.
  - Curve facts from SEC 2 §2.4.1: `G` is on the curve, `n⋅G = O`, small
    multiples agree between `add`, `double` and `smul`, and the SEC1
    encodings of `G` (written from the SEC 2 constants) parse back to `G`.

  Each `#guard` runs at build time, so `lake build Tests` fails if the
  specification stops matching the published vectors. The file imports only
  the secp256k1 modules (not the `BtcVerified` root), so it builds and runs on
  its own; it therefore carries its own small hex reader.
-/

namespace Tests.Secp256k1

open BtcVerified.Secp256k1 BtcVerified.Secp256k1.Point

set_option linter.hashCommand false

/-- The value of one ASCII hexadecimal digit (either case). -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Parse a list of hex characters, two per byte; `none` on odd length or a
non-hex character. -/
def hexCharsBytes? : List Char → Option (List UInt8)
  | [] => some []
  | hi :: lo :: rest => do
    let h ← hexDigit? hi
    let l ← hexDigit? lo
    let tail ← hexCharsBytes? rest
    pure (UInt8.ofNat (16 * h + l) :: tail)
  | [_] => none

/-- Parse an even-length hex string into bytes. -/
def hexBytes? (s : String) : Option (List UInt8) := hexCharsBytes? s.toList

#guard hexBytes? "00ff10Ab" == some [0x00, 0xff, 0x10, 0xab]
#guard hexBytes? "" == some []
#guard hexBytes? "0" == none
#guard hexBytes? "0g" == none

/-- One row of the BIP340 test-vector file, with byte fields as hex. -/
structure SchnorrVector where
  /-- The row's `index` column. -/
  index : Nat
  /-- The secret key, or `""` for rows that publish none. -/
  secretKey : String
  /-- The 32-byte x-only public key. -/
  publicKey : String
  /-- The message, of any length (possibly empty). -/
  message : String
  /-- The 64-byte signature. -/
  signature : String
  /-- The published verification result. -/
  expected : Bool

/-- The vector's verification result under `Schnorr.verify` equals the
published one. -/
def SchnorrVector.verifies (v : SchnorrVector) : Bool :=
  match hexBytes? v.publicKey, hexBytes? v.message, hexBytes? v.signature with
  | some pk, some msg, some sig => Schnorr.verify pk msg sig == v.expected
  | _, _, _ => false

/-- If the vector publishes a secret key `d`, then `d⋅G` serializes (x-only)
to the published public key. Rows without a secret key pass trivially. -/
def SchnorrVector.keyMatches (v : SchnorrVector) : Bool :=
  if v.secretKey.isEmpty then true
  else
    match hexBytes? v.secretKey, hexBytes? v.publicKey with
    | some d, some pk => serializeXOnly (smul (natOfBytes d) generator) == pk
    | _, _ => false

/-! ## BIP340 verification vectors -/

/-- BIP340 test vector 0. -/
def vector0 : SchnorrVector where
  index := 0
  secretKey := "0000000000000000000000000000000000000000000000000000000000000003"
  publicKey := "F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9"
  message := "0000000000000000000000000000000000000000000000000000000000000000"
  signature :=
    "E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA8215\
    25F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0"
  expected := true

/-- BIP340 test vector 1. -/
def vector1 : SchnorrVector where
  index := 1
  secretKey := "B7E151628AED2A6ABF7158809CF4F3C762E7160F38B4DA56A784D9045190CFEF"
  publicKey := "DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659"
  message := "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  signature :=
    "6896BD60EEAE296DB48A229FF71DFE071BDE413E6D43F917DC8DCF8C78DE3341\
    8906D11AC976ABCCB20B091292BFF4EA897EFCB639EA871CFA95F6DE339E4B0A"
  expected := true

/-- BIP340 test vector 2. -/
def vector2 : SchnorrVector where
  index := 2
  secretKey := "C90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B14E5C9"
  publicKey := "DD308AFEC5777E13121FA72B9CC1B7CC0139715309B086C960E18FD969774EB8"
  message := "7E2D58D8B3BCDF1ABADEC7829054F90DDA9805AAB56C77333024B9D0A508B75C"
  signature :=
    "5831AAEED7B44BB74E5EAB94BA9D4294C49BCF2A60728D8B4C200F50DD313C1B\
    AB745879A5AD954A72C45A91C3A51D3C7ADEA98D82F8481E0E1E03674A6F3FB7"
  expected := true

/-- BIP340 test vector 3: test fails if msg is reduced modulo p or n. -/
def vector3 : SchnorrVector where
  index := 3
  secretKey := "0B432B2677937381AEF05BB02A66ECD012773062CF3FA2549E44F58ED2401710"
  publicKey := "25D1DFF95105F5253C4022F628A996AD3A0D95FBF21D468A1B33F8C160D8F517"
  message := "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
  signature :=
    "7EB0509757E246F19449885651611CB965ECC1A187DD51B64FDA1EDC9637D5EC\
    97582B9CB13DB3933705B32BA982AF5AF25FD78881EBB32771FC5922EFC66EA3"
  expected := true

/-- BIP340 test vector 4. -/
def vector4 : SchnorrVector where
  index := 4
  secretKey := ""
  publicKey := "D69C3509BB99E412E68B0FE8544E72837DFA30746D8BE2AA65975F29D22DC7B9"
  message := "4DF3C3F68FCC83B27E9D42C90431A72499F17875C81A599B566C9889B9696703"
  signature :=
    "00000000000000000000003B78CE563F89A0ED9414F5AA28AD0D96D6795F9C63\
    76AFB1548AF603B3EB45C9F8207DEE1060CB71C04E80F593060B07D28308D7F4"
  expected := true

/-- BIP340 test vector 5: public key not on the curve. -/
def vector5 : SchnorrVector where
  index := 5
  secretKey := ""
  publicKey := "EEFDEA4CDB677750A420FEE807EACF21EB9898AE79B9768766E4FAA04A2D4A34"
  message := "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  signature :=
    "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E177769\
    69E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B"
  expected := false

/-- BIP340 test vector 6: has_even_y(R) is false. -/
def vector6 : SchnorrVector where
  index := 6
  secretKey := ""
  publicKey := "DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659"
  message := "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  signature :=
    "FFF97BD5755EEEA420453A14355235D382F6472F8568A18B2F057A1460297556\
    3CC27944640AC607CD107AE10923D9EF7A73C643E166BE5EBEAFA34B1AC553E2"
  expected := false

/-- BIP340 test vector 7: negated message. -/
def vector7 : SchnorrVector where
  index := 7
  secretKey := ""
  publicKey := "DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659"
  message := "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  signature :=
    "1FA62E331EDBC21C394792D2AB1100A7B432B013DF3F6FF4F99FCB33E0E1515F\
    28890B3EDB6E7189B630448B515CE4F8622A954CFE545735AAEA5134FCCDB2BD"
  expected := false

/-- BIP340 test vector 8: negated s value. -/
def vector8 : SchnorrVector where
  index := 8
  secretKey := ""
  publicKey := "DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659"
  message := "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  signature :=
    "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E177769\
    961764B3AA9B2FFCB6EF947B6887A226E8D7C93E00C5ED0C1834FF0D0C2E6DA6"
  expected := false

/-- BIP340 test vector 9: sG - eP is infinite.
Test fails in single verification if has_even_y(inf) is defined as true and x(inf) as 0. -/
def vector9 : SchnorrVector where
  index := 9
  secretKey := ""
  publicKey := "DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659"
  message := "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  signature :=
    "0000000000000000000000000000000000000000000000000000000000000000\
    123DDA8328AF9C23A94C1FEECFD123BA4FB73476F0D594DCB65C6425BD186051"
  expected := false

/-- BIP340 test vector 10: sG - eP is infinite.
Test fails in single verification if has_even_y(inf) is defined as true and x(inf) as 1. -/
def vector10 : SchnorrVector where
  index := 10
  secretKey := ""
  publicKey := "DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659"
  message := "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  signature :=
    "0000000000000000000000000000000000000000000000000000000000000001\
    7615FBAF5AE28864013C099742DEADB4DBA87F11AC6754F93780D5A1837CF197"
  expected := false

/-- BIP340 test vector 11: sig[0:32] is not an X coordinate on the curve. -/
def vector11 : SchnorrVector where
  index := 11
  secretKey := ""
  publicKey := "DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659"
  message := "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  signature :=
    "4A298DACAE57395A15D0795DDBFD1DCB564DA82B0F269BC70A74F8220429BA1D\
    69E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B"
  expected := false

/-- BIP340 test vector 12: sig[0:32] is equal to field size. -/
def vector12 : SchnorrVector where
  index := 12
  secretKey := ""
  publicKey := "DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659"
  message := "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  signature :=
    "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F\
    69E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B"
  expected := false

/-- BIP340 test vector 13: sig[32:64] is equal to curve order. -/
def vector13 : SchnorrVector where
  index := 13
  secretKey := ""
  publicKey := "DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659"
  message := "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  signature :=
    "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E177769\
    FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"
  expected := false

/-- BIP340 test vector 14: public key is not a valid X coordinate
because it exceeds the field size. -/
def vector14 : SchnorrVector where
  index := 14
  secretKey := ""
  publicKey := "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC30"
  message := "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  signature :=
    "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E177769\
    69E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B"
  expected := false

/-- BIP340 test vector 15: message of size 0 (added 2022-12). -/
def vector15 : SchnorrVector where
  index := 15
  secretKey := "0340034003400340034003400340034003400340034003400340034003400340"
  publicKey := "778CAA53B4393AC467774D09497A87224BF9FAB6F6E68B23086497324D6FD117"
  message := ""
  signature :=
    "71535DB165ECD9FBBC046E5FFAEA61186BB6AD436732FCCC25291A55895464CF\
    6069CE26BF03466228F19A3A62DB8A649F2D560FAC652827D1AF0574E427AB63"
  expected := true

/-- BIP340 test vector 16: message of size 1 (added 2022-12). -/
def vector16 : SchnorrVector where
  index := 16
  secretKey := "0340034003400340034003400340034003400340034003400340034003400340"
  publicKey := "778CAA53B4393AC467774D09497A87224BF9FAB6F6E68B23086497324D6FD117"
  message := "11"
  signature :=
    "08A20A0AFEF64124649232E0693C583AB1B9934AE63B4C3511F3AE1134C6A303\
    EA3173BFEA6683BD101FA5AA5DBC1996FE7CACFC5A577D33EC14564CEC2BACBF"
  expected := true

/-- BIP340 test vector 17: message of size 17 (added 2022-12). -/
def vector17 : SchnorrVector where
  index := 17
  secretKey := "0340034003400340034003400340034003400340034003400340034003400340"
  publicKey := "778CAA53B4393AC467774D09497A87224BF9FAB6F6E68B23086497324D6FD117"
  message := "0102030405060708090A0B0C0D0E0F1011"
  signature :=
    "5130F39A4059B43BC7CAC09A19ECE52B5D8699D1A71E3C52DA9AFDB6B50AC370\
    C4A482B77BF960F8681540E25B6771ECE1E5A37FD80E5A51897C5566A97EA5A5"
  expected := true

/-- BIP340 test vector 18: message of size 100 (added 2022-12). -/
def vector18 : SchnorrVector where
  index := 18
  secretKey := "0340034003400340034003400340034003400340034003400340034003400340"
  publicKey := "778CAA53B4393AC467774D09497A87224BF9FAB6F6E68B23086497324D6FD117"
  message := "9999999999999999999999999999999999999999999999999999999999999999\
    9999999999999999999999999999999999999999999999999999999999999999\
    9999999999999999999999999999999999999999999999999999999999999999\
    99999999"
  signature :=
    "403B12B0D8555A344175EA7EC746566303321E5DBFA8BE6F091635163ECA79A8\
    585ED3E3170807E7C03B720FC54C7B23897FCBA0E9D0B4A06894CFD249F22367"
  expected := true

/-- All BIP340 verification test vectors, in file order. -/
def vectors : List SchnorrVector :=
  [vector0, vector1, vector2, vector3, vector4, vector5, vector6, vector7, vector8, vector9,
   vector10, vector11, vector12, vector13, vector14, vector15, vector16, vector17, vector18]

#guard vector0.verifies
#guard vector1.verifies
#guard vector2.verifies
#guard vector3.verifies
#guard vector4.verifies
#guard vector5.verifies
#guard vector6.verifies
#guard vector7.verifies
#guard vector8.verifies
#guard vector9.verifies
#guard vector10.verifies
#guard vector11.verifies
#guard vector12.verifies
#guard vector13.verifies
#guard vector14.verifies
#guard vector15.verifies
#guard vector16.verifies
#guard vector17.verifies
#guard vector18.verifies

#guard vectors.length == 19
#guard vectors.all SchnorrVector.keyMatches

/-! ## Length checks

  Truncated or padded inputs, built from the valid vector 0, are rejected
  before any curve arithmetic. -/

#guard match hexBytes? vector0.publicKey, hexBytes? vector0.message,
    hexBytes? vector0.signature with
  | some pk, some msg, some sig =>
    !Schnorr.verify pk msg sig.dropLast && !Schnorr.verify pk msg (sig ++ [0]) &&
    !Schnorr.verify pk.dropLast msg sig && !Schnorr.verify (0 :: pk) msg sig &&
    Schnorr.verify pk msg sig
  | _, _, _ => false

/-! ## Curve facts (SEC 2, §2.4.1) -/

#guard decide generator.OnCurve
#guard smul groupOrder generator == infinity
#guard smul (groupOrder + 1) generator == generator
#guard smul (groupOrder - 1) generator == generator.neg
#guard add generator generator == double generator
#guard add generator generator.neg == infinity
#guard decide (double generator).OnCurve
#guard decide (smul 3 generator).OnCurve
#guard add (double generator) generator == smul 3 generator
#guard add generator (double generator) == smul 3 generator
#guard add (smul 5 generator) (smul 7 generator) == smul 12 generator
#guard liftX 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798 ==
  some generator

/-! ## SEC1 public keys

  The generator's encodings, written out from the SEC 2 constants. Its `y`
  (`…D4B8`) is even, so its compressed tag is `02` and its hybrid tag `06`. -/

/-- The compressed SEC1 encoding of `G`. -/
def generatorCompressedHex : String :=
  "0279BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"

/-- The uncompressed SEC1 encoding of `G`. -/
def generatorUncompressedHex : String :=
  "0479BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798\
   483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"

#guard (hexBytes? generatorCompressedHex).bind parseSec1 == some generator
#guard (hexBytes? generatorUncompressedHex).bind parseSec1 == some generator
#guard hexBytes? generatorCompressedHex == some (serializeCompressed generator)
#guard hexBytes? generatorUncompressedHex == some (serializeUncompressed generator)
-- `03` selects the odd root, giving `-G`.
#guard ((hexBytes? generatorCompressedHex).map fun b => 0x03 :: b.tail).bind parseSec1 ==
  some generator.neg
-- Hybrid: `06` (even) is accepted and `07` (odd) rejected for `G`; the
-- reverse for `-G`.
#guard ((hexBytes? generatorUncompressedHex).map fun b => 0x06 :: b.tail).bind parseSec1 ==
  some generator
#guard ((hexBytes? generatorUncompressedHex).map fun b => 0x07 :: b.tail).bind parseSec1 ==
  none
#guard parseSec1 (0x07 :: (serializeUncompressed generator.neg).tail) == some generator.neg
#guard parseSec1 (0x06 :: (serializeUncompressed generator.neg).tail) == none
-- Round trips through both encodings for a few multiples of `G`.
#guard [2, 3, 7, 0xDEADBEEF].all fun k =>
  let P := smul k generator
  parseSec1 (serializeCompressed P) == some P && parseSec1 (serializeUncompressed P) == some P
-- Rejections: off-curve `y`, wrong lengths, an unknown tag, the infinity
-- encoding, and `x = p`.
#guard parseSec1 (match generator with
  | affine x y => 0x04 :: (bytesOfNat 32 x ++ bytesOfNat 32 (y + 1))
  | infinity => []) == none
#guard ((hexBytes? generatorCompressedHex).map List.dropLast).bind parseSec1 == none
#guard ((hexBytes? generatorUncompressedHex).map (· ++ [0])).bind parseSec1 == none
#guard ((hexBytes? generatorCompressedHex).map fun b => 0x05 :: b.tail).bind parseSec1 == none
#guard parseSec1 [0x00] == none
#guard parseSec1 (0x02 :: bytesOfNat 32 fieldPrime) == none

end Tests.Secp256k1
