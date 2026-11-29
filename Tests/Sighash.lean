import Tests.GoldenVectors
import BtcVerified.Script.Sighash.Legacy
import BtcVerified.Script.Sighash.WitnessV0
/-!
  # Signature-hash vectors

  Upstream vectors for the legacy and BIP143 signature hashes, checked at
  build time with `#guard`.

  * **Legacy** — a selection from Bitcoin Core's
    `src/test/data/sighash.json` (fetched from the `bitcoin/bitcoin` master
    branch). Each row is a raw transaction, a script code, an input index, a
    signed 32-bit hash type and the expected hash in display order (byte-reversed
    from the digest). The selection covers every combination of base type
    (`ALL`, `NONE`, `SINGLE`) and `ANYONECANPAY`, with and without an
    `OP_CODESEPARATOR` (`0xab`) in the script code, and unsigned indices above
    zero. The hash types are written as their unsigned 32-bit values.
    (All 500 rows of that file were also run against `Sighash.legacy` outside
    the build and agreed; only this selection is kept inline.)
  * **BIP143** — every worked example in `bip-0143.mediawiki` (fetched from
    the `bitcoin/bips` master branch): native P2WPKH, P2SH-P2WPKH, both
    native P2WSH examples, the six P2SH-P2WSH hash types, and both
    "No FindAndDelete" examples. The script code and amount are taken exactly
    as the BIP prints them (CompactSize-prefixed script, 8-byte LE amount) and
    decoded with the repository's codecs; where the BIP prints the preimage,
    it is compared byte for byte too. BIP143 prints `sigHash` in digest byte
    order.

  `sighash.json` contains no `SIGHASH_SINGLE`-bug row, so that case is
  checked on a BIP143 transaction with two inputs and one output, against
  Core's documented constant `uint256::ONE`.
-/

namespace Tests.Sighash

open BtcVerified BtcVerified.Serialize BtcVerified.Script
open Tests.GoldenVectors (hexBytes?)

set_option linter.hashCommand false

/-- Decode a whole transaction from hex, requiring every byte consumed. -/
def txOfHex? (hex : String) : Option Tx := do
  let (tx, rest) ← Codec.decode (α := Tx) (← hexBytes? hex)
  if rest.isEmpty then some tx else none

/-- Decode a whole value of a codec type from hex, requiring every byte
consumed. -/
def decodeHex? (α : Type) [Codec α] (hex : String) : Option α := do
  let (a, rest) ← Codec.decode (α := α) (← hexBytes? hex)
  if rest.isEmpty then some a else none

/-- A `sighash.json` row: the legacy signature hash of the decoded
transaction equals the expected hash, given in display (byte-reversed) order. -/
def legacyChecksOut (txHex scriptHex : String) (index : Nat) (hashType : UInt32)
    (expectedDisplay : String) : Bool :=
  match txOfHex? txHex, hexBytes? scriptHex, hexBytes? expectedDisplay with
  | some tx, some scriptCode, some expected =>
    (Sighash.legacy scriptCode tx index hashType).bytes == expected.reverse
  | _, _, _ => false

/-- A BIP143 example: with the script code (CompactSize-prefixed hex) and
amount (8-byte LE hex) as printed, the BIP143 signature hash of the decoded
transaction equals the printed `sigHash`. -/
def witnessV0ChecksOut (txHex : String) (index : Nat) (scriptCodeHex amountHex : String)
    (hashType : UInt32) (expected : String) : Bool :=
  match txOfHex? txHex, decodeHex? Script scriptCodeHex, decodeHex? UInt64 amountHex,
    hexBytes? expected with
  | some tx, some scriptCode, some amount, some digest =>
    (Sighash.witnessV0 scriptCode.code.val amount tx index hashType).bytes == digest
  | _, _, _, _ => false

/-- A BIP143 example's printed preimage: the BIP143 preimage of the decoded
transaction equals the printed bytes. -/
def witnessV0PreimageChecksOut (txHex : String) (index : Nat)
    (scriptCodeHex amountHex : String) (hashType : UInt32) (expected : String) : Bool :=
  match txOfHex? txHex, decodeHex? Script scriptCodeHex, decodeHex? UInt64 amountHex,
    hexBytes? expected with
  | some tx, some scriptCode, some amount, some preimage =>
    Sighash.witnessV0Preimage scriptCode.code.val amount tx.body index hashType == preimage
  | _, _, _, _ => false

/-! ## `FindAndDelete` and separator removal -/

-- A pattern is removed only at a token boundary: the `0xab` inside the push
-- `01 ab` survives; the bare `ab` opcode after it is removed.
#guard Sighash.findAndDelete [0x01, 0xab, 0xab, 0x51] [0xab] == [0x01, 0xab, 0x51]
-- Back-to-back occurrences at one boundary are all removed.
#guard Sighash.findAndDelete [0x02, 0x01, 0x02, 0x02, 0x01, 0x02, 0x51] [0x02, 0x01, 0x02]
  == [0x51]
-- A token that fails to read (a two-byte push with one byte) keeps its tail.
#guard Sighash.findAndDelete [0x51, 0x02, 0x51] [0x51] == [0x02, 0x51]
#guard Sighash.findAndDelete [0x51, 0x52] [] == [0x51, 0x52]
-- Separators are dropped from the script code; a separator byte inside a push is not.
#guard Sighash.serializeLegacyScriptCode [0x51, 0xab, 0x01, 0xab, 0xac]
  == [0x04, 0x51, 0x01, 0xab, 0xac]
-- A truncated push: Core counts the full length but writes only the opcode
-- and its complete one-byte length field.
#guard Sighash.serializeLegacyScriptCode [0x51, 0x4c, 0x05, 0x01] == [0x04, 0x51, 0x4c, 0x05]
-- A deliberately wrong expectation is rejected (the checker is not vacuous).
#guard !legacyChecksOut
  "fea256ce01272d125e577c0a09570a71366898280dda279b021000db1325f27e\
    dda41a53460100000002ab53c752c21c013c2b3a01000000000000000000"
  "65" 0 0x44479a5e
  "076b9f844f6ae429de228a2c337c704df1652c292b6c6494882190638dad9efe"

/-! ## Legacy vectors (`sighash.json`) -/

-- sighash.json data row 499: hashType 1145543262 = 0x44479a5e
#guard legacyChecksOut
  "fea256ce01272d125e577c0a09570a71366898280dda279b021000db1325f27e\
    dda41a53460100000002ab53c752c21c013c2b3a01000000000000000000"
  "65" 0 0x44479a5e
  "076b9f844f6ae429de228a2c337c704df1652c292b6c6494882190638dad9efd"

-- sighash.json data row 283: hashType 1055129103 = 0x3ee3fe0f
#guard legacyChecksOut
  "24f24cd90132b2162f938f1c22d3ca5e7daa83515883f31a61a5177aebf99d7d\
    b6bdfc398c010000000163ffffffff01d5562d0100000000016300000000"
  "5265ac5165ac5252ab" 0 0x3ee3fe0f
  "5eeb03e03806cd7bfd44bbba69c30f84c2c5120df9e68cd8facc605fcfbc9693"

-- sighash.json data row 166: hashType -513413204 = 0xe165efac
#guard legacyChecksOut
  "c33028b301d5093e1e8397270d75a0b009b2a6509a01861061ab022ca122a6ba\
    935b8513320200000000ffffffff013bcf5a0500000000015200000000"
  "" 0 0xe165efac
  "6b1459536f51482f5dbf42d7e561896557461e1e3b6bf67871e2b51faae2832c"

-- sighash.json data row 259: hashType 1790414254 = 0x6ab78dae
#guard legacyChecksOut
  "b240517501334021240427adb0b413433641555424f6d24647211e3e6bfbb22a\
    8045cbda2f000000000071bac8630112717802000000000000000000"
  "6a5165abac52656551" 0 0x6ab78dae
  "2c8be597620d95abd88f9c1cf4967c1ae3ca2309f3afec8928058c9598660e9e"

-- sighash.json data row 275: hashType -1912746174 = 0x8dfdcf42
#guard legacyChecksOut
  "2f7353dd02e395b0a4d16da0f7472db618857cd3de5b9e2789232952a9b154d2\
    49102245fd030000000151617fd88f103280b85b0a198198e438e7cab1a4c92b\
    a58409709997cc7a65a619eb9eec3c0200000003636aabffffffff0397481c02\
    00000000045300636a0dc97803000000000009d389030000000003ac6a531340\
    07bb"
  "0000536552526a" 0 0x8dfdcf42
  "30c4cd4bd6b291f7e9489cc4b4440a083f93a7664ea1f93e77a9597dab8ded9c"

-- sighash.json data row 363: hashType 1305123906 = 0x4dca9c42
#guard legacyChecksOut
  "d5c1b16f0248c60a3ddccf7ebd1b3f260360bbdf2230577d1c236891a1993725\
    e262e1b6cb000000000363636affffffff0a32362cfe68d25b243a015fc9aa17\
    2ea9c6b087c9e231474bb01824fd6bd8bc0300000005ab52ab516affffffff04\
    20d9a70200000000045152656a45765d0000000000055252536a5277bad10000\
    0000000252ab3f3f3803000000000463acac5200000000"
  "52636a52ab65" 1 0x4dca9c42
  "978dc178ecd03d403b048213d904653979d11c51730381c96c4208e3ea24243a"

-- sighash.json data row 353: hashType -163068286 = 0xf647c682
#guard legacyChecksOut
  "32fa0b0804e6ea101e137665a041cc2350b794e59bf42d9b09088b01cde806ec\
    1bbea077df0200000008515153650000006506a11c55904258fa418e57b88b12\
    724b81153260d3f4c9f080439789a391ab147aabb0fa0000000007000052ac51\
    ab510986f2a15c0d5e05d20dc876dd2dafa435276d53da7b47c393f20900e55f\
    163b97ce0b800000000008ab526a520065636a8087df7d4d9c985fb42308fb09\
    dce704650719140aa6050e8955fa5d2ea46b464a333f87000000000963630063\
    6a6565006affffffff01994a0d040000000002536500000000"
  "516563530065" 2 0xf647c682
  "f58637277d2bc42e18358dc55f7e87e7043f5e33f4ce1fc974e715ef0d3d1c2a"

-- sighash.json data row 50: hashType 797877378 = 0x2f8ea482
#guard legacyChecksOut
  "25ee54ef0187387564bb86e0af96baec54289ca8d15e81a507a2ed6668dc9268\
    3111dfb7a50100000004005263634cecf17d0429aa4d000000000007636a6aab\
    ab5263daa75601000000000251ab4df70a01000000000151980a890400000000\
    065253ac6a006377fd24e3"
  "65ab" 0 0x2f8ea482
  "069f38fd5d47abff46f04ee3ae27db03275e9aa4737fa0d2f5394779f9654845"

-- sighash.json data row 410: hashType 1444414211 = 0x56180303
#guard legacyChecksOut
  "6f62138301436f33a00b84a26a0457ccbfc0f82403288b9cbae39986b34357cb\
    2ff9b889b302000000045253655335a7ff6701bac9960400000000086552ab65\
    6352635200000000"
  "6aac51" 0 0x56180303
  "502a2435fd02898d2ff3ab08a3c19078414b32ec9b73d64a944834efc9dae10c"

-- sighash.json data row 384: hashType 1310125891 = 0x4e16ef43
#guard legacyChecksOut
  "5c45d09801bb4d8e7679d857b86b97697472d514f8b76d862460e7421e8617b1\
    5a2df217c6010000000863acacab6565006affffffff01156dbc030000000009\
    52ac63516551ac6aac00000000"
  "6aabac" 0 0x4e16ef43
  "270445ab77258ced2e5e22a6d0d8c36ac7c30fff9beefa4b3e981867b03fa0ad"

-- sighash.json data row 8: hashType -1960128125 = 0x8b2ad183
#guard legacyChecksOut
  "d3b7421e011f4de0f1cea9ba7458bf3486bee722519efab711a963fa8c100970\
    cf7488b7bb0200000003525352dcd61b300148be5d05000000000000000000"
  "535251536aac536a" 0 0x8b2ad183
  "29aa6d2d752d3310eba20442770ad345b7f6a35f96161ede5f07b33e92053e2a"

-- sighash.json data row 433: hashType -802456605 = 0xd02b7be3
#guard legacyChecksOut
  "009046a1023f266d0113556d604931374d7932b4d6a7952d08fbd9c9b87cbd83\
    f4f4c178b4030000000452ac526346e73b438c4516c60edd5488023131f07acb\
    5f9ea1540b3e84de92f4e3c432289781ea4900000000046500655357dfd6da02\
    baef910100000000026a007d101703000000000800516500abacac5100000000"
  "6aab6553ac" 0 0xd02b7be3
  "f8757fbb4448ca34e0cd41b997685b37238d331e70316659a9cc9087d116169d"

/-! ## BIP143 examples -/

/-- BIP143 native P2WPKH: the unsigned transaction. -/
def p2wpkhUnsignedHex : String :=
  "0100000002fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f\
    0000000000eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57\
    b90ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85\
    c95a783a76ac7a6d5988ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2\
    f0167faa815988ac11000000"

/-- BIP143 native P2WPKH: the signed transaction, with a `scriptSig` on input
0 and a witness on input 1. -/
def p2wpkhSignedHex : String :=
  "01000000000102fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad\
    969f00000000494830450221008b9d1dc26ba6a9cb62127b02742fa9d754cd3bebf337f7a5\
    5d114c8e5cdd30be022040529b194ba3f9281a99f2b1c0a19c0489bc22ede944ccf4ecbab4\
    cc618ef3ed01eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d\
    57b90ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f\
    85c95a783a76ac7a6d5988ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50c\
    e2f0167faa815988ac000247304402203609e17b84f6a7d30c80bfa610b5b4542f32a8a0d5\
    447a12fb1366d7f01cc44a0220573a954c4518331561406f90300e8f3358f51928d43c212a\
    8caed02de67eebee0121025476c2e83188368da1ff3e292e7acafcdb3566bb0ad253f62fc7\
    0f07aeee635711000000"

#guard witnessV0PreimageChecksOut p2wpkhUnsignedHex 1
  "1976a9141d0f172a0ecb48aee1be1f2687d2963ae33f71a188ac" "0046c32300000000" 1
  "0100000096b827c8483d4e9b96712b6713a7b68d6e8003a781feba36c31143470b4efd3752b0a642\
    eea2fb7ae638c36f6252b6750293dbe574a806984b8e4d8548339a3bef51e1b804cc89d182d27965\
    5c3aa89e815b1b309fe287d9b2b55d57b90ec68a010000001976a9141d0f172a0ecb48aee1be1f26\
    87d2963ae33f71a188ac0046c32300000000ffffffff863ef3e1a92afbfdb97f31ad0fc7683ee943\
    e9abcf2501590ff8f6551f47e5e51100000001000000"

#guard witnessV0ChecksOut p2wpkhUnsignedHex 1
  "1976a9141d0f172a0ecb48aee1be1f2687d2963ae33f71a188ac" "0046c32300000000" 1
  "c37af31116d1b27caf68aae9e3ac82f1477929014d5b917657d0eb49478cb670"

-- The signed transaction — a `scriptSig` added to input 0, a witness to
-- input 1 — has the same BIP143 signature hash.
#guard witnessV0ChecksOut p2wpkhSignedHex 1
  "1976a9141d0f172a0ecb48aee1be1f2687d2963ae33f71a188ac" "0046c32300000000" 1
  "c37af31116d1b27caf68aae9e3ac82f1477929014d5b917657d0eb49478cb670"

/-- BIP143 P2SH-P2WPKH: the unsigned transaction. -/
def p2shP2wpkhUnsignedHex : String :=
  "0100000001db6b1b20aa0fd7b23880be2ecbd4a98130974cf4748fb66092ac4d3ceb1a5477\
    0100000000feffffff02b8b4eb0b000000001976a914a457b684d7f0d539a46a45bbc043f3\
    5b59d0d96388ac0008af2f000000001976a914fd270b1ee6abcaea97fea7ad0402e8bd8ad6\
    d77c88ac92040000"

#guard witnessV0PreimageChecksOut p2shP2wpkhUnsignedHex 0
  "1976a91479091972186c449eb1ded22b78e40d009bdf008988ac" "00ca9a3b00000000" 1
  "01000000b0287b4a252ac05af83d2dcef00ba313af78a3e9c329afa216eb3aa2a7b4613a18606b35\
    0cd8bf565266bc352f0caddcf01e8fa789dd8a15386327cf8cabe198db6b1b20aa0fd7b23880be2e\
    cbd4a98130974cf4748fb66092ac4d3ceb1a5477010000001976a91479091972186c449eb1ded22b\
    78e40d009bdf008988ac00ca9a3b00000000feffffffde984f44532e2173ca0d64314fcefe6d30da\
    6f8cf27bafa706da61df8a226c839204000001000000"

#guard witnessV0ChecksOut p2shP2wpkhUnsignedHex 0
  "1976a91479091972186c449eb1ded22b78e40d009bdf008988ac" "00ca9a3b00000000" 1
  "64f3b0f4dd2bb3aa1ce8566d220cc74dda9df97d8490cc81d89d735c92e59fb6"

/-- BIP143 native P2WSH (first example): two inputs, one output. -/
def p2wshSingleUnsignedHex : String :=
  "0100000002fe3dc9208094f3ffd12645477b3dc56f60ec4fa8e6f5d67c565d1c6b9216b36e\
    0000000000ffffffff0815cf020f013ed6cf91d29f4202e8a58726b1ac6c79da47c23d1bee\
    0a6925f80000000000ffffffff0100f2052a010000001976a914a30741f8145e5acadf23f7\
    51864167f32e0963f788ac00000000"

-- `SIGHASH_SINGLE` on the second input, which has no matching output:
-- `hashOutputs` is zero and no `ONE` substitution happens in BIP143.
#guard witnessV0PreimageChecksOut p2wshSingleUnsignedHex 1
  "4721026dccc749adc2a9d0d89497ac511f760f45c47dc5ed9cf352a58ac706453880aeadab21\
    0255a9626aebf5e29c0e6538428ba0d1dcf6ca98ffdf086aa8ced5e0d0215ea465ac"
  "0011102401000000" 3
  "01000000ef546acf4a020de3898d1b8956176bb507e6211b5ed3619cd08b6ea7e2a09d410000000000\
    0000000000000000000000000000000000000000000000000000000815cf020f013ed6cf91d29f42\
    02e8a58726b1ac6c79da47c23d1bee0a6925f8000000004721026dccc749adc2a9d0d89497ac511f\
    760f45c47dc5ed9cf352a58ac706453880aeadab210255a9626aebf5e29c0e6538428ba0d1dcf6ca\
    98ffdf086aa8ced5e0d0215ea465ac0011102401000000ffffffff00000000000000000000000000\
    000000000000000000000000000000000000000000000003000000"

#guard witnessV0ChecksOut p2wshSingleUnsignedHex 1
  "4721026dccc749adc2a9d0d89497ac511f760f45c47dc5ed9cf352a58ac706453880aeadab21\
    0255a9626aebf5e29c0e6538428ba0d1dcf6ca98ffdf086aa8ced5e0d0215ea465ac"
  "0011102401000000" 3
  "82dde6e4f1e94d02c2b7ad03d2115d691f48d064e9d52f58194a6637e4194391"

#guard witnessV0ChecksOut p2wshSingleUnsignedHex 1
  "23210255a9626aebf5e29c0e6538428ba0d1dcf6ca98ffdf086aa8ced5e0d0215ea465ac"
  "0011102401000000" 3
  "fef7bd749cce710c5c052bd796df1af0d935e59cea63736268bcbe2d2134fc47"

-- The legacy algorithm on the same transaction and index hits the
-- `SIGHASH_SINGLE` bug: Core's `uint256::ONE`, i.e. `01` then 31 zero bytes.
#guard (txOfHex? p2wshSingleUnsignedHex).map
    (fun tx => (Sighash.legacy [0xac] tx 1 3).bytes) == some (1 :: List.replicate 31 0)

/-- BIP143 native P2WSH (second example): `SINGLE|ANYONECANPAY` on both
inputs. -/
def p2wshAcpUnsignedHex : String :=
  "0100000002e9b542c5176808107ff1df906f46bb1f2583b16112b95ee5380665ba7fcfc001\
    0000000000ffffffff80e68831516392fcd100d186b3c2c7b95c80b53c77e77c35ba03a66b\
    429a2a1b0000000000ffffffff0280969800000000001976a914de4b231626ef508c9a74a8\
    517e6783c0546d6b2888ac80969800000000001976a9146648a8cd4531e1ec47f35916de8e\
    259237294d1e88ac00000000"

#guard witnessV0PreimageChecksOut p2wshAcpUnsignedHex 0
  "270063ab68210392972e2eb617b2388771abe27235fd5ac44af8e61693261550447a4c3e39da98ac"
  "ffffff0000000000" 0x83
  "01000000000000000000000000000000000000000000000000000000000000000000000000000000\
    00000000000000000000000000000000000000000000000000000000e9b542c5176808107ff1df90\
    6f46bb1f2583b16112b95ee5380665ba7fcfc00100000000270063ab68210392972e2eb617b23887\
    71abe27235fd5ac44af8e61693261550447a4c3e39da98acffffff0000000000ffffffffb258eaf0\
    8c39fbe9fbac97c15c7e7adeb8df142b0df6f83e017f349c2b6fe3d20000000083000000"

#guard witnessV0ChecksOut p2wshAcpUnsignedHex 0
  "270063ab68210392972e2eb617b2388771abe27235fd5ac44af8e61693261550447a4c3e39da98ac"
  "ffffff0000000000" 0x83
  "e9071e75e25b8a1e298a72f0d2e9f4f95a0f5cdf86a533cda597eb402ed13b3a"

#guard witnessV0ChecksOut p2wshAcpUnsignedHex 1
  "2468210392972e2eb617b2388771abe27235fd5ac44af8e61693261550447a4c3e39da98ac"
  "ffffff0000000000" 0x83
  "cd72f1f1a433ee9df816857fad88d8ebd97e09a75cd481583eb841c330275e54"

/-- BIP143 P2SH-P2WSH: the unsigned transaction. -/
def p2shP2wshUnsignedHex : String :=
  "010000000136641869ca081e70f394c6948e8af409e18b619df2ed74aa106c1ca29787b96e\
    0100000000ffffffff0200e9a435000000001976a914389ffce9cd9ae88dcc0631e88a821f\
    fdbe9bfe2688acc0832f05000000001976a9147480a33f950689af511e6e84c138dbbd3c3e\
    e41588ac00000000"

/-- BIP143 P2SH-P2WSH: the 6-of-6 multisig witness script as script code. -/
def p2shP2wshScriptCodeHex : String :=
  "cf56210307b8ae49ac90a048e9b53357a2354b3334e9c8bee813ecb98e99a7e07e8c3ba32103b2\
    8f0c28bfab54554ae8c658ac5c3e0ce6e79ad336331f78c428dd43eea8449b21034b8113d70341\
    3d57761b8b9781957b8c0ac1dfe69f492580ca4195f50376ba4a21033400f6afecb833092a9a21\
    cfdf1ed1376e58c5d1f47de74683123987e967a8f42103a6d48b1131e94ba04d9737d61acdaa13\
    22008af9602b3b14862c07a1789aac162102d8b661b0b3302ee2f162b09e07a55ad5dfbe673a9f\
    01d9f0c19617681024306b56ae"

#guard witnessV0ChecksOut p2shP2wshUnsignedHex 0 p2shP2wshScriptCodeHex "b168de3a00000000" 0x01
  "185c0be5263dce5b4bb50a047973c1b6272bfbd0103a89444597dc40b248ee7c"
#guard witnessV0ChecksOut p2shP2wshUnsignedHex 0 p2shP2wshScriptCodeHex "b168de3a00000000" 0x02
  "e9733bc60ea13c95c6527066bb975a2ff29a925e80aa14c213f686cbae5d2f36"
#guard witnessV0ChecksOut p2shP2wshUnsignedHex 0 p2shP2wshScriptCodeHex "b168de3a00000000" 0x03
  "1e1f1c303dc025bd664acb72e583e933fae4cff9148bf78c157d1e8f78530aea"
#guard witnessV0ChecksOut p2shP2wshUnsignedHex 0 p2shP2wshScriptCodeHex "b168de3a00000000" 0x81
  "2a67f03e63a6a422125878b40b82da593be8d4efaafe88ee528af6e5a9955c6e"
#guard witnessV0ChecksOut p2shP2wshUnsignedHex 0 p2shP2wshScriptCodeHex "b168de3a00000000" 0x82
  "781ba15f3779d5542ce8ecb5c18716733a5ee42a6f51488ec96154934e2c890a"
#guard witnessV0ChecksOut p2shP2wshUnsignedHex 0 p2shP2wshScriptCodeHex "b168de3a00000000" 0x83
  "511e8e52ed574121fc1b654970395502128263f62662e076dc6baf05c2e6a99b"

-- No FindAndDelete (`OP_CHECKSIGVERIFY` form): the signature push stays in
-- the script code.
#guard witnessV0ChecksOut
  "010000000169c12106097dc2e0526493ef67f21269fe888ef05c7a3a5dacab38e1ac8387f14c1d00\
    0000ffffffff0101000000000000000000000000"
  0
  "4aad4830450220487fb382c4974de3f7d834c1b617fe15860828c7f96454490edd6d891556dcc902\
    2100baf95feb48f845d5bfc9882eb6aeefa1bc3790e39f59eaa46ff7f15ae626c53e01"
  "400d030000000000" 1
  "71c9cd9b2869b9c70b01b1f0360c148f42dee72297db312638df136f43311f23"

/-- BIP143 "No FindAndDelete", `OP_CHECKMULTISIGVERIFY` form: the signed
SegWit transaction as printed. -/
def noFindAndDeleteMultisigHex : String :=
  "010000000001019275cb8d4a485ce95741c013f7c0d28722160008021bb469a11982d47a662896\
    4c1d000000ffffffff0101000000000000000007004830450220487fb382c4974de3f7d834c1b6\
    17fe15860828c7f96454490edd6d891556dcc9022100baf95feb48f845d5bfc9882eb6aeefa1bc\
    3790e39f59eaa46ff7f15ae626c53e0148304502205286f726690b2e9b0207f0345711e63fa701\
    2045b9eb0f19c2458ce1db90cf43022100e89f17f86abc5b149eba4115d4f128bcf45d77fb3ecd\
    d34f594091340c0395960101022102966f109c54e85d3aee8321301136cedeb9fc710fdef58a9d\
    e8a73942f8e567c021034ffc99dd9a79dd3cb31e2ab3e0b09e0e67db41ac068c625cd1f4915760\
    16c84e9552af4830450220487fb382c4974de3f7d834c1b617fe15860828c7f96454490edd6d89\
    1556dcc9022100baf95feb48f845d5bfc9882eb6aeefa1bc3790e39f59eaa46ff7f15ae626c53e\
    0148304502205286f726690b2e9b0207f0345711e63fa7012045b9eb0f19c2458ce1db90cf4302\
    2100e89f17f86abc5b149eba4115d4f128bcf45d77fb3ecdd34f594091340c039596017500000000"

/-- The script code of the `OP_CHECKMULTISIGVERIFY` example, as its preimage
prints it. -/
def noFindAndDeleteMultisigScriptCodeHex : String :=
  "9552af4830450220487fb382c4974de3f7d834c1b617fe15860828c7f96454490edd6d891556dc\
    c9022100baf95feb48f845d5bfc9882eb6aeefa1bc3790e39f59eaa46ff7f15ae626c53e014830\
    4502205286f726690b2e9b0207f0345711e63fa7012045b9eb0f19c2458ce1db90cf43022100e8\
    9f17f86abc5b149eba4115d4f128bcf45d77fb3ecdd34f594091340c0395960175"

#guard witnessV0PreimageChecksOut noFindAndDeleteMultisigHex 0
  noFindAndDeleteMultisigScriptCodeHex "400d030000000000" 1
  "0100000039283953eb1e26994dde57b7f9362a79a8c523e2f8deba943c27e826a005f1e63bb13029\
    ce7b1f559ef5e747fcac439f1455a2ec7c5f09b72290795e706650449275cb8d4a485ce95741c013\
    f7c0d28722160008021bb469a11982d47a6628964c1d00009552af4830450220487fb382c4974de3\
    f7d834c1b617fe15860828c7f96454490edd6d891556dcc9022100baf95feb48f845d5bfc9882eb6\
    aeefa1bc3790e39f59eaa46ff7f15ae626c53e0148304502205286f726690b2e9b0207f0345711e6\
    3fa7012045b9eb0f19c2458ce1db90cf43022100e89f17f86abc5b149eba4115d4f128bcf45d77fb\
    3ecdd34f594091340c0395960175400d030000000000ffffffffe5d196bfb21caca9dbd654cafb3b\
    4dc0c4882c8927d2eb300d9539dd0b9342280000000001000000"

#guard witnessV0ChecksOut noFindAndDeleteMultisigHex 0
  noFindAndDeleteMultisigScriptCodeHex "400d030000000000" 1
  "c1628a1e7c67f14ca0c27c06e4fdeec2e6d1a73c7a91d7c046ff83e835aebb72"

end Tests.Sighash
