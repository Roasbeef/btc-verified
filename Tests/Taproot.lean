import BtcVerified.Script.Sighash.Taproot
import BtcVerified.Script.Taproot
import BtcVerified.Crypto.Secp256k1.Schnorr
/-!
  # BIP341 wallet vectors

  Checks the Taproot commitment layer (`Script.Taproot`) and the Taproot
  signature message (`Script.Sighash.Taproot`) against the BIP341 wallet test
  vectors, `bip-0341/wallet-test-vectors.json` in the `bitcoin/bips`
  repository (fetched from
  `raw.githubusercontent.com/bitcoin/bips/master/bip-0341/`, SHA-256
  `403e19fb81dd1f31e745699216308f61fb403774b2aafa87b631b8f7c042d37f`). The
  data section below is generated from that file by `Tests/taproot_vectors.py`;
  no vector is typed by hand.

  * **`scriptPubKey` vectors** (7): every leaf's `TapLeaf` hash, the merkle
    root of the script tree, the `TapTweak` hash, the tweaked output key and
    the `OP_1 <32 bytes>` `scriptPubKey`. Every published control block
    verifies against its leaf's script with `verifyScriptPath`; the same
    block with its parity bit flipped, its last byte flipped, or its last
    byte dropped, and the right block with a script one byte longer, all
    fail.
  * **`keyPathSpending` vectors** (1 transaction, 7 inputs): the transaction
    decodes with `Codec Tx`; the five precomputed `sha_*` values; for every
    input the bytes `0x00 ‖ SigMsg` (the vector's `sigMsg`) and the
    `TapSighash` digest (`sigHash`); the input's tweak and output key against
    the spent `scriptPubKey`; and the published key-path signature verifies
    under BIP340 against that output key and digest, with the trailing hash
    type byte (absent exactly for `SIGHASH_DEFAULT`). Hash types 4 and 0x84,
    a short spent-output list, and an index past the last input give no
    digest.

  The file has no annex and no BIP342 (script-path) signature message
  vector; those branches are covered only by the module's theorems.

  Each `#guard` runs when the file is elaborated. Like `Tests/Secp256k1`, the
  file imports only the modules under test, so it carries its own hex reader.
-/

namespace Tests.Taproot

open BtcVerified BtcVerified.Serialize BtcVerified.Script BtcVerified.Script.Taproot
open BtcVerified.Secp256k1

set_option linter.hashCommand false
set_option linter.style.longLine false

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

/-- Parse a hex string into bytes, mapping a malformed string to `[]` (no
vector has an empty field where a check would then pass by accident). -/
def hex (s : String) : List UInt8 := (hexBytes? s).getD []

#guard hexBytes? "00ff10Ab" == some [0x00, 0xff, 0x10, 0xab]
#guard hexBytes? "0" == none

/-! ## Vector shapes -/

/-- A BIP341 script tree as the vectors give it: a leaf with its id, leaf
version and script, or a pair of subtrees. -/
inductive TreeVector where
  /-- A leaf: its id in the vector, leaf version, and script hex. -/
  | leaf (id : Nat) (leafVersion : UInt8) (script : String)
  /-- A branch over two subtrees. -/
  | branch (left right : TreeVector)

/-- The merkle root of a script tree: `TapLeaf` at the leaves, `TapBranch`
above them. -/
def TreeVector.root : TreeVector → List UInt8
  | leaf _ v s => tapLeafHash v (hex s)
  | branch l r => tapBranchHash l.root r.root

/-- The leaves of a script tree, left to right. -/
def TreeVector.leaves : TreeVector → List (Nat × UInt8 × String)
  | leaf id v s => [(id, v, s)]
  | branch l r => l.leaves ++ r.leaves

/-- One `scriptPubKey` vector, byte fields in hex. -/
structure ScriptPubKeyVector where
  /-- The x-only internal key. -/
  internalPubkey : String
  /-- The script tree, if any. -/
  tree : Option TreeVector
  /-- The published leaf hashes, indexed by leaf id. -/
  leafHashes : List String
  /-- The published merkle root (absent without a tree). -/
  merkleRoot : Option String
  /-- The published `TapTweak` hash. -/
  tweak : String
  /-- The published output key. -/
  tweakedPubkey : String
  /-- The published `scriptPubKey`. -/
  scriptPubKey : String
  /-- The published control blocks, indexed by leaf id. -/
  controlBlocks : List String

/-- One key-path input of a `keyPathSpending` vector. -/
structure KeyPathInput where
  /-- The input index. -/
  index : Nat
  /-- The input's x-only internal key. -/
  internalPubkey : String
  /-- The script tree's merkle root, if the output has one. -/
  merkleRoot : Option String
  /-- The hash type signed with. -/
  hashType : UInt8
  /-- The published `TapTweak` hash. -/
  tweak : String
  /-- The published `0x00 ‖ SigMsg` bytes. -/
  sigMsg : String
  /-- The published `TapSighash` digest. -/
  sigHash : String
  /-- The published key-path signature (64 bytes, or 65 with a hash type). -/
  signature : String

/-- One `keyPathSpending` vector: an unsigned transaction, the outputs it
spends, the precomputed `sha_*` values, and its key-path inputs. -/
structure KeyPathVector where
  /-- The unsigned transaction. -/
  rawUnsignedTx : String
  /-- The spent outputs in input order: `scriptPubKey` hex and amount. -/
  utxosSpent : List (String × Nat)
  /-- The published `sha_amounts`. -/
  hashAmounts : String
  /-- The published `sha_outputs`. -/
  hashOutputs : String
  /-- The published `sha_prevouts`. -/
  hashPrevouts : String
  /-- The published `sha_scriptpubkeys`. -/
  hashScriptPubkeys : String
  /-- The published `sha_sequences`. -/
  hashSequences : String
  /-- The key-path inputs. -/
  inputs : List KeyPathInput

/-! ## Checks -/

/-- Every leaf of the vector's tree hashes to the published leaf hash of its
id. -/
def ScriptPubKeyVector.leafHashesMatch (v : ScriptPubKeyVector) : Bool :=
  match v.tree with
  | none => v.leafHashes.isEmpty
  | some t =>
    t.leaves.length == v.leafHashes.length &&
      t.leaves.all fun (id, ver, s) => some (tapLeafHash ver (hex s)) == (v.leafHashes[id]?.map hex)

/-- The merkle root of the vector's tree is the published one. -/
def ScriptPubKeyVector.rootMatches (v : ScriptPubKeyVector) : Bool :=
  v.tree.map TreeVector.root == v.merkleRoot.map hex

/-- The tweak, output key and `scriptPubKey` are the published ones. -/
def ScriptPubKeyVector.tweakMatches (v : ScriptPubKeyVector) : Bool :=
  let root := (v.tree.map TreeVector.root).getD []
  tapTweak (hex v.internalPubkey) root == hex v.tweak &&
    match tweakPubKey (hex v.internalPubkey) root with
    | some (_, q) => q == hex v.tweakedPubkey && [0x51, 0x20] ++ q == hex v.scriptPubKey
    | none => false

/-- Every published control block verifies its leaf's script against the
output key, and each corruption of it fails. -/
def ScriptPubKeyVector.controlBlocksVerify (v : ScriptPubKeyVector) : Bool :=
  let q := hex v.tweakedPubkey
  match v.tree with
  | none => v.controlBlocks.isEmpty
  | some t =>
    t.leaves.length == v.controlBlocks.length &&
      t.leaves.all fun (id, _, s) =>
        let script := hex s
        let cb := hex (v.controlBlocks[id]?.getD "")
        let flipParity := cb.modifyHead (· ^^^ 1)
        let flipLast := cb.dropLast ++ cb.getLast?.toList.map (· ^^^ 1)
        verifyScriptPath q cb script &&
          !verifyScriptPath q flipParity script &&
          !verifyScriptPath q flipLast script &&
          !verifyScriptPath q cb.dropLast script &&
          !verifyScriptPath q cb (script ++ [0x00])

/-- Build a script from raw bytes (`none` if too long to count). -/
def scriptOfBytes? (bytes : List UInt8) : Option Script :=
  (CountedList.ofList? bytes).map Script.mk

/-- The vector's spent outputs as `TxOut`s, in input order. -/
def KeyPathVector.spentOutputs (v : KeyPathVector) : List TxOut :=
  v.utxosSpent.filterMap fun (spk, amount) =>
    (scriptOfBytes? (hex spk)).map fun script => ⟨UInt64.ofNat amount, script⟩

/-- Decode a whole transaction from hex, requiring every byte consumed. -/
def txOfHex? (s : String) : Option Tx := do
  let (tx, rest) ← Codec.decode (α := Tx) (← hexBytes? s)
  if rest.isEmpty then some tx else none

/-- The five precomputed `sha_*` values are the published ones. -/
def KeyPathVector.precomputedMatch (v : KeyPathVector) : Bool :=
  match txOfHex? v.rawUnsignedTx with
  | none => false
  | some tx =>
    let inputs := Sighash.inputCommitments tx.body
    v.spentOutputs.length == v.utxosSpent.length &&
      Sighash.Taproot.shaAmounts v.spentOutputs == hex v.hashAmounts &&
      Sighash.Taproot.shaOutputs tx.body.outputs.val == hex v.hashOutputs &&
      Sighash.Taproot.shaPrevouts inputs == hex v.hashPrevouts &&
      Sighash.Taproot.shaScriptPubKeys v.spentOutputs == hex v.hashScriptPubkeys &&
      Sighash.Taproot.shaSequences inputs == hex v.hashSequences

/-- For one input: the signature message and digest are the published ones,
the tweak and output key match the spent `scriptPubKey`, and the published
signature verifies under the output key. -/
def KeyPathVector.inputChecks (v : KeyPathVector) (i : KeyPathInput) : Bool :=
  match txOfHex? v.rawUnsignedTx with
  | none => false
  | some tx =>
    let spent := v.spentOutputs
    let root := (i.merkleRoot.map hex).getD []
    let spk := (spent[i.index]?.map fun o => o.scriptPubKey.code.val).getD []
    let sig := hex i.signature
    let digest := Sighash.taproot spent tx i.index i.hashType none none
    Sighash.Taproot.preimage tx i.index spent i.hashType none none == some (hex i.sigMsg) &&
      digest.map Hash256.bytes == some (hex i.sigHash) &&
      tapTweak (hex i.internalPubkey) root == hex i.tweak &&
      (match tweakPubKey (hex i.internalPubkey) root with
        | some (_, q) => [0x51, 0x20] ++ q == spk
        | none => false) &&
      (if i.hashType == 0 then sig.length == 64 else sig.length == 65 && sig[64]? == some i.hashType) &&
      Schnorr.verify (spk.drop 2) (hex i.sigHash) (sig.take 64)

/-- Undefined cases on the vector's transaction: hash types 4 and 0x84, a
spent-output list one short, and an index past the last input. -/
def KeyPathVector.undefinedCases (v : KeyPathVector) : Bool :=
  match txOfHex? v.rawUnsignedTx with
  | none => false
  | some tx =>
    let spent := v.spentOutputs
    let n := tx.body.inputs.val.length
    (Sighash.taproot spent tx 0 4 none none).isNone &&
      (Sighash.taproot spent tx 0 0x84 none none).isNone &&
      (Sighash.taproot spent.dropLast tx 0 0 none none).isNone &&
      (Sighash.taproot spent tx n 0 none none).isNone &&
      (Sighash.taproot spent tx 0 0 none none).isSome

/-! ## Data -/

-- BEGIN GENERATED (Tests/taproot_vectors.py)

/-- BIP341 wallet vector `scriptPubKey[0]`. -/
def scriptPubKeyVector0 : ScriptPubKeyVector where
  internalPubkey := "d6889cb081036e0faefa3a35157ad71086b123b2b144b649798b494c300a961d"
  tree := none
  leafHashes := []
  merkleRoot := none
  tweak := "b86e7be8f39bab32a6f2c0443abbc210f0edac0e2c53d501b36b64437d9c6c70"
  tweakedPubkey := "53a1f6e454df1aa2776a2814a721372d6258050de330b3c6d10ee8f4e0dda343"
  scriptPubKey := "512053a1f6e454df1aa2776a2814a721372d6258050de330b3c6d10ee8f4e0dd\
    a343"
  controlBlocks := []

/-- BIP341 wallet vector `scriptPubKey[1]`. -/
def scriptPubKeyVector1 : ScriptPubKeyVector where
  internalPubkey := "187791b6f712a8ea41c8ecdd0ee77fab3e85263b37e1ec18a3651926b3a6cf27"
  tree := some (.leaf 0 192 "20d85a959b0290bf19bb89ed43c916be835475d013da4b362117393e25a48229\
          b8ac")
  leafHashes := [
    "5b75adecf53548f3ec6ad7d78383bf84cc57b55a3127c72b9a2481752dd88b21"]
  merkleRoot := some "5b75adecf53548f3ec6ad7d78383bf84cc57b55a3127c72b9a2481752dd88b21"
  tweak := "cbd8679ba636c1110ea247542cfbd964131a6be84f873f7f3b62a777528ed001"
  tweakedPubkey := "147c9c57132f6e7ecddba9800bb0c4449251c92a1e60371ee77557b6620f3ea3"
  scriptPubKey := "5120147c9c57132f6e7ecddba9800bb0c4449251c92a1e60371ee77557b6620f\
    3ea3"
  controlBlocks := [
    "c1187791b6f712a8ea41c8ecdd0ee77fab3e85263b37e1ec18a3651926b3a6cf\
      27"]

/-- BIP341 wallet vector `scriptPubKey[2]`. -/
def scriptPubKeyVector2 : ScriptPubKeyVector where
  internalPubkey := "93478e9488f956df2396be2ce6c5cced75f900dfa18e7dabd2428aae78451820"
  tree := some (.leaf 0 192 "20b617298552a72ade070667e86ca63b8f5789a9fe8731ef91202a91c9f34590\
          07ac")
  leafHashes := [
    "c525714a7f49c28aedbbba78c005931a81c234b2f6c99a73e4d06082adc8bf2b"]
  merkleRoot := some "c525714a7f49c28aedbbba78c005931a81c234b2f6c99a73e4d06082adc8bf2b"
  tweak := "6af9e28dbf9d6aaf027696e2598a5b3d056f5fd2355a7fd5a37a0e5008132d30"
  tweakedPubkey := "e4d810fd50586274face62b8a807eb9719cef49c04177cc6b76a9a4251d5450e"
  scriptPubKey := "5120e4d810fd50586274face62b8a807eb9719cef49c04177cc6b76a9a4251d5\
    450e"
  controlBlocks := [
    "c093478e9488f956df2396be2ce6c5cced75f900dfa18e7dabd2428aae784518\
      20"]

/-- BIP341 wallet vector `scriptPubKey[3]`. -/
def scriptPubKeyVector3 : ScriptPubKeyVector where
  internalPubkey := "ee4fe085983462a184015d1f782d6a5f8b9c2b60130aff050ce221ecf3786592"
  tree := some (.branch
      (.leaf 0 192 "20387671353e273264c495656e27e39ba899ea8fee3bb69fb2a680e22093447d\
            48ac")
      (.leaf 1 250 "06424950333431"))
  leafHashes := [
    "8ad69ec7cf41c2a4001fd1f738bf1e505ce2277acdcaa63fe4765192497f47a7",
    "f224a923cd0021ab202ab139cc56802ddb92dcfc172b9212261a539df79a112a"]
  merkleRoot := some "6c2dc106ab816b73f9d07e3cd1ef2c8c1256f519748e0813e4edd2405d277bef"
  tweak := "9e0517edc8259bb3359255400b23ca9507f2a91cd1e4250ba068b4eafceba4a9"
  tweakedPubkey := "712447206d7a5238acc7ff53fbe94a3b64539ad291c7cdbc490b7577e4b17df5"
  scriptPubKey := "5120712447206d7a5238acc7ff53fbe94a3b64539ad291c7cdbc490b7577e4b1\
    7df5"
  controlBlocks := [
    "c0ee4fe085983462a184015d1f782d6a5f8b9c2b60130aff050ce221ecf37865\
      92f224a923cd0021ab202ab139cc56802ddb92dcfc172b9212261a539df79a11\
      2a",
    "faee4fe085983462a184015d1f782d6a5f8b9c2b60130aff050ce221ecf37865\
      928ad69ec7cf41c2a4001fd1f738bf1e505ce2277acdcaa63fe4765192497f47\
      a7"]

/-- BIP341 wallet vector `scriptPubKey[4]`. -/
def scriptPubKeyVector4 : ScriptPubKeyVector where
  internalPubkey := "f9f400803e683727b14f463836e1e78e1c64417638aa066919291a225f0e8dd8"
  tree := some (.branch
      (.leaf 0 192 "2044b178d64c32c4a05cc4f4d1407268f764c940d20ce97abfd44db5c3592b72\
            fdac")
      (.leaf 1 192 "07546170726f6f74"))
  leafHashes := [
    "64512fecdb5afa04f98839b50e6f0cb7b1e539bf6f205f67934083cdcc3c8d89",
    "2cb2b90daa543b544161530c925f285b06196940d6085ca9474d41dc3822c5cb"]
  merkleRoot := some "ab179431c28d3b68fb798957faf5497d69c883c6fb1e1cd9f81483d87bac90cc"
  tweak := "639f0281b7ac49e742cd25b7f188657626da1ad169209078e2761cefd91fd65e"
  tweakedPubkey := "77e30a5522dd9f894c3f8b8bd4c4b2cf82ca7da8a3ea6a239655c39c050ab220"
  scriptPubKey := "512077e30a5522dd9f894c3f8b8bd4c4b2cf82ca7da8a3ea6a239655c39c050a\
    b220"
  controlBlocks := [
    "c1f9f400803e683727b14f463836e1e78e1c64417638aa066919291a225f0e8d\
      d82cb2b90daa543b544161530c925f285b06196940d6085ca9474d41dc3822c5\
      cb",
    "c1f9f400803e683727b14f463836e1e78e1c64417638aa066919291a225f0e8d\
      d864512fecdb5afa04f98839b50e6f0cb7b1e539bf6f205f67934083cdcc3c8d\
      89"]

/-- BIP341 wallet vector `scriptPubKey[5]`. -/
def scriptPubKeyVector5 : ScriptPubKeyVector where
  internalPubkey := "e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e6f"
  tree := some (.branch
      (.leaf 0 192 "2072ea6adcf1d371dea8fba1035a09f3d24ed5a059799bae114084130ee5898e\
            69ac")
      (.branch
        (.leaf 1 192 "202352d137f2f3ab38d1eaa976758873377fa5ebb817372c71e2c542313d4abd\
              a8ac")
        (.leaf 2 192 "207337c0dd4253cb86f2c43a2351aadd82cccb12a172cd120452b9bb8324f218\
              6aac")))
  leafHashes := [
    "2645a02e0aac1fe69d69755733a9b7621b694bb5b5cde2bbfc94066ed62b9817",
    "ba982a91d4fc552163cb1c0da03676102d5b7a014304c01f0c77b2b8e888de1c",
    "9e31407bffa15fefbf5090b149d53959ecdf3f62b1246780238c24501d5ceaf6"]
  merkleRoot := some "ccbd66c6f7e8fdab47b3a486f59d28262be857f30d4773f2d5ea47f7761ce0e2"
  tweak := "b57bfa183d28eeb6ad688ddaabb265b4a41fbf68e5fed2c72c74de70d5a786f4"
  tweakedPubkey := "91b64d5324723a985170e4dc5a0f84c041804f2cd12660fa5dec09fc21783605"
  scriptPubKey := "512091b64d5324723a985170e4dc5a0f84c041804f2cd12660fa5dec09fc2178\
    3605"
  controlBlocks := [
    "c0e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e\
      6fffe578e9ea769027e4f5a3de40732f75a88a6353a09d767ddeb66accef85e5\
      53",
    "c0e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e\
      6f9e31407bffa15fefbf5090b149d53959ecdf3f62b1246780238c24501d5cea\
      f62645a02e0aac1fe69d69755733a9b7621b694bb5b5cde2bbfc94066ed62b98\
      17",
    "c0e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e\
      6fba982a91d4fc552163cb1c0da03676102d5b7a014304c01f0c77b2b8e888de\
      1c2645a02e0aac1fe69d69755733a9b7621b694bb5b5cde2bbfc94066ed62b98\
      17"]

/-- BIP341 wallet vector `scriptPubKey[6]`. -/
def scriptPubKeyVector6 : ScriptPubKeyVector where
  internalPubkey := "55adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a0312d"
  tree := some (.branch
      (.leaf 0 192 "2071981521ad9fc9036687364118fb6ccd2035b96a423c59c5430e98310a11ab\
            e2ac")
      (.branch
        (.leaf 1 192 "20d5094d2dbe9b76e2c245a2b89b6006888952e2faa6a149ae318d69e5206177\
              48ac")
        (.leaf 2 192 "20c440b462ad48c7a77f94cd4532d8f2119dcebbd7c9764557e62726419b08ad\
              4cac")))
  leafHashes := [
    "f154e8e8e17c31d3462d7132589ed29353c6fafdb884c5a6e04ea938834f0d9d",
    "737ed1fe30bc42b8022d717b44f0d93516617af64a64753b7a06bf16b26cd711",
    "d7485025fceb78b9ed667db36ed8b8dc7b1f0b307ac167fa516fe4352b9f4ef7"]
  merkleRoot := some "2f6b2c5397b6d68ca18e09a3f05161668ffe93a988582d55c6f07bd5b3329def"
  tweak := "6579138e7976dc13b6a92f7bfd5a2fc7684f5ea42419d43368301470f3b74ed9"
  tweakedPubkey := "75169f4001aa68f15bbed28b218df1d0a62cbbcf1188c6665110c293c907b831"
  scriptPubKey := "512075169f4001aa68f15bbed28b218df1d0a62cbbcf1188c6665110c293c907\
    b831"
  controlBlocks := [
    "c155adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a031\
      2d3cd369a528b326bc9d2133cbd2ac21451acb31681a410434672c8e34fe757e\
      91",
    "c155adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a031\
      2dd7485025fceb78b9ed667db36ed8b8dc7b1f0b307ac167fa516fe4352b9f4e\
      f7f154e8e8e17c31d3462d7132589ed29353c6fafdb884c5a6e04ea938834f0d\
      9d",
    "c155adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a031\
      2d737ed1fe30bc42b8022d717b44f0d93516617af64a64753b7a06bf16b26cd7\
      11f154e8e8e17c31d3462d7132589ed29353c6fafdb884c5a6e04ea938834f0d\
      9d"]

/-- Every `scriptPubKey` vector of the BIP341 wallet vectors, in file order. -/
def scriptPubKeyVectors : List ScriptPubKeyVector :=
  [scriptPubKeyVector0, scriptPubKeyVector1, scriptPubKeyVector2, scriptPubKeyVector3, scriptPubKeyVector4, scriptPubKeyVector5, scriptPubKeyVector6]

/-- BIP341 wallet vector `keyPathSpending[0]`. -/
def keyPathVector0 : KeyPathVector where
  rawUnsignedTx :=
    "02000000097de20cbff686da83a54981d2b9bab3586f4ca7e48f57f5b5596311\
    5f3b334e9c010000000000000000d7b7cab57b1393ace2d064f4d4a2cb8af6de\
    f61273e127517d44759b6dafdd990000000000fffffffff8e1f5833843336892\
    28c5d28eac13366be082dc57441760d957275419a418420000000000ffffffff\
    f0689180aa63b30cb162a73c6d2a38b7eeda2a83ece74310fda0843ad604853b\
    0100000000feffffffaa5202bdf6d8ccd2ee0f0202afbbb7461d9264a25e5bfd\
    3c5a52ee1239e0ba6c0000000000feffffff956149bdc66faa968eb2be2d2faa\
    29718acbfe3941215893a2a3446d32acd050000000000000000000e664b9773b\
    88c09c32cb70a2a3e4da0ced63b7ba3b22f848531bbb1d5d5f4c940100000000\
    00000000e9aa6b8e6c9de67619e6a3924ae25696bb7b694bb677a632a74ef7ea\
    dfd4eabf0000000000ffffffffa778eb6a263dc090464cd125c466b5a9966772\
    0b1c110468831d058aa1b82af10100000000ffffffff0200ca9a3b0000000019\
    76a91406afd46bcdfd22ef94ac122aa11f241244a37ecc88ac807840cb000000\
    0020ac9a87f5594be208f8532db38cff670c450ed2fea8fcdefcc9a663f78bab\
    962b0065cd1d"
  utxosSpent := [
    ("512053a1f6e454df1aa2776a2814a721372d6258050de330b3c6d10ee8f4e0dd\
      a343", 420000000),
    ("5120147c9c57132f6e7ecddba9800bb0c4449251c92a1e60371ee77557b6620f\
      3ea3", 462000000),
    ("76a914751e76e8199196d454941c45d1b3a323f1433bd688ac", 294000000),
    ("5120e4d810fd50586274face62b8a807eb9719cef49c04177cc6b76a9a4251d5\
      450e", 504000000),
    ("512091b64d5324723a985170e4dc5a0f84c041804f2cd12660fa5dec09fc2178\
      3605", 630000000),
    ("00147dd65592d0ab2fe0d0257d571abf032cd9db93dc", 378000000),
    ("512075169f4001aa68f15bbed28b218df1d0a62cbbcf1188c6665110c293c907\
      b831", 672000000),
    ("5120712447206d7a5238acc7ff53fbe94a3b64539ad291c7cdbc490b7577e4b1\
      7df5", 546000000),
    ("512077e30a5522dd9f894c3f8b8bd4c4b2cf82ca7da8a3ea6a239655c39c050a\
      b220", 588000000)]
  hashAmounts := "58a6964a4f5f8f0b642ded0a8a553be7622a719da71d1f5befcefcdee8e0fde6"
  hashOutputs := "a2e6dab7c1f0dcd297c8d61647fd17d821541ea69c3cc37dcbad7f90d4eb4bc5"
  hashPrevouts := "e3b33bb4ef3a52ad1fffb555c0d82828eb22737036eaeb02a235d82b909c4c3f"
  hashScriptPubkeys := "23ad0f61ad2bca5ba6a7693f50fce988e17c3780bf2b1e720cfbb38fbdd52e21"
  hashSequences := "18959c7221ab5ce9e26c3cd67b22c24f8baa54bac281d8e6b05e400e6c3a957e"
  inputs := [
    { index := 0
      internalPubkey := "d6889cb081036e0faefa3a35157ad71086b123b2b144b649798b494c300a961d"
      merkleRoot := none
      hashType := 3
      tweak := "b86e7be8f39bab32a6f2c0443abbc210f0edac0e2c53d501b36b64437d9c6c70"
      sigMsg :=
        "0003020000000065cd1de3b33bb4ef3a52ad1fffb555c0d82828eb22737036ea\
        eb02a235d82b909c4c3f58a6964a4f5f8f0b642ded0a8a553be7622a719da71d\
        1f5befcefcdee8e0fde623ad0f61ad2bca5ba6a7693f50fce988e17c3780bf2b\
        1e720cfbb38fbdd52e2118959c7221ab5ce9e26c3cd67b22c24f8baa54bac281\
        d8e6b05e400e6c3a957e0000000000d0418f0e9a36245b9a50ec87f8bf5be5bc\
        ae434337b87139c3a5b1f56e33cba0"
      sigHash := "2514a6272f85cfa0f45eb907fcb0d121b808ed37c6ea160a5a9046ed5526d555"
      signature :=
        "ed7c1647cb97379e76892be0cacff57ec4a7102aa24296ca39af7541246d8ff1\
        4d38958d4cc1e2e478e4d4a764bbfd835b16d4e314b72937b29833060b87276c\
        03" },
    { index := 1
      internalPubkey := "187791b6f712a8ea41c8ecdd0ee77fab3e85263b37e1ec18a3651926b3a6cf27"
      merkleRoot := some "5b75adecf53548f3ec6ad7d78383bf84cc57b55a3127c72b9a2481752dd88b21"
      hashType := 131
      tweak := "cbd8679ba636c1110ea247542cfbd964131a6be84f873f7f3b62a777528ed001"
      sigMsg :=
        "0083020000000065cd1d00d7b7cab57b1393ace2d064f4d4a2cb8af6def61273\
        e127517d44759b6dafdd9900000000808f891b00000000225120147c9c57132f\
        6e7ecddba9800bb0c4449251c92a1e60371ee77557b6620f3ea3ffffffffffce\
        f8fb4ca7efc5433f591ecfc57391811ce1e186a3793024def5c884cba51d"
      sigHash := "325a644af47e8a5a2591cda0ab0723978537318f10e6a63d4eed783b96a71a4d"
      signature :=
        "052aedffc554b41f52b521071793a6b88d6dbca9dba94cf34c83696de0c1ec35\
        ca9c5ed4ab28059bd606a4f3a657eec0bb96661d42921b5f50a95ad33675b54f\
        83" },
    { index := 3
      internalPubkey := "93478e9488f956df2396be2ce6c5cced75f900dfa18e7dabd2428aae78451820"
      merkleRoot := some "c525714a7f49c28aedbbba78c005931a81c234b2f6c99a73e4d06082adc8bf2b"
      hashType := 1
      tweak := "6af9e28dbf9d6aaf027696e2598a5b3d056f5fd2355a7fd5a37a0e5008132d30"
      sigMsg :=
        "0001020000000065cd1de3b33bb4ef3a52ad1fffb555c0d82828eb22737036ea\
        eb02a235d82b909c4c3f58a6964a4f5f8f0b642ded0a8a553be7622a719da71d\
        1f5befcefcdee8e0fde623ad0f61ad2bca5ba6a7693f50fce988e17c3780bf2b\
        1e720cfbb38fbdd52e2118959c7221ab5ce9e26c3cd67b22c24f8baa54bac281\
        d8e6b05e400e6c3a957ea2e6dab7c1f0dcd297c8d61647fd17d821541ea69c3c\
        c37dcbad7f90d4eb4bc50003000000"
      sigHash := "bf013ea93474aa67815b1b6cc441d23b64fa310911d991e713cd34c7f5d46669"
      signature :=
        "ff45f742a876139946a149ab4d9185574b98dc919d2eb6754f8abaa59d18b025\
        637a3aa043b91817739554f4ed2026cf8022dbd83e351ce1fabc272841d2510a\
        01" },
    { index := 4
      internalPubkey := "e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e6f"
      merkleRoot := some "ccbd66c6f7e8fdab47b3a486f59d28262be857f30d4773f2d5ea47f7761ce0e2"
      hashType := 0
      tweak := "b57bfa183d28eeb6ad688ddaabb265b4a41fbf68e5fed2c72c74de70d5a786f4"
      sigMsg :=
        "0000020000000065cd1de3b33bb4ef3a52ad1fffb555c0d82828eb22737036ea\
        eb02a235d82b909c4c3f58a6964a4f5f8f0b642ded0a8a553be7622a719da71d\
        1f5befcefcdee8e0fde623ad0f61ad2bca5ba6a7693f50fce988e17c3780bf2b\
        1e720cfbb38fbdd52e2118959c7221ab5ce9e26c3cd67b22c24f8baa54bac281\
        d8e6b05e400e6c3a957ea2e6dab7c1f0dcd297c8d61647fd17d821541ea69c3c\
        c37dcbad7f90d4eb4bc50004000000"
      sigHash := "4f900a0bae3f1446fd48490c2958b5a023228f01661cda3496a11da502a7f7ef"
      signature :=
        "b4010dd48a617db09926f729e79c33ae0b4e94b79f04a1ae93ede6315eb3669d\
        e185a17d2b0ac9ee09fd4c64b678a0b61a0a86fa888a273c8511be83bfd6810f" },
    { index := 6
      internalPubkey := "55adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a0312d"
      merkleRoot := some "2f6b2c5397b6d68ca18e09a3f05161668ffe93a988582d55c6f07bd5b3329def"
      hashType := 2
      tweak := "6579138e7976dc13b6a92f7bfd5a2fc7684f5ea42419d43368301470f3b74ed9"
      sigMsg :=
        "0002020000000065cd1de3b33bb4ef3a52ad1fffb555c0d82828eb22737036ea\
        eb02a235d82b909c4c3f58a6964a4f5f8f0b642ded0a8a553be7622a719da71d\
        1f5befcefcdee8e0fde623ad0f61ad2bca5ba6a7693f50fce988e17c3780bf2b\
        1e720cfbb38fbdd52e2118959c7221ab5ce9e26c3cd67b22c24f8baa54bac281\
        d8e6b05e400e6c3a957e0006000000"
      sigHash := "15f25c298eb5cdc7eb1d638dd2d45c97c4c59dcaec6679cfc16ad84f30876b85"
      signature :=
        "a3785919a2ce3c4ce26f298c3d51619bc474ae24014bcdd31328cd8cfbab2eff\
        3395fa0a16fe5f486d12f22a9cedded5ae74feb4bbe5351346508c5405bcfee0\
        02" },
    { index := 7
      internalPubkey := "ee4fe085983462a184015d1f782d6a5f8b9c2b60130aff050ce221ecf3786592"
      merkleRoot := some "6c2dc106ab816b73f9d07e3cd1ef2c8c1256f519748e0813e4edd2405d277bef"
      hashType := 130
      tweak := "9e0517edc8259bb3359255400b23ca9507f2a91cd1e4250ba068b4eafceba4a9"
      sigMsg :=
        "0082020000000065cd1d00e9aa6b8e6c9de67619e6a3924ae25696bb7b694bb6\
        77a632a74ef7eadfd4eabf00000000804c8b2000000000225120712447206d7a\
        5238acc7ff53fbe94a3b64539ad291c7cdbc490b7577e4b17df5ffffffff"
      sigHash := "cd292de50313804dabe4685e83f923d2969577191a3e1d2882220dca88cbeb10"
      signature :=
        "ea0c6ba90763c2d3a296ad82ba45881abb4f426b3f87af162dd24d5109edc1cd\
        d11915095ba47c3a9963dc1e6c432939872bc49212fe34c632cd3ab9fed429c4\
        82" },
    { index := 8
      internalPubkey := "f9f400803e683727b14f463836e1e78e1c64417638aa066919291a225f0e8dd8"
      merkleRoot := some "ab179431c28d3b68fb798957faf5497d69c883c6fb1e1cd9f81483d87bac90cc"
      hashType := 129
      tweak := "639f0281b7ac49e742cd25b7f188657626da1ad169209078e2761cefd91fd65e"
      sigMsg :=
        "0081020000000065cd1da2e6dab7c1f0dcd297c8d61647fd17d821541ea69c3c\
        c37dcbad7f90d4eb4bc500a778eb6a263dc090464cd125c466b5a99667720b1c\
        110468831d058aa1b82af101000000002b0c230000000022512077e30a5522dd\
        9f894c3f8b8bd4c4b2cf82ca7da8a3ea6a239655c39c050ab220ffffffff"
      sigHash := "cccb739eca6c13a8a89e6e5cd317ffe55669bbda23f2fd37b0f18755e008edd2"
      signature :=
        "bbc9584a11074e83bc8c6759ec55401f0ae7b03ef290c3139814f545b58a9f81\
        27258000874f44bc46db7646322107d4d86aec8e73b8719a61fff761d75b5dd9\
        81" }]

/-- Every `keyPathSpending` vector of the BIP341 wallet vectors. -/
def keyPathVectors : List KeyPathVector :=
  [keyPathVector0]

-- END GENERATED

/-! ## Results -/

#guard scriptPubKeyVectors.length == 7
#guard scriptPubKeyVectors.all ScriptPubKeyVector.leafHashesMatch
#guard scriptPubKeyVectors.all ScriptPubKeyVector.rootMatches
#guard scriptPubKeyVectors.all ScriptPubKeyVector.tweakMatches
#guard scriptPubKeyVectors.all ScriptPubKeyVector.controlBlocksVerify
#guard (scriptPubKeyVectors.map fun v => v.controlBlocks.length).sum == 12

#guard keyPathVectors.length == 1
#guard keyPathVectors.all fun v => (txOfHex? v.rawUnsignedTx).isSome
#guard keyPathVectors.all KeyPathVector.precomputedMatch
#guard keyPathVectors.all fun v => v.inputs.all v.inputChecks
#guard (keyPathVectors.map fun v => v.inputs.length).sum == 7
#guard keyPathVectors.all KeyPathVector.undefinedCases

end Tests.Taproot
