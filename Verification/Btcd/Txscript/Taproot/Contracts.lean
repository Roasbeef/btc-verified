import Txscript.Sighash.Serialize
import Txscript.Crypto.Hashes
import BtcLean.Script.Taproot.ScriptPath

/-!
  # What the Taproot commitment triples assume

  The fork's `taproot_verify.go` (commit `b2f0ec5`) computes the BIP341
  script-path commitment from raw bytes. Its bodies are in the snapshot; what
  they reach and the snapshot leaves undetermined is stated here, as fields
  of one hypothesis structure `TaprootVerifyContracts`, taken by every
  theorem of this directory as one parameter. Nothing here is an `axiom`.

  * **`bytes.Compare`.** Perennial proves `bytes.Compare.spec`
    (`Perennial/Proof/bytes/Compare.lean`) from its model of the function,
    but the module is not built in the shared package directory, so its
    statement is restated (`BytesCompareContract`), without the package
    initialization premise, as `BytesEqualContract` restates `bytes.Equal`.
    `compareResult` is Perennial's `bytes.compareResult`, copied verbatim.
  * **The control-block constants.** `ControlBlockBaseSize`,
    `ControlBlockNodeSize` and `ControlBlockMaxSize` are declared in
    `taproot.go`; the structure states the untyped integer constants `33`,
    `32` and `4129` they denote (`33 + 32 * 128`). The snapshot translates
    them from fork commit `9c0c0db` on, and `ContractsProved.lean` proves
    the three fields.
  * **`TapscriptLeafVersion`.** The named type (`uint8` underneath) is also
    declared in `taproot.go`, and the translated bodies pass its values where
    a `byte` is expected and back without a conversion. The structure states
    that its values are bytes: an encoding `leafByte` with an inverse
    `leafOfByte`, under which a leaf version and its byte are the same Go
    value. The snapshot translates the type as `w8`, and
    `ContractsProved.lean` proves the fields with the identity encoding.
  * **The two tweak errors.** `scriptcrypto.ErrTapTweakOutOfRange` and
    `ErrTapTweakInfinity` are `errors.New` values: interface values of one
    pointer type, holding two different pointers. The engine compares the
    error `TaprootOutputKey` returns against both with `==`, which steps
    only on comparable dynamic types; the structure states the two values'
    shape (`TweakErrorShape`).

  The contracts of `ScriptCryptoContracts` (the trusted `TaggedHash`; and
  `SchnorrPubKeyParse` and `TaprootOutputKey`, theorems proved from its
  `secpEcdsa`, `secpSchnorr` and `secpTaproot` fields in `Crypto/Secp/`) and
  of `SighashContracts` (the `bytes.Buffer` methods and
  `wire.WriteVarBytesBuf`) are used as they are.

  Checked claims:
  * `TaprootVerifyContracts.leafByte_eq`: the encoding `leafByte` of any
    instance of the structure is the identity on bytes.
  * `tapLeafHash_eq_taggedHashBytes`, `tapBranchHash_eq_taggedHashBytes`:
    the Lean leaf and ordered-pair branch hashes are the byte-tag tagged
    hashes under the UTF-8 bytes of `"TapLeaf"` and `"TapBranch"`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptTaproot

open TxscriptCrypto _root_.BtcLean _root_.BtcLean.Secp256k1
open _root_.BtcLean.Btcd.ScriptCrypto

/-- The UTF-8 bytes of the tag `"TapLeaf"` (`chainhash.TagTapLeaf`). -/
def tapLeafTag : List UInt8 := "TapLeaf".toUTF8.toList

/-- The UTF-8 bytes of the tag `"TapBranch"` (`chainhash.TagTapBranch`). -/
def tapBranchTag : List UInt8 := "TapBranch".toUTF8.toList

/-- The Lean `TapLeaf` hash of a script under a leaf version is the byte-tag
tagged hash under `tapLeafTag` of the version byte followed by the
CompactSize-prefixed script. -/
theorem tapLeafHash_eq_taggedHashBytes (leafVersion : UInt8) (script : List UInt8) :
    Script.Taproot.tapLeafHash leafVersion script =
      taggedHashBytes tapLeafTag
        (leafVersion :: Script.Sighash.serializeScriptCode script) := rfl

/-- The `TapBranch` tagged hash of the concatenation of two byte strings is
the byte-tag tagged hash under `tapBranchTag` of that concatenation. -/
theorem tapBranchHash_eq_taggedHashBytes (a b : List UInt8) :
    taggedHash "TapBranch" (a ++ b) = taggedHashBytes tapBranchTag (a ++ b) := rfl

/-- What `bytes.Compare(a, b)` returns: `-1`, `0` or `+1` as `a` is
lexicographically less than, equal to or greater than `b` (Go's `<` on
strings, `GoStringLt`); Perennial's `bytes.compareResult`. -/
def compareResult (a b : List w8) : w64 :=
  if go.GoStringLt a b then W64 (-1) else if a = b then W64 0 else W64 1

section contracts
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- `bytes.Compare(a, b)` returns `compareResult` of the two slices' bytes and
gives both slices back (Perennial's `bytes.Compare.spec`, without its
package-initialization premise). -/
def BytesCompareContract : Prop :=
  ∀ (sa sb : GoSlice) (da db : DFrac) (a b : List w8),
    {{ (sa ↦*{da} a ∗ sb ↦*{db} b : IProp GF) }}
      (App (App (Val #(functions bytes.Compare [])) (Val #sa)) (Val #sb))
    {{ RET #(compareResult a b); sa ↦*{da} a ∗ sb ↦*{db} b }}

end contracts

/-- The shape of the two package errors of `scriptcrypto`: both are interface
values of one pointer type `*T`, holding two different pointers. -/
def TweakErrorShape [GooseExts] [GoGlobalContext] (tweakError infinityError : GoInterface) :
    Prop :=
  ∃ (T : go.GoType) (l₁ l₂ : Loc), l₁ ≠ l₂ ∧
    tweakError = interface.mkOk (go.GoType.PointerType T) #l₁ ∧
    infinityError = interface.mkOk (go.GoType.PointerType T) #l₂

/-- The hypotheses of the Taproot commitment triples: `bytes.Compare`'s
contract, the values of the three control-block constants, the byte encoding
of `TapscriptLeafVersion`, and the shape of the two tweak errors. -/
structure TaprootVerifyContracts [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics] where
  /-- `bytes.Compare`. -/
  bytesCompare : BytesCompareContract GF
  /-- `ControlBlockBaseSize` is the untyped constant `33`. -/
  baseSize : txscript.v2.ControlBlockBaseSize = #(33 : Int)
  /-- `ControlBlockNodeSize` is the untyped constant `32`. -/
  nodeSize : txscript.v2.ControlBlockNodeSize = #(32 : Int)
  /-- `ControlBlockMaxSize` is the untyped constant `4129`. -/
  maxSize : txscript.v2.ControlBlockMaxSize = #(4129 : Int)
  /-- The byte a leaf version is. -/
  leafByte : txscript.v2.TapscriptLeafVersion → w8
  /-- The leaf version a byte is. -/
  leafOfByte : w8 → txscript.v2.TapscriptLeafVersion
  /-- A byte's leaf version is that byte. -/
  leafByte_leafOfByte : ∀ b, leafByte (leafOfByte b) = b
  /-- A leaf version is the same Go value as its byte. -/
  val_leaf : ∀ v : txscript.v2.TapscriptLeafVersion, (#v : val) = #(leafByte v)
  /-- The two tweak errors of `scriptcrypto`, as their package variables hold
  them. -/
  tweakError : GoInterface
  /-- See `tweakError`. -/
  infinityError : GoInterface
  /-- They are two different pointers of one type. -/
  tweakErrorShape : TweakErrorShape tweakError infinityError

namespace TaprootVerifyContracts
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]

/-- The byte of a leaf version is the leaf version itself: a leaf version is a
byte (`w8`), and `val_leaf` makes the two the same Go value. -/
theorem leafByte_eq (T : TaprootVerifyContracts GF) (v : txscript.v2.TapscriptLeafVersion) :
    T.leafByte v = v :=
  (intoVal_eq_iff.mp (T.val_leaf v)).symm

/-- A byte is the same Go value as its leaf version. -/
theorem val_leafOfByte (T : TaprootVerifyContracts GF) (b : w8) :
    (#(T.leafOfByte b) : val) = #b := by
  rw [T.val_leaf, T.leafByte_leafOfByte]

end TaprootVerifyContracts

end TxscriptTaproot
end Perennial
