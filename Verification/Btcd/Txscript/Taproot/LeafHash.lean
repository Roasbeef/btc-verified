import Txscript.Taproot.Contracts

/-!
  # `tapLeafHash` computes the BIP341 leaf hash

  `tapLeafHash(leafVersion, script)` writes the leaf version byte into a
  fresh `bytes.Buffer`, then `wire.WriteVarBytes(&buf, 0, script)` (the
  CompactSize length and the script), and returns
  `scriptcrypto.TaggedHash(chainhash.TagTapLeaf, buf.Bytes())`.

  Snapshot bodies unfolded: `tapLeafHash`; through their triples
  `wire.WriteVarBytes` (`wpWriteVarBytes`) and `scriptcrypto.TaggedHash`
  (`wpTaggedHash`).

  Checked claims:
  * `wpTapLeafHash`: with the package variable `chainhash.TagTapLeaf`
    holding the bytes of `"TapLeaf"`, the result is the Lean
    `Taproot.tapLeafHash` of the leaf version's byte and the script.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptTaproot

open TxscriptCrypto TxscriptSighash _root_.BtcVerified _root_.BtcVerified.Secp256k1
open _root_.BtcVerified.Btcd.ScriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [TypedPointsto (GF := GF) txscript.v2.TapscriptLeafVersion]
variable [IntoValTypedUnderlying (GF := GF) txscript.v2.TapscriptLeafVersion
  txscript.v2.TapscriptLeafVersion.underlying]

/-- Given read access to a script slice and the initialized package variable
`chainhash.TagTapLeaf` holding the bytes of `"TapLeaf"`, the translated
`tapLeafHash` returns BIP341's `tapLeafHash` of the leaf version's byte and
the script's bytes as a `chainhash.Hash` value, and gives the slice back. -/
theorem wpTapLeafHash
    [FuncUnfold txscript.v2.tapLeafHash [] txscript.v2.tapLeafHash.impl]
    [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
    [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (T : TaprootVerifyContracts GF)
    (lv : txscript.v2.TapscriptLeafVersion) (s stag : GoSlice) (script : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} script ∗ globalAddr chainhash.v2.TagTapLeaf ↦□ stag ∗
        stag ↦*□ ofU8 tapLeafTag : IProp GF) }}
      (App (App (Val #(functions txscript.v2.tapLeafHash [])) (Val #lv)) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (Script.Taproot.tapLeafHash (UInt8.ofBitVec (T.leafByte lv))
          (toU8 script))) : chainhash.v2.Hash);
        s ↦*{dq} script }} := by
  wp_start as ⟨Hs, #Hglobal, #Htag⟩
  wp_auto
  ihave Hbuf := ownBuffer_new leafEncoding_ptr $$ leafEncoding
  rw [T.val_leaf lv]
  wp_apply (K.bufferWriteByte leafEncoding_ptr [] (T.leafByte lv)) $$ [Hbuf] as Hbuf
  · iexact Hbuf
  ihave #Hw := buffer_writeSpec K.bufferWrite leafEncoding_ptr
  wp_apply (wpWriteVarBytes K _ (ownBuffer GF leafEncoding_ptr) _ (W32 0) s script dq)
    $$ [Hw Hbuf Hs] as ⟨Hbuf, Hs⟩
  · iframe; iexact Hw
  wp_apply (K.bufferBytes leafEncoding_ptr _) $$ [Hbuf] as %sb ⟨Hsb, -⟩
  · iexact Hbuf
  wp_apply (wpTaggedHash C stag sb _ _ DFrac.discard (DFrac.own 1)) $$ [Htag Hsb] as ⟨-, -⟩
  · iframe; iexact Htag
  rw [List.nil_append, toU8_append, toU8_ofU8, toU8_ofU8, tapLeafHash_eq_taggedHashBytes]
  simp only [toU8, List.map_cons, List.map_nil, List.singleton_append]
  iapply HΦ $$ Hs

end
end TxscriptTaproot
end Perennial
