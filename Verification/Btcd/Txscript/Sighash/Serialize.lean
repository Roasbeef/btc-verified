import Txscript.Sighash.Writer

/-!
  # The wire serialization helpers append exactly the codec's bytes

  `sighash.go` and `hashcache.go` serialize through four `wire/v2` helpers.
  Each borrows an 8-byte scratch buffer from the package's free list, calls
  its `…Buf` worker, and returns the buffer in a `defer`. The workers and the
  free list are contracts (`Contracts.lean`, group 3); the wrappers are proved
  here from their translated bodies, the `defer` included. Each triple holds
  for any writer (`writeSpec`), so for the `bytes.Buffer` and the SHA-256
  digests the sighash code passes.

  Checked claims:
  * `wpWriteTxOut`: `WriteTxOut(w, pver, version, to)` appends
    `Codec.encode out` for the output `to` represents and returns `nil`.
  * `wpWriteOutPoint`: `WriteOutPoint(w, pver, version, op)` appends
    `Codec.encode lop` for the outpoint `op` points to.
  * `wpWriteVarBytes`: `WriteVarBytes(w, pver, bytes)` appends the
    CompactSize length and the bytes (`Sighash.serializeScriptCode`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash

open TxscriptCrypto _root_.BtcVerified _root_.BtcVerified.Serialize

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]

/-- `WriteTxOut(w, pver, version, to)` appends the wire encoding of the output
`to` represents to the writer and returns `nil`. -/
theorem wpWriteTxOut [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
    (K : SighashContracts GF) (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (pver ver : w32) (pto : Loc) (out : _root_.BtcVerified.TxOut) (q : DFrac) :
    {{ writeSpec GF ii S ∗ S bs ∗ txOutAt (GF := GF) q pto out }}
      (App (App (App (App (Val #(functions wire.v2.WriteTxOut []))
        (Val #(interface.ok ii))) (Val #pver)) (Val #ver)) (Val #pto))
    {{ RET #interface.nil; S (bs ++ ofU8 (Codec.encode out)) ∗ txOutAt q pto out }} := by
  wp_start as ⟨#Hw, HS, Hout⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  have hBorrow := K.borrow
  unfold BorrowContract at hBorrow
  wp_apply hBorrow as %buf %scratch ⟨Hbuf, %Hlen⟩
  wp_apply (K.writeTxOutBuf ii S bs pver ver pto out q buf scratch Hlen)
    $$ [Hw HS Hout Hbuf] as ⟨HS, Hout, %scratch', Hbuf, %Hlen'⟩
  · iframe; iexact Hw
  have hRet := K.ret buf scratch'
  wp_apply hRet $$ [Hbuf]
  · iexact Hbuf
  iapply HΦ
  iframe

/-- `WriteOutPoint(w, pver, version, op)` appends the wire encoding of the
outpoint `op` points to (related to `lop`) and returns `nil`. -/
theorem wpWriteOutPoint [FuncUnfold wire.v2.WriteOutPoint [] wire.v2.WriteOutPoint.impl]
    (K : SighashContracts GF) (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (pver ver : w32) (op : Loc) (v : wire.v2.OutPoint) (lop : _root_.BtcVerified.OutPoint)
    (q : DFrac) (hrel : OutPointRel v lop) :
    {{ writeSpec GF ii S ∗ S bs ∗ op ↦{q} v }}
      (App (App (App (App (Val #(functions wire.v2.WriteOutPoint []))
        (Val #(interface.ok ii))) (Val #pver)) (Val #ver)) (Val #op))
    {{ RET #interface.nil; S (bs ++ ofU8 (Codec.encode lop)) ∗ op ↦{q} v }} := by
  wp_start as ⟨#Hw, HS, Hop⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  have hBorrow := K.borrow
  unfold BorrowContract at hBorrow
  wp_apply hBorrow as %buf %scratch ⟨Hbuf, %Hlen⟩
  wp_apply (K.writeOutPointBuf ii S bs pver ver op v lop q buf scratch Hlen hrel)
    $$ [Hw HS Hop Hbuf] as ⟨HS, Hop, %scratch', Hbuf, %Hlen'⟩
  · iframe; iexact Hw
  have hRet := K.ret buf scratch'
  wp_apply hRet $$ [Hbuf]
  · iexact Hbuf
  iapply HΦ
  iframe

/-- `WriteVarBytes(w, pver, bytes)` appends the CompactSize length of the
slice's bytes `d` and the bytes, and returns `nil`. -/
theorem wpWriteVarBytes [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
    (K : SighashContracts GF) (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (pver : w32) (sl : GoSlice) (d : List w8) (dq : DFrac) :
    {{ writeSpec GF ii S ∗ S bs ∗ sl ↦*{dq} d }}
      (App (App (App (Val #(functions wire.v2.WriteVarBytes []))
        (Val #(interface.ok ii))) (Val #pver)) (Val #sl))
    {{ RET #interface.nil;
        S (bs ++ ofU8 (_root_.BtcVerified.Script.Sighash.serializeScriptCode (toU8 d))) ∗
        sl ↦*{dq} d }} := by
  wp_start as ⟨#Hw, HS, Hsl⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  have hBorrow := K.borrow
  unfold BorrowContract at hBorrow
  wp_apply hBorrow as %buf %scratch ⟨Hbuf, %Hlen⟩
  wp_apply (K.writeVarBytesBuf ii S bs pver sl d dq buf scratch Hlen)
    $$ [Hw HS Hsl Hbuf] as ⟨HS, Hsl, %scratch', Hbuf, %Hlen'⟩
  · iframe; iexact Hw
  have hRet := K.ret buf scratch'
  wp_apply hRet $$ [Hbuf]
  · iexact Hbuf
  iapply HΦ
  iframe

end
end TxscriptSighash
end Perennial
