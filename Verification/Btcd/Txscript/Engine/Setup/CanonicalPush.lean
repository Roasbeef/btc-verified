import Txscript.Engine.Setup.WitnessContracts
import TxscriptGooseProof
import Perennial.Golang.Theory

/-!
  # `canonicalDataPushScript`: the canonical push of a witness program

  `NewEngine` checks that the scriptSig of a nested witness program is
  exactly one canonical push of the redeem script, comparing it with
  `canonicalDataPushScript(redeem)` (`engine.go`). For data of 2 to 75 bytes
  the function builds the push directly: a one-byte slice literal holding the
  length (the opcode `OP_DATA_<length>`), then `append` of the data. Other
  lengths go through the script builder, whose bodies the snapshot does not
  translate; the triple covers the direct case, which holds every witness
  program (4 to 42 bytes).

  Checked claims:
  * `toBitVec_ofNat`: a byte built from a natural number is the word of it.
  * `wpCanonicalDataPushScript`: for data of 2 to 75 bytes,
    `canonicalDataPushScript(d)` returns a fresh slice holding
    `goCanonicalPush` of the data and the `nil` error.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Setup

/-- A byte built from a natural number is the 8-bit word of that number. -/
theorem toBitVec_ofNat [GooseExts] (n : Nat) : UInt8.toBitVec (UInt8.ofNat n) = W8 (n : Int) := by
  rw [W8, BitVec.ofInt_natCast]; rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- For data of 2 to 75 bytes, `canonicalDataPushScript(d)` returns a fresh
slice holding `goCanonicalPush` of the data (its length byte, then the data)
and the `nil` error, and gives the data slice back. -/
theorem wpCanonicalDataPushScript
    [FuncUnfold txscript.v2.canonicalDataPushScript [] txscript.v2.canonicalDataPushScript.impl]
    (s : GoSlice) (d : List w8) (dq : DFrac) (h2 : 2 ≤ d.length) (h75 : d.length ≤ 75) :
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.canonicalDataPushScript [])) (Val #s))
    {{ (r : GoSlice), RET (PairV #r #interface.nil);
        r ↦* ofU8 (goCanonicalPush (toU8 d)) ∗ s ↦*{dq} d }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have Hn : sint.Z s.len = d.length := by
    rw [Hlen.1, show sint.nat s.len = (sint.Z s.len).toNat from rfl]; omega
  wp_auto
  have c2 : sint.Z (W64 2) = 2 := rfl
  have c76 : sint.Z (W64 76) = 76 := rfl
  wp_if_destruct
  · exfalso
    simp only [Hn, c2] at Hif
    omega
  wp_if_destruct
  · exfalso
    simp only [Hn, c76] at Hif
    omega
  wp_apply wp_slice_literal [W8 (sint.Z s.len)]
  isplitr
  · ipureintro; rfl
  iintro %single ⟨Hsingle, Hcap⟩
  try wp_auto
  wp_apply wp_slice_append (V := w8) (t := go.byte) _ _ s d dq
    $$ [$Hsingle $Hcap $Hs] as %o ⟨Ho, -, Hs⟩
  try wp_auto
  iapply HΦ
  simp only [goCanonicalPush, TxscriptCrypto.ofU8, TxscriptCrypto.toU8, List.length_map,
    List.map_cons, List.map_map, toBitVec_ofNat, Hn]
  have hid : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := by funext x; rfl
  rw [hid, List.map_id]
  iframe

end

end Setup
end TxscriptEngine
end Perennial
