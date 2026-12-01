import Txscript.Crypto.Contracts
import Txscript.Crypto.Hash.Sha1Digest
import Txscript.Crypto.Hash.Sha1Equiv

/-!
  # `crypto/sha1.Sum` computes `BtcLean.Sha1.sha1`

  `Sha1SumContract` (`Contracts.lean`) was a trusted contract. It is proved
  here from Go source, so `ScriptCryptoContracts` no longer carries it:

  * Perennial's proof of `crypto/sha1.Sum` against its pure
    `crypto.sha1.sha1`, copied in `Sha1Block.lean` and `Sha1Digest.lean`
    (with `RotateLeft32`, `BEPutUint32`, `BEPutUint64` and `Unreachable`
    proved in `GoStd.lean`), over Perennial's Goose translation of
    `crypto/sha1` (`Perennial.Code.crypto.sha1`);
  * `Sha1Bridge.sha1_bv`: that pure function equals `BtcLean.Sha1.sha1` on
    every byte string.

  What remains assumed is `Fips140OnlyOffContract` (the run is not in FIPS
  140-only mode, in which `Sum` panics) and the code assumptions
  `crypto.sha1.Assumptions` (Goose's translation is what runs), both fields
  of `ScriptCryptoContracts`.

  Which implementation. The translation is of the standard library built
  with the `purego` tag, so `block` is the portable `blockGeneric`
  (`sha1block.go`) and the theorem is about that Go code. A Go binary built
  without `purego` on amd64, arm64 and some other architectures links an
  assembly block function instead (`sha1block_amd64.go` and siblings); this
  theorem does not cover it.

  Checked claims:
  * `enforcedSpec_of`: `Fips140OnlyOffContract` gives the shape of
    `Enforced`'s specification the copied proofs use.
  * `sha1SumContract_of`, `ScriptCryptoContracts.sha1Sum`:
    `Sha1SumContract` holds.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptCrypto

open _root_.BtcLean

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- If `Enforced()` returns `false`, it returns a Boolean equal to `false`
(`TxscriptHash.EnforcedSpec`). -/
theorem enforcedSpec_of (E : Fips140OnlyOffContract GF) :
    TxscriptHash.EnforcedSpec (GF := GF) (hG := hG) := by
  unfold Fips140OnlyOffContract at E
  iintro %Φ _ HΦ
  wp_apply E
  iapply HΦ
  ipureintro
  rfl

/-- With Goose's translation of `crypto/sha1` (`crypto.sha1.Assumptions`)
and `Enforced()` returning `false`, `crypto/sha1.Sum(data)` returns
`BtcLean.Sha1.sha1` of the slice's bytes and gives the slice back
(`Sha1SumContract`). -/
theorem sha1SumContract_of (hA : crypto.sha1.Assumptions) (E : Fips140OnlyOffContract GF) :
    Sha1SumContract GF := by
  intro s data dq
  have hE := enforcedSpec_of (hG := hG) E
  have hWrite := crypto.sha1.digest.Write.wp_proof hE TxscriptHash.wpUnreachable
    (crypto.sha1.block.wp_proof (crypto.sha1.blockGeneric.wp_proof TxscriptHash.wpRotateLeft32))
  have hSum := crypto.sha1.Sum.wp_proof hE crypto.sha1.digest.Reset.wp_proof hWrite
    (crypto.sha1.digest.checkSum.wp_proof hE hWrite TxscriptHash.wpBEPutUint32
      TxscriptHash.wpBEPutUint64) s dq data
  have hEq : crypto.sha1.sha1 data = ofU8 (Sha1.sha1 (toU8 data)) := by
    rw [ofU8, TxscriptHash.Sha1Bridge.sha1_bv, ← ofU8, ofU8_toU8]
  rw [← hEq]
  exact hSum

/-- `crypto/sha1.Sum` computes SHA-1, from the structure's
`fips140OnlyOff` and `sha1Code` fields. -/
theorem ScriptCryptoContracts.sha1Sum (C : ScriptCryptoContracts GF) : Sha1SumContract GF :=
  sha1SumContract_of C.sha1Code C.fips140OnlyOff

end
end TxscriptCrypto
end Perennial
