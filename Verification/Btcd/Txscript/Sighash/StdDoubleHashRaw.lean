import Txscript.Sighash.Contracts

/-!
  # `chainhash.DoubleHashRaw` from its translated body

  Since fork commit `28648f33` the fork's `chainhash` (which txscript's and
  the root module's `go.mod` now use in place of `chainhash/v2 v2.0.0`)
  computes the second hash of `DoubleHashRaw` with `Sum256`:

  ```go
  h := sha256.New()
  _ = serialize(h)
  first := h.Sum(nil)
  return Hash(sha256.Sum256(first))
  ```

  The earlier body reset the digest, wrote the first digest into it and
  converted the result slice to a `*Hash`, a conversion for which Perennial
  at the pin has no rule. The new body returns the same value. Its proof
  needs the SHA-256 digest object's `New` and `Sum(nil)`
  (`Sha256NewContract`, `DigestSumNilContract`, the residual fields the
  other sighash proofs already use) and `Sum256` (`Sum256Contract`, from the
  cryptographic contracts).

  Checked claims:
  * `doubleHashRawContract_of`: `DoubleHashRawContract` from the two digest
    contracts and `Sum256Contract`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash

open TxscriptCrypto _root_.BtcLean

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [chainhash.v2.Hash.TypeAssumptions] [hash.Hash.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [FuncUnfold chainhash.v2.DoubleHashRaw [] chainhash.v2.DoubleHashRaw.impl]

/-- **`DoubleHashRaw` from the digest object and `Sum256`.** Given that
`sha256.New` returns a digest that absorbs what is written to it, that its
`Sum(nil)` returns SHA-256 of what it absorbed, and that `Sum256` is SHA-256,
`chainhash.DoubleHashRaw(serialize)` calls `serialize` once on a fresh writer
and returns `SHA-256(SHA-256(bs))` of the bytes `bs` it wrote
(`DoubleHashRawContract`). -/
theorem doubleHashRawContract_of {digest : GoInterfaceOk → List w8 → IProp GF}
    (hNew : Sha256NewContract GF digest) (hSum : DigestSumNilContract GF digest)
    (hS256 : Sum256Contract GF) : DoubleHashRawContract GF := by
  intro serialize P Q
  unfold Sha256NewContract at hNew
  have hp : (#serialize : val).isPanic = false := by
    rw [go.intoVal_unfold GoFunc]; rfl
  wp_start as ⟨HP, Hser⟩
  wp_auto
  wp_apply hNew as %ii ⟨Hd, #Hw⟩
  wp_bind
  ispecialize Hser $$ %ii %(digest ii) Hw Hd HP
  ihave H := wp_wand $$ Hser
  iapply H
  iintro %v ⟨%bs, %err, %hv, Hd, HQ⟩
  subst hv
  wp_auto
  wp_apply (hSum ii bs) $$ [Hd] as %r ⟨Hr, -⟩
  · iframe
  wp_apply (hS256 r _ (DFrac.own 1)) $$ [Hr] as -
  · iexact Hr
  rw [toU8_ofU8, show Sha256.sha256 (Sha256.sha256 (toU8 bs)) = Sha256.sha256d (toU8 bs)
    from rfl]
  iapply HΦ $$ HQ

end
end TxscriptSighash
end Perennial
