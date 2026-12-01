import Txscript.Crypto.Contracts
import Txscript.Crypto.Hash.Ripemd160Digest

/-!
  # `scriptcrypto.Ripemd160` computes `BtcLean.Ripemd160.ripemd160`

  `Ripemd160Contract` (`Contracts.lean`) was a trusted contract. The snapshot
  now translates `golang.org/x/crypto/ripemd160` (v0.57.0, the version
  `txscript/go.mod` requires; `TxscriptGoose/Ripemd160.lean`), so the
  wrapper's body (`ripemd160.New()`, `h.Write(data)`, `h.Sum(out[:0])`, return
  `out`) is kept and proved here:

  * `RipeGo.wpBlock` (`Ripemd160Block.lean`): `_Block` compresses the full
    64-byte blocks of its input (`Ripe.compressAll`), all 80 steps of both
    lines;
  * `RipeGo.wpReset`, `wpNew`, `wpWrite`, `wpSum` (`Ripemd160Digest.lean`):
    the digest absorbs what is written, and `Sum` pads (`0x80`, zeros, the
    64-bit little-endian bit length) and stores the little-endian state
    words in the caller's array through `append` within its capacity;
  * `TxscriptHash.Ripe.ripemd160_bv` (`Ripemd160Pure.lean`): the Go-shaped pure function is
    `BtcLean.Ripemd160.ripemd160`, on every byte string.

  The call `h.Write`, `h.Sum` goes through the `hash.Hash` interface value
  `New` returns, resolved to `*digest`'s methods.

  Remaining assumptions, fields of `ScriptCryptoContracts`: the package
  tables hold their initialisers' values (`ripemd160Tables`, proved for
  the top-level theorems from the generated package initialisation,
  `TxscriptInit.SpendPathGlobals.ripemd`, through `ExecHyps.crypto`), and
  the code assumptions (`ripemd160Code`).

  Which implementation. `x/crypto/ripemd160` has one, portable Go
  implementation on every architecture (no assembly), so the theorem covers
  the code a build links, as Goose translates it.

  Checked claims:
  * `ripemd160Contract_of`, `ScriptCryptoContracts.ripemd160`:
    `Ripemd160Contract` holds.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptCrypto

open _root_.BtcLean
open TxscriptHash.RipeGo

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- With the package tables initialised and Goose's translations in place, the translated
`scriptcrypto.Ripemd160(data)` returns `BtcLean.Ripemd160.ripemd160` of the slice's bytes and
gives the slice back (`Ripemd160Contract`). -/
theorem ripemd160Contract_of (K : Ripemd160Code) (hT : ⊢ ripemdTables (GF := GF)) :
    Ripemd160Contract GF := by
  have := K.new_unfold; have := K.block_unfold; have := K.wrapper_unfold
  have := K.digest_type; have := K.hash_type; have := K.bits
  intro s data dq
  wp_start as Hs
  ihave #Ht := hT
  wp_auto
  wp_apply wpNew as %p ⟨%v, Hp, %Hv⟩
  wp_apply (wpWrite p v [] s dq data Hv) $$ [Hp Hs] as ⟨%v2, Hp, %Hv2, Hs⟩
  · iframe; iexact Ht
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) out_ptr) (W64 0 - W64 0) (W64 20 - W64 0)
      = slice.mk out_ptr (W64 0) (W64 20) by
    rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
  wp_apply (wpSum p v2 data out_ptr (List.replicate 20 (W8 0)) Hv2 (by simp)) $$ [Hp out]
    as %r ⟨Hp, out⟩
  · iframe; iexact Ht
  have hEq : TxscriptHash.Ripe.ripemd160 data = ofU8 (Ripemd160.ripemd160 (toU8 data)) := by
    rw [ofU8, TxscriptHash.Ripe.ripemd160_bv, ← ofU8, ofU8_toU8]
  rw [hEq]
  iapply HΦ $$ Hs

/-- `scriptcrypto.Ripemd160` computes RIPEMD-160, from the structure's `ripemd160Code` and
`ripemd160Tables` fields. -/
theorem ScriptCryptoContracts.ripemd160 (C : ScriptCryptoContracts GF) : Ripemd160Contract GF :=
  ripemd160Contract_of C.ripemd160Code C.ripemd160Tables

end
end TxscriptCrypto
end Perennial
