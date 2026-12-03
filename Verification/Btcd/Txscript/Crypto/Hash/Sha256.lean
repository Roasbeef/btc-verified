import Txscript.Crypto.Contracts
import Txscript.Sighash.Contracts
import Txscript.Crypto.Hash.Sha256Digest
import Txscript.Crypto.Hash.Sha256Equiv

/-!
  # `crypto/sha256` computes `BtcLean.Sha256.sha256`

  The SHA-256 leaf of the trusted set was `Sum256Contract` (Perennial models
  `crypto/sha256.Sum256` as an opaque primitive, `sha256Hash`) and, in the
  sighash contracts, the digest object behind `crypto/sha256.New`
  (`Sha256NewContract`, `DigestSumNilContract`). This module proves them
  from Go source:

  * Go's generic SHA-256 (`crypto/internal/fips140/sha256`, Go 1.26.11, and
    the bodies of `crypto/sha256.New` and `Sum256`), translated by Goose
    with the `purego` build tag (`Sha256Goose.lean`, `generate_sha256.py`);
  * `S256Go.wpBlockGeneric`, `wpBlock` (`Sha256Block.lean`), `wpReset`,
    `wpNew`, `wpWrite`, `wpCheckSum`, `wpSum`, `wpSumNil`, `wpSumInto`
    (`Sha256Digest.lean`) against the Go-shaped `S256.sha256`
    (`Sha256Pure.lean`);
  * `Sha256Bridge.sha256_bv` (`Sha256Equiv.lean`): `S256.sha256` is
    `BtcLean.Sha256.sha256` on every byte string.

  What is assumed instead, each a hypothesis of the theorems below:

  * `GenericSha256Executed`, **the generic implementation is the one
    executed**: the function `crypto/sha256.Sum256` the program calls is
    Go's `Sum256` body (as translated: the `boring.Enabled` branch not
    taken), not Perennial's trusted primitive; `crypto/sha256.New` is Go's
    `New` body; and `crypto/internal/fips140/sha256.block` is the body of
    `sha256block_noasm.go`, which calls `blockGeneric`. On amd64, arm64,
    386, loong64, ppc64, ppc64le, riscv64 and s390x a build without the
    `purego` tag links `sha256block_asm.go` and a per-architecture file
    instead, whose `block` may call assembly (on amd64 the SHA-NI or AVX2
    routine when the CPU has the feature, `blockGeneric` otherwise, in the
    Go 1.26.11 sources); this hypothesis says that is not the code that
    runs, or computes the same. It cannot be proved from the translation
    (finding 38).
  * `RecordApprovedSpec`, the FIPS 140 service indicator:
    `crypto/internal/fips140.RecordApproved()` returns and touches no
    memory the proof owns (it sets a per-goroutine flag through
    `go:linkname`ed runtime functions; Goose rejects the package).
  * `⊢ sha256K`: the package variable `_K` holds its initialiser's values,
    read-only. This is package state: it is assumed only as part of
    `ExecHyps.globals`, which `wpSpendPathInit` shows the translated
    initialisation establishes. `generate_sha256.py` copies `_K`'s initialiser into a translated store
    function, `TxscriptInit.wpSha256VarsInit` proves that it leaves `_K`
    holding `S256.goK`, and `TxscriptInit.wpSpendPathInit` establishes
    `sha256K` as part of `SpendPathGlobals`, from which `ExecHyps` takes it.
    `sha256K_eq_roundConstants` restates it with BtcLean's FIPS 180-4 round
    constants `Sha256.roundConstants` in place of `S256.goK`.
  * `Sha256Code`: Goose's translation of the rest is the code that runs
    (`FuncUnfold`/`MethodUnfold` and type facts, as for RIPEMD-160).

  `sha256Digest ii bs` is the concrete state of a digest `ii` returned by
  `crypto/sha256.New` that has absorbed `bs`; it instantiates the abstract
  `digest` of the sighash contracts.

  Checked claims:
  * `sha256K_eq_roundConstants`: `sha256K` says `_K` holds BtcLean's
    `Sha256.roundConstants`, read-only.
  * `wpHashNew`, `wpSum256`: `crypto/sha256.New` and `Sum256`.
  * `sum256Contract_of`: `TxscriptCrypto.Sum256Contract`.
  * `sha256NewContract_of`, `digestSumNilContract_of`:
    `TxscriptSighash.Sha256NewContract` and `DigestSumNilContract` for
    `sha256Digest`.
  * `digestWriteSpec`, `wpDigestReset`, `wpDigestSum`: the digest's `Write`,
    `Reset` and `Sum` through the `hash.Hash` value, for callers such as
    `chainhash.DoubleHashRaw`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptHash
namespace S256Go

open crypto.internal.fips140.sha256
open _root_.BtcLean
open TxscriptCrypto (toU8 ofU8)

/-- **The generic implementation is the one executed.** The program's `crypto/sha256.Sum256`
and `crypto/sha256.New` are Go's bodies of those functions, as Goose translates them, and
`crypto/internal/fips140/sha256.block` is the portable one (`sha256block_noasm.go`), which calls
`blockGeneric`. -/
structure GenericSha256Executed [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] : Prop where
  /-- `crypto/sha256.Sum256` is Go's body, not Perennial's trusted primitive. -/
  sum256_unfold : FuncUnfold crypto.sha256.Sum256 [] crypto.sha256.generic.Sum256.impl
  /-- `crypto/sha256.New` is Go's body. -/
  hashNew_unfold : FuncUnfold crypto.sha256.New [] crypto.sha256.generic.New.impl
  /-- `block` is the portable one, which calls `blockGeneric`: no assembly. -/
  block_unfold : FuncUnfold block [] block.impl

/-- **The code assumptions of the SHA-256 proofs**: Goose's translation of the rest of
`crypto/internal/fips140/sha256` and of `crypto/internal/fips140deps/byteorder` is the code that
runs. -/
structure Sha256Code [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] : Prop where
  /-- `fips140/sha256.New` unfolds to its body. -/
  new_unfold : FuncUnfold New [] New.impl
  /-- `blockGeneric` unfolds to its body. -/
  blockGeneric_unfold : FuncUnfold blockGeneric [] blockGeneric.impl
  /-- The `Digest` type's facts and method bodies. -/
  digest_type : Digest.TypeAssumptions
  /-- The `hash.Hash` interface type's facts. -/
  hash_type : hash.Hash.TypeAssumptions
  /-- `math/bits` (for `RotateLeft32`). -/
  bits : math.bits.Assumptions
  /-- `fips140deps/byteorder` (for `BEPutUint32`, `BEPutUint64`). -/
  byteorder : crypto.internal.fips140deps.byteorder.Assumptions

/-- Go's SHA-256 of Go bytes is BtcLean's. -/
theorem sha256_go (data : List w8) : S256.sha256 data = ofU8 (Sha256.sha256 (toU8 data)) := by
  rw [ofU8, Sha256Bridge.sha256_bv, ← ofU8, TxscriptCrypto.ofU8_toU8]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- `sha256K` says the package variable `_K` holds, read-only, the 64 FIPS 180-4 round constants
`BtcLean.Sha256.roundConstants` as Go words. -/
theorem sha256K_eq_roundConstants :
    sha256K (GF := GF) = iprop(globalAddr _K ↦□
      (array.mk 64 (Sha256.roundConstants.toList.map UInt32.toBitVec) : GoArray w32 64)) := by
  rw [Sha256Bridge.roundConstants_bv]; rfl

/-- `crypto/sha256.New()` returns a `hash.Hash` holding a fresh `*Digest` that has absorbed
nothing. -/
theorem wpHashNew (K : Sha256Code) (E : GenericSha256Executed) :
    {{ (True : IProp GF) }}
      (App (Val (@! crypto.sha256.New)) (Val #()))
    {{ (p : Loc), RET #(interface.mkOk (go.GoType.PointerType Digest.ty) #p);
        ∃ v : Digest, p ↦ v ∗ ⌜absorbed v []⌝ }} := by
  have := K.new_unfold; have := K.digest_type; have := K.hash_type; have := E.hashNew_unfold
  wp_start
  wp_auto
  wp_apply wpNew as %p ⟨%v, Hp, %Hv⟩
  iapply HΦ
  iexists v
  iframe
  ipureintro; exact Hv

/-- With `_K` initialised, `crypto/sha256.Sum256(data)` returns the Go-shaped SHA-256 of the
slice's bytes and gives the slice back. -/
theorem wpSum256 (K : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (s : GoSlice) (data : List w8) (dq : DFrac) :
    {{ (sha256K ∗ s ↦*{dq} data : IProp GF) }}
      (App (Val (@! crypto.sha256.Sum256)) (Val #s))
    {{ RET #(array.mk 32 (S256.sha256 data) : GoArray w8 32); s ↦*{dq} data }} := by
  have := K.new_unfold; have := K.blockGeneric_unfold; have := K.digest_type
  have := K.hash_type; have := K.bits; have := K.byteorder
  have := E.sum256_unfold; have := E.hashNew_unfold; have := E.block_unfold
  wp_start as ⟨#HK, Hs⟩
  wp_auto
  wp_apply (wpHashNew K E) as %p ⟨%v, Hp, %Hv⟩
  wp_apply (wpWrite p v [] s dq data Hv) $$ [Hp Hs] as ⟨%v2, Hp, %Hv2, Hs⟩
  · iframe; iexact HK
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) sum_ptr) (W64 0 - W64 0) (W64 32 - W64 0)
      = slice.mk sum_ptr (W64 0) (W64 32) by
    rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
  wp_apply (wpSumInto hR p v2 data sum_ptr (List.replicate 32 (W8 0)) Hv2 (by simp)) $$ [Hp sum]
    as %r ⟨Hp, sum⟩
  · iframe; iexact HK
  iapply HΦ $$ Hs

/-- **`crypto/sha256.Sum256` is SHA-256** (`Sum256Contract`), given that the generic
implementation is the one executed, the FIPS service indicator's specification, `_K`'s
initialisation and the code assumptions. -/
theorem sum256Contract_of (K : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (hK : ⊢ sha256K (GF := GF)) :
    TxscriptCrypto.Sum256Contract GF := by
  intro s data dq
  iintro %Φ Hs HΦ
  ihave #HK := hK
  rw [← sha256_go]
  iapply (wpSum256 K E hR s data dq) $$ [Hs] HΦ
  iframe; iexact HK

/-- **The state of a SHA-256 digest `ii` that has absorbed `bs`**: `ii` is a `*Digest` held as a
`hash.Hash`, pointing to a digest that has absorbed `bs`. -/
noncomputable abbrev sha256Digest (ii : GoInterfaceOk) (bs : List w8) : IProp GF :=
  iprop(∃ (p : Loc) (v : Digest),
    ⌜ii = interface.mk (go.GoType.PointerType Digest.ty) #p⌝ ∗ p ↦ v ∗ ⌜absorbed v bs⌝)

/-- A SHA-256 digest is a writer whose state is `sha256Digest ii`
(`TxscriptSighash.writeSpec`). -/
theorem digestWriteSpec (K : Sha256Code) (E : GenericSha256Executed)
    (hK : ⊢ sha256K (GF := GF)) (ii : GoInterfaceOk) :
    ⊢ TxscriptSighash.writeSpec GF ii (sha256Digest ii) := by
  have := K.blockGeneric_unfold; have := K.digest_type; have := K.bits
  have := E.block_unfold
  unfold TxscriptSighash.writeSpec
  ihave #HK := hK
  imodintro
  iintro %bs %d %sl %dq %Φ Hdig Hsl HΦ
  icases Hdig with ⟨%p, %v, %Hii, Hp, %Hv⟩
  subst Hii
  wp_apply (wpWrite p v bs sl dq d Hv) $$ [Hp Hsl] as ⟨%v2, Hp, %Hv2, Hsl⟩
  · iframe; iexact HK
  iapply HΦ $$ [Hp] Hsl
  iexists p, v2
  iframe
  ipureintro; exact ⟨rfl, Hv2⟩

/-- `crypto/sha256.New()` returns a digest that has absorbed nothing and is a writer
(`TxscriptSighash.Sha256NewContract` for `sha256Digest`). -/
theorem sha256NewContract_of (K : Sha256Code) (E : GenericSha256Executed)
    (hK : ⊢ sha256K (GF := GF)) :
    TxscriptSighash.Sha256NewContract GF (sha256Digest (GF := GF)) := by
  unfold TxscriptSighash.Sha256NewContract
  iintro %Φ _ HΦ
  wp_apply (wpHashNew K E) as %p ⟨%v, Hp, %Hv⟩
  ihave #Hw := digestWriteSpec K E hK (interface.mk (go.GoType.PointerType Digest.ty) #p)
  iapply HΦ
  iframe Hw
  iexists p, v
  iframe
  ipureintro; exact ⟨rfl, Hv⟩

/-- **`h.Sum(in)` of a SHA-256 digest is `append(in, SHA-256(bs)...)`**, through the `hash.Hash`
value: the digest is unchanged and the result is what `append` returns for `in` and a slice
holding the 32 digest bytes. -/
theorem wpDigestSum (K : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (hK : ⊢ sha256K (GF := GF))
    (ii : GoInterfaceOk) (bs : List w8) (inp : GoSlice) (Φ : val → IProp GF) :
    (sha256Digest ii bs ∗ (sha256Digest ii bs -∗ ∀ hs : GoSlice,
        hs ↦* ofU8 (Sha256.sha256 (toU8 bs)) -∗
        WP (App (App (Val #(functions go.append [go.byte.SliceType])) (Val #inp)) (Val #hs))
          {{ r, ∃ s : GoSlice, ⌜r = #s⌝ ∗ Φ #s }}) : IProp GF) ⊢
      WP (App (Val #(methods ii.ty go!"Sum" ii.v)) (Val #inp)) {{ Φ }} := by
  have := K.blockGeneric_unfold; have := K.digest_type; have := K.bits; have := K.byteorder
  have := E.block_unfold
  iintro ⟨Hdig, HΦ⟩
  icases Hdig with ⟨%p, %v, %Hii, Hp, %Hv⟩
  subst Hii
  ihave #HK := hK
  iapply wpSum hR p v bs inp Φ Hv
  iframe Hp
  isplitl []
  · iexact HK
  iintro Hp %hs Hhs
  rw [sha256_go] at *
  iapply HΦ $$ [Hp] Hhs
  iexists p, v
  iframe
  ipureintro; exact ⟨rfl, Hv⟩

/-- `h.Sum(nil)` of a SHA-256 digest returns a fresh slice holding `SHA-256(bs)` and leaves the
digest unchanged (`TxscriptSighash.DigestSumNilContract` for `sha256Digest`). -/
theorem digestSumNilContract_of (K : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (hK : ⊢ sha256K (GF := GF)) :
    TxscriptSighash.DigestSumNilContract GF (sha256Digest (GF := GF)) := by
  intro ii bs
  iintro %Φ Hdig HΦ
  iapply wpDigestSum K E hR hK ii bs slice.nil Φ
  iframe Hdig
  iintro Hdig %hs Hhs
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := w8) (GF := GF)
  wp_apply wp_slice_append (V := w8) (t := go.byte) slice.nil [] hs _ (DFrac.own 1)
    $$ [Hnil Hcap Hhs] as %r ⟨Hr, -, -⟩
  · iframe Hhs
    isplitl []
    · iexact Hnil
    · iexact Hcap
  iexists r
  isplitr
  · ipureintro; rfl
  iapply HΦ
  iframe

/-- `h.Reset()` of a SHA-256 digest leaves a digest that has absorbed nothing. -/
theorem wpDigestReset (K : Sha256Code) (ii : GoInterfaceOk) (bs : List w8) :
    {{ (sha256Digest ii bs : IProp GF) }}
      (App (Val #(methods ii.ty go!"Reset" ii.v)) (Val #()))
    {{ RET #(); sha256Digest ii [] }} := by
  have := K.digest_type
  iintro %Φ Hdig HΦ
  icases Hdig with ⟨%p, %v, %Hii, Hp, %Hv⟩
  subst Hii
  wp_apply (wpReset p v Hv.2.2) $$ [Hp] as ⟨%v2, Hp, %Hv2⟩
  · iexact Hp
  iapply HΦ
  iexists p, v2
  iframe
  ipureintro; exact ⟨rfl, Hv2⟩

end

end S256Go
end TxscriptHash
end Perennial
