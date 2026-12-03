import Txscript.Engine.Setup.WitnessProgramSpec
import Txscript.Init.SigDepsResidual
import Txscript.Init.SpendPathState
import Txscript.Init.OpcodeInit
import Perennial.Proof.errors.Base
import Txscript.Crypto.Hash.Ripemd160Base
import Txscript.Init.HashInit

/-!
  # The spend path's package initialisation

  Each package's Goose `initialize'` allocates the package's variables,
  runs the initialisers of the packages it imports, and stores the
  variables' initial values. The snapshot drops those functions (their
  imports have no Lean model here), so `generate_txscript.py` keeps the
  parts the spend path needs: per package, `spendPathAlloc`, the allocation
  steps of the variables it reads, copied from Goose's `initialize'`
  (`TxscriptGoose/Alloc.lean`); and `spendPathVarsInit` (txscript,
  scriptcrypto, ripemd160, chainhash) and `spendPathSuccessInit`
  (txscript), Go functions the generator writes into its translated copies
  of the module and of `golang.org/x/crypto` with the variables'
  initialiser expressions copied verbatim; and
  `spendPathOpcodeInit`, the opcode table's literal stored entry by entry
  with `opcodeArrayRef = &opcodeArray` (`OpcodeInit.lean`).
  `generate_sha256.py` does the same for Go's
  `crypto/internal/fips140/sha256`: `spendPathAlloc` and
  `spendPathVarsInit` allocate and store the round-constant table `_K`
  (`HashInit.lean`).

  `spendPathInit` runs the allocation of `binary.LittleEndian` (that one
  step of Perennial's `encoding/binary` initialiser), the six
  `spendPathAlloc`s and the seven store functions, SHA-256's first and
  chainhash's second, the order of Go's package initialisation (chainhash
  imports `crypto/sha256`; txscript imports chainhash). `wpSpendPathInit`
  proves that it establishes `SpendPathGlobals`, the read-only values of
  the variables, which `ExecHyps.globals` assumes. Chainhash's store runs
  `sha256.Sum256` seven times, so `wpSpendPathInit` takes the hypotheses
  of the SHA-256 proofs (`Sha256Code`, `GenericSha256Executed`,
  `RecordApprovedSpec`). What remains trusted is that the Go runtime runs
  the package initialisers before the spend path is called, and that their
  relevant part is `spendPathInit`.

  Checked claims:
  * `wpErrorsNew`, `errorString_ne`: `errors.New(msg)` returns a fresh
    `*errorString` whose field holds `msg`; two with different messages are
    different pointers.
  * `wpScriptcryptoVarsInit`, `wpTxscriptVarsInit`, `wpTxscriptSuccessInit`:
    the generated store functions leave the group and half orders, the six
    `errors.New` errors and the OP_SUCCESS table (`wpTxscriptOpcodeInit`,
    in `OpcodeInit.lean`, the opcode table; `wpSha256VarsInit` and
    `wpChainhashVarsInit`, in `HashInit.lean`, `_K`, the tags and the tag
    cache).
  * `wpRipemdVarsInit`: ripemd160's generated store function leaves the
    four RIPEMD-160 tables `_n`, `_r`, `n_`, `r_` holding their
    initialisers' values.
  * `wpWireAlloc`, `wpChainhashAlloc`, `wpScriptcryptoAlloc`,
    `wpTxscriptAlloc`, `wpRipemdAlloc`: the generated allocations give
    zero-valued variables.
  * `tag_bytes`: the tag strings are the Lean tags.
  * `wpSpendPathInit`: `spendPathInit()` establishes `SpendPathGlobals`.
  * `SpendPathGlobals.sig`, `.tap`, `.pure`, `.pure_of`, `.opcodeTable`,
    `.witness`, `.ripemd`, `.sha256K`, `.precomputedTags`: the globals give
    `ownSigGlobals` and `ownTapGlobals`, the two tweak errors at different
    pointers, wire's `littleEndian` at a non-null address, the opcode table
    at the address of `opcodeArray`, the tables, tags and tweak errors
    `verifyWitnessProgram` reads, the RIPEMD-160 tables
    (`TxscriptHash.RipeGo.ripemdTables`), SHA-256's `_K`
    (`TxscriptHash.S256Go.sha256K`) and the tag cache
    (`TxscriptHash.S256Go.precomputedTagsSha256`).
-/

set_option linter.unusedSectionVars false
-- `iapply HΦ` on a postcondition with bound values leaves their goals open.
set_option linter.style.multiGoal false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean.Btcd.ScriptCrypto (halfOrderBytes groupOrderBytes)

namespace TxscriptInit

/-- The spend path's package initialisation: the allocation of
`binary.LittleEndian` (Perennial's `encoding/binary` `initialize'`, that one
step), the generated `spendPathAlloc` of wire, chainhash, scriptcrypto,
txscript, ripemd160 and SHA-256, then the generated stores of SHA-256's `_K`,
of chainhash's tags and tag cache, of scriptcrypto's and txscript's
variables, of the OP_SUCCESS table, of the RIPEMD-160 tables and of the
opcode table. -/
noncomputable def spendPathInit [GooseExts] [GoLocalContext] [GoGlobalContext] [go.Semantics] :
    val :=
  LamV BAnon
    (Seq (App (Val (go.GlobalAlloc encoding.binary.LittleEndian
      encoding.binary.littleEndian.ty)) (Val #()))
    (Seq (App (Val wire.v2.spendPathAlloc) (Val #()))
    (Seq (App (Val chainhash.v2.spendPathAlloc) (Val #()))
    (Seq (App (Val scriptcrypto.spendPathAlloc) (Val #()))
    (Seq (App (Val txscript.v2.spendPathAlloc) (Val #()))
    (Seq (App (Val golang_org.x.crypto.ripemd160.spendPathAlloc) (Val #()))
    (Seq (App (Val crypto.internal.fips140.sha256.spendPathAlloc) (Val #()))
    (Seq (App (Val #(functions crypto.internal.fips140.sha256.spendPathVarsInit [])) (Val #()))
    (Seq (App (Val #(functions chainhash.v2.spendPathVarsInit [])) (Val #()))
    (Seq (App (Val #(functions scriptcrypto.spendPathVarsInit [])) (Val #()))
    (Seq (App (Val #(functions txscript.v2.spendPathVarsInit [])) (Val #()))
    (Seq (App (Val #(functions txscript.v2.spendPathSuccessInit [])) (Val #()))
    (Seq (App (Val #(functions golang_org.x.crypto.ripemd160.spendPathVarsInit [])) (Val #()))
      (App (Val #(functions txscript.v2.spendPathOpcodeInit [])) (Val #())))))))))))))))

/-- An `errors.New` value at the pointer `p`. -/
noncomputable abbrev errOf [GooseExts] [GoGlobalContext] (p : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType errors.errorString.ty) #p

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [errors.errorString.TypeAssumptions]

/-- The points-to of an `errors.errorString`: its one field (Goose's
`proofgen` instance, `Perennial.GeneratedProof.errors`, copied). -/
noncomputable instance errorString_typed_pointsto :
    TypedPointsto (GF := GF) errors.errorString where
  typedPointstoDef l v dq := iprop(
    "s" ∷ typedPointsto (structFieldRef errors.errorString go!"s" l) v.s' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- Loads and stores of an `errors.errorString` (Goose's `proofgen` instance,
copied). -/
noncomputable instance errorString_into_val_typed :
    IntoValTypedUnderlying (GF := GF) errors.errorString errors.errorString.underlying := by
  solve_into_val_typed_struct

/-- Two `errorString`s whose fields hold different messages are different
pointers (Perennial's `errors.errorString_ne`, re-proved). -/
theorem errorString_ne (x y : Loc) (m₁ m₂ : GoString) (h : m₁ ≠ m₂) :
    (x.[errors.errorString, go!"s"] ↦□ m₁ : IProp GF) ⊢
      y.[errors.errorString, go!"s"] ↦□ m₂ -∗ ⌜x ≠ y⌝ := by
  iintro #H1 #H2
  by_cases hxy : x = y
  · subst hxy
    icombine H1 H2 gives %he
    exact absurd he h
  · ipureintro; exact hxy

variable [FuncUnfold errors.New [] errors.New.impl]

/-- `errors.New(msg)` returns a fresh `*errorString` whose field holds `msg`
(Perennial's `errors.wp_New_errorString`, re-proved without the method). -/
theorem wpErrorsNew (msg : GoString) :
    {{ (True : IProp GF) }}
      (App (Val #(functions errors.New [])) (Val #msg))
    {{ (x : Loc), RET #(interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x);
        x.[errors.errorString, go!"s"] ↦□ msg }} := by
  wp_start
  wp_auto
  wp_alloc x as Hx
  iStructNamed Hx
  ipersist s
  wp_auto
  iapply HΦ
  iframe s

/-- The message of `scriptcrypto.ErrTapTweakOutOfRange`. -/
def tweakMsg : GoString := go!"taproot tweak is not below the secp256k1 group order"

/-- The message of `scriptcrypto.ErrTapTweakInfinity`. -/
def infinityMsg : GoString := go!"taproot tweaked output key is the point at infinity"

variable [FuncUnfold scriptcrypto.spendPathVarsInit [] scriptcrypto.spendPathVarsInit.impl]

/-- scriptcrypto's `spendPathVarsInit()` stores the group order and half
order, and two fresh `errors.New` values with the tweak messages, in the four
package variables. -/
theorem wpScriptcryptoVarsInit :
    {{ (globalAddr scriptcrypto.groupOrder ↦ (zero_val (GoArray w8 32)) ∗
        globalAddr scriptcrypto.halfOrder ↦ (zero_val (GoArray w8 32)) ∗
        globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦ (zero_val GoInterface) ∗
        globalAddr scriptcrypto.ErrTapTweakInfinity ↦ (zero_val GoInterface) : IProp GF) }}
      (App (Val #(functions scriptcrypto.spendPathVarsInit [])) (Val #()))
    {{ (p₁ p₂ : Loc), RET #();
        globalAddr scriptcrypto.groupOrder ↦ (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) ∗
        globalAddr scriptcrypto.halfOrder ↦ (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) ∗
        globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦
          interface.mkOk (go.GoType.PointerType errors.errorString.ty) #p₁ ∗
        globalAddr scriptcrypto.ErrTapTweakInfinity ↦
          interface.mkOk (go.GoType.PointerType errors.errorString.ty) #p₂ ∗
        p₁.[errors.errorString, go!"s"] ↦□ tweakMsg ∗
        p₂.[errors.errorString, go!"s"] ↦□ infinityMsg }} := by
  wp_start as ⟨Hg, Hh, Ht, Hi⟩
  wp_auto
  wp_apply (wpErrorsNew _) as %p₁ #Hp₁
  wp_apply (wpErrorsNew _) as %p₂ #Hp₂
  iapply HΦ
  rw [_root_.BtcLean.Btcd.ScriptCrypto.groupOrderBytes_eq,
    _root_.BtcLean.Btcd.ScriptCrypto.halfOrderBytes_eq]
  iframe
  unfold tweakMsg infinityMsg
  iframe Hp₁ Hp₂


/-- The message of `errECDSAParse`. -/
def ecdsaMsg : GoString := go!"ecdsa public key or signature does not parse"

/-- The message of `errSigHashInputIndex`. -/
def inputIndexMsg : GoString := go!"sighash input index out of range"

/-- The message of `errInvalidTaprootSigHashType`. -/
def taprootTypeMsg : GoString := go!"invalid taproot sighash type"

/-- The message of `errSigHashSingleNoOutput`. -/
def singleMsg : GoString := go!"invalid sighash type for input"

variable [FuncUnfold txscript.v2.spendPathVarsInit [] txscript.v2.spendPathVarsInit.impl]

/-- txscript's `spendPathVarsInit()` stores the half order and four fresh
`errors.New` values in their package variables. -/
theorem wpTxscriptVarsInit :
    {{ (globalAddr txscript.v2.halfOrder ↦ (zero_val (GoArray w8 32)) ∗
        globalAddr txscript.v2.errECDSAParse ↦ (zero_val GoInterface) ∗
        globalAddr txscript.v2.errSigHashInputIndex ↦ (zero_val GoInterface) ∗
        globalAddr txscript.v2.errInvalidTaprootSigHashType ↦ (zero_val GoInterface) ∗
        globalAddr txscript.v2.errSigHashSingleNoOutput ↦ (zero_val GoInterface) : IProp GF) }}
      (App (Val #(functions txscript.v2.spendPathVarsInit [])) (Val #()))
    {{ (p₁ p₂ p₃ p₄ : Loc), RET #();
        globalAddr txscript.v2.halfOrder ↦ (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) ∗
        globalAddr txscript.v2.errECDSAParse ↦
          interface.mkOk (go.GoType.PointerType errors.errorString.ty) #p₁ ∗
        globalAddr txscript.v2.errSigHashInputIndex ↦
          interface.mkOk (go.GoType.PointerType errors.errorString.ty) #p₂ ∗
        globalAddr txscript.v2.errInvalidTaprootSigHashType ↦
          interface.mkOk (go.GoType.PointerType errors.errorString.ty) #p₃ ∗
        globalAddr txscript.v2.errSigHashSingleNoOutput ↦
          interface.mkOk (go.GoType.PointerType errors.errorString.ty) #p₄ ∗
        p₁.[errors.errorString, go!"s"] ↦□ ecdsaMsg ∗
        p₂.[errors.errorString, go!"s"] ↦□ inputIndexMsg ∗
        p₃.[errors.errorString, go!"s"] ↦□ taprootTypeMsg ∗
        p₄.[errors.errorString, go!"s"] ↦□ singleMsg }} := by
  wp_start as ⟨Hh, H1, H2, H3, H4⟩
  wp_auto
  wp_apply (wpErrorsNew _) as %p₁ #Hp₁
  wp_apply (wpErrorsNew _) as %p₂ #Hp₂
  wp_apply (wpErrorsNew _) as %p₃ #Hp₃
  wp_apply (wpErrorsNew _) as %p₄ #Hp₄
  iapply HΦ
  rw [_root_.BtcLean.Btcd.ScriptCrypto.halfOrderBytes_eq]
  unfold ecdsaMsg inputIndexMsg taprootTypeMsg singleMsg
  iframe
  iframe Hp₁ Hp₂ Hp₃ Hp₄

variable [FuncUnfold txscript.v2.spendPathSuccessInit [] txscript.v2.spendPathSuccessInit.impl]

set_option maxRecDepth 100000 in
/-- txscript's `spendPathSuccessInit()` stores the fork's OP_SUCCESS table in
`successOpcodes`. -/
theorem wpTxscriptSuccessInit :
    {{ (globalAddr txscript.v2.successOpcodes ↦ (zero_val (GoArray Bool 256)) : IProp GF) }}
      (App (Val #(functions txscript.v2.spendPathSuccessInit [])) (Val #()))
    {{ RET #(); globalAddr txscript.v2.successOpcodes ↦ TxscriptTokenizer.successTableVal }} := by
  wp_start as Hs
  wp_auto
  iapply HΦ
  iExactEq Hs
  unfold TxscriptTokenizer.successTableVal
  congr 1

/-- wire's `spendPathAlloc` allocates `littleEndian`. -/
theorem wpWireAlloc [encoding.binary.littleEndian.TypeAssumptions] :
    {{ (True : IProp GF) }} (App (Val wire.v2.spendPathAlloc) (Val #()))
    {{ RET #(); globalAddr wire.v2.littleEndian ↦ (zero_val encoding.binary.littleEndian) }} := by
  wp_start
  wp_apply (wp_GlobalAlloc (V := encoding.binary.littleEndian) _ _) as H
  iapply HΦ $$ H

/-- chainhash's `spendPathAlloc` allocates the seven tags and the tag cache. -/
theorem wpChainhashAlloc :
    {{ (True : IProp GF) }} (App (Val chainhash.v2.spendPathAlloc) (Val #()))
    {{ RET #(); globalAddr chainhash.v2.TagBIP0340Challenge ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagBIP0340Aux ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagBIP0340Nonce ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagTapSighash ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagTapLeaf ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagTapBranch ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagTapTweak ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.precomputedTags ↦ (zero_val GoMap) }} := by
  wp_start
  wp_apply (wp_GlobalAlloc (V := GoSlice) _ _) as H1
  wp_apply (wp_GlobalAlloc (V := GoSlice) _ _) as H2
  wp_apply (wp_GlobalAlloc (V := GoSlice) _ _) as H3
  wp_apply (wp_GlobalAlloc (V := GoSlice) _ _) as H4
  wp_apply (wp_GlobalAlloc (V := GoSlice) _ _) as H5
  wp_apply (wp_GlobalAlloc (V := GoSlice) _ _) as H6
  wp_apply (wp_GlobalAlloc (V := GoSlice) _ _) as H7
  wp_apply (wp_GlobalAlloc (V := GoMap) _ _) as H8
  iapply HΦ
  iframe

/-- scriptcrypto's `spendPathAlloc` allocates its four variables. -/
theorem wpScriptcryptoAlloc :
    {{ (True : IProp GF) }} (App (Val scriptcrypto.spendPathAlloc) (Val #()))
    {{ RET #(); globalAddr scriptcrypto.groupOrder ↦ (zero_val (GoArray w8 32)) ∗
        globalAddr scriptcrypto.halfOrder ↦ (zero_val (GoArray w8 32)) ∗
        globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦ (zero_val GoInterface) ∗
        globalAddr scriptcrypto.ErrTapTweakInfinity ↦ (zero_val GoInterface) }} := by
  wp_start
  wp_apply (wp_GlobalAlloc (V := GoArray w8 32) _ _) as H1
  wp_apply (wp_GlobalAlloc (V := GoArray w8 32) _ _) as H2
  wp_apply (wp_GlobalAlloc (V := GoInterface) _ _) as H3
  wp_apply (wp_GlobalAlloc (V := GoInterface) _ _) as H4
  iapply HΦ
  iframe

/-- txscript's `spendPathAlloc` allocates its eight variables. -/
theorem wpTxscriptAlloc [txscript.v2.opcode.TypeAssumptions] :
    {{ (True : IProp GF) }} (App (Val txscript.v2.spendPathAlloc) (Val #()))
    {{ RET #();
        globalAddr txscript.v2.opcodeArray ↦ (zero_val (GoArray txscript.v2.opcode 256)) ∗
        globalAddr txscript.v2.opcodeArrayRef ↦ (zero_val Loc) ∗
        globalAddr txscript.v2.successOpcodes ↦ (zero_val (GoArray Bool 256)) ∗
        globalAddr txscript.v2.halfOrder ↦ (zero_val (GoArray w8 32)) ∗
        globalAddr txscript.v2.errECDSAParse ↦ (zero_val GoInterface) ∗
        globalAddr txscript.v2.errSigHashInputIndex ↦ (zero_val GoInterface) ∗
        globalAddr txscript.v2.errInvalidTaprootSigHashType ↦ (zero_val GoInterface) ∗
        globalAddr txscript.v2.errSigHashSingleNoOutput ↦ (zero_val GoInterface) }} := by
  wp_start
  wp_apply (wp_GlobalAlloc (V := GoArray txscript.v2.opcode 256) _ _) as Ha
  wp_apply (wp_GlobalAlloc (V := Loc) _ _) as Hr
  wp_apply (wp_GlobalAlloc (V := GoArray Bool 256) _ _) as H1
  wp_apply (wp_GlobalAlloc (V := GoArray w8 32) _ _) as H2
  wp_apply (wp_GlobalAlloc (V := GoInterface) _ _) as H3
  wp_apply (wp_GlobalAlloc (V := GoInterface) _ _) as H4
  wp_apply (wp_GlobalAlloc (V := GoInterface) _ _) as H5
  wp_apply (wp_GlobalAlloc (V := GoInterface) _ _) as H6
  iapply HΦ
  iframe

/-- ripemd160's `spendPathAlloc` allocates its four tables. -/
theorem wpRipemdAlloc :
    {{ (True : IProp GF) }} (App (Val golang_org.x.crypto.ripemd160.spendPathAlloc) (Val #()))
    {{ RET #(); globalAddr golang_org.x.crypto.ripemd160._n ↦ (zero_val (GoArray w64 80)) ∗
        globalAddr golang_org.x.crypto.ripemd160._r ↦ (zero_val (GoArray w64 80)) ∗
        globalAddr golang_org.x.crypto.ripemd160.n_ ↦ (zero_val (GoArray w64 80)) ∗
        globalAddr golang_org.x.crypto.ripemd160.r_ ↦ (zero_val (GoArray w64 80)) }} := by
  wp_start
  wp_apply (wp_GlobalAlloc (V := GoArray w64 80) _ _) as H1
  wp_apply (wp_GlobalAlloc (V := GoArray w64 80) _ _) as H2
  wp_apply (wp_GlobalAlloc (V := GoArray w64 80) _ _) as H3
  wp_apply (wp_GlobalAlloc (V := GoArray w64 80) _ _) as H4
  iapply HΦ
  iframe

variable [FuncUnfold golang_org.x.crypto.ripemd160.spendPathVarsInit []
  golang_org.x.crypto.ripemd160.spendPathVarsInit.impl]

/-- ripemd160's `spendPathVarsInit()` stores the four tables' initialiser
values (`TxscriptHash.Ripe.goN`, `goR`, `goNp`, `goRp`) in `_n`, `_r`, `n_`
and `r_`. -/
theorem wpRipemdVarsInit :
    {{ (globalAddr golang_org.x.crypto.ripemd160._n ↦ (zero_val (GoArray w64 80)) ∗
        globalAddr golang_org.x.crypto.ripemd160._r ↦ (zero_val (GoArray w64 80)) ∗
        globalAddr golang_org.x.crypto.ripemd160.n_ ↦ (zero_val (GoArray w64 80)) ∗
        globalAddr golang_org.x.crypto.ripemd160.r_ ↦ (zero_val (GoArray w64 80)) :
        IProp GF) }}
      (App (Val #(functions golang_org.x.crypto.ripemd160.spendPathVarsInit [])) (Val #()))
    {{ RET #();
        globalAddr golang_org.x.crypto.ripemd160._n ↦
          (array.mk 80 (TxscriptHash.Ripe.goN.map fun n : Nat => W64 (n : Int)) :
            GoArray w64 80) ∗
        globalAddr golang_org.x.crypto.ripemd160._r ↦
          (array.mk 80 (TxscriptHash.Ripe.goR.map fun n : Nat => W64 (n : Int)) :
            GoArray w64 80) ∗
        globalAddr golang_org.x.crypto.ripemd160.n_ ↦
          (array.mk 80 (TxscriptHash.Ripe.goNp.map fun n : Nat => W64 (n : Int)) :
            GoArray w64 80) ∗
        globalAddr golang_org.x.crypto.ripemd160.r_ ↦
          (array.mk 80 (TxscriptHash.Ripe.goRp.map fun n : Nat => W64 (n : Int)) :
            GoArray w64 80) }} := by
  wp_start as ⟨H1, H2, H3, H4⟩
  wp_auto
  iapply HΦ
  isplitl [H1]
  · iExactEq H1
    rfl
  isplitl [H2]
  · iExactEq H2
    rfl
  isplitl [H3]
  · iExactEq H3
    rfl
  iExactEq H4
  rfl

variable [txscript.v2.opcode.TypeAssumptions]

variable (GF) in
/-- **The package variables the spend path reads, as `spendPathInit` leaves
them**, read-only: `binary.LittleEndian`, wire's `littleEndian`, the
OP_SUCCESS table, the opcode table at the address of `opcodeArray`, the
three BIP341 tags, the group order and the half order
(both packages), the six `errors.New` errors, the two tweak errors at
different pointers, the four RIPEMD-160 tables of `x/crypto/ripemd160`,
SHA-256's round-constant table `_K`, and chainhash's tag cache holding a map
each of whose entries is the SHA-256 of its key. -/
noncomputable def SpendPathGlobals (S : SpendPathState) : IProp GF :=
  iprop(globalAddr encoding.binary.LittleEndian ↦□ (zero_val encoding.binary.littleEndian) ∗
    globalAddr wire.v2.littleEndian ↦□ (zero_val encoding.binary.littleEndian) ∗
    TxscriptTokenizer.isSuccessTable ∗
    TxscriptTokenizer.isOpcodeTable (globalAddr txscript.v2.opcodeArray) ∗
    globalAddr chainhash.v2.TagTapSighash ↦□ S.tagSighash ∗
    S.tagSighash ↦*□ ofU8 TxscriptSighash.tapSighashTag ∗
    globalAddr chainhash.v2.TagTapLeaf ↦□ S.tagLeaf ∗
    S.tagLeaf ↦*□ ofU8 TxscriptTaproot.tapLeafTag ∗
    globalAddr chainhash.v2.TagTapBranch ↦□ S.tagBranch ∗
    S.tagBranch ↦*□ ofU8 TxscriptTaproot.tapBranchTag ∗
    globalAddr scriptcrypto.groupOrder ↦□ (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) ∗
    globalAddr scriptcrypto.halfOrder ↦□ (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) ∗
    globalAddr txscript.v2.halfOrder ↦□ (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) ∗
    globalAddr txscript.v2.errECDSAParse ↦□ errOf S.ecdsa ∗
    globalAddr txscript.v2.errSigHashInputIndex ↦□ errOf S.inputIndex ∗
    globalAddr txscript.v2.errInvalidTaprootSigHashType ↦□ errOf S.taprootType ∗
    globalAddr txscript.v2.errSigHashSingleNoOutput ↦□ errOf S.single ∗
    globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦□ errOf S.tweak ∗
    globalAddr scriptcrypto.ErrTapTweakInfinity ↦□ errOf S.infinity ∗
    TxscriptHash.RipeGo.ripemdTables ∗
    TxscriptHash.S256Go.sha256K ∗
    TxscriptHash.S256Go.precomputedTagsSha256 ∗
    ⌜S.tweak ≠ S.infinity⌝)

/-- The globals are persistent. -/
instance instPersistentSpendPathGlobals (S : SpendPathState) :
    Persistent (SpendPathGlobals GF S) := by
  unfold SpendPathGlobals; infer_instance

/-- The bytes of the three tags as Go strings are the Lean tags. -/
theorem tag_bytes :
    go!"TapSighash" = ofU8 TxscriptSighash.tapSighashTag ∧
    go!"TapLeaf" = ofU8 TxscriptTaproot.tapLeafTag ∧
    go!"TapBranch" = ofU8 TxscriptTaproot.tapBranchTag := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The spend path's package initialisation establishes the globals.**
Given the hypotheses of the SHA-256 proofs (the code assumptions, that the
generic SHA-256 is the one executed, and the FIPS service indicator's
specification), started from nothing, `spendPathInit()` returns with
`SpendPathGlobals` for the pointers and slices it allocated. -/
theorem wpSpendPathInit [encoding.binary.littleEndian.TypeAssumptions]
    [FuncUnfold txscript.v2.spendPathOpcodeInit [] txscript.v2.spendPathOpcodeInit.impl]
    [FuncUnfold crypto.internal.fips140.sha256.spendPathVarsInit []
      crypto.internal.fips140.sha256.spendPathVarsInit.impl]
    [FuncUnfold chainhash.v2.spendPathVarsInit [] chainhash.v2.spendPathVarsInit.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    (K : TxscriptHash.S256Go.Sha256Code) (E : TxscriptHash.S256Go.GenericSha256Executed)
    (hR : TxscriptHash.S256Go.RecordApprovedSpec (GF := GF) (hG := hG)) :
    {{ (True : IProp GF) }}
      (App (Val spendPathInit) (Val #()))
    {{ (S : SpendPathState), RET #(); SpendPathGlobals GF S }} := by
  wp_start
  iapply wp_fupd
  wp_apply (wp_GlobalAlloc (V := encoding.binary.littleEndian) _ _) as Hble
  wp_apply wpWireAlloc as Hwle
  wp_apply wpChainhashAlloc as ⟨C1, C2, C3, HS, HL, HB, C7, Hpt⟩
  wp_apply wpScriptcryptoAlloc as ⟨Hg, Hh, Ht, Hi⟩
  wp_apply wpTxscriptAlloc as ⟨Ha, Hr, Hsu, Hho, H1, H2, H3, H4⟩
  wp_apply wpRipemdAlloc as ⟨Rn, Rr, Rn', Rr'⟩
  wp_apply wpSha256Alloc as HK
  wp_apply wpSha256VarsInit $$ [HK] as HK
  · iexact HK
  ipersist HK
  ihave #HK' : iprop(TxscriptHash.S256Go.sha256K (GF := GF)) $$ [HK]
  · unfold TxscriptHash.S256Go.sha256K; iexact HK
  wp_apply (wpChainhashVarsInit K E hR) $$ [C1 C2 C3 HS HL HB C7 Hpt]
    as %sS %sL %sB %mref %m ⟨HS, #HsS, HL, #HsL, HB, #HsB, Hpt, Hm, %Hmv⟩
  · iframe
    iexact HK'
  wp_apply wpScriptcryptoVarsInit $$ [Hg Hh Ht Hi] as %p₅ %p₆ ⟨Hg, Hh, Ht, Hi, #Hm5, #Hm6⟩
  · iframe
  wp_apply wpTxscriptVarsInit $$ [Hho H1 H2 H3 H4]
    as %p₁ %p₂ %p₃ %p₄ ⟨Hho, H1, H2, H3, H4, -, -, -, -⟩
  · iframe
  wp_apply wpTxscriptSuccessInit $$ [Hsu] as Hsu
  · iexact Hsu
  wp_apply wpRipemdVarsInit $$ [Rn Rr Rn' Rr'] as ⟨Rn, Rr, Rn', Rr'⟩
  · iframe
  wp_apply wpTxscriptOpcodeInit $$ [Ha Hr] as ⟨Hr, Ha⟩
  · iframe
  ihave %hne := errorString_ne p₅ p₆ tweakMsg infinityMsg (by decide) $$ Hm5 Hm6
  ipersist Hble
  ipersist Hwle
  ipersist Hg
  ipersist Hh
  ipersist Ht
  ipersist Hi
  ipersist Hho
  ipersist H1
  ipersist H2
  ipersist H3
  ipersist H4
  ipersist HS
  ipersist HL
  ipersist HB
  ipersist Hsu
  ipersist Hr
  ipersist Ha
  ipersist Rn
  ipersist Rr
  ipersist Rn'
  ipersist Rr'
  ipersist Hpt
  imod ownMap_persist $$ Hm with #Hm
  imodintro
  ispecialize HΦ $$ %(SpendPathState.mk p₁ p₂ p₃ p₄ p₅ p₆ sS sL sB)
  iapply HΦ
  unfold SpendPathGlobals TxscriptTokenizer.isSuccessTable
  obtain ⟨e1, e2, e3⟩ := tag_bytes
  rw [← e1, ← e2, ← e3]
  dsimp only
  isplitr
  · iexact Hble
  isplitr
  · iexact Hwle
  isplitr
  · iexact Hsu
  isplitr
  · unfold TxscriptTokenizer.isOpcodeTable
    iexists opcodeNames
    iframe Hr Ha
  isplitr
  · iexact HS
  isplitr
  · iexact HsS
  isplitr
  · iexact HL
  isplitr
  · iexact HsL
  isplitr
  · iexact HB
  isplitr
  · iexact HsB
  isplitr
  · iexact Hg
  isplitr
  · iexact Hh
  isplitr
  · iexact Hho
  isplitr
  · iexact H1
  isplitr
  · iexact H2
  isplitr
  · iexact H3
  isplitr
  · iexact H4
  isplitr
  · iexact Ht
  isplitr
  · iexact Hi
  isplitr
  · unfold TxscriptHash.RipeGo.ripemdTables
    iframe Rn Rr Rn' Rr'
  isplitr
  · iexact HK'
  isplitr
  · unfold TxscriptHash.S256Go.precomputedTagsSha256
    iexists mref, m
    iframe Hpt Hm
    ipureintro; exact Hmv
  ipureintro; exact hne

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions]

/-- The globals give the signature handlers' package variables
(`ownSigGlobals`), with `errECDSAParse` the `errors.New` value at
`S.ecdsa`. -/
theorem SpendPathGlobals.sig (S : SpendPathState) :
    SpendPathGlobals GF S ⊢
      TxscriptEngine.Sig.ownSigGlobals GF (TxscriptEngine.Sig.ecdsaErrOf S.ecdsa)
        (zero_val encoding.binary.littleEndian) (errOf S.inputIndex) := by
  unfold SpendPathGlobals TxscriptEngine.Sig.ownSigGlobals TxscriptEngine.Sig.ownParseGlobals
  iintro #⟨Hble, -, -, -, -, -, -, -, -, -, Hg, Hh, Hho, H1, H2, -, -, -, -, -, -⟩
  isplitr
  · isplitr
    · iexact H1
    isplitr
    · iexact Hho
    iexact Hg
  isplitr
  · iexact Hh
  isplitr
  · iexact Hble
  iexact H2

/-- The globals give the Taproot sighash's package variables
(`ownTapGlobals`). -/
theorem SpendPathGlobals.tap (S : SpendPathState) :
    SpendPathGlobals GF S ⊢
      TxscriptEngine.Sig.ownTapGlobals GF (errOf S.taprootType) (errOf S.single)
        S.tagSighash := by
  unfold SpendPathGlobals TxscriptEngine.Sig.ownTapGlobals
  iintro #⟨-, -, -, -, HS, HsS, -, -, -, -, -, -, -, -, -, H3, H4, -, -, -, -⟩
  isplitr
  · iexact H3
  isplitr
  · iexact H4
  isplitr
  · iexact HS
  iexact HsS

/-- The globals hold the two tweak errors at different pointers, and wire's
`littleEndian` at a non-null address. -/
theorem SpendPathGlobals.pure (S : SpendPathState) :
    SpendPathGlobals GF S ⊢ ⌜S.tweak ≠ S.infinity ∧ globalAddr wire.v2.littleEndian ≠ null⌝ := by
  unfold SpendPathGlobals
  iintro #⟨-, Hwle, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %hne⟩
  ihave %hnn := typedPointsto_not_null _ _ _ $$ Hwle
  ipureintro; exact ⟨hne, hnn⟩

/-- The globals hold the opcode table at the address of `opcodeArray`. -/
theorem SpendPathGlobals.opcodeTable (S : SpendPathState) :
    SpendPathGlobals GF S ⊢
      TxscriptTokenizer.isOpcodeTable (globalAddr txscript.v2.opcodeArray) := by
  unfold SpendPathGlobals
  iintro #⟨-, -, -, Ht, -⟩
  iexact Ht

/-- The globals give the four RIPEMD-160 tables. -/
theorem SpendPathGlobals.ripemd (S : SpendPathState) :
    SpendPathGlobals GF S ⊢ TxscriptHash.RipeGo.ripemdTables := by
  unfold SpendPathGlobals
  iintro #⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Hr, -⟩
  iexact Hr

/-- The globals give SHA-256's round-constant table `_K`. -/
theorem SpendPathGlobals.sha256K (S : SpendPathState) :
    SpendPathGlobals GF S ⊢ TxscriptHash.S256Go.sha256K := by
  unfold SpendPathGlobals
  iintro #⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Hk, -⟩
  iexact Hk

/-- The globals give chainhash's tag cache, a map each of whose entries is the SHA-256 of its
key. -/
theorem SpendPathGlobals.precomputedTags (S : SpendPathState) :
    SpendPathGlobals GF S ⊢ TxscriptHash.S256Go.precomputedTagsSha256 := by
  unfold SpendPathGlobals
  iintro #⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Ht, -⟩
  iexact Ht

/-- The globals give the tables, the TapLeaf and TapBranch tags and the two
tweak errors, the package variables `verifyWitnessProgram` reads besides the
signature and Taproot sighash globals. -/
theorem SpendPathGlobals.witness (S : SpendPathState) :
    SpendPathGlobals GF S ⊢
      TxscriptTokenizer.isOpcodeTable (globalAddr txscript.v2.opcodeArray) ∗
        TxscriptTokenizer.isSuccessTable ∗
        globalAddr chainhash.v2.TagTapLeaf ↦□ S.tagLeaf ∗
        S.tagLeaf ↦*□ ofU8 TxscriptTaproot.tapLeafTag ∗
        globalAddr chainhash.v2.TagTapBranch ↦□ S.tagBranch ∗
        S.tagBranch ↦*□ ofU8 TxscriptTaproot.tapBranchTag ∗
        globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦□ errOf S.tweak ∗
        globalAddr scriptcrypto.ErrTapTweakInfinity ↦□ errOf S.infinity := by
  unfold SpendPathGlobals
  iintro #⟨-, -, Hsu, Ht, -, -, HL, HsL, HB, HsB, -, -, -, -, -, -, -, Htw, Hin, -, -⟩
  iframe Ht Hsu HL HsL HB HsB Htw Hin

/-- `SpendPathGlobals.witness` from the globals as a closed fact. -/
theorem SpendPathGlobals.witness_of (S : SpendPathState) (h : ⊢ SpendPathGlobals GF S) :
    ⊢ TxscriptTokenizer.isOpcodeTable (GF := GF) (globalAddr txscript.v2.opcodeArray) ∗
        TxscriptTokenizer.isSuccessTable ∗
        globalAddr chainhash.v2.TagTapLeaf ↦□ S.tagLeaf ∗
        S.tagLeaf ↦*□ ofU8 TxscriptTaproot.tapLeafTag ∗
        globalAddr chainhash.v2.TagTapBranch ↦□ S.tagBranch ∗
        S.tagBranch ↦*□ ofU8 TxscriptTaproot.tapBranchTag ∗
        globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦□ errOf S.tweak ∗
        globalAddr scriptcrypto.ErrTapTweakInfinity ↦□ errOf S.infinity :=
  h.trans (SpendPathGlobals.witness S)

/-- From the globals as a closed fact: the two tweak errors are at different
pointers and wire's `littleEndian` is at a non-null address. -/
theorem SpendPathGlobals.pure_of (S : SpendPathState) (h : ⊢ SpendPathGlobals GF S) :
    S.tweak ≠ S.infinity ∧ globalAddr wire.v2.littleEndian ≠ null :=
  pure_soundness (PROP := IProp GF) (h.trans (SpendPathGlobals.pure S))

end

end TxscriptInit
end Perennial
