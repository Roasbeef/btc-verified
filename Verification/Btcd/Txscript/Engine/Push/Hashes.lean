import Txscript.Engine.Hash

/-!
  # Hash handlers: `OP_RIPEMD160`, `OP_SHA1`, `OP_HASH160`, `OP_HASH256`

  The four remaining hash opcodes have `opcodeSha256`'s shape
  (`Engine/Hash.lean`): pop `buf`, compute `hash := scriptcrypto.H(buf)` (a
  `[20]byte` or `[32]byte` value in a local variable) and push the slice
  `hash[:]`. Each digest comes from the crypto boundary only:

  * `OP_RIPEMD160`: `scriptcrypto.Ripemd160` is a trusted leaf, called through
    `Ripemd160Contract` (`C.ripemd160`), 20 bytes;
  * `OP_SHA1`: `wpSha1` (from `Sha1SumContract`), 20 bytes;
  * `OP_HASH160`: `wpHash160` (from `Sum256Contract` and
    `Ripemd160Contract`), 20 bytes;
  * `OP_HASH256`: `wpHash256` (from `Sum256Contract`, through the
    translated `chainhash.DoubleHashH`), 32 bytes.

  The pushed slice aliases the handler's local array; the proof turns the
  array's points-to into the slice's (`slice_array`) and makes it read-only
  before pushing, as in `OP_SHA256`. The Lean rule is `hashTop` with
  `Ripemd160.ripemd160`, `Sha1.sha1`, `Hash160.hash160`, `Sha256.sha256d`
  (`Interpreter/Step.lean`); an empty stack fails in both. No flag is read.

  Snapshot bodies unfolded: `opcodeRipemd160`, `opcodeSha1`,
  `opcodeHash160`, `opcodeHash256` (`Opcode.lean`); `scriptcrypto.Sha1`,
  `scriptcrypto.Hash160`, `scriptcrypto.Hash256` (`Scriptcrypto.lean`);
  `chainhash.DoubleHashH` (`Chainhash.lean`);
  through the stack triples `stack.PopByteArray`, `stack.nipN`,
  `stack.PushByteArray`, `scriptError`.

  Checked claims:
  * `stackHandler_opcodeRipemd160`, `refines_opcodeRipemd160`: `OP_RIPEMD160`
    (`0xa6`) for every flag word, given the crypto contracts.
  * `stackHandler_opcodeSha1`, `refines_opcodeSha1`: `OP_SHA1` (`0xa7`).
  * `stackHandler_opcodeHash160`, `refines_opcodeHash160`: `OP_HASH160`
    (`0xa9`).
  * `stackHandler_opcodeHash256`, `refines_opcodeHash256`: `OP_HASH256`
    (`0xaa`).
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 toU8_ofU8 ofU8_toU8 ScriptCryptoContracts)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute hashTop)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- `opcodeRipemd160` computes `OP_RIPEMD160`'s stack function. -/
theorem stackHandler_opcodeRipemd160 (C : ScriptCryptoContracts GF)
    [FuncUnfold txscript.v2.opcodeRipemd160 [] txscript.v2.opcodeRipemd160.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeRipemd160
      (hashStack _root_.BtcVerified.Ripemd160.ripemd160) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) minimal (st.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %buf %err Hpost
  unfold hashStack StackPost
  cases st with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons x rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Herr, #Hbuf, Hd⟩
    subst Herr
    wp_auto
    wp_apply (C.ripemd160 buf (ofU8 x) DFrac.discard) $$ [Hbuf] as -
    · iexact Hbuf
    rw [toU8_ofU8]
    ihave Hsl := slice_array (GF := GF) hash_ptr _ _
      (by simp [_root_.BtcVerified.Ripemd160.ripemd160_length]) $$ hash
    rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) hash_ptr) (W64 20 - W64 0)
        (W64 20 - W64 0) = slice.mk hash_ptr (W64 20) (W64 20) by
      rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
    imod ownSlice_persist $$ Hsl with #Hsl
    wp_apply wpPushByteArray (dstackRef vm) minimal (rest.map ofU8) _ _ $$ [$Hd $Hsl] as Hd
    iapply HΦ
    isplitr
    · ipureintro; rfl
    · iexact Hd

/-- `opcodeRipemd160` refines `OP_RIPEMD160` (`0xa6`) for every flag word,
given the crypto contracts. -/
theorem refines_opcodeRipemd160 (C : ScriptCryptoContracts GF)
    [FuncUnfold txscript.v2.opcodeRipemd160 [] txscript.v2.opcodeRipemd160.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeRipemd160 (· = W8 0xa6) :=
  refines_of_stackHandler I X (stackHandler_opcodeRipemd160 C)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact hashTop_eq_liftStack _ s)

/-- `opcodeSha1` computes `OP_SHA1`'s stack function. -/
theorem stackHandler_opcodeSha1 (C : ScriptCryptoContracts GF)
    [FuncUnfold scriptcrypto.Sha1 [] scriptcrypto.Sha1.impl]
    [FuncUnfold txscript.v2.opcodeSha1 [] txscript.v2.opcodeSha1.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeSha1
      (hashStack _root_.BtcVerified.Sha1.sha1) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) minimal (st.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %buf %err Hpost
  unfold hashStack StackPost
  cases st with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons x rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Herr, #Hbuf, Hd⟩
    subst Herr
    wp_auto
    wp_apply TxscriptCrypto.wpSha1 C buf (ofU8 x) DFrac.discard $$ [$Hbuf] as -
    rw [toU8_ofU8]
    ihave Hsl := slice_array (GF := GF) hash_ptr _ _
      (by simp [_root_.BtcVerified.Sha1.sha1_length]) $$ hash
    rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) hash_ptr) (W64 20 - W64 0)
        (W64 20 - W64 0) = slice.mk hash_ptr (W64 20) (W64 20) by
      rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
    imod ownSlice_persist $$ Hsl with #Hsl
    wp_apply wpPushByteArray (dstackRef vm) minimal (rest.map ofU8) _ _ $$ [$Hd $Hsl] as Hd
    iapply HΦ
    isplitr
    · ipureintro; rfl
    · iexact Hd

/-- `opcodeSha1` refines `OP_SHA1` (`0xa7`) for every flag word, given the
crypto contracts. -/
theorem refines_opcodeSha1 (C : ScriptCryptoContracts GF)
    [FuncUnfold scriptcrypto.Sha1 [] scriptcrypto.Sha1.impl]
    [FuncUnfold txscript.v2.opcodeSha1 [] txscript.v2.opcodeSha1.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeSha1 (· = W8 0xa7) :=
  refines_of_stackHandler I X (stackHandler_opcodeSha1 C)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact hashTop_eq_liftStack _ s)

/-- `opcodeHash160` computes `OP_HASH160`'s stack function. -/
theorem stackHandler_opcodeHash160 (C : ScriptCryptoContracts GF)
    [FuncUnfold scriptcrypto.Hash160 [] scriptcrypto.Hash160.impl]
    [FuncUnfold txscript.v2.opcodeHash160 [] txscript.v2.opcodeHash160.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeHash160
      (hashStack _root_.BtcVerified.Hash160.hash160) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) minimal (st.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %buf %err Hpost
  unfold hashStack StackPost
  cases st with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons x rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Herr, #Hbuf, Hd⟩
    subst Herr
    wp_auto
    wp_apply TxscriptCrypto.wpHash160 C buf (ofU8 x) DFrac.discard $$ [$Hbuf] as -
    rw [toU8_ofU8]
    ihave Hsl := slice_array (GF := GF) hash_ptr _ _
      (by simp [_root_.BtcVerified.Hash160.hash160_length]) $$ hash
    rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) hash_ptr) (W64 20 - W64 0)
        (W64 20 - W64 0) = slice.mk hash_ptr (W64 20) (W64 20) by
      rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
    imod ownSlice_persist $$ Hsl with #Hsl
    wp_apply wpPushByteArray (dstackRef vm) minimal (rest.map ofU8) _ _ $$ [$Hd $Hsl] as Hd
    iapply HΦ
    isplitr
    · ipureintro; rfl
    · iexact Hd

/-- `opcodeHash160` refines `OP_HASH160` (`0xa9`) for every flag word, given
the crypto contracts. -/
theorem refines_opcodeHash160 (C : ScriptCryptoContracts GF)
    [FuncUnfold scriptcrypto.Hash160 [] scriptcrypto.Hash160.impl]
    [FuncUnfold txscript.v2.opcodeHash160 [] txscript.v2.opcodeHash160.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeHash160 (· = W8 0xa9) :=
  refines_of_stackHandler I X (stackHandler_opcodeHash160 C)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact hashTop_eq_liftStack _ s)

/-- `opcodeHash256` computes `OP_HASH256`'s stack function. -/
theorem stackHandler_opcodeHash256 (C : ScriptCryptoContracts GF)
    [FuncUnfold scriptcrypto.Hash256 [] scriptcrypto.Hash256.impl]
    [FuncUnfold chainhash.v2.DoubleHashH [] chainhash.v2.DoubleHashH.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeHash256 [] txscript.v2.opcodeHash256.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeHash256
      (hashStack _root_.BtcVerified.Sha256.sha256d) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) minimal (st.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %buf %err Hpost
  unfold hashStack StackPost
  cases st with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons x rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Herr, #Hbuf, Hd⟩
    subst Herr
    wp_auto
    wp_apply TxscriptCrypto.wpHash256 C buf (ofU8 x) DFrac.discard $$ [$Hbuf] as -
    rw [toU8_ofU8]
    ihave Hsl := slice_array (GF := GF) hash_ptr _ _
      (by simp [_root_.BtcVerified.Sha256.sha256d_length]) $$ hash
    rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) hash_ptr) (W64 32 - W64 0)
        (W64 32 - W64 0) = slice.mk hash_ptr (W64 32) (W64 32) by
      rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
    imod ownSlice_persist $$ Hsl with #Hsl
    wp_apply wpPushByteArray (dstackRef vm) minimal (rest.map ofU8) _ _ $$ [$Hd $Hsl] as Hd
    iapply HΦ
    isplitr
    · ipureintro; rfl
    · iexact Hd

/-- `opcodeHash256` refines `OP_HASH256` (`0xaa`) for every flag word, given
the crypto contracts. -/
theorem refines_opcodeHash256 (C : ScriptCryptoContracts GF)
    [FuncUnfold scriptcrypto.Hash256 [] scriptcrypto.Hash256.impl]
    [FuncUnfold chainhash.v2.DoubleHashH [] chainhash.v2.DoubleHashH.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeHash256 [] txscript.v2.opcodeHash256.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeHash256 (· = W8 0xaa) :=
  refines_of_stackHandler I X (stackHandler_opcodeHash256 C)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact hashTop_eq_liftStack _ s)

end

end TxscriptEngine
end Perennial
