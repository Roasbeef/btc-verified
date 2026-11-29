import Txscript.Engine.StackOps
import Txscript.Crypto.Hashes

/-!
  # Hash handlers: `OP_SHA256`

  `opcodeSha256` pops `buf`, computes `hash := scriptcrypto.Sha256(buf)` (a
  `[32]byte` value in a local variable) and pushes the slice `hash[:]`. The
  digest is the crypto boundary's: `TxscriptCrypto.wpSha256` derives it
  from `Sum256Contract`, one field of `ScriptCryptoContracts`, which the
  theorem takes as its parameter `C`. The slice aliases the local array, so
  the proof turns the array's points-to into the slice's (`slice_array`, as
  `wpHash160` does) and makes it read-only before pushing; the stack then
  owns it like any other item.

  `OP_SHA1`, `OP_HASH256`, `OP_HASH160` and `OP_RIPEMD160` have the same
  shape (a 20- or 32-byte array; `wpSha1`, `wpHash256`, `wpHash160`, and
  the `Ripemd160` contract); this proof is their template.

  Snapshot bodies unfolded: `opcodeSha256` (`Opcode.lean`),
  `scriptcrypto.Sha256` (`Scriptcrypto.lean`); through the stack triples
  `stack.PopByteArray`, `stack.nipN`, `stack.PushByteArray`, `scriptError`.

  Checked claims:
  * `stackHandler_opcodeSha256`, `refines_opcodeSha256`: `OP_SHA256`
    (`0xa8`) for every flag word, given the crypto contracts.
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
variable [go.Semantics] [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold scriptcrypto.Sha256 [] scriptcrypto.Sha256.impl]

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- `opcodeSha256` computes `OP_SHA256`'s stack function. -/
theorem stackHandler_opcodeSha256 (C : ScriptCryptoContracts GF)
    [FuncUnfold txscript.v2.opcodeSha256 [] txscript.v2.opcodeSha256.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeSha256
      (hashStack _root_.BtcVerified.Sha256.sha256) := by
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
    wp_apply TxscriptCrypto.wpSha256 C buf (ofU8 x) DFrac.discard $$ [$Hbuf] as -
    rw [toU8_ofU8]
    -- `hash[:]` is a slice over the local array holding the digest.
    ihave Hsl := slice_array (GF := GF) hash_ptr _ _
      (by simp [_root_.BtcVerified.Sha256.sha256_length]) $$ hash
    rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) hash_ptr) (W64 32 - W64 0)
        (W64 32 - W64 0) = slice.mk hash_ptr (W64 32) (W64 32) by
      rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
    imod ownSlice_persist $$ Hsl with #Hsl
    wp_apply wpPushByteArray (dstackRef vm) minimal (rest.map ofU8) _ _ $$ [$Hd $Hsl] as Hd
    iapply HΦ
    isplitr
    · ipureintro; rfl
    · iexact Hd

/-- `opcodeSha256` refines `OP_SHA256` (`0xa8`) for every flag word, given the
crypto contracts. -/
theorem refines_opcodeSha256 (C : ScriptCryptoContracts GF)
    [FuncUnfold txscript.v2.opcodeSha256 [] txscript.v2.opcodeSha256.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeSha256 (· = W8 0xa8) :=
  refines_of_stackHandler I X (stackHandler_opcodeSha256 C)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact hashTop_eq_liftStack _ s)

end

end TxscriptEngine
end Perennial
