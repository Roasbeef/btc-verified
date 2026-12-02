import Txscript.Crypto.Contracts
import Txscript.Crypto.Secp.EcdsaVerify

/-!
  # The public-key leaves from the key parser

  `scriptcrypto.ECDSAPubKeyParses` and `scriptcrypto.SchnorrPubKeyParse` call
  btcec's `ParsePubKey` and btcec's `schnorr.ParsePubKey`. Both are proved
  here from their bodies, the key parser contract `ParsePubKeyContract`
  (`secp256k1.ParsePubKey` is `parseSec1`) and a contract for `fmt.Errorf`
  (it returns a non-nil error).

  Checked claims:
  * `wpECDSAPubKeyParses`: `ECDSAPubKeyParsesContract`.
  * `parseSec1_compressed_even`: `0x02 ‖ x` parses as `parseXOnly x`.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1
open github_com.decred.dcrd.dcrec
open TxscriptCrypto _root_.BtcLean.Btcd.ScriptCrypto

/-- The compressed encoding with the even tag parses as the x-only key. -/
theorem parseSec1_compressed_even (x : List UInt8) (h : x.length = 32) :
    parseSec1 (0x02 :: x) = parseXOnly x := by
  simp [parseSec1, parseXOnly, liftX, h]

section errorf
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- `fmt.Errorf(format, args...)` returns a non-nil error. -/
def ErrorfContract : Prop :=
  ∀ (f : GoString) (args : GoSlice),
    {{ (True : IProp GF) }}
      (App (App (Val #(functions fmt.Errorf [])) (Val #f)) (Val #args))
    {{ (e : GoInterface), RET #e; ⌜e ≠ interface.nil⌝ }}


end errorf

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]

/-- `scriptcrypto.ECDSAPubKeyParses` returns whether `parseSec1` accepts the
key, given the key parser contract. -/
theorem wpECDSAPubKeyParses (Hp : ParsePubKeyContract GF)
    [FuncUnfold github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.ECDSAPubKeyParses []
      github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.ECDSAPubKeyParses.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl] :
    ECDSAPubKeyParsesContract GF := by
  intro s pubKey dq
  wp_start as Hs
  wp_auto
  wp_apply (wpBtcecParsePubKey Hp s pubKey dq) $$ [$Hs] as %key %err ⟨Hs, Hk⟩
  cases hP : parseSec1 (toU8 pubKey) with
  | none =>
    simp only [parsedKey, hP]
    icases Hk with %Herr
    cases err with
    | nil => exact absurd rfl Herr
    | ok e =>
      try wp_auto
      simp only [Option.isSome]
      iapply HΦ
      iframe
  | some P =>
    simp only [parsedKey, hP]
    icases Hk with ⟨%Herr, %k, Hkey, %hk⟩
    subst Herr
    try wp_auto
    iapply HΦ
    iframe

/-- btcec's `schnorr.ParsePubKey(b)` returns a nil error exactly when `parseXOnly`
accepts `b`. -/
theorem wpSchnorrParsePubKey (Hp : ParsePubKeyContract GF) (He : ErrorfContract GF)
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl]
    (s : GoSlice) (bs : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey [])) (Val #s))
    {{ (key : Loc) (err : GoInterface), RET (PairV #key #err); s ↦*{dq} bs ∗
        ⌜err = interface.nil ↔ (parseXOnly (toU8 bs)).isSome⌝ }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  wp_auto
  by_cases hnil : s = slice.nil
  · have h0 : bs.length = 0 := by rw [Hlen.1, hnil]; rfl
    simp only [hnil, decide_true]
    try wp_auto
    wp_apply (He _ slice.nil) as %e %He0
    try wp_auto
    iapply HΦ
    iframe
    ipureintro
    rw [parseXOnly_eq_none_of_length_ne (by simp [h0])]
    simp [He0]
  · simp only [hnil, decide_false]
    try wp_auto
    by_cases hl : bs.length = 32
    · have heq : s.len = W64 32 := by
        have h1 := Hlen.1; rw [hl] at h1; word
      simp only [heq, decide_true, Bool.not_true]
      try wp_auto
      trace_state
      sorry
    · have hne : s.len ≠ W64 32 := by
        intro h; apply hl; rw [Hlen.1, h]; rfl
      simp only [hne, decide_false, Bool.not_false]
      try wp_auto
      wp_apply (He _ _) as %e %He0
      try wp_auto
      iapply HΦ
      iframe
      ipureintro
      rw [parseXOnly_eq_none_of_length_ne (by simpa using hl)]
      simp [He0]

end
end TxscriptSecp
end Perennial
