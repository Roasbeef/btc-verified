import Txscript.Crypto.Secp.SchnorrArith

/-!
  # The copies: `Set` and `NewPublicKey`, from their bodies

  dcrd v4.4.1 wrote `FieldVal.Set` and `ModNScalar.Set` as `*f = *val`, a
  struct copy between two memory places that Goose's model check rejects, so
  `SecpArith` and `SecpSchnorrArith` assumed them as contracts. The dcrd fork
  the btcd fork builds against copies through a local (`v := *val; *f = v`),
  which translates; both methods are proved here from their bodies, and with
  them dcrd's `NewPublicKey` (a fresh key whose coordinates are set with
  `FieldVal.Set`) and btcec's `NewPublicKey` (`return secp.NewPublicKey(x, y)`,
  with `PublicKey` a type alias of dcrd's).

  Checked claims:
  * `wpFieldSet`: `FieldVal.Set` meets `FieldSetContract`.
  * `wpScalarSet`: `ModNScalar.Set` meets `ScalarSetContract`.
  * `wpSecpNewPublicKey`, `wpBtcecNewPublicKey`: `NewPublicKey(x, y)` returns
    a fresh key holding the values at `x` and `y`, and gives both back.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.decred.dcrd.dcrec
open TxscriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]

omit [secp256k1.v4.ModNScalar.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
  [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- `f.Set(a)` loads `*a` into a local, stores the local into `*f` and returns
`f`: afterwards `f` holds the value at `a`, which is unchanged. -/
theorem wpFieldSet : FieldSetContract GF := by
  intro f a v0 v dq
  wp_start as ⟨Hf, Ha⟩
  wp_auto
  iapply HΦ
  iframe

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
  [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- `s.Set(a)` loads `*a` into a local, stores the local into `*s` and returns
`s`: afterwards `s` holds the value at `a`, which is unchanged. -/
theorem wpScalarSet : ScalarSetContract GF := by
  intro s a v0 v dq
  wp_start as ⟨Hs, Ha⟩
  wp_auto
  iapply HΦ
  iframe

omit [secp256k1.v4.ModNScalar.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions] in
/-- dcrd's `NewPublicKey(x, y)` returns a pointer to a fresh public key whose
coordinates are the values at `x` and `y`, and leaves both unchanged. -/
theorem wpSecpNewPublicKey
    [FuncUnfold secp256k1.v4.NewPublicKey [] secp256k1.v4.NewPublicKey.impl]
    (x y : Loc) (vx vy : secp256k1.v4.FieldVal) (dqx dqy : DFrac) :
    {{ (x ↦{dqx} vx ∗ y ↦{dqy} vy : IProp GF) }}
      (App (App (Val #(functions secp256k1.v4.NewPublicKey [])) (Val #x)) (Val #y))
    {{ (q : Loc), RET #q; x ↦{dqx} vx ∗ y ↦{dqy} vy ∗
        q ↦ (secp256k1.v4.PublicKey.mk vx vy : secp256k1.v4.PublicKey) }} := by
  wp_start as ⟨Hx, Hy⟩
  wp_auto
  ihave %Hqn := typedPointsto_not_null _ _ _ $$ pubKey
  iStructNamed pubKey
  try wp_auto
  wp_apply (wpFieldSet _ _ _ vx dqx) $$ [$x $Hx] as ⟨x, Hx⟩
  try wp_auto
  wp_apply (wpFieldSet _ _ _ vy dqy) $$ [$y $Hy] as ⟨y, Hy⟩
  try wp_auto
  iapply HΦ
  iframe
  iapply typedPointsto_combine _ _ _ Hqn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

omit [secp256k1.v4.ModNScalar.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions] in
/-- btcec's `NewPublicKey(x, y)`, which returns dcrd's `NewPublicKey(x, y)`,
returns a pointer to a fresh public key whose coordinates are the values at
`x` and `y`, and leaves both unchanged. -/
theorem wpBtcecNewPublicKey
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.NewPublicKey []
      github_com.btcsuite.btcd.btcec.v2.NewPublicKey.impl]
    [FuncUnfold secp256k1.v4.NewPublicKey [] secp256k1.v4.NewPublicKey.impl]
    (x y : Loc) (vx vy : secp256k1.v4.FieldVal) (dqx dqy : DFrac) :
    {{ (x ↦{dqx} vx ∗ y ↦{dqy} vy : IProp GF) }}
      (App (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.NewPublicKey [])) (Val #x))
        (Val #y))
    {{ (q : Loc), RET #q; x ↦{dqx} vx ∗ y ↦{dqy} vy ∗
        q ↦ (secp256k1.v4.PublicKey.mk vx vy : secp256k1.v4.PublicKey) }} := by
  wp_start as ⟨Hx, Hy⟩
  try wp_auto
  wp_apply (wpSecpNewPublicKey x y vx vy dqx dqy) $$ [$Hx $Hy] as %q ⟨Hx, Hy, Hq⟩
  try wp_auto
  iapply HΦ
  iframe

end
end TxscriptSecp
end Perennial
