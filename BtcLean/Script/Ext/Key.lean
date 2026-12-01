import BtcLean.Crypto.Sha256
import BtcLean.Script.Taproot.Tweak

/-!
  # The key `OP_CHECKCONTRACTVERIFY` checks against

  BIP 443 ("Script support for OP_CHECKCONTRACTVERIFY") computes the output
  key of the checked input or output in two steps:

  1. `tweak_embed_data(pk, data)`: with empty `data`, `pk` unchanged;
     otherwise `t = int(sha256(pk ‖ data))` (a plain, untagged SHA-256),
     fail if `t ≥ n`, `P = lift_x(int(pk))` (fail if it does not lift),
     `Q = P + t⋅G`, and the result is `bytes(x(Q))`;
  2. with an empty `taptree`, that key; otherwise, for a 32-byte `taptree`,
     BIP341's `taproot_tweak_pubkey(key, taptree)` (`Taproot.tweakPubKey`);
     any other `taptree` length fails.

  The checked scriptPubKey must be `P2TR(final key) = 0x51 0x20 ‖ key`.
  `embedScalar` is step 1 with the scalar given explicitly and
  `tapScalar` is BIP341's tweak with the scalar given explicitly; both
  exist so that the binding theorem (`Ext.Collision`) can name the scalars.

  As in BIP 443's pseudocode, a key that is used without any tweak is not
  required to lift to a curve point (documented choice; layertree's
  simulator does the same). The point at infinity has no x-only encoding
  and fails.

  `numsKey` is BIP341's provably unspendable `H`, which BIP 443 substitutes
  for an empty `<pk>`. `ccvSpk r m` is the scriptPubKey layertree's CCV tier
  gives a tree output with state root `r` and script tree `m`:
  `pk = NUMS`, `data = r`, `taptree = m`.

  Checked claims:
  * `ccvKey_eq_bind`: the key is the data tweak followed by BIP341's tweak.
  * `tweakPubKey_eq_tapScalar`: BIP341's tweak is `tapScalar` at the
    `TapTweak` hash.
  * `p2trScript_injective`: distinct keys give distinct P2TR scripts.
-/

namespace BtcLean.Script.Ext

open BtcLean.Secp256k1 BtcLean.Secp256k1.Point BtcLean.Script.Taproot

/-- BIP341's NUMS x-only key `H`,
`50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0`. -/
def numsKey : List UInt8 :=
  [0x50, 0x92, 0x9b, 0x74, 0xc1, 0xa0, 0x49, 0x54, 0xb7, 0x8b, 0x4b, 0x60, 0x35, 0xe9,
   0x7a, 0x5e, 0x07, 0x8a, 0x5a, 0x0f, 0x28, 0xec, 0x96, 0xd5, 0x47, 0xbf, 0xee, 0x9a,
   0xce, 0x80, 0x3a, 0xc0]

/-- The NUMS key is 32 bytes. -/
theorem numsKey_length : numsKey.length = 32 := rfl

/-- The x-only key of `lift_x(pk) + t⋅G`; `none` if `t ≥ n`, `pk` does not
lift, or the sum is the point at infinity. -/
def embedScalar (pk : List UInt8) (t : Nat) : Option (List UInt8) :=
  if t < groupOrder then
    match parseXOnly pk with
    | Option.none => Option.none
    | some P =>
      match add P (smul t generator) with
      | infinity => Option.none
      | affine x _ => some (bytesOfNat 32 x)
  else Option.none

/-- BIP 443's untagged data tweak scalar `int(sha256(pk ‖ data))`. -/
def dataTweakScalar (pk data : List UInt8) : Nat := natOfBytes (Sha256.sha256 (pk ++ data))

/-- BIP 443's `tweak_embed_data`: `pk` itself for empty `data`, otherwise
`pk` tweaked by `sha256(pk ‖ data)`. -/
def tweakEmbedData (pk data : List UInt8) : Option (List UInt8) :=
  if data = [] then some pk else embedScalar pk (dataTweakScalar pk data)

/-- BIP341's `taproot_tweak_pubkey` with the tweak scalar given: the parity
and x-only key of `lift_x(key) + t⋅G`. -/
def tapScalar (key : List UInt8) (t : Nat) : Option (Bool × List UInt8) :=
  match parseXOnly key with
  | Option.none => Option.none
  | some P =>
    if t < groupOrder then
      match add P (smul t generator) with
      | infinity => Option.none
      | affine x y => some (y % 2 == 1, bytesOfNat 32 x)
    else Option.none

/-- BIP341's tweak towards a Merkle root is `tapScalar` at the scalar of
the `TapTweak` hash. -/
theorem tweakPubKey_eq_tapScalar (key merkleRoot : List UInt8) :
    tweakPubKey key merkleRoot = tapScalar key (natOfBytes (tapTweak key merkleRoot)) := rfl

/-- BIP 443's final key: the data tweak, then the BIP341 tweak towards a
32-byte `taptree` (none for an empty one; any other length fails). -/
def ccvKey (pk data taptree : List UInt8) : Option (List UInt8) :=
  match tweakEmbedData pk data with
  | Option.none => Option.none
  | some internal =>
    if taptree = [] then some internal
    else if taptree.length = 32 then (tweakPubKey internal taptree).map Prod.snd
    else Option.none

/-- The key `OP_CHECKCONTRACTVERIFY` checks is the composition of BIP 443's
data tweak and BIP341's taptweak. -/
theorem ccvKey_eq_bind (pk data taptree : List UInt8) :
    ccvKey pk data taptree = (tweakEmbedData pk data).bind fun internal =>
      if taptree = [] then some internal
      else if taptree.length = 32 then (tweakPubKey internal taptree).map Prod.snd
      else Option.none := by
  unfold ccvKey
  cases tweakEmbedData pk data <;> rfl

/-- The P2TR scriptPubKey of an x-only output key: `OP_1 <32-byte key>`. -/
def p2trScript (key : List UInt8) : List UInt8 := 0x51 :: 0x20 :: key

/-- Distinct keys give distinct P2TR scripts. -/
theorem p2trScript_injective {a b : List UInt8} (h : p2trScript a = p2trScript b) : a = b := by
  simpa [p2trScript] using h

/-- The scriptPubKey layertree's CCV tier gives a tree with state root `r`
and script-tree Merkle root `m`: `P2TR(taptweak(x(NUMS + sha256(NUMS ‖
r)⋅G), m))`, or `none` when a tweak fails. -/
def ccvSpk (r m : List UInt8) : Option (List UInt8) := (ccvKey numsKey r m).map p2trScript

end BtcLean.Script.Ext
