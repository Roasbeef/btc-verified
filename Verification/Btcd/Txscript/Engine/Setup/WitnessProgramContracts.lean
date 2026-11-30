import Txscript.Engine.Setup.WitnessStack
import Txscript.Taproot.Contracts
import BtcVerified.Script.Spend.WitnessProgram

/-!
  # What the `verifyWitnessProgram` triple assumes

  Beyond the contracts of `WitnessContracts.lean`, the method reaches four
  things the snapshot leaves without a usable body. Each is assumed here as a
  hypothesis (never an `axiom`), stated against a Lean function:

  * `VarIntSerializeSizeContract`: `wire.VarIntSerializeSize(v)` returns
    `goVarIntSize v`, the Lean transcription of its Go source (`common.go`,
    fork commit `520cb47`), which `goVarIntSize_eq` proves is the length of
    the rule's `CompactSize.encode`; `goWitnessSize_eq` lifts that to the
    rule's `witnessSerializedSize`.
  * `GetStackContract`: `getStack(s)` returns a fresh slice of the stack's
    slots, bottom first. The snapshot's body passes the `int32` result of
    `Depth()` to `make` without a conversion, and the Go semantics here has
    a rule for `make` on `int` lengths only, so the body is not unfolded.
  * `BaseLeafVersionContract`: the constant `BaseLeafVersion` (declared in
    `taproot.go`, which the snapshot does not translate) is the leaf version
    of the byte `0xc0`.
  * `LeafVersionEqualsContract`: `==` on two `TapscriptLeafVersion` values
    (an opaque type in the snapshot) compares their bytes.

  Checked claims:
  * `goVarIntSize_eq`: `goVarIntSize n` is the length of
    `CompactSize.encode n` for every `n < 2 ^ 64`.
  * `goWitnessSize_eq`: the Go witness size of a witness with fewer than
    `2 ^ 64` elements, each shorter than `2 ^ 64` bytes, is
    `witnessSerializedSize`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Setup

/-- `wire.VarIntSerializeSize(v)`, transcribed: `1` below `0xfd`, `3` up to
`0xffff`, `5` up to `0xffffffff`, else `9`. -/
def goVarIntSize (v : Nat) : Nat :=
  if v < 0xfd then 1 else if v ≤ 0xffff then 3 else if v ≤ 0xffffffff then 5 else 9

/-- `TxWitness.SerializeSize()`, transcribed: the count's size, then each
element's length size and length. -/
def goWitnessSize (wit : List (List UInt8)) : Nat :=
  goVarIntSize wit.length + (wit.map fun e => goVarIntSize e.length + e.length).sum

/-- `goVarIntSize n` is the length of the rule's `CompactSize.encode n` for
every `n < 2 ^ 64`. -/
theorem goVarIntSize_eq (n : Nat) (hn : n < 2 ^ 64) :
    goVarIntSize n = (_root_.BtcVerified.CompactSize.encode (UInt64.ofNat n)).length := by
  have hv : (UInt64.ofNat n).toNat = n := by
    simpa using hn
  unfold goVarIntSize _root_.BtcVerified.CompactSize.encode
  have e1 : (UInt64.ofNat n < 253) ↔ n < 253 := by rw [UInt64.lt_iff_toNat_lt, hv]; rfl
  have e2 : (UInt64.ofNat n < 2 ^ 16) ↔ n < 2 ^ 16 := by rw [UInt64.lt_iff_toNat_lt, hv]; rfl
  have e3 : (UInt64.ofNat n < 2 ^ 32) ↔ n < 2 ^ 32 := by rw [UInt64.lt_iff_toNat_lt, hv]; rfl
  by_cases h1 : n < 253
  · simp [show n < 0xfd from h1, e1.mpr h1]
  · have h1' : ¬ UInt64.ofNat n < 253 := fun h => h1 (e1.mp h)
    by_cases h2 : n < 2 ^ 16
    · simp [show ¬ n < 0xfd from h1, show n ≤ 0xffff by omega, h1', e2.mpr h2,
        _root_.BtcVerified.CompactSize.encodeFixedWidth_length]
    · have h2' : ¬ UInt64.ofNat n < 2 ^ 16 := fun h => h2 (e2.mp h)
      by_cases h3 : n < 2 ^ 32
      · simp [show ¬ n < 0xfd from h1, show ¬ n ≤ 0xffff by omega, show n ≤ 0xffffffff by omega,
          h1', h2', e3.mpr h3, _root_.BtcVerified.CompactSize.encodeFixedWidth_length]
      · have h3' : ¬ UInt64.ofNat n < 2 ^ 32 := fun h => h3 (e3.mp h)
        simp [show ¬ n < 0xfd from h1, show ¬ n ≤ 0xffff by omega,
          show ¬ n ≤ 0xffffffff by omega, h1', h2', h3',
          _root_.BtcVerified.CompactSize.encodeFixedWidth_length]

/-- The Go witness size of a witness with fewer than `2 ^ 64` elements, each
shorter than `2 ^ 64` bytes, is the rule's `witnessSerializedSize`. -/
theorem goWitnessSize_eq (wit : List (List UInt8)) (hn : wit.length < 2 ^ 64)
    (he : ∀ e ∈ wit, e.length < 2 ^ 64) :
    goWitnessSize wit = _root_.BtcVerified.Script.witnessSerializedSize wit := by
  unfold goWitnessSize _root_.BtcVerified.Script.witnessSerializedSize
  rw [goVarIntSize_eq _ hn]
  congr 1
  congr 1
  apply List.map_congr_left
  intro e hmem
  rw [goVarIntSize_eq _ (he e hmem)]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- `wire.VarIntSerializeSize(v)` returns `goVarIntSize` of the value as an
`int`. -/
def VarIntSerializeSizeContract : Prop :=
  ∀ v : w64,
    {{ (True : IProp GF) }}
      (App (Val #(functions wire.v2.VarIntSerializeSize [])) (Val #v))
    {{ RET #(W64 (goVarIntSize v.toNat)); True }}

variable [txscript.v2.stack.TypeAssumptions]

/-- On a represented stack, `getStack(s)` returns a fresh slice of the
stack's slots, bottom first (the top-first items reversed), and leaves the
stack unchanged. -/
def GetStackContract : Prop :=
  ∀ (s : Loc) (minimal : Bool) (items : List (List w8)),
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val #(functions txscript.v2.getStack [])) (Val #s))
    {{ (out : GoSlice), RET #out; ownStack s minimal items ∗ ownElements out items.reverse }}

variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]

/-- `BaseLeafVersion` is the leaf version of the byte `0xc0`. -/
def BaseLeafVersionContract (T : TxscriptTaproot.TaprootVerifyContracts GF) : Prop :=
  txscript.v2.BaseLeafVersion = #(T.leafOfByte (W8 0xc0))

/-- `==` on two `TapscriptLeafVersion` values compares their bytes. -/
def LeafVersionEqualsContract (T : TxscriptTaproot.TaprootVerifyContracts GF) : Prop :=
  ∀ a b : txscript.v2.TapscriptLeafVersion,
    {{ (True : IProp GF) }}
      (App (Val (GoInstruction (GoOp GoEquals txscript.v2.TapscriptLeafVersion.ty)))
        (Val (PairV #a #b)))
    {{ RET #(decide (T.leafByte a = T.leafByte b)); True }}

end

end Setup
end TxscriptEngine
end Perennial
