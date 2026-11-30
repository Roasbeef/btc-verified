import Txscript.Engine.Handler
import TxscriptScriptNum

/-!
  # The MINIMALDATA push check

  Under MINIMALDATA, btcd's `executeOpcode` checks an executed push opcode
  with `checkMinimalDataPush(op, data)` (`engine.go`) before dispatching it.
  The rule models MINIMALDATA as off and has no such check; Bitcoin Core's
  policy check is `CheckMinimalPush` (`interpreter.cpp`). `minimalPush op
  data` is that test: empty data must be pushed with `OP_0`, a single byte
  `1`–`16` with `OP_1`–`OP_16`, the byte `0x81` with `OP_1NEGATE`, data of at
  most 75 bytes with the direct push of its length, then `OP_PUSHDATA1` up
  to 255 bytes and `OP_PUSHDATA2` up to 65535 bytes; longer data passes.

  Checked claims:
  * `wpCheckMinimalDataPush`: on an opcode struct holding `v` and a data
    slice holding `data`, both read-only, `checkMinimalDataPush` returns the
    nil error exactly when `minimalPush` holds of the byte and the data.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine

/-- Bitcoin Core's `CheckMinimalPush`: whether the push opcode `op` is the
shortest encoding of a push of `data` (module header). -/
def minimalPush (op : UInt8) (data : List UInt8) : Bool :=
  let b := (data.headD 0).toNat
  if data.length = 0 then op.toNat == 0
  else if data.length = 1 ∧ 1 ≤ b ∧ b ≤ 16 then op.toNat == 0x50 + b
  else if data.length = 1 ∧ b = 0x81 then op.toNat == 0x4f
  else if data.length ≤ 75 then op.toNat == data.length
  else if data.length ≤ 255 then op.toNat == 0x4c
  else if data.length ≤ 65535 then op.toNat == 0x4d
  else true

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

set_option hygiene false in
/-- Close a leaf of `checkMinimalDataPush` (local to this module). -/
local macro "finish_leaf" : tactic => `(tactic| (
  all_goals try (simp only [txscript.v2.ErrMinimalData]; wp_apply wpScriptError)
  all_goals (iapply HΦ; ipureintro)
  all_goals (
    simp only [c75, c255, c65535, hL] at *
    simp only [minimalPush, toU8, List.map_cons, List.map_nil, List.headD_cons, List.headD_nil,
      List.length_cons, List.length_nil, hu] at *
    simp [interface.mkOk] at *)
  all_goals (try simp only [hl0, hl1] at *)
  all_goals (try split_ifs)
  all_goals bv_omega))

set_option hygiene false in
/-- Load the first byte of a one-byte data slice (local to this module). -/
local macro "load0" : tactic => `(tactic| (
  simp only [hb, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index dataSl _ [b0] DFrac.discard b0 (by decide) $$ [Hd]
  · isplitr
    · iexact Hd
    · ipureintro; rfl
  iintro -
  wp_auto))

/-- On an opcode struct holding `v` and a data slice holding `data`, both
read-only, `checkMinimalDataPush(op, data)` returns the nil error exactly
when `minimalPush` holds of the opcode byte and the data. -/
theorem wpCheckMinimalDataPush
    [FuncUnfold txscript.v2.checkMinimalDataPush [] txscript.v2.checkMinimalDataPush.impl]
    (opp : Loc) (v : w8) (name : GoString) (dataSl : GoSlice) (data : List w8) :
    {{ (ownOpcode opp v name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (Val #(functions txscript.v2.checkMinimalDataPush [])) (Val #opp))
        (Val #dataSl))
    {{ (err : GoInterface), RET #err;
        ⌜err = interface.nil ↔ minimalPush (UInt8.ofBitVec v) (toU8 data) = true⌝ }} := by
  wp_start as ⟨#Hop, #Hd⟩
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hn⟩
  ihave %Hlen := ownSlice_len $$ Hd
  wp_auto
  have hn : data.length = (sint.Z dataSl.len).toNat := Hlen.1
  have hL : sint.Z dataSl.len = (data.length : Int) := by rw [hn]; omega
  have hu : ∀ x : BitVec 8, UInt8.toNat ⟨x⟩ = x.toNat := fun _ => rfl
  have c75 : sint.Z (W64 75) = 75 := rfl
  have c255 : sint.Z (W64 255) = 255 := rfl
  have c65535 : sint.Z (W64 65535) = 65535 := rfl
  rcases data with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · have hl0 : dataSl.len = W64 0 := by simp at hn; word
    have hl1 : ¬ dataSl.len = W64 1 := by rw [hl0]; decide
    iterate 14 (all_goals (first
      | rw [decide_eq_true hl0]
      | rw [decide_eq_false hl1]
      | wp_if_destruct
      | wp_auto
      | skip))
    finish_leaf
  · have hl0 : ¬ dataSl.len = W64 0 := by intro h; rw [h] at hn; simp at hn
    have hl1 : dataSl.len = W64 1 := by simp at hn; word
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z dataSl.len := by
      rw [hl1]; decide
    iterate 16 (all_goals (first
      | rw [decide_eq_false hl0]
      | rw [decide_eq_true hl1]
      | load0
      | wp_if_destruct
      | wp_auto
      | skip))
    finish_leaf
  · have hl0 : ¬ dataSl.len = W64 0 := by intro h; rw [h] at hn; simp at hn
    have hl1 : ¬ dataSl.len = W64 1 := by intro h; rw [h] at hn; simp at hn
    have hLn : dataSl.len.toNat = (b0 :: b1 :: rest).length := by
      have h2 := Hlen.2
      simp only [sint.Z] at hn h2
      rw [hn, BitVec.toInt_eq_toNat_of_msb]
      · omega
      · rw [BitVec.msb_eq_false_iff_two_mul_lt]
        by_contra hc
        rw [BitVec.toInt_eq_toNat_cond] at h2
        split_ifs at h2; omega
    iterate 14 (all_goals (first
      | rw [decide_eq_false hl0]
      | rw [decide_eq_false hl1]
      | wp_if_destruct
      | wp_auto
      | skip))
    finish_leaf

end

end TxscriptEngine
end Perennial
