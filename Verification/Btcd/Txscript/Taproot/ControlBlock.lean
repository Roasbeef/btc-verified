import Txscript.Taproot.Struct
import Txscript.Taproot.RootHash
import TxscriptScriptNum

/-!
  # `parseControlBlockFields` parses the BIP341 control block

  `parseControlBlockFields(ctrlBlock)` rejects a control block shorter than
  33 bytes, longer than 4129 bytes (`33 + 32 * 128`), or whose length past
  33 is not a multiple of 32, each with a `scriptError`. Otherwise it reads
  the leaf version `ctrlBlock[0] & 0xfe` and the parity bit
  `ctrlBlock[0] & 1`, checks the internal key `ctrlBlock[1:33]` with
  `scriptcrypto.SchnorrPubKeyParse` (returning that function's error if it
  is rejected), and returns the four fields with the inclusion proof
  `ctrlBlock[33:]`.

  The Lean `ControlBlock.parse` checks the layout only; whether the key lifts
  is checked later by `tweakPubKey`. `parseFieldsSpec` is the Lean parse
  followed by that key check, which is what the Go returns nil on.
  `CbRel` relates the returned Go struct to the Lean control block: the leaf
  version's byte, the parity bit, and (as owned slices) the internal key and
  the proof bytes whose `proofNodes` are the Lean path.

  Snapshot bodies unfolded: `parseControlBlockFields`, `scriptError`;
  `SchnorrPubKeyParse` is a trusted leaf (`ScriptCryptoContracts`).

  Checked claims:
  * `validLength_iff_go`: the Lean length rule is the conjunction of the Go's
    three length tests.
  * `parse_path_eq_proofNodes`: a parsed control block's path is
    `proofNodes` of its bytes past the first 33.
  * `wpParseControlBlockFields`: the Go returns the nil error exactly when
    `parseFieldsSpec` succeeds, and then a struct related by `CbRel` to the
    Lean control block, with the two subslices lent out of the input.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptTaproot

open TxscriptCrypto _root_.BtcVerified _root_.BtcVerified.Secp256k1
open _root_.BtcVerified.Btcd.ScriptCrypto
open _root_.BtcVerified.Script.Taproot (ControlBlock)

/-- The Lean control-block parse followed by the check that the internal key
lifts to a curve point: what `parseControlBlockFields` accepts. -/
def parseFieldsSpec (ctrl : List UInt8) : Option ControlBlock :=
  match ControlBlock.parse ctrl with
  | some cb => if (parseXOnly cb.internalKey).isSome then some cb else none
  | none => none

/-- The Lean length rule of a control block is the conjunction of the Go's
three tests: at least 33 bytes, at most 4129, and a multiple of 32 past the
first 33. -/
theorem validLength_iff_go (n : Nat) :
    ControlBlock.ValidLength n ↔ ¬ n < 33 ∧ ¬ 4129 < n ∧ (n - 33) % 32 = 0 := by
  unfold ControlBlock.ValidLength ControlBlock.maxPathLength
  omega

/-- A byte string of an invalid control-block length is rejected by
`parseFieldsSpec`. -/
theorem parseFieldsSpec_eq_none_of_length {ctrl : List UInt8}
    (h : ¬ ControlBlock.ValidLength ctrl.length) : parseFieldsSpec ctrl = none := by
  simp [parseFieldsSpec, ControlBlock.parse, h]

/-- A parsed control block's merkle path is `proofNodes` of its bytes past
the first 33. -/
theorem parse_path_eq_proofNodes {bytes : List UInt8} {cb : ControlBlock}
    (h : ControlBlock.parse bytes = some cb) : cb.path = proofNodes (bytes.drop 33) := by
  unfold ControlBlock.parse at h
  split_ifs at h with hv
  rcases bytes with _ | ⟨first, rest⟩
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [proofNodes, List.drop_succ_cons, List.length_drop, List.length_cons]
    congr 1

/-- A Go byte string `b0 :: rest` of a valid control-block length parses as the
Lean control block with leaf version `b0 & 0xfe`, parity bit `b0 & 1`,
internal key `rest[0:32]` and path `proofNodes` of `rest[32:]`. -/
theorem parse_toU8_cons [GooseExts] (b0 : w8) (rest : List w8)
    (hv : ControlBlock.ValidLength (rest.length + 1)) :
    ControlBlock.parse (toU8 (b0 :: rest)) =
      some { leafVersion := UInt8.ofBitVec b0 &&& 0xfe
             outputKeyOddY := UInt8.ofBitVec b0 &&& 1 == 1
             internalKey := toU8 (rest.take 32)
             path := proofNodes (toU8 (rest.drop 32)) } := by
  have hv' : ControlBlock.ValidLength (toU8 (b0 :: rest)).length := by
    simpa using hv
  have hp : (ControlBlock.parse (toU8 (b0 :: rest))).isSome := by
    unfold ControlBlock.parse; rw [ite_eq_left_of_eq_true _ _ (eq_true hv')]; rfl
  obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.1 hp
  have hpath := parse_path_eq_proofNodes hcb
  rw [hcb]
  unfold ControlBlock.parse at hcb
  rw [ite_eq_left_of_eq_true _ _ (eq_true hv')] at hcb
  simp only [toU8, List.map_cons, Option.some.injEq] at hcb hpath
  subst hcb
  simp only [toU8, List.map_take, List.map_drop, Option.some.injEq]
  simp only [List.drop_succ_cons] at hpath
  rw [hpath]

/-- The Lean leaf-version byte of a Go byte is the Go `b & 0xfe`. -/
theorem ofBitVec_and_fe [GooseExts] (b : w8) :
    UInt8.ofBitVec (b &&& W8 254) = UInt8.ofBitVec b &&& 0xfe := rfl

/-- The Lean parity test of a Go byte is the Go `b & 1 == 1`. -/
theorem decide_and_one [GooseExts] (b : w8) :
    decide (b &&& W8 1 = W8 1) = (UInt8.ofBitVec b &&& 1 == 1) := by
  revert b; decide

/-- For a length `n` with `33 ≤ n < 2 ^ 63` held in a signed word, Go's
`(n - 33) % 32 == 0` (a signed remainder) holds exactly when `(n - 33) % 32 = 0`
on naturals. -/
theorem srem_sub_eq_zero_iff [GooseExts] (x : w64) (n : Nat) (hx : sint.Z x = (n : Int))
    (h33 : 33 ≤ n) (hn : n < 2 ^ 63) :
    BitVec.srem (x - W64 33) (W64 32) = W64 0 ↔ (n - 33) % 32 = 0 := by
  have hxn : x.toNat = n := by
    have := BitVec.toInt_eq_toNat_of_msb (x := x)
    simp only [sint.Z] at hx
    rw [BitVec.toInt_eq_toNat_cond] at hx
    split_ifs at hx with hc <;> omega
  have hsub : (x - W64 33).toNat = n - 33 := by
    rw [BitVec.toNat_sub]
    have : (W64 33).toNat = 33 := by decide
    rw [this, hxn]
    omega
  have hmsb : (x - W64 33).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hsub]; omega
  have h32 : (W64 32).msb = false := by decide
  rw [BitVec.srem_eq, hmsb, h32]
  simp only
  rw [← BitVec.toNat_inj, BitVec.toNat_umod, hsub]
  have : (W64 32).toNat = 32 := by decide
  rw [this]
  have : (W64 0).toNat = 0 := by decide
  rw [this]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [TypedPointsto (GF := GF) txscript.v2.TapscriptLeafVersion]
variable [IntoValTypedUnderlying (GF := GF) txscript.v2.TapscriptLeafVersion
  txscript.v2.TapscriptLeafVersion.underlying]
variable [txscript.v2.controlBlockFields.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]

/-- The Go `controlBlockFields` value `cb` is the Lean control block `lcb`:
the leaf version's byte and the parity bit agree, and (as owned slices) the
internal key holds the Lean key's bytes and the inclusion proof holds bytes
whose `proofNodes` are the Lean path. -/
def CbRel (T : TaprootVerifyContracts GF) (cb : txscript.v2.controlBlockFields)
    (lcb : ControlBlock) (proof : List w8) : Prop :=
  UInt8.ofBitVec (T.leafByte cb.leafVersion') = lcb.leafVersion ∧
    cb.outputKeyYIsOdd' = lcb.outputKeyOddY ∧ proofNodes (toU8 proof) = lcb.path ∧
    proof.length < 2 ^ 63

/-- Given read access to a control-block slice, the translated
`parseControlBlockFields` returns the nil error exactly when the Lean parse
followed by the key check (`parseFieldsSpec`) succeeds. On success the
returned struct is related by `CbRel` to the Lean control block, its
internal-key slice holds the Lean key's bytes and its proof slice the bytes
`CbRel` names, both lent out of the input with a wand that returns it; on
failure the input is given back. -/
theorem wpParseControlBlockFields
    [FuncUnfold txscript.v2.parseControlBlockFields []
      txscript.v2.parseControlBlockFields.impl]
    [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
    (C : ScriptCryptoContracts GF) (T : TaprootVerifyContracts GF)
    (sc : GoSlice) (ctrl : List w8) (dq : DFrac) :
    {{ (sc ↦*{dq} ctrl : IProp GF) }}
      (App (Val #(functions txscript.v2.parseControlBlockFields [])) (Val #sc))
    {{ (cb : txscript.v2.controlBlockFields) (err : GoInterface), RET (PairV #cb #err);
        match parseFieldsSpec (toU8 ctrl) with
        | none => ⌜err ≠ interface.nil⌝ ∗ sc ↦*{dq} ctrl
        | some lcb => ∃ proof : List w8, ⌜err = interface.nil ∧ CbRel T cb lcb proof⌝ ∗
            cb.internalKey' ↦*{dq} ofU8 lcb.internalKey ∗ cb.inclusionProof' ↦*{dq} proof ∗
            (cb.internalKey' ↦*{dq} ofU8 lcb.internalKey -∗
              cb.inclusionProof' ↦*{dq} proof -∗ sc ↦*{dq} ctrl) }} := by
  wp_start as Hc
  ihave %Hlen := ownSlice_len $$ Hc
  ihave %Hwf := ownSlice_wf $$ Hc
  have hl : sint.Z sc.len = (ctrl.length : Int) := by rw [Hlen.1]; word
  have hsp : ctrl.length < 2 ^ 63 := by
    have := sc.len.toInt_lt; simp only [sint.Z] at hl; omega
  have c33 : sint.Z (W64 33) = 33 := by decide
  have c4129 : sint.Z (W64 4129) = 4129 := by decide
  have c0 : sint.Z (W64 0) = 0 := by decide
  rw [T.baseSize, T.maxSize, T.nodeSize]
  wp_auto
  wp_if_destruct
  · have hnone : parseFieldsSpec (toU8 ctrl) = none :=
      parseFieldsSpec_eq_none_of_length (by
        rw [validLength_iff_go, length_toU8]
        have := Hif
        simp only [true_eq_decide_iff, c33] at this
        rw [hl] at this; omega)
    simp only [txscript.v2.ErrControlBlockTooSmall]
    wp_apply wpScriptError
    iapply HΦ
    rw [hnone]
    dsimp only
    iframe
    ipureintro
    simp [interface.mkOk]
  have hge : ¬ ctrl.length < 33 := by
    have := Hif; simp only [true_eq_decide_iff, c33] at this
    rw [hl] at this; omega
  wp_if_destruct
  · have hnone : parseFieldsSpec (toU8 ctrl) = none :=
      parseFieldsSpec_eq_none_of_length (by
        rw [validLength_iff_go, length_toU8]
        have := Hif
        simp only [true_eq_decide_iff, c4129] at this
        rw [hl] at this; omega)
    simp only [txscript.v2.ErrControlBlockTooLarge]
    wp_apply wpScriptError
    iapply HΦ
    rw [hnone]
    dsimp only
    iframe
    ipureintro
    simp [interface.mkOk]
  have hle : ¬ 4129 < ctrl.length := by
    have := Hif; simp only [true_eq_decide_iff, c4129] at this
    rw [hl] at this; omega
  have hmod := srem_sub_eq_zero_iff sc.len ctrl.length hl (by omega) hsp
  wp_if_destruct
  · have hnone : parseFieldsSpec (toU8 ctrl) = none :=
      parseFieldsSpec_eq_none_of_length (by
        rw [validLength_iff_go, length_toU8]
        have hP : ¬ BitVec.srem (sc.len - W64 33) (W64 32) = W64 0 := by
          intro h; rw [decide_eq_true h] at Hif; exact absurd Hif (by decide)
        rw [hmod] at hP
        omega)
    simp only [txscript.v2.ErrControlBlockInvalidLength]
    wp_apply wpScriptError
    iapply HΦ
    rw [hnone]
    dsimp only
    iframe
    ipureintro
    simp [interface.mkOk]
  have hm : (ctrl.length - 33) % 32 = 0 := by
    rw [← hmod]; by_contra h; rw [decide_eq_false h] at Hif; exact Hif rfl
  obtain ⟨b0, rest, hctrl⟩ : ∃ b0 rest, ctrl = b0 :: rest := by
    cases ctrl with
    | nil => simp at hge
    | cons b r => exact ⟨b, r, rfl⟩
  have hv : ControlBlock.ValidLength (rest.length + 1) := by
    rw [validLength_iff_go]; rw [hctrl] at hge hle hm; simp only [List.length_cons] at hge hle hm
    omega
  have hparse := parse_toU8_cons b0 rest hv
  have n1 : sint.nat (W64 1) = 1 := by decide
  have n33 : sint.nat (W64 33) = 33 := by decide
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c0]; omega⟩)]
  wp_apply (wp_load_slice_index sc (sint.Z (W64 0)) ctrl dq b0 (by decide)) $$ [Hc] as Hc
  · iframe Hc; ipureintro; rw [hctrl]; rfl
  rw [← T.val_leafOfByte (b0 &&& W8 254)]
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c0]; omega⟩)]
  wp_apply (wp_load_slice_index sc (sint.Z (W64 0)) ctrl dq b0 (by decide)) $$ [Hc] as Hc
  · iframe Hc; ipureintro; rw [hctrl]; rfl
  wp_if_destruct
  all_goals
    ihave Hodd : (yIsOdd_ptr ↦ decide (b0 &&& W8 1 = W8 1) : IProp GF) $$ [yIsOdd]
    · iExactEq yIsOdd
      first | rw [decide_eq_true Hif] | (rw [decide_eq_false Hif]; rfl)
  all_goals
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
      rw [c33]; rw [hl] at Hwf; omega⟩)]
    icases (ownSlice_slice (W64 1) (W64 33) sc dq ctrl
      ⟨by decide, by decide, by rw [c33, hl]; omega⟩).1 $$ Hc with ⟨Hk0, Hkey, Hrest⟩
    wp_auto
    wp_apply (C.schnorrPubKeyParse _ _ dq) $$ [Hkey] as %err ⟨Hkey, %Herr⟩
    · iexact Hkey
    have hkeyEq : subslice (sint.nat (W64 1)) (sint.nat (W64 33)) ctrl = rest.take 32 := by
      rw [hctrl, n1, n33]; simp [subslice]
    rw [hkeyEq] at Herr
    cases err with
    | ok e =>
      have hno : (parseXOnly (toU8 (rest.take 32))).isSome = false := by
        cases h : (parseXOnly (toU8 (rest.take 32))).isSome
        · rfl
        · exact absurd (Herr.2 h) (by simp)
      wp_auto
      have hnone : parseFieldsSpec (toU8 ctrl) = none := by
        rw [hctrl, parseFieldsSpec, hparse]
        dsimp only
        rw [hno]
        rfl
      iapply HΦ
      rw [hnone]
      dsimp only
      isplitr
      · ipureintro; simp
      · iapply (ownSlice_slice (W64 1) (W64 33) sc dq ctrl
          ⟨by decide, by decide, by rw [c33, hl]; omega⟩).2
        rw [hkeyEq]
        iframe
    | nil =>
      have hyes : (parseXOnly (toU8 (rest.take 32))).isSome = true := Herr.1 rfl
      wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [c33, hl]; omega, Hwf.2⟩)]
      wp_auto
      have hsome : parseFieldsSpec (toU8 ctrl) = some
          { leafVersion := UInt8.ofBitVec b0 &&& 0xfe
            outputKeyOddY := UInt8.ofBitVec b0 &&& 1 == 1
            internalKey := toU8 (rest.take 32)
            path := proofNodes (toU8 (rest.drop 32)) } := by
        rw [hctrl, parseFieldsSpec, hparse]
        dsimp only
        rw [hyes]
        rfl
      have hdrop : List.drop (sint.nat (W64 33)) ctrl = rest.drop 32 := by
        rw [hctrl, n33]; rfl
      iapply HΦ
      rw [hsome]
      dsimp only
      rw [ofU8_toU8, ← hkeyEq]
      iexists (List.drop (sint.nat (W64 33)) ctrl)
      isplitr
      · ipureintro
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · rw [T.leafByte_leafOfByte, ofBitVec_and_fe]
        · exact decide_and_one b0
        · rw [hdrop]
        · rw [List.length_drop]; omega
      iframe
      iintro Hkey Hrest
      iapply (ownSlice_slice (W64 1) (W64 33) sc dq ctrl
        ⟨by decide, by decide, by rw [c33, hl]; omega⟩).2
      iframe

end

end TxscriptTaproot
end Perennial
