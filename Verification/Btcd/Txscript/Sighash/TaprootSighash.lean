import Txscript.Sighash.TaprootOpts

/-!
  # The BIP341/BIP342 signature hash

  `calcTaprootSignatureHashRaw(sigHashes, hType, tx, idx, prevOuts, opts...)`
  applies its options to the default options, checks the hash type and the
  index, serializes BIP341's `0x00 ‖ SigMsg ‖ ext` into a `bytes.Buffer`
  (reading the BIP341 sub-hashes from the cache, `sigHashesV1`, and under
  `SIGHASH_ANYONECANPAY` the signed input's spent output from `prevOuts`),
  and returns the `TapSighash` tagged hash of the buffer.

  The triple is stated against the Lean `Sighash.taproot` with the annex and
  extension the options describe (`applyTapOpts`): where the Lean rule
  returns a hash, the Go function returns its 32 bytes and `nil`; where it
  returns `none`, the Go function returns the error of the first failed
  check, in Go's order: `errInvalidTaprootSigHashType` for an invalid hash
  type, `errSigHashInputIndex` for an index past the last input,
  `errSigHashSingleNoOutput` for `SIGHASH_SINGLE` without an output at the
  index.

  Named preconditions: the index is not negative, the hash type fits in a
  byte (the engine reads it from one), the spent outputs `spent` have one
  entry per input, and `prevOuts` holds the signed input's spent output at
  the index.

  The fork returns the script error `ErrMissingPrevOut` (code `82` since
  fork commit `9c971df`, which adds a code before it) where the
  hash type reads the cache and `sigHashes` is `nil`, or reads `prevOuts[idx]`
  (`SIGHASH_ANYONECANPAY`) and the entry is missing or `nil`.
  `wpCalcTaprootSignatureHashRaw_any` drops the two last preconditions: the
  cache may be `nil` and the entries need not be resolved. Where what the
  hash type reads is present, or an earlier check fails (`TapReady`), the
  post is the one above; otherwise the error is `ErrMissingPrevOut`.

  Checked claims:
  * `wpCalcTaprootSignatureHashRaw_any`: as just stated.
  * `wpCalcTaprootSignatureHashRaw`: as above, a corollary.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash
noncomputable section

open TxscriptCrypto _root_.BtcLean _root_.BtcLean.Serialize

/-- The UTF-8 bytes of the tag `"TapSighash"` (`chainhash.TagTapSighash`). -/
def tapSighashTag : List UInt8 := "TapSighash".toUTF8.toList

/-- The bytes BIP341 commits to for the annex: `sha_annex` of it, or nothing. -/
def annexBytes : Option (List UInt8) → List UInt8
  | some a => Script.Sighash.Taproot.shaAnnex a
  | none => []

/-- The error `calcTaprootSignatureHashRaw` returns where the Lean rule has no
signature hash: the first failed check in Go's order. -/
def taprootError [GooseExts] (body : TxBody) (index : Nat) (hashType : UInt8)
    (errType errIndex errSingle : GoInterface) : GoInterface :=
  if Script.Sighash.Taproot.isValidHashType hashType = false then errType
  else if body.inputs.val.length ≤ index then errIndex
  else errSingle

/-- **What `calcTaprootSignatureHashRaw` reads is present**, or an earlier
check fails: the hash type is invalid, or the index names no input, or the
cache `sh` is not `nil` when the hash type reads it (not
`SIGHASH_ANYONECANPAY`, or neither `SIGHASH_NONE` nor `SIGHASH_SINGLE`) and
the signed input's previous output is resolved under
`SIGHASH_ANYONECANPAY`. -/
def TapReady (sh : Loc) (outs : List (Option TxOut)) (n idx : Nat) (ht : UInt8) : Prop :=
  Script.Sighash.Taproot.isValidHashType ht = false ∨ n ≤ idx ∨
    (((Script.Sighash.Taproot.anyoneCanPay ht = false ∨
        (Script.Sighash.Taproot.isNone ht || Script.Sighash.Taproot.isSingle ht) = false) →
        sh ≠ null) ∧
      (Script.Sighash.Taproot.anyoneCanPay ht = true → ∃ o, outs[idx]? = some (some o)))

/-- Every 32-bit word below 256 is `BitVec.ofNat 32` of its value. -/
theorem w32_eq_ofNat (h : BitVec 32) : h = BitVec.ofNat 32 h.toNat := by
  simp

set_option maxRecDepth 20000 in
/-- Below 256, Go's `hType&SigHashAnyOneCanPay == SigHashAnyOneCanPay` is the
Lean `anyoneCanPay` of the byte. -/
theorem acp_iff_aux [GooseExts] : ∀ n : Nat, n < 256 →
    (decide (BitVec.ofNat 32 n &&& W32 128 = W32 128) =
      Script.Sighash.Taproot.anyoneCanPay (UInt8.ofNat n)) := by
  decide

set_option maxRecDepth 20000 in
/-- Below 256, Go's `hType&SigHashSingle == SigHashSingle` is the Lean `isSingle`
of the byte. -/
theorem single3_iff_aux [GooseExts] : ∀ n : Nat, n < 256 →
    (decide (BitVec.ofNat 32 n &&& BitVec.ofInt 32 3 = W32 3) =
      Script.Sighash.Taproot.isSingle (UInt8.ofNat n)) := by
  decide

set_option maxRecDepth 20000 in
/-- Below 256, Go's `hType&SigHashSingle == SigHashNone` is the Lean `isNone` of
the byte. -/
theorem none2_iff_aux [GooseExts] : ∀ n : Nat, n < 256 →
    (decide (BitVec.ofNat 32 n &&& BitVec.ofInt 32 3 = W32 2) =
      Script.Sighash.Taproot.isNone (UInt8.ofNat n)) := by
  decide

set_option maxRecDepth 20000 in
/-- For a valid Taproot hash type, Go's `hType&sigHashMask == SigHashSingle` is the
Lean `isSingle` of the byte. -/
theorem single31_iff_aux [GooseExts] : ∀ n : Nat, n < 256 →
    Script.Sighash.Taproot.isValidHashType (UInt8.ofNat n) = true →
    (decide (BitVec.ofNat 32 n &&& W32 31 = W32 3) =
      Script.Sighash.Taproot.isSingle (UInt8.ofNat n)) := by
  decide

set_option maxRecDepth 20000 in
/-- Below 256, Go's `byte(hType)` is the Lean byte. -/
theorem byte_eq_aux [GooseExts] : ∀ n : Nat, n < 256 →
    W8 (uint.Z (BitVec.ofNat 32 n)) = (UInt8.ofNat n).toBitVec := by
  decide

/-- Go's `uint32(i)` of a non-negative `int` is the Lean `UInt32.ofNat` of it. -/
theorem uint32_ofBitVec_W32 [GooseExts] (z : Int) (hz : 0 ≤ z) :
    UInt32.ofBitVec (W32 z) = UInt32.ofNat z.toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  simp only [Int.toNat_natCast]
  apply UInt32.toBitVec_inj.mp
  simp [W32, BitVec.ofInt_natCast]
  rfl

/-- Applying one more option applies its update to the options so far. -/
theorem applyTapOpts_take_succ [GooseExts] (fs : List (GoFunc × (TapOpts → TapOpts))) (k : Nat)
    (hk : k < fs.length) :
    applyTapOpts (fs.take (k + 1)) = fs[k].2 (applyTapOpts (fs.take k)) := by
  unfold applyTapOpts
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.foldl_append]
  rfl

attribute [-instance] go.SliceSemantics.composite_literal_slice

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]
variable [hash.Hash.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

open Classical in
/-- With a cache `sh` that is `nil` or holds the BIP341 sub-hashes of `tx` and
`spent`, a represented transaction, previous-output entries whose resolved
entry at the index (when it names an input) is the spent output, option
closures `fs`, the initialized package variables, a non-negative index, a
hash type below 256 and one spent output per input:
where `TapReady` holds, `calcTaprootSignatureHashRaw` returns the bytes of the
Lean `Sighash.taproot` and `nil` where that is defined, and otherwise the
error `taprootError` names; where it fails, it returns the script error
`ErrMissingPrevOut`. -/
theorem wpCalcTaprootSignatureHashRaw_any
    [FuncUnfold txscript.v2.calcTaprootSignatureHashRaw []
      txscript.v2.calcTaprootSignatureHashRaw.impl]
    [FuncUnfold txscript.v2.defaultTaprootSighashOptions []
      txscript.v2.defaultTaprootSighashOptions.impl]
    [FuncUnfold txscript.v2.isValidTaprootSigHash [] txscript.v2.isValidTaprootSigHash.impl]
    [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
    [FuncUnfold wire.v2.WriteOutPoint [] wire.v2.WriteOutPoint.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (sh : Loc) (hType : w32)
    (m : Loc) (tx : Tx) (idx : w64) (sl : GoSlice) (outs : List (Option TxOut))
    (spent : List TxOut) (optsl : GoSlice) (fs : List (GoFunc × (TapOpts → TapOpts)))
    (le : encoding.binary.littleEndian) (errType errIndex errSingle : GoInterface)
    (stag : GoSlice)
    (hidx : 0 ≤ sint.Z idx) (hht : hType.toNat < 256)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hag : (sint.Z idx).toNat < tx.body.inputs.val.length → ∀ o,
      outs[(sint.Z idx).toNat]? = some (some o) → spent[(sint.Z idx).toNat]? = some o) :
    {{ ((⌜sh = null⌝ ∨ sigHashesV1 sh tx.body spent) ∗ ownMsgTx m tx ∗ ownPrevOuts sl outs ∗
        optsl ↦*□ fs.map Prod.fst ∗ ([∗list] f ∈ fs, tapOptSpec f.1 f.2) ∗
        globalAddr encoding.binary.LittleEndian ↦□ le ∗
        globalAddr txscript.v2.errInvalidTaprootSigHashType ↦□ errType ∗
        globalAddr txscript.v2.errSigHashInputIndex ↦□ errIndex ∗
        globalAddr txscript.v2.errSigHashSingleNoOutput ↦□ errSingle ∗
        globalAddr chainhash.v2.TagTapSighash ↦□ stag ∗ stag ↦*□ ofU8 tapSighashTag : IProp GF) }}
      (App (App (App (App (App (App (Val #(functions txscript.v2.calcTaprootSignatureHashRaw []))
        (Val #sh)) (Val #hType)) (Val #m)) (Val #idx)) (Val #sl)) (Val #optsl))
    {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err);
        if TapReady sh outs tx.body.inputs.val.length (sint.Z idx).toNat
            (UInt8.ofNat hType.toNat) then
          match Script.Sighash.taproot spent tx (sint.Z idx).toNat (UInt8.ofNat hType.toNat)
              (applyTapOpts fs).annex (applyTapOpts fs).ext with
          | some h => ⌜err = interface.nil⌝ ∗ r ↦* ofU8 h.bytes
          | none => ⌜err = taprootError tx.body (sint.Z idx).toNat (UInt8.ofNat hType.toNat)
              errType errIndex errSingle⌝
        else ⌜∃ d, err = interface.mkOk txscript.v2.Error.ty
          #(txscript.v2.Error.mk (W64 82) d)⌝ }} := by
  wp_start as ⟨#Hsh, Htx, Hprev, #Hopts, Hfs, #Hle, #HeT, #HeI, #HeS, #Htag, #Htags⟩
  wp_auto
  wp_apply wpDefaultTaprootSighashOptions as %o Ho
  ihave %Hfslen := ownSlice_len $$ Hopts
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ opts with #opts
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ prevOuts with #prevOuts
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ idx with #idx
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ tx with #tx
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ hType with #hType
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ sigHashes with #sigHashes
  wp_join (iprop(ownTapOpts o (applyTapOpts fs))) at next with [Ho Hfs i sigHashOpt] as Ho
  · ihave HI : iprop(∃ (n : w64) (cur : GoFunc),
        "i" ∷ i_ptr ↦ n ∗ "sigHashOpt" ∷ sigHashOpt_ptr ↦ cur ∗
        "Ho" ∷ ownTapOpts o (applyTapOpts (fs.take (sint.Z n).toNat)) ∗
        "Hfs" ∷ ([∗list] f ∈ fs.drop (sint.Z n).toNat, tapOptSpec f.1 f.2) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z optsl.len⌝) $$ [i sigHashOpt Ho Hfs]
    · iexists (W64 0), (zero_val GoFunc)
      simp only [show sint.Z (W64 0) = 0 from rfl, Int.toNat_zero, List.take_zero,
        List.drop_zero, applyTapOpts, List.foldl_nil]
      iframe
      ipureintro
      word
    wp_for HI
    by_cases live : sint.Z n < sint.Z optsl.len
    · rw [decide_eq_true live]
      simp only [ite_true]
      wp_auto
      have hk : (sint.Z n).toNat < fs.length := by
        simp only [List.length_map] at Hfslen; word
      rw [ite_eq_left ⟨Hn.1, live⟩]
      wp_apply wp_load_slice_index optsl (sint.Z n) (fs.map Prod.fst) DFrac.discard
        (fs[(sint.Z n).toNat]).1 Hn.1 $$ [] as -
      · iframe Hopts; ipureintro; simp [hk]
      rw [List.drop_eq_getElem_cons hk]
      icases Hfs with ⟨Hf, Hfs⟩
      unfold tapOptSpec
      wp_apply Hf $$ [Ho] as Ho
      · iexact Ho
      wp_for_post
      iexists (n + W64 1), (fs[(sint.Z n).toNat]).1
      have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
      rw [advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
        applyTapOpts_take_succ fs _ hk]
      iframe
      ipureintro; word
    · rw [decide_eq_false live]
      simp only [Bool.false_eq_true, ite_false]
      have hend : fs.length ≤ (sint.Z n).toNat := by
        simp only [List.length_map] at Hfslen; word
      rw [List.take_of_length_le hend]
      iframe
  let ht := UInt8.ofNat hType.toNat
  wp_apply (wpIsValidTaprootSigHash hType hht) $$ []
  by_cases hvalid : Script.Sighash.Taproot.isValidHashType ht = true
  swap
  · rw [Bool.not_eq_true] at hvalid
    rw [hvalid]
    wp_auto
    iapply HΦ
    have hR : TapReady sh outs tx.body.inputs.val.length (sint.Z idx).toNat
      (UInt8.ofNat hType.toNat) := Or.inl hvalid
    simp only [hR, ↓reduceIte]
    rw [Script.Sighash.Taproot.taproot_eq_none_of_isValidHashType_eq_false _ _ _ _ _ hvalid]
    ipureintro
    simp [taprootError, ht, hvalid]
  rw [hvalid]
  wp_auto
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %otxs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %Hlen := ownSlice_len $$ Hins
  wp_auto
  by_cases hin : (sint.Z idx).toNat < tx.body.inputs.val.length
  swap
  · have hlt : sint.Z (v.TxIn'.len - W64 1) < sint.Z idx := by
      have : ins.length = tx.body.inputs.val.length := Hrel.2.2.1
      word
    rw [decide_eq_true hlt]
    wp_auto
    iapply HΦ
    have hR : TapReady sh outs tx.body.inputs.val.length (sint.Z idx).toNat
        (UInt8.ofNat hType.toNat) :=
      Or.inr (Or.inl (by omega))
    simp only [hR, ↓reduceIte]
    rw [Script.Sighash.Taproot.taproot_eq_none_of_length_le_index _ _ _ _ (by omega)]
    ipureintro
    simp [taprootError, ht, hvalid, show tx.body.inputs.val.length ≤ (sint.Z idx).toNat by omega]
  have hlt : ¬ sint.Z (v.TxIn'.len - W64 1) < sint.Z idx := by
    have : ins.length = tx.body.inputs.val.length := Hrel.2.2.1
    word
  rw [decide_eq_false hlt]
  wp_auto
  ihave Hbuf := ownBuffer_new sigMsg_ptr $$ sigMsg
  ihave #Hw := buffer_writeSpec K.bufferWrite sigMsg_ptr
  wp_apply (K.bufferWriteByte sigMsg_ptr [] (W8 0)) $$ [Hbuf] as Hbuf
  · iframe
  wp_apply (K.bufferWriteByte sigMsg_ptr _ _) $$ [Hbuf] as Hbuf
  · iframe
  wp_apply (K.binaryWrite ⟨go.GoType.PointerType bytes.Buffer.ty, #sigMsg_ptr⟩
    (ownBuffer GF sigMsg_ptr) _ le _ _ (BinaryWriteData.int32 v.Version')) $$ [Hbuf] as Hbuf
  · iframe Hw Hbuf
  wp_apply (K.binaryWrite ⟨go.GoType.PointerType bytes.Buffer.ty, #sigMsg_ptr⟩
    (ownBuffer GF sigMsg_ptr) _ le _ _ (BinaryWriteData.uint32 v.LockTime')) $$ [Hbuf] as Hbuf
  · iframe Hw Hbuf
  have hacpEq : decide (hType &&& W32 128 = W32 128) =
      Script.Sighash.Taproot.anyoneCanPay ht := by
    have := acp_iff_aux hType.toNat hht; rwa [← w32_eq_ofNat] at this
  have hsingleEq : decide (hType &&& W32 3 = W32 3) = Script.Sighash.Taproot.isSingle ht := by
    have := single3_iff_aux hType.toNat hht; rwa [← w32_eq_ofNat] at this
  have hnoneEq : decide (hType &&& W32 3 = W32 2) = Script.Sighash.Taproot.isNone ht := by
    have := none2_iff_aux hType.toNat hht; rwa [← w32_eq_ofNat] at this
  have hsingle31Eq : decide (hType &&& W32 31 = W32 3) = Script.Sighash.Taproot.isSingle ht := by
    have := single31_iff_aux hType.toNat hht hvalid; rwa [← w32_eq_ofNat] at this
  have hbyte : W8 (uint.Z hType) = ht.toBitVec := by
    have := byte_eq_aux hType.toNat hht; rwa [← w32_eq_ofNat] at this
  have hl : ∀ (l : List UInt8), l.length = 32 → (ofU8 l).length < 2 ^ 63 := by
    intro l hl; simp [ofU8, hl]
  rw [hacpEq]
  generalize hB0 : ([] ++ [W8 0] ++ [W8 (uint.Z hType)] ++
    ofU8 (Codec.encode (UInt32.ofBitVec v.Version')) ++
    ofU8 (Codec.encode (UInt32.ofBitVec v.LockTime'))) = B0
  let inputs := Script.Sighash.inputCommitments tx.body
  generalize hacp : Script.Sighash.Taproot.anyoneCanPay ht = acp
  wp_join (Q := fun v => iprop((⌜v = executeVal⌝ ∗ «$res0_ptr» ↦ slice.nil ∗
      «$res1_ptr» ↦ (interface.nil : GoInterface) ∗ ownBuffer GF sigMsg_ptr (B0 ++ ofU8
      (if acp then []
       else Script.Sighash.Taproot.shaPrevouts inputs ++ Script.Sighash.Taproot.shaAmounts spent ++
         Script.Sighash.Taproot.shaScriptPubKeys spent ++
         Script.Sighash.Taproot.shaSequences inputs)) ∗ ⌜acp = false → sh ≠ null⌝) ∨
      (⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ slice.nil ∗
        (∃ d : GoString, «$res1_ptr» ↦
          (interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk (W64 82) d))) ∗
        ⌜¬ TapReady sh outs tx.body.inputs.val.length (sint.Z idx).toNat
          (UInt8.ofNat hType.toNat)⌝))) at (if: _ then _ else _)
    with [Hbuf «$res0» «$res1»]
  · cases acp
    · simp only [Bool.not_false]
      wp_auto
      icases Hsh with (%hn | Hv1)
      · rw [decide_eq_true hn]
        wp_auto
        simp only [txscript.v2.ErrMissingPrevOut]
        wp_apply wpScriptError
        iright
        isplitr
        · try (ipureintro; first | rfl | trivial)
        iframe
        ipureintro
        rintro (h | h | ⟨h1, -⟩)
        · exact absurd (hvalid.symm.trans h) (by decide)
        · omega
        · exact h1 (Or.inl hacp) hn
      unfold sigHashesV1
      icases Hv1 with ⟨%Hshnn, %tap, #Htap, %Htapv⟩
      ihave ⟨#T0, #T1, -, #T3, #T4⟩ := TaprootSigHashMidState_fields _ tap _ $$ Htap
      ihave #T0s := slice_array_dq (GF := GF) _ 32 _ DFrac.discard
        (by rw [Htapv.1]; exact hl _ (Sha256.sha256_length _)) $$ T0
      ihave #T1s := slice_array_dq (GF := GF) _ 32 _ DFrac.discard
        (by rw [Htapv.2.1]; exact hl _ (Sha256.sha256_length _)) $$ T1
      ihave #T3s := slice_array_dq (GF := GF) _ 32 _ DFrac.discard
        (by rw [Htapv.2.2.2.2]; exact hl _ (Sha256.sha256_length _)) $$ T3
      ihave #T4s := slice_array_dq (GF := GF) _ 32 _ DFrac.discard
        (by rw [Htapv.2.2.2.1]; exact hl _ (Sha256.sha256_length _)) $$ T4
      rw [decide_eq_false Hshnn]
      wp_auto
      rw [slice_full_array]
      wp_apply (K.bufferWrite sigMsg_ptr _ _ DFrac.discard _) $$ [Hbuf] as ⟨Hbuf, -⟩
      · iframe; iexact T0s
      rw [slice_full_array]
      wp_apply (K.bufferWrite sigMsg_ptr _ _ DFrac.discard _) $$ [Hbuf] as ⟨Hbuf, -⟩
      · iframe; iexact T4s
      rw [slice_full_array]
      wp_apply (K.bufferWrite sigMsg_ptr _ _ DFrac.discard _) $$ [Hbuf] as ⟨Hbuf, -⟩
      · iframe; iexact T3s
      rw [slice_full_array]
      wp_apply (K.bufferWrite sigMsg_ptr _ _ DFrac.discard _) $$ [Hbuf] as ⟨Hbuf, -⟩
      · iframe; iexact T1s
      have e : B0 ++ ofU8 (if false = true then [] else
          Script.Sighash.Taproot.shaPrevouts inputs ++ Script.Sighash.Taproot.shaAmounts spent ++
            Script.Sighash.Taproot.shaScriptPubKeys spent ++
            Script.Sighash.Taproot.shaSequences inputs) =
          B0 ++ tap.HashPrevOutsV1'.arr ++ tap.HashInputAmountsV1'.arr ++
            tap.HashInputScriptsV1'.arr ++ tap.HashSequenceV1'.arr := by
        rw [Htapv.1, Htapv.2.1, Htapv.2.2.2.1, Htapv.2.2.2.2]
        simp [inputs, ofU8, List.map_append, List.append_assoc]
      rw [e]
      ileft
      wp_join_done
      iframe
      ipureintro; intro _; exact Hshnn
    · simp only [Bool.not_true]
      wp_auto
      rw [ite_eq_left trivial, show ofU8 [] = ([] : List w8) from rfl, List.append_nil]
      ileft
      wp_join_done
      iframe
      ipureintro; intro h; cases h
  iintro HQ
  icases HQ with (⟨%Hv, «$res0», «$res1», Hbuf, %Hc1⟩ | ⟨%Hv, «$res0», ⟨%d, «$res1»⟩, %Hnr⟩)
  rotate_left
  · subst Hv
    wp_auto
    iapply HΦ
    simp only [Hnr, ↓reduceIte]
    ipureintro
    exact ⟨d, rfl⟩
  subst Hv
  try wp_auto
  simp only [txscript.v2.SigHashSingle, txscript.v2.SigHashNone]
  rw [hsingleEq]
  generalize hB1 : B0 ++ ofU8 (if acp = true then [] else
    Script.Sighash.Taproot.shaPrevouts inputs ++ Script.Sighash.Taproot.shaAmounts spent ++
      Script.Sighash.Taproot.shaScriptPubKeys spent ++
      Script.Sighash.Taproot.shaSequences inputs) = B1
  generalize hsg : Script.Sighash.Taproot.isSingle ht = sg
  generalize hnn : Script.Sighash.Taproot.isNone ht = nn
  wp_join (Q := fun v => iprop((⌜v = executeVal⌝ ∗ «$res0_ptr» ↦ slice.nil ∗
      «$res1_ptr» ↦ (interface.nil : GoInterface) ∗ ownBuffer GF sigMsg_ptr (B1 ++ ofU8
      (if nn || sg then [] else Script.Sighash.Taproot.shaOutputs tx.body.outputs.val)) ∗
      ⌜(nn || sg) = false → sh ≠ null⌝) ∨
      (⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ slice.nil ∗
        (∃ d : GoString, «$res1_ptr» ↦
          (interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk (W64 82) d))) ∗
        ⌜¬ TapReady sh outs tx.body.inputs.val.length (sint.Z idx).toNat
          (UInt8.ofNat hType.toNat)⌝)))
    at (if: _ then _ else _) with [Hbuf «$res0» «$res1»]
  · cases sg
    · simp only [Bool.not_false]
      wp_auto
      rw [hnoneEq, hnn]
      cases nn
      · simp only [Bool.not_false]
        wp_auto
        icases Hsh with (%hn | Hv1)
        · rw [decide_eq_true hn]
          wp_auto
          simp only [txscript.v2.ErrMissingPrevOut]
          wp_apply wpScriptError
          iright
          isplitr
          · try (ipureintro; first | rfl | trivial)
          iframe
          ipureintro
          rintro (h | h | ⟨h1, -⟩)
          · exact absurd (hvalid.symm.trans h) (by decide)
          · omega
          · exact h1 (Or.inr (show (Script.Sighash.Taproot.isNone ht ||
              Script.Sighash.Taproot.isSingle ht) = false by rw [hnn, hsg])) hn
        unfold sigHashesV1
        icases Hv1 with ⟨%Hshnn, %tap, #Htap, %Htapv⟩
        ihave ⟨-, -, #T2, -, -⟩ := TaprootSigHashMidState_fields _ tap _ $$ Htap
        ihave #T2s := slice_array_dq (GF := GF) _ 32 _ DFrac.discard
          (by rw [Htapv.2.2.1]; exact hl _ (Sha256.sha256_length _)) $$ T2
        rw [decide_eq_false Hshnn]
        wp_auto
        rw [slice_full_array]
        wp_apply (K.bufferWrite sigMsg_ptr _ _ DFrac.discard _) $$ [Hbuf] as ⟨Hbuf, -⟩
        · iframe; iexact T2s
        rw [Htapv.2.2.1]
        ileft
        wp_join_done
        iframe
        ipureintro; intro _; exact Hshnn
      · simp only [Bool.not_true]
        wp_auto
        rw [ite_eq_left (by simp), show ofU8 [] = ([] : List w8) from rfl, List.append_nil]
        ileft
        wp_join_done
        iframe
        ipureintro; intro h; simp at h
    · simp only [Bool.not_true]
      wp_auto
      rw [ite_eq_left (by simp), show ofU8 [] = ([] : List w8) from rfl, List.append_nil]
      ileft
      wp_join_done
      iframe
      ipureintro; intro h; simp at h
  iintro HQ
  icases HQ with (⟨%Hv, «$res0», «$res1», Hbuf, %Hc2⟩ | ⟨%Hv, «$res0», ⟨%d, «$res1»⟩, %Hnr⟩)
  rotate_left
  · subst Hv
    wp_auto
    iapply HΦ
    simp only [Hnr, ↓reduceIte]
    ipureintro
    exact ⟨d, rfl⟩
  subst Hv
  try wp_auto
  have hk : (sint.Z idx).toNat < ins.length := by have := Hrel.2.2.1; omega
  obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z idx).toNat]? = some p :=
    ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨inp, hinp⟩ : ∃ inp, tx.body.inputs.val[(sint.Z idx).toNat]? = some inp :=
    ⟨_, List.getElem?_eq_getElem hin⟩
  obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[(sint.Z idx).toNat]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by rw [Tx.length_witnesses]; exact hin)⟩
  ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
    (i := (sint.Z idx).toNat) (x := (p, inp, w))
    (by simp [List.getElem?_zip_eq_some, hp, hinp, hw]) $$ Hinputs
  unfold ownTxIn
  icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
  simp only at Hvi
  ihave ⟨#Hprevf, #HsigF, #HwitF, #Hseq⟩ := TxIn_fields p vi _ $$ Hp
  have hidx' : sint.Z idx < sint.Z v.TxIn'.len := by
    have : ins.length = tx.body.inputs.val.length := Hrel.2.2.1
    word
  rw [ite_eq_left (show 0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z v.TxIn'.len from ⟨hidx, hidx'⟩)]
  wp_apply wp_load_slice_index v.TxIn' (sint.Z idx) ins DFrac.discard p hidx $$ [] as -
  · iframe Hins; ipureintro; exact hp
  generalize hO : applyTapOpts fs = O
  obtain ⟨an, ex⟩ := O
  unfold ownTapOpts
  icases Ho with ⟨%ov, Hov, #Ha, #He⟩
  ihave %hA : ⌜(!decide (ov.annexHash' = slice.nil)) = an.isSome⌝ $$ [] 
  · cases an with
    | none => simp only [annexRel]; icases Ha with %h; ipureintro; simp [h]
    | some a => simp only [annexRel]; icases Ha with ⟨%h, -⟩; ipureintro; simp [h]
  ihave %hE : ⌜ov.extFlag' * W8 2 = ((if ex.isSome then 1 else 0 : UInt8) * 2).toBitVec⌝ $$ []
  · cases ex with
    | none => simp only [extRel]; icases He with %h; ipureintro; simp [h]
    | some e => simp only [extRel]; icases He with ⟨%h, -⟩; ipureintro; simp [h.1]
  wp_auto
  rw [hA, hE]
  generalize hai : an.isSome = ai
  let extU8 : UInt8 := if ex.isSome then 1 else 0
  wp_join (iprop(∃ st : w8, "spendType" ∷ spendType_ptr ↦ st ∗
      "%Hst" ∷ ⌜st = (extU8 * 2 + (if ai then 1 else 0)).toBitVec⌝))
    with [spendType] as ⟨%st, spendType, %Hst⟩
  · iexists _
    iframe
    ipureintro
    simp [extU8]
  · iexists _
    iframe
    ipureintro
    rfl
  wp_apply (K.bufferWriteByte sigMsg_ptr _ _) $$ [Hbuf] as Hbuf
  · iframe
  rw [hacpEq, hacp]
  have hlenS : (sint.Z idx).toNat < spent.length := by omega
  obtain ⟨so, hso⟩ : ∃ so, spent[(sint.Z idx).toNat]? = some so :=
    ⟨_, List.getElem?_eq_getElem hlenS⟩
  unfold ownPrevOuts
  icases Hprev with ⟨%ps, #Hps, %Hpslen, #Hpouts⟩
  ihave %Hplen := ownSlice_len $$ Hps
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ input with #input
  generalize hB2 : B1 ++ ofU8 (if (nn || sg) = true then [] else
    Script.Sighash.Taproot.shaOutputs tx.body.outputs.val) ++ [st] = B2
  wp_join (Q := fun v => iprop((⌜v = executeVal⌝ ∗ «$res0_ptr» ↦ slice.nil ∗
      «$res1_ptr» ↦ (interface.nil : GoInterface) ∗
      ownBuffer GF sigMsg_ptr (B2 ++ ofU8 (if acp then
      Codec.encode inp.prevout ++ Codec.encode so.value ++ Codec.encode so.scriptPubKey ++
        Codec.encode inp.sequence
      else Codec.encode (UInt32.ofNat (sint.Z idx).toNat))) ∗
      (∃ e : GoInterface, err_ptr ↦ e) ∗
      ⌜acp = true → ∃ o, outs[(sint.Z idx).toNat]? = some (some o)⌝) ∨
      (⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ slice.nil ∗
        (∃ d : GoString, «$res1_ptr» ↦
          (interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk (W64 82) d))) ∗
        ⌜¬ TapReady sh outs tx.body.inputs.val.length (sint.Z idx).toNat
          (UInt8.ofNat hType.toNat)⌝)))
    at (if: _ then _ else _) with [Hbuf err «$res0» «$res1»]
  · cases acp
    · wp_auto
      wp_apply (K.binaryWrite ⟨go.GoType.PointerType bytes.Buffer.ty, #sigMsg_ptr⟩
        (ownBuffer GF sigMsg_ptr) _ le _ _ (BinaryWriteData.uint32 (W32 (sint.Z idx)))) $$ [Hbuf]
        as Hbuf
      · iframe Hw Hbuf
      rw [ite_eq_right (by simp), uint32_ofBitVec_W32 _ hidx]
      ileft
      wp_join_done
      iframe
      ipureintro; intro h; cases h
    · wp_auto
      wp_apply (wpWriteOutPoint K ⟨go.GoType.PointerType bytes.Buffer.ty, #sigMsg_ptr⟩
        (ownBuffer GF sigMsg_ptr) _ (W32 0) (W32 0) _ vi.PreviousOutPoint' inp.prevout
        DFrac.discard Hvi.1) $$ [Hbuf] as ⟨Hbuf, -⟩
      · iframe Hw Hbuf; iexact Hprevf
      have hnr : ¬ (∃ o, outs[(sint.Z idx).toNat]? = some (some o)) →
          ¬ TapReady sh outs tx.body.inputs.val.length (sint.Z idx).toNat
            (UInt8.ofNat hType.toNat) := by
        intro hno
        rintro (h | h | ⟨-, h2⟩)
        · exact absurd (hvalid.symm.trans h) (by decide)
        · omega
        · exact hno (h2 hacp)
      by_cases hsl0 : sint.Z sl.len ≤ sint.Z idx
      · -- No entry at the index: the guard returns `ErrMissingPrevOut`.
        rw [decide_eq_true hsl0]
        wp_auto
        simp only [txscript.v2.ErrMissingPrevOut]
        wp_apply wpScriptError
        iright
        isplitr
        · try (ipureintro; first | rfl | trivial)
        iframe
        ipureintro
        apply hnr
        rintro ⟨o, ho⟩
        have := (List.getElem?_eq_some_iff.mp ho).1
        rw [← Hpslen] at this
        word
      have hsl : sint.Z idx < sint.Z sl.len := by omega
      have hq' : (sint.Z idx).toNat < ps.length := by word
      obtain ⟨q, hq⟩ : ∃ q, ps[(sint.Z idx).toNat]? = some q := ⟨_, List.getElem?_eq_getElem hq'⟩
      obtain ⟨eo, heo⟩ : ∃ eo, outs[(sint.Z idx).toNat]? = some eo :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [decide_eq_false (show ¬ sint.Z sl.len ≤ sint.Z idx by omega)]
      wp_auto
      rw [ite_eq_left (show 0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z sl.len from ⟨hidx, hsl⟩)]
      wp_apply wp_load_slice_index sl (sint.Z idx) ps DFrac.discard q hidx $$ [] as -
      · iframe Hps; ipureintro; exact hq
      rcases eo with _ | so'
      · -- An unresolved entry: the guard returns `ErrMissingPrevOut`.
        ihave #Hq := BigSepL.bigSepL_lookup (Φ := fun _ x => (prevOutEntry (GF := GF) x.1 x.2))
          (i := (sint.Z idx).toNat) (x := (q, none))
          (by simp [List.getElem?_zip_eq_some, hq, heo]) $$ Hpouts
        simp only [prevOutEntry]
        icases Hq with %Hqn
        rw [decide_eq_true Hqn]
        wp_auto
        simp only [txscript.v2.ErrMissingPrevOut]
        wp_apply wpScriptError
        iright
        isplitr
        · try (ipureintro; first | rfl | trivial)
        iframe
        ipureintro
        apply hnr
        rintro ⟨o, ho⟩
        rw [heo] at ho; cases ho
      have hso' : so = so' := by
        have := hag hin so' heo
        rw [hso] at this
        exact Option.some.inj this
      subst hso'
      ihave #Hq := BigSepL.bigSepL_lookup (Φ := fun _ x => (prevOutEntry (GF := GF) x.1 x.2))
        (i := (sint.Z idx).toNat) (x := (q, some so))
        (by simp [List.getElem?_zip_eq_some, hq, heo]) $$ Hpouts
      ihave %Hqn := prevOutEntry_nil_iff q (some so) $$ Hq
      have Hqnn : q ≠ null := fun h => Option.some_ne_none so (Hqn.mp h)
      simp only [prevOutEntry]
      rw [decide_eq_false Hqnn]
      wp_auto
      rw [ite_eq_left (show 0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z sl.len from ⟨hidx, hsl⟩)]
      wp_apply wp_load_slice_index sl (sint.Z idx) ps DFrac.discard q hidx $$ [] as -
      · iframe Hps; ipureintro; exact hq
      wp_apply (wpWriteTxOut K ⟨go.GoType.PointerType bytes.Buffer.ty, #sigMsg_ptr⟩
        (ownBuffer GF sigMsg_ptr) _ (W32 0) (W32 0) q so DFrac.discard) $$ [Hbuf] as ⟨Hbuf, -⟩
      · rw [show txOutAt (GF := GF) DFrac.discard q so = ownTxOut q so from rfl]
        iframe Hw Hbuf; iexact Hq
      wp_apply (K.binaryWrite ⟨go.GoType.PointerType bytes.Buffer.ty, #sigMsg_ptr⟩
        (ownBuffer GF sigMsg_ptr) _ le _ _ (BinaryWriteData.uint32 vi.Sequence')) $$ [Hbuf] as Hbuf
      · iframe Hw Hbuf
      have e3 : B2 ++ ofU8 (Codec.encode inp.prevout) ++ ofU8 (Codec.encode so) ++
          ofU8 (Codec.encode (UInt32.ofBitVec vi.Sequence')) = B2 ++ ofU8 (if true = true then
            Codec.encode inp.prevout ++ Codec.encode so.value ++ Codec.encode so.scriptPubKey ++
              Codec.encode inp.sequence
          else Codec.encode (UInt32.ofNat (sint.Z idx).toNat)) := by
        rw [Hvi.2, encode_txOut]
        simp [ofU8, List.map_append, List.append_assoc]
      rw [show ({ toBitVec := vi.Sequence' } : UInt32) = UInt32.ofBitVec vi.Sequence' from rfl, e3]
      ileft
      wp_join_done
      iframe
      ipureintro; intro _; exact ⟨so, heo⟩
  iintro HQ
  icases HQ with (⟨%Hv, «$res0», «$res1», Hbuf, ⟨%e, err⟩, %Hc3⟩ |
    ⟨%Hv, «$res0», ⟨%d, «$res1»⟩, %Hnr⟩)
  rotate_left
  · subst Hv
    wp_auto
    iapply HΦ
    simp only [Hnr, ↓reduceIte]
    ipureintro
    exact ⟨d, rfl⟩
  subst Hv
  try wp_auto
  have hReady : TapReady sh outs tx.body.inputs.val.length (sint.Z idx).toNat
      (UInt8.ofNat hType.toNat) := by
    refine Or.inr (Or.inr ⟨fun h => ?_, fun h => Hc3 (hacp.symm.trans h)⟩)
    rcases h with h | h
    · exact Hc1 (hacp.symm.trans h)
    · exact Hc2 (by rw [← hnn, ← hsg]; exact h)
  generalize hB3 : B2 ++ ofU8 (if acp = true then
      Codec.encode inp.prevout ++ Codec.encode so.value ++ Codec.encode so.scriptPubKey ++
        Codec.encode inp.sequence
      else Codec.encode (UInt32.ofNat (sint.Z idx).toNat)) = B3
  wp_join (iprop(ownBuffer GF sigMsg_ptr (B3 ++ ofU8 (annexBytes an)) ∗ o ↦ ov))
    at (if: _ then _ else _) with [Hbuf Hov] as ⟨Hbuf, Hov⟩
  · cases an with
    | none =>
      simp only [Option.isSome_none] at hai
      subst hai
      wp_auto
      rw [show annexBytes none = [] from rfl, show ofU8 [] = ([] : List w8) from rfl,
        List.append_nil]
      wp_join_done
    | some a =>
      simp only [Option.isSome_some] at hai
      subst hai
      simp only [annexRel]
      icases Ha with ⟨%hann, #Hann⟩
      wp_auto
      wp_apply (K.bufferWrite sigMsg_ptr _ _ DFrac.discard _) $$ [Hbuf] as ⟨Hbuf, -⟩
      · iframe; iexact Hann
      wp_join_done
  rw [hsingle31Eq, hsg]
  ihave %HlenO := ownSlice_len $$ Houts
  by_cases herr : sg = true ∧ tx.body.outputs.val.length ≤ (sint.Z idx).toNat
  · obtain ⟨rfl, hle⟩ := herr
    wp_auto
    have hge : sint.Z v.TxOut'.len ≤ sint.Z idx := by have := Hrel.2.2.2; word
    rw [decide_eq_true hge]
    wp_auto
    iapply HΦ
    simp only [hReady, ↓reduceIte]
    rw [Script.Sighash.Taproot.taproot_eq_none_of_single_of_length_le _ _ _ hsg hle]
    ipureintro
    simp [taprootError, ht, hvalid, show ¬ tx.body.inputs.val.length ≤ (sint.Z idx).toNat by omega]
  generalize hB4 : B3 ++ ofU8 (annexBytes an) = B4
  wp_join (iprop(ownBuffer GF sigMsg_ptr (B4 ++ ofU8 (if sg then
      Script.Sighash.Taproot.shaSingleOutput tx.body.outputs.val (sint.Z idx).toNat else []))))
    at (if: _ then _ else _) with [Hbuf] as Hbuf
  · cases sg
    · wp_auto
      rw [ite_eq_right (by simp), show ofU8 [] = ([] : List w8) from rfl, List.append_nil]
      wp_join_done
    · have hout : (sint.Z idx).toNat < tx.body.outputs.val.length := by
        simp only [_root_.true_and, not_le] at herr; exact herr
      wp_auto
      have hlt' : ¬ sint.Z v.TxOut'.len ≤ sint.Z idx := by have := Hrel.2.2.2; word
      rw [decide_eq_false hlt']
      wp_auto
      have hNew := K.sha256New
      unfold Sha256NewContract at hNew
      wp_apply hNew as %ii ⟨Hd, #Hdw⟩
      obtain ⟨q2, hq2⟩ : ∃ q2, otxs[(sint.Z idx).toNat]? = some q2 :=
        ⟨_, List.getElem?_eq_getElem (by have := Hrel.2.2.2; omega)⟩
      obtain ⟨o2, ho2⟩ : ∃ o2, tx.body.outputs.val[(sint.Z idx).toNat]? = some o2 :=
        ⟨_, List.getElem?_eq_getElem hout⟩
      ihave #Ho2 := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxOut (GF := GF) x.1 x.2))
        (i := (sint.Z idx).toNat) (x := (q2, o2))
        (by simp [List.getElem?_zip_eq_some, hq2, ho2]) $$ Houtputs
      have hidxO : sint.Z idx < sint.Z v.TxOut'.len := by have := Hrel.2.2.2; word
      rw [ite_eq_left (show 0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z v.TxOut'.len from ⟨hidx, hidxO⟩)]
      wp_apply wp_load_slice_index v.TxOut' (sint.Z idx) otxs DFrac.discard q2 hidx $$ [] as -
      · iframe Houts; ipureintro; exact hq2
      wp_apply (wpWriteTxOut K ii (K.digest ii) [] (W32 0) (W32 0) q2 o2 DFrac.discard) $$ [Hd]
        as ⟨Hd, -⟩
      · rw [show txOutAt (GF := GF) DFrac.discard q2 o2 = ownTxOut q2 o2 from rfl]
        iframe Hdw Hd; iexact Ho2
      wp_apply (K.digestSumNil ii _) $$ [Hd] as %r ⟨Hr, -⟩
      · iframe
      wp_apply (K.bufferWrite sigMsg_ptr _ r (DFrac.own 1) _) $$ [Hbuf Hr] as ⟨Hbuf, -⟩
      · iframe
      simp only [ite_true, Script.Sighash.Taproot.shaSingleOutput, ho2, List.nil_append, toU8_ofU8]
      wp_join_done
  ihave Hopts' : ownTapOpts o ⟨an, ex⟩ $$ [Hov]
  · unfold ownTapOpts
    iexists ov
    iframe
    isplitr
    · iexact Ha
    iexact He
  wp_apply (wpWriteDigestExtensions K ⟨go.GoType.PointerType bytes.Buffer.ty, #sigMsg_ptr⟩
    (ownBuffer GF sigMsg_ptr) _ o ⟨an, ex⟩ le) $$ [Hbuf Hopts'] as ⟨Hbuf, -⟩
  · iframe Hw Hbuf Hopts' Hle
  wp_apply (K.bufferBytes sigMsg_ptr _) $$ [Hbuf] as %bsl ⟨Hbs, -⟩
  · iframe
  wp_apply wp_slice_literal [bsl]
  isplitr
  · ipureintro; rfl
  iintro %single ⟨Hsingle, -⟩
  wp_auto
  wp_apply (C.chainhashTaggedHash stag _ (ofU8 tapSighashTag) [bsl] [_] DFrac.discard
    (DFrac.own 1) (DFrac.own 1) rfl) $$ [Hsingle Hbs] as %ph ⟨Hph, -, -, -⟩
  · simp only [List.zip_cons_cons, List.zip_nil_right]
    iframe
    isplitr
    · iexact Htags
    iapply BigSepL.bigSepL_nil.2
    itrivial
  ihave Hr := slice_array (GF := GF) ph 32 _
    (by simp [ofU8, Btcd.ScriptCrypto.taggedHashBytes, Sha256.sha256_length]) $$ Hph
  rw [slice_full_array]
  iapply HΦ
  simp only [hReady, ↓reduceIte]
  have hdef : Script.Sighash.Taproot.MessageDefined tx.body spent (sint.Z idx).toNat ht := by
    refine ⟨hvalid, hspent, fun hs => ?_⟩
    rw [hsg] at hs
    subst hs
    simp only [_root_.true_and, not_le] at herr
    exact herr
  have hinput : (Script.Sighash.inputCommitments tx.body)[(sint.Z idx).toNat]? =
      some (inp.prevout, inp.sequence) := by
    rw [Script.Sighash.inputCommitments_getElem?, hinp]; rfl
  have key := Script.Sighash.Taproot.taproot_eq_some an ex hdef hinput hso
  have key' : (Script.Sighash.taproot spent tx (sint.Z idx).toNat (UInt8.ofNat hType.toNat)
      an ex).map Hash256.bytes = some (Secp256k1.taggedHash "TapSighash" (0x00 :: (ht ::
        Script.Sighash.Taproot.sigMsgFields tx.body spent (sint.Z idx).toNat
          (inp.prevout, inp.sequence) so ht an (if ex.isSome then 1 else 0) ++ extBytes ex))) := by
    rw [key]; cases ex <;> rfl
  rcases e : Script.Sighash.taproot spent tx (sint.Z idx).toNat (UInt8.ofNat hType.toNat) an ex
    with _ | h
  · rw [e] at key'; simp at key'
  rw [e] at key'
  simp only [Option.map_some, Option.some.injEq] at key'
  simp only
  isplitr
  · ipureintro; trivial
  rw [key']
  subst hB4 hB3 hB2 hB1 hB0
  have hmsg : toU8 [[] ++ [W8 0] ++ [W8 (uint.Z hType)] ++
      ofU8 (Codec.encode (UInt32.ofBitVec v.Version')) ++
      ofU8 (Codec.encode (UInt32.ofBitVec v.LockTime')) ++
      ofU8 (if acp = true then [] else
        Script.Sighash.Taproot.shaPrevouts inputs ++ Script.Sighash.Taproot.shaAmounts spent ++
          Script.Sighash.Taproot.shaScriptPubKeys spent ++
          Script.Sighash.Taproot.shaSequences inputs) ++
      ofU8 (if (nn || sg) = true then [] else
        Script.Sighash.Taproot.shaOutputs tx.body.outputs.val) ++ [st] ++
      ofU8 (if acp = true then
        Codec.encode inp.prevout ++ Codec.encode so.value ++ Codec.encode so.scriptPubKey ++
          Codec.encode inp.sequence
        else Codec.encode (UInt32.ofNat (sint.Z idx).toNat)) ++
      ofU8 (annexBytes an) ++
      ofU8 (if sg = true then
        Script.Sighash.Taproot.shaSingleOutput tx.body.outputs.val (sint.Z idx).toNat else []) ++
      ofU8 (extBytes ex)].flatten =
      0x00 :: (ht :: Script.Sighash.Taproot.sigMsgFields tx.body spent (sint.Z idx).toNat
        (inp.prevout, inp.sequence) so ht an (if ex.isSome then 1 else 0) ++ extBytes ex) := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append,
      List.map_append, List.map_cons, List.map_nil, toU8_ofU8]
    simp only [Script.Sighash.Taproot.sigMsgFields]
    rw [hacp, hsg, hnn, Hst, ← hai, hbyte, Hrel.1, Hrel.2.1]
    simp only [inputs, extU8, List.append_assoc, List.cons_append, List.nil_append]
    cases an <;> rfl
  rw [← hmsg, Btcd.ScriptCrypto.taggedHash_eq_taggedHashBytes,
    show "TapSighash".toUTF8.toList = toU8 (ofU8 tapSighashTag) by rw [toU8_ofU8]; rfl]
  iexact Hr

/-- With a cache holding the BIP341 sub-hashes of `tx` and `spent`, a
represented transaction, previous outputs holding the signed input's spent
output, option closures `fs` (each with its update), the initialized package
variables, a non-negative index, a hash type below 256 and one spent output
per input, `calcTaprootSignatureHashRaw` returns the bytes of the Lean
`Sighash.taproot` (with the annex and extension the options describe) and
`nil` where that is defined, and otherwise the error `taprootError` names. -/
theorem wpCalcTaprootSignatureHashRaw
    [FuncUnfold txscript.v2.calcTaprootSignatureHashRaw []
      txscript.v2.calcTaprootSignatureHashRaw.impl]
    [FuncUnfold txscript.v2.defaultTaprootSighashOptions []
      txscript.v2.defaultTaprootSighashOptions.impl]
    [FuncUnfold txscript.v2.isValidTaprootSigHash [] txscript.v2.isValidTaprootSigHash.impl]
    [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
    [FuncUnfold wire.v2.WriteOutPoint [] wire.v2.WriteOutPoint.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (sh : Loc) (hType : w32)
    (m : Loc) (tx : Tx) (idx : w64) (sl : GoSlice) (outs : List (Option TxOut))
    (spent : List TxOut) (optsl : GoSlice) (fs : List (GoFunc × (TapOpts → TapOpts)))
    (le : encoding.binary.littleEndian) (errType errIndex errSingle : GoInterface)
    (stag : GoSlice)
    (hidx : 0 ≤ sint.Z idx) (hht : hType.toNat < 256)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hprev : ∀ o, spent[(sint.Z idx).toNat]? = some o → outs[(sint.Z idx).toNat]? = some (some o)) :
    {{ (sigHashesV1 sh tx.body spent ∗ ownMsgTx m tx ∗ ownPrevOuts sl outs ∗
        optsl ↦*□ fs.map Prod.fst ∗ ([∗list] f ∈ fs, tapOptSpec f.1 f.2) ∗
        globalAddr encoding.binary.LittleEndian ↦□ le ∗
        globalAddr txscript.v2.errInvalidTaprootSigHashType ↦□ errType ∗
        globalAddr txscript.v2.errSigHashInputIndex ↦□ errIndex ∗
        globalAddr txscript.v2.errSigHashSingleNoOutput ↦□ errSingle ∗
        globalAddr chainhash.v2.TagTapSighash ↦□ stag ∗ stag ↦*□ ofU8 tapSighashTag : IProp GF) }}
      (App (App (App (App (App (App (Val #(functions txscript.v2.calcTaprootSignatureHashRaw []))
        (Val #sh)) (Val #hType)) (Val #m)) (Val #idx)) (Val #sl)) (Val #optsl))
    {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err);
        match Script.Sighash.taproot spent tx (sint.Z idx).toNat (UInt8.ofNat hType.toNat)
            (applyTapOpts fs).annex (applyTapOpts fs).ext with
        | some h => ⌜err = interface.nil⌝ ∗ r ↦* ofU8 h.bytes
        | none => ⌜err = taprootError tx.body (sint.Z idx).toNat (UInt8.ofNat hType.toNat)
            errType errIndex errSingle⌝ }} := by
  iintro %Φ ⟨#Hsh, Hrest⟩ HΦ
  ihave %Hshnn : ⌜sh ≠ null⌝ $$ []
  · unfold sigHashesV1; icases Hsh with ⟨%h, -⟩; ipureintro; exact h
  have hag : (sint.Z idx).toNat < tx.body.inputs.val.length → ∀ o,
      outs[(sint.Z idx).toNat]? = some (some o) → spent[(sint.Z idx).toNat]? = some o := by
    intro hi o ho
    obtain ⟨so, hso⟩ : ∃ so, spent[(sint.Z idx).toNat]? = some so :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [hprev so hso] at ho
    cases ho
    exact hso
  iapply (wpCalcTaprootSignatureHashRaw_any C K sh hType m tx idx sl outs spent optsl fs le
    errType errIndex errSingle stag hidx hht hspent hag) $$ [Hrest]
  · isplitl []
    · iright; iexact Hsh
    iexact Hrest
  have hR : TapReady sh outs tx.body.inputs.val.length (sint.Z idx).toNat
      (UInt8.ofNat hType.toNat) := by
    by_cases hi : (sint.Z idx).toNat < tx.body.inputs.val.length
    · obtain ⟨so, hso⟩ : ∃ so, spent[(sint.Z idx).toNat]? = some so :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact Or.inr (Or.inr ⟨fun _ => Hshnn, fun _ => ⟨so, hprev so hso⟩⟩)
    · exact Or.inr (Or.inl (by omega))
  simp only [hR, ↓reduceIte]
  inext
  iintro %r %err Hpost
  iapply HΦ $$ Hpost

end
end
end TxscriptSighash
end Perennial
