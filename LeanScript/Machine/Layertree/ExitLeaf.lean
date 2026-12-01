import LeanScript.Machine.Layertree.ExitAuth
import LeanScript.Machine.Layertree.LeafJoin
import LeanScript.Machine.Layertree.Level
import LeanScript.Machine.Layertree.Final
import LeanScript.XRun
import LeanScript.XLeafSpec

/-!
  # The depth-2 `EXIT_1` leaf, proved against the extended interpreter

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  layertree's CCV0 `EXIT_1` script for a dense tree of depth 2 is the
  composition of its macros: `midExitAuth`, `ccv0Pay 1`, `midLeafJoin`,
  the leaf's tagged hash and the accumulators' set-up (`exitHead`), two
  `midLevel`s, `ccv0CheckOld` and `ccv0FinalMode`. Each macro has a
  soundness and a completeness lemma over a general state; this module
  runs them in sequence.

  `ExitAccepts` is the leaf's meaning, over its 37 stack items: the
  authorisation (`AuthChecks`), output 1 (`PayChecks`), the leaf record
  (`LeafFields`), both levels (`LevelChecks`), the old root and amount
  against the spent coin, and the new root: either the empty tree's
  `E_2` (terminal) or output 0's commitment with the new amount. The
  roots are `exitOldRoot`, `exitNewRoot`.

  Checked claims:
  * `exit1Tokens_eq`: the script is the macros' concatenation.
  * `head_sound`, `head_complete`: the leaf hash and the accumulators.
  * `exit_sound`: an accepting run of the leaf satisfies `ExitAccepts`
    with the log it returns.
  * `exit_complete`: `ExitAccepts` makes the run return the log.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext LeanScript

local notation "L" => ExtOpcodes.layertree

variable {v : TxView} {ctx : Context} {s sf : XState} {ts : List Token}

/-- The leaf's tagged hash and the accumulators' set-up. -/
def exitHead : List Token :=
  [⟨64, leafPrefix⟩, ⟨0x7c, []⟩, ⟨0x7e, []⟩, ⟨0xa8, []⟩, ⟨0x6c, []⟩, ⟨64, nodePrefix⟩, ⟨0x7b, []⟩,
   ⟨0x7b, []⟩, ⟨32, List.replicate 32 0⟩, ⟨0, []⟩]

/-- The depth-2 `EXIT_1` script is its macros in sequence. -/
theorem exit1Tokens_eq : exit1Tokens 2 emptyHash2 =
    exitAuth ++ (pay 1 ++ (leafJoin ++ (exitHead ++ (level ++ (level ++
      (checkOld ++ final emptyHash2)))))) := by
  decide +kernel

theorem encode_zero : ScriptNum.encode ((0 : Nat) : Int) = [] := by decide +kernel

theorem leafPrefix_length : leafPrefix.length = 64 := by decide +kernel

theorem nodePrefix_length : nodePrefix.length = 64 := by decide +kernel

theorem emptyHash2_length : emptyHash2.length = 32 := by decide +kernel

set_option maxHeartbeats 1000000 in
-- The macro is followed token by token.
/-- **The leaf hash and the accumulators' set-up, soundness.** A successful run
through the tokens went on with `0 E_0 an H_leaf(rec) nodePrefix …`. -/
theorem head_sound (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {rec an : List UInt8} {R A : List (List UInt8)}
    (hs : s.core.stack = rec :: R) (ha : s.core.altStack = an :: A)
    (h : xrunTokens L v ctx (exitHead ++ ts) s = .ok sf) :
    xrunTokens L v ctx ts
      (xmk s (ScriptNum.encode ((0 : Nat) : Int) :: List.replicate 32 0 :: an ::
        Sha256.sha256 (leafPrefix ++ rec) :: nodePrefix :: R) A s.core.conditions 10) = .ok sf := by
  rw [exitHead] at h
  simp only [List.cons_append, List.nil_append] at h
  obtain ⟨-, h⟩ := xrun_xok h (by rw [xstep_pushData (by decide) (by simp [leafPrefix_length]) hv
    hexec, hs, ha]) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_swap hv (by exact hexec) rfl) hh
  obtain ⟨-, -, h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by exact hexec) (by exact hh)
    rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_sha256 hv (by exact hexec)) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_fromAlt hv (by exact hexec) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by simp [nodePrefix_length]) hv
    (by exact hexec)) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_rot hv (by exact hexec) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_rot hv (by exact hexec) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by simp) hv (by exact hexec)) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_zero hv (by exact hexec)) hh
  rw [encode_zero]
  exact h

set_option maxHeartbeats 1000000 in
-- The macro is followed token by token.
/-- **The leaf hash and the accumulators' set-up, completeness.** With a
record of at most 456 bytes the run goes on with `0 E_0 an H_leaf(rec)
nodePrefix …`. -/
theorem head_complete (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {rec an : List UInt8} {R A : List (List UInt8)}
    (hs : s.core.stack = rec :: R) (ha : s.core.altStack = an :: A) (hrec : rec.length ≤ 456)
    (hroom : R.length + A.length + 8 ≤ 1000) :
    xrunTokens L v ctx (exitHead ++ ts) s =
      xrunTokens L v ctx ts
        (xmk s (ScriptNum.encode ((0 : Nat) : Int) :: List.replicate 32 0 :: an ::
          Sha256.sha256 (leafPrefix ++ rec) :: nodePrefix :: R) A s.core.conditions 10) := by
  rw [exitHead]
  simp only [List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (by rw [xstep_pushData (by decide)
    (by simp [leafPrefix_length]) hv hexec, hs, ha]) hh (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_swap hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by exact hexec) (by exact hh) rfl)
    (by simp [leafPrefix_length]; omega) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_sha256 hv (by exact hexec)) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_fromAlt hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide)
    (by simp [nodePrefix_length]) hv (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_rot hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_rot hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by simp) hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_zero hv (by exact hexec)) (by exact hh)
    (by simp; omega)) ?_
  rw [encode_zero]
  rfl

/-- The depth-2 `EXIT_1` script. -/
def exitScript2 : List UInt8 := exit1Script 2 emptyHash2

/-- The authorisation checks: the evict branch's (`EvictChecks`) for
`ie = [0x01]`, a signature by `ok` for `ie = []`. -/
def AuthChecks (c : Context) (w : Int) (ie sig we ze ean ea evk ok : List UInt8) : Prop :=
  (ie = [1] ∧ EvictChecks c w sig we ze ean ea evk) ∨ (ie = [] ∧ SigPasses c sig ok w)

/-- `ccv0Pay 1`'s checks: output 1 exists, pays to the key `ek` names, is
at most the input's amount, and its amount's eight bytes are `a8`. -/
def PayChecks (v : TxView) (ek a8 : List UInt8) (o1 : TxOut) : Prop :=
  v.outputs[1]? = some o1 ∧
    (∃ naked, ccvNakedKey v ek = some naked ∧ o1.scriptPubKey.code.val = p2trScript naked) ∧
    o1.value ≤ v.amount ∧ Ext.le64 o1.value = a8

/-- The old root the witness proves: the leaf record's hash folded with the
two levels' siblings. -/
def exitOldRoot (rec : List UInt8) (m c0 c1 : Nat) (sh0 d0 sh1 d1 : List UInt8) : List UInt8 :=
  levelHash nodePrefix d1
    (levelHash nodePrefix d0 (Sha256.sha256 (leafPrefix ++ rec) ++ enc9 (ScriptNum.encode m))
        (sh0 ++ enc9 (ScriptNum.encode c0)) ++ enc9 (ScriptNum.encode ((m + c0 : Nat) : Int)))
    (sh1 ++ enc9 (ScriptNum.encode c1))

/-- The new root: the empty leaf in the leaf's place. -/
def exitNewRoot (c0 c1 : Nat) (sh0 d0 sh1 d1 : List UInt8) : List UInt8 :=
  levelHash nodePrefix d1
    (levelHash nodePrefix d0 (List.replicate 32 0 ++ enc9 (ScriptNum.encode ((0 : Nat) : Int)))
        (sh0 ++ enc9 (ScriptNum.encode c0)) ++ enc9 (ScriptNum.encode ((0 + c0 : Nat) : Int)))
    (sh1 ++ enc9 (ScriptNum.encode c1))

/-- The deduction event of output 1. -/
def deductEvent (o1 : TxOut) : CcvEvent := ⟨.deduct, 1, o1.value⟩

/-- The meaning of the depth-2 `EXIT_1` leaf, over its 37 stack items (top
first): the authorisation, output 1, the leaf record, both levels, the
old root and amount against the spent coin, and the new root, which is
either `E_2` (terminal: the log is the deduction and the input check) or
output 0's commitment with the new amount (the log adds output 0's
default check of the residual). -/
def ExitAccepts (flags : Flags) (ctx : SpendContext) (annex : Option (List UInt8)) (w : Int)
    (ik mr : List UInt8) (stack : List (List UInt8)) (log : List CcvEvent) : Prop :=
  let v := TxView.ofSpend ctx ik mr
  let c : Context := ⟨flags, .tapscript,
    ctx.signatureChecker annex (some (tapleafHash tapscriptLeafVersion exitScript2)), exitScript2⟩
  ∃ ie sig we ze ean wa za an seq nonce ea evk ok ek a8 ws0 zs0 ss0 sh0 d0 wn0 zn0 wo0 zo0
    ws1 zs1 ss1 sh1 d1 wn1 zn1 wo1 zo1 ow oz nw nz : List UInt8,
    ∃ (m c0 c1 : Nat) (o1 coin : TxOut),
    stack = [ie, sig, we, ze, ean, wa, za, an, seq, nonce, ea, evk, ok, ek, a8,
      ws0, zs0, ss0, sh0, d0, wn0, zn0, wo0, zo0, ws1, zs1, ss1, sh1, d1, wn1, zn1, wo1, zo1,
      ow, oz, nw, nz] ∧ (∀ x ∈ stack, x.length ≤ 520) ∧
    AuthChecks c w ie sig we ze ean ea evk ok ∧ PayChecks v ek a8 o1 ∧
    LeafFields wa za an seq nonce ea evk ok ek a8 ∧ an = ScriptNum.encode (m : Int) ∧
    LevelChecks 0 m ws0 zs0 ss0 d0 wn0 zn0 wo0 zo0 c0 ∧
    LevelChecks (0 + c0) (m + c0) ws1 zs1 ss1 d1 wn1 zn1 wo1 zo1 c1 ∧
    PadOf (ScriptNum.encode ((m + c0 + c1 : Nat) : Int)) oz ow ∧
    pad4 (ScriptNum.encode ((m + c0 + c1 : Nat) : Int)) ++ [0, 0, 0, 0] = Ext.le64 v.amount ∧
    v.spentOutputs[v.index]? = some coin ∧
    ccvSpk (exitOldRoot (joinRecord seq nonce ea evk ok ek a8) m c0 c1 sh0 d0 sh1 d1)
      v.merkleRoot = some coin.scriptPubKey.code.val ∧
    ((exitNewRoot c0 c1 sh0 d0 sh1 d1 = emptyHash2 ∧
        log = [deductEvent o1, ⟨.checkInput, v.index, 0⟩]) ∨
      (exitNewRoot c0 c1 sh0 d0 sh1 d1 ≠ emptyHash2 ∧
        PadOf (ScriptNum.encode ((0 + c0 + c1 : Nat) : Int)) nz nw ∧
        ∃ out0, v.outputs[0]? = some out0 ∧
          ccvSpk (exitNewRoot c0 c1 sh0 d0 sh1 d1) v.merkleRoot =
            some out0.scriptPubKey.code.val ∧
          pad4 (ScriptNum.encode ((0 + c0 + c1 : Nat) : Int)) ++ [0, 0, 0, 0] =
            Ext.le64 out0.value ∧
          log = [deductEvent o1, ⟨.checkInput, v.index, 0⟩,
            ⟨.default, 0, v.amount - o1.value⟩]))

theorem exit1Tokens_direct :
    ∀ t ∈ exit1Tokens 2 emptyHash2, tokenIsDirect t = true ∧ t.opcode ≠ 0xab := by
  decide +kernel

theorem exitScript2_scan : xscan L exitScript2 = .exhausted :=
  xscan_encodeTokens (by decide +kernel)

/-- The run of the script is the run of its macros. -/
theorem xrunTokens_exit1 {v : TxView} (c : Context) (s : XState) :
    xrunTokens L v c (exit1Tokens 2 emptyHash2) s =
      xrunTokens L v c (exitAuth ++ (pay 1 ++ (leafJoin ++ (exitHead ++ (level ++ (level ++
        (checkOld ++ final emptyHash2))))))) s := by
  rw [exit1Tokens_eq]

theorem enc_length_le {n : Nat} (h : n < 2 ^ 39) : (ScriptNum.encode (n : Int)).length ≤ 520 :=
  encode_length_le_520 (by rw [abs_of_nonneg (by omega)]; exact_mod_cast h)

set_option maxHeartbeats 8000000 in
-- The macros are applied in sequence; each state is described by `simp` facts.
/-- **Soundness of the depth-2 `EXIT_1` leaf.** An accepting run of the leaf
under layertree's table satisfies `ExitAccepts` with the log it returns. -/
theorem exit_sound {flags : Flags} {ctx : SpendContext} {annex : Option (List UInt8)} {w : Int}
    {ik mr : List UInt8} {stack : List (List UInt8)} {log : List CcvEvent}
    (h : xLeafRun L flags ctx annex w ik mr exitScript2 stack = .ok log) :
    ExitAccepts flags ctx annex w ik mr stack log := by
  unfold xLeafRun at h
  rw [exitScript2, exit1Script, xExecuteWitnessScript_eq_ok_iff exit1Tokens_direct
    exitScript2_scan] at h
  obtain ⟨-, hsize, sf, h, rfl, hfin⟩ := h
  rw [xrunTokens_exit1] at h
  -- authorisation
  obtain ⟨ie, sig, we, ze, ean, wa, za, an, seq, nonce, ea, evk, R, rfl, hauth, h⟩ :=
    exitAuth_sound rfl rfl rfl rfl rfl hsize h
  -- output 1
  obtain ⟨ok, ek, a8, R, o1, naked, rfl, ho1, hn, hspk1, hle, ha8, h⟩ :=
    pay_sound rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial]) rfl rfl h
  -- the leaf record
  obtain ⟨hf, h⟩ := leafJoin_sound rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial, deducted]) rfl h
  obtain ⟨⟨m, hm, rfl⟩, hf'⟩ := id hf
  -- the leaf hash and the accumulators
  have h := head_sound rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial, deducted]) rfl rfl h
  -- the two levels
  obtain ⟨ws0, zs0, ss0, sh0, d0, wn0, zn0, wo0, zo0, R, rfl, c0, hl0, h⟩ :=
    level_sound rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted]) (a := 0) (b := m) rfl h
  obtain ⟨ws1, zs1, ss1, sh1, d1, wn1, zn1, wo1, zo1, R, rfl, c1, hl1, h⟩ :=
    level_sound rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted]) (a := 0 + c0) (b := m + c0) rfl h
  have hc0 := hl0.1
  have hc1 := hl1.1
  -- the old root and amount
  obtain ⟨ow, oz, R, rfl, hpo, hamt, coin, hcoin, hspk, h⟩ :=
    checkOld_sound rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted]) rfl (enc_length_le (by omega)) h
  -- the new root
  obtain ⟨nw, nz, R, rfl, hfin'⟩ :=
    final_sound rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted, inputChecked]) emptyHash2_length rfl
      (enc_length_le (by omega)) h
  have hR : R = [] := by
    rcases hfin' with ⟨-, h⟩ | ⟨-, -, -, -, -, -, h⟩ <;>
    · rw [xrunTokens_nil, Except.ok.injEq] at h
      subst h
      rcases hfin with hh | ⟨-, -, top, hst, -⟩
      · simp [XState.initial, deducted, inputChecked, outputAssigned] at hh
      · simp only [xmk_stack, List.cons.injEq] at hst
        exact hst.2
  subst hR
  refine ⟨ie, sig, we, ze, ean, wa, za, ScriptNum.encode (m : Int), seq, nonce, ea, evk, ok, ek,
    a8, ws0, zs0, ss0, sh0, d0, wn0, zn0, wo0, zo0, ws1, zs1, ss1, sh1, d1, wn1, zn1, wo1, zo1,
    ow, oz, nw, nz, m, c0, c1, o1, coin, rfl, hsize, ?_, ⟨ho1, ⟨naked, hn, hspk1⟩,
    by simpa [XState.initial] using hle, ha8⟩, hf, rfl, hl0, hl1, hpo, hamt, hcoin, hspk, ?_⟩
  · rcases hauth with ⟨rfl, he⟩ | ⟨rfl, ok', R', hR', hsig⟩
    · exact .inl ⟨rfl, he⟩
    · simp only [List.cons.injEq] at hR'
      obtain ⟨rfl, -⟩ := hR'
      exact .inr ⟨rfl, hsig⟩
  · rcases hfin' with ⟨hE, h⟩ | ⟨hE, hpn, out0, hout, hspk0, hamt0, h⟩
    · rw [xrunTokens_nil, Except.ok.injEq] at h
      subst h
      exact .inl ⟨hE, by simp [inputChecked, deducted, xlog, XState.initial, deductEvent]⟩
    · rw [xrunTokens_nil, Except.ok.injEq] at h
      subst h
      refine .inr ⟨hE, hpn, out0, hout, hspk0, hamt0, ?_⟩
      simp [outputAssigned, inputChecked, deducted, xlog, XState.initial, deductEvent]

/-- The resource side condition of the leaf: the two sibling hashes (stack
items 18 and 27) have 32 bytes, as a tree's node hashes do; longer ones
can overflow `OP_CAT`'s 520-byte limit. -/
def ExitSide (stack : List (List UInt8)) : Prop :=
  (∀ x, stack[18]? = some x → x.length = 32) ∧ (∀ x, stack[27]? = some x → x.length = 32)

theorem levelHash_length (np dir node sib : List UInt8) : (levelHash np dir node sib).length = 32 :=
  Sha256.sha256_length _

set_option maxHeartbeats 8000000 in
-- The macros are applied in sequence; each state is described by `simp` facts.
/-- **Completeness of the depth-2 `EXIT_1` leaf.** `ExitAccepts`, with
32-byte sibling hashes, makes the leaf's run under layertree's table return
the log. -/
theorem exit_complete {flags : Flags} {ctx : SpendContext} {annex : Option (List UInt8)}
    {w : Int} {ik mr : List UInt8} {stack : List (List UInt8)} {log : List CcvEvent}
    (hside : ExitSide stack) (h : ExitAccepts flags ctx annex w ik mr stack log) :
    xLeafRun L flags ctx annex w ik mr exitScript2 stack = .ok log := by
  obtain ⟨ie, sig, we, ze, ean, wa, za, an, seq, nonce, ea, evk, ok, ek, a8, ws0, zs0, ss0, sh0,
    d0, wn0, zn0, wo0, zo0, ws1, zs1, ss1, sh1, d1, wn1, zn1, wo1, zo1, ow, oz, nw, nz, m, c0, c1,
    o1, coin, rfl, hsize, hauth, ⟨ho1, ⟨naked, hn, hspk1⟩, hle, rfl⟩, hf, rfl, hl0, hl1, hpo,
    hamt, hcoin, hspk, hfin⟩ := h
  obtain ⟨hsh0, hsh1⟩ := hside
  have hsh0 := hsh0 sh0 rfl
  have hsh1 := hsh1 sh1 rfl
  have hc0 := hl0.1
  have hc1 := hl1.1
  obtain ⟨-, -, -, -, -, hseq, hnon, hea, hevk, hok, hek⟩ := id hf
  have hrec : (joinRecord seq nonce ea evk ok ek (Ext.le64 o1.value)).length ≤ 456 := by
    simp [joinRecord, hseq, hnon, hea, hevk, hok, hek, Ext.le64]
  unfold xLeafRun
  rw [exitScript2, exit1Script, xExecuteWitnessScript_eq_ok_iff exit1Tokens_direct
    exitScript2_scan]
  refine ⟨by simp, hsize, ?_⟩
  rw [xrunTokens_exit1]
  -- authorisation
  have hA : ∀ ts, xrunTokens L (TxView.ofSpend ctx ik mr) ⟨flags, .tapscript,
      ctx.signatureChecker annex (some (tapleafHash tapscriptLeafVersion
        (encodeTokens (exit1Tokens 2 emptyHash2)))),
      encodeTokens (exit1Tokens 2 emptyHash2)⟩ (exitAuth ++ ts)
      (XState.initial [ie, sig, we, ze, ean, wa, za, ScriptNum.encode (m : Int), seq, nonce, ea,
        evk, ok, ek, Ext.le64 o1.value, ws0, zs0, ss0, sh0, d0, wn0, zn0, wo0, zo0, ws1, zs1,
        ss1, sh1, d1, wn1, zn1, wo1, zo1, ow, oz, nw, nz] w
        (TxView.ofSpend ctx ik mr).amount) =
      xrunTokens L (TxView.ofSpend ctx ik mr) ⟨flags, .tapscript,
        ctx.signatureChecker annex (some (tapleafHash tapscriptLeafVersion
        (encodeTokens (exit1Tokens 2 emptyHash2)))),
        encodeTokens (exit1Tokens 2 emptyHash2)⟩ ts
        (xmk (xweight (XState.initial [ie, sig, we, ze, ean, wa, za, ScriptNum.encode (m : Int),
          seq, nonce, ea, evk, ok, ek, Ext.le64 o1.value, ws0, zs0, ss0, sh0, d0, wn0, zn0, wo0,
          zo0, ws1, zs1, ss1, sh1, d1, wn1, zn1, wo1, zo1, ow, oz, nw, nz] w
          (TxView.ofSpend ctx ik mr).amount) (w - 50))
          [wa, za, ScriptNum.encode (m : Int), seq, nonce, ea, evk, ok, ek, Ext.le64 o1.value,
            ws0, zs0, ss0, sh0, d0, wn0, zn0, wo0, zo0, ws1, zs1, ss1, sh1, d1, wn1, zn1, wo1, zo1,
            ow, oz, nw, nz] [ie] [] 34) := by
    intro ts
    rcases hauth with ⟨rfl, he⟩ | ⟨rfl, hsig⟩
    · exact exitAuth_complete_evict rfl rfl rfl rfl rfl he (by simp [XState.initial,
        ExecState.initial])
    · exact exitAuth_complete_owner rfl rfl rfl rfl rfl hsig (by simp [XState.initial,
        ExecState.initial])
  rw [hA]
  -- output 1
  rw [pay_complete rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial]) rfl rfl ho1 hn hspk1 (by simpa [XState.initial] using hle)
    (by simp)]
  -- the leaf record, its hash and the accumulators
  rw [leafJoin_complete rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial, deducted]) rfl hf (by simp)]
  rw [head_complete rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial, deducted]) rfl rfl hrec (by simp)]
  -- the two levels
  rw [level_complete rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial, deducted]) (a := 0) (b := m) rfl hl0 (by simp)
    (Sha256.sha256_length _) hsh0 nodePrefix_length (by simp)]
  rw [level_complete rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial, deducted]) (a := 0 + c0) (b := m + c0) rfl hl1
    (levelHash_length _ _ _ _) (levelHash_length _ _ _ _) hsh1 nodePrefix_length (by simp)]
  -- the old root and amount
  obtain ⟨hos, rfl, rfl⟩ := hpo
  rw [checkOld_complete rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial, deducted]) rfl hos hamt hcoin hspk (by simp)]
  -- the new root
  rw [← List.append_nil (final emptyHash2)]
  rcases hfin with ⟨hE, rfl⟩ | ⟨hE, ⟨hns, rfl, rfl⟩, out0, hout, hspk0, hamt0, rfl⟩
  · rw [final_complete_empty rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted, inputChecked]) emptyHash2_length rfl hE (by simp)]
    refine ⟨_, rfl, ?_, .inr ⟨by simp [XState.initial, deducted, inputChecked],
      by simp [XState.initial, ExecState.initial], [1], by simp, by decide⟩⟩
    simp [inputChecked, deducted, xlog, XState.initial, deductEvent]
  · rw [final_complete_output rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted, inputChecked]) emptyHash2_length rfl hE hns hout hspk0
      hamt0 (by simp)]
    refine ⟨_, rfl, ?_, .inr ⟨by simp [XState.initial, deducted, inputChecked, outputAssigned],
      by simp [XState.initial, ExecState.initial], [1], by simp, by decide⟩⟩
    simp [outputAssigned, inputChecked, deducted, xlog, XState.initial, deductEvent]


/-- The depth-2 `EXIT_1` leaf as an extended program leaf; its machine-level
use needs BIP65 (`OP_CHECKLOCKTIMEVERIFY`) active. -/
def exitLeaf : XLeafSpec ExtOpcodes.layertree where
  script := exitScript2
  Pre flags := flags.checkLockTimeVerify = true
  Accepts := ExitAccepts
  Side _ _ _ _ _ _ stack := ExitSide stack
  sound _ h := exit_sound h
  complete _ hs h := exit_complete hs h

end LeanScript.Layertree
