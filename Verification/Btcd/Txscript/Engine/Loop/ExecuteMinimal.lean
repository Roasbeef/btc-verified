import Txscript.Engine.Loop.Execute
import Txscript.Engine.Loop.RefinesMinimal
import Txscript.Engine.Loop.PushCheckMinimal

/-!
  # `executeOpcode` with MINIMALDATA and CONST_SCRIPTCODE free

  `refines_executeOpcode` (`Execute.lean`) assumes `ExecCover`: MINIMALDATA
  and CONST_SCRIPTCODE off. Under MINIMALDATA, btcd's `executeOpcode` checks
  an executed push opcode (`op.value ≤ OP_PUSHDATA4` in an executing branch)
  with `checkMinimalDataPush` before dispatching it, and returns that
  function's error; `wpCheckMinimalDataPush` (`PushCheckMinimal.lean`) shows
  it returns nil exactly when Core's minimal-push test `minimalPush` holds.
  The rule models MINIMALDATA as off and has no such check, so the
  statement with the flag free is accept-only (`HandlerPostStrict`,
  `HandlerMinimal.lean`): `refines_executeOpcode_minimal` takes an
  accept-only dispatch refinement
  (`DispatchRefinesStrict`, `RefinesMinimal.lean`; an exact one gives it by
  `DispatchRefines.strict`), and concludes that `executeOpcode` returns nil
  only with the rule's `dispatch` result and an error whenever the rule's
  `dispatch` fails.

  The proof is that of `refines_executeOpcode`, with the data stack's minimal
  flag read from the engine; where the flag is set the branch test, the push
  range test and the push check run before the dispatch, and a failing check
  closes the branch with its non-nil error.

  CONST_SCRIPTCODE is free as well: with the bit set, `executeOpcode`
  returns `ErrCodeSeparator` for an `OP_CODESEPARATOR` with no taproot
  context and no witness program, executed or not, before the branch test.
  That is a non-nil error, which the accept-only post allows whatever the
  rule's verdict; with the bit clear the proof is the previous one.

  Snapshot bodies unfolded: those of `Execute.lean`, and
  `checkMinimalDataPush` through `wpCheckMinimalDataPush`.

  Checked claims:
  * `ownStack_minimal_field`: a represented stack lends out its
    `verifyMinimalData` field.
  * `refines_executeOpcode_minimal`: the statement above.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean.Script (Context ExecState Opcode ScriptError Token)
open _root_.BtcLean.Script.Interpreter (countOpcode dispatch)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

variable {I X}

set_option hygiene false in
/-- Close `ownEngine` from its opened pieces (local to this module). -/
local macro "close_engine" : tactic => `(tactic| (
  (try ispecialize Hds $$ Hvmd)
  iapply (ownEngine_unfold I X vm F ctx _).2
  unfold ownMode ownNumOps ownDStack
  try rw [hm]
  iframe
  isplitr
  · iexact Hwpb
  isplitr <;> ipureintro <;> assumption))

omit [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
  [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
  [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
  [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
  [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
  [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
  [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl] in
/-- A represented stack lends out its `verifyMinimalData` field, holding its
minimal flag, and is restored around it. -/
theorem ownStack_minimal_field (sp : Loc) (m : Bool) (items : List (List w8)) :
    ownStack (GF := GF) sp m items ⊢
      structFieldRef txscript.v2.stack go!"verifyMinimalData" sp ↦ m ∗
        (structFieldRef txscript.v2.stack go!"verifyMinimalData" sp ↦ m -∗
          ownStack (GF := GF) sp m items) := by
  unfold ownStack
  iintro ⟨%sl, %slots, H1, H2, H3, H4, %H5, H6⟩
  iframe
  iintro H2
  iexists sl, slots
  iframe
  ipureintro; exact H5

set_option maxHeartbeats 1600000 in
-- Each of the three dispatch paths runs the push check in its own branches.
/-- **`executeOpcode`, MINIMALDATA free.** Given that `dispatchOpcode` is
accept-only at the byte `v` under `pre`, `ExecPre`, and `pre` of the state
after counting, for any flag word: `vm.executeOpcode(op, data)` on an
engine representing `(ctx, s)` returns nil only when the Lean `dispatch` of
the token `(v, data)` succeeds, the engine then representing the new state,
and returns a non-nil error whenever the Lean `dispatch` fails. The data
stack's minimal flag may be either value. -/
theorem refines_executeOpcode_minimal
    [FuncUnfold txscript.v2.checkMinimalDataPush [] txscript.v2.checkMinimalDataPush.impl]
    {pre : StepPre I X} (v : w8) (D : DispatchRefinesStrict I X pre v)
    (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (name : GoString) (data : List w8)
    (hep : ExecPre I X F s v data)
    (hpre : ∀ s1, countOpcode ctx (UInt8.ofBitVec v) s = .ok s1 → pre F ctx s1 data) :
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp v name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"executeOpcode"))
        (Val #opp)) (Val #dataSl))
    {{ (err : GoInterface), RET #err;
        HandlerPostStrict I X vm F ctx
          (dispatch ctx ⟨UInt8.ofBitVec v, toU8 data⟩ (I.offset F.tok) s) err }} := by
  wp_start as ⟨He, #Hop, #Hd⟩
  icases (ownEngine_unfold I X vm F ctx s).1 $$ He with
    ⟨Hm, Hds, Has, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  unfold ownMode ownNumOps
  icases Hm with ⟨Hf, Hver, Hb16, Hsi, Hwv, Hwp, #Hwpb, Htap⟩
  icases Hn with ⟨%w, Hn, %Hw⟩
  icases ownStack_minimal_field (dstackRef vm) F.mode.dstackMinimal (s.stack.map ofU8) $$ Hds
    with
    ⟨Hvmd, Hds⟩
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hname⟩
  wp_auto
  wp_apply wpIsOpcodeDisabled v
  cases hdis : (Opcode.ofByte (UInt8.ofBitVec v)).isDisabled
  swap
  · obtain ⟨e, he⟩ := dispatch_of_disabled ctx v (toU8 data) (I.offset F.tok) s hdis
      hep.countedNoData
    rw [he]
    wp_auto
    simp only [txscript.v2.ErrDisabledOpcode]
    wp_apply wpScriptError
    iapply HΦ
    rw [handlerPostStrict_error]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    iexists s
    close_engine
  wp_auto
  wp_apply wpIsOpcodeAlwaysIllegal v
  cases hill : goAlwaysIllegal v
  swap
  · obtain ⟨e, he⟩ := dispatch_of_verIf ctx v (toU8 data) (I.offset F.tok) s hill
      hep.countedNoData
    rw [he]
    wp_auto
    simp only [txscript.v2.ErrReservedOpcode]
    wp_apply wpScriptError
    iapply HΦ
    rw [handlerPostStrict_error]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    iexists s
    close_engine
  wp_auto
  have hcondEq := isConditional_eq_goConditional v hill
  have hD := fun s1 hcnt hp => D vm opp dataSl F ctx s1 name data (hpre s1 hcnt) hp
  rw [dispatch_of_enabled ctx v _ _ s hdis]
  simp only [txscript.v2.OP_16, txscript.v2.MaxOpsPerScript, txscript.v2.MaxScriptElementSize]
  have hpt := isPreTapscript_eq I X Hrel
  wp_if_destruct
  · have htap : F.mode.taprootCtx = null := Hif
    wp_if_destruct
    · -- an opcode the fork counts
      have hv96 : 0x60 < v.toNat := by simpa using Hif
      have hpt' : ctx.sigVersion.isPreTapscript = true := by simp [hpt, htap]
      have h0 : toU8 data = [] := hep.countedNoData hv96
      have hc := countOpcode_of_counted ctx v s hpt' hv96
      rw [ite_eq_right (by simp [h0] : ¬ 520 < (toU8 data).length), hc]
      have hsmall := hep.opCountSmall
      have hw1 : sint.Z (w + W64 1) = (s.opCount : Int) + 1 := by
        have : sint.Z w < 2 ^ 62 := by rw [Hw]; exact_mod_cast hsmall
        word
      have hw1' : sint.Z (w + W64 1) = ((s.opCount + 1 : Nat) : Int) := by push_cast; exact hw1
      wp_if_destruct
      · -- more than 201 opcodes
        have h201 : 201 < s.opCount + 1 := by
          have : sint.Z (W64 201) = 201 := by word
          omega
        simp only [h201, ↓reduceIte, bind, Except.bind, txscript.v2.errStrMaxOps,
          txscript.v2.ErrTooManyOperations]
        wp_auto
        wp_apply wpScriptError
        iapply HΦ
        rw [handlerPostStrict_error]
        isplitr
        · ipureintro; exact scriptErrorValue_ne_nil _ _
        iexists { s with opCount := s.opCount + 1 }
        close_engine
      · have h201 : ¬ 201 < s.opCount + 1 := by
          have : sint.Z (W64 201) = 201 := by word
          omega
        simp only [h201, ↓reduceIte, bind, Except.bind, txscript.v2.ScriptVerifyConstScriptCode,
          txscript.v2.OP_PUSHDATA4]
        have hcnt : countOpcode ctx (UInt8.ofBitVec v) s =
            .ok { s with opCount := s.opCount + 1 } := by
          rw [hc]; simp [h201]
        by_cases hcs : v = W8 171
        all_goals first | rw [decide_eq_true hcs] | rw [decide_eq_false hcs]
        -- for OP_CODESEPARATOR: the taproot context, witness program and CONST_SCRIPTCODE tests
        all_goals try wp_auto
        all_goals try wp_if_destruct
        all_goals try wp_if_destruct
        all_goals try (
          (wp_apply wpHasFlag vm F.mode.flags (W32 1048576) $$ [$Hf] as Hf)
          cases hcfb : hasFlagBit F.mode.flags (W32 1048576)
          on_goal 2 => (
            -- CONST_SCRIPTCODE set: `ErrCodeSeparator`
            wp_auto
            simp only [txscript.v2.ErrCodeSeparator]
            wp_apply wpScriptError
            iapply HΦ
            iapply handlerPostStrict_of_error
            isplitr
            · ipureintro; exact scriptErrorValue_ne_nil _ _
            iexists { s with opCount := s.opCount + 1 }
            close_engine))
        all_goals try wp_auto
        all_goals
          wp_apply wpIsBranchExecuting vm s.conditions $$ [$Hc] as Hc
          cases hexe : s.conditions.all id
          on_goal 1 =>
            try wp_auto
            wp_apply wpIsOpcodeConditional v
            cases hcnd : goConditional v
            on_goal 1 =>
              -- a non-conditional opcode in a skipped branch
              try wp_auto
              have hc' : (Opcode.ofByte (UInt8.ofBitVec v)).isConditional = false := by
                rw [hcondEq, hcnd]
              rw [runOpcode_of_skipped ctx (toU8 data) (I.offset F.tok) _
                ({ s with opCount := s.opCount + 1 }) hexe hc']
              iapply HΦ
              rw [handlerPostStrict_ok]
              ileft
              isplitr
              · ipureintro; rfl
              close_engine
          all_goals (
              try wp_auto
              cases hm : F.mode.dstackMinimal
              all_goals try wp_auto
              iterate 8 (all_goals (first
                | (wp_apply wpIsBranchExecuting vm s.conditions $$ [$Hc] as Hc; simp only [hexe])
                | (wp_apply wpCheckMinimalDataPush opp v name dataSl data $$ [] as %perr %Hperr
                   · unfold ownOpcode; isplitr; · isplitr <;> iassumption
                     iassumption
                   cases perr)
                | wp_if_destruct
                | wp_auto
                | skip))
              all_goals try (
                iapply HΦ
                iapply handlerPostStrict_of_error
                isplitr
                · ipureintro; first | assumption | simp
                iexists ({ s with opCount := s.opCount + 1 })
                close_engine))
          all_goals
            -- an executing branch, or a conditional opcode in a skipped branch
            try wp_auto
            ispecialize Hds $$ Hvmd
            have hp : HandlerPre I X F ({ s with opCount := s.opCount + 1 }) v :=
              ⟨by first | exact .inl hexe | exact .inr (by rw [hcondEq, hcnd]), hep.opcodePos,
                hep.small, hep.offsetSmall, hep.positionSmall⟩
            ihave Heng : ownEngine I X vm F ctx ({ s with opCount := s.opCount + 1 }) $$
              [Hds Has Hc Hcs Hb Ht Hx Hf Hver Hb16 Hsi Hwv Hwp Htap Hn]
            · close_engine
            wp_apply (hD _ hcnt hp) $$ [Heng] as %err Hpost
            · unfold ownOpcode; isplitl [Heng]
              · iexact Heng
              isplitr <;> try iassumption
              isplitr <;> iassumption
            iapply HΦ
            iexact Hpost
    · -- an opcode at most OP_16, outside tapscript
      have hunc : ¬ (ctx.sigVersion.isPreTapscript = true ∧ 0x60 < v.toNat) :=
        fun ⟨_, h⟩ => Hif (by simpa using h)
      have hcnt := countOpcode_of_uncounted ctx v s hunc
      rw [hcnt]
      simp only [bind, Except.bind]
      ihave %Hlen := ownSlice_len $$ Hd
      try wp_auto
      wp_if_destruct
      · -- a push of more than 520 bytes
        have hbig : 520 < (toU8 data).length := by
          have : sint.Z (W64 520) = 520 := by word
          have : (sint.nat dataSl.len : Int) = sint.Z dataSl.len := by
            rw [show sint.nat dataSl.len = (sint.Z dataSl.len).toNat from rfl]; omega
          simp only [toU8, List.length_map]
          omega
        simp only [hbig, ↓reduceIte, txscript.v2.ErrElementTooBig]
        try wp_auto
        wp_apply wpScriptError
        iapply HΦ
        rw [handlerPostStrict_error]
        isplitr
        · ipureintro; exact scriptErrorValue_ne_nil _ _
        iexists s
        close_engine
      · have hbig : ¬ 520 < (toU8 data).length := by
          have : sint.Z (W64 520) = 520 := by word
          have : (sint.nat dataSl.len : Int) = sint.Z dataSl.len := by
            rw [show sint.nat dataSl.len = (sint.Z dataSl.len).toNat from rfl]; omega
          simp only [toU8, List.length_map]
          omega
        simp only [hbig, ↓reduceIte, txscript.v2.ScriptVerifyConstScriptCode,
          txscript.v2.OP_PUSHDATA4]
        by_cases hcs : v = W8 171
        all_goals first | rw [decide_eq_true hcs] | rw [decide_eq_false hcs]
        -- for OP_CODESEPARATOR: the taproot context, witness program and CONST_SCRIPTCODE tests
        all_goals try wp_auto
        all_goals try wp_if_destruct
        all_goals try wp_if_destruct
        all_goals try (
          (wp_apply wpHasFlag vm F.mode.flags (W32 1048576) $$ [$Hf] as Hf)
          cases hcfb : hasFlagBit F.mode.flags (W32 1048576)
          on_goal 2 => (
            -- CONST_SCRIPTCODE set: `ErrCodeSeparator`
            wp_auto
            simp only [txscript.v2.ErrCodeSeparator]
            wp_apply wpScriptError
            iapply HΦ
            iapply handlerPostStrict_of_error
            isplitr
            · ipureintro; exact scriptErrorValue_ne_nil _ _
            iexists s
            close_engine))
        all_goals try wp_auto
        all_goals
          wp_apply wpIsBranchExecuting vm s.conditions $$ [$Hc] as Hc
          cases hexe : s.conditions.all id
          on_goal 1 =>
            try wp_auto
            wp_apply wpIsOpcodeConditional v
            cases hcnd : goConditional v
            on_goal 1 =>
              -- a non-conditional opcode in a skipped branch
              try wp_auto
              have hc' : (Opcode.ofByte (UInt8.ofBitVec v)).isConditional = false := by
                rw [hcondEq, hcnd]
              rw [runOpcode_of_skipped ctx (toU8 data) (I.offset F.tok) _ (s) hexe hc']
              iapply HΦ
              rw [handlerPostStrict_ok]
              ileft
              isplitr
              · ipureintro; rfl
              close_engine
          all_goals (
              try wp_auto
              cases hm : F.mode.dstackMinimal
              all_goals try wp_auto
              iterate 8 (all_goals (first
                | (wp_apply wpIsBranchExecuting vm s.conditions $$ [$Hc] as Hc; simp only [hexe])
                | (wp_apply wpCheckMinimalDataPush opp v name dataSl data $$ [] as %perr %Hperr
                   · unfold ownOpcode; isplitr; · isplitr <;> iassumption
                     iassumption
                   cases perr)
                | wp_if_destruct
                | wp_auto
                | skip))
              all_goals try (
                iapply HΦ
                iapply handlerPostStrict_of_error
                isplitr
                · ipureintro; first | assumption | simp
                iexists (s)
                close_engine))
          all_goals
            -- an executing branch, or a conditional opcode in a skipped branch
            try wp_auto
            ispecialize Hds $$ Hvmd
            have hp : HandlerPre I X F (s) v :=
              ⟨by first | exact .inl hexe | exact .inr (by rw [hcondEq, hcnd]), hep.opcodePos,
                hep.small, hep.offsetSmall, hep.positionSmall⟩
            ihave Heng : ownEngine I X vm F ctx (s) $$
              [Hds Has Hc Hcs Hb Ht Hx Hf Hver Hb16 Hsi Hwv Hwp Htap Hn]
            · close_engine
            wp_apply (hD _ hcnt hp) $$ [Heng] as %err Hpost
            · unfold ownOpcode; isplitl [Heng]
              · iexact Heng
              isplitr <;> try iassumption
              isplitr <;> iassumption
            iapply HΦ
            iexact Hpost
  · -- tapscript
    have hunc : ¬ (ctx.sigVersion.isPreTapscript = true ∧ 0x60 < v.toNat) :=
      fun ⟨h, _⟩ => by simp [hpt, Hif] at h
    have hcnt := countOpcode_of_uncounted ctx v s hunc
    rw [hcnt]
    simp only [bind, Except.bind]
    ihave %Hlen := ownSlice_len $$ Hd
    try wp_auto
    wp_if_destruct
    · -- a push of more than 520 bytes
      have hbig : 520 < (toU8 data).length := by
        have : sint.Z (W64 520) = 520 := by word
        have : (sint.nat dataSl.len : Int) = sint.Z dataSl.len := by
          rw [show sint.nat dataSl.len = (sint.Z dataSl.len).toNat from rfl]; omega
        simp only [toU8, List.length_map]
        omega
      simp only [hbig, ↓reduceIte, txscript.v2.ErrElementTooBig]
      try wp_auto
      wp_apply wpScriptError
      iapply HΦ
      rw [handlerPostStrict_error]
      isplitr
      · ipureintro; exact scriptErrorValue_ne_nil _ _
      iexists s
      close_engine
    · have hbig : ¬ 520 < (toU8 data).length := by
        have : sint.Z (W64 520) = 520 := by word
        have : (sint.nat dataSl.len : Int) = sint.Z dataSl.len := by
          rw [show sint.nat dataSl.len = (sint.Z dataSl.len).toNat from rfl]; omega
        simp only [toU8, List.length_map]
        omega
      simp only [hbig, ↓reduceIte, txscript.v2.ScriptVerifyConstScriptCode,
        txscript.v2.OP_PUSHDATA4]
      by_cases hcs : v = W8 171
      all_goals first | rw [decide_eq_true hcs] | rw [decide_eq_false hcs]
      -- for OP_CODESEPARATOR: the taproot context, witness program and CONST_SCRIPTCODE tests
      all_goals try wp_auto
      all_goals try wp_if_destruct
      all_goals try wp_if_destruct
      all_goals try (
        (wp_apply wpHasFlag vm F.mode.flags (W32 1048576) $$ [$Hf] as Hf)
        cases hcfb : hasFlagBit F.mode.flags (W32 1048576)
        on_goal 2 => (
          -- CONST_SCRIPTCODE set: `ErrCodeSeparator`
          wp_auto
          simp only [txscript.v2.ErrCodeSeparator]
          wp_apply wpScriptError
          iapply HΦ
          iapply handlerPostStrict_of_error
          isplitr
          · ipureintro; exact scriptErrorValue_ne_nil _ _
          iexists s
          close_engine))
      all_goals try wp_auto
      all_goals
        wp_apply wpIsBranchExecuting vm s.conditions $$ [$Hc] as Hc
        cases hexe : s.conditions.all id
        on_goal 1 =>
          try wp_auto
          wp_apply wpIsOpcodeConditional v
          cases hcnd : goConditional v
          on_goal 1 =>
            -- a non-conditional opcode in a skipped branch
            try wp_auto
            have hc' : (Opcode.ofByte (UInt8.ofBitVec v)).isConditional = false := by
              rw [hcondEq, hcnd]
            rw [runOpcode_of_skipped ctx (toU8 data) (I.offset F.tok) _ (s) hexe hc']
            iapply HΦ
            rw [handlerPostStrict_ok]
            ileft
            isplitr
            · ipureintro; rfl
            close_engine
        all_goals (
            try wp_auto
            cases hm : F.mode.dstackMinimal
            all_goals try wp_auto
            iterate 8 (all_goals (first
              | (wp_apply wpIsBranchExecuting vm s.conditions $$ [$Hc] as Hc; simp only [hexe])
              | (wp_apply wpCheckMinimalDataPush opp v name dataSl data $$ [] as %perr %Hperr
                 · unfold ownOpcode; isplitr; · isplitr <;> iassumption
                   iassumption
                 cases perr)
              | wp_if_destruct
              | wp_auto
              | skip))
            all_goals try (
              iapply HΦ
              iapply handlerPostStrict_of_error
              isplitr
              · ipureintro; first | assumption | simp
              iexists (s)
              close_engine))
        all_goals
          -- an executing branch, or a conditional opcode in a skipped branch
          try wp_auto
          ispecialize Hds $$ Hvmd
          have hp : HandlerPre I X F (s) v :=
            ⟨by first | exact .inl hexe | exact .inr (by rw [hcondEq, hcnd]), hep.opcodePos,
              hep.small, hep.offsetSmall, hep.positionSmall⟩
          ihave Heng : ownEngine I X vm F ctx (s) $$
            [Hds Has Hc Hcs Hb Ht Hx Hf Hver Hb16 Hsi Hwv Hwp Htap Hn]
          · close_engine
          wp_apply (hD _ hcnt hp) $$ [Heng] as %err Hpost
          · unfold ownOpcode; isplitl [Heng]
            · iexact Heng
            isplitr <;> try iassumption
            isplitr <;> iassumption
          iapply HΦ
          iexact Hpost

end

end TxscriptEngine
end Perennial
