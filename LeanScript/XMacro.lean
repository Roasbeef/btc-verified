import LeanScript.XSteps

/-!
  # Step equations for macro proofs over a general state

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  Program leaves are proved macro by macro: a macro's lemma talks about an
  arbitrary state `s` described only by hypotheses (its stack, that it
  executes, that it has not halted), and its result is `xmk s stack alt
  conds k`, the state `s` with a new stack, altstack and open
  conditionals and the opcode position advanced by `k`. Chaining macros
  then nests `xmk`, which `xmk_xmk` flattens, so proof terms stay the size
  of one macro.

  The step equations here complete `XSteps` for such proofs: `OP_CAT`,
  `OP_PICK` and `OP_ROLL` under a pushed small index, `OP_IF`/`OP_NOTIF`
  in an executing branch, `OP_ELSE`, `OP_ENDIF`, and a whole skipped
  branch. Each comes with the two run forms macro proofs use: a run
  equation (`xrun_*_eq`, for completeness) and the facts a successful run
  implies (`xrun_*_inv`, for soundness).

  Checked claims:
  * `xadv_xmk`, `xmk_xmk`: `xmk` absorbs steps and nests flat.
  * `xstep_cat`: `OP_CAT` on a known stack.
  * `xstep_pickAt`, `xstep_rollAt`: `OP_PICK`, `OP_ROLL` under the
    encoding of a small index.
  * `xstep_opIf`: `OP_IF` and `OP_NOTIF` in an executing branch.
  * `xrunTokens_skip`: a branch of plain tokens that does not execute is
    passed over without reading the stack.
  * `readNumber_encode`: a small number's encoding reads back.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext

/-- `s` with a new stack, altstack and open conditionals, and the opcode
position advanced by `k`. -/
def xmk (s : XState) (stack alt : List (List UInt8)) (conds : List Bool) (k : Nat) : XState :=
  { s with
    core := { s.core with
      stack := stack
      altStack := alt
      conditions := conds
      opcodePosition := s.core.opcodePosition + k } }

section xmk

variable (s : XState) (stack alt : List (List UInt8)) (conds : List Bool) (k : Nat)

/-- The new stack. -/
@[simp] theorem xmk_stack : (xmk s stack alt conds k).core.stack = stack := rfl
/-- The new altstack. -/
@[simp] theorem xmk_altStack : (xmk s stack alt conds k).core.altStack = alt := rfl
/-- The new conditionals. -/
@[simp] theorem xmk_conditions : (xmk s stack alt conds k).core.conditions = conds := rfl
/-- The code separator is kept. -/
@[simp] theorem xmk_codeSeparator :
    (xmk s stack alt conds k).core.codeSeparator = s.core.codeSeparator := rfl
/-- The validation weight is kept. -/
@[simp] theorem xmk_validationWeight :
    (xmk s stack alt conds k).core.validationWeight = s.core.validationWeight := rfl
/-- The halt flag is kept. -/
@[simp] theorem xmk_halted : (xmk s stack alt conds k).halted = s.halted := rfl
/-- The log is kept. -/
@[simp] theorem xmk_log : (xmk s stack alt conds k).log = s.log := rfl
/-- The residual is kept. -/
@[simp] theorem xmk_residual : (xmk s stack alt conds k).residual = s.residual := rfl

/-- A plain step from an `xmk` state is one more position. -/
@[simp] theorem xadv_xmk (stack' alt' : List (List UInt8)) :
    xadv (xmk s stack alt conds k) stack' alt' = xmk s stack' alt' conds (k + 1) := rfl

/-- An `xmk` of a plain step is one more position. -/
@[simp] theorem xmk_xadv (stack' alt' : List (List UInt8)) :
    xmk (xadv s stack alt) stack' alt' conds k = xmk s stack' alt' conds (1 + k) := by
  simp only [xmk, xadv, Nat.add_assoc]

/-- A plain step is an `xmk` of one position. -/
theorem xadv_eq_xmk : xadv s stack alt = xmk s stack alt s.core.conditions 1 := rfl

/-- Nested `xmk`s are one. -/
@[simp] theorem xmk_xmk (stack' alt' : List (List UInt8)) (conds' : List Bool) (k' : Nat) :
    xmk (xmk s stack alt conds k) stack' alt' conds' k' = xmk s stack' alt' conds' (k + k') := by
  simp only [xmk, Nat.add_assoc]

end xmk

variable {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat} {s : XState}

/-! ## Small numbers -/

/-- A number of magnitude below `2 ^ 31` reads back from its encoding. -/
theorem readNumber_encode {m : Int} (h : |m| < 2 ^ 31) : readNumber
    (ScriptNum.encode m) = .ok m := by
  have hl : (ScriptNum.encode m).length ≤ 4 := ScriptNum.encode_length_le (k := 4)
      (by simpa using h)
  simp [readNumber, ScriptNum.read_encode false hl]

/-- A natural number below `2 ^ 31` reads back from its encoding. -/
theorem readNumber_encode_nat {k : Nat} (h : k < 2 ^ 31) :
    readNumber (ScriptNum.encode (k : Int)) = .ok k :=
  readNumber_encode (by rw [abs_of_nonneg (by omega)]; exact_mod_cast h)

/-! ## `OP_CAT` -/

/-- `OP_CAT` on `x1 x2 …` (top `x2`): `x1 ‖ x2` unless together over 520
bytes. -/
theorem xstep_cat (hc : ops.active ctx.sigVersion 0x7e = some .cat)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {x1 x2 : List UInt8} {rest : List (List UInt8)} (hs : s.core.stack = x2 :: x1 :: rest) :
    xstep ops v ctx ⟨0x7e, []⟩ n s =
      if 520 < x1.length + x2.length then .error (scriptError .pushSize)
      else xok s ((x1 ++ x2) :: rest) s.core.altStack := by
  rw [xstep_active 0x7e hc hexec]
  by_cases hl : 520 < x1.length + x2.length
  · simp [execOp, opCat, hs, hl]
  · rcases s with ⟨core, res, log, hal⟩
    simp only at hh
    subst hh
    simp only [execOp, opCat_eq hs (by omega), XState.withStack, Bool.false_eq_true,
      ite_false, hl]
    rfl

/-! ## `OP_PICK` and `OP_ROLL` under a small index -/

/-- `OP_PICK` under the encoding of `k < 2 ^ 31`: the element `k` deep
below, or failure. -/
theorem xstep_pickAt (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    {k : Nat} (hk : k < 2 ^ 31) {st : List (List UInt8)}
    (hs : s.core.stack = ScriptNum.encode (k : Int) :: st) :
    xstep ops v ctx ⟨0x79, []⟩ n s =
      match st[k]? with
      | some x => xok s (x :: st) s.core.altStack
      | none => .error (scriptError .invalidStackOperation) := by
  rw [xstep_pick hv hexec]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  simp only at hs
  subst hs
  rcases st with _ | ⟨y, rest⟩
  · rfl
  · simp only [pickOrRoll, readNumber_encode_nat hk, bind, Except.bind,
      show ¬ ((k : Int) < 0) by omega, ite_false, Int.toNat_natCast]
    cases (y :: rest)[k]? <;> rfl

/-- `OP_ROLL` under the encoding of `k < 2 ^ 31`: the element `k` deep
below moved to the top, or failure. -/
theorem xstep_rollAt (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    {k : Nat} (hk : k < 2 ^ 31) {st : List (List UInt8)}
    (hs : s.core.stack = ScriptNum.encode (k : Int) :: st) :
    xstep ops v ctx ⟨0x7a, []⟩ n s =
      match st[k]? with
      | some x => xok s (x :: st.eraseIdx k) s.core.altStack
      | none => .error (scriptError .invalidStackOperation) := by
  rw [xstep_roll hv hexec]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  simp only at hs
  subst hs
  rcases st with _ | ⟨y, rest⟩
  · rfl
  · simp only [pickOrRoll, readNumber_encode_nat hk, bind, Except.bind,
      show ¬ ((k : Int) < 0) by omega, ite_false, Int.toNat_natCast]
    cases (y :: rest)[k]? <;> rfl

/-! ## Conditionals -/

/-- `OP_IF` (`neg = false`) and `OP_NOTIF` (`neg = true`) in an executing
branch: a selector other than the empty string or `[0x01]` fails;
otherwise it is popped and a branch opens that executes when the selector
is true (`OP_IF`) or false (`OP_NOTIF`). -/
theorem xstep_opIf (b : UInt8) (neg : Bool) (hb : Opcode.ofByte b = .opIf neg)
    (hns : isOpSuccess b = false) (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) {sel : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = sel :: rest) :
    xstep ops v ctx ⟨b, []⟩ n s =
      if sel ≠ [] ∧ sel ≠ [1] then .error (scriptError .tapscriptMinimalIf)
      else if 1000 < rest.length + s.core.altStack.length then .error (scriptError .stackSize)
      else .ok (xmk s rest s.core.altStack
        ((if neg then !castToBool sel else castToBool sel) :: s.core.conditions) 1) := by
  rw [xstep_op b hb hns rfl hv hexec]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  simp only at hs
  subst hs
  simp only [execute, conditional, hv, true_and]
  by_cases h1 : sel ≠ [] ∧ sel ≠ [1]
  · simp [h1]
  · simp only [h1, ite_false, xfinish]
    rfl

/-- In tapscript, `OP_ELSE` flips the innermost open branch. -/
theorem xstep_else' (hv : ctx.sigVersion = .tapscript) {c : Bool} {cs : List Bool}
    (hcond : s.core.conditions = c :: cs)
    (hroom : s.core.stack.length + s.core.altStack.length ≤ 1000) :
    xstep ops v ctx ⟨0x67, []⟩ n s = .ok (xmk s s.core.stack s.core.altStack ((!c) :: cs) 1) := by
  rw [xstep_else hv hcond hroom]
  rfl

/-- In tapscript, `OP_ENDIF` closes the innermost open branch. -/
theorem xstep_endif' (hv : ctx.sigVersion = .tapscript) {c : Bool} {cs : List Bool}
    (hcond : s.core.conditions = c :: cs)
    (hroom : s.core.stack.length + s.core.altStack.length ≤ 1000) :
    xstep ops v ctx ⟨0x68, []⟩ n s = .ok (xmk s s.core.stack s.core.altStack cs 1) := by
  rw [xstep_endif hv hcond hroom]
  rfl

/-- A token passed over in a skipped branch: an enabled proposed opcode,
or a byte the table leaves inactive that is no conditional or disabled
opcode, of at most 520 bytes. -/
def Skippable (ops : ExtOpcodes) (sv : SigVersion) (t : Token) : Bool :=
  match ops.active sv t.opcode with
  | some _ => true
  | Option.none => !(Opcode.ofByte t.opcode).isConditional &&
    !(Opcode.ofByte t.opcode).isDisabled && decide (t.data.length ≤ 520)

/-- In a skipped tapscript branch, a skippable token only advances the
opcode position. -/
theorem xstep_skip (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = false)
    {t : Token} (ht : Skippable ops ctx.sigVersion t = true)
    (hroom : s.core.stack.length + s.core.altStack.length ≤ 1000) :
    xstep ops v ctx t n s = .ok (xmk s s.core.stack s.core.altStack s.core.conditions 1) := by
  unfold Skippable at ht
  cases hact : ops.active ctx.sigVersion t.opcode with
  | some op =>
    rw [xstep_ext_skip v n hact hexec hroom]
    rfl
  | none =>
    rw [hact] at ht
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq] at ht
    obtain ⟨⟨hcond, hdis⟩, hsize⟩ := ht
    rw [xstep_tapscript_skip hact hv hexec hsize hcond hdis hroom]
    rfl

/-- In a skipped tapscript branch, a list of skippable tokens is passed
over: the run continues with the stacks and conditionals unchanged and
the position advanced by the list's length. -/
theorem xrunTokens_skip (hv : ctx.sigVersion = .tapscript) {ts : List Token}
    (hts : ts.all (Skippable ops ctx.sigVersion) = true) (rest : List Token) {s : XState}
    (hexec : s.core.conditions.all id = false) (hh : s.halted = false)
    (hroom : s.core.stack.length + s.core.altStack.length ≤ 1000) :
    xrunTokens ops v ctx (ts ++ rest) s =
      xrunTokens ops v ctx rest
        (xmk s s.core.stack s.core.altStack s.core.conditions ts.length) := by
  induction ts generalizing s with
  | nil =>
    simp only [List.nil_append, List.length_nil]
    congr 1
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hts
    rw [List.cons_append, xrunTokens_cons_of_ok (xstep_skip hv hexec hts.1 hroom) (by simpa),
      ih hts.2 (by simpa using hexec) (by simpa) (by simpa), xmk_xmk]
    simp only [xmk_stack, xmk_altStack, xmk_conditions, List.length_cons, Nat.add_comm 1]

/-! ## Shuffles and numbers on known stacks -/

/-- A stack rearrangement on a known stack whose `shuffle` is known. -/
theorem xstep_shuf (b : UInt8) {op : Opcode} (hb : Opcode.ofByte b = op)
    (hns : isOpSuccess b = false)
    (hop : op ∈ [.twoDrop, .twoDup, .threeDup, .twoOver, .twoRot, .twoSwap, .ifDup, .drop, .dup,
      .nip, .over, .rot, .swap, .tuck]) (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) {st st' : List (List UInt8)}
    (hs : s.core.stack = st) (hsh : shuffle op st = some st') :
    xstep ops v ctx ⟨b, []⟩ n s = xok s st' s.core.altStack := by
  rw [xstep_shuffle b hb hns hop hv hexec, hs, hsh]

/-- `OP_OVER` on a known stack. -/
theorem xstep_over (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    {a b : List UInt8} {r : List (List UInt8)} (hs : s.core.stack = a :: b :: r) :
    xstep ops v ctx ⟨0x78, []⟩ n s = xok s (b :: a :: b :: r) s.core.altStack :=
  xstep_shuf 0x78 (op := .over) rfl rfl (by simp) hv hexec hs rfl

/-- `OP_SWAP` on a known stack. -/
theorem xstep_swap (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    {a b : List UInt8} {r : List (List UInt8)} (hs : s.core.stack = a :: b :: r) :
    xstep ops v ctx ⟨0x7c, []⟩ n s = xok s (b :: a :: r) s.core.altStack :=
  xstep_shuf 0x7c (op := .swap) rfl rfl (by simp) hv hexec hs rfl

/-- `OP_ROT` on a known stack. -/
theorem xstep_rot (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    {a b c : List UInt8} {r : List (List UInt8)} (hs : s.core.stack = a :: b :: c :: r) :
    xstep ops v ctx ⟨0x7b, []⟩ n s = xok s (c :: a :: b :: r) s.core.altStack :=
  xstep_shuf 0x7b (op := .rot) rfl rfl (by simp) hv hexec hs rfl

/-- `OP_2SWAP` on a known stack. -/
theorem xstep_twoSwap (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    {a b c d : List UInt8} {r : List (List UInt8)} (hs : s.core.stack = a :: b :: c :: d :: r) :
    xstep ops v ctx ⟨0x72, []⟩ n s = xok s (c :: d :: a :: b :: r) s.core.altStack :=
  xstep_shuf 0x72 (op := .twoSwap) rfl rfl (by simp) hv hexec hs rfl

/-- `OP_2DROP` on a known stack. -/
theorem xstep_twoDrop (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    {a b : List UInt8} {r : List (List UInt8)} (hs : s.core.stack = a :: b :: r) :
    xstep ops v ctx ⟨0x6d, []⟩ n s = xok s r s.core.altStack :=
  xstep_shuf 0x6d (op := .twoDrop) rfl rfl (by simp) hv hexec hs rfl

/-- `OP_ADD` on two small numbers' encodings pushes the encoding of their
sum. -/
theorem xstep_addEnc (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    {a b : Int} (ha : |a| < 2 ^ 31) (hb : |b| < 2 ^ 31) {rest : List (List UInt8)}
    (hs : s.core.stack = ScriptNum.encode b :: ScriptNum.encode a :: rest) :
    xstep ops v ctx ⟨0x93, []⟩ n s = xok s (ScriptNum.encode (a + b) :: rest) s.core.altStack := by
  rw [xstep_add hv hexec, hs]
  simp only [readNumber_encode ha, readNumber_encode hb]

/-- `OP_NUMEQUALVERIFY` on two small numbers' encodings pops them when
equal and fails otherwise. -/
theorem xstep_numEqualVerifyEnc (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) {a b : Int} (ha : |a| < 2 ^ 31)
    (hb : |b| < 2 ^ 31) {rest : List (List UInt8)}
    (hs : s.core.stack = ScriptNum.encode b :: ScriptNum.encode a :: rest) :
    xstep ops v ctx ⟨0x9d, []⟩ n s =
      if a = b then xok s rest s.core.altStack else .error (scriptError .numEqualVerify) := by
  rw [xstep_numEqualVerify hv hexec, hs]
  simp only [readNumber_encode ha, readNumber_encode hb]

/-! ## Runs through steps of known shape -/

section runs

variable {t : Token} {ts : List Token} {sf : XState} {stack alt : List (List UInt8)}

/-- A successful run through a step that fails on `c` and is otherwise
plain: `c` is false, there was room, and the rest ran. -/
theorem xrun_iteErr_inv {c : Prop} [Decidable c] {e : ExtError}
    (h : xrunTokens ops v ctx (t :: ts) s = .ok sf)
    (hstep : xstep ops v ctx t 0 s = if c then .error e else xok s stack alt)
    (hh : s.halted = false) :
    ¬ c ∧ stack.length + alt.length ≤ 1000 ∧ xrunTokens ops v ctx ts
        (xadv s stack alt) = .ok sf := by
  by_cases hc : c
  · obtain ⟨s₁, h₁, -⟩ := xrunTokens_cons_inv h
    rw [hstep] at h₁
    simp only [hc, ↓reduceIte] at h₁
    cases h₁
  · simp only [hc, ↓reduceIte] at hstep
    exact ⟨hc, xrun_xok h hstep hh⟩

/-- A successful run through a step that is plain on `c` and fails
otherwise: `c` held, there was room, and the rest ran. -/
theorem xrun_iteOk_inv {c : Prop} [Decidable c] {e : ExtError}
    (h : xrunTokens ops v ctx (t :: ts) s = .ok sf)
    (hstep : xstep ops v ctx t 0 s = if c then xok s stack alt else .error e)
    (hh : s.halted = false) :
    c ∧ stack.length + alt.length ≤ 1000 ∧ xrunTokens ops v ctx ts (xadv s stack alt) = .ok sf := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at hstep
    exact ⟨hc, xrun_xok h hstep hh⟩
  · obtain ⟨s₁, h₁, -⟩ := xrunTokens_cons_inv h
    rw [hstep] at h₁
    simp only [hc, ↓reduceIte] at h₁
    cases h₁

/-- A successful run through a step that is plain on the element an
option names and fails on `none`: the element exists, there was room, and
the rest ran. -/
theorem xrun_opt_inv {α : Type} {o : Option α} {f : α → List (List UInt8)}
    {e : ExtError}
    (h : xrunTokens ops v ctx (t :: ts) s = .ok sf)
    (hstep : xstep ops v ctx t 0 s =
      match o with
      | some x => xok s (f x) alt
      | none => .error e)
    (hh : s.halted = false) :
    ∃ x, o = some x ∧ (f x).length + alt.length ≤ 1000 ∧
      xrunTokens ops v ctx ts (xadv s (f x) alt) = .ok sf := by
  cases ho : o with
  | none =>
    obtain ⟨s₁, h₁, -⟩ := xrunTokens_cons_inv h
    rw [hstep, ho] at h₁
    cases h₁
  | some x =>
    rw [ho] at hstep
    exact ⟨x, rfl, xrun_xok h hstep hh⟩

/-- A run through a step that is plain unless `c`, with `c` false and
room, continues from the advanced state. -/
theorem xrun_iteErr_eq {c : Prop} [Decidable c] {e : ExtError}
    (hstep : xstep ops v ctx t 0 s = if c then .error e else xok s stack alt)
    (hc : ¬ c) (hh : s.halted = false) (hroom : stack.length + alt.length ≤ 1000) :
    xrunTokens ops v ctx (t :: ts) s = xrunTokens ops v ctx ts (xadv s stack alt) := by
  simp only [hc, ↓reduceIte] at hstep
  exact xrunTokens_cons_xok_eq hstep hh hroom

/-- A run through a step that is plain when `c`, with `c` and room,
continues from the advanced state. -/
theorem xrun_iteOk_eq {c : Prop} [Decidable c] {e : ExtError}
    (hstep : xstep ops v ctx t 0 s = if c then xok s stack alt else .error e)
    (hc : c) (hh : s.halted = false) (hroom : stack.length + alt.length ≤ 1000) :
    xrunTokens ops v ctx (t :: ts) s = xrunTokens ops v ctx ts (xadv s stack alt) := by
  simp only [hc, ↓reduceIte] at hstep
  exact xrunTokens_cons_xok_eq hstep hh hroom

/-- A run through a step that is plain on a present element, with the
element present and room, continues from the advanced state. -/
theorem xrun_opt_eq {α : Type} {o : Option α} {f : α → List (List UInt8)}
    {e : ExtError} {x : α}
    (hstep : xstep ops v ctx t 0 s =
      match o with
      | some x => xok s (f x) alt
      | none => .error e)
    (ho : o = some x) (hh : s.halted = false) (hroom : (f x).length + alt.length ≤ 1000) :
    xrunTokens ops v ctx (t :: ts) s = xrunTokens ops v ctx ts (xadv s (f x) alt) := by
  rw [ho] at hstep
  exact xrunTokens_cons_xok_eq hstep hh hroom

/-- A successful run through a step that is plain on a read value and
fails on a read error: the read succeeded, there was room, and the rest
ran. -/
theorem xrun_exc_inv {r : Except ScriptError Int} {f : Int → List (List UInt8)}
    (h : xrunTokens ops v ctx (t :: ts) s = .ok sf)
    (hstep : xstep ops v ctx t 0 s =
      match r with
      | .ok m => xok s (f m) alt
      | .error e => .error (scriptError e))
    (hh : s.halted = false) :
    ∃ m, r = .ok m ∧ (f m).length + alt.length ≤ 1000 ∧
      xrunTokens ops v ctx ts (xadv s (f m) alt) = .ok sf := by
  cases hr : r with
  | error e =>
    obtain ⟨s₁, h₁, -⟩ := xrunTokens_cons_inv h
    rw [hstep, hr] at h₁
    cases h₁
  | ok m =>
    rw [hr] at hstep
    exact ⟨m, rfl, xrun_xok h hstep hh⟩

/-- A run through a step that is plain on a read value, with the read
succeeding and room, continues from the advanced state. -/
theorem xrun_exc_eq {r : Except ScriptError Int} {f : Int → List (List UInt8)} {m : Int}
    (hstep : xstep ops v ctx t 0 s =
      match r with
      | .ok m => xok s (f m) alt
      | .error e => .error (scriptError e))
    (hr : r = .ok m) (hh : s.halted = false) (hroom : (f m).length + alt.length ≤ 1000) :
    xrunTokens ops v ctx (t :: ts) s = xrunTokens ops v ctx ts (xadv s (f m) alt) := by
  rw [hr] at hstep
  exact xrunTokens_cons_xok_eq hstep hh hroom

end runs

/-! ## Signatures and lock times -/

/-- `s` with a new validation weight. -/
def xweight (s : XState) (w : Int) : XState :=
  { s with core := { s.core with validationWeight := w } }

/-- The new weight. -/
@[simp] theorem xweight_weight (s : XState) (w : Int) :
    (xweight s w).core.validationWeight = w := rfl
/-- The stack is kept. -/
@[simp] theorem xweight_stack (s : XState) (w : Int) :
    (xweight s w).core.stack = s.core.stack := rfl
/-- The altstack is kept. -/
@[simp] theorem xweight_altStack (s : XState) (w : Int) :
    (xweight s w).core.altStack = s.core.altStack := rfl
/-- The conditionals are kept. -/
@[simp] theorem xweight_conditions (s : XState) (w : Int) :
    (xweight s w).core.conditions = s.core.conditions := rfl
/-- The code separator is kept. -/
@[simp] theorem xweight_codeSeparator (s : XState) (w : Int) :
    (xweight s w).core.codeSeparator = s.core.codeSeparator := rfl
/-- The halt flag is kept. -/
@[simp] theorem xweight_halted (s : XState) (w : Int) :
    (xweight s w).halted = s.halted := rfl
/-- The log is kept. -/
@[simp] theorem xweight_log (s : XState) (w : Int) :
    (xweight s w).log = s.log := rfl
/-- The residual is kept. -/
@[simp] theorem xweight_residual (s : XState) (w : Int) :
    (xweight s w).residual = s.residual := rfl

/-- The checks a tapscript `OP_CHECKSIGVERIFY` of `sig` under `key` makes
at weight `w`, with no executed `OP_CODESEPARATOR`: a non-empty signature,
50 weight left, a non-empty key, and for a 32-byte key a valid Schnorr
signature (other key lengths are BIP342's unknown key types). -/
def SigPasses (ctx : Context) (sig key : List UInt8) (w : Int) : Prop :=
  sig ≠ [] ∧ 0 ≤ w - 50 ∧ key ≠ [] ∧
    (key.length = 32 → ctx.checker.checkSchnorr sig key 0xFFFFFFFF = .ok ())

/-- `OP_CHECKLOCKTIMEVERIFY` passes on top element `x`: unless BIP65 is off,
`x` reads as a non-negative number of at most five bytes that the
transaction satisfies. -/
def CltvPasses (ctx : Context) (x : List UInt8) : Prop :=
  ctx.flags.checkLockTimeVerify = true →
    ∃ n, ScriptNum.read false 5 x = some n ∧ 0 ≤ n ∧ ctx.checker.checkLockTime n = true

set_option linter.flexible false in
-- Each case's `simp` leaves an equivalence that the following term closes.
/-- `OP_CHECKSIGVERIFY` on a known stack with no executed code separator,
as its checks. -/
theorem checkSig_verify_any {st : ExecState} {key sig : List UInt8} {rest : List (List UInt8)}
    (hv : ctx.sigVersion = .tapscript) (hcs : st.codeSeparator = Option.none)
    (hstack : st.stack = key :: sig :: rest) :
    (∀ st', checkSig ctx true st = .ok st' ↔ SigPasses ctx sig key st.validationWeight ∧
      st' = { st with stack := rest, validationWeight := st.validationWeight - 50 }) := by
  intro st'
  unfold checkSig checkSignature
  rw [hstack, hv]
  simp only [codeSeparatorPosition, hcs, Option.bind_none, Option.getD_none, SigPasses]
  by_cases h0 : sig = []
  · subst h0
    by_cases hk : key = []
    · subst hk; simp [bind, Except.bind]
    · have hke : key.isEmpty = false := by cases key <;> simp_all
      simp [hke, bind, Except.bind]
  · have hne : sig.isEmpty = false := by cases sig <;> simp_all
    by_cases hw : st.validationWeight - 50 < 0
    · simp [hne, hw, bind, Except.bind]; omega
    · by_cases hk : key = []
      · subst hk; simp [hne, hw, bind, Except.bind]
      · have hke : key.isEmpty = false := by cases key <;> simp_all
        have hw' : 0 ≤ st.validationWeight - 50 := by omega
        by_cases h32 : key.length = 32
        · cases hc : ctx.checker.checkSchnorr sig key 0xFFFFFFFF
          · simp [hne, hw, hke, h32, bind, Except.bind]
          · simp [hne, hw, hke, h32, h0, hk, bind, Except.bind]
            exact ⟨fun h => ⟨by omega, h.symm⟩, fun h => h.2.symm⟩
        · simp [hne, hw, hke, h32, h0, hk, bind, Except.bind]
          exact ⟨fun h => ⟨by omega, h.symm⟩, fun h => h.2.symm⟩

/-- A successful run through `OP_CHECKSIGVERIFY` on `key sig …` with no
executed code separator: the checks passed, and the rest ran from the
popped state with 50 less weight. -/
theorem xrun_checkSigVerify_inv (hv : ctx.sigVersion = .tapscript) {ts : List Token}
    {sf : XState} (h : xrunTokens ops v ctx (⟨0xad, []⟩ :: ts) s = .ok sf)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    (hcs : s.core.codeSeparator = Option.none) {key sig : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = key :: sig :: rest) :
    SigPasses ctx sig key s.core.validationWeight ∧
      xrunTokens ops v ctx ts
        (xmk (xweight s (s.core.validationWeight - 50)) rest s.core.altStack
          s.core.conditions 1) = .ok sf := by
  obtain ⟨s₁, h₁, hr⟩ := xrunTokens_cons_inv h
  rw [xstep_checkSigVerify hv hexec] at h₁
  cases hc : checkSig ctx true s.core with
  | error e => rw [hc] at h₁; cases h₁
  | ok st' =>
    obtain ⟨hp, rfl⟩ := (checkSig_verify_any hv hcs hs st').mp hc
    rw [hc, xfinish_ok_eq_ok_iff] at h₁
    obtain ⟨-, rfl⟩ := h₁
    exact ⟨hp, hr hh⟩

/-- A run through a passing `OP_CHECKSIGVERIFY` continues from the popped
state with 50 less weight. -/
theorem xrun_checkSigVerify_eq (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    (hcs : s.core.codeSeparator = Option.none) {key sig : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = key :: sig :: rest) (hp : SigPasses ctx sig key s.core.validationWeight)
    (hroom : rest.length + s.core.altStack.length ≤ 1000) {ts : List Token} :
    xrunTokens ops v ctx (⟨0xad, []⟩ :: ts) s =
      xrunTokens ops v ctx ts
        (xmk (xweight s (s.core.validationWeight - 50)) rest s.core.altStack
          s.core.conditions 1) := by
  have hc := (checkSig_verify_any hv hcs hs _).mpr ⟨hp, rfl⟩
  refine xrunTokens_cons_of_ok ?_ hh
  rw [xstep_checkSigVerify hv hexec, hc, xfinish_ok_eq_ok_iff]
  exact ⟨by simpa using hroom, rfl⟩

/-- `OP_CHECKLOCKTIMEVERIFY` on a known stack, as its check. -/
theorem checkLockTimeVerify_ok_iff {st : ExecState} {x : List UInt8} {rest : List (List UInt8)}
    (hstack : st.stack = x :: rest) (st' : ExecState) :
    checkLockTimeVerify ctx st = .ok st' ↔ CltvPasses ctx x ∧ st' = st := by
  unfold checkLockTimeVerify CltvPasses
  rw [hstack]
  cases hf : ctx.flags.checkLockTimeVerify
  · simp only [Bool.not_false, ↓reduceIte, Except.ok.injEq, Bool.false_eq_true, false_implies,
      true_and]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, true_implies]
    cases hr : ScriptNum.read false 5 x with
    | none => simp
    | some n =>
      by_cases hn : n < 0
      · simp [hn]
      · cases hc : ctx.checker.checkLockTime n
        · simp [hn, hc]
        · simp only [hn, hc, ↓reduceIte, Except.ok.injEq, Option.some.injEq]
          constructor
          · intro h; exact ⟨⟨n, rfl, by omega, hc⟩, h.symm⟩
          · rintro ⟨-, rfl⟩; rfl

/-- A successful run through `OP_CHECKLOCKTIMEVERIFY` on `x …`: the check
passed and the rest ran with the stack unchanged. -/
theorem xrun_cltv_inv (hv : ctx.sigVersion = .tapscript) {ts : List Token} {sf : XState}
    (h : xrunTokens ops v ctx (⟨0xb1, []⟩ :: ts) s = .ok sf)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {x : List UInt8} {rest : List (List UInt8)} (hs : s.core.stack = x :: rest) :
    CltvPasses ctx x ∧ xrunTokens ops v ctx ts (xadv s (x :: rest) s.core.altStack) = .ok sf := by
  obtain ⟨s₁, h₁, hr⟩ := xrunTokens_cons_inv h
  rw [xstep_checkLockTimeVerify hv hexec] at h₁
  cases hc : checkLockTimeVerify ctx s.core with
  | error e => rw [hc] at h₁; cases h₁
  | ok st' =>
    obtain ⟨hp, rfl⟩ := (checkLockTimeVerify_ok_iff hs st').mp hc
    rw [hc, xfinish_ok_eq_ok_iff] at h₁
    obtain ⟨-, rfl⟩ := h₁
    refine ⟨hp, ?_⟩
    have := hr hh
    rw [← hs]
    exact this

/-- A run through a passing `OP_CHECKLOCKTIMEVERIFY` continues with the
stack unchanged. -/
theorem xrun_cltv_eq (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {x : List UInt8} {rest : List (List UInt8)} (hs : s.core.stack = x :: rest)
    (hp : CltvPasses ctx x) (hroom : rest.length + 1 + s.core.altStack.length ≤ 1000)
    {ts : List Token} :
    xrunTokens ops v ctx (⟨0xb1, []⟩ :: ts) s =
      xrunTokens ops v ctx ts (xadv s (x :: rest) s.core.altStack) := by
  have hc := (checkLockTimeVerify_ok_iff hs _).mpr ⟨hp, rfl⟩
  refine xrunTokens_cons_of_ok ?_ hh
  rw [xstep_checkLockTimeVerify hv hexec, hc, xfinish_ok_eq_ok_iff]
  refine ⟨by simp [hs]; omega, ?_⟩
  rw [← hs]
  rfl

/-! ## `OP_CHECKCONTRACTVERIFY` -/

/-- BIP 443's checks on popped operands passing with amount-rule state
`s₁`: the index names an input or output that exists, the naked key and
the tweaked key exist, the target pays to that key, and the amount rule
succeeds from `s`. -/
def CcvPasses (v : TxView) (mode : CcvMode) (taptree pk index data : List UInt8)
    (s s₁ : XState) : Prop :=
  ∃ i target naked key, ccvIndex v index = some i ∧ ccvTarget v mode i = some target ∧
    ccvNakedKey v pk = some naked ∧ ccvKey naked data (ccvTaptree v taptree) = some key ∧
    target.scriptPubKey.code.val = p2trScript key ∧ ccvAmount mode i target s = .ok s₁

/-- `ccvCheck` succeeds exactly when its checks pass. -/
theorem ccvCheck_eq_ok_iff {mode : CcvMode} {taptree pk index data : List UInt8} {s s₁ : XState} :
    ccvCheck v mode taptree pk index data s = .ok s₁ ↔ CcvPasses v mode taptree pk index data s s₁
        := by
  unfold ccvCheck CcvPasses
  cases hi : ccvIndex v index with
  | none => simp
  | some i =>
    cases ht : ccvTarget v mode i with
    | none => simp [ht]
    | some target =>
      cases hn : ccvNakedKey v pk with
      | none => simp [ht]
      | some naked =>
        cases hk : ccvKey naked data (ccvTaptree v taptree) with
        | none => simp [ht, hk]
        | some key =>
          by_cases he : target.scriptPubKey.code.val = p2trScript key <;> simp [ht, hk, he]

/-- The amount rule never halts. -/
theorem ccvAmount_halted {mode : CcvMode} {i : Nat} {target : TxOut} {s s₁ : XState}
    (h : ccvAmount mode i target s = .ok s₁) : s₁.halted = s.halted := by
  unfold ccvAmount at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · cases h; rfl
  · cases h; rfl

/-- The state after a check whose amount rule left `s₁`: the opcode
position advanced. -/
def ccvNext (s₁ : XState) : XState :=
  { s₁ with core := { s₁.core with opcodePosition := s₁.core.opcodePosition + 1 } }

section ccvNext

variable (s : XState)

/-- The stack is kept. -/
@[simp] theorem ccvNext_stack : (ccvNext s).core.stack = s.core.stack := rfl
/-- The altstack is kept. -/
@[simp] theorem ccvNext_altStack : (ccvNext s).core.altStack = s.core.altStack := rfl
/-- The conditionals are kept. -/
@[simp] theorem ccvNext_conditions : (ccvNext s).core.conditions = s.core.conditions := rfl
/-- The code separator is kept. -/
@[simp] theorem ccvNext_codeSeparator :
    (ccvNext s).core.codeSeparator = s.core.codeSeparator := rfl
/-- The weight is kept. -/
@[simp] theorem ccvNext_validationWeight :
    (ccvNext s).core.validationWeight = s.core.validationWeight := rfl
/-- The halt flag is kept. -/
@[simp] theorem ccvNext_halted : (ccvNext s).halted = s.halted := rfl
/-- The log is kept. -/
@[simp] theorem ccvNext_log : (ccvNext s).log = s.log := rfl
/-- The residual is kept. -/
@[simp] theorem ccvNext_residual : (ccvNext s).residual = s.residual := rfl

/-- `withStack` sets the stack. -/
@[simp] theorem withStack_stack (st : List (List UInt8)) : (s.withStack st).core.stack = st := rfl
/-- `withStack` keeps the altstack. -/
@[simp] theorem withStack_altStack (st : List (List UInt8)) :
    (s.withStack st).core.altStack = s.core.altStack := rfl
/-- `withStack` keeps the conditionals. -/
@[simp] theorem withStack_conditions (st : List (List UInt8)) :
    (s.withStack st).core.conditions = s.core.conditions := rfl
/-- `withStack` keeps the code separator. -/
@[simp] theorem withStack_codeSeparator (st : List (List UInt8)) :
    (s.withStack st).core.codeSeparator = s.core.codeSeparator := rfl
/-- `withStack` keeps the halt flag. -/
@[simp] theorem withStack_halted (st : List (List UInt8)) : (s.withStack st).halted = s.halted :=
  rfl
/-- `withStack` keeps the log. -/
@[simp] theorem withStack_log (st : List (List UInt8)) : (s.withStack st).log = s.log := rfl
/-- `withStack` keeps the residual. -/
@[simp] theorem withStack_residual (st : List (List UInt8)) :
    (s.withStack st).residual = s.residual := rfl

end ccvNext

/-- A successful run through `OP_CHECKCONTRACTVERIFY` with a defined mode
on a known stack: the checks passed on the popped state and the rest ran
from the amount rule's state. -/
theorem xrun_ccv_inv {b : UInt8} (hb : ops.active ctx.sigVersion b = some .ccv)
    {ts : List Token} {sf : XState} (h : xrunTokens ops v ctx (⟨b, []⟩ :: ts) s = .ok sf)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {modeItem taptree pk index data : List UInt8} {rest : List (List UInt8)} {mode : CcvMode}
    (hs : s.core.stack = modeItem :: taptree :: pk :: index :: data :: rest)
    (hm : ScriptNum.read true 4 modeItem = some mode.toInt) :
    ∃ s₁, CcvPasses v mode taptree pk index data (s.withStack rest) s₁ ∧
      xrunTokens ops v ctx ts (ccvNext s₁) = .ok sf := by
  have hop : opCcv v s = ccvCheck v mode taptree pk index data (s.withStack rest) := by
    simp [opCcv, hs, readMinimal, hm, bind, Except.bind]
  obtain ⟨s', h', hr⟩ := xrunTokens_cons_inv h
  rw [xstep_active b hb hexec] at h'
  simp only [execOp, hop] at h'
  cases hc : ccvCheck v mode taptree pk index data (s.withStack rest) with
  | error e => rw [hc] at h'; cases h'
  | ok s₁ =>
    have hp := ccvCheck_eq_ok_iff.mp hc
    obtain ⟨_, _, _, _, _, _, _, _, _, ha⟩ := id hp
    have hh₁ : s₁.halted = false := by rw [ccvAmount_halted ha]; exact hh
    have hc' : (s₁.halted = true) = False := by simp [hh₁]
    rw [hc] at h'
    simp only [hc', ite_false, xfinish_ok_eq_ok_iff] at h'
    obtain ⟨-, rfl⟩ := h'
    exact ⟨s₁, hp, hr hh₁⟩

/-- A run through `OP_CHECKCONTRACTVERIFY` whose checks pass continues from
the amount rule's state. -/
theorem xrun_ccv_eq {b : UInt8} (hb : ops.active ctx.sigVersion b = some .ccv)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {modeItem taptree pk index data : List UInt8} {rest : List (List UInt8)} {mode : CcvMode}
    (hs : s.core.stack = modeItem :: taptree :: pk :: index :: data :: rest)
    (hm : ScriptNum.read true 4 modeItem = some mode.toInt) {s₁ : XState}
    (hp : CcvPasses v mode taptree pk index data (s.withStack rest) s₁)
    (hroom : rest.length + s.core.altStack.length ≤ 1000) {ts : List Token} :
    xrunTokens ops v ctx (⟨b, []⟩ :: ts) s = xrunTokens ops v ctx ts (ccvNext s₁) := by
  have hop : opCcv v s = ccvCheck v mode taptree pk index data (s.withStack rest) := by
    simp [opCcv, hs, readMinimal, hm, bind, Except.bind]
  obtain ⟨_, _, _, _, _, _, _, _, _, ha⟩ := id hp
  have hh₁ : s₁.halted = false := by rw [ccvAmount_halted ha]; exact hh
  have hc' : (s₁.halted = true) = False := by simp [hh₁]
  have hst : s₁.core.stack = rest ∧ s₁.core.altStack = s.core.altStack := by
    unfold ccvAmount at ha
    split at ha
    · cases ha; exact ⟨rfl, rfl⟩
    · split at ha
      · cases ha
      · cases ha; exact ⟨rfl, rfl⟩
    · cases ha; exact ⟨rfl, rfl⟩
  refine xrunTokens_cons_of_ok ?_ hh₁
  rw [xstep_active b hb hexec]
  simp only [execOp, hop, ccvCheck_eq_ok_iff.mpr hp, hc', ite_false, xfinish_ok_eq_ok_iff]
  exact ⟨by rw [hst.1, hst.2]; exact hroom, rfl⟩

/-! ## Altstack moves and conditionals in runs -/

/-- `OP_TOALTSTACK` on a known stack. -/
theorem xstep_toAlt (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    {x : List UInt8} {rest : List (List UInt8)} (hs : s.core.stack = x :: rest) :
    xstep ops v ctx ⟨0x6b, []⟩ n s = xok s rest (x :: s.core.altStack) := by
  rw [xstep_toAltStack hv hexec, hs]

/-- `OP_FROMALTSTACK` on a known altstack. -/
theorem xstep_fromAlt (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    {x : List UInt8} {rest : List (List UInt8)} (ha : s.core.altStack = x :: rest) :
    xstep ops v ctx ⟨0x6c, []⟩ n s = xok s (x :: s.core.stack) rest := by
  rw [xstep_fromAltStack hv hexec, ha]

/-- A successful run through `OP_IF` (`neg = false`) or `OP_NOTIF`
(`neg = true`) in an executing branch: the selector was `[]` or `[0x01]`,
and the rest ran in the opened branch. -/
theorem xrun_opIf_inv (b : UInt8) (neg : Bool) (hb : Opcode.ofByte b = .opIf neg)
    (hns : isOpSuccess b = false) (hv : ctx.sigVersion = .tapscript) {ts : List Token}
    {sf : XState} (h : xrunTokens ops v ctx (⟨b, []⟩ :: ts) s = .ok sf)
    (hexec : s.core.conditions.all id = true) {sel : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = sel :: rest) (hh : s.halted = false) :
    (sel = [] ∨ sel = [1]) ∧ rest.length + s.core.altStack.length ≤ 1000 ∧
      xrunTokens ops v ctx ts (xmk s rest s.core.altStack
        ((if neg then !castToBool sel else castToBool sel) :: s.core.conditions) 1) = .ok sf := by
  obtain ⟨s₁, h₁, hr⟩ := xrunTokens_cons_inv h
  rw [xstep_opIf b neg hb hns hv hexec hs] at h₁
  by_cases hsel : sel ≠ [] ∧ sel ≠ [1]
  · simp only [hsel, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h₁
    cases h₁
  · by_cases hr' : 1000 < rest.length + s.core.altStack.length
    · simp only [hsel, hr', ↓reduceIte] at h₁
      cases h₁
    · simp only [hsel, hr', ↓reduceIte, Except.ok.injEq] at h₁
      subst h₁
      refine ⟨?_, by omega, hr hh⟩
      by_cases h0 : sel = []
      · exact .inl h0
      · exact .inr (by by_contra h1; exact hsel ⟨h0, h1⟩)

/-- A run through `OP_IF`/`OP_NOTIF` on a minimal selector, with room,
continues in the opened branch. -/
theorem xrun_opIf_eq (b : UInt8) (neg : Bool) (hb : Opcode.ofByte b = .opIf neg)
    (hns : isOpSuccess b = false) (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) {sel : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = sel :: rest) (hsel : sel = [] ∨ sel = [1]) (hh : s.halted = false)
    (hroom : rest.length + s.core.altStack.length ≤ 1000) {ts : List Token} :
    xrunTokens ops v ctx (⟨b, []⟩ :: ts) s =
      xrunTokens ops v ctx ts (xmk s rest s.core.altStack
        ((if neg then !castToBool sel else castToBool sel) :: s.core.conditions) 1) := by
  refine xrunTokens_cons_of_ok ?_ hh
  rw [xstep_opIf b neg hb hns hv hexec hs]
  have : ¬ (sel ≠ [] ∧ sel ≠ [1]) := by rcases hsel with rfl | rfl <;> simp
  simp only [this, show ¬ 1000 < rest.length + s.core.altStack.length by omega, ↓reduceIte]

/-- A run through `OP_ELSE` flips the innermost branch. -/
theorem xrun_else_eq (hv : ctx.sigVersion = .tapscript) {c : Bool} {cs : List Bool}
    (hcond : s.core.conditions = c :: cs) (hh : s.halted = false)
    (hroom : s.core.stack.length + s.core.altStack.length ≤ 1000) {ts : List Token} :
    xrunTokens ops v ctx (⟨0x67, []⟩ :: ts) s =
      xrunTokens ops v ctx ts (xmk s s.core.stack s.core.altStack ((!c) :: cs) 1) :=
  xrunTokens_cons_of_ok (xstep_else' hv hcond hroom) hh

/-- A run through `OP_ENDIF` closes the innermost branch. -/
theorem xrun_endif_eq (hv : ctx.sigVersion = .tapscript) {c : Bool} {cs : List Bool}
    (hcond : s.core.conditions = c :: cs) (hh : s.halted = false)
    (hroom : s.core.stack.length + s.core.altStack.length ≤ 1000) {ts : List Token} :
    xrunTokens ops v ctx (⟨0x68, []⟩ :: ts) s =
      xrunTokens ops v ctx ts (xmk s s.core.stack s.core.altStack cs 1) :=
  xrunTokens_cons_of_ok (xstep_endif' hv hcond hroom) hh

/-! ## `OP_PICK` and `OP_ROLL` in runs -/

/-- A successful run through `OP_PICK` under a small index: the element
exists and the rest ran with its copy on top. -/
theorem xrun_pickAt_inv (hv : ctx.sigVersion = .tapscript) {ts : List Token} {sf : XState}
    (h : xrunTokens ops v ctx (⟨0x79, []⟩ :: ts) s = .ok sf)
    (hexec : s.core.conditions.all id = true) {k : Nat} (hk : k < 2 ^ 31)
    {st : List (List UInt8)} (hs : s.core.stack = ScriptNum.encode (k : Int) :: st)
    (hh : s.halted = false) :
    ∃ x, st[k]? = some x ∧ (x :: st).length + s.core.altStack.length ≤ 1000 ∧
      xrunTokens ops v ctx ts (xadv s (x :: st) s.core.altStack) = .ok sf :=
  by
  have hstep := xstep_pickAt (ops := ops) (v := v) (n := 0) hv hexec hk hs
  cases hx : st[k]? with
  | none =>
    obtain ⟨s₁, h₁, -⟩ := xrunTokens_cons_inv h
    rw [hstep, hx] at h₁
    cases h₁
  | some x =>
    rw [hx] at hstep
    exact ⟨x, rfl, xrun_xok h hstep hh⟩

/-- A successful run through `OP_ROLL` under a small index: the element
exists and the rest ran with it moved to the top. -/
theorem xrun_rollAt_inv (hv : ctx.sigVersion = .tapscript) {ts : List Token} {sf : XState}
    (h : xrunTokens ops v ctx (⟨0x7a, []⟩ :: ts) s = .ok sf)
    (hexec : s.core.conditions.all id = true) {k : Nat} (hk : k < 2 ^ 31)
    {st : List (List UInt8)} (hs : s.core.stack = ScriptNum.encode (k : Int) :: st)
    (hh : s.halted = false) :
    ∃ x, st[k]? = some x ∧ (x :: st.eraseIdx k).length + s.core.altStack.length ≤ 1000 ∧
      xrunTokens ops v ctx ts (xadv s (x :: st.eraseIdx k) s.core.altStack) = .ok sf :=
  by
  have hstep := xstep_rollAt (ops := ops) (v := v) (n := 0) hv hexec hk hs
  cases hx : st[k]? with
  | none =>
    obtain ⟨s₁, h₁, -⟩ := xrunTokens_cons_inv h
    rw [hstep, hx] at h₁
    cases h₁
  | some x =>
    rw [hx] at hstep
    exact ⟨x, rfl, xrun_xok h hstep hh⟩

/-- A run through `OP_PICK` under a small index naming an element, with
room, continues with its copy on top. -/
theorem xrun_pickAt_eq (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) {k : Nat} (hk : k < 2 ^ 31)
    {st : List (List UInt8)} (hs : s.core.stack = ScriptNum.encode (k : Int) :: st)
    {x : List UInt8} (hx : st[k]? = some x) (hh : s.halted = false)
    (hroom : (x :: st).length + s.core.altStack.length ≤ 1000) {ts : List Token} :
    xrunTokens ops v ctx (⟨0x79, []⟩ :: ts) s =
      xrunTokens ops v ctx ts (xadv s (x :: st) s.core.altStack) :=
  by
  have hstep := xstep_pickAt (ops := ops) (v := v) (n := 0) hv hexec hk hs
  rw [hx] at hstep
  exact xrunTokens_cons_xok_eq hstep hh hroom

/-- A run through `OP_ROLL` under a small index naming an element, with
room, continues with it moved to the top. -/
theorem xrun_rollAt_eq (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) {k : Nat} (hk : k < 2 ^ 31)
    {st : List (List UInt8)} (hs : s.core.stack = ScriptNum.encode (k : Int) :: st)
    {x : List UInt8} (hx : st[k]? = some x) (hh : s.halted = false)
    (hroom : (x :: st.eraseIdx k).length + s.core.altStack.length ≤ 1000) {ts : List Token} :
    xrunTokens ops v ctx (⟨0x7a, []⟩ :: ts) s =
      xrunTokens ops v ctx ts (xadv s (x :: st.eraseIdx k) s.core.altStack) :=
  by
  have hstep := xstep_rollAt (ops := ops) (v := v) (n := 0) hv hexec hk hs
  rw [hx] at hstep
  exact xrunTokens_cons_xok_eq hstep hh hroom

/-! ## `OP_TX` output reads in runs -/

/-- A successful run through `OP_TX` with the selector `0x4300` on an index
reading as `j`: output `j` exists and the rest ran with its scriptPubKey
and amount pushed. -/
theorem xrun_txOutput_inv {b : UInt8} (hb : ops.active ctx.sigVersion b = some .tx)
    {ts : List Token} {sf : XState} (h : xrunTokens ops v ctx (⟨b, []⟩ :: ts) s = .ok sf)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {idxItem : List UInt8} {j : Nat} {rest : List (List UInt8)}
    (hs : s.core.stack = ScriptNum.encode selOutputSingle :: idxItem :: rest)
    (hidx : ScriptNum.read true 4 idxItem = some (j : Int)) :
    ∃ out, v.outputs[j]? = some out ∧
      xrunTokens ops v ctx ts
        (xadv s (out.scriptPubKey.code.val :: le64 out.value :: rest) s.core.altStack) = .ok sf :=
            by
  have hstep := xstep_txOutput (v := v) (n := 0) hb hexec hh hs hidx
  cases hout : v.outputs[j]? with
  | none =>
    obtain ⟨s₁, h₁, -⟩ := xrunTokens_cons_inv h
    rw [hstep, hout] at h₁
    cases h₁
  | some out =>
    rw [hout] at hstep
    exact ⟨out, rfl, (xrun_xok h hstep hh).2⟩

/-- A run through `OP_TX` with the selector `0x4300` on an index naming an
existing output, with room, continues with its scriptPubKey and amount
pushed. -/
theorem xrun_txOutput_eq {b : UInt8} (hb : ops.active ctx.sigVersion b = some .tx)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {idxItem : List UInt8} {j : Nat} {rest : List (List UInt8)}
    (hs : s.core.stack = ScriptNum.encode selOutputSingle :: idxItem :: rest)
    (hidx : ScriptNum.read true 4 idxItem = some (j : Int)) {out : TxOut}
    (hout : v.outputs[j]? = some out) (hroom : rest.length + 2 + s.core.altStack.length ≤ 1000)
    {ts : List Token} :
    xrunTokens ops v ctx (⟨b, []⟩ :: ts) s =
      xrunTokens ops v ctx ts
        (xadv s (out.scriptPubKey.code.val :: le64 out.value :: rest) s.core.altStack) := by
  have hstep := xstep_txOutput (v := v) (n := 0) hb hexec hh hs hidx
  rw [hout] at hstep
  exact xrunTokens_cons_xok_eq hstep hh (by simp; omega)

/-- `s` with a new residual and log. -/
def xlog (s : XState) (r : UInt64) (l : List CcvEvent) : XState :=
  { s with residual := r, log := l }

/-- The new residual. -/
@[simp] theorem xlog_residual (s : XState) (r : UInt64) (l : List CcvEvent) :
    (xlog s r l).residual = r := rfl
/-- The new log. -/
@[simp] theorem xlog_log (s : XState) (r : UInt64) (l : List CcvEvent) :
    (xlog s r l).log = l := rfl
/-- The core state is kept. -/
@[simp] theorem xlog_core (s : XState) (r : UInt64) (l : List CcvEvent) :
    (xlog s r l).core = s.core := rfl
/-- The halt flag is kept. -/
@[simp] theorem xlog_halted (s : XState) (r : UInt64) (l : List CcvEvent) :
    (xlog s r l).halted = s.halted := rfl

/-- Reading an encoding back gives the number, which is then small. -/
theorem readNumber_encode_eq {a x : Int} (h : readNumber (ScriptNum.encode a) = .ok x) :
    x = a ∧ |a| < 2 ^ 31 := by
  have hx := abs_lt_of_readNumber h
  unfold readNumber at h
  split at h
  · rename_i m hm
    cases h
    have := ((ScriptNum.read_eq_some_iff _ _ _ _).mp hm).2.2
    rw [ScriptNum.decode_encode] at this
    subst this
    exact ⟨rfl, hx⟩
  · cases h

/-- A successful run through `OP_ADD` on two encodings: both are small and
the rest ran with their sum's encoding. -/
theorem xrun_addEnc_inv (hv : ctx.sigVersion = .tapscript) {ts : List Token} {sf : XState}
    (h : xrunTokens ops v ctx (⟨0x93, []⟩ :: ts) s = .ok sf)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false) {a b : Int}
    {rest : List (List UInt8)}
        (hs : s.core.stack = ScriptNum.encode b :: ScriptNum.encode a :: rest) :
    |a| < 2 ^ 31 ∧ |b| < 2 ^ 31 ∧
      xrunTokens ops v ctx ts (xadv s (ScriptNum.encode (a + b) :: rest) s.core.altStack) =
        .ok sf := by
  obtain ⟨s₁, h₁, -⟩ := xrunTokens_cons_inv h
  rw [xstep_add hv hexec, hs] at h₁
  dsimp only at h₁
  cases ha : readNumber (ScriptNum.encode a) with
  | error e => rw [ha] at h₁; cases h₁
  | ok x =>
    cases hb : readNumber (ScriptNum.encode b) with
    | error e => rw [ha, hb] at h₁; cases h₁
    | ok y =>
      obtain ⟨rfl, ha'⟩ := readNumber_encode_eq ha
      obtain ⟨rfl, hb'⟩ := readNumber_encode_eq hb
      exact ⟨ha', hb', (xrun_xok h (xstep_addEnc hv hexec ha' hb' hs) hh).2⟩

end LeanScript
