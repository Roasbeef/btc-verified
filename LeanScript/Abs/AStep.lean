import LeanScript.Abs.XAbs
import LeanScript.XSteps
import LeanScript.Abs.Bytes

/-!
  # A verified abstract interpreter for program leaves

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  `astep ops v ctx t a` is one step of the extended interpreter on the
  abstract state `a : XAbs`, as an `Option` (`none`: the step fails),
  written as small functions of the record's fields for every opcode a
  layertree-style program leaf uses (`supported`). `arun` runs a token
  list, stopping at a failure or a halt.

  **Correctness** (`astep_spec`, `arun_spec`): for a tapscript context and
  supported tokens, from any concrete state with the abstract state's
  fields (`XAbs.Of`), the concrete run succeeds exactly when the abstract
  run does, and then with a state of the abstract result's fields. Both
  directions of a program leaf's correctness then reduce to evaluating
  `arun` on explicit records, by rewriting.

  `arunStep` / `arunStepAt` evaluate one token at a time by rewriting
  (`arun_cons`, then the `arun_simps` set and guard-form lemmas such as
  `read_bind`). Status: the evaluation itself is fast (the 21-token counter
  leaf flattens to a conjunction of guards in seconds), but the kernel
  check of the accumulated rewriting proofs grows quickly with the number
  of data-dependent steps (minutes past a dozen tokens with a witness-read
  number), so the program leaves proved so far (`CounterLeaf.lean`) use the
  step equations of `XSteps.lean` directly; the abstract interpreter's
  correctness theorems stand on their own.

  Checked claims:
  * `xstep_inactive`: a step on a token the table leaves inactive, in
    either branch kind, as the consensus dispatch followed by `xfinish`.
  * `execute_abs`: for a supported opcode, the consensus `execute` on a
    state with the abstract state's fields succeeds exactly when
    `aexecute` does, with the corresponding fields.
  * `execOp_abs`: the same for the proposed opcodes (`aext`).
  * `astep_spec`, `arun_spec`: the abstract interpreter is exact for
    supported tokens.
  * `xExecuteWitnessScript_eq_ok_iff_arun`: a leaf's acceptance read off
    the abstract run.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext

/-- The opcodes the abstract interpreter models. -/
def supportedOpcode : Opcode → Bool
  | .pushData | .pushNumber _ | .opIf _ | .opElse | .endIf | .verify | .toAltStack
  | .fromAltStack | .twoDrop | .twoDup | .threeDup | .twoOver | .twoRot | .twoSwap | .ifDup
  | .drop | .dup | .nip | .over | .rot | .swap | .tuck | .pick | .roll | .size | .equal _
  | .oneAdd | .abs | .add | .numEqual _ | .sha256 | .checkSig _ | .checkLockTimeVerify => true
  | _ => false

namespace XAbs

/-- The stack-size check: at most 1,000 elements on both stacks. -/
def room (a : XAbs) : Option XAbs :=
  if 1000 < a.stack.length + a.alt.length then none else some a

/-- Replace the stack. -/
def setStack (a : XAbs) (stack : List (List UInt8)) : XAbs := { a with stack := stack }

end XAbs

/-- The tapscript signature check with no executed code separator: whether
the signature is non-empty, and the remaining weight; `none` when it
fails. -/
def acheckSig (ctx : Context) (weight : Int) (sig key : List UInt8) : Option (Bool × Int) :=
  let success := !sig.isEmpty
  let w := if success then weight - 50 else weight
  if success && decide (w < 0) then none
  else if key.isEmpty then none
  else if key.length = 32 && success && !(ctx.checker.checkSchnorr sig key 0xFFFFFFFF).isOk then
    none
  else some (success, w)

/-- `OP_PICK` / `OP_ROLL` on the abstract stack. -/
def apickRoll (roll : Bool) (a : XAbs) : Option XAbs :=
  match a.stack with
  | x :: y :: rest =>
    (ScriptNum.read false 4 x).bind fun m =>
      if m < 0 then none else
      ((y :: rest)[m.toNat]?).bind fun item =>
        some (a.setStack (item :: if roll then (y :: rest).eraseIdx m.toNat else y :: rest))
  | _ => none

/-- A numeric opcode on two operands, abstractly. -/
def abinary (f : Int → Int → Int) (a : XAbs) : Option XAbs :=
  match a.stack with
  | x2 :: x1 :: rest =>
    (ScriptNum.read false 4 x1).bind fun p => (ScriptNum.read false 4 x2).bind fun q =>
      some (a.setStack (ScriptNum.encode (f p q) :: rest))
  | _ => none

/-- A numeric opcode on one operand, abstractly. -/
def aunary (f : Int → Int) (a : XAbs) : Option XAbs :=
  match a.stack with
  | x :: rest =>
    (ScriptNum.read false 4 x).bind fun p => some (a.setStack (ScriptNum.encode (f p) :: rest))
  | [] => none

/-- A supported consensus opcode in an executing branch, abstractly. -/
def aexecute (ctx : Context) (data : List UInt8) (op : Opcode) (a : XAbs) : Option XAbs :=
  match op with
  | .pushData => some (a.setStack (data :: a.stack))
  | .pushNumber m => some (a.setStack (ScriptNum.encode m :: a.stack))
  | .opIf negated =>
    match a.stack with
    | top :: rest =>
      if top ≠ [] ∧ top ≠ [1] then none
      else some { a with stack := rest,
                         conds := (if negated then !castToBool top else castToBool top) :: a.conds }
    | [] => none
  | .opElse =>
    match a.conds with
    | c :: cs => some { a with conds := (!c) :: cs }
    | [] => none
  | .endIf =>
    match a.conds with
    | _ :: cs => some { a with conds := cs }
    | [] => none
  | .verify =>
    match a.stack with
    | top :: rest => if castToBool top then some (a.setStack rest) else none
    | [] => none
  | .toAltStack =>
    match a.stack with
    | x :: rest => some { a with stack := rest, alt := x :: a.alt }
    | [] => none
  | .fromAltStack =>
    match a.alt with
    | x :: rest => some { a with stack := x :: a.stack, alt := rest }
    | [] => none
  | .twoDrop | .twoDup | .threeDup | .twoOver | .twoRot | .twoSwap | .ifDup | .drop | .dup
  | .nip | .over | .rot | .swap | .tuck => (shuffle op a.stack).map a.setStack
  | .pick => apickRoll false a
  | .roll => apickRoll true a
  | .size =>
    match a.stack with
    | x :: rest => some (a.setStack (ScriptNum.encode x.length :: x :: rest))
    | [] => none
  | .equal verify =>
    match a.stack with
    | b :: x :: rest =>
      if verify then (if x = b then some (a.setStack rest) else none)
      else some (a.setStack (encodeBool (decide (x = b)) :: rest))
    | _ => none
  | .oneAdd => aunary (· + 1) a
  | .abs => aunary (fun m => |m|) a
  | .add => abinary (· + ·) a
  | .numEqual verify =>
    match a.stack with
    | x2 :: x1 :: rest =>
      (ScriptNum.read false 4 x1).bind fun p => (ScriptNum.read false 4 x2).bind fun q =>
        if verify then (if p = q then some (a.setStack rest) else none)
        else some (a.setStack (ScriptNum.encode (boolNumber (p = q)) :: rest))
    | _ => none
  | .sha256 =>
    match a.stack with
    | x :: rest => some (a.setStack (Sha256.sha256 x :: rest))
    | [] => none
  | .checkSig verify =>
    match a.stack with
    | key :: sig :: rest =>
      (acheckSig ctx a.weight sig key).bind fun r =>
        if verify then (if r.1 then some { a with stack := rest, weight := r.2 } else none)
        else some { a with stack := encodeBool r.1 :: rest, weight := r.2 }
    | _ => none
  | .checkLockTimeVerify =>
    if !ctx.flags.checkLockTimeVerify then some a else
    match a.stack with
    | [] => none
    | top :: _ =>
      (ScriptNum.read false 5 top).bind fun m =>
        if m < 0 then none else if ctx.checker.checkLockTime m then some a else none
  | _ => none

/-- A consensus state has the stack, altstack, conditionals and weight of
an abstract state, and no executed code separator. -/
def CoreOf (a : XAbs) (x : ExecState) : Prop :=
  x.stack = a.stack ∧ x.altStack = a.alt ∧ x.conditions = a.conds ∧
    x.validationWeight = a.weight ∧ x.codeSeparator = none

-- The case analyses below close most branches with `simp` and continue in the rest.
set_option linter.flexible false in
/-- **The consensus opcodes, abstractly.** For a supported opcode, in a
tapscript context, `execute` on a state with an abstract state's fields
succeeds exactly when `aexecute` does, and then with the result's
fields. -/
theorem execute_abs {ctx : Context} (hv : ctx.sigVersion = .tapscript) {op : Opcode}
    (hop : supportedOpcode op = true) {a : XAbs} {x : ExecState} (hx : CoreOf a x)
    (data : List UInt8) (n : Nat) :
    match aexecute ctx data op a with
    | some a' => ∃ x', execute ctx data n op x = .ok x' ∧ CoreOf a' x'
    | none => ∀ x', execute ctx data n op x ≠ .ok x' := by
  obtain ⟨st, alt, conds, oc, pos, cs, w⟩ := x
  obtain ⟨st', alt', conds', w', res, log, hal⟩ := a
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  cases op <;> simp [supportedOpcode] at hop
  case pushData => simp [aexecute, execute, CoreOf, XAbs.setStack, push]
  case pushNumber m => simp [aexecute, execute, CoreOf, XAbs.setStack, push]
  case opIf neg =>
    simp only [aexecute, execute, conditional, hv]
    rcases st with _ | ⟨top, rest⟩
    · simp
    · by_cases hm : top ≠ [] ∧ top ≠ [1]
      · simp [hm]
      · simp [hm, CoreOf]
  case opElse =>
    simp only [aexecute, execute, conditional]
    rcases conds with _ | ⟨c, cs⟩ <;> simp [CoreOf]
  case endIf =>
    simp only [aexecute, execute, conditional]
    rcases conds with _ | ⟨c, cs⟩ <;> simp [CoreOf]
  case verify =>
    simp only [aexecute, execute, verifyTop]
    rcases st with _ | ⟨top, rest⟩
    · simp
    · by_cases ht : castToBool top <;> simp [ht, CoreOf, XAbs.setStack]
  case toAltStack =>
    simp only [aexecute, execute]
    rcases st with _ | ⟨y, rest⟩ <;> simp [CoreOf]
  case fromAltStack =>
    simp only [aexecute, execute]
    rcases alt with _ | ⟨y, rest⟩ <;> simp [CoreOf]
  case pick | roll =>
    simp only [aexecute, execute, apickRoll, pickOrRoll, bind, Except.bind, readNumber]
    rcases st with _ | ⟨y, _ | ⟨z, rest⟩⟩
    · simp
    · simp
    · cases hr : ScriptNum.read false 4 y with
      | none => simp [hr]
      | some m =>
        by_cases hm : m < 0
        · simp [hr, hm]
        · cases hi : (z :: rest)[m.toNat]? <;> simp [hr, hm, hi, CoreOf, XAbs.setStack]
  case size =>
    simp only [aexecute, execute]
    rcases st with _ | ⟨y, rest⟩ <;> simp [CoreOf, XAbs.setStack, push]
  case equal verify =>
    simp only [aexecute, execute, equal]
    rcases st with _ | ⟨y, _ | ⟨z, rest⟩⟩
    · simp
    · simp
    · cases verify
      · simp [CoreOf, XAbs.setStack]
      · by_cases he : z = y <;> simp [he, CoreOf, XAbs.setStack]
  case oneAdd | abs =>
    simp only [aexecute, execute, aunary, unary, bind, Except.bind, readNumber]
    rcases st with _ | ⟨y, rest⟩
    · simp
    · cases hr : ScriptNum.read false 4 y <;> simp [hr, CoreOf, XAbs.setStack]
  case add =>
    simp only [aexecute, execute, abinary, binary, bind, Except.bind, readNumber]
    rcases st with _ | ⟨y, _ | ⟨z, rest⟩⟩
    · simp
    · simp
    · cases hz : ScriptNum.read false 4 z <;> cases hy : ScriptNum.read false 4 y <;>
        simp [hz, hy, CoreOf, XAbs.setStack]
  case numEqual verify =>
    simp only [aexecute, execute, binary, bind, Except.bind, readNumber]
    rcases st with _ | ⟨y, _ | ⟨z, rest⟩⟩
    · simp
    · simp
    · cases hz : ScriptNum.read false 4 z <;> cases hy : ScriptNum.read false 4 y <;>
        try simp [hz, hy]
      rename_i p q
      have h1 : castToBool (ScriptNum.encode 1) = true := by decide +kernel
      have h0 : castToBool [] = false := by decide
      cases verify
      · simp [CoreOf, XAbs.setStack]
      · by_cases hpq : p = q
        · subst hpq; simp [verifyTop, boolNumber, h1, CoreOf, XAbs.setStack]
        · simp [verifyTop, boolNumber, hpq, h0]
  case sha256 =>
    simp only [aexecute, execute, hashTop]
    rcases st with _ | ⟨y, rest⟩ <;> simp [CoreOf, XAbs.setStack]
  case checkSig verify =>
    simp only [aexecute, execute, checkSig]
    rcases st with _ | ⟨key, _ | ⟨sig, rest⟩⟩
    · simp
    · simp
    · simp only [checkSignature, hv, bind, Except.bind, acheckSig, codeSeparatorPosition]
      by_cases h0 : sig.isEmpty = true
      · by_cases hk : key.isEmpty = true
        · simp [h0, hk]
        · cases verify <;> simp [h0, hk, CoreOf]
      · by_cases hw : w - 50 < 0
        · simp [h0, hw]
        · by_cases hk : key.isEmpty = true
          · simp [h0, hw, hk]
          · by_cases hl : key.length = 32
            · cases hc : ctx.checker.checkSchnorr sig key 0xFFFFFFFF <;> cases verify <;>
                simp [h0, hw, hk, hl, hc, CoreOf, Except.toBool]
            · cases verify <;> simp [h0, hw, hk, hl, CoreOf]
  case checkLockTimeVerify =>
    simp only [aexecute, execute, checkLockTimeVerify]
    by_cases hf : ctx.flags.checkLockTimeVerify = true
    · rcases st with _ | ⟨y, rest⟩
      · simp [hf]
      · cases hr : ScriptNum.read false 5 y with
        | none => simp [hf, hr]
        | some m =>
          by_cases hm : m < 0
          · simp [hf, hr, hm]
          · cases hc : ctx.checker.checkLockTime m <;> simp [hf, hr, hm, hc, CoreOf]
    · simp [hf, CoreOf]
  all_goals
    simp only [aexecute, execute, applyShuffle]
    cases shuffle _ st <;> simp [CoreOf, XAbs.setStack]

/-- `aexecute` changes only the stack, altstack, conditionals and weight. -/
theorem aexecute_frame {ctx : Context} {data : List UInt8} {op : Opcode} {a a' : XAbs}
    (h : aexecute ctx data op a = some a') :
    a'.residual = a.residual ∧ a'.log = a.log ∧ a'.halted = a.halted := by
  unfold aexecute apickRoll aunary abinary at h
  repeat' split at h
  all_goals
    try simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq,
      Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  all_goals first
    | (cases h; done)
    | (subst h; exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨_, -, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨_, -, -, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, -, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩)


/-! ## The proposed opcodes -/

/-- BIP 443's per-input amount rule, abstractly. -/
def accvAmount (mode : CcvMode) (i : Nat) (target : TxOut) (a : XAbs) : Option XAbs :=
  match mode with
  | .default => some { a with residual := 0, log := a.log ++ [⟨.default, i, a.residual⟩] }
  | .deduct =>
    if a.residual < target.value then none
    else some { a with residual := a.residual - target.value,
                       log := a.log ++ [⟨.deduct, i, target.value⟩] }
  | m => some { a with log := a.log ++ [⟨m, i, 0⟩] }

/-- `OP_CHECKCONTRACTVERIFY`, abstractly. -/
def accv (v : TxView) (a : XAbs) : Option XAbs :=
  match a.stack with
  | modeItem :: taptree :: pk :: index :: data :: rest =>
    match ScriptNum.read true 4 modeItem with
    | none => none
    | some m =>
      match CcvMode.ofInt m with
      | none => some { a with halted := true }
      | some mode =>
        (ccvIndex v index).bind fun i =>
        (ccvTarget v mode i).bind fun target =>
        (ccvNakedKey v pk).bind fun naked =>
        (ccvKey naked data (ccvTaptree v taptree)).bind fun key =>
          if target.scriptPubKey.code.val = p2trScript key then
            accvAmount mode i target (a.setStack rest)
          else none
  | _ => none

/-- `OP_TX` (the two modelled selectors), abstractly. -/
def atx (v : TxView) (a : XAbs) : Option XAbs :=
  match a.stack with
  | selItem :: rest =>
    match ScriptNum.read true 4 selItem with
    | none => none
    | some sel =>
      if sel < 0 then none
      else if txDefinedBits < sel then some { a with halted := true }
      else if sel = selInputAmount then some (a.setStack (le64 v.amount :: rest))
      else if sel = selOutputSingle then
        match rest with
        | idxItem :: rest' =>
          (ScriptNum.read true 4 idxItem).bind fun idx =>
            if idx < 0 then none else
            (v.outputs[idx.toNat]?).bind fun out =>
              some (a.setStack (out.scriptPubKey.code.val :: le64 out.value :: rest'))
        | [] => none
      else none
  | [] => none

/-- `OP_CAT`, abstractly. -/
def acat (a : XAbs) : Option XAbs :=
  match a.stack with
  | x2 :: x1 :: rest =>
    if 520 < x1.length + x2.length then none else some (a.setStack ((x1 ++ x2) :: rest))
  | _ => none

/-- `OP_CHECKSIGFROMSTACK`, abstractly. -/
def acsfs (a : XAbs) : Option XAbs :=
  match a.stack with
  | pk :: msg :: sig :: rest =>
    let success := !sig.isEmpty
    let weight := if success then a.weight - 50 else a.weight
    if success && decide (weight < 0) then none
    else if pk.isEmpty then none
    else if pk.length = 32 && success && !Secp256k1.Schnorr.verify pk msg sig then none
    else some { a with stack := encodeBool success :: rest, weight := weight }
  | _ => none

/-- A proposed opcode in an executing branch, abstractly. -/
def aext (op : ExtOp) (v : TxView) (a : XAbs) : Option XAbs :=
  match op with
  | .cat => acat a
  | .tx => atx v a
  | .csfs => acsfs a
  | .ccv => accv v a

-- The case analyses below close most branches with `simp` and continue in the rest.
set_option linter.flexible false in
/-- **The proposed opcodes, abstractly.** On a concrete state with an
abstract state's fields, `execOp` succeeds exactly when `aext` does, and
then with the result's fields. -/
theorem execOp_abs (op : ExtOp) (v : TxView) {a : XAbs} {S : XState} (hS : a.Of S) :
    match aext op v a with
    | some a' => ∃ S', execOp op v S = .ok S' ∧ a'.Of S'
    | none => ∀ S', execOp op v S ≠ .ok S' := by
  obtain ⟨⟨st, alt, conds, oc, pos, cs, w⟩, res, log, hal⟩ := S
  obtain ⟨st', alt', conds', w', res', log', hal'⟩ := a
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h4 h5 h6 h7 h8
  cases op
  · -- cat
    simp only [aext, acat, execOp, opCat]
    rcases st with _ | ⟨x2, _ | ⟨x1, rest⟩⟩
    · simp
    · simp
    · by_cases hl : 520 < x1.length + x2.length
      · simp [hl]
      · simp [hl, XAbs.Of, XAbs.setStack, XState.withStack]
  · -- tx
    simp only [aext, atx, execOp, opTx, readMinimal, bind, Except.bind]
    rcases st with _ | ⟨sel, rest⟩
    · simp
    · cases hr : ScriptNum.read true 4 sel with
      | none => simp [hr]
      | some m =>
        simp only [hr]
        by_cases h0 : m < 0
        · simp [h0]
        · by_cases h1 : txDefinedBits < m
          · simp [h0, h1, XAbs.Of]
          · by_cases h2 : m = selInputAmount
            · subst h2
              simp [selInputAmount, txDefinedBits, XAbs.Of, XAbs.setStack, XState.withStack]
            · by_cases h3 : m = selOutputSingle
              · subst h3
                simp only [show ¬ (selOutputSingle < 0) by decide,
                  show ¬ (txDefinedBits < selOutputSingle) by decide,
                  show ¬ (selOutputSingle = selInputAmount) by decide, ite_false, ite_true]
                rcases rest with _ | ⟨idx, rest⟩
                · simp
                · cases hi : ScriptNum.read true 4 idx with
                  | none => simp [hi]
                  | some j =>
                    by_cases hj : j < 0
                    · simp [hi, hj]
                    · cases ho : v.outputs[j.toNat]? <;>
                        simp [hi, hj, ho, XAbs.Of, XAbs.setStack, XState.withStack]
              · simp [h0, h1, h2, h3]
  · -- csfs
    simp only [aext, acsfs, execOp, opCsfs]
    rcases st with _ | ⟨pk, _ | ⟨msg, _ | ⟨sig, rest⟩⟩⟩
    · simp
    · simp
    · simp
    · by_cases h0 : sig.isEmpty = true
      · by_cases hk : pk.isEmpty = true
        · simp [h0, hk]
        · simp [h0, hk, XAbs.Of]
      · by_cases hw : w - 50 < 0
        · simp [h0, hw]
        · by_cases hk : pk.isEmpty = true
          · simp [h0, hw, hk]
          · by_cases hl : pk.length = 32
            · cases hc : Secp256k1.Schnorr.verify pk msg sig <;> simp [h0, hw, hk, hl, hc, XAbs.Of]
            · simp [h0, hw, hk, hl, XAbs.Of]
  · -- ccv
    simp only [aext, accv, execOp, opCcv, readMinimal, bind, Except.bind]
    rcases st with _ | ⟨mi, _ | ⟨tt, _ | ⟨pk, _ | ⟨idx, _ | ⟨dat, rest⟩⟩⟩⟩⟩
    all_goals try simp
    cases hr : ScriptNum.read true 4 mi with
    | none => simp []
    | some m =>
      simp only []
      cases hm : CcvMode.ofInt m with
      | none => simp [XAbs.Of]
      | some mode =>
        simp only [ccvCheck]
        cases hi : ccvIndex v idx with
        | none => simp []
        | some i =>
          simp only [Option.bind_some]
          cases ht : ccvTarget v mode i with
          | none => simp []
          | some target =>
            simp only [Option.bind_some]
            cases hn : ccvNakedKey v pk with
            | none => simp []
            | some naked =>
              simp only [Option.bind_some]
              cases hk : ccvKey naked dat (ccvTaptree v tt) with
              | none => simp []
              | some key =>
                simp only [Option.bind_some]
                by_cases hs : target.scriptPubKey.code.val = p2trScript key
                · simp only [hs, ite_true]
                  cases mode
                  · simp [accvAmount, ccvAmount, XAbs.Of, XAbs.setStack, XState.withStack]
                  · simp [accvAmount, ccvAmount, XAbs.Of, XAbs.setStack, XState.withStack]
                  · simp [accvAmount, ccvAmount, XAbs.Of, XAbs.setStack, XState.withStack]
                  · by_cases hlt : res < target.value
                    · simp [accvAmount, ccvAmount, hlt, XAbs.setStack, XState.withStack]
                    · simp [accvAmount, ccvAmount, hlt, XAbs.Of, XAbs.setStack, XState.withStack]
                · simp [hs]

/-! ## Steps and runs -/

/-- The tokens the abstract interpreter models: an opcode the table makes
active, or a supported consensus opcode. -/
def supportedToken (ops : ExtOpcodes) (t : Token) : Bool :=
  match ops.active .tapscript t.opcode with
  | some _ => true
  | none => supportedOpcode (Opcode.ofByte t.opcode)

/-- A conditional opcode in a skipped branch, abstractly. -/
def askip (op : Opcode) (a : XAbs) : Option XAbs :=
  match op with
  | .opIf _ => some { a with conds := false :: a.conds }
  | .opElse =>
    match a.conds with
    | c :: cs => some { a with conds := (!c) :: cs }
    | [] => none
  | .endIf =>
    match a.conds with
    | _ :: cs => some { a with conds := cs }
    | [] => none
  | _ => none

/-- One step of the extended interpreter on the abstract state. -/
def astep (ops : ExtOpcodes) (v : TxView) (ctx : Context) (t : Token) (a : XAbs) :
    Option XAbs :=
  match ops.active .tapscript t.opcode with
  | some op =>
    if a.conds.all id then
      (aext op v a).bind fun a' => if a'.halted then some a' else a'.room
    else a.room
  | none =>
    if 520 < t.data.length then none
    else if (Opcode.ofByte t.opcode).isDisabled then none
    else
      (if a.conds.all id then aexecute ctx t.data (Opcode.ofByte t.opcode) a
       else if (Opcode.ofByte t.opcode).isConditional then askip (Opcode.ofByte t.opcode) a
       else some a).bind XAbs.room

/-- Run a token list on the abstract state, stopping at a failure or a
halt. -/
def arun (ops : ExtOpcodes) (v : TxView) (ctx : Context) : List Token → XAbs → Option XAbs
  | [], a => some a
  | t :: ts, a =>
    (astep ops v ctx t a).bind fun a' => if a'.halted then some a' else arun ops v ctx ts a'

variable {ops : ExtOpcodes} {v : TxView} {ctx : Context}

private theorem liftStep_bind_checkStackSize (x : Except ScriptError ExecState) (s : XState) :
    liftStep (x >>= checkStackSize) s = xfinish s x := by
  cases x with
  | error e => rfl
  | ok x =>
    simp only [bind, Except.bind, checkStackSize, xfinish]
    split <;> rfl

/-- A step on a token the table leaves inactive, in a tapscript context:
a push of more than 520 bytes or a disabled opcode fails; otherwise the
opcode runs in an executing branch, a conditional opcode runs its
unexecuted form in a skipped one, anything else is skipped, and the
stack-size check follows. -/
theorem xstep_inactive {t : Token} {n : Nat} {s : XState}
    (hact : ops.active ctx.sigVersion t.opcode = Option.none) (hv : ctx.sigVersion = .tapscript) :
    xstep ops v ctx t n s =
      if 520 < t.data.length then .error (scriptError .pushSize)
      else if (Opcode.ofByte t.opcode).isDisabled then .error (scriptError .disabledOpcode)
      else xfinish s
        (if s.core.conditions.all id then execute ctx t.data n (Opcode.ofByte t.opcode) s.core
         else if (Opcode.ofByte t.opcode).isConditional then
           conditional ctx (Opcode.ofByte t.opcode) false s.core
         else .ok s.core) := by
  rw [xstep_core v n s hact, ← liftStep_bind_checkStackSize]
  simp only [step, dispatch, countOpcode, hv, SigVersion.isPreTapscript, Bool.false_and,
    Bool.false_eq_true, ite_false, bind, Except.bind]
  by_cases h1 : 520 < t.data.length
  · simp [h1]
  · by_cases h2 : (Opcode.ofByte t.opcode).isDisabled = true
    · simp [h1, h2]
    · simp only [h1, h2, ite_false, Bool.false_eq_true]

private theorem liftStep_checkStackSize (x : ExecState) (s : XState) :
    liftStep (checkStackSize x) s = xfinish s (.ok x) := by
  simp only [checkStackSize, xfinish]
  split <;> rfl

private theorem askip_abs {op : Opcode} (hc : op.isConditional = true) {a : XAbs}
    {x : ExecState} (hx : CoreOf a x) :
    match askip op a with
    | some a' => ∃ x', conditional ctx op false x = .ok x' ∧ CoreOf a' x'
    | none => ∀ x', conditional ctx op false x ≠ .ok x' := by
  obtain ⟨st, alt, conds, oc, pos, cs, w⟩ := x
  obtain ⟨st', alt', conds', w', res, log, hal⟩ := a
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  cases op <;> simp [Opcode.isConditional] at hc
  · simp [askip, conditional, CoreOf]
  · simp [askip, conditional]
  · simp only [askip, conditional]
    rcases conds with _ | ⟨c, cs⟩ <;> simp [CoreOf]
  · simp only [askip, conditional]
    rcases conds with _ | ⟨c, cs⟩ <;> simp [CoreOf]

private theorem room_of_core {a' : XAbs} {x : ExecState} {S : XState} {a : XAbs}
    (hx : CoreOf a' x) (hf : a'.residual = a.residual ∧ a'.log = a.log ∧ a'.halted = a.halted)
    (hS : a.Of S) :
    match a'.room with
    | some a'' => ∃ S', xfinish S (.ok x) = .ok S' ∧ a''.Of S'
    | none => ∀ S', xfinish S (.ok x) ≠ .ok S' := by
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := hx
  obtain ⟨-, -, -, -, hS5, hS6, hS7, -⟩ := hS
  unfold XAbs.room
  by_cases hr : 1000 < a'.stack.length + a'.alt.length
  · simp only [hr, ite_true]
    intro S' h
    rw [xfinish_ok_eq_ok_iff] at h
    rw [hx1, hx2] at h; omega
  · simp only [hr, ite_false]
    refine ⟨_, (xfinish_ok_eq_ok_iff _ _ _).mpr ⟨by rw [hx1, hx2]; omega, rfl⟩, ?_⟩
    exact ⟨hx1, hx2, hx3, hx4, hS5.trans hf.1.symm, hS6.trans hf.2.1.symm,
      hS7.trans hf.2.2.symm, hx5⟩

/-- **One step, exactly.** In a tapscript context, for a supported token,
from a concrete state with an abstract state's fields, the extended step
succeeds exactly when `astep` does, and then with the result's fields. -/
theorem astep_spec (hv : ctx.sigVersion = .tapscript) {t : Token}
    (hsup : supportedToken ops t = true) {a : XAbs} {S : XState} (hS : a.Of S) (n : Nat) :
    match astep ops v ctx t a with
    | some a' => ∃ S', xstep ops v ctx t n S = .ok S' ∧ a'.Of S'
    | none => ∀ S', xstep ops v ctx t n S ≠ .ok S' := by
  have hcore : CoreOf a S.core := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.2.2⟩
  unfold astep
  cases hact : ops.active .tapscript t.opcode with
  | some op =>
    have hact' : ops.active ctx.sigVersion t.opcode = some op := by rw [hv]; exact hact
    simp only
    by_cases hexec : a.conds.all id = true
    · have hexec' : S.core.conditions.all id = true := by rw [hS.2.2.1]; exact hexec
      simp only [hexec, ite_true]
      rw [xstep_ext_exec v n hact' hexec']
      have he := execOp_abs op v hS
      cases hx : aext op v a with
      | none =>
        rw [hx] at he
        intro S' h
        cases hy : execOp op v S with
        | error e => rw [hy] at h; cases h
        | ok y => exact he y hy
      | some a' =>
        rw [hx] at he
        obtain ⟨S₁, hS₁, ha'⟩ := he
        simp only [Option.bind_some, hS₁]
        by_cases hh : a'.halted = true
        · have : S₁.halted = true := by rw [ha'.2.2.2.2.2.2.1]; exact hh
          simp only [hh, ite_true, this]
          exact ⟨S₁, rfl, ha'⟩
        · have : S₁.halted = false := by rw [ha'.2.2.2.2.2.2.1]; simpa using hh
          simp only [hh, Bool.false_eq_true, ite_false, this]
          have hcore₁ : CoreOf a' S₁.core :=
            ⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.1, ha'.2.2.2.2.2.2.2⟩
          have := room_of_core hcore₁ ⟨rfl, rfl, rfl⟩ ha'
          rw [liftStep_checkStackSize]
          exact this
    · have hexec' : S.core.conditions.all id = false := by rw [hS.2.2.1]; simpa using hexec
      simp only [hexec, Bool.false_eq_true, ite_false]
      have heq : xstep ops v ctx t n S = xfinish S (.ok S.core) := by
        simp only [xstep, hact', hexec', Bool.false_eq_true, ite_false]
        exact liftStep_checkStackSize _ _
      rw [heq]
      exact room_of_core hcore ⟨rfl, rfl, rfl⟩ hS
  | none =>
    have hact' : ops.active ctx.sigVersion t.opcode = Option.none := by rw [hv]; exact hact
    have hsop : supportedOpcode (Opcode.ofByte t.opcode) = true := by
      simpa [supportedToken, hact] using hsup
    simp only
    rw [xstep_inactive hact' hv]
    by_cases h1 : 520 < t.data.length
    · simp [h1]
    by_cases h2 : (Opcode.ofByte t.opcode).isDisabled = true
    · simp [h1, h2]
    simp only [h1, h2, ite_false, Bool.false_eq_true]
    by_cases hexec : a.conds.all id = true
    · have hexec' : S.core.conditions.all id = true := by rw [hS.2.2.1]; exact hexec
      simp only [hexec, hexec', ite_true]
      have he := execute_abs hv hsop hcore t.data n
      cases hx : aexecute ctx t.data (Opcode.ofByte t.opcode) a with
      | none =>
        rw [hx] at he
        simp only [Option.bind_none]
        intro S' h
        cases hy : execute ctx t.data n (Opcode.ofByte t.opcode) S.core with
        | error e => rw [hy] at h; cases h
        | ok y => exact he y hy
      | some a' =>
        rw [hx] at he
        obtain ⟨x', hx', hc'⟩ := he
        simp only [Option.bind_some, hx']
        exact room_of_core hc' (aexecute_frame hx) hS
    · have hexec' : S.core.conditions.all id = false := by rw [hS.2.2.1]; simpa using hexec
      simp only [hexec, hexec', Bool.false_eq_true, ite_false]
      by_cases hc : (Opcode.ofByte t.opcode).isConditional = true
      · simp only [hc, ite_true]
        have he := askip_abs (ctx := ctx) hc hcore
        cases hx : askip (Opcode.ofByte t.opcode) a with
        | none =>
          rw [hx] at he
          simp only [Option.bind_none]
          intro S' h
          cases hy : conditional ctx (Opcode.ofByte t.opcode) false S.core with
          | error e => rw [hy] at h; cases h
          | ok y => exact he y hy
        | some a' =>
          rw [hx] at he
          obtain ⟨x', hx', hc'⟩ := he
          simp only [Option.bind_some, hx']
          have hf : a'.residual = a.residual ∧ a'.log = a.log ∧ a'.halted = a.halted := by
            unfold askip at hx
            split at hx <;> (try split at hx) <;> (try cases hx) <;> exact ⟨rfl, rfl, rfl⟩
          exact room_of_core hc' hf hS
      · simp only [hc, Bool.false_eq_true, ite_false, Option.bind_some]
        exact room_of_core hcore ⟨rfl, rfl, rfl⟩ hS

/-- **A run, exactly.** In a tapscript context, for supported tokens, from
a concrete state with an abstract state's fields, the extended token run
succeeds exactly when `arun` does, and then with the result's fields. -/
theorem arun_spec (hv : ctx.sigVersion = .tapscript) :
    ∀ {ts : List Token}, (∀ t ∈ ts, supportedToken ops t = true) →
      ∀ {a : XAbs} {S : XState}, a.Of S →
      match arun ops v ctx ts a with
      | some a' => ∃ S', xrunTokens ops v ctx ts S = .ok S' ∧ a'.Of S'
      | none => ∀ S', xrunTokens ops v ctx ts S ≠ .ok S'
  | [], _, a, S, hS => ⟨S, rfl, hS⟩
  | t :: ts, hsup, a, S, hS => by
    have hs := astep_spec (ops := ops) (v := v) hv (hsup t (by simp)) hS 0
    simp only [arun, xrunTokens_cons]
    cases hx : astep ops v ctx t a with
    | none =>
      rw [hx] at hs
      simp only [Option.bind_none]
      intro S' h
      cases hy : xstep ops v ctx t 0 S with
      | error e => rw [hy] at h; cases h
      | ok y => exact hs y hy
    | some a' =>
      rw [hx] at hs
      obtain ⟨S₁, hS₁, ha'⟩ := hs
      simp only [Option.bind_some, hS₁]
      have hh : S₁.halted = a'.halted := ha'.2.2.2.2.2.2.1
      by_cases hhalt : a'.halted = true
      · simp only [hhalt, ite_true, hh]
        exact ⟨S₁, rfl, ha'⟩
      · have hf : a'.halted = false := by simpa using hhalt
        simp only [hf, Bool.false_eq_true, ite_false, hh]
        exact arun_spec hv (fun u hu => hsup u (by simp [hu])) ha'

/-- **A program leaf, through the abstract interpreter.** A tapscript leaf
of direct, supported tokens without `OP_CODESEPARATOR` that passes the
extended pre-scan returns a log exactly when the initial stack fits the
limits and the abstract run from the initial abstract state ends halted
with that log, or with every conditional closed and a single true element,
with that log. -/
theorem xExecuteWitnessScript_eq_ok_iff_arun {ts : List Token}
    (htoks : ∀ t ∈ ts, tokenIsDirect t = true ∧ t.opcode ≠ 0xab)
    (hscan : xscan ops (encodeTokens ts) = .exhausted)
    (hsup : ∀ t ∈ ts, supportedToken ops t = true) (flags : Flags)
    (checker : SignatureChecker) (weight : Int) (stack : List (List UInt8))
    (log : List CcvEvent) :
    xExecuteWitnessScript ops v flags .tapscript checker weight (encodeTokens ts) stack =
        .ok log ↔
      stack.length ≤ 1000 ∧ (∀ e ∈ stack, e.length ≤ 520) ∧
      ∃ a, arun ops v ⟨flags, .tapscript, checker, encodeTokens ts⟩ ts
          (XAbs.initial stack weight v.amount) = some a ∧ a.log = log ∧
        (a.halted = true ∨
          (a.halted = false ∧ a.conds = [] ∧ ∃ top, a.stack = [top] ∧ castToBool top = true)) := by
  rw [xExecuteWitnessScript_eq_ok_iff htoks hscan]
  have hs := arun_spec (ops := ops) (v := v) (ctx := ⟨flags, .tapscript, checker,
    encodeTokens ts⟩) rfl hsup (XAbs.of_initial stack weight v.amount)
  cases ha : arun ops v ⟨flags, .tapscript, checker, encodeTokens ts⟩ ts
      (XAbs.initial stack weight v.amount) with
  | none =>
    rw [ha] at hs
    simp only [reduceCtorEq, false_and, exists_false, and_false, iff_false, not_and,
      not_exists]
    intro _ _ S hS
    exact absurd hS (hs S)
  | some a =>
    rw [ha] at hs
    obtain ⟨S', hS', hof⟩ := hs
    obtain ⟨h1, -, h3, -, -, h6, h7, -⟩ := hof
    simp only [Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨hl, he, s, hs, hlog, hfin⟩
      rw [hS'] at hs; cases hs
      refine ⟨hl, he, h6 ▸ hlog, ?_⟩
      rw [← h7, ← h3, ← h1]; exact hfin
    · rintro ⟨hl, he, hlog, hfin⟩
      refine ⟨hl, he, S', hS', h6.trans hlog, ?_⟩
      rw [h7, h3, h1]; exact hfin

/-! ## Evaluation lemmas

Rewriting facts that evaluate `arun` on explicit records into a flat
conjunction of guards: a bind over a conditional distributes into its
branches, and a bind over an option the script cannot know (a number read
from the witness, the target of a check) becomes a guard on its presence
with the value read off with `getD`. -/

/-- A bind over a conditional is the conditional of the binds. -/
@[arun_simps] theorem ite_bind {α β : Type} (p : Prop) [Decidable p] (x y : Option α)
    (f : α → Option β) : (if p then x else y).bind f = if p then x.bind f else y.bind f := by
  split <;> rfl

/-- A bind over a script number read is a guard on the read. -/
@[arun_simps] theorem read_bind {β : Type} (r : Bool) (n : Nat) (x : List UInt8)
    (f : Int → Option β) :
    (ScriptNum.read r n x).bind f =
      if (ScriptNum.read r n x).isSome then f ((ScriptNum.read r n x).getD 0) else none := by
  cases ScriptNum.read r n x <;> rfl

/-- A bind over a list lookup is a guard on the index. -/
@[arun_simps] theorem getElem?_bind {β : Type} (l : List (List UInt8)) (i : Nat)
    (f : List UInt8 → Option β) :
    (l[i]?).bind f = if i < l.length then f (l[i]?.getD []) else none := by
  by_cases h : i < l.length
  · simp [h]
  · simp [h]

/-- A bind over an output lookup is a guard on the index. -/
@[arun_simps] theorem outputs_getElem?_bind {β : Type} (l : List TxOut) (i : Nat)
    (f : TxOut → Option β) :
    (l[i]?).bind f = if i < l.length then f (l[i]?.getD ⟨0, ⟨⟨[], by decide⟩⟩⟩) else none := by
  by_cases h : i < l.length
  · simp [h]
  · simp [h]

/-- A bind over a check's index is a guard on it. -/
@[arun_simps] theorem ccvIndex_bind {β : Type} (v : TxView) (x : List UInt8) (f : Nat → Option β) :
    (ccvIndex v x).bind f = if (ccvIndex v x).isSome then f ((ccvIndex v x).getD 0) else none := by
  cases ccvIndex v x <;> rfl

/-- A bind over a check's target is a guard on it. -/
@[arun_simps] theorem ccvTarget_bind {β : Type} (v : TxView) (m : CcvMode) (i : Nat)
    (f : TxOut → Option β) :
    (ccvTarget v m i).bind f =
      if (ccvTarget v m i).isSome then f ((ccvTarget v m i).getD ⟨0, ⟨⟨[], by decide⟩⟩⟩)
      else none := by
  cases ccvTarget v m i <;> rfl

/-- The key comparison of a check, as one guard: some key exists and the
target pays to it. -/
@[arun_simps] theorem ccvKey_bind (naked data taptree : List UInt8) (spk : List UInt8)
    (r : Option XAbs) :
    ((ccvKey naked data taptree).bind fun key => if spk = p2trScript key then r else none) =
      if (ccvKey naked data taptree).map p2trScript = some spk then r else none := by
  cases ccvKey naked data taptree with
  | none => simp
  | some key => by_cases h : spk = p2trScript key <;> simp [h, eq_comm]

/-- Running no tokens returns the state. -/
theorem arun_nil (a : XAbs) : arun ops v ctx [] a = some a := rfl

/-- Running a token list steps its head, then (unless it failed or
halted) runs the rest. -/
theorem arun_cons (t : Token) (ts : List Token) (a : XAbs) :
    arun ops v ctx (t :: ts) a =
      (astep ops v ctx t a).bind fun a' => if a'.halted then some a' else arun ops v ctx ts a' :=
  rfl

/-- Evaluate one token of an abstract run in the goal: unfold the head
step and rewrite it with the evaluation facts. -/
syntax "arunStep" : tactic
/-- Evaluate one token of an abstract run in a hypothesis. -/
syntax "arunStepAt " ident : tactic

macro_rules
  | `(tactic| arunStep) =>
    `(tactic| (rw [arun_cons]; simp only [arun_simps, Option.bind_some, Option.bind_none,
      Option.map_some, ite_true, ite_false, List.all_nil, List.all_cons, id_eq,
      Bool.false_eq_true, Bool.true_and, Bool.and_true, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, shuffle, ccvIndex, ccvNakedKey, ccvTaptree, ccvTarget,
      ite_not, not_true_eq_false, not_false_eq_true, and_true, true_and, Int.reduceEq,
      Int.reduceLT, Int.reduceLE, Int.reduceNeg, Int.reduceToNat, reduceCtorEq, selInputAmount,
      selOutputSingle, txDefinedBits, List.nil_append, List.cons_append, Int.reduceAdd,
      Option.ite_none_left_eq_some, Option.ite_none_right_eq_some]))
  | `(tactic| arunStepAt $h) =>
    `(tactic| (rw [arun_cons] at $h:ident; simp only [arun_simps, Option.bind_some,
      Option.bind_none, Option.map_some, Option.map_none, ite_true, ite_false, List.all_nil,
      List.all_cons, id_eq,
      Bool.false_eq_true, Bool.true_and, Bool.and_true, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, shuffle, ccvIndex, ccvNakedKey, ccvTaptree, ccvTarget,
      Option.ite_none_left_eq_some, Option.ite_none_right_eq_some, ite_not, not_true_eq_false,
      not_false_eq_true, and_true, true_and, Int.reduceEq, Int.reduceLT, Int.reduceLE,
      Int.reduceNeg, Int.reduceToNat, reduceCtorEq, selInputAmount, selOutputSingle,
      txDefinedBits, List.nil_append, List.cons_append, Int.reduceAdd, and_false, false_and,
      Option.some.injEq] at $h:ident) <;>
      repeat (have := ($h).1; replace $h := ($h).2))

/-- A guarded option is absent exactly when the guard implies absence. -/
theorem ite_none_right_eq_none {α : Type} (p : Prop) [Decidable p] (x : Option α) :
    ((if p then x else none) = none) ↔ (p → x = none) := by
  split <;> simp_all

/-- A guarded option is absent exactly when the failed guard implies
absence. -/
theorem ite_none_left_eq_none {α : Type} (p : Prop) [Decidable p] (x : Option α) :
    ((if p then none else x) = none) ↔ (¬ p → x = none) := by
  split <;> simp_all

/-- Evaluate one token of an abstract run in a hypothesis that the run
fails. -/
syntax "arunStepNoneAt " ident : tactic

macro_rules
  | `(tactic| arunStepNoneAt $h) =>
    `(tactic| (rw [arun_cons] at $h:ident; simp only [arun_simps, Option.bind_some,
      Option.bind_none, Option.map_some, Option.map_none, ite_true, ite_false, List.all_nil,
      List.all_cons, id_eq, Bool.false_eq_true, Bool.true_and, Bool.and_true, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.reduceLT, shuffle, ccvIndex, ccvNakedKey, ccvTaptree,
      ccvTarget, ite_none_left_eq_none, ite_none_right_eq_none, ite_not, not_true_eq_false,
      not_false_eq_true, and_true, true_and, Int.reduceEq, Int.reduceLT, Int.reduceLE,
      Int.reduceNeg, Int.reduceToNat, reduceCtorEq, selInputAmount, selOutputSingle,
      txDefinedBits, List.nil_append, List.cons_append, Int.reduceAdd, forall_const,
      not_false_eq_true, true_implies, imp_false] at $h:ident))

attribute [arun_simps] astep aexecute aext accv atx acat acsfs accvAmount apickRoll aunary
  abinary acheckSig askip XAbs.room XAbs.setStack XAbs.initial supportedOpcode
  supportedToken Opcode.isDisabled Opcode.isConditional

end LeanScript
