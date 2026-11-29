import Mathlib.Data.List.Basic

/-!
  # btcd's condition stack as the interpreter's list of Booleans

  The Lean interpreter keeps one Boolean per open `OP_IF`, innermost first,
  and executes exactly when every entry is true (`ExecState.conditions`).
  btcd keeps `condStack []int`, innermost last, with three values
  (`opcode.go:296-300`): `OpCondFalse = 0`, `OpCondTrue = 1` and
  `OpCondSkip = 2`, and executes when the stack is empty or its innermost
  entry is `OpCondTrue` (`isBranchExecuting`, `engine.go:390`).

  The encodings differ inside a skipped branch. An `OP_IF` reached in a
  skipped branch pushes `OpCondSkip` in btcd and `false` in the Lean rule;
  an `OP_ELSE` on that entry leaves `OpCondSkip` alone but toggles the Lean
  Boolean to `true`. So the Lean list can hold arbitrary Booleans at the
  positions btcd marks `OpCondSkip`; what agrees is the execution status
  and every entry from the outermost false one down.

  `CondRel gs ls` (both lists innermost first, the btcd values as integers)
  is the invariant both encodings keep:

  * *executing*: `gs` is `m` copies of `OpCondTrue` and `ls` is `m` copies
    of `true`; or
  * *skipping*: `gs` is `k` copies of `OpCondSkip`, then one `OpCondFalse`,
    then `m` copies of `OpCondTrue`, and `ls` is any `k` Booleans, then
    `false`, then `m` copies of `true`.

  A btcd entry is pushed as `OpCondSkip` only while not executing, and
  `OP_ELSE` only swaps `OpCondTrue` and `OpCondFalse`, so no `OpCondTrue`
  ever sits above an `OpCondFalse`: these two shapes are all btcd reaches.

  Checked claims:
  * `CondRel.executing_iff`: btcd's `isBranchExecuting` (empty, or top entry
    `OpCondTrue`) holds exactly when every Lean entry is true.
  * `CondRel.push_exec`, `CondRel.push_skip`: `OP_IF`/`OP_NOTIF` in an
    executing branch (push `1`/`0` and the condition) and in a skipped one
    (push `2` and `false`) keep the relation.
  * `CondRel.toggle`: `OP_ELSE` (`1 ↔ 0`, `2` unchanged; Lean negates the top)
    keeps the relation.
  * `CondRel.pop`: `OP_ENDIF` (drop the top of both) keeps the relation.
  * `CondRel.length_eq`, `CondRel.nil_iff`: equal lengths; both empty
    together.
-/

namespace Perennial
namespace TxscriptEngine

/-- btcd's `OP_ELSE` on one condition-stack value: `OpCondTrue` and
`OpCondFalse` swap, `OpCondSkip` stays. -/
def toggleCond (g : Int) : Int := if g = 1 then 0 else if g = 0 then 1 else g

/-- The btcd condition stack `gs` and the Lean condition list `ls`, both
innermost first, describe the same nesting of branches (see the module
header). -/
def CondRel (gs : List Int) (ls : List Bool) : Prop :=
  (∃ m, gs = List.replicate m 1 ∧ ls = List.replicate m true) ∨
  (∃ (skips : List Bool) (m : Nat),
    gs = List.replicate skips.length 2 ++ 0 :: List.replicate m 1 ∧
    ls = skips ++ false :: List.replicate m true)

namespace CondRel

/-- Related condition stacks have the same depth. -/
theorem length_eq {gs : List Int} {ls : List Bool} (h : CondRel gs ls) :
    gs.length = ls.length := by
  rcases h with ⟨m, rfl, rfl⟩ | ⟨skips, m, rfl, rfl⟩ <;> simp

/-- Both related stacks are empty together. -/
theorem nil_iff {gs : List Int} {ls : List Bool} (h : CondRel gs ls) :
    gs = [] ↔ ls = [] := by
  rw [← List.length_eq_zero_iff, h.length_eq, List.length_eq_zero_iff]

/-- The empty stacks are related. -/
theorem nil : CondRel [] [] := Or.inl ⟨0, rfl, rfl⟩

/-- btcd executes (empty stack, or innermost entry `OpCondTrue`) exactly when
every Lean entry is true. -/
theorem executing_iff {gs : List Int} {ls : List Bool} (h : CondRel gs ls) :
    (gs = [] ∨ gs.head? = some 1) ↔ ls.all id = true := by
  rcases h with ⟨m, rfl, rfl⟩ | ⟨skips, m, rfl, rfl⟩
  · constructor
    · intro _; simp
    · intro _
      cases m with
      | zero => left; rfl
      | succ m => right; simp [List.replicate_succ]
  · constructor
    · intro hg
      exfalso
      cases skips with
      | nil => simp at hg
      | cons b rest => simp [List.replicate_succ] at hg
    · intro hl
      simp at hl

/-- `OP_IF`/`OP_NOTIF` in an executing branch: pushing `1` with `true`, or
`0` with `false`, keeps the relation. -/
theorem push_exec {gs : List Int} {ls : List Bool} (h : CondRel gs ls)
    (hexec : ls.all id = true) (v : Bool) :
    CondRel ((if v then 1 else 0) :: gs) (v :: ls) := by
  rcases h with ⟨m, rfl, rfl⟩ | ⟨skips, m, rfl, rfl⟩
  · cases v
    · right; exact ⟨[], m, by simp, by simp⟩
    · left; exact ⟨m + 1, by simp [List.replicate_succ], by simp [List.replicate_succ]⟩
  · simp at hexec

/-- `OP_IF`/`OP_NOTIF` in a skipped branch: pushing `2` with `false` keeps
the relation. -/
theorem push_skip {gs : List Int} {ls : List Bool} (h : CondRel gs ls)
    (hskip : ls.all id = false) : CondRel (2 :: gs) (false :: ls) := by
  rcases h with ⟨m, rfl, rfl⟩ | ⟨skips, m, rfl, rfl⟩
  · simp at hskip
  · right; exact ⟨false :: skips, m, by simp [List.replicate_succ], rfl⟩

/-- `OP_ELSE`: btcd's `toggleCond` on the top entry and the Lean negation of
the top Boolean keep the relation. -/
theorem toggle {g : Int} {gs : List Int} {l : Bool} {ls : List Bool}
    (h : CondRel (g :: gs) (l :: ls)) : CondRel (toggleCond g :: gs) ((!l) :: ls) := by
  rcases h with ⟨m, hg, hl⟩ | ⟨skips, m, hg, hl⟩
  · cases m with
    | zero => simp at hg
    | succ m =>
      simp only [List.replicate_succ, List.cons.injEq] at hg hl
      obtain ⟨rfl, rfl⟩ := hg
      obtain ⟨rfl, rfl⟩ := hl
      right; exact ⟨[], m, by simp [toggleCond], by simp⟩
  · cases skips with
    | nil =>
      simp only [List.length_nil, List.replicate_zero, List.nil_append, List.cons.injEq] at hg hl
      obtain ⟨rfl, rfl⟩ := hg
      obtain ⟨rfl, rfl⟩ := hl
      left; exact ⟨m + 1, by simp [toggleCond, List.replicate_succ], by simp [List.replicate_succ]⟩
    | cons b rest =>
      simp only [List.length_cons, List.replicate_succ, List.cons_append, List.cons.injEq] at hg hl
      obtain ⟨rfl, rfl⟩ := hg
      obtain ⟨rfl, rfl⟩ := hl
      right; exact ⟨(!l) :: rest, m, by simp [toggleCond, List.replicate_succ], rfl⟩

/-- `OP_ENDIF`: dropping the top entry of both keeps the relation. -/
theorem pop {g : Int} {gs : List Int} {l : Bool} {ls : List Bool}
    (h : CondRel (g :: gs) (l :: ls)) : CondRel gs ls := by
  rcases h with ⟨m, hg, hl⟩ | ⟨skips, m, hg, hl⟩
  · cases m with
    | zero => simp at hg
    | succ m =>
      simp only [List.replicate_succ, List.cons.injEq] at hg hl
      left; exact ⟨m, hg.2, hl.2⟩
  · cases skips with
    | nil =>
      simp only [List.length_nil, List.replicate_zero, List.nil_append, List.cons.injEq] at hg hl
      left; exact ⟨m, hg.2, hl.2⟩
    | cons b rest =>
      simp only [List.length_cons, List.replicate_succ, List.cons_append, List.cons.injEq] at hg hl
      right; exact ⟨rest, m, hg.2, hl.2⟩

end CondRel

end TxscriptEngine
end Perennial
