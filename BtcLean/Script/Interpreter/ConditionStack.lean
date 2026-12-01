/-!
  # Core's compact condition stack

  The interpreter keeps the open `OP_IF` branches as a list of Booleans,
  innermost first (`ExecState.conditions`). Bitcoin Core v28.0 does not
  materialise that list: its `ConditionStack`
  (`src/script/interpreter.cpp:256-318`) stores only the list's size and the
  position, counted from the bottom, of its first false entry (`NO_FALSE`
  when there is none). This module restates Core's class and proves it an
  exact encoding of the list: `ofList` maps a list to Core's two numbers,
  and each of Core's operations on the encoding is the interpreter's
  operation on the list.

  Core stores both numbers as `uint32_t`; the size here is a natural
  number. Core's size grows by one per executed or skipped `OP_IF`/`OP_NOTIF`,
  so it is below the script length, which no consensus-valid script brings
  near `2 ^ 32`.

  Checked claims:
  * `ofList_nil`: the empty list is Core's initial state.
  * `ofList_cons`: pushing a branch is `push_back`.
  * `popBack_ofList_cons`: closing the innermost branch (`OP_ENDIF`) is
    `pop_back`.
  * `toggleTop_ofList_cons`: flipping the innermost branch (`OP_ELSE`) is
    `toggle_top`.
  * `allTrue_ofList`: `all_true()` is the list's "every branch executes".
  * `isEmpty_ofList`: `empty()` is the list's emptiness.
-/

namespace BtcLean.Script

/-- Core's `ConditionStack`: the size of the implied stack of Booleans and the
position, from the bottom, of its first false entry (`none` for `NO_FALSE`). -/
structure ConditionStack where
  /-- `m_stack_size`. -/
  size : Nat
  /-- `m_first_false_pos`, with `none` for `NO_FALSE`. -/
  firstFalse : Option Nat
  deriving DecidableEq, Repr

namespace ConditionStack

/-- The initial state: empty, no false entry. -/
def initial : ConditionStack := ⟨0, none⟩

/-- `empty()`. -/
def isEmpty (c : ConditionStack) : Bool := c.size == 0

/-- `all_true()`. -/
def allTrue (c : ConditionStack) : Bool := c.firstFalse.isNone

/-- `push_back(f)`: a false entry pushed onto an all-true stack becomes the
first false one. -/
def pushBack (c : ConditionStack) (f : Bool) : ConditionStack :=
  ⟨c.size + 1, if c.firstFalse.isNone && !f then some c.size else c.firstFalse⟩

/-- `pop_back()`: popping the first false entry makes the stack all true. -/
def popBack (c : ConditionStack) : ConditionStack :=
  ⟨c.size - 1, if c.firstFalse = some (c.size - 1) then none else c.firstFalse⟩

/-- `toggle_top()`: on an all-true stack the top becomes the first false
entry; toggling the first false entry when it is the top makes the stack all
true; any other toggle is unobservable. -/
def toggleTop (c : ConditionStack) : ConditionStack :=
  match c.firstFalse with
  | none => ⟨c.size, some (c.size - 1)⟩
  | some k => if k = c.size - 1 then ⟨c.size, none⟩ else c

/-- The encoding of the interpreter's list (innermost branch first): its
length and the position, from the bottom, of its first false entry. -/
def ofList (l : List Bool) : ConditionStack := ⟨l.length, l.reverse.findIdx? (· == false)⟩

/-- The empty list is Core's initial state. -/
theorem ofList_nil : ofList [] = initial := rfl

/-- The first false position of a list read bottom first, with one more entry
on top. -/
theorem findIdx?_reverse_cons (b : Bool) (l : List Bool) :
    (b :: l).reverse.findIdx? (· == false) =
      match l.reverse.findIdx? (· == false) with
      | some k => some k
      | none => if b = false then some l.length else none := by
  rw [List.reverse_cons, List.findIdx?_append]
  cases h : l.reverse.findIdx? (· == false) <;> cases b <;> simp

/-- Pushing a branch onto the list is `push_back` on its encoding. -/
theorem ofList_cons (b : Bool) (l : List Bool) : ofList (b :: l) = (ofList l).pushBack b := by
  simp only [ofList, pushBack, List.length_cons, findIdx?_reverse_cons, ConditionStack.mk.injEq,
    true_and]
  split
  · rename_i k hk
    simp only [hk]
    rfl
  · rename_i hk
    simp only [hk]
    cases b <;> rfl

/-- Closing the innermost branch is `pop_back` on the encoding. -/
theorem popBack_ofList_cons (b : Bool) (l : List Bool) : (ofList (b :: l)).popBack = ofList l := by
  simp only [ofList, popBack, List.length_cons, Nat.add_sub_cancel, findIdx?_reverse_cons,
    ConditionStack.mk.injEq, true_and]
  cases h : l.reverse.findIdx? (· == false) with
  | none => cases b <;> simp
  | some k =>
    have hk : k < l.length := by
      have := List.findIdx?_eq_some_iff_findIdx_eq.mp h
      simpa using this.1
    simp [show k ≠ l.length by omega]

/-- Flipping the innermost branch is `toggle_top` on the encoding. -/
theorem toggleTop_ofList_cons (b : Bool) (l : List Bool) :
    (ofList (b :: l)).toggleTop = ofList ((!b) :: l) := by
  simp only [ofList, toggleTop, List.length_cons, Nat.add_sub_cancel, findIdx?_reverse_cons]
  cases h : l.reverse.findIdx? (· == false) with
  | none => cases b <;> simp
  | some k =>
    have hk : k < l.length := by
      have := List.findIdx?_eq_some_iff_findIdx_eq.mp h
      simpa using this.1
    simp [show k ≠ l.length by omega]

/-- `push_back(f)` keeps the stack all true exactly when it was all true and
`f` holds. -/
theorem allTrue_pushBack (c : ConditionStack) (f : Bool) :
    (c.pushBack f).allTrue = (c.allTrue && f) := by
  cases h : c.firstFalse <;> cases f <;> simp [pushBack, allTrue, h]

/-- `all_true()` holds exactly when every branch of the list executes. -/
theorem allTrue_ofList (l : List Bool) : (ofList l).allTrue = l.all id := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [ofList_cons, allTrue_pushBack, ih, List.all_cons, Bool.and_comm]; rfl

/-- `empty()` holds exactly when the list is empty. -/
theorem isEmpty_ofList (l : List Bool) : (ofList l).isEmpty = l.isEmpty := by
  cases l <;> simp [isEmpty, ofList]

end ConditionStack

end BtcLean.Script
