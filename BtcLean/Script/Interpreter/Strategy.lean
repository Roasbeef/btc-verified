/-!
  # Oracle strategies

  A `Strategy Q A α` is a computation whose only access to an outside
  oracle is to ask it a question of type `Q` and continue with the answer of
  type `A`; it ends with a value of type `α`. It is a tree: `done` is a
  leaf, and `ask q next` asks `q` and continues with `next a` for the
  answer `a`.

  Given an answer function, `run` follows the tree to its value and `path`
  lists the questions asked along the way, in order. Because a strategy can
  only learn an answer by asking for it, the questions on `path` are
  exactly the ones the computation consults: `run_congr` and `path_congr`
  say that two answer functions that agree on the questions one of them is
  asked lead to the same value and the same questions.

  `translate` replaces each question by a strategy over another oracle that
  computes its answer. This is how a script run, whose oracle is the
  interpreter's signature checker, becomes part of a spend, whose oracle is
  the spend checker: some interpreter questions become one spend question,
  and some are answered without one.

  Checked claims:
  * `run_pure`, `path_pure`, `run_ask`, `path_ask`, `run_bind`, `path_bind`,
    `run_query`, `path_query`: how `run` and `path` act on each
    constructor and on `bind`.
  * `run_congr`, `path_congr`: answer functions that agree on every question
    asked under the first give the same value and ask the same questions.
  * `run_translate`, `path_translate`: running a translated strategy is
    running the original under the answers the translation computes, and
    its questions are those of each translated question, in order.
-/

namespace BtcLean.Script

/-- A computation that consults an oracle only by asking it questions of
type `Q`, receiving answers of type `A`, and ends with a value of type
`α`. -/
inductive Strategy (Q A α : Type) where
  /-- The computation has ended with this value. -/
  | done (value : α)
  /-- Ask the oracle a question and continue with its answer. -/
  | ask (query : Q) (next : A → Strategy Q A α)

namespace Strategy

variable {Q A Q' A' α β : Type}

/-- The value a strategy ends with when each question is answered by the
given function. -/
def run (answer : Q → A) : Strategy Q A α → α
  | done value => value
  | ask query next => run answer (next (answer query))

/-- The questions a strategy asks, in order, when each question is answered
by the given function. -/
def path (answer : Q → A) : Strategy Q A α → List Q
  | done _ => []
  | ask query next => query :: path answer (next (answer query))

/-- Run a strategy, then continue with the strategy the function gives for
its value. -/
def bind : Strategy Q A α → (α → Strategy Q A β) → Strategy Q A β
  | done value, f => f value
  | ask query next, f => ask query fun a => bind (next a) f

/-- Strategies over one oracle form a monad: `pure` is `done` and `>>=` is
`bind`. -/
instance instMonadStrategy : Monad (Strategy Q A) where
  pure := done
  bind := bind

/-- Ask one question and end with its answer. -/
def query (q : Q) : Strategy Q A A :=
  ask q done

/-- Replace every question by a strategy over another oracle that computes
its answer. -/
def translate (f : Q → Strategy Q' A' A) : Strategy Q A α → Strategy Q' A' α
  | done value => done value
  | ask q next => bind (f q) fun a => translate f (next a)

/-- A strategy that has ended runs to its value. -/
@[simp]
theorem run_pure (answer : Q → A) (value : α) :
    (pure value : Strategy Q A α).run answer = value :=
  rfl

/-- A strategy that has ended asks no questions. -/
@[simp]
theorem path_pure (answer : Q → A) (value : α) :
    (pure value : Strategy Q A α).path answer = [] :=
  rfl

/-- A strategy that asks a question runs as its continuation on the
answer. -/
@[simp]
theorem run_ask (answer : Q → A) (q : Q) (next : A → Strategy Q A α) :
    (ask q next).run answer = (next (answer q)).run answer :=
  rfl

/-- A strategy that asks a question asks it first, then the questions of its
continuation on the answer. -/
@[simp]
theorem path_ask (answer : Q → A) (q : Q) (next : A → Strategy Q A α) :
    (ask q next).path answer = q :: (next (answer q)).path answer :=
  rfl

/-- Asking one question runs to its answer. -/
@[simp]
theorem run_query (answer : Q → A) (q : Q) : (query q : Strategy Q A A).run answer = answer q :=
  rfl

/-- Asking one question asks exactly that question. -/
@[simp]
theorem path_query (answer : Q → A) (q : Q) : (query q : Strategy Q A A).path answer = [q] :=
  rfl

/-- Running `m >>= f` runs `f` on the value of `m`. -/
@[simp]
theorem run_bind (answer : Q → A) (m : Strategy Q A α) (f : α → Strategy Q A β) :
    (m >>= f).run answer = (f (m.run answer)).run answer := by
  induction m with
  | done value => rfl
  | ask q next ih => exact ih (answer q)

/-- The questions of `m >>= f` are those of `m`, then those of `f` on the
value of `m`. -/
@[simp]
theorem path_bind (answer : Q → A) (m : Strategy Q A α) (f : α → Strategy Q A β) :
    (m >>= f).path answer = m.path answer ++ (f (m.run answer)).path answer := by
  induction m with
  | done value => rfl
  | ask q next ih => exact congrArg (q :: ·) (ih (answer q))

/-- Two answer functions that agree on every question a strategy asks under
the first run it to the same value. -/
theorem run_congr {a₁ a₂ : Q → A} {t : Strategy Q A α} (h : ∀ q ∈ t.path a₁, a₁ q = a₂ q) :
    t.run a₁ = t.run a₂ := by
  induction t with
  | done value => rfl
  | ask q next ih =>
    have hq : a₁ q = a₂ q := h q List.mem_cons_self
    simp only [run_ask, ← hq]
    exact ih (a₁ q) fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

/-- Two answer functions that agree on every question a strategy asks under
the first lead it to ask the same questions. -/
theorem path_congr {a₁ a₂ : Q → A} {t : Strategy Q A α} (h : ∀ q ∈ t.path a₁, a₁ q = a₂ q) :
    t.path a₁ = t.path a₂ := by
  induction t with
  | done value => rfl
  | ask q next ih =>
    have hq : a₁ q = a₂ q := h q List.mem_cons_self
    simp only [path_ask, ← hq]
    exact congrArg (q :: ·) (ih (a₁ q) fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

/-- Running a translated strategy is running the original with each question
answered by running its translation. -/
theorem run_translate (answer : Q' → A') (f : Q → Strategy Q' A' A) (t : Strategy Q A α) :
    (t.translate f).run answer = t.run fun q => (f q).run answer := by
  induction t with
  | done value => rfl
  | ask q next ih =>
    change (f q >>= fun a => translate f (next a)).run answer = _
    rw [run_bind, ih]
    rfl

/-- The questions of a translated strategy are, for each question the
original asks under the answers the translation computes, the questions of
that question's translation, in order. -/
theorem path_translate (answer : Q' → A') (f : Q → Strategy Q' A' A) (t : Strategy Q A α) :
    (t.translate f).path answer =
      (t.path fun q => (f q).run answer).flatMap fun q => (f q).path answer := by
  induction t with
  | done value => rfl
  | ask q next ih =>
    change (f q >>= fun a => translate f (next a)).path answer = _
    rw [path_bind, ih]
    rfl

end Strategy

end BtcLean.Script
