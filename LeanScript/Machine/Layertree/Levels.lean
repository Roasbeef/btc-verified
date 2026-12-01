import LeanScript.Machine.Layertree.Level

/-!
  # The path fold of `EXIT_1` at any depth

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  `levels d` is `d` copies of `midLevel`. A level's witness is determined
  by a sibling hash `sh`, a direction `dir` and a sibling sum `c`, given the
  accumulator sums it pads (`levelWitness`); a list of them, bottom level
  first, is the path's witness (`levelsWitness`). `levelsAcc` folds the two
  accumulators (new and old: sums and hashes) along the path, as the
  script does, and `LevelsOK` collects the per-level checks.

  Checked claims:
  * `levels_sound`: a successful run through `levels d` reads `d` level
    witnesses that pass `LevelsOK` and leaves the folded accumulators.
  * `levels_complete`: level witnesses passing `LevelsOK`, with 32-byte
    hashes, make the run leave the folded accumulators.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext LeanScript

local notation "L" => ExtOpcodes.layertree

variable {v : TxView} {ctx : Context}

/-- `PADZ`'s padding of `x`: as many zero bytes as `x` has, then the zero
bytes up to four (top first). -/
def padItems (x : List UInt8) : List (List UInt8) :=
  [List.replicate x.length 0, List.replicate (4 - x.length) 0]

/-- A level's nine witness items for sibling hash `sh`, direction `dir` and
sibling sum `c`, with accumulator sums `a` (new) and `b` (old). -/
def levelWitness (a b : Nat) (w : List UInt8 × List UInt8 × Nat) : List (List UInt8) :=
  padItems (ScriptNum.encode (w.2.2 : Int)) ++ [ScriptNum.encode (w.2.2 : Int), w.1, w.2.1] ++
    padItems (ScriptNum.encode (a : Int)) ++ padItems (ScriptNum.encode (b : Int))

/-- A path's witness items, bottom level first. -/
def levelsWitness : Nat → Nat → List (List UInt8 × List UInt8 × Nat) → List (List UInt8)
  | _, _, [] => []
  | a, b, w :: ws => levelWitness a b w ++ levelsWitness (a + w.2.2) (b + w.2.2) ws

/-- The accumulators (new sum, new hash, old sum, old hash) after folding a
path under tag prefix `np`. -/
def levelsAcc (np : List UInt8) :
    Nat → List UInt8 → Nat → List UInt8 → List (List UInt8 × List UInt8 × Nat) →
      Nat × List UInt8 × Nat × List UInt8
  | a, nh, b, oh, [] => (a, nh, b, oh)
  | a, nh, b, oh, w :: ws =>
    levelsAcc np (a + w.2.2)
      (levelHash np w.2.1 (nh ++ enc9 (ScriptNum.encode (a : Int)))
        (w.1 ++ enc9 (ScriptNum.encode (w.2.2 : Int))))
      (b + w.2.2)
      (levelHash np w.2.1 (oh ++ enc9 (ScriptNum.encode (b : Int)))
        (w.1 ++ enc9 (ScriptNum.encode (w.2.2 : Int)))) ws

/-- The per-level checks along a path: sums below `2 ^ 31` and minimal
directions. -/
def LevelsOK : Nat → Nat → List (List UInt8 × List UInt8 × Nat) → Prop
  | _, _, [] => True
  | a, b, w :: ws => w.2.2 < 2 ^ 31 ∧ a < 2 ^ 31 ∧ b < 2 ^ 31 ∧
      (w.2.1 = [] ∨ w.2.1 = [1]) ∧ LevelsOK (a + w.2.2) (b + w.2.2) ws

/-- The stack the levels leave above `R`. -/
def levelsStack (acc : Nat × List UInt8 × Nat × List UInt8) (np : List UInt8)
    (R : List (List UInt8)) : List (List UInt8) :=
  ScriptNum.encode (acc.1 : Int) :: acc.2.1 :: ScriptNum.encode (acc.2.2.1 : Int) ::
    acc.2.2.2 :: np :: R

/-- `d + 1` levels are one level and `d` more. -/
theorem levels_succ (d : Nat) : levels (d + 1) = level ++ levels d := by
  simp [levels, List.replicate_succ]

/-- A path's witness has nine items per level. -/
theorem levelsWitness_length (a b : Nat) (ws : List (List UInt8 × List UInt8 × Nat)) :
    (levelsWitness a b ws).length = 9 * ws.length := by
  induction ws generalizing a b with
  | nil => rfl
  | cons w ws ih => simp [levelsWitness, levelWitness, padItems, ih]; ring

set_option maxHeartbeats 1000000 in
-- Each level is one application of `level_sound`.
/-- **`levels d`, soundness.** A successful run through `d` levels on
accumulator sums `a`, `b`: the stack below continues with `d` level
witnesses passing `LevelsOK`, and the run went on with the folded
accumulators. -/
theorem levels_sound (hv : ctx.sigVersion = .tapscript) (d : Nat) :
    ∀ {s sf : XState} {ts : List Token} {a b : Nat} {nh oh np : List UInt8}
      {R : List (List UInt8)}, s.core.conditions.all id = true → s.halted = false →
      s.core.stack =
        ScriptNum.encode (a : Int) :: nh :: ScriptNum.encode (b : Int) :: oh :: np :: R →
      xrunTokens L v ctx (levels d ++ ts) s = .ok sf →
      ∃ ws R', ws.length = d ∧ R = levelsWitness a b ws ++ R' ∧ LevelsOK a b ws ∧
        xrunTokens L v ctx ts
          (xmk s (levelsStack (levelsAcc np a nh b oh ws) np R') s.core.altStack
            s.core.conditions (133 * d)) = .ok sf := by
  induction d with
  | zero =>
    intro s sf ts a b nh oh np R hexec hh hs h
    refine ⟨[], R, rfl, rfl, trivial, ?_⟩
    simp only [levels, List.replicate_zero, List.flatten_nil, List.nil_append] at h
    convert h using 2
    simp [xmk, levelsStack, levelsAcc, ← hs]
  | succ d ih =>
    intro s sf ts a b nh oh np R hexec hh hs h
    rw [levels_succ, List.append_assoc] at h
    obtain ⟨ws0, zs0, ss0, sh, dir, wn, zn, wo, zo, R1, rfl, c,
      ⟨hc, rfl, ha, hb, ⟨-, rfl, rfl⟩, ⟨-, rfl, rfl⟩, ⟨-, rfl, rfl⟩, hdir⟩, h⟩ :=
      level_sound hv hexec hh hs h
    obtain ⟨ws, R', hlen, rfl, hok, h⟩ := ih (by simpa using hexec) (by simpa using hh) rfl h
    refine ⟨(sh, dir, c) :: ws, R', by simp [hlen], ?_, ⟨hc, ha, hb, hdir, hok⟩, ?_⟩
    · simp [levelsWitness, levelWitness, padItems]
    · rw [xmk_xmk, show 133 + 133 * d = 133 * (d + 1) by ring] at h
      exact h

set_option maxHeartbeats 1000000 in
-- Each level is one application of `level_complete`.
/-- **`levels d`, completeness.** `d` level witnesses passing `LevelsOK`, with
32-byte sibling and accumulator hashes, a 64-byte tag prefix and room,
make the run go on with the folded accumulators. -/
theorem levels_complete (hv : ctx.sigVersion = .tapscript) :
    ∀ (ws : List (List UInt8 × List UInt8 × Nat)) {s : XState} {ts : List Token} {a b : Nat}
      {nh oh np : List UInt8} {R : List (List UInt8)}, s.core.conditions.all id = true →
      s.halted = false →
      s.core.stack = ScriptNum.encode (a : Int) :: nh :: ScriptNum.encode (b : Int) :: oh ::
        np :: (levelsWitness a b ws ++ R) →
      LevelsOK a b ws → (∀ w ∈ ws, w.1.length = 32) → nh.length = 32 → oh.length = 32 →
      np.length = 64 →
      (levelsWitness a b ws).length + R.length + s.core.altStack.length + 24 ≤ 1000 →
      xrunTokens L v ctx (levels ws.length ++ ts) s =
        xrunTokens L v ctx ts
          (xmk s (levelsStack (levelsAcc np a nh b oh ws) np R) s.core.altStack
            s.core.conditions (133 * ws.length))
  | [], s, ts, a, b, nh, oh, np, R, _, _, hs, _, _, _, _, _, _ => by
    simp only [List.length_nil, levels, List.replicate_zero, List.flatten_nil, List.nil_append]
    congr 1
    obtain ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩ := s
    simp only [levelsWitness, List.nil_append] at hs
    subst hs
    simp [xmk, levelsStack, levelsAcc]
  | (sh, dir, c) :: ws, s, ts, a, b, nh, oh, np, R, hexec, hh, hs, hok, hsh, hnh, hoh, hnp,
      hroom => by
    obtain ⟨hc, ha, hb, hdir, hok⟩ := hok
    simp only [List.length_cons]
    rw [levels_succ, List.append_assoc]
    have hs' : s.core.stack = ScriptNum.encode (a : Int) :: nh :: ScriptNum.encode (b : Int) ::
        oh :: np :: List.replicate (ScriptNum.encode (c : Int)).length 0 ::
        List.replicate (4 - (ScriptNum.encode (c : Int)).length) 0 :: ScriptNum.encode (c : Int) ::
        sh :: dir :: List.replicate (ScriptNum.encode (a : Int)).length 0 ::
        List.replicate (4 - (ScriptNum.encode (a : Int)).length) 0 ::
        List.replicate (ScriptNum.encode (b : Int)).length 0 ::
        List.replicate (4 - (ScriptNum.encode (b : Int)).length) 0 ::
        (levelsWitness (a + c) (b + c) ws ++ R) := by
      rw [hs]; simp [levelsWitness, levelWitness, padItems]
    have h4 : ∀ {n : Nat}, n < 2 ^ 31 → (ScriptNum.encode (n : Int)).length ≤ 4 := fun h =>
      ScriptNum.encode_length_le (k := 4) (by rw [abs_of_nonneg (by omega)]; norm_num; omega)
    rw [level_complete hv hexec hh hs' ⟨hc, rfl, ha, hb, ⟨h4 hc, rfl, rfl⟩, ⟨h4 ha, rfl, rfl⟩,
      ⟨h4 hb, rfl, rfl⟩, hdir⟩ hnh hoh (hsh (sh, dir, c) (by simp)) hnp
      (by simp [levelsWitness, levelWitness, padItems, levelsWitness_length] at hroom ⊢; omega)]
    rw [levels_complete hv ws (by simpa using hexec) (by simpa using hh) rfl hok
      (fun w hw => hsh w (by simp [hw])) (Sha256.sha256_length _) (Sha256.sha256_length _) hnp
      (by simp [levelsWitness, levelWitness, padItems, levelsWitness_length] at hroom ⊢; omega),
      xmk_xmk, show 133 + 133 * ws.length = 133 * (ws.length + 1) by ring]
    rfl

end LeanScript.Layertree
