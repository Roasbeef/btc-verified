import Txscript.FindAndDelete.Spec
import TxscriptGooseProof
import Perennial.Golang.Theory

/-!
  # `scriptOpEnd` is the end of the Lean rule's token

  The fork's `scriptOpEnd(script, pc)` (`txscript/findanddelete.go`) reads
  the opcode at `pc` and returns the offset just past its token, or `-1`.
  Its branches are the opcode's value: above `OP_PUSHDATA4` one byte; below
  `OP_PUSHDATA1` a direct push of that many bytes; `OP_PUSHDATA1/2/4` a
  little-endian length field of one, two or four bytes, assembled with
  `|` and `<<`, then that many bytes. Every truncation returns `-1`.

  `wpScriptOpEnd` proves it returns `opEndWord`, the Lean `opEnd` (the end of
  the token `Token.read` reads at `pc`, `Spec.lean`) as an `int`, for every
  script and every `pc ≥ 0`, including `pc` at or past the end and scripts
  that stop tokenizing. Each Go branch meets the `opEnd_*` lemma of the same
  opcode class; the length fields are `LittleEndian.combine` of their bytes
  (`sint_le2`, `sint_le4`). Every index is checked before it is read, so the
  `int` arithmetic stays below the script length and is exact. The script is
  only read and is owned read-only.

  Checked claims:
  * `lengthFieldSize_of`: the length-field width by opcode value.
  * `take_succ_drop`: a window of bytes is its first byte and the rest.
  * `toNat_W64_uint`, `toNat_or_shiftLeft`, `sint_eq_toNat`: the word facts
    behind `int(b0) | int(b1)<<8 | …`.
  * `sint_le2`, `sint_le4`: Go's two- and four-byte length is the
    little-endian value of the bytes.
  * `W64_natCast_eq`: a natural number equal to a word's signed value is
    that word.
  * `wpScriptOpEnd`: the translated `scriptOpEnd` returns `opEndWord`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptFindAndDelete

open TxscriptCrypto _root_.BtcVerified.Script

/-- `opEnd` as the `int` `scriptOpEnd` returns: `-1` for no token. -/
noncomputable def opEndWord (S : List UInt8) (pc : Nat) : w64 :=
  match opEnd S pc with
  | none => W64 (-1)
  | some k => W64 k

/-- The width of an opcode's length field, by its value: one, two and four
bytes for `OP_PUSHDATA1/2/4`, none otherwise. -/
theorem lengthFieldSize_of (b : w8) : Token.lengthFieldSize (UInt8.ofBitVec b) =
    if b.toNat = 76 then 1 else if b.toNat = 77 then 2 else if b.toNat = 78 then 4 else 0 := by
  simp only [Token.lengthFieldSize, ← UInt8.toNat_inj, UInt8.toNat_ofBitVec]
  rfl

/-- A window of `k + 1` bytes at `i` is the byte at `i` and the window of `k`
bytes after it. -/
theorem take_succ_drop (S : List w8) (i k : Nat) (c : w8) (h : S[i]? = some c) :
    (S.drop i).take (k + 1) = c :: (S.drop (i + 1)).take k := by
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.mp h).2]
  rfl

/-- A byte widened to an `int` has the byte's value. -/
theorem toNat_W64_uint (c : w8) : (W64 (uint.Z c)).toNat = c.toNat := by
  have := c.isLt
  simp only [W64, uint.Z, BitVec.toNat_ofInt]
  omega

/-- Or-ing `y << k` onto an `x` below `2 ^ k` adds `y * 2 ^ k`, when that
does not overflow. -/
theorem toNat_or_shiftLeft (x y s : w64) (k : Nat) (hs : s.toNat = k) (hx : x.toNat < 2 ^ k)
    (hy : y.toNat * 2 ^ k < 2 ^ 64) : (x ||| y <<< s).toNat = x.toNat + y.toNat * 2 ^ k := by
  rw [BitVec.toNat_or, BitVec.shiftLeft_eq', hs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hy, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx,
    Nat.shiftLeft_eq]
  omega

/-- A word below `2 ^ 63` has its unsigned value as its signed value. -/
theorem sint_eq_toNat (w : w64) (h : w.toNat < 2 ^ 63) : sint.Z w = w.toNat :=
  BitVec.toInt_eq_toNat_of_lt (by omega)

/-- Go's `int(b0) | int(b1)<<8` is the little-endian value of the two bytes. -/
theorem sint_le2 (c0 c1 : w8) :
    sint.Z (W64 (uint.Z c0) ||| W64 (uint.Z c1) <<< W64 8) = LittleEndian.combine [c0, c1] := by
  have h0 := c0.isLt
  have h1 := c1.isLt
  have e := toNat_or_shiftLeft (W64 (uint.Z c0)) (W64 (uint.Z c1)) (W64 8) 8 rfl
    (by rw [toNat_W64_uint]; omega) (by rw [toNat_W64_uint]; omega)
  rw [toNat_W64_uint, toNat_W64_uint] at e
  rw [sint_eq_toNat _ (by omega), e]
  simp [LittleEndian.combine]
  omega

/-- Go's `int(b0) | int(b1)<<8 | int(b2)<<16 | int(b3)<<24` is the
little-endian value of the four bytes. -/
theorem sint_le4 (c0 c1 c2 c3 : w8) :
    sint.Z (W64 (uint.Z c0) ||| W64 (uint.Z c1) <<< W64 8 ||| W64 (uint.Z c2) <<< W64 16 |||
      W64 (uint.Z c3) <<< W64 24) = LittleEndian.combine [c0, c1, c2, c3] := by
  have h0 := c0.isLt
  have h1 := c1.isLt
  have h2 := c2.isLt
  have h3 := c3.isLt
  have e1 := toNat_or_shiftLeft (W64 (uint.Z c0)) (W64 (uint.Z c1)) (W64 8) 8 rfl
    (by rw [toNat_W64_uint]; omega) (by rw [toNat_W64_uint]; omega)
  rw [toNat_W64_uint, toNat_W64_uint] at e1
  have e2 := toNat_or_shiftLeft (W64 (uint.Z c0) ||| W64 (uint.Z c1) <<< W64 8)
    (W64 (uint.Z c2)) (W64 16) 16 rfl (by rw [e1]; omega) (by rw [toNat_W64_uint]; omega)
  rw [toNat_W64_uint, e1] at e2
  have e3 := toNat_or_shiftLeft (W64 (uint.Z c0) ||| W64 (uint.Z c1) <<< W64 8 |||
      W64 (uint.Z c2) <<< W64 16)
    (W64 (uint.Z c3)) (W64 24) 24 rfl (by rw [e2]; omega) (by rw [toNat_W64_uint]; omega)
  rw [toNat_W64_uint, e2] at e3
  rw [sint_eq_toNat _ (by omega), e3]
  simp [LittleEndian.combine]
  omega

/-- A natural number equal to a word's signed value is that word. -/
theorem W64_natCast_eq (k : Nat) (w : w64) (h : sint.Z w = k) : W64 (k : Int) = w := by
  rw [← h]
  apply BitVec.eq_of_toInt_eq
  simp [W64, sint.Z]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

set_option maxHeartbeats 1600000 in
-- The proof steps through every branch of `scriptOpEnd` in one declaration.
/-- For any script held read-only and any nonnegative `pc`, the translated
`scriptOpEnd(script, pc)` returns `opEnd` of the script at `pc` as an `int`:
the offset just past the token that `Token.read` reads at `pc`, or `-1` when
nothing is left at `pc` or that read fails. -/
theorem wpScriptOpEnd [FuncUnfold txscript.v2.scriptOpEnd [] txscript.v2.scriptOpEnd.impl]
    (sl : GoSlice) (script : List w8) (pc : w64) (hpc : 0 ≤ sint.Z pc) :
    {{ (sl ↦*□ script : IProp GF) }}
      (App (App (Val #(functions txscript.v2.scriptOpEnd [])) (Val #sl)) (Val #pc))
    {{ RET #(opEndWord (toU8 script) (sint.Z pc).toNat); True }} := by
  wp_start as #Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have Hn : sint.Z sl.len = script.length := by
    rw [Hlen.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]; omega
  wp_auto
  wp_if_destruct
  · rw [opEndWord, opEnd_of_length_le _ _ (by simp; omega)]
    iapply HΦ
    ipureintro; trivial
  · have Hlt : (sint.Z pc).toNat < script.length := by omega
    obtain ⟨b, Hb⟩ : ∃ b, script[(sint.Z pc).toNat]? = some b :=
      ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbd : 0 ≤ sint.Z pc ∧ sint.Z pc < sint.Z sl.len := ⟨hpc, by omega⟩
    simp only [Hbd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z pc) script DFrac.discard b hpc $$ [Hs] with Hs'
    · isplitl
      · iexact Hs
      · ipureintro; exact Hb
    have hB : sint.Z (W64 (uint.Z b)) = b.toNat := by word
    have hpc1 : sint.Z (pc + W64 1) = sint.Z pc + 1 := by word
    have l1 : sint.Z (W64 1) = 1 := rfl
    have l2 : sint.Z (W64 2) = 2 := rfl
    have l4 : sint.Z (W64 4) = 4 := rfl
    have l76 : sint.Z (W64 76) = 76 := rfl
    have l77 : sint.Z (W64 77) = 77 := rfl
    have l78 : sint.Z (W64 78) = 78 := rfl
    have hbl := b.isLt
    try wp_auto
    wp_if_destruct
    · rw [opEndWord, opEnd_of_gt _ _ b Hb (by omega)]
      dsimp only
      rw [W64_natCast_eq _ (pc + W64 1) (by omega)]
      iapply HΦ
      ipureintro; trivial
    try wp_auto
    wp_if_destruct
    · have hsub : sint.Z (sl.len - (pc + W64 1)) = script.length - (sint.Z pc + 1) := by word
      try wp_auto
      wp_if_destruct
      · rw [opEndWord, opEnd_of_direct _ _ b Hb (by omega)]
        simp only [show script.length - ((sint.Z pc).toNat + 1) < b.toNat by omega, ↓reduceIte]
        try wp_auto
        iapply HΦ
        ipureintro; trivial
      · rw [opEndWord, opEnd_of_direct _ _ b Hb (by omega)]
        simp only [show ¬ script.length - ((sint.Z pc).toNat + 1) < b.toNat by omega, ↓reduceIte]
        try wp_auto
        have hsum : sint.Z (pc + W64 1 + W64 (uint.Z b)) = sint.Z pc + 1 + b.toNat := by word
        rw [W64_natCast_eq _ (pc + W64 1 + W64 (uint.Z b)) (by omega)]
        iapply HΦ
        ipureintro; trivial
    have hbz : uint.Z b = b.toNat := rfl
    have hsub : sint.Z (sl.len - (pc + W64 1)) = script.length - (sint.Z pc + 1) := by word
    wp_if_destruct
    · have h76 : b.toNat = 76 := by have := congrArg sint.Z Hif; omega
      have hk := lengthFieldSize_of b
      rw [h76] at hk
      simp only [↓reduceIte] at hk
      try wp_auto
      wp_if_destruct
      · rw [opEndWord, opEnd_of_pushData _ _ b Hb 1 hk (by decide)]
        simp only [show script.length - ((sint.Z pc).toNat + 1) < 1 by omega, ↓reduceIte]
        try wp_auto
        iapply HΦ
        ipureintro; trivial
      · have Hlt1 : (sint.Z pc).toNat + 1 < script.length := by omega
        obtain ⟨c, Hc⟩ : ∃ c, script[(sint.Z pc).toNat + 1]? = some c :=
          ⟨_, List.getElem?_eq_getElem Hlt1⟩
        have Hbd1 : 0 ≤ sint.Z (pc + W64 1) ∧ sint.Z (pc + W64 1) < sint.Z sl.len :=
          ⟨by omega, by omega⟩
        simp only [Hbd1, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl _ script DFrac.discard c Hbd1.1 $$ [Hs] with Hs''
        · isplitl
          · iexact Hs
          · ipureintro
            rw [show (sint.Z (pc + W64 1)).toNat = (sint.Z pc).toNat + 1 by omega]
            exact Hc
        try wp_auto
        have hcz : sint.Z (W64 (uint.Z c)) = c.toNat := by word
        have hpc2 : sint.Z (pc + W64 1 + W64 1) = sint.Z pc + 2 := by word
        have hsub2 : sint.Z (sl.len - (pc + W64 1 + W64 1)) = script.length - (sint.Z pc + 2) := by
          word
        have hcomb : LittleEndian.combine ((script.drop ((sint.Z pc).toNat + 1)).take 1) =
            c.toNat := by
          rw [take_succ_drop _ _ _ _ Hc]; simp [LittleEndian.combine]
        rw [opEndWord, opEnd_of_pushData _ _ b Hb 1 hk (by decide), hcomb]
        simp only [show ¬ script.length - ((sint.Z pc).toNat + 1) < 1 by omega, ↓reduceIte]
        wp_if_destruct
        · simp only [show script.length - ((sint.Z pc).toNat + 1 + 1) < c.toNat by omega,
            ↓reduceIte]
          try wp_auto
          iapply HΦ
          ipureintro; trivial
        · simp only [show ¬ script.length - ((sint.Z pc).toNat + 1 + 1) < c.toNat by omega,
            ↓reduceIte]
          try wp_auto
          have hsum : sint.Z (pc + W64 1 + W64 1 + W64 (uint.Z c)) =
            sint.Z pc + 2 + c.toNat := by word
          rw [W64_natCast_eq _ (pc + W64 1 + W64 1 + W64 (uint.Z c)) (by omega)]
          iapply HΦ
          ipureintro; trivial
    have h76n : b.toNat ≠ 76 := fun h => Hif (by rw [hbz, h]; rfl)
    wp_if_destruct
    · have h77 : b.toNat = 77 := by have := congrArg sint.Z Hif; omega
      have hk := lengthFieldSize_of b
      rw [h77] at hk
      change Token.lengthFieldSize (UInt8.ofBitVec b) = 2 at hk
      try wp_auto
      wp_if_destruct
      · rw [opEndWord, opEnd_of_pushData _ _ b Hb 2 hk (by decide)]
        simp only [show script.length - ((sint.Z pc).toNat + 1) < 2 by omega, ↓reduceIte]
        try wp_auto
        iapply HΦ
        ipureintro; trivial
      · have hq1 : sint.Z (pc + W64 1 + W64 1) = sint.Z pc + 2 := by word
        obtain ⟨c0, Hc0⟩ : ∃ c, script[(sint.Z pc).toNat + 1]? = some c :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨c1, Hc1⟩ : ∃ c, script[(sint.Z pc).toNat + 2]? = some c :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have Hbd1 : 0 ≤ sint.Z (pc + W64 1) ∧ sint.Z (pc + W64 1) < sint.Z sl.len :=
          ⟨by omega, by omega⟩
        simp only [Hbd1, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl _ script DFrac.discard c0 Hbd1.1 $$ [Hs] with Hs1
        · isplitl
          · iexact Hs
          · ipureintro
            rw [show (sint.Z (pc + W64 1)).toNat = (sint.Z pc).toNat + 1 by omega]
            exact Hc0
        try wp_auto
        have Hbd2 : 0 ≤ sint.Z (pc + W64 1 + W64 1) ∧ sint.Z (pc + W64 1 + W64 1) < sint.Z sl.len :=
          ⟨by omega, by omega⟩
        simp only [Hbd2, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl _ script DFrac.discard c1 Hbd2.1 $$ [Hs] with Hs2
        · isplitl
          · iexact Hs
          · ipureintro
            rw [show (sint.Z (pc + W64 1 + W64 1)).toNat = (sint.Z pc).toNat + 2 by omega]
            exact Hc1
        try wp_auto
        try wp_auto
        have hsz := sint_le2 c0 c1
        have hcomb : LittleEndian.combine ((script.drop ((sint.Z pc).toNat + 1)).take 2) =
            LittleEndian.combine [c0, c1] := by
          rw [take_succ_drop _ _ _ _ Hc0,
            take_succ_drop _ _ _ _ (by simpa [Nat.add_assoc] using Hc1)]
          rfl
        have hszb : LittleEndian.combine [c0, c1] < 2 ^ 16 := by
          have := LittleEndian.combine_bound [c0, c1]; simpa using this
        have hsub2 : sint.Z (sl.len - (pc + W64 1 + W64 2)) = script.length - (sint.Z pc + 3) := by
          word
        rw [opEndWord, opEnd_of_pushData _ _ b Hb 2 hk (by decide), hcomb]
        simp only [show ¬ script.length - ((sint.Z pc).toNat + 1) < 2 by omega, ↓reduceIte]
        wp_if_destruct
        · simp only [show script.length - ((sint.Z pc).toNat + 1 + 2) <
            LittleEndian.combine [c0, c1] by omega, ↓reduceIte]
          try wp_auto
          iapply HΦ
          ipureintro; trivial
        · simp only [show ¬ script.length - ((sint.Z pc).toNat + 1 + 2) <
            LittleEndian.combine [c0, c1] by omega, ↓reduceIte]
          try wp_auto
          generalize (W64 (uint.Z c0) ||| W64 (uint.Z c1) <<< W64 8) = sz at *
          have hsum : sint.Z ((pc + W64 1 + W64 2) + sz) =
              sint.Z pc + 3 + LittleEndian.combine [c0, c1] := by
            word
          rw [W64_natCast_eq _ ((pc + W64 1 + W64 2) + sz) (by omega)]
          iapply HΦ
          ipureintro; trivial
    · have h78 : b.toNat = 78 := by
        have h77n : b.toNat ≠ 77 := fun h => Hif (by rw [hbz, h]; rfl)
        omega
      have hk := lengthFieldSize_of b
      rw [h78] at hk
      change Token.lengthFieldSize (UInt8.ofBitVec b) = 4 at hk
      try wp_auto
      wp_if_destruct
      · rw [opEndWord, opEnd_of_pushData _ _ b Hb 4 hk (by decide)]
        simp only [show script.length - ((sint.Z pc).toNat + 1) < 4 by omega, ↓reduceIte]
        try wp_auto
        iapply HΦ
        ipureintro; trivial
      have hq1 : sint.Z (pc + W64 1 + W64 1) = sint.Z pc + 2 := by word
      have hq2 : sint.Z (pc + W64 1 + W64 2) = sint.Z pc + 3 := by word
      have hq3 : sint.Z (pc + W64 1 + W64 3) = sint.Z pc + 4 := by word
      obtain ⟨c0, Hc0⟩ : ∃ c, script[(sint.Z pc).toNat + 1]? = some c :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨c1, Hc1⟩ : ∃ c, script[(sint.Z pc).toNat + 2]? = some c :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨c2, Hc2⟩ : ∃ c, script[(sint.Z pc).toNat + 3]? = some c :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨c3, Hc3⟩ : ∃ c, script[(sint.Z pc).toNat + 4]? = some c :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have Hbd1 : 0 ≤ sint.Z (pc + W64 1) ∧ sint.Z (pc + W64 1) < sint.Z sl.len :=
        ⟨by omega, by omega⟩
      simp only [Hbd1, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index sl _ script DFrac.discard c0 Hbd1.1 $$ [Hs] with Hs1
      · isplitl
        · iexact Hs
        · ipureintro
          rw [show (sint.Z (pc + W64 1)).toNat = (sint.Z pc).toNat + 1 by omega]
          exact Hc0
      try wp_auto
      have Hbd2 : 0 ≤ sint.Z (pc + W64 1 + W64 1) ∧ sint.Z (pc + W64 1 + W64 1) < sint.Z sl.len :=
        ⟨by omega, by omega⟩
      simp only [Hbd2, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index sl _ script DFrac.discard c1 Hbd2.1 $$ [Hs] with Hs2
      · isplitl
        · iexact Hs
        · ipureintro
          rw [show (sint.Z (pc + W64 1 + W64 1)).toNat = (sint.Z pc).toNat + 2 by omega]
          exact Hc1
      try wp_auto
      have Hbd3 : 0 ≤ sint.Z (pc + W64 1 + W64 2) ∧ sint.Z (pc + W64 1 + W64 2) < sint.Z sl.len :=
        ⟨by omega, by omega⟩
      simp only [Hbd3, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index sl _ script DFrac.discard c2 Hbd3.1 $$ [Hs] with Hs3
      · isplitl
        · iexact Hs
        · ipureintro
          rw [show (sint.Z (pc + W64 1 + W64 2)).toNat = (sint.Z pc).toNat + 3 by omega]
          exact Hc2
      try wp_auto
      have Hbd4 : 0 ≤ sint.Z (pc + W64 1 + W64 3) ∧ sint.Z (pc + W64 1 + W64 3) < sint.Z sl.len :=
        ⟨by omega, by omega⟩
      simp only [Hbd4, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index sl _ script DFrac.discard c3 Hbd4.1 $$ [Hs] with Hs4
      · isplitl
        · iexact Hs
        · ipureintro
          rw [show (sint.Z (pc + W64 1 + W64 3)).toNat = (sint.Z pc).toNat + 4 by omega]
          exact Hc3
      try wp_auto
      have hsz := sint_le4 c0 c1 c2 c3
      have hcomb : LittleEndian.combine ((script.drop ((sint.Z pc).toNat + 1)).take 4) =
          LittleEndian.combine [c0, c1, c2, c3] := by
        rw [take_succ_drop _ _ _ _ Hc0,
            take_succ_drop _ _ _ _ (by simpa [Nat.add_assoc] using Hc1),
            take_succ_drop _ _ _ _ (by simpa [Nat.add_assoc] using Hc2),
            take_succ_drop _ _ _ _ (by simpa [Nat.add_assoc] using Hc3)]
        rfl
      have hszb : LittleEndian.combine [c0, c1, c2, c3] < 2 ^ 32 := by
        have := LittleEndian.combine_bound [c0, c1, c2, c3]; simpa using this
      have hsub2 : sint.Z (sl.len - (pc + W64 1 + W64 4)) = script.length - (sint.Z pc + 5) := by
        word
      rw [opEndWord, opEnd_of_pushData _ _ b Hb 4 hk (by decide), hcomb]
      simp only [show ¬ script.length - ((sint.Z pc).toNat + 1) < 4 by omega, ↓reduceIte]
      wp_if_destruct
      · simp only [show script.length - ((sint.Z pc).toNat + 1 + 4) <
          LittleEndian.combine [c0, c1, c2, c3] by omega, ↓reduceIte]
        try wp_auto
        iapply HΦ
        ipureintro; trivial
      · simp only [show ¬ script.length - ((sint.Z pc).toNat + 1 + 4) <
          LittleEndian.combine [c0, c1, c2, c3] by omega, ↓reduceIte]
        try wp_auto
        generalize (W64 (uint.Z c0) ||| W64 (uint.Z c1) <<< W64 8 |||
            W64 (uint.Z c2) <<< W64 16 ||| W64 (uint.Z c3) <<< W64 24) = sz at *
        have hsum : sint.Z ((pc + W64 1 + W64 4) + sz) =
            sint.Z pc + 5 + LittleEndian.combine [c0, c1, c2, c3] := by
          word
        rw [W64_natCast_eq _ ((pc + W64 1 + W64 4) + sz) (by omega)]
        iapply HΦ
        ipureintro; trivial


end
end TxscriptFindAndDelete
end Perennial
