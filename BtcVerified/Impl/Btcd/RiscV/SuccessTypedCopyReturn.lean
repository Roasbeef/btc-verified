import BtcVerified.Impl.Btcd.RiscV.SuccessMemmoveOneByte
import Std.Tactic.BVDecide

/-!
  # Returning from the linked runtime typed copy

  After the one-byte `runtime.memmove` returns, `runtime.typedmemmove`
  reloads its saved return address, releases its 40-byte frame, and returns
  to the map wrapper. The byte copier's write is already reflected in memory.

  Checked claims:
  * The linked typed-copy epilogue retires RET after restoring its caller's
    return address and stack pointer, without changing memory.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.RuntimeTypedCopy

set_option maxRecDepth 8192

/-- The linked typed-copy epilogue reloads the saved return address, restores
its 40-byte frame, and retires RET with memory and copy arguments intact. -/
theorem returns_after_memmove (r : Nat → Word) (m : Memory)
    (code : Text.Mapped entry image m)
    (aligned : readLE m (r 2) 8 &&& ~~~1 = readLE m (r 2) 8) :
    Finishes ⟨entry + 72, r, m⟩ (fun s =>
      s.pc = readLE m (r 2) 8 ∧ s.regs 1 = readLE m (r 2) 8 ∧
      s.regs 2 = r 2 + 40 ∧ s.regs 10 = r 10 ∧
      s.regs 11 = r 11 ∧ s.regs 12 = r 12 ∧
      s.regs 27 = r 27 ∧ s.mem = m) := by
  symbol_step (entry, image, code) 72 2 (.load 1 2 8 0)
  symbol_step (entry, image, code) 74 4 (.addi 2 2 40)
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    78 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ code)
    ((Text.readText (by decide) code 78 4 (by decide)).trans (by decide))
  simp (config := { decide := true }) only [execute, reg, put_apply, ↓reduceIte]
  simp only [and_true]
  rw [show readLE m (r 2) 8 + (0 : Word) = readLE m (r 2) 8 by bv_decide]
  exact aligned

/-- A run that retires a return also arrives at the post-return state. -/
private theorem arrivesOfFinishes {s : State} {post : State → Prop}
    (h : Finishes s post) : Arrives s post := by
  obtain ⟨before, after, path, _, ret, done⟩ := h
  exact ⟨after, path.tail ret, done⟩

/-- On the forward one-byte path, the linked typed-copy body calls the linked
byte copier, resumes at offset 72, and returns to its caller with the copied
byte, restored stack pointer, and saved return address. -/
theorem copies_one_byte_and_returns (r : Nat → Word) (m : Memory)
    (v : Input r m)
    (forward : (r 11).toNat < (r 12).toNat)
    (memmoveCode : Text.Mapped Memmove.entry Memmove.image
      (frameMemory m (r 2) (r 1)))
    (memmoveCodeSafe : DisjointRead (r 11) 1 Memmove.entry Memmove.image.size)
    (typedCodeSafe : DisjointRead (r 11) 1 entry image.size)
    (frameSafe : DisjointRead (r 11) 1 (r 2 + (-40)) 8)
    (returnAligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨entry, r, m⟩ (fun s =>
      s.pc = r 1 ∧ s.regs 1 = r 1 ∧ s.regs 2 = r 2 ∧
      s.regs 10 = r 11 + 1 ∧ s.regs 11 = r 12 + 1 ∧
      s.regs 12 = 0 ∧
      s.mem = storeLE 1 (frameMemory m (r 2) (r 1)) (r 11)
        (((frameMemory m (r 2) (r 1)) (r 12)).signExtend 64)) := by
  obtain ⟨⟨pc, q, mem⟩, prefixPath, hpc, hra, hsp, _, hdst, hsrc, hlen, _, hmem⟩ :=
    calls_one_byte_memmove r m v
  dsimp only at hpc hra hsp hdst hsrc hlen hmem
  subst pc mem
  have copyRun := Memmove.copies_one_byte_forward_and_returns q
    (frameMemory m (r 2) (r 1)) memmoveCode
    (by simpa only [hdst, hsrc] using forward) hlen
    (by simpa only [hdst] using memmoveCodeSafe)
    (by simpa only [hra] using (show entry + 72 &&& ~~~1 = entry + 72 by decide))
  obtain ⟨⟨pc', q', mem'⟩, copied, hpc', hra', hsp', hdst', hsrc', hlen', _, hmem'⟩ :=
    arrivesOfFinishes copyRun
  dsimp only at hpc' hra' hsp' hdst' hsrc' hlen' hmem'
  subst pc' mem'
  let out := Memmove.copyMemory q (frameMemory m (r 2) (r 1))
  have codeOut : Text.Mapped entry image out := by
    have codeFrame : Text.Mapped entry image (frameMemory m (r 2) (r 1)) :=
      v.code.afterStore 8 (r 1) v.codeSafe
    exact codeFrame.afterStore 1
      (((frameMemory m (r 2) (r 1)) (q 11)).signExtend 64)
      (by simpa only [hdst] using! typedCodeSafe)
  have slot : readLE out (q' 2) 8 = r 1 := by
    rw [hsp', hsp]
    change readLE (storeLE 1 (frameMemory m (r 2) (r 1)) (q 10)
      (((frameMemory m (r 2) (r 1)) (q 11)).signExtend 64)) (r 2 + (-40)) 8 = _
    rw [(by simpa only [hdst] using frameSafe :
      DisjointRead (q 10) 1 (r 2 + (-40)) 8).read_store]
    exact readLE_store64 m (r 2 + (-40)) (r 1)
  have tail := returns_after_memmove q' out codeOut
    (by simpa only [slot] using returnAligned)
  obtain ⟨before, after, tailPath, ret, tailStep,
    endPc, endRa, endSp, endDst, endSrc, endLen, _, endMem⟩ := tail
  have copiedPath : Reaches
      ⟨memmoveEntry, q, frameMemory m (r 2) (r 1)⟩
      ⟨entry + 72, q', out⟩ := by
    simpa only [hra, memmoveEntry, Memmove.entry, out] using copied
  refine ⟨before, after, (prefixPath.trans copiedPath).trans tailPath,
    ret, tailStep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact endPc.trans slot
  · exact endRa.trans slot
  · rw [endSp, hsp', hsp]
    bv_decide
  · exact endDst.trans (hdst'.trans (congrArg (· + 1) hdst))
  · exact endSrc.trans (hsrc'.trans (congrArg (· + 1) hsrc))
  · exact endLen.trans hlen'
  · rw [endMem]
    simp only [out, Memmove.copyMemory, hdst, hsrc]

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.RuntimeTypedCopy
