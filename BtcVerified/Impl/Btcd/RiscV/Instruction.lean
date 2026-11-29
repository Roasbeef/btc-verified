/-!
  # RV64 integer instructions used by the pinned btcd functions

  The decoder reads the architectural bit fields directly from little-endian
  instruction parcels. Compressed forms expand into the corresponding integer
  operation with a two-byte fallthrough. Unsupported encodings return none.
-/

namespace BtcVerified.Impl.Btcd.RiscV

/-- A register or virtual address on RV64. -/
abbrev Word := BitVec 64

/-- Operations in the RV64IMC fragment emitted for the proved functions. -/
inductive Instruction where
  | addi (rd rs : Nat) (imm : Word)
  | addiw (rd rs : Nat) (imm : Word)
  | auipc (rd : Nat) (imm : Word)
  | sub (rd rs rt : Nat)
  | mul (rd rs rt : Nat)
  | mulhu (rd rs rt : Nat)
  | lb (rd rs : Nat) (imm : Word)
  | lui (rd : Nat) (imm : Word)
  | add (rd rs rt : Nat)
  | andi (rd rs : Nat) (imm : Word)
  | xori (rd rs : Nat) (imm : Word)
  | sltiu (rd rs : Nat) (imm : Word)
  | band (rd rs rt : Nat)
  | bor (rd rs rt : Nat)
  | bxor (rd rs rt : Nat)
  | slli (rd rs count : Nat)
  | srli (rd rs count : Nat)
  | srai (rd rs count : Nat)
  | srl (rd rs rt : Nat)
  | load (rd rs width : Nat) (imm : Word)
  | lw (rd rs : Nat) (imm : Word)
  | sb (rs rt : Nat) (imm : Word)
  | sh (rs rt : Nat) (imm : Word)
  | sw (rs rt : Nat) (imm : Word)
  | sd (rs rt : Nat) (imm : Word)
  | beq (rs rt : Nat) (disp : Word)
  | bne (rs rt : Nat) (disp : Word)
  | bltu (rs rt : Nat) (disp : Word)
  | blt (rs rt : Nat) (disp : Word)
  | bge (rs rt : Nat) (disp : Word)
  | bgeu (rs rt : Nat) (disp : Word)
  | jal (rd : Nat) (disp : Word)
  | jalr (rd rs : Nat) (imm : Word)
  deriving DecidableEq, Repr

private def bits (w lo n : Nat) : Nat := (w / 2^lo) % 2^n

private def sx (n v : Nat) : Word := (BitVec.ofNat n v).signExtend 64

/-- Decode the supported standard 32-bit encodings, including the discontiguous
signed branch and jump displacements. -/
def decode32 (w : Nat) : Option Instruction := Id.run do
  let rd := bits w 7 5
  let a := bits w 15 5
  let b := bits w 20 5
  let f := bits w 12 3
  let imm := sx 12 (bits w 20 12)
  let branch := sx 13 (bits w 31 1 * 4096 + bits w 7 1 * 2048 +
    bits w 25 6 * 32 + bits w 8 4 * 2)
  match bits w 0 7 with
  | 0x17 => return some (.auipc rd (sx 32 (bits w 12 20 * 4096)))
  | 0x37 => return some (.lui rd (sx 32 (bits w 12 20 * 4096)))
  | 0x1b => return if f = 0 then some (.addiw rd a imm) else none
  | 0x13 =>
    match f, bits w 26 6 with
    | 0, _ => return some (.addi rd a imm)
    | 3, _ => return some (.sltiu rd a imm)
    | 4, _ => return some (.xori rd a imm)
    | 7, _ => return some (.andi rd a imm)
    | 1, 0 => return some (.slli rd a (bits w 20 6))
    | 5, 0 => return some (.srli rd a (bits w 20 6))
    | _, _ => return none
  | 0x33 =>
    match f, bits w 25 7 with
    | 0, 0 => return some (.add rd a b)
    | 0, 32 => return some (.sub rd a b)
    | 0, 1 => return some (.mul rd a b)
    | 3, 1 => return some (.mulhu rd a b)
    | 4, 0 => return some (.bxor rd a b)
    | 5, 0 => return some (.srl rd a b)
    | 6, 0 => return some (.bor rd a b)
    | 7, 0 => return some (.band rd a b)
    | _, _ => return none
  | 0x03 =>
    match f with
    | 0 => return some (.lb rd a imm)
    | 4 => return some (.load rd a 1 imm)
    | 5 => return some (.load rd a 2 imm)
    | 2 => return some (.lw rd a imm)
    | 3 => return some (.load rd a 8 imm)
    | 6 => return some (.load rd a 4 imm)
    | _ => return none
  | 0x23 =>
    let offset := sx 12 (bits w 25 7 * 32 + bits w 7 5)
    match f with
    | 0 => return some (.sb a b offset)
    | 1 => return some (.sh a b offset)
    | 2 => return some (.sw a b offset)
    | 3 => return some (.sd a b offset)
    | _ => return none
  | 0x63 =>
    match f with
    | 0 => return some (.beq a b branch)
    | 1 => return some (.bne a b branch)
    | 6 => return some (.bltu a b branch)
    | 4 => return some (.blt a b branch)
    | 5 => return some (.bge a b branch)
    | 7 => return some (.bgeu a b branch)
    | _ => return none
  | 0x6f => return some (.jal rd (sx 21 (bits w 31 1 * 1048576 + bits w 12 8 * 4096 +
      bits w 20 1 * 2048 + bits w 21 10 * 2)))
  | 0x67 => return if f = 0 then some (.jalr rd a imm) else none
  | _ => return none

/-- Decode the compressed forms used by the linked functions. -/
def decode16 (w : Nat) : Option Instruction := Id.run do
  let rd := bits w 7 5
  let rs := bits w 2 5
  let ci := bits w 12 1 * 32 + rs
  match bits w 0 2, bits w 13 3 with
  | 0, 0 =>
    let offset := bits w 7 4 * 64 + bits w 11 2 * 16 + bits w 5 1 * 8 + bits w 6 1 * 4
    return if offset = 0 then none else some (.addi (8 + bits w 2 3) 2 (BitVec.ofNat 64 offset))
  | 0, 3 =>
    let offset := bits w 5 2 * 64 + bits w 10 3 * 8
    return some (.load (8 + bits w 2 3) (8 + bits w 7 3) 8 (BitVec.ofNat 64 offset))
  | 1, 0 => return some (.addi rd rd (sx 6 ci))
  | 1, 1 => return if rd = 0 then none else some (.addiw rd rd (sx 6 ci))
  | 1, 2 => return some (.addi rd 0 (sx 6 ci))
  | 1, 3 =>
    if rd = 0 ∨ ci = 0 then return none
    if rd = 2 then
      let offset := bits w 12 1 * 512 + bits w 3 2 * 128 + bits w 5 1 * 64 +
        bits w 2 1 * 32 + bits w 6 1 * 16
      return some (.addi 2 2 (sx 10 offset))
    return some (.lui rd (sx 18 (ci * 4096)))
  | 1, 4 =>
    let dst := 8 + bits w 7 3
    if bits w 10 2 = 0 then return some (.srli dst dst ci)
    if bits w 10 2 = 1 then return some (.srai dst dst ci)
    if bits w 10 3 = 3 then
      let src := 8 + bits w 2 3
      if bits w 5 2 = 0 then return some (.sub dst dst src)
      if bits w 5 2 = 1 then return some (.bxor dst dst src)
      if bits w 5 2 = 3 then return some (.band dst dst src)
    return none
  | 2, 0 => return some (.slli rd rd ci)
  | 2, 2 =>
    let offset := bits w 2 2 * 64 + bits w 12 1 * 32 + bits w 4 3 * 4
    return if rd = 0 then none else some (.lw rd 2 (BitVec.ofNat 64 offset))
  | 2, 3 =>
    let offset := bits w 2 3 * 64 + bits w 12 1 * 32 + bits w 5 2 * 8
    return if rd = 0 then none else some (.load rd 2 8 (BitVec.ofNat 64 offset))
  | 2, 4 =>
    if rd = 0 ∨ rs = 0 then return none
    return some (.add rd (if bits w 12 1 = 0 then 0 else rd) rs)
  | 2, 6 => return some (.sw 2 rs (BitVec.ofNat 64 (bits w 7 2 * 64 + bits w 9 4 * 4)))
  | 2, 7 => return some (.sd 2 rs (BitVec.ofNat 64 (bits w 7 3 * 64 + bits w 10 3 * 8)))
  | _, _ => return none

-- The flush frame uses both signs of C.ADDI16SP. An immediate of zero is reserved.
example : decode16 0x717d = some (.addi 2 2 (-16)) ∧
    decode16 0x6141 = some (.addi 2 2 16) ∧ decode16 0x6101 = none := by decide

-- The scanner forms the tokenizer address with C.ADDI4SPN. Zero is reserved.
example : decode16 0x1808 = some (.addi 10 2 48) ∧ decode16 0x0008 = none := by decide

/-- The compressed arithmetic parcels on the linked direct-push path decode to
an arithmetic shift, an AND, and a subtraction of the specified registers. -/
theorem decode16_direct_push_alu :
    decode16 0x977d = some (.srai 14 14 63) ∧
    decode16 0x8f61 = some (.band 14 14 8) ∧
    decode16 0x8e81 = some (.sub 13 13 8) := by decide

end BtcVerified.Impl.Btcd.RiscV
