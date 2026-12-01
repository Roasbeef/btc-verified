import BtcLean.Script.SigOps.Count
import BtcLean.Script.Spend.WitnessProgram

/-!
  # Signature-operation counts of the standard templates

  The counts `sigOpCount` gives the standard output templates, for keys and
  hashes of any bytes. Counting reads only the opcodes, so the key bytes
  matter only through their length, which fixes each push's opcode.

  * P2PKH, `OP_DUP OP_HASH160 <20 bytes> OP_EQUALVERIFY OP_CHECKSIG`, counts
    1 accurately and inaccurately. It is also the script a P2WPKH program
    runs (`payToWitnessKeyHashScript`), so the 1 `WitnessSigOps` assigns a
    P2WPKH spend is the accurate count of the script it executes.
  * Bare multisig, `OP_k <key_1> ... <key_n> OP_n OP_CHECKMULTISIG`, counts
    `n` accurately and 20 inaccurately, for `1 ≤ n ≤ 16`.

  Checked claims:
  * `sigOpCount_payToPubKeyHash`: P2PKH counts 1.
  * `sigOpCount_multiSig_accurate`: bare k-of-n multisig counts `n`
    accurately.
  * `sigOpCount_multiSig_inaccurate`: bare multisig counts 20 inaccurately.
-/

namespace BtcLean.Script

/-- The P2PKH output script `OP_DUP OP_HASH160 <hash> OP_EQUALVERIFY
OP_CHECKSIG`. -/
def payToPubKeyHashScript (hash : List UInt8) : List UInt8 :=
  [0x76, 0xa9] ++ pushEncoding hash ++ [0x88, 0xac]

/-- `OP_1..OP_16` for `1 ≤ n ≤ 16`: the byte `0x50 + n`. -/
def smallIntOpcode (n : Nat) : UInt8 := UInt8.ofNat (0x50 + n)

/-- The bare multisig script `OP_required <key_1> ... <key_n> OP_n
OP_CHECKMULTISIG`. -/
def multiSigScript (required : Nat) (keys : List (List UInt8)) : List UInt8 :=
  smallIntOpcode required :: (keys.map pushEncoding).flatten ++
    [smallIntOpcode keys.length, 0xae]

private theorem isSigOpcode_table :
    ∀ n < 256, n < 0xac → isSigOpcode (UInt8.ofNat n) = false := by
  decide +kernel

/-- An opcode below `OP_CHECKSIG` adds nothing. -/
theorem opcodeSigOps_of_lt {op : UInt8} (h : op.toNat < 0xac) (accurate : Bool)
    (previous : UInt8) : opcodeSigOps accurate previous op = 0 := by
  have t := isSigOpcode_table op.toNat op.toNat_lt h
  rw [UInt8.ofNat_toNat] at t
  simp only [isSigOpcode, Bool.or_eq_false_iff] at t
  simp [opcodeSigOps, t.1, t.2]

/-- A direct push of fewer than 76 bytes reads as one token holding them. -/
theorem Token.read_pushEncoding {data : List UInt8} (h : data.length < 0x4c)
    (rest : List UInt8) :
    Token.read (UInt8.ofNat data.length) (data ++ rest) =
      some (⟨UInt8.ofNat data.length, data⟩, rest) := by
  have hop : (UInt8.ofNat data.length).toNat = data.length :=
    UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)
  have hfield : Token.lengthFieldSize (UInt8.ofNat data.length) = 0 := by
    have outside (x : UInt8) (hx : 0x4c ≤ x.toNat) : UInt8.ofNat data.length ≠ x := by
      intro e
      rw [← e, hop] at hx
      omega
    simp [Token.lengthFieldSize, outside 0x4c (by decide), outside 0x4d (by decide),
      outside 0x4e (by decide)]
  have field : Serialize.decodeBitVecLE (Token.lengthFieldSize (UInt8.ofNat data.length))
      (data ++ rest) = some (0, data ++ rest) := by
    rw [hfield]
    rfl
  simp [Token.read, field, Token.directPushLength, hop, show data.length ≤ 75 by omega]

/-- The scan passes over an opcode above `OP_PUSHDATA4` as one byte. -/
theorem sigOpCountFrom_of_gt {op : UInt8} (h : 0x4e < op.toNat) (accurate : Bool)
    (previous : UInt8) (tail : List UInt8) :
    sigOpCountFrom accurate previous (op :: tail) =
      opcodeSigOps accurate previous op + sigOpCountFrom accurate op tail :=
  sigOpCountFrom_of_read_some (Interpreter.Token.read_of_lt h tail)

/-- The scan passes over a direct push of fewer than 76 bytes, adding
nothing. -/
theorem sigOpCountFrom_pushEncoding {data : List UInt8} (h : data.length < 0x4c)
    (accurate : Bool) (previous : UInt8) (rest : List UInt8) :
    sigOpCountFrom accurate previous (pushEncoding data ++ rest) =
      sigOpCountFrom accurate (UInt8.ofNat data.length) rest := by
  have henc : pushEncoding data ++ rest = UInt8.ofNat data.length :: (data ++ rest) := by
    simp [pushEncoding, h]
  have hop : (UInt8.ofNat data.length).toNat < 0xac := by
    rw [UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)]
    omega
  rw [henc, sigOpCountFrom_of_read_some (Token.read_pushEncoding h rest),
    opcodeSigOps_of_lt hop, Nat.zero_add]

/-- The scan passes over a sequence of direct pushes, adding nothing; only
the previous opcode changes. -/
theorem sigOpCountFrom_pushes {keys : List (List UInt8)}
    (h : ∀ key ∈ keys, key.length < 0x4c) (accurate : Bool) (previous : UInt8)
    (rest : List UInt8) : ∃ previous',
      sigOpCountFrom accurate previous ((keys.map pushEncoding).flatten ++ rest) =
        sigOpCountFrom accurate previous' rest := by
  induction keys generalizing previous with
  | nil => exact ⟨previous, rfl⟩
  | cons key keys ih =>
    obtain ⟨previous', e⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
      (UInt8.ofNat key.length)
    refine ⟨previous', ?_⟩
    rw [List.map_cons, List.flatten_cons, List.append_assoc,
      sigOpCountFrom_pushEncoding (h key List.mem_cons_self), e]

/-- The P2PKH script counts 1, accurately and inaccurately, for a hash of
fewer than 76 bytes (in particular the standard 20). -/
theorem sigOpCount_payToPubKeyHash {hash : List UInt8} (h : hash.length < 0x4c)
    (accurate : Bool) : sigOpCount accurate (payToPubKeyHashScript hash) = 1 := by
  unfold sigOpCount payToPubKeyHashScript
  simp only [List.cons_append, List.nil_append]
  rw [sigOpCountFrom_of_gt (op := 0x76) (by decide),
    sigOpCountFrom_of_gt (op := 0xa9) (by decide), sigOpCountFrom_pushEncoding h,
    sigOpCountFrom_of_gt (op := 0x88) (by decide), sigOpCountFrom_of_gt (op := 0xac) (by decide)]
  simp [opcodeSigOps, isCheckSigOpcode, isCheckMultiSigOpcode, sigOpCountFrom]

/-- The script a P2WPKH program runs is the P2PKH script, so its accurate
count is 1, the count `WitnessSigOps` assigns a P2WPKH spend. -/
theorem sigOpCount_payToWitnessKeyHashScript {program : List UInt8}
    (h : program.length = 20) : sigOpCount true (payToWitnessKeyHashScript program) = 1 :=
  sigOpCount_payToPubKeyHash (by omega) true

private theorem sigOpCount_multiSig (accurate : Bool) {required : Nat}
    {keys : List (List UInt8)} (hreq : 1 ≤ required ∧ required ≤ 16)
    (hkeys : 1 ≤ keys.length ∧ keys.length ≤ 16)
    (hsize : ∀ key ∈ keys, key.length < 0x4c) :
    sigOpCount accurate (multiSigScript required keys) =
      if accurate then keys.length else 20 := by
  have small (n : Nat) (hn : 1 ≤ n ∧ n ≤ 16) : (smallIntOpcode n).toNat = 0x50 + n := by
    simp only [smallIntOpcode]
    rw [UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)]
  have hk := small required hreq
  have hn := small keys.length hkeys
  unfold sigOpCount multiSigScript
  rw [List.cons_append, sigOpCountFrom_of_gt (op := smallIntOpcode required) (by omega),
    opcodeSigOps_of_lt (op := smallIntOpcode required) (by omega), Nat.zero_add]
  obtain ⟨previous', e⟩ := sigOpCountFrom_pushes hsize accurate (smallIntOpcode required)
    [smallIntOpcode keys.length, 0xae]
  rw [e, sigOpCountFrom_of_gt (op := smallIntOpcode keys.length) (by omega),
    opcodeSigOps_of_lt (op := smallIntOpcode keys.length) (by omega), Nat.zero_add,
    sigOpCountFrom_of_gt (op := 0xae) (by decide)]
  simp only [sigOpCountFrom, Nat.add_zero, opcodeSigOps, maxPubKeysPerMultiSig]
  cases accurate
  · simp [isCheckSigOpcode, isCheckMultiSigOpcode]
  · simp [isCheckSigOpcode, isCheckMultiSigOpcode, hn]
    omega

/-- Bare `OP_k <key_1> ... <key_n> OP_n OP_CHECKMULTISIG`, with `k` and `n`
from 1 to 16 and keys of fewer than 76 bytes, counts `n` accurately. -/
theorem sigOpCount_multiSig_accurate {required : Nat} {keys : List (List UInt8)}
    (hreq : 1 ≤ required ∧ required ≤ 16) (hkeys : 1 ≤ keys.length ∧ keys.length ≤ 16)
    (hsize : ∀ key ∈ keys, key.length < 0x4c) :
    sigOpCount true (multiSigScript required keys) = keys.length :=
  sigOpCount_multiSig true hreq hkeys hsize

/-- The same bare multisig script counts 20 inaccurately. -/
theorem sigOpCount_multiSig_inaccurate {required : Nat} {keys : List (List UInt8)}
    (hreq : 1 ≤ required ∧ required ≤ 16) (hkeys : 1 ≤ keys.length ∧ keys.length ≤ 16)
    (hsize : ∀ key ∈ keys, key.length < 0x4c) :
    sigOpCount false (multiSigScript required keys) = 20 :=
  sigOpCount_multiSig false hreq hkeys hsize

end BtcLean.Script
