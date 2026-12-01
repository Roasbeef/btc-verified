import LeanScript.Std.HashFn
import LeanScript.Primitive

/-!
  # The standard primitives

  The leaves of everyday spending conditions, with their bytes per backend,
  their positional meaning, their stack-free meaning and their satisfier:

  | primitive        | tapscript bytes                                  | shape   |
  |------------------|--------------------------------------------------|---------|
  | `pk key`         | `<key> OP_CHECKSIG`                              | `.bool` |
  | `hash fn digest` | `OP_SIZE <32> OP_EQUALVERIFY fn <digest> OP_EQUAL`| `.bool` |
  | `after n`        | `<n> OP_CHECKLOCKTIMEVERIFY OP_DROP`             | `.verify` |
  | `older n`        | `<n> OP_CHECKSEQUENCEVERIFY OP_DROP`             | `.verify` |
  | `thresh k keys`  | `<k₁> OP_CHECKSIG <k₂> OP_CHECKSIGADD … <k> OP_NUMEQUAL` | `.bool` |

  Witness version 0 uses 33-byte compressed keys and, having no
  `OP_CHECKSIGADD`, sums the threshold with `OP_SWAP <kᵢ> OP_CHECKSIG
  OP_ADD`. A hash lock requires a 32-byte preimage (`OP_SIZE`), so a
  satisfaction cannot be malleated by a longer one.

  Signature positions are judged by `sigHit` (a non-empty, accepted
  signature) and `SigAllowed`: in tapscript a non-empty signature that does
  not verify aborts the script (BIP342), so it is not allowed at all; in
  witness version 0 it only yields false.
-/

namespace LeanScript

open BtcLean.Script

/-- The standard primitive conditions, indexed by what they leave on the
stack. -/
inductive Prim : Out → Type where
  /-- A signature by a key: `<key> OP_CHECKSIG`. -/
  | pk (key : List UInt8) : Prim .bool
  /-- A 32-byte preimage of a digest under a hash opcode. -/
  | hash (fn : HashFn) (digest : List UInt8) : Prim .bool
  /-- An absolute lock time: `<n> OP_CHECKLOCKTIMEVERIFY OP_DROP`. -/
  | after (n : Nat) : Prim .verify
  /-- A relative lock time: `<n> OP_CHECKSEQUENCEVERIFY OP_DROP`. -/
  | older (n : Nat) : Prim .verify
  /-- Exactly `k` of the keys sign (any further positions empty). -/
  | thresh (k : Nat) (keys : List (List UInt8)) : Prim .bool

/-- The key length a backend uses: 32-byte x-only keys in tapscript, 33-byte
compressed keys in witness version 0. -/
def keyLength : Backend → Nat
  | .tapscript => 32
  | .witnessV0 => 33

/-- A signature position is a hit: a non-empty signature the spend accepts
for the key. -/
def sigHit (env : Env) (sig key : List UInt8) : Bool := !sig.isEmpty && env.sigOk sig key

/-- What may stand at a signature position without aborting: the empty
string or an accepted signature; in witness version 0 any element. -/
def SigAllowed (env : Env) (sig key : List UInt8) : Prop :=
  sig = [] ∨ env.sigOk sig key = true ∨ env.backend = .witnessV0

/-- The number of hits of signatures against keys, position by position. -/
def hitCount (env : Env) (sigs keys : List (List UInt8)) : Nat :=
  ((sigs.zip keys).filter fun p => sigHit env p.1 p.2).length

/-- The threshold signatures the satisfier picks: walking the keys in order,
the material's accepted signature while fewer than `n` are still needed,
and the empty string otherwise. -/
def threshWitness (env : Env) (m : Material) : Nat → List (List UInt8) → List (List UInt8)
  | _, [] => []
  | 0, _ :: keys => [] :: threshWitness env m 0 keys
  | n + 1, key :: keys =>
    match m.signature key with
    | some sig =>
      if sigHit env sig key then sig :: threshWitness env m n keys
      else [] :: threshWitness env m (n + 1) keys
    | none => [] :: threshWitness env m (n + 1) keys

namespace Prim

/-- The tokens of a primitive on a backend. -/
def tokens : {o : Out} → Backend → Prim o → List Token
  | _, _, .pk key => [pushToken key, opToken 0xac]
  | _, _, .hash fn digest =>
    [opToken 0x82, pushToken [0x20], opToken 0x88, opToken fn.opcode, pushToken digest,
      opToken 0x87]
  | _, _, .after n => [pushNum n, opToken 0xb1, opToken 0x75]
  | _, _, .older n => [pushNum n, opToken 0xb2, opToken 0x75]
  | _, _, .thresh _ [] => []
  | _, .tapscript, .thresh k (key :: keys) =>
    [pushToken key, opToken 0xac] ++ keys.flatMap (fun key => [pushToken key, opToken 0xba]) ++
      [pushNum k, opToken 0x9c]
  | _, .witnessV0, .thresh k (key :: keys) =>
    [pushToken key, opToken 0xac] ++
      keys.flatMap (fun key => [opToken 0x7c, pushToken key, opToken 0xac, opToken 0x93]) ++
      [pushNum k, opToken 0x9c]

/-- Well-formedness on a backend: keys of the backend's length, digests of
the hash's length, lock times below `2 ^ 31`, and a non-empty threshold key
list with `k` at most its length. -/
def wellFormed : {o : Out} → Backend → Prim o → Bool
  | _, b, .pk key => key.length == keyLength b
  | _, _, .hash fn digest => digest.length == fn.digestLength
  | _, _, .after n => decide (n < 2 ^ 31)
  | _, _, .older n => decide (n < 2 ^ 31)
  | _, b, .thresh k keys =>
    !keys.isEmpty && keys.all (fun key => key.length == keyLength b) &&
      decide (k ≤ keys.length) && decide (keys.length < 2 ^ 31)

/-- The positional meaning of a primitive on witness items (top first). -/
def eval (env : Env) : {o : Out} → Prim o → List (List UInt8) → Bool → Prop
  | _, .pk key, w, v => ∃ sig, w = [sig] ∧ SigAllowed env sig key ∧ v = sigHit env sig key
  | _, .hash fn digest, w, v => ∃ x, w = [x] ∧ x.length = 32 ∧ v = decide (fn.apply x = digest)
  | _, .after n, w, v => w = [] ∧ env.lockTimeOk n = true ∧ v = true
  | _, .older n, w, v => w = [] ∧ env.sequenceOk n = true ∧ v = true
  | _, .thresh k keys, w, v => w.length = keys.length ∧
      (∀ p ∈ w.zip keys, SigAllowed env p.1 p.2) ∧ v = decide (hitCount env w keys = k)

/-- The stack-free meaning of a primitive. -/
def holds (offer : Offer) : {o : Out} → Prim o → Prop
  | _, .pk key => offer.signed key
  | _, .hash fn digest => ∃ x, offer.revealed x ∧ x.length = 32 ∧ fn.apply x = digest
  | _, .after n => offer.absolute n
  | _, .older n => offer.relative n
  | _, .thresh k keys =>
    ∃ sub : List (List UInt8), sub.Sublist keys ∧ sub.length = k ∧ ∀ key ∈ sub, offer.signed key

/-- The satisfier of a primitive. -/
def satisfy (env : Env) (m : Material) : {o : Out} → Prim o → Option (List (List UInt8))
  | _, .pk key =>
    match m.signature key with
    | some sig => if sigHit env sig key then some [sig] else none
    | none => none
  | _, .hash fn digest =>
    (m.preimages.find? fun x => x.length == 32 && fn.apply x == digest).map ([·])
  | _, .after n => if env.lockTimeOk n then some [] else none
  | _, .older n => if env.sequenceOk n then some [] else none
  | _, .thresh k keys =>
    let w := threshWitness env m k keys
    if hitCount env w keys = k then some w else none

/-- Stack elements a primitive needs above its starting depth. -/
def peak : {o : Out} → Prim o → Nat
  | _, .hash .. => 2
  | _, _ => 1

/-- Signature checks a primitive performs. -/
def sigChecks : {o : Out} → Prim o → Nat
  | _, .pk _ => 1
  | _, .thresh _ keys => keys.length
  | _, _ => 0

end Prim

end LeanScript
