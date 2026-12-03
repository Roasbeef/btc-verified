import TxscriptGoose
import Perennial.Golang.Theory
import Txscript.Crypto.Spec
import Txscript.Crypto.Hash.Ripemd160Base
import Txscript.Crypto.Bytes
import Txscript.Crypto.Secp.Hyps
import Txscript.Crypto.Secp.SchnorrHyps
import Txscript.Crypto.Secp.TaprootHyps
import Txscript.Crypto.Hash.Fips140

/-!
  # The trusted contracts of the spend path's cryptography

  Decision D10 routes all spend-path cryptography through the fork's package
  `txscript/internal/scriptcrypto` (commit c15308e). Seven of its functions
  call btcec or secp256k1, which have no Lean model, and the snapshot keeps
  their names but not their bodies. A proof can only *assume* what they do:
  each is given here a contract, a Texan triple about the function value
  `#(functions scriptcrypto.F [])` stated against the Lean specification, and
  `ScriptCryptoContracts` bundles all of them so later theorems take one
  parameter. Nothing here is an `axiom`: every contract is a hypothesis.

  Two further contracts concern functions *outside* `scriptcrypto` that the
  present bodies call and that cannot be proved in this environment:

  * `crypto/sha256.Sum256` is Perennial's trusted hash primitive (the SHA-256
    extension's `sha256Hash`, an opaque function). Its Perennial spec
    `crypto.sha256.Sum256.spec` returns `h` with `h.arr = (sha256Hash data).val`;
    the contract `Sum256Contract` additionally identifies that opaque function
    with FIPS 180-4 `Sha256.sha256`. (Perennial's `Proof/crypto/sha256` is
    not built in the shared package directory, so the spec is restated, not
    imported.)
  * `chainhash.TaggedHash`: its body is in the snapshot, but it calls
    `crypto/sha256.New` and the `hash.Hash` methods, which Perennial does not
    translate, and reads the `precomputedTags` map, whose initializer is
    opaque. `ChainhashTaggedHashContract` states its documented result; it
    is a field of the structures here, and `Hash/TaggedHash.lean` proves it
    (`chainhashTaggedHashContract_of`) from the bodies of `TaggedHash` and
    `NewHash`, Go's generic SHA-256 and the tag cache's invariant (package
    state), so `ExecHyps` does not assume it.

  Two contracts stated here are *proved* in `Hash/` and are no longer fields:
  `Sha1SumContract` (`crypto/sha1.Sum`, from Perennial's translation of
  `crypto/sha1`) and `Ripemd160Contract` (`scriptcrypto.Ripemd160`, from the
  snapshot's translation of `x/crypto/ripemd160`). In their place the
  structure holds what those proofs need: `Fips140OnlyOffContract`
  (`crypto/internal/fips140only.Enforced()` returns `false`), the
  RIPEMD-160 tables' initialisation, and the code assumptions of the two
  translations. `ScriptCryptoResidual`, which the top-level theorems take,
  replaces `Fips140OnlyOffContract` by the environment fact
  `GodebugFips140NotOnly` (the `fips140` GODEBUG setting is not `only`) and
  the package state of `crypto/fips140` (`Fips140EnabledInit`), from which
  `fips140OnlyOffContract_of` proves it (`Hash/Fips140.lean`).

  Conventions (as in the other Script triples): Go bytes are `w8`, the Lean
  rule's are `UInt8`, related by `toU8 = map UInt8.ofBitVec` and
  `ofU8 = map UInt8.toBitVec`. Inputs are byte slices owned at an arbitrary
  fraction and returned unchanged (the engine passes slices that alias the
  script and the stack). Array results are Go values, returned by value.
  Error results are `GoInterface`s; where callers branch on the error value
  the contract names it.

  ## Cross-checks and findings

  Each contract's doc-string records three checks: the Go doc comment in
  `scriptcrypto.go`, the Lean definition it is stated against, and the
  library source (btcec v2.5.0, dcrd secp256k1 v4.4.0) where the doc comment
  leaves something open. Preconditions under which the documented Go
  behaviour meets the Lean rule are recorded in the findings register
  (`Verification/Btcd/findings.md`) by number; the contracts follow the Go,
  and `Spec.lean` proves where the two meet.

  Since fork commit `06a0fee` the ECDSA path has two trusted leaves only, the
  key parse and `ECDSAVerifyRS` on range-checked `(r, s)`; the signature
  parser, the range checks and the low-S normalisation are plain Go with
  bodies in the snapshot, proved in `LaxDer.lean`, `ScalarRange.lean`,
  `NormalizeS.lean` and `Ecdsa.lean`. `chainhash.DoubleHashH` has a body
  since the snapshot at that commit and is proved in `Hashes.lean`.

  `ECDSAVerifyRSContract` is no longer a field: `Secp/EcdsaVerifyRS.lean`
  proves it (`ScriptCryptoContracts.ecdsaVerifyRS`) from the field
  `secpEcdsa`, which assumes the secp256k1/v4 and btcec code below it, as
  Goose translates it, and contracts for its field, scalar and group
  operations (`Secp/README.md`). Likewise `SchnorrPubKeyParseContract`,
  `SchnorrSignatureParseContract` and `SchnorrVerifyContract` are no longer
  fields: `Secp/KeyParse.lean` and `Secp/Schnorr.lean` prove them from
  `secpEcdsa`, `secpSchnorr` and `chainhashTaggedHash`. The last two,
  `TaprootOutputKeyContract` and `TaprootOutputKeyFromTweakContract`, are
  proved in `Secp/Taproot.lean` from those and `secpTaproot`, so none of the
  seven `scriptcrypto` leaves is a field any more.

  The byte conversions `toU8` and `ofU8` are in `Bytes.lean`.

  Checked claims:
  * `fips140OnlyOffContract_of`: `Fips140OnlyOffContract` from the code
    assumptions of `crypto/sha1`, the package state of `crypto/fips140` and
    the setting not being `only`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptCrypto

open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Btcd.ScriptCrypto

/-- 32 zero Go bytes: the `[32]byte` zero value the fork returns on failure. -/
abbrev zeroKey : GoArray w8 32 := array.mk 32 (List.replicate 32 (0 : w8))

section contracts
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]

/-! ### Hash primitives the present bodies call -/

/-- `crypto/sha256.Sum256(data)` returns, by value, the 32-byte FIPS 180-4
SHA-256 digest of the bytes of the slice, and gives the slice back.

Cross-check. Perennial (pinned commit): `Sum256` is a trusted primitive whose
step returns `sha256Hash data` (opaque) when the run's filter allows it;
`crypto.sha256.Sum256.spec` has this shape with `is_hash`, and the package's
`isPkgInit` is `True`. This contract is that spec composed with the
identification `sha256Hash = Sha256.sha256` (`BtcLean.Crypto.Sha256`,
validated against the NIST vectors in `Tests`). Under a filtered run (a
no-collision filter), a disallowed step exits angelically, which a WP
already covers. -/
def Sum256Contract : Prop :=
  ∀ (s : GoSlice) (data : List w8) (dq : DFrac),
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions crypto.sha256.Sum256 [])) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (Sha256.sha256 (toU8 data))) : GoArray w8 32); s ↦*{dq} data }}

/-- `crypto/sha1.Sum(data)` returns, by value, the 20-byte FIPS 180-4 SHA-1
digest of the slice's bytes, and gives the slice back.

Not assumed: `Hash/Sha1.lean` proves it (`sha1SumContract_of`,
`ScriptCryptoContracts.sha1Sum`) from Perennial's translation of
`crypto/sha1` (the generic `blockGeneric`, Goose run with `purego`), given
`Fips140OnlyOffContract` and the code assumptions `crypto.sha1.Assumptions`. -/
def Sha1SumContract : Prop :=
  ∀ (s : GoSlice) (data : List w8) (dq : DFrac),
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions crypto.sha1.Sum [])) (Val #s))
    {{ RET #(array.mk 20 (ofU8 (Sha1.sha1 (toU8 data))) : GoArray w8 20); s ↦*{dq} data }}

/-- `crypto/internal/fips140only.Enforced()` returns `false`: the run is not
in FIPS 140-only mode.

Cross-check. Go (`crypto/internal/fips140only`): `Enforced()` is
`fips140.Enforced()`, which is `enabled && !isBypassed()`, and `enabled` is
set at package initialisation to whether the run's `fips140` GODEBUG setting
is `only`. Perennial models the setting as an opaque `godebugFips140` and
proves `Enforced` returns `true` only when it is `only`
(`crypto.internal.fips140only.Enforced.spec`, under `isPkgInit`); its proof
of `crypto/sha1.Sum` takes the premise `GodebugFips140Off` (the setting is
unset or `off`). This contract is those two together: package
initialisation has run and the run is not in `fips140=only` mode (in which
`crypto/sha1.Sum` panics). It is an environment assumption, not a property
of any hash. -/
def Fips140OnlyOffContract : Prop :=
  {{ (True : IProp GF) }}
    (App (Val #(functions crypto.internal.fips140only.Enforced [])) (Val #()))
  {{ RET #false; True }}

/-- `chainhash.TaggedHash(tag, msgs...)` returns a pointer to a fresh
`chainhash.Hash` holding `SHA-256(SHA-256(tag) ‖ SHA-256(tag) ‖ m₁ ‖ … ‖ mₖ)`
(`taggedHashBytes` of the tag and the concatenated messages), and gives every
slice back. The variadic `msgs` arrive as one slice `smsgs` of message slices.

Cross-check. Go (`chainhash/hash.go`): looks the tag up in
`precomputedTags` (a cache of `sha256(tag)` for the BIP340/341 tags, filled
at package init), else computes `sha256.Sum256(tag)`; writes the tag hash
twice and each message into one `sha256.New()` digest; `NewHash` copies the
32-byte sum into a fresh `Hash`. `Hash/TaggedHash.lean` proves this contract
from the body, given that the cache entries are the SHA-256 of their keys and
`NewHash`'s copy (`chainhashTaggedHashContract_of`). -/
def ChainhashTaggedHashContract : Prop :=
  ∀ (stag smsgs : GoSlice) (tag : List w8) (slices : List GoSlice) (msgs : List (List w8))
    (dqTag dqMsgs dqMsg : DFrac),
    slices.length = msgs.length →
    {{ (stag ↦*{dqTag} tag ∗ smsgs ↦*{dqMsgs} slices ∗
        [∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2 : IProp GF) }}
      (App (App (Val #(functions chainhash.v2.TaggedHash [])) (Val #stag)) (Val #smsgs))
    {{ (p : Loc), RET #p;
        p ↦ (array.mk 32 (ofU8 (taggedHashBytes (toU8 tag) (toU8 msgs.flatten))) :
          chainhash.v2.Hash) ∗
        stag ↦*{dqTag} tag ∗ smsgs ↦*{dqMsgs} slices ∗
        [∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2 }}

/-! ### The `scriptcrypto` leaves: `Ripemd160` (proved in `Hash/`) and seven trusted -/

/-- `Ripemd160(data)` returns, by value, the 20-byte RIPEMD-160 digest
`Ripemd160.ripemd160` of the slice's bytes, any length including empty.

Not assumed: `Hash/Ripemd160.lean` proves it (`ripemd160Contract_of`,
`ScriptCryptoContracts.ripemd160`) from Goose's translation of
`golang.org/x/crypto/ripemd160` (v0.57.0, the version `txscript/go.mod`
requires) and of the wrapper's body, given the package tables
(`ripemd160Tables`) and the code assumptions (`ripemd160Code`). -/
def Ripemd160Contract : Prop :=
  ∀ (s : GoSlice) (data : List w8) (dq : DFrac),
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions scriptcrypto.Ripemd160 [])) (Val #s))
    {{ RET #(array.mk 20 (ofU8 (Ripemd160.ripemd160 (toU8 data))) : GoArray w8 20);
        s ↦*{dq} data }}

/-- `ECDSAPubKeyParses(pubKey)` returns whether `parseSec1` accepts the bytes:
33-byte `02`/`03` with `x < p` that lifts, or 65-byte `04`/`06`/`07` with
`x, y < p` on the curve and, for `06`/`07`, the parity matching.

Cross-check. Go doc: exactly those conditions ("x³ + 7 is a square mod p" for
the compressed form); dcrd v4.4.0 `ParsePubKey` checks the same (`x ≥ p`,
`y ≥ p`, not on curve, hybrid parity). Lean `parseSec1`: the same set, with
"is a square" decided by squaring the candidate root `c^((p+1)/4)`; that
coincides with "is a square" because `p ≡ 3 (mod 4)` is prime, which
`BtcLean` does not prove yet (open obligation in `Secp256k1.Field`).
Hybrid keys (`06`/`07`) are accepted by both; rejecting them is the engine's
`ScriptVerifyStrictEncoding` check, outside this function. -/
def ECDSAPubKeyParsesContract : Prop :=
  ∀ (s : GoSlice) (pubKey : List w8) (dq : DFrac),
    {{ (s ↦*{dq} pubKey : IProp GF) }}
      (App (Val #(functions scriptcrypto.ECDSAPubKeyParses [])) (Val #s))
    {{ RET #((parseSec1 (toU8 pubKey)).isSome); s ↦*{dq} pubKey }}

/-- `ECDSAVerifyRS(pubKey, hash, r, s)`, for a 32-byte `hash` and `r`, `s` in
`[1, n - 1]`, returns `ecdsaVerifyRS`: the key parses (`parseSec1`) and
textbook ECDSA (`Ecdsa.verify`, SEC1 §4.1.4) accepts `(int(r), int(s))` on
`e = int(hash) mod n`, with `s` as given.

Cross-check. Go doc: "Preconditions ...: 1 <= int(r) <= n-1 and
1 <= int(s) <= n-1 (ScalarInRange). It returns true exactly when
ECDSAPubKeyParses(pubKey) holds and, with Q the public key point and
e = int(hash) mod n ..., the point X = (e*s^-1 mod n)*G + (r*s^-1 mod n)*Q is
not the point at infinity and X.x mod n == int(r)"; that is `Ecdsa.verify`
on the `parseSec1` point, whose own range test passes under the
preconditions. The body (`btcec.ParsePubKey`, `ModNScalar.SetBytes` with the
overflow and zero checks, dcrd v4.4.0 `Signature.Verify`) computes exactly
that. The only callers are `ECDSAVerify` (`Ecdsa.lean`), which passes
`ScalarInRange` values and `normalizeS` of one, so the preconditions are
discharged there. The 32-byte hash is a precondition (finding 8): for other
lengths dcrd's `SetByteSlice` reads the first `min(len, 32)` bytes; the engine
always passes a 32-byte sighash. Low-S normalisation is not part of this
leaf: `ECDSAVerify` applies it in Go, so no group-law fact about `s ↦ n - s`
is assumed (finding 7). -/
def ECDSAVerifyRSContract : Prop :=
  ∀ (spk shash : GoSlice) (pubKey hash : List w8) (r s : GoArray w8 32) (dq : DFrac),
    hash.length = 32 → r.arr.length = 32 → s.arr.length = 32 →
    1 ≤ natOfBytes (toU8 r.arr) → natOfBytes (toU8 r.arr) < groupOrder →
    1 ≤ natOfBytes (toU8 s.arr) → natOfBytes (toU8 s.arr) < groupOrder →
    {{ (spk ↦*{dq} pubKey ∗ shash ↦*{dq} hash : IProp GF) }}
      (App (App (App (App (Val #(functions scriptcrypto.ECDSAVerifyRS [])) (Val #spk))
        (Val #shash)) (Val #r)) (Val #s))
    {{ RET #(ecdsaVerifyRS (toU8 pubKey) (toU8 hash) (natOfBytes (toU8 r.arr))
          (natOfBytes (toU8 s.arr)));
        spk ↦*{dq} pubKey ∗ shash ↦*{dq} hash }}

/-- `SchnorrPubKeyParse(pubKey)` returns an error that is nil exactly when
`parseXOnly` accepts the bytes (32 bytes, `x < p`, lifts).

Cross-check. Go doc: nil exactly when `len = 32`, `x < p` and `x³ + 7` is a
square; "the engine propagates this error value unchanged"; a nil slice gives
an error distinct from a non-nil empty slice. Lean: `parseXOnly` (= `liftX`
after the length check); "is a square" vs the candidate-root test as in
`ECDSAPubKeyParsesContract`. The rejecting error is left unconstrained beyond
non-nil on purpose: btcec v2.5.0 builds the nil-slice and wrong-length errors
with `fmt.Errorf`, a fresh pointer on every call, so the value is not a
function of the input (two calls on the same bytes return unequal errors).
The engine only tests the result against nil. -/
def SchnorrPubKeyParseContract : Prop :=
  ∀ (s : GoSlice) (pubKey : List w8) (dq : DFrac),
    {{ (s ↦*{dq} pubKey : IProp GF) }}
      (App (Val #(functions scriptcrypto.SchnorrPubKeyParse [])) (Val #s))
    {{ (err : GoInterface), RET #err; s ↦*{dq} pubKey ∗
        ⌜err = interface.nil ↔ (parseXOnly (toU8 pubKey)).isSome⌝ }}

/-- `SchnorrSignatureParse(sig)` returns an error that is nil exactly when
`schnorrSigParses` holds (64 bytes, `r < p`, `s < n`).

Cross-check. Go doc: nil exactly when `len = 64`, `int(sig[0:32]) < p`,
`int(sig[32:64]) < n`; else the first failure's error (length, `r ≥ p`, then
`errSchnorrSTooBig`). The fork makes the BIP340 range check on `s` itself,
through `ScalarBelowOrder` (fork commit `ef77b52`). The fork's tests
(`TestSchnorr`, `TestSchnorrRejectsHighS`) check `s = n - 1` passes and
`s ≥ n` fails. Lean: the same three checks inside `Schnorr.verify` (BIP340
steps 2–3), packaged as `schnorrSigParses` (`schnorrSigParses_of_verify`).
The engine only tests the error against nil, so the error's kind is not part
of the contract. -/
def SchnorrSignatureParseContract : Prop :=
  ∀ (s : GoSlice) (sig : List w8) (dq : DFrac),
    {{ (s ↦*{dq} sig : IProp GF) }}
      (App (Val #(functions scriptcrypto.SchnorrSignatureParse [])) (Val #s))
    {{ (err : GoInterface), RET #err; s ↦*{dq} sig ∗
        ⌜err = interface.nil ↔ schnorrSigParses (toU8 sig) = true⌝ }}

/-- `SchnorrVerify(pubKey, sig, hash)` returns `len(hash) = 32 ∧
Schnorr.verify pubKey hash sig`.

Cross-check. Go doc: true exactly when the key parses, the signature parses,
`len(hash) == 32`, and `R = s⋅G - e⋅P` is finite with even `y` and
`x(R) = r`, with BIP340's challenge; btcec v2.5.0 `schnorrVerify` fails
first on a non-32-byte message. Lean: `Schnorr.verify` transcribes BIP340
(2022 revision), which allows any message length (finding 8: Lean accepts
other lengths, Go rejects; the engine always passes a 32-byte sighash). The
contract states the Go, so the length test appears explicitly. -/
def SchnorrVerifyContract : Prop :=
  ∀ (spk ssig shash : GoSlice) (pubKey sig hash : List w8) (dq : DFrac),
    {{ (spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash : IProp GF) }}
      (App (App (App (Val #(functions scriptcrypto.SchnorrVerify [])) (Val #spk)) (Val #ssig))
        (Val #shash))
    {{ RET #(hash.length == 32 && Schnorr.verify (toU8 pubKey) (toU8 hash) (toU8 sig));
        spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash }}

/-- The pure part of the taproot output-key contracts: with the internal key
lifting to `P` and the tweak `t`, Go returns zeros with `tweakError` when
`t ≥ n`; otherwise, with `Q = P + t⋅G`, zeros with `infinityError` when `Q` is
the point at infinity, and else `outputKeyOfPoint Q` and nil. -/
def TweakOutcome (P : Point) (t : Nat) (tweakError infinityError : GoInterface)
    (key : GoArray w8 32) (odd : Bool) (err : GoInterface) : Prop :=
  if t < groupOrder then
    if Point.add P (Point.smul t Point.generator) = Point.infinity then
      key = zeroKey ∧ odd = false ∧ err = infinityError
    else
      key = array.mk 32 (ofU8 (outputKeyOfPoint (Point.add P (Point.smul t Point.generator))).1) ∧
      odd = (outputKeyOfPoint (Point.add P (Point.smul t Point.generator))).2 ∧
      err = interface.nil
  else key = zeroKey ∧ odd = false ∧ err = tweakError

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- With the internal key lifting to `P` and nonzero package errors, the
tweak outcome has the nil error exactly when `Taproot.tweakPubKey` succeeds,
and then the returned key and parity are its result. -/
theorem tweakOutcome_iff_tweakPubKey {internalKey merkleRoot : List UInt8} {P : Point}
    (hP : parseXOnly internalKey = some P) {tweakError infinityError : GoInterface}
    (hte : tweakError ≠ interface.nil) (hie : infinityError ≠ interface.nil)
    {key : GoArray w8 32} {odd : Bool} {err : GoInterface}
    (h : TweakOutcome P (natOfBytes (Script.Taproot.tapTweak internalKey merkleRoot))
      tweakError infinityError key odd err) :
    err = interface.nil ↔
      Script.Taproot.tweakPubKey internalKey merkleRoot = some (odd, toU8 key.arr) := by
  rw [tweakPubKey_eq_some_iff]
  unfold TweakOutcome at h
  split_ifs at h with ht hQ
  · obtain ⟨-, -, rfl⟩ := h
    simp only [hie, false_iff, not_exists, not_and]
    intro P' hP'; rw [hP] at hP'; cases hP'; intro _ hQ'; exact absurd hQ hQ'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [true_iff]
    exact ⟨P, hP, ht, hQ, by rw [toU8_ofU8]⟩
  · obtain ⟨-, -, rfl⟩ := h
    simp only [hte, false_iff, not_exists, not_and]
    intro P' hP'; rw [hP] at hP'; cases hP'; intro ht'; exact absurd ht' ht

/-- `TaprootOutputKey(internalKey, merkleRoot)`, for a merkle root shorter
than `2 ^ 63 - 32` bytes, returns `(outputKey, yIsOdd, err)`: zeros and a
non-nil error if `parseXOnly` rejects the key; otherwise, with
`t = int(tapTweak key root)`, zeros and `ErrTapTweakOutOfRange` if `t ≥ n`,
zeros and `ErrTapTweakInfinity` if `P + t⋅G` is the point at infinity, else
the fork's serialisation of `P + t⋅G` and nil. The two errors are the values
of the package variables, read from their addresses, so the engine's
`err == scriptcrypto.…` comparisons see the same values.

Cross-check. Go doc (commit c15308e): exactly this ("if Q is the point at
infinity it returns ErrTapTweakInfinity (BIP 341: fail)"). The parse error is
btcec's (a `fmt.Errorf` pointer or a `secp256k1.Error` value), never one of
the two `errors.New` pointers; the contract states only that it is not nil,
which is all its one caller (`wpVerifyTaprootLeafCommitmentFields`, on a key
that lifts) needs, so the proof needs no fact about where `fmt.Errorf`
allocates (finding 32). The length bound is finding 31: `TapTweakHash` allocates
`len(internalKey) + len(merkleRoot)` bytes, and the 64-bit sum must not
overflow; the engine passes a 32-byte root. The fork's tests
`TestTaprootTweakRange` and the infinity test of `fa77fb7` (constructed key
`d`, tweak `n - d`) check the two failures. Lean rule: `Taproot.tweakPubKey`,
which agrees on every input: it returns `some` exactly in the nil-error case,
with the same key and parity (`tweakPubKey_eq_some_iff`; finding 6).

Not assumed: `Secp/Taproot.lean` proves it (`taprootOutputKeyContract_of`,
`ScriptCryptoContracts.taprootOutputKey`). -/
def TaprootOutputKeyContract : Prop :=
  ∀ (sik smr : GoSlice) (internalKey merkleRoot : List w8) (dq : DFrac)
    (tweakError infinityError : GoInterface),
    merkleRoot.length + 32 < 2 ^ 63 →
    {{ (sik ↦*{dq} internalKey ∗ smr ↦*{dq} merkleRoot ∗
        globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦□ tweakError ∗
        globalAddr scriptcrypto.ErrTapTweakInfinity ↦□ infinityError : IProp GF) }}
      (App (App (Val #(functions scriptcrypto.TaprootOutputKey [])) (Val #sik)) (Val #smr))
    {{ (key : GoArray w8 32) (odd : Bool) (err : GoInterface),
        RET (PairV (PairV #key #odd) #err);
        sik ↦*{dq} internalKey ∗ smr ↦*{dq} merkleRoot ∗
        ⌜match parseXOnly (toU8 internalKey) with
          | none => key = zeroKey ∧ odd = false ∧ err ≠ interface.nil
          | some P =>
            TweakOutcome P (natOfBytes (Script.Taproot.tapTweak (toU8 internalKey)
              (toU8 merkleRoot))) tweakError infinityError key odd err⌝ }}

/-- `taprootOutputKeyFromTweak(internalKey, tapTweakHash)` returns
`(outputKey, yIsOdd, err)`: zeros and `ErrTapTweakOutOfRange` if
`ScalarBelowOrder(tapTweakHash)` fails; else zeros and a non-nil error if
`parseXOnly` rejects the key; else zeros and `ErrTapTweakInfinity` if
`P + int(tapTweakHash)⋅G` is the point at infinity; else the fork's
serialisation of that point and nil.

Cross-check. Go doc: "the range check on the tweak (ErrTapTweakOutOfRange if
int(tapTweakHash) >= n) and the point-at-infinity check on Q = P + t*G
(ErrTapTweakInfinity) are made here"; the body checks the tweak first, then
re-parses the key and returns its error, then tests the Jacobian result for
infinity. The computation is btcec's
`ScalarBaseMultNonConst`/`AddNonConst`/`ToAffine`, then x-only serialisation
and the compressed prefix's parity; `TestTaprootTweakRange` compares it with
`P + t⋅G` computed directly. Lean: as for `TaprootOutputKey` with the tweak
given.

Not assumed: `Secp/Taproot.lean` proves it
(`taprootOutputKeyFromTweakContract_of`,
`ScriptCryptoContracts.taprootOutputKeyFromTweak`). -/
def TaprootOutputKeyFromTweakContract : Prop :=
  ∀ (sik : GoSlice) (internalKey : List w8) (tweak : GoArray w8 32) (dq : DFrac)
    (tweakError infinityError : GoInterface),
    tweak.arr.length = 32 →
    {{ (sik ↦*{dq} internalKey ∗
        globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦□ tweakError ∗
        globalAddr scriptcrypto.ErrTapTweakInfinity ↦□ infinityError : IProp GF) }}
      (App (App (Val #(functions scriptcrypto.taprootOutputKeyFromTweak [])) (Val #sik))
        (Val #tweak))
    {{ (key : GoArray w8 32) (odd : Bool) (err : GoInterface),
        RET (PairV (PairV #key #odd) #err);
        sik ↦*{dq} internalKey ∗
        ⌜match parseXOnly (toU8 internalKey) with
          | none =>
            key = zeroKey ∧ odd = false ∧
              (if natOfBytes (toU8 tweak.arr) < groupOrder then err ≠ interface.nil
              else err = tweakError)
          | some P =>
            TweakOutcome P (natOfBytes (toU8 tweak.arr)) tweakError infinityError key odd err⌝ }}

end contracts

/-- **The trusted set.** Every assumption the spend path makes about
cryptography, in one structure: the two hash functions outside `scriptcrypto`
that the present bodies call and are not proved (SHA-256 and the tagged hash),
what the seven `scriptcrypto` functions that call btcec or secp256k1 are
proved from (`secpEcdsa` for `ECDSAVerifyRS` and `ECDSAPubKeyParses`,
`secpSchnorr` with it for the three Schnorr functions, `secpTaproot` with
both for the two taproot output-key functions), and what the proofs
of `crypto/sha1.Sum` and `scriptcrypto.Ripemd160` (`Hash/`) need: the FIPS
140-only mode off, the RIPEMD-160 tables initialised, and the code assumptions
of the two translations. A theorem that depends on cryptography takes
`C : ScriptCryptoContracts GF`; `C.sha1Sum`, `C.ripemd160`,
`C.ecdsaVerifyRS`, `C.ecdsaPubKeyParses`, `C.schnorrPubKeyParse`,
`C.schnorrSignatureParse`, `C.schnorrVerify`, `C.taprootOutputKey` and
`C.taprootOutputKeyFromTweak` are theorems. -/
structure ScriptCryptoContracts [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics] : Prop where
  /-- `crypto/sha256.Sum256` is SHA-256. -/
  sum256 : Sum256Contract GF
  /-- The run is not in FIPS 140-only mode: `crypto/internal/fips140only.Enforced()`
  returns `false` (`crypto/sha1.Sum` is proved from it, `Hash/Sha1.lean`). -/
  fips140OnlyOff : Fips140OnlyOffContract GF
  /-- Goose's translation of `crypto/sha1` is the code that runs: the
  `FuncUnfold`/`MethodUnfold` and type assumptions of Perennial's
  `crypto.sha1.Assumptions`, as every proved body's `FuncUnfold`. -/
  sha1Code : crypto.sha1.Assumptions
  /-- `chainhash.TaggedHash` is the BIP340 tagged hash. -/
  chainhashTaggedHash : ChainhashTaggedHashContract GF
  /-- The package variables `_n`, `_r`, `n_`, `r_` of `x/crypto/ripemd160` hold their
  initialisers' values (package initialisation; `Ripemd160` is proved from it). -/
  ripemd160Tables : ⊢ TxscriptHash.RipeGo.ripemdTables (GF := GF)
  /-- Goose's translations of `x/crypto/ripemd160` and of `scriptcrypto.Ripemd160` are the
  code that runs (`FuncUnfold`, `MethodUnfold` and type facts). -/
  ripemd160Code : TxscriptHash.RipeGo.Ripemd160Code
  /-- What `scriptcrypto.ECDSAVerifyRS` (key parse and textbook ECDSA on range-checked
  `(r, s)`, `ECDSAVerifyRSContract`) is proved from (`Secp/EcdsaVerifyRS.lean`,
  `ScriptCryptoContracts.ecdsaVerifyRS`): the translated secp256k1/v4 and btcec code,
  the field, scalar and group contracts, the key parser, package state, and
  `CurveFacts`. -/
  secpEcdsa : TxscriptSecp.SecpEcdsaHyps GF
  /-- What `scriptcrypto.SchnorrPubKeyParse`, `SchnorrSignatureParse` and `SchnorrVerify` are
  proved from beside `secpEcdsa` and the tagged hash (`Secp/Schnorr.lean`): btcec's schnorr
  code, the further field, scalar and `fmt` contracts, and package state. -/
  secpSchnorr : TxscriptSecp.SecpSchnorrHyps GF
  /-- What `scriptcrypto.TaprootOutputKey` and `taprootOutputKeyFromTweak` are proved from
  beside `secpEcdsa`, `secpSchnorr` and the tagged hash (`Secp/Taproot.lean`): the
  translated bodies, btcec's and secp256k1/v4's `NewPublicKey` among them, and the
  `TagTapTweak` package state. -/
  secpTaproot : TxscriptSecp.SecpTaprootHyps GF

/-- **The trusted set without the RIPEMD-160 tables.** The fields of
`ScriptCryptoContracts` but `ripemd160Tables`: the tables' initialisation is
proved from the translated package initialiser
(`TxscriptInit.wpSpendPathInit`) and comes with the other package variables
(`TxscriptInit.SpendPathGlobals.ripemd`), so `ExecHyps` takes this structure
and builds the full one (`ScriptCryptoResidual.contracts`). -/
structure ScriptCryptoResidual [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics] : Prop where
  /-- `crypto/sha256.Sum256` is SHA-256. -/
  sum256 : Sum256Contract GF
  /-- The process environment: the run's `fips140` GODEBUG setting is not
  `only` (`TxscriptHash.GodebugFips140NotOnly`). -/
  godebugFips140NotOnly : TxscriptHash.GodebugFips140NotOnly
  /-- `crypto/fips140`'s package variable `enabled` holds what its initialiser
  leaves in it (`TxscriptHash.wpFips140EnabledInit`). -/
  fips140Enabled : ⊢ TxscriptHash.Fips140EnabledInit (GF := GF)
  /-- Goose's translation of `crypto/sha1` is the code that runs. -/
  sha1Code : crypto.sha1.Assumptions
  /-- `chainhash.TaggedHash` is the BIP340 tagged hash. -/
  chainhashTaggedHash : ChainhashTaggedHashContract GF
  /-- Goose's translations of `x/crypto/ripemd160` and of `scriptcrypto.Ripemd160` are the
  code that runs. -/
  ripemd160Code : TxscriptHash.RipeGo.Ripemd160Code
  /-- What `scriptcrypto.ECDSAVerifyRS` is proved from (as `ScriptCryptoContracts.secpEcdsa`). -/
  secpEcdsa : TxscriptSecp.SecpEcdsaHyps GF
  /-- What `scriptcrypto.SchnorrPubKeyParse`, `SchnorrSignatureParse` and `SchnorrVerify` are
  proved from beside `secpEcdsa` and the tagged hash (`Secp/Schnorr.lean`): btcec's schnorr
  code, the further field, scalar and `fmt` contracts, and package state. -/
  secpSchnorr : TxscriptSecp.SecpSchnorrHyps GF
  /-- What the two taproot output-key functions are proved from (as
  `ScriptCryptoContracts.secpTaproot`). -/
  secpTaproot : TxscriptSecp.SecpTaprootHyps GF

/-- With Goose's translation of `crypto/sha1` (whose `Assumptions` include
those of `crypto/internal/fips140only` and `crypto/fips140`), `crypto/fips140`'s
package variable `enabled` initialised and the `fips140` setting not `only`,
`crypto/internal/fips140only.Enforced()` returns `false`
(`Fips140OnlyOffContract`). -/
theorem fips140OnlyOffContract_of [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
    (hA : crypto.sha1.Assumptions) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (hinit : ⊢ TxscriptHash.Fips140EnabledInit (GF := GF)) :
    Fips140OnlyOffContract GF := by
  have := hA.import_fips140only_Assumption
  unfold Fips140OnlyOffContract
  iintro %Φ _ HΦ
  ihave #Hi := hinit
  wp_apply (TxscriptHash.wpFips140OnlyEnforced_false hoff) $$ [Hi]
  · iexact Hi
  iapply HΦ
  itrivial

/-- The full `ScriptCryptoContracts` from the residual and the RIPEMD-160
tables. -/
theorem ScriptCryptoResidual.contracts [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
    (R : ScriptCryptoResidual GF) (hT : ⊢ TxscriptHash.RipeGo.ripemdTables (GF := GF)) :
    ScriptCryptoContracts GF where
  sum256 := R.sum256
  fips140OnlyOff := fips140OnlyOffContract_of R.sha1Code R.godebugFips140NotOnly R.fips140Enabled
  sha1Code := R.sha1Code
  chainhashTaggedHash := R.chainhashTaggedHash
  ripemd160Tables := hT
  ripemd160Code := R.ripemd160Code
  secpEcdsa := R.secpEcdsa
  secpSchnorr := R.secpSchnorr
  secpTaproot := R.secpTaproot

end TxscriptCrypto
end Perennial
