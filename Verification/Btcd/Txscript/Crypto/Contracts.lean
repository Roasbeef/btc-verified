import TxscriptGoose
import Perennial.Golang.Theory
import Txscript.Crypto.Spec

/-!
  # The trusted contracts of the spend path's cryptography

  Decision D10 routes all spend-path cryptography through the fork's package
  `txscript/internal/scriptcrypto` (commit f437783). Ten of its functions call
  btcec, secp256k1 or ripemd160, which have no Lean model, and the snapshot
  keeps their names but not their bodies. A proof can only *assume* what they
  do: each is given here a contract, a Texan triple about the function value
  `#(functions scriptcrypto.F [])` stated against the Lean specification, and
  `ScriptCryptoContracts` bundles all of them so later theorems take one
  parameter. Nothing here is an `axiom`: every contract is a hypothesis.

  Four further contracts concern functions *outside* `scriptcrypto` that the
  present bodies call and that cannot be proved in this environment:

  * `crypto/sha256.Sum256` is Perennial's trusted hash primitive (the SHA-256
    extension's `sha256Hash`, an opaque function). Its Perennial spec
    `crypto.sha256.Sum256.spec` returns `h` with `h.arr = (sha256Hash data).val`;
    the contract `Sum256Contract` additionally identifies that opaque function
    with FIPS 180-4 `Sha256.sha256`. (Perennial's `Proof/crypto/sha256` is
    not built in the shared package directory, so the spec is restated, not
    imported.)
  * `crypto/sha1.Sum` is *proved* in Perennial (`crypto.sha1.Sum.spec`,
    against Perennial's own FIPS 180-4 `crypto.sha1.sha1`, when the run's
    `fips140` GODEBUG setting is off). `Sha1SumContract` states it against
    `BtcVerified.Sha1.sha1`; deriving it needs that setting and the equality of
    the two pure Lean SHA-1 definitions, which is pure math, not yet done.
  * `chainhash.DoubleHashH`: its Go body is two `sha256.Sum256` calls, but the
    snapshot omits it (`generate_txscript.py`'s `CHAINHASH_DECLS` lists the
    chainhash declarations kept and does not list it), so `Hash256` calls a
    function with no body here. Adding it to the snapshot would let
    `DoubleHashHContract` be proved from `Sum256Contract`.
  * `chainhash.TaggedHash`: its body is in the snapshot, but it calls
    `crypto/sha256.New` and the `hash.Hash` methods, which Perennial does not
    translate, and reads the `precomputedTags` map, whose initializer is
    opaque. `ChainhashTaggedHashContract` assumes its documented result.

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
  leaves something open. Disagreements between the documented Go behaviour
  and the Lean rule are *findings*, numbered F1–F7 in `README.md`; the
  contracts follow the Go, and `Spec.lean` proves where the two meet.

  No proof obligations live here beyond the conversion lemmas.

  Checked claims:
  * `toU8_ofU8`, `ofU8_toU8`: the two byte conversions are inverse.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptCrypto

open _root_.BtcVerified _root_.BtcVerified.Secp256k1 _root_.BtcVerified.Btcd.ScriptCrypto

/-- Go bytes as the Lean rule's bytes. -/
abbrev toU8 (bytes : List w8) : List UInt8 := bytes.map UInt8.ofBitVec

/-- Lean-rule bytes as Go bytes. -/
abbrev ofU8 (bytes : List UInt8) : List w8 := bytes.map UInt8.toBitVec

/-- Converting Lean bytes to Go bytes and back returns them. -/
@[simp] theorem toU8_ofU8 (bytes : List UInt8) : toU8 (ofU8 bytes) = bytes := by
  simp [toU8, ofU8, List.map_map, Function.comp_def]

/-- Converting Go bytes to Lean bytes and back returns them. -/
@[simp] theorem ofU8_toU8 (bytes : List w8) : ofU8 (toU8 bytes) = bytes := by
  simp [toU8, ofU8, List.map_map, Function.comp_def]

/-- The conversion of a concatenation is the concatenation of the conversions. -/
theorem toU8_append (a b : List w8) : toU8 (a ++ b) = toU8 a ++ toU8 b := List.map_append

/-- The conversion keeps the length. -/
@[simp] theorem length_toU8 (bytes : List w8) : (toU8 bytes).length = bytes.length := by
  simp [toU8]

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
identification `sha256Hash = Sha256.sha256` (`BtcVerified.Crypto.Sha256`,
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

Cross-check. Perennial proves `crypto.sha1.Sum.spec`: the same triple with
Perennial's `crypto.sha1.sha1`, under `isPkgInit` and the hypothesis that
the run's `fips140` GODEBUG setting is unset or `off` (in mode `only`,
`Sum` panics). This contract assumes that setting and that
`crypto.sha1.sha1 data = ofU8 (Sha1.sha1 (toU8 data))`, an equation between
two pure Lean definitions of FIPS 180-4 SHA-1 (provable, not yet proved).
So SHA-1 is a Perennial-proved function, not a trusted primitive. -/
def Sha1SumContract : Prop :=
  ∀ (s : GoSlice) (data : List w8) (dq : DFrac),
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions crypto.sha1.Sum [])) (Val #s))
    {{ RET #(array.mk 20 (ofU8 (Sha1.sha1 (toU8 data))) : GoArray w8 20); s ↦*{dq} data }}

/-- `chainhash.DoubleHashH(b)` returns, as a `chainhash.Hash` value,
`SHA-256(SHA-256(b))` (`Sha256.sha256d`), and gives the slice back.

Cross-check. Go (`chainhash/hashfuncs.go`): `first := sha256.Sum256(b);
return Hash(sha256.Sum256(first[:]))`, which is `sha256d`. The snapshot has
no body for it (not among `CHAINHASH_DECLS`), so it is assumed rather than
proved from `Sum256Contract`; that is a gap in the snapshot, not in Go. -/
def DoubleHashHContract : Prop :=
  ∀ (s : GoSlice) (data : List w8) (dq : DFrac),
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions chainhash.v2.DoubleHashH [])) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (Sha256.sha256d (toU8 data))) : chainhash.v2.Hash);
        s ↦*{dq} data }}

/-- `chainhash.TaggedHash(tag, msgs...)` returns a pointer to a fresh
`chainhash.Hash` holding `SHA-256(SHA-256(tag) ‖ SHA-256(tag) ‖ m₁ ‖ … ‖ mₖ)`
(`taggedHashBytes` of the tag and the concatenated messages), and gives every
slice back. The variadic `msgs` arrive as one slice `smsgs` of message slices.

Cross-check. Go (`chainhash/hash.go`): looks the tag up in
`precomputedTags` (a cache of `sha256(tag)` for the BIP340/341 tags, filled
at package init), else computes `sha256.Sum256(tag)`; writes the tag hash
twice and each message into one `sha256.New()` digest; `NewHash` copies the
32-byte sum into a fresh `Hash`. Assumed: the cache entries are the SHA-256 of
their keys, and `sha256.New`/`Write`/`Sum` compute SHA-256 (Perennial does
not translate them). -/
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

/-! ### The ten trusted `scriptcrypto` leaves -/

/-- `Ripemd160(data)` returns, by value, the 20-byte RIPEMD-160 digest
`Ripemd160.ripemd160` of the slice's bytes, any length including empty.

Cross-check. Go doc: "RIPEMD-160(data). Any length, including empty"; body
`ripemd160.New`, `Write`, `Sum(out[:0])`, return `out`. Lean:
`BtcVerified.Ripemd160.ripemd160` (Dobbertin–Bosselaers–Preneel, validated
against the published vectors in `Tests`). Agree. -/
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
`BtcVerified` does not prove yet (open obligation in `Secp256k1.Field`).
Hybrid keys (`06`/`07`) are accepted by both; rejecting them is the engine's
`ScriptVerifyStrictEncoding` check, outside this function. -/
def ECDSAPubKeyParsesContract : Prop :=
  ∀ (s : GoSlice) (pubKey : List w8) (dq : DFrac),
    {{ (s ↦*{dq} pubKey : IProp GF) }}
      (App (Val #(functions scriptcrypto.ECDSAPubKeyParses [])) (Val #s))
    {{ RET #((parseSec1 (toU8 pubKey)).isSome); s ↦*{dq} pubKey }}

/-- `ECDSASignatureParsesBER(sig)` returns whether btcd's lax parser accepts
the signature (sighash byte removed): `parseSignature false`.

Cross-check. Go doc: conditions 1–8, transcribed one for one as
`parseSignature false` (including the `uint8` wrap of `sl + 2`); btcec v2.5.0
`parseSig(sig, false)` performs exactly these checks. Lean rule: Core's lax
parser `Der.parseLax`, which this is **not** (findings F1, F2): Core accepts
long-form lengths and trailing bytes and maps out-of-range values to `(0, 0)`.
Where both accept the same strict encoding, `parseSignature_of_isStrict`
relates them. -/
def ECDSASignatureParsesBERContract : Prop :=
  ∀ (s : GoSlice) (sig : List w8) (dq : DFrac),
    {{ (s ↦*{dq} sig : IProp GF) }}
      (App (Val #(functions scriptcrypto.ECDSASignatureParsesBER [])) (Val #s))
    {{ RET #((parseSignature false (toU8 sig)).isSome); s ↦*{dq} sig }}

/-- `ECDSASignatureParsesDER(sig)` returns whether btcd's strict parser
accepts the signature (sighash byte removed): `parseSignature true`.

Cross-check. Go doc: the BER conditions plus `len(sig) ≤ 72` and canonical
integer encodings, trailing bytes after `sig[1] + 2` still ignored;
`parseSignature true` adds exactly `L ≤ 72` and `Der.minimalInteger` of both
integers. Lean rule: `Der.isStrict` (BIP66). They differ: btcd's DER parser
accepts trailing bytes (finding F3, `parseSignature_der_trailing`), and
rejects `r` or `s` outside `[1, n - 1]`, which BIP66 accepts (then
verification fails). On every `isStrict` input with nonzero lax values they
agree (`parseSignature_of_isStrict`). -/
def ECDSASignatureParsesDERContract : Prop :=
  ∀ (s : GoSlice) (sig : List w8) (dq : DFrac),
    {{ (s ↦*{dq} sig : IProp GF) }}
      (App (Val #(functions scriptcrypto.ECDSASignatureParsesDER [])) (Val #s))
    {{ RET #((parseSignature true (toU8 sig)).isSome); s ↦*{dq} sig }}

/-- `ecdsaVerify(pubKey, sig, hash, der)`, for a 32-byte `hash`, returns
`ecdsaVerify der`: the key parses (`parseSec1`), the signature parses
(`parseSignature der`), and `Ecdsa.verify` accepts `(r, s)` on
`e = int(hash) mod n`, both high and low `s`.

Cross-check. Go doc (`ECDSAVerifyBER`): "true exactly when
ECDSAPubKeyParses(pubKey) and ECDSASignatureParsesBER(sig) hold and ...
X = (e·s⁻¹)G + (r·s⁻¹)Q is not the point at infinity and X.x mod n == r. Both
low and high S values are accepted"; that is `Ecdsa.verify` (SEC1 §4.1.4).
dcrd v4.4.0 `Signature.Verify` is that algorithm. Lean rule:
`Ecdsa.verifyEncoded` normalises `s` to low-S first; the verdicts agree given
the group-law fact `VerifyNegSInvariant` (finding F4,
`ecdsaVerify_eq_verifyEncoded_of_isStrict`). The 32-byte precondition is
deliberate: for other lengths dcrd's `SetByteSlice` reads the first
`min(len, 32)` bytes, while the Lean rule rejects (finding F6); the engine
always passes a 32-byte sighash. -/
def EcdsaVerifyContract : Prop :=
  ∀ (spk ssig shash : GoSlice) (pubKey sig hash : List w8) (dq : DFrac) (der : Bool),
    hash.length = 32 →
    {{ (spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash : IProp GF) }}
      (App (App (App (App (Val #(functions scriptcrypto.ecdsaVerify [])) (Val #spk)) (Val #ssig))
        (Val #shash)) (Val #der))
    {{ RET #(ecdsaVerify der (toU8 pubKey) (toU8 sig) (toU8 hash));
        spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash }}

/-- `SchnorrPubKeyParse(pubKey)` returns nil exactly when `parseXOnly`
accepts the bytes (32 bytes, `x < p`, lifts), and otherwise the non-nil
error `pubKeyError s pubKey`, a function of the slice value and its bytes.

Cross-check. Go doc: nil exactly when `len = 32`, `x < p` and `x³ + 7` is a
square; "the engine propagates this error value unchanged"; a nil slice gives
an error distinct from a non-nil empty slice (btcec's "nil pubkey byte
string"), which is why the error may depend on the slice, not only its
bytes. Lean: `parseXOnly` (= `liftX` after the length check); "is a square"
vs the candidate-root test as in `ECDSAPubKeyParsesContract`. The engine
only tests the result against nil. -/
def SchnorrPubKeyParseContract (pubKeyError : GoSlice → List w8 → GoInterface) : Prop :=
  ∀ (s : GoSlice) (pubKey : List w8) (dq : DFrac),
    {{ (s ↦*{dq} pubKey : IProp GF) }}
      (App (Val #(functions scriptcrypto.SchnorrPubKeyParse [])) (Val #s))
    {{ RET #(if (parseXOnly (toU8 pubKey)).isSome then interface.nil
        else pubKeyError s pubKey); s ↦*{dq} pubKey }}

/-- `SchnorrSignatureParse(sig)` returns nil exactly when `schnorrSigParses`
holds (64 bytes, `r < p`, `s < n`), and otherwise the non-nil error
`sigError s sig`.

Cross-check. Go doc: nil exactly when `len = 64`, `int(sig[0:32]) < p`,
`int(sig[32:64]) < n`; else the first failure's error (length, `r ≥ p`, then
`errSchnorrSTooBig`). btcec v2.5.0 `ParseSignature` checks length and
`r ≥ p` only; the fork adds the `s` check through `ScalarBelowOrder`. Lean:
the same three checks inside `Schnorr.verify` (BIP340 steps 2–3), packaged
as `schnorrSigParses` (`schnorrSigParses_of_verify`). The engine only tests
the error against nil, so the error's kind is not part of the contract. -/
def SchnorrSignatureParseContract (sigError : GoSlice → List w8 → GoInterface) : Prop :=
  ∀ (s : GoSlice) (sig : List w8) (dq : DFrac),
    {{ (s ↦*{dq} sig : IProp GF) }}
      (App (Val #(functions scriptcrypto.SchnorrSignatureParse [])) (Val #s))
    {{ RET #(if schnorrSigParses (toU8 sig) then interface.nil else sigError s sig);
        s ↦*{dq} sig }}

/-- `SchnorrVerify(pubKey, sig, hash)` returns `len(hash) = 32 ∧
Schnorr.verify pubKey hash sig`.

Cross-check. Go doc: true exactly when the key parses, the signature parses,
`len(hash) == 32`, and `R = s⋅G - e⋅P` is finite with even `y` and
`x(R) = r`, with BIP340's challenge; btcec v2.5.0 `schnorrVerify` fails
first on a non-32-byte message. Lean: `Schnorr.verify` transcribes BIP340
(2022 revision), which allows any message length (finding F7: Lean accepts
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
lifting to `P` and the tweak `t`, Go returns `outputKeyOfPoint (P + t⋅G)` and
nil when `t < n`, and zeros with `tweakError` otherwise. -/
def TweakOutcome (P : Point) (t : Nat) (tweakError : GoInterface) (key : GoArray w8 32)
    (odd : Bool) (err : GoInterface) : Prop :=
  if t < groupOrder then
    key = array.mk 32 (ofU8 (outputKeyOfPoint (Point.add P (Point.smul t Point.generator))).1) ∧
    odd = (outputKeyOfPoint (Point.add P (Point.smul t Point.generator))).2 ∧
    err = interface.nil
  else key = zeroKey ∧ odd = false ∧ err = tweakError

/-- `TaprootOutputKey(internalKey, merkleRoot)` returns
`(outputKey, yIsOdd, err)`: with the key's parse error and zeros if
`parseXOnly` rejects the key; otherwise, with `t = int(tapTweak key root)`,
`ErrTapTweakOutOfRange` and zeros if `t ≥ n`, else the fork's serialisation
of `P + t⋅G` and nil. `ErrTapTweakOutOfRange` is the value of the package
variable, read from its address, so the engine's `err ==
scriptcrypto.ErrTapTweakOutOfRange` sees the same value.

Cross-check. Go doc: exactly this, including "If Q is the point at infinity
the result is x = 32 zero bytes with yIsOdd = false". Lean rule:
`Taproot.tweakPubKey`, which agrees except that it fails at infinity, where
Go returns `(zeros, false, nil)` (finding F5, `tweakPubKey_eq_some_iff`,
`outputKeyOfPoint_infinity`); the engine then compares the zeros with the
witness program instead of failing. The parse-error case returns the same
error value as `SchnorrPubKeyParse` on the same slice. -/
def TaprootOutputKeyContract (pubKeyError : GoSlice → List w8 → GoInterface) : Prop :=
  ∀ (sik smr : GoSlice) (internalKey merkleRoot : List w8) (dq : DFrac)
    (tweakError : GoInterface),
    {{ (sik ↦*{dq} internalKey ∗ smr ↦*{dq} merkleRoot ∗
        globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦□ tweakError : IProp GF) }}
      (App (App (Val #(functions scriptcrypto.TaprootOutputKey [])) (Val #sik)) (Val #smr))
    {{ (key : GoArray w8 32) (odd : Bool) (err : GoInterface),
        RET (PairV (PairV #key #odd) #err);
        sik ↦*{dq} internalKey ∗ smr ↦*{dq} merkleRoot ∗
        ⌜match parseXOnly (toU8 internalKey) with
          | none => key = zeroKey ∧ odd = false ∧ err = pubKeyError sik internalKey
          | some P =>
            TweakOutcome P (natOfBytes (Script.Taproot.tapTweak (toU8 internalKey)
              (toU8 merkleRoot))) tweakError key odd err⌝ }}

/-- `taprootOutputKeyFromTweak(internalKey, tapTweakHash)` returns
`(outputKey, yIsOdd, err)`: `ErrTapTweakOutOfRange` and zeros if
`ScalarBelowOrder(tapTweakHash)` fails; else the key's parse error and zeros
if `parseXOnly` rejects it; else the fork's serialisation of
`P + int(tapTweakHash)⋅G` and nil.

Cross-check. Go doc: "the range check on the tweak is made here ...
internalKey must satisfy SchnorrPubKeyParse"; the body checks the tweak
first, then re-parses the key and returns its error. The computation is
btcec's `ScalarBaseMultNonConst`/`AddNonConst`/`ToAffine`, then x-only
serialisation and the compressed prefix's parity. Lean: as for
`TaprootOutputKey` with the tweak given. -/
def TaprootOutputKeyFromTweakContract (pubKeyError : GoSlice → List w8 → GoInterface) : Prop :=
  ∀ (sik : GoSlice) (internalKey : List w8) (tweak : GoArray w8 32) (dq : DFrac)
    (tweakError : GoInterface),
    tweak.arr.length = 32 →
    {{ (sik ↦*{dq} internalKey ∗ globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦□ tweakError :
        IProp GF) }}
      (App (App (Val #(functions scriptcrypto.taprootOutputKeyFromTweak [])) (Val #sik)) (Val #tweak))
    {{ (key : GoArray w8 32) (odd : Bool) (err : GoInterface),
        RET (PairV (PairV #key #odd) #err);
        sik ↦*{dq} internalKey ∗
        ⌜match parseXOnly (toU8 internalKey) with
          | none =>
            key = zeroKey ∧ odd = false ∧
              err = (if natOfBytes (toU8 tweak.arr) < groupOrder then
                pubKeyError sik internalKey else tweakError)
          | some P => TweakOutcome P (natOfBytes (toU8 tweak.arr)) tweakError key odd err⌝ }}

end contracts

/-- **The trusted set.** Every assumption the spend path makes about
cryptography, in one structure: the hash primitives the present `scriptcrypto`
bodies call, the ten `scriptcrypto` functions whose bodies are absent, and the
error values the Schnorr parsers return (non-nil, otherwise unconstrained).
A theorem that depends on cryptography takes `C : ScriptCryptoContracts GF`. -/
structure ScriptCryptoContracts [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics] where
  /-- The error `SchnorrPubKeyParse` (and `TaprootOutputKey`) returns for a
  rejected key, as a function of the slice value and its bytes. -/
  pubKeyError : GoSlice → List w8 → GoInterface
  /-- A rejected key's error is not nil. -/
  pubKeyError_ne_nil : ∀ s k, pubKeyError s k ≠ interface.nil
  /-- The error `SchnorrSignatureParse` returns for a rejected signature. -/
  sigError : GoSlice → List w8 → GoInterface
  /-- A rejected signature's error is not nil. -/
  sigError_ne_nil : ∀ s k, sigError s k ≠ interface.nil
  /-- `crypto/sha256.Sum256` is SHA-256. -/
  sum256 : Sum256Contract GF
  /-- `crypto/sha1.Sum` is SHA-1. -/
  sha1Sum : Sha1SumContract GF
  /-- `chainhash.DoubleHashH` is double SHA-256 (body missing from the snapshot). -/
  doubleHashH : DoubleHashHContract GF
  /-- `chainhash.TaggedHash` is the BIP340 tagged hash. -/
  chainhashTaggedHash : ChainhashTaggedHashContract GF
  /-- `scriptcrypto.Ripemd160` is RIPEMD-160. -/
  ripemd160 : Ripemd160Contract GF
  /-- `scriptcrypto.ECDSAPubKeyParses` is `parseSec1` success. -/
  ecdsaPubKeyParses : ECDSAPubKeyParsesContract GF
  /-- `scriptcrypto.ECDSASignatureParsesBER` is btcd's lax parse success. -/
  ecdsaSignatureParsesBER : ECDSASignatureParsesBERContract GF
  /-- `scriptcrypto.ECDSASignatureParsesDER` is btcd's strict parse success. -/
  ecdsaSignatureParsesDER : ECDSASignatureParsesDERContract GF
  /-- `scriptcrypto.ecdsaVerify` is key parse, signature parse, textbook ECDSA. -/
  ecdsaVerify : EcdsaVerifyContract GF
  /-- `scriptcrypto.SchnorrPubKeyParse` is `parseXOnly` success. -/
  schnorrPubKeyParse : SchnorrPubKeyParseContract GF pubKeyError
  /-- `scriptcrypto.SchnorrSignatureParse` is `schnorrSigParses`. -/
  schnorrSignatureParse : SchnorrSignatureParseContract GF sigError
  /-- `scriptcrypto.SchnorrVerify` is BIP340 verification of a 32-byte hash. -/
  schnorrVerify : SchnorrVerifyContract GF
  /-- `scriptcrypto.TaprootOutputKey` is the BIP341 tweak (zeros at infinity). -/
  taprootOutputKey : TaprootOutputKeyContract GF pubKeyError
  /-- `scriptcrypto.taprootOutputKeyFromTweak` is the tweak with a given hash. -/
  taprootOutputKeyFromTweak : TaprootOutputKeyFromTweakContract GF pubKeyError

end TxscriptCrypto
end Perennial
