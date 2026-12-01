# Signature opcodes: Go-order models and their verdict equivalence

The snapshot-independent half of the five signature handlers
(`opcodeCheckSig`, `opcodeCheckSigVerify`, `opcodeCheckSigAdd`,
`opcodeCheckMultiSig`, `opcodeCheckMultiSigVerify`, fork revision `9c971df`).
Each handler is a pure Lean function that follows the Go control flow
statement by statement, over the Lean `ExecState`, with the cryptography and
sighash calls as a record of pure functions (`SigOps`). A theorem then shows
it gives the Lean rule's verdict and, on success, the rule's state. The Perennial
triples that show the Go handlers return the models are in [`Go/`](Go/README.md).

| Module | Content |
| --- | --- |
| `Error.lean` | `SigError`: the Go error values the handlers return. |
| `Env.lean` | `SigEnv` (flags, MINIMALDATA, mode tests, script), `subScript`, `codeSepPos`, `ModeAgrees`. |
| `Stack.lean` | The stack methods over `ExecState`; `Agrees`. |
| `Encoding.lean` | `checkHashTypeEncoding`, `checkPubKeyEncoding`, `checkSignatureEncoding` (Go offsets) and their agreement with BIP66. |
| `Ops.lean` | `SigOps` and its Lean instantiation `SigOps.ofSpend`. |
| `VerifyResult.lean`, `Verifier.lean` | `verifyResult`, `sigVerifier` and its constructors and `Verify`. |
| `Link.lean` | `SigLink`: the call sequences answer the Lean checker; `sigLink_ofSpend`. |
| `CheckSig.lean` | `OP_CHECKSIG(VERIFY)`. |
| `MultiSig.lean`, `ParsedSigInfo.lean` | `OP_CHECKMULTISIG(VERIFY)`. |
| `CheckSigAdd.lean` | `OP_CHECKSIGADD`. |
| `SigRep.lean` | `SigRep`: what the engine extras must expose for the triples, including that resolved previous-output entries are the spent outputs (`view_agree`). |
| `Audit.lean` | Axiom audit. |

Checked claims:

* `checkSig_agrees`, `checkMultiSig_agrees` (each for `verify` false and
  true), `checkSigAdd_agrees`: the model and the rule both fail, or both
  succeed with the same state, for every consensus flag word, under
  `PolicyOff`, `ctx.flags = flagsOf env.flags`, `env.script = ctx.script`,
  `env.ModeAgrees ctx.sigVersion`, `SigLink ops ctx.checker ctx.sigVersion`
  (whose Schnorr clause is asked only of tapscript), and for the
  `PopInt` users `env.dstackMinimal = false`.
* `multiSigLoop_agrees`: the key walk with its parse cache agrees with
  `matchSignatures`.
* `sigLink_ofSpend`: `SigLink` holds for the Lean instantiation and the Lean
  transaction checker of the same spend, under every signature version;
  `sigLink_ofSpend_of_ne_tapscript`: outside tapscript it holds for the
  spend's checker with any annex and tapleaf hash, in particular the
  `signatureChecker none none` the Lean rule runs base and witness v0
  scripts with.
* `checkSignatureEncoding_eq`, `derShape_iff`: the Go DER check on the
  signature without its hash-type byte is BIP66 on the full signature.

Modelled away, as stated assumptions for the triples: the signature cache
and the hash cache are transparent (`Ops.lean`).

At fork commit `9c971df` (the fork on upstream btcd master `2c467023`),
`opcodeCheckSig` tests CONST_SCRIPTCODE before any other check, passes a
signature that does not parse to the NULLFAIL test with a false verdict, and
checks a tapscript key with `checkTapscriptPubKeyEncoding`, for an empty
signature too, as `opcodeCheckSigAdd` does; `opcodeCheckMultiSig` checks the
key's encoding for an empty signature. The models follow that order. With the
policy bits clear each of these checks passes, which the three agreement
theorems use.

Why it matters: these are the orders in which btcd and Core check signature
encodings, remove signatures from the script code, count multisig keys and
check the dummy element (findings 15 to 17). Proving that the different
orders reach the same verdict is what lets the engine refinement, and through
it the fork-choice stack's script validation, rest on the Lean rule.

## MINIMALDATA on: the accept-only comparison

The Go-order models read numbers with `popInt env.dstackMinimal`; the rule
reads with `ScriptNum.read false 4`. With MINIMALDATA on, the model rejects
operands the rule reads, so the model is compared with the rule by
`AgreesStrict x y` (`StackMinimal.lean`): a model success is a rule success
with the same value, and a rule failure is a model failure.

| Module | Content |
| --- | --- |
| `StackMinimal.lean` | `AgreesStrict`. |
| `EncodingMinimal.lean` | The three encoding checks under `PolicyOffMinimal`. |
| `CheckSigAddMinimal.lean` | `OP_CHECKSIGADD`. |
| `MultiSigMinimal.lean` | `OP_CHECKMULTISIG(VERIFY)`. |
| `TapReadyMono.lean` | A tapscript sighash that may be undefined only removes successes. |
| `MinimalAudit.lean` | Axiom audit. |

Checked claims:

* `Agrees.strict`, `AgreesStrict.eq_ok`, `AgreesStrict.eq_error`: `Agrees`
  implies `AgreesStrict`, which gives the rule's success from a model success
  and a model failure from a rule failure.
* `checkSignatureEncoding_of_policyOffMinimal`,
  `checkHashTypeEncoding_of_policyOffMinimal`,
  `checkPubKeyEncoding_of_policyOffMinimal`: the three encoding lemmas hold
  under `PolicyOffMinimal`, which leaves the MINIMALDATA bit free.
* `checkSigAdd_agrees_minimal`: the `OP_CHECKSIGADD` model agrees accept-only
  with the rule under `PolicyOffMinimal`, for either value of the data
  stack's minimal flag.
* `multiSigLoop_agrees_policyMinimal`, `checkMultiSig_agrees_minimal`: the key
  walk agrees with `matchSignatures`, and the `OP_CHECKMULTISIG(VERIFY)` model
  agrees accept-only with the rule, under `PolicyOffMinimal`.

* `verify_restrictTap`, `finishCheckSig_restrictTap`,
  `selectVerifier_tap_nonempty`, `checkSig_restrictTap`,
  `checkSigVerify_restrictTap`, `checkSigAdd_restrictTap`
  (`TapReadyMono.lean`): with a tapscript sighash that is undefined or the
  full one at each hash type and position (`TapRestricts`,
  `SigOps.restrictTap`), a success of the tapscript `checkSig`,
  `checkSigVerify` or `checkSigAdd` model is a success with the same state
  of the model with the full sighash: an undefined sighash makes the
  verifier report an invalid signature, and an invalid non-empty signature
  fails in a tapscript.

Not proved here: an accept-only comparison for `OP_CHECKSIG(VERIFY)`.
