# Signature opcodes: Go-order models and their verdict equivalence

The snapshot-independent half of the five signature handlers
(`opcodeCheckSig`, `opcodeCheckSigVerify`, `opcodeCheckSigAdd`,
`opcodeCheckMultiSig`, `opcodeCheckMultiSigVerify`, fork revision `bfb9708`).
Each handler is a pure Lean function that follows the Go control flow
statement by statement, over the Lean `ExecState`, with the cryptography and
sighash calls as a record of pure functions (`SigOps`). A theorem then shows
it gives the Lean rule's verdict and, on success, the rule's state. A later
Perennial triple only has to show that the Go handler returns the model.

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
| `SigRep.lean` | `SigRep`: what the engine extras must expose for the triples. |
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

Why it matters: these are the orders in which btcd and Core check signature
encodings, remove signatures from the script code, count multisig keys and
check the dummy element (findings 15 to 17). Proving that the different
orders reach the same verdict is what lets the engine refinement, and through
it the fork-choice stack's script validation, rest on the Lean rule.
