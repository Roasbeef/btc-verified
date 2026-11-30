# Signature opcodes: the Go triples

Perennial triples for the fork's signature-opcode code (`opcode.go`,
`sigvalidate.go`, `engine.go`, commit `bfb9708`), against the Go-order models
of `Engine/Sig/`, and their composition with the verdict theorems into
handler refinements.

| Module | Content |
| --- | --- |
| `Basic.lean` | `ScriptErrRel`, `SigErrRel`: Go errors against `SigError` outcomes; slice and word lemmas. |
| `Encoding.lean`, `SigEncoding.lean` | `checkHashTypeEncoding`, `checkPubKeyEncoding`, `isCompressedPubKey`, `checkSignatureEncoding`. |
| `Helpers.lean` | `subScript`, `tallysigOp`, the `[:len-1]` subslice. |
| `ParseBase.lean`, `NewBase.lean` | `parseBaseSigAndPubkey`, `parseBaseSigVerifier`, `newBaseSigVerifier`, `newBaseSegwitSigVerifier`. |
| `Struct.lean` | `proofgen`-style struct instances for `sigVerifier`, `baseSigVerifier`, `taprootSigVerifier`, `sigCheck`, `verifyResult`. |
| `Deps.lean` | `SigDeps`: the other workers' code, as hypotheses. |
| `VerifyBase.lean` | `verifySigCheck` (ECDSA), `checkSignature`, `baseSigVerifier.verifySig`, `baseSigVerifier.Verify`, `sigVerifier.Verify` (kind base). |
| `CheckSigLegacy.lean` | `opcodeCheckSig` in a legacy script returns `Sig.checkSig`. |
| `RefinesCheckSig.lean` | `SigHandlerRefines`; `OP_CHECKSIG`, `OP_CHECKSIGVERIFY` in legacy scripts. |
| `Audit.lean` | Axiom audit. |

Checked claims:

* `wpCheckHashTypeEncoding`, `wpCheckPubKeyEncoding`, `wpCheckSignatureEncoding`:
  each check returns its transcription's outcome (`ScriptErrRel`).
* `wpSubScript`, `wpTallysigOp`.
* `wpParseBaseSigAndPubkey`, `wpNewBaseSigVerifier`, `wpNewBaseSegwitSigVerifier`:
  the constructors return the transcription's outcome (`SigErrRel`,
  `BaseRep`) for any `SigOps` whose parse fields are the contracts'.
* `wpVerifyBase`: `Verify` of a legacy verifier is ECDSA over the legacy
  sighash of the script code with the signature removed, with the removal
  flag (`baseResult`).
* `wpOpcodeCheckSigLegacy`: with no witness program and no taproot context,
  under `PolicyOff`, `opcodeCheckSig` returns nil exactly when the Go-order
  model succeeds, with its stack.
* `refines_opcodeCheckSig_legacy`, `refines_opcodeCheckSigVerify_legacy`:
  `SigHandlerRefines` (the template plus the precondition `CodeSepInScript`)
  on `0xac` and `0xad` under `LegacySigCover` (no taproot context, no witness
  program, `PolicyOff`, the running script is the context's, `scriptIdx ≥ 0`),
  given `SigDeps`, `ScriptCryptoContracts` and a `SigRep` of the extras.

`SigDeps` (all hypotheses, no axioms): the values of `errECDSAParse` (non-nil),
`binary.LittleEndian` and `errSigHashInputIndex` and the package variables'
read-only points-to facts; `removeSignature` (= Lean `removeSignature`);
`calcSignatureHash` (= `Sighash.legacy`); `checkSignature` behaves as
`verifySigCheck` (cache transparency); `errors.As` on a script `Error`
(true) and on `errECDSAParse` (false).

Not yet covered here: the witness v0 and tapscript modes of `OP_CHECKSIG`
(the constructors and `newBaseSegwitSigVerifier` are proved; `verifySegwitV0`,
the taproot parse and `verifyTapscript` are not), `OP_CHECKSIGADD` and
`OP_CHECKMULTISIG(VERIFY)`.

Why it matters: these are the first signature handlers whose Go source is
proved to give the Lean rule's verdict, closing the opcode-handler layer of the
engine refinement for legacy `OP_CHECKSIG(VERIFY)`, on which the fork-choice
stack's script validation rests.
