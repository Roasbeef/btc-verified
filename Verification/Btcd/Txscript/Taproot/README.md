# Taproot commitment verification: the Go triples

Perennial triples for the fork's `taproot_verify.go` (commit `b2f0ec5`), the
script-path commitment check of BIP341, and for the key-path verifier's
`Verify` in `sigvalidate.go`. Each is stated against the Lean rule of
`BtcLean/Script/Taproot/` (`tapLeafHash`, `tapBranchHash`,
`merkleRootOfPath`, `ControlBlock.parse`, `tweakPubKey`, `verifyScriptPath`)
and `Script.Sighash.taproot`. What the code reaches and the snapshot leaves
undetermined is bundled as `TaprootVerifyContracts`; nothing here is an
axiom.

| Module | Content |
| --- | --- |
| `Contracts.lean` | `TaprootVerifyContracts`: `bytes.Compare`, the three control-block constants, the byte encoding of `TapscriptLeafVersion`, the shape of the two tweak errors; the tag bytes. |
| `Order.lean` | Go's byte-string order against the rule's `bytesLe`. |
| `Struct.lean` | Struct points-to instances for `controlBlockFields`. |
| `LeafHash.lean` | `tapLeafHash`. |
| `BranchHash.lean` | `tapBranchHash`. |
| `RootHash.lean` | `tapscriptRootHash`, the loop over the inclusion proof. |
| `ControlBlock.lean` | `parseControlBlockFields`. |
| `Commitment.lean` | `verifyTaprootLeafCommitmentFields`, and the agreement of parse-then-verify with `verifyScriptPath`. |
| `KeySpend.lean` | `taprootSigVerifier.Verify`, the key-path signature check. |
| `ContractsProved.lean` | The control-block constants and the leaf-version encoding, proved from the snapshot; `TaprootVerifyContracts.ofSnapshot`. |
| `StdBytesCompare.lean`, `StdAudit.lean` | `bytes.Compare` proved from the standard library's body; axiom audit. |
| `Audit.lean` | Axiom audit. |

Checked claims:

* `wpTapLeafHash`: `tapLeafHash(v, s)` returns the Lean `tapLeafHash` of the
  leaf version's byte and the script, given the initialized `TagTapLeaf`.
* `wpTapBranchHash`: `tapBranchHash(l, r)` returns the Lean `tapBranchHash`
  of the two children, given the initialized `TagTapBranch` and lengths
  summing below `2 ^ 63`. `compareResult_pos_iff` and `bytesLe_toU8_iff`
  show `bytes.Compare(l, r) > 0` is the negation of `bytesLe`.
* `wpTapscriptRootHash`: `tapscriptRootHash` returns a fresh slice holding
  `merkleRootOfPath` of the leaf hash along `proofNodes` of the proof, the
  32-byte nodes `p[32i : 32i+32]` for `i < len(p) / 32`.
* `wpParseControlBlockFields`: `parseControlBlockFields` returns the nil
  error exactly when `parseFieldsSpec` succeeds (the Lean
  `ControlBlock.parse` followed by the check that the internal key lifts),
  and then a struct related by `CbRel` to the Lean control block, its key and
  proof slices lent out of the input. `validLength_iff_go`,
  `srem_sub_eq_zero_iff`, `parse_toU8_cons` and `parse_path_eq_proofNodes`
  relate the Go length tests and fields to the Lean parse.
* `wpVerifyTaprootLeafCommitmentFields`: for a control block as the parse
  returns it, with persistent key slice,
  `verifyTaprootLeafCommitmentFields` returns the nil error exactly when the
  Lean `tweakPubKey` of the internal key towards `ControlBlock.merkleRoot` is
  the program with the control block's parity.
  `tweakPubKey_eq_none_of_outcome` shows the tweak contract's errors are the
  rule's failures.
* `goScriptPath_iff`: `verifyScriptPath` holds exactly when
  `parseFieldsSpec` accepts the control block and the condition of
  `wpVerifyTaprootLeafCommitmentFields` holds.
* `controlBlockBaseSize_eq`, `controlBlockNodeSize_eq`,
  `controlBlockMaxSize_eq`, `val_tapscriptLeafVersion`: the translated
  constants are `33`, `32` and `4129`, and a leaf version is its byte;
  `TaprootVerifyContracts.ofSnapshot` fills those fields of the structure.
* `wpTaprootSigVerifierVerify`: the key-path verifier's `Verify()` returns
  `keySpendResult`, BIP340 verification over `Sighash.taproot` with the
  annex and no extension, or invalid where that sighash is undefined. It
  assumes what `wpVerifyTapscript` assumes (`sigHashesV1`, a non-negative
  index, one spent output per input, `prevOuts` holding the signed input's
  spent output).
  `wpTaprootSigVerifierVerify_any` drops the last two: with a cache that may
  be `nil` and entries that need not be resolved, it returns
  `keySpendResult` where `TapReady` holds and the invalid result where it
  fails (the fork's sighash returns `ErrMissingPrevOut` there, fork commit
  `713a2a4`).

`TaprootVerifyContracts` (`Contracts.lean`, hypotheses, no axioms) states:
`bytes.Compare` returns Perennial's `compareResult` (proved in
`StdBytesCompare.lean`, below); the constants
`ControlBlockBaseSize`, `ControlBlockNodeSize` and `ControlBlockMaxSize` are
`33`, `32` and `4129`; a `TapscriptLeafVersion` value is a byte; and the two
`scriptcrypto` tweak errors are two different pointers of one type. The
snapshot translates the constants and the type from `taproot.go` (fork commit
`9c0c0db`), so `ContractsProved.lean` proves those fields
(`controlBlockBaseSize_eq`, `controlBlockNodeSize_eq`,
`controlBlockMaxSize_eq`, `val_tapscriptLeafVersion`) and
`TaprootVerifyContracts.ofSnapshot` builds the structure from `bytes.Compare`
and the tweak-error shape alone. The theorems use the contracts of
`ScriptCryptoContracts` (`TaggedHash`, `SchnorrPubKeyParse`,
`TaprootOutputKey`, `SchnorrVerify`), `SighashContracts` (the `bytes.Buffer`
methods, `WriteVarBytesBuf`), `BytesEqualContract` and, for the key path,
`SigDeps` and `TapSigDeps`.

The `verifyTaprootKeySpend` wrapper (the witness's annex extraction and the
call of `newTaprootSigVerifier` before `Verify`) is proved in
[`../Engine/Setup/`](../Engine/Setup/README.md) (`wpVerifyTaprootKeySpend`),
and the engine's use of these functions in witness program verification is
`wpVerifyWitnessProgram` there.

Not proved here: the exported `VerifyTaprootKeySpend`, and the contracts the
triples assume (`ScriptCryptoContracts`, `SighashContracts`, `SigDeps`,
`TapSigDeps`).

## Standard-library fact: `bytes.Compare`

`BytesCompareContract` (`Contracts.lean`) states Go's `bytes.Compare`: it
returns `compareResult` of the two slices' bytes and gives both back. The body
is Perennial's translation of `bytes`: it compares `string(a)` and `string(b)`
with `<` and `==`. Given the function's `FuncUnfold` instance (a field of
Perennial's `bytes.Assumptions`), `StdBytesCompare.lean` proves the contract,
following Perennial's `bytes.Compare.wp_proof`
(`Perennial/Proof/bytes/Compare.lean`, not built here). The body reads no
package state.

Checked claims:

* `bytesCompareContract_proved`: `BytesCompareContract` holds.
* `TaprootVerifyContracts.ofSnapshotStd`: the structure, with `bytes.Compare`,
  the constants and the leaf-version encoding proved, from the shape of the
  two tweak errors.

Not proved here: the values of the two tweak errors and their shape (two
different pointers of one type), a fact of package initialisation. They are
the only Taproot fields `ExecHyps` takes (`tweakError`, `infinityError`,
`tweakErrorShape`); `ExecHyps.taproot` builds the structure with
`ofSnapshotStd`.

Why it matters: every version 1 witness spend is checked either by the key
path or by the script path. These triples show that the fork's script-path
check accepts a revealed script and control block exactly when the Lean
`verifyScriptPath` does, and that the key-path verifier returns the Lean
BIP340 verdict over the Lean sighash, so the witness-program proof can
replace both Go checks by the rule's definitions.
