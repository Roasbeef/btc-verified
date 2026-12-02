import Tests.ScriptPolicy

/-!
  # Error codes no Core data file names

  Bitcoin Core v28.0 has 52 script error codes (`script_error.h`, every
  enumerator but `SCRIPT_ERR_OK` and `SCRIPT_ERR_ERROR_COUNT`). The
  `script_tests.json` rows expect 37 of them by name; `tx_invalid.json` and
  `script_assets_test.json` carry no error names at all (a transaction vector
  lists flags, an asset entry has only a `failure` side). Fifteen codes are
  therefore compared against no Core data. Three are the `SCHNORR_SIG*` codes,
  which the hand-written spends in `Tests/ScriptSpend.lean` check. The other
  twelve each get at least one
  deterministic row here: fixed inputs, the
  flags, and the error name Core's `VerifyScript` returns, read from
  `interpreter.cpp` at v28.0 (the line is in each row). The expected names come
  from that source, not from the Lean rule, so a row that disagrees with the
  rule is a finding.

  Each row is a whole spend through `verifyScriptWith` (the Lean counterpart of
  `VerifyScript`): the scriptPubKey, an empty scriptSig and the witness. A row may
  carry a control: the same inputs with one flag removed, which must give a
  stated result, so a row cannot pass merely because the inputs are malformed.
  Tapscript rows spend a real pay-to-Taproot output whose key commits to the
  leaf (`Taproot.tweakPubKey`), so the control block and the leaf hash are real.
  No row checks a signature: each stops before a signature is verified.

  Checked claims:

  * the table has exactly 18 rows, and the codes they expect are exactly the
    twelve below, with the stated number of rows each;
  * every row's inputs build (none is silently dropped);
  * every row returns its expected Core name, and every control returns its
    expected result.
-/

namespace Tests.ScriptErrorCodes

open BtcLean BtcLean.Script Tests.ScriptInterpreter Tests.ScriptSpend Tests.ScriptPolicy

set_option linter.hashCommand false

/-- One deterministic row. -/
structure ErrorCodeRow where
  /-- Core's name for the expected error (`script_tests.cpp`'s table, or the
  `script_error.h` name without its prefix). -/
  code : String
  /-- The verification flags, by Core's name. -/
  flags : List String
  /-- A flag whose removal turns the row into its control, if the row has one. -/
  dropFlag : Option String
  /-- The result `verifyScriptWith` must give with `dropFlag` removed. -/
  without : String
  /-- The scriptPubKey; the scriptSig is empty. -/
  scriptPubKey : List UInt8
  /-- The witness stack, bottom element first. -/
  witness : List (List UInt8)
  /-- The line of `interpreter.cpp` (v28.0) that returns the error. -/
  cite : String

/-- The result of the row's spend under the flags, with `dropFlag` removed if
`control` is set; `BAD FLAG NAME` if a flag name is unknown. -/
def ErrorCodeRow.run (r : ErrorCodeRow) (control : Bool) : String :=
  let names := if control then r.flags.filter (some · != r.dropFlag) else r.flags
  match VerifyFlags.ofNames names with
  | none => "BAD FLAG NAME"
  | some v =>
    resultName (verifyScriptWith v.policy v.consensus testContext [] r.scriptPubKey r.witness)

/-- A row that runs `src` as the scriptPubKey. -/
def legacyRow (code : String) (flags : List String) (dropFlag : Option String) (without : String)
    (src cite : String) : Option ErrorCodeRow :=
  (assemble src).map fun spk => ⟨code, flags, dropFlag, without, spk, [], cite⟩

/-- The tapscript consensus flags. -/
def tapFlags : List String := ["P2SH", "WITNESS", "TAPROOT"]

/-- A pay-to-Taproot row whose single leaf has the given version and script
(Core notation), spent through the script path with `args` (hex, bottom first)
below the script and the control block. -/
def tapRow (code : String) (flags : List String) (dropFlag : Option String) (without : String)
    (leafVersion : UInt8) (src : String) (args : List String) (cite : String) :
    Option ErrorCodeRow := do
  let script ← assemble src
  let (odd, key) ← Taproot.tweakPubKey internalKey (Taproot.tapLeafHash leafVersion script)
  let control := (leafVersion ||| if odd then 1 else 0) :: internalKey
  pure ⟨code, flags, dropFlag, without, 0x51 :: 0x20 :: key,
    args.map Tests.ScriptSpend.hex ++ [script, control], cite⟩

/-- A version 1 program spent with a control block of the given length. -/
def controlSizeRow (size : Nat) : ErrorCodeRow :=
  ⟨"TAPROOT_WRONG_CONTROL_SIZE", tapFlags, some "TAPROOT", "OK",
    0x51 :: 0x20 :: List.replicate 32 0x11, [[0x51], List.replicate size 0xc0],
    "interpreter.cpp:1927"⟩

/-- A tapscript signature check on the unknown key type `compressedKey` with
the non-empty signature `1`, repeated `n` times; the signature is never verified. -/
def sigopScript (n : Nat) : String :=
  s!"1 {compressedKey}" ++ String.join (List.replicate n " 2DUP CHECKSIG DROP")

/-- A 32-byte key shape, the one tapscript verifies signatures against. -/
def xOnlyKey : String := "0x20 0x" ++ String.ofList (List.replicate 64 '1')

/-- The rows, in the order of the README table. -/
def rows : List (Option ErrorCodeRow) :=
  [ -- Failed verify operations (consensus, any flags).
    legacyRow "NUMEQUALVERIFY" ["P2SH"] none "" "2 3 NUMEQUALVERIFY 1" "interpreter.cpp:996",
    legacyRow "CHECKSIGVERIFY" ["P2SH"] none "" s!"0 {compressedKey} CHECKSIGVERIFY 1"
      "interpreter.cpp:1078",
    legacyRow "CHECKMULTISIGVERIFY" ["P2SH"] none ""
      s!"0 0 1 {compressedKey} 1 CHECKMULTISIGVERIFY 1" "interpreter.cpp:1211",
    tapRow "CHECKSIGVERIFY" tapFlags none "" 0xc0 s!"0 {xOnlyKey} CHECKSIGVERIFY 1" []
      "interpreter.cpp:1078",
    -- CONST_SCRIPTCODE (policy, legacy scripts only).
    legacyRow "OP_CODESEPARATOR" ["P2SH", "CONST_SCRIPTCODE"] (some "CONST_SCRIPTCODE") "OK"
      "1 0 IF CODESEPARATOR ENDIF" "interpreter.cpp:475",
    legacyRow "SIG_FINDANDDELETE" ["P2SH", "CONST_SCRIPTCODE"] (some "CONST_SCRIPTCODE")
      "EVAL_FALSE" "0x01 0x07 0x01 0x07 DROP 1 CHECKSIG" "interpreter.cpp:331",
    legacyRow "SIG_FINDANDDELETE" ["P2SH", "CONST_SCRIPTCODE"] (some "CONST_SCRIPTCODE")
      "EVAL_FALSE" "0 0x01 0x07 1 0x01 0x07 1 CHECKMULTISIG" "interpreter.cpp:1147",
    -- Tapscript consensus rules (flags WITNESS and TAPROOT).
    tapRow "TAPSCRIPT_MINIMALIF" tapFlags none "" 0xc0 "2 IF 1 ENDIF" [] "interpreter.cpp:617",
    tapRow "TAPSCRIPT_MINIMALIF" tapFlags none "" 0xc0 "NOTIF 1 ENDIF" ["00"]
      "interpreter.cpp:617",
    tapRow "TAPSCRIPT_CHECKMULTISIG" tapFlags none "" 0xc0 "CHECKMULTISIG"
      [] "interpreter.cpp:1107",
    tapRow "TAPSCRIPT_CHECKMULTISIG" tapFlags none "" 0xc0 "CHECKMULTISIGVERIFY"
      [] "interpreter.cpp:1107",
    tapRow "TAPSCRIPT_VALIDATION_WEIGHT" tapFlags none "" 0xc0 (sigopScript 6) []
      "interpreter.cpp:363",
    some (controlSizeRow 32), some (controlSizeRow 34), some (controlSizeRow 4161),
    -- Tapscript policy flags.
    tapRow "DISCOURAGE_OP_SUCCESS" ("DISCOURAGE_OP_SUCCESS" :: tapFlags)
      (some "DISCOURAGE_OP_SUCCESS") "OK" 0xc0 "0x50" [] "interpreter.cpp:1804",
    tapRow "DISCOURAGE_UPGRADABLE_PUBKEYTYPE" ("DISCOURAGE_UPGRADABLE_PUBKEYTYPE" :: tapFlags)
      (some "DISCOURAGE_UPGRADABLE_PUBKEYTYPE") "OK" 0xc0 s!"1 {compressedKey} CHECKSIG" []
      "interpreter.cpp:379",
    tapRow "DISCOURAGE_UPGRADABLE_TAPROOT_VERSION"
      ("DISCOURAGE_UPGRADABLE_TAPROOT_VERSION" :: tapFlags)
      (some "DISCOURAGE_UPGRADABLE_TAPROOT_VERSION") "OK" 0xc2 "1" [] "interpreter.cpp:1942" ]

/-- The rows that built. -/
def builtRows : List ErrorCodeRow := rows.filterMap id

/-- The twelve codes, with the number of rows each must have. -/
def expectedCodes : List (String × Nat) :=
  [("NUMEQUALVERIFY", 1), ("CHECKSIGVERIFY", 2), ("CHECKMULTISIGVERIFY", 1),
    ("OP_CODESEPARATOR", 1), ("SIG_FINDANDDELETE", 2), ("TAPSCRIPT_MINIMALIF", 2),
    ("TAPSCRIPT_CHECKMULTISIG", 2), ("TAPSCRIPT_VALIDATION_WEIGHT", 1),
    ("TAPROOT_WRONG_CONTROL_SIZE", 3), ("DISCOURAGE_OP_SUCCESS", 1),
    ("DISCOURAGE_UPGRADABLE_PUBKEYTYPE", 1), ("DISCOURAGE_UPGRADABLE_TAPROOT_VERSION", 1)]

-- Every row builds, and there are exactly 18 of them.
#guard rows.length = 18
#guard builtRows.length = 18
-- The codes are exactly the twelve, with the stated row counts.
#guard expectedCodes.length = 12
#guard expectedCodes.all fun (code, n) => (builtRows.filter (·.code == code)).length = n
#guard (expectedCodes.map (·.2)).sum = builtRows.length
-- Every row returns its expected Core name.
#guard builtRows.all fun r => r.run false == r.code
-- Every control returns its stated result; 9 rows have one.
#guard (builtRows.filter (·.dropFlag.isSome)).length = 9
#guard builtRows.all fun r => r.dropFlag.isNone || r.run true == r.without

end Tests.ScriptErrorCodes
