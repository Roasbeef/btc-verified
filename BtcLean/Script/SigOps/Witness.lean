import BtcLean.Script.SigOps.PayToScriptHash

/-!
  # Signature operations of witness programs

  BIP141 counts the signature operations of a witness spend at weight 1
  rather than `WITNESS_SCALE_FACTOR`, from the spent output's witness program
  and the input's witness. Bitcoin Core v28.0, `src/script/interpreter.cpp`:

  * `WitnessSigOps` (`:2079-2093`): version 0 with a 20-byte program
    (P2WPKH) counts 1; version 0 with a 32-byte program (P2WSH) and a
    non-empty witness counts the accurate count of the last witness element,
    the witness script; everything else counts 0, including taproot
    (version 1) and every future version.
  * `CountWitnessSigOps` (`:2095-2125`): 0 unless the WITNESS flag is set; a
    scriptPubKey that is a witness program counts `WitnessSigOps`; a P2SH
    scriptPubKey with a push-only scriptSig whose last push is a witness
    program counts `WitnessSigOps` of that program (nested P2SH-P2WPKH and
    P2SH-P2WSH); anything else counts 0. Core asserts that WITNESS implies
    P2SH; the function here is total and reads only the WITNESS flag, as
    Core's code does.

  Nothing here checks that the witness script hashes to the program or that
  the spend is valid: the count is taken before, and independently of,
  script execution.

  Checked claims:
  * `countWitnessSigOps_of_witness_false`: with WITNESS off the count is 0.
  * `countWitnessSigOps_payToWitnessKeyHash`: a P2WPKH scriptPubKey counts 1.
  * `countWitnessSigOps_payToWitnessScriptHash`: a P2WSH scriptPubKey counts
    the accurate count of the last witness element.
  * `countWitnessSigOps_of_version_ne_zero`: a witness program of any
    version other than 0, taproot included, counts 0.
  * `countWitnessSigOps_taproot`: in particular a taproot scriptPubKey
    (`OP_1 <32 bytes>`) counts 0, whatever its witness.
  * `countWitnessSigOps_nested`: a P2SH scriptPubKey whose push-only
    scriptSig ends with a push of a witness program counts that program.
-/

namespace BtcLean.Script

/-- `WitnessSigOps` (`interpreter.cpp:2079-2093`) for a witness version,
program and witness (bottom element first). -/
def witnessSigOps (version : Nat) (program : List UInt8) (witness : List (List UInt8)) : Nat :=
  if version = 0 then
    if program.length = 20 then 1
    else if program.length = 32 then
      match witness.getLast? with
      | some witnessScript => sigOpCount true witnessScript
      | none => 0
    else 0
  else 0

/-- `CountWitnessSigOps` (`interpreter.cpp:2095-2125`) for one input: its
scriptSig, the spent scriptPubKey and its witness (bottom element first). -/
def countWitnessSigOps (flags : Flags) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) : Nat :=
  if !flags.witness then 0 else
  match witnessProgram? scriptPubKey with
  | some (version, program) => witnessSigOps version program witness
  | none =>
    if isPayToScriptHash scriptPubKey then
      match pushOnlyLastData scriptSig [] with
      | some redeemScript =>
        match witnessProgram? redeemScript with
        | some (version, program) => witnessSigOps version program witness
        | none => 0
      | none => 0
    else 0

/-- With the WITNESS flag off nothing is counted. -/
theorem countWitnessSigOps_of_witness_false {flags : Flags} (h : flags.witness = false)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) :
    countWitnessSigOps flags scriptSig scriptPubKey witness = 0 := by
  simp [countWitnessSigOps, h]

/-- A witness program of a version other than 0 counts 0. -/
theorem witnessSigOps_of_version_ne_zero {version : Nat} (h : version ≠ 0)
    (program : List UInt8) (witness : List (List UInt8)) :
    witnessSigOps version program witness = 0 := by
  simp [witnessSigOps, h]

/-- A scriptPubKey that is a witness program of a version other than 0
counts 0, whatever the scriptSig and witness. -/
theorem countWitnessSigOps_of_version_ne_zero {flags : Flags} {scriptPubKey program : List UInt8}
    {version : Nat} (hprog : witnessProgram? scriptPubKey = some (version, program))
    (h : version ≠ 0) (scriptSig : List UInt8) (witness : List (List UInt8)) :
    countWitnessSigOps flags scriptSig scriptPubKey witness = 0 := by
  simp [countWitnessSigOps, hprog, witnessSigOps_of_version_ne_zero h]

/-- The P2WPKH scriptPubKey `OP_0 <20 bytes>` counts 1 under WITNESS. -/
theorem countWitnessSigOps_payToWitnessKeyHash {flags : Flags} (hw : flags.witness = true)
    {hash : List UInt8} (hlen : hash.length = 20) (scriptSig : List UInt8)
    (witness : List (List UInt8)) :
    countWitnessSigOps flags scriptSig (0x00 :: 0x14 :: hash) witness = 1 := by
  simp [countWitnessSigOps, hw, witnessProgram?, witnessSigOps, hlen]

/-- The P2WSH scriptPubKey `OP_0 <32 bytes>` counts, under WITNESS, the
accurate count of the last witness element. -/
theorem countWitnessSigOps_payToWitnessScriptHash {flags : Flags} (hw : flags.witness = true)
    {hash : List UInt8} (hlen : hash.length = 32) (scriptSig : List UInt8)
    (inputs : List (List UInt8)) (witnessScript : List UInt8) :
    countWitnessSigOps flags scriptSig (0x00 :: 0x20 :: hash) (inputs ++ [witnessScript]) =
      sigOpCount true witnessScript := by
  simp [countWitnessSigOps, hw, witnessProgram?, witnessSigOps, hlen]

/-- The taproot scriptPubKey `OP_1 <32 bytes>` counts 0, whatever the
scriptSig and witness. -/
theorem countWitnessSigOps_taproot (flags : Flags) {outputKey : List UInt8}
    (hlen : outputKey.length = 32) (scriptSig : List UInt8) (witness : List (List UInt8)) :
    countWitnessSigOps flags scriptSig (0x51 :: 0x20 :: outputKey) witness = 0 :=
  countWitnessSigOps_of_version_ne_zero (version := 1) (program := outputKey)
    (by simp [witnessProgram?, hlen]) (by decide) scriptSig witness

/-- A P2SH scriptPubKey, a push-only scriptSig whose last push is a witness
program, counts `witnessSigOps` of that program under WITNESS. -/
theorem countWitnessSigOps_nested {flags : Flags} (hw : flags.witness = true)
    {scriptSig scriptPubKey redeemScript program : List UInt8} {version : Nat}
    (hp2sh : isPayToScriptHash scriptPubKey = true)
    (last : pushOnlyLastData scriptSig [] = some redeemScript)
    (hprog : witnessProgram? redeemScript = some (version, program))
    (witness : List (List UInt8)) :
    countWitnessSigOps flags scriptSig scriptPubKey witness =
      witnessSigOps version program witness := by
  have notProgram : witnessProgram? scriptPubKey = none := by
    unfold isPayToScriptHash at hp2sh
    unfold witnessProgram?
    split
    · rename_i op size rest
      simp only [List.getElem?_cons_zero, Option.some.injEq, Bool.and_eq_true,
        beq_iff_eq] at hp2sh
      obtain ⟨⟨⟨_, rfl⟩, _⟩, _⟩ := hp2sh
      simp
    · rfl
  simp [countWitnessSigOps, hw, notProgram, hp2sh, last, hprog]

end BtcLean.Script
