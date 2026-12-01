import LeanScript.Abs.SimpAttr
import BtcLean.Script.Ext

/-!
  # Opcode bytes, as rewriting facts

  The abstract interpreter (`AStep.lean`) is evaluated on concrete leaf
  scripts by rewriting. These facts give, for every byte a supported token
  can carry, the opcode it means and whether layertree's opcode table
  (`ExtOpcodes.layertree`) makes it active; they are tagged `arun_simps`.
  Each is checked by computation.
-/

namespace LeanScript.Bytes

open BtcLean.Script BtcLean.Script.Ext

/-- Byte `0` is a data push. -/
@[arun_simps] theorem ofByte_0 : Opcode.ofByte 0 = .pushData := rfl

/-- Byte `1` is a data push. -/
@[arun_simps] theorem ofByte_1 : Opcode.ofByte 1 = .pushData := rfl

/-- Byte `2` is a data push. -/
@[arun_simps] theorem ofByte_2 : Opcode.ofByte 2 = .pushData := rfl

/-- Byte `3` is a data push. -/
@[arun_simps] theorem ofByte_3 : Opcode.ofByte 3 = .pushData := rfl

/-- Byte `4` is a data push. -/
@[arun_simps] theorem ofByte_4 : Opcode.ofByte 4 = .pushData := rfl

/-- Byte `5` is a data push. -/
@[arun_simps] theorem ofByte_5 : Opcode.ofByte 5 = .pushData := rfl

/-- Byte `6` is a data push. -/
@[arun_simps] theorem ofByte_6 : Opcode.ofByte 6 = .pushData := rfl

/-- Byte `7` is a data push. -/
@[arun_simps] theorem ofByte_7 : Opcode.ofByte 7 = .pushData := rfl

/-- Byte `8` is a data push. -/
@[arun_simps] theorem ofByte_8 : Opcode.ofByte 8 = .pushData := rfl

/-- Byte `9` is a data push. -/
@[arun_simps] theorem ofByte_9 : Opcode.ofByte 9 = .pushData := rfl

/-- Byte `10` is a data push. -/
@[arun_simps] theorem ofByte_10 : Opcode.ofByte 10 = .pushData := rfl

/-- Byte `11` is a data push. -/
@[arun_simps] theorem ofByte_11 : Opcode.ofByte 11 = .pushData := rfl

/-- Byte `12` is a data push. -/
@[arun_simps] theorem ofByte_12 : Opcode.ofByte 12 = .pushData := rfl

/-- Byte `13` is a data push. -/
@[arun_simps] theorem ofByte_13 : Opcode.ofByte 13 = .pushData := rfl

/-- Byte `14` is a data push. -/
@[arun_simps] theorem ofByte_14 : Opcode.ofByte 14 = .pushData := rfl

/-- Byte `15` is a data push. -/
@[arun_simps] theorem ofByte_15 : Opcode.ofByte 15 = .pushData := rfl

/-- Byte `16` is a data push. -/
@[arun_simps] theorem ofByte_16 : Opcode.ofByte 16 = .pushData := rfl

/-- Byte `17` is a data push. -/
@[arun_simps] theorem ofByte_17 : Opcode.ofByte 17 = .pushData := rfl

/-- Byte `18` is a data push. -/
@[arun_simps] theorem ofByte_18 : Opcode.ofByte 18 = .pushData := rfl

/-- Byte `19` is a data push. -/
@[arun_simps] theorem ofByte_19 : Opcode.ofByte 19 = .pushData := rfl

/-- Byte `20` is a data push. -/
@[arun_simps] theorem ofByte_20 : Opcode.ofByte 20 = .pushData := rfl

/-- Byte `21` is a data push. -/
@[arun_simps] theorem ofByte_21 : Opcode.ofByte 21 = .pushData := rfl

/-- Byte `22` is a data push. -/
@[arun_simps] theorem ofByte_22 : Opcode.ofByte 22 = .pushData := rfl

/-- Byte `23` is a data push. -/
@[arun_simps] theorem ofByte_23 : Opcode.ofByte 23 = .pushData := rfl

/-- Byte `24` is a data push. -/
@[arun_simps] theorem ofByte_24 : Opcode.ofByte 24 = .pushData := rfl

/-- Byte `25` is a data push. -/
@[arun_simps] theorem ofByte_25 : Opcode.ofByte 25 = .pushData := rfl

/-- Byte `26` is a data push. -/
@[arun_simps] theorem ofByte_26 : Opcode.ofByte 26 = .pushData := rfl

/-- Byte `27` is a data push. -/
@[arun_simps] theorem ofByte_27 : Opcode.ofByte 27 = .pushData := rfl

/-- Byte `28` is a data push. -/
@[arun_simps] theorem ofByte_28 : Opcode.ofByte 28 = .pushData := rfl

/-- Byte `29` is a data push. -/
@[arun_simps] theorem ofByte_29 : Opcode.ofByte 29 = .pushData := rfl

/-- Byte `30` is a data push. -/
@[arun_simps] theorem ofByte_30 : Opcode.ofByte 30 = .pushData := rfl

/-- Byte `31` is a data push. -/
@[arun_simps] theorem ofByte_31 : Opcode.ofByte 31 = .pushData := rfl

/-- Byte `32` is a data push. -/
@[arun_simps] theorem ofByte_32 : Opcode.ofByte 32 = .pushData := rfl

/-- Byte `33` is a data push. -/
@[arun_simps] theorem ofByte_33 : Opcode.ofByte 33 = .pushData := rfl

/-- Byte `34` is a data push. -/
@[arun_simps] theorem ofByte_34 : Opcode.ofByte 34 = .pushData := rfl

/-- Byte `35` is a data push. -/
@[arun_simps] theorem ofByte_35 : Opcode.ofByte 35 = .pushData := rfl

/-- Byte `36` is a data push. -/
@[arun_simps] theorem ofByte_36 : Opcode.ofByte 36 = .pushData := rfl

/-- Byte `37` is a data push. -/
@[arun_simps] theorem ofByte_37 : Opcode.ofByte 37 = .pushData := rfl

/-- Byte `38` is a data push. -/
@[arun_simps] theorem ofByte_38 : Opcode.ofByte 38 = .pushData := rfl

/-- Byte `39` is a data push. -/
@[arun_simps] theorem ofByte_39 : Opcode.ofByte 39 = .pushData := rfl

/-- Byte `40` is a data push. -/
@[arun_simps] theorem ofByte_40 : Opcode.ofByte 40 = .pushData := rfl

/-- Byte `41` is a data push. -/
@[arun_simps] theorem ofByte_41 : Opcode.ofByte 41 = .pushData := rfl

/-- Byte `42` is a data push. -/
@[arun_simps] theorem ofByte_42 : Opcode.ofByte 42 = .pushData := rfl

/-- Byte `43` is a data push. -/
@[arun_simps] theorem ofByte_43 : Opcode.ofByte 43 = .pushData := rfl

/-- Byte `44` is a data push. -/
@[arun_simps] theorem ofByte_44 : Opcode.ofByte 44 = .pushData := rfl

/-- Byte `45` is a data push. -/
@[arun_simps] theorem ofByte_45 : Opcode.ofByte 45 = .pushData := rfl

/-- Byte `46` is a data push. -/
@[arun_simps] theorem ofByte_46 : Opcode.ofByte 46 = .pushData := rfl

/-- Byte `47` is a data push. -/
@[arun_simps] theorem ofByte_47 : Opcode.ofByte 47 = .pushData := rfl

/-- Byte `48` is a data push. -/
@[arun_simps] theorem ofByte_48 : Opcode.ofByte 48 = .pushData := rfl

/-- Byte `49` is a data push. -/
@[arun_simps] theorem ofByte_49 : Opcode.ofByte 49 = .pushData := rfl

/-- Byte `50` is a data push. -/
@[arun_simps] theorem ofByte_50 : Opcode.ofByte 50 = .pushData := rfl

/-- Byte `51` is a data push. -/
@[arun_simps] theorem ofByte_51 : Opcode.ofByte 51 = .pushData := rfl

/-- Byte `52` is a data push. -/
@[arun_simps] theorem ofByte_52 : Opcode.ofByte 52 = .pushData := rfl

/-- Byte `53` is a data push. -/
@[arun_simps] theorem ofByte_53 : Opcode.ofByte 53 = .pushData := rfl

/-- Byte `54` is a data push. -/
@[arun_simps] theorem ofByte_54 : Opcode.ofByte 54 = .pushData := rfl

/-- Byte `55` is a data push. -/
@[arun_simps] theorem ofByte_55 : Opcode.ofByte 55 = .pushData := rfl

/-- Byte `56` is a data push. -/
@[arun_simps] theorem ofByte_56 : Opcode.ofByte 56 = .pushData := rfl

/-- Byte `57` is a data push. -/
@[arun_simps] theorem ofByte_57 : Opcode.ofByte 57 = .pushData := rfl

/-- Byte `58` is a data push. -/
@[arun_simps] theorem ofByte_58 : Opcode.ofByte 58 = .pushData := rfl

/-- Byte `59` is a data push. -/
@[arun_simps] theorem ofByte_59 : Opcode.ofByte 59 = .pushData := rfl

/-- Byte `60` is a data push. -/
@[arun_simps] theorem ofByte_60 : Opcode.ofByte 60 = .pushData := rfl

/-- Byte `61` is a data push. -/
@[arun_simps] theorem ofByte_61 : Opcode.ofByte 61 = .pushData := rfl

/-- Byte `62` is a data push. -/
@[arun_simps] theorem ofByte_62 : Opcode.ofByte 62 = .pushData := rfl

/-- Byte `63` is a data push. -/
@[arun_simps] theorem ofByte_63 : Opcode.ofByte 63 = .pushData := rfl

/-- Byte `64` is a data push. -/
@[arun_simps] theorem ofByte_64 : Opcode.ofByte 64 = .pushData := rfl

/-- Byte `65` is a data push. -/
@[arun_simps] theorem ofByte_65 : Opcode.ofByte 65 = .pushData := rfl

/-- Byte `66` is a data push. -/
@[arun_simps] theorem ofByte_66 : Opcode.ofByte 66 = .pushData := rfl

/-- Byte `67` is a data push. -/
@[arun_simps] theorem ofByte_67 : Opcode.ofByte 67 = .pushData := rfl

/-- Byte `68` is a data push. -/
@[arun_simps] theorem ofByte_68 : Opcode.ofByte 68 = .pushData := rfl

/-- Byte `69` is a data push. -/
@[arun_simps] theorem ofByte_69 : Opcode.ofByte 69 = .pushData := rfl

/-- Byte `70` is a data push. -/
@[arun_simps] theorem ofByte_70 : Opcode.ofByte 70 = .pushData := rfl

/-- Byte `71` is a data push. -/
@[arun_simps] theorem ofByte_71 : Opcode.ofByte 71 = .pushData := rfl

/-- Byte `72` is a data push. -/
@[arun_simps] theorem ofByte_72 : Opcode.ofByte 72 = .pushData := rfl

/-- Byte `73` is a data push. -/
@[arun_simps] theorem ofByte_73 : Opcode.ofByte 73 = .pushData := rfl

/-- Byte `74` is a data push. -/
@[arun_simps] theorem ofByte_74 : Opcode.ofByte 74 = .pushData := rfl

/-- Byte `75` is a data push. -/
@[arun_simps] theorem ofByte_75 : Opcode.ofByte 75 = .pushData := rfl

/-- Byte `0x4f` means `pushNumber (-1)`. -/
@[arun_simps] theorem ofByte_79 : Opcode.ofByte 79 = .pushNumber (-1) := rfl

/-- Byte `0x51` means `pushNumber 1`. -/
@[arun_simps] theorem ofByte_81 : Opcode.ofByte 81 = .pushNumber 1 := rfl

/-- Byte `0x52` means `pushNumber 2`. -/
@[arun_simps] theorem ofByte_82 : Opcode.ofByte 82 = .pushNumber 2 := rfl

/-- Byte `0x53` means `pushNumber 3`. -/
@[arun_simps] theorem ofByte_83 : Opcode.ofByte 83 = .pushNumber 3 := rfl

/-- Byte `0x54` means `pushNumber 4`. -/
@[arun_simps] theorem ofByte_84 : Opcode.ofByte 84 = .pushNumber 4 := rfl

/-- Byte `0x55` means `pushNumber 5`. -/
@[arun_simps] theorem ofByte_85 : Opcode.ofByte 85 = .pushNumber 5 := rfl

/-- Byte `0x56` means `pushNumber 6`. -/
@[arun_simps] theorem ofByte_86 : Opcode.ofByte 86 = .pushNumber 6 := rfl

/-- Byte `0x57` means `pushNumber 7`. -/
@[arun_simps] theorem ofByte_87 : Opcode.ofByte 87 = .pushNumber 7 := rfl

/-- Byte `0x58` means `pushNumber 8`. -/
@[arun_simps] theorem ofByte_88 : Opcode.ofByte 88 = .pushNumber 8 := rfl

/-- Byte `0x59` means `pushNumber 9`. -/
@[arun_simps] theorem ofByte_89 : Opcode.ofByte 89 = .pushNumber 9 := rfl

/-- Byte `0x5a` means `pushNumber 10`. -/
@[arun_simps] theorem ofByte_90 : Opcode.ofByte 90 = .pushNumber 10 := rfl

/-- Byte `0x5b` means `pushNumber 11`. -/
@[arun_simps] theorem ofByte_91 : Opcode.ofByte 91 = .pushNumber 11 := rfl

/-- Byte `0x5c` means `pushNumber 12`. -/
@[arun_simps] theorem ofByte_92 : Opcode.ofByte 92 = .pushNumber 12 := rfl

/-- Byte `0x5d` means `pushNumber 13`. -/
@[arun_simps] theorem ofByte_93 : Opcode.ofByte 93 = .pushNumber 13 := rfl

/-- Byte `0x5e` means `pushNumber 14`. -/
@[arun_simps] theorem ofByte_94 : Opcode.ofByte 94 = .pushNumber 14 := rfl

/-- Byte `0x5f` means `pushNumber 15`. -/
@[arun_simps] theorem ofByte_95 : Opcode.ofByte 95 = .pushNumber 15 := rfl

/-- Byte `0x60` means `pushNumber 16`. -/
@[arun_simps] theorem ofByte_96 : Opcode.ofByte 96 = .pushNumber 16 := rfl

/-- Byte `0x63` means `opIf false`. -/
@[arun_simps] theorem ofByte_99 : Opcode.ofByte 99 = .opIf false := rfl

/-- Byte `0x64` means `opIf true`. -/
@[arun_simps] theorem ofByte_100 : Opcode.ofByte 100 = .opIf true := rfl

/-- Byte `0x67` means `opElse`. -/
@[arun_simps] theorem ofByte_103 : Opcode.ofByte 103 = .opElse := rfl

/-- Byte `0x68` means `endIf`. -/
@[arun_simps] theorem ofByte_104 : Opcode.ofByte 104 = .endIf := rfl

/-- Byte `0x69` means `verify`. -/
@[arun_simps] theorem ofByte_105 : Opcode.ofByte 105 = .verify := rfl

/-- Byte `0x6b` means `toAltStack`. -/
@[arun_simps] theorem ofByte_107 : Opcode.ofByte 107 = .toAltStack := rfl

/-- Byte `0x6c` means `fromAltStack`. -/
@[arun_simps] theorem ofByte_108 : Opcode.ofByte 108 = .fromAltStack := rfl

/-- Byte `0x6d` means `twoDrop`. -/
@[arun_simps] theorem ofByte_109 : Opcode.ofByte 109 = .twoDrop := rfl

/-- Byte `0x6e` means `twoDup`. -/
@[arun_simps] theorem ofByte_110 : Opcode.ofByte 110 = .twoDup := rfl

/-- Byte `0x6f` means `threeDup`. -/
@[arun_simps] theorem ofByte_111 : Opcode.ofByte 111 = .threeDup := rfl

/-- Byte `0x70` means `twoOver`. -/
@[arun_simps] theorem ofByte_112 : Opcode.ofByte 112 = .twoOver := rfl

/-- Byte `0x71` means `twoRot`. -/
@[arun_simps] theorem ofByte_113 : Opcode.ofByte 113 = .twoRot := rfl

/-- Byte `0x72` means `twoSwap`. -/
@[arun_simps] theorem ofByte_114 : Opcode.ofByte 114 = .twoSwap := rfl

/-- Byte `0x73` means `ifDup`. -/
@[arun_simps] theorem ofByte_115 : Opcode.ofByte 115 = .ifDup := rfl

/-- Byte `0x75` means `drop`. -/
@[arun_simps] theorem ofByte_117 : Opcode.ofByte 117 = .drop := rfl

/-- Byte `0x76` means `dup`. -/
@[arun_simps] theorem ofByte_118 : Opcode.ofByte 118 = .dup := rfl

/-- Byte `0x77` means `nip`. -/
@[arun_simps] theorem ofByte_119 : Opcode.ofByte 119 = .nip := rfl

/-- Byte `0x78` means `over`. -/
@[arun_simps] theorem ofByte_120 : Opcode.ofByte 120 = .over := rfl

/-- Byte `0x79` means `pick`. -/
@[arun_simps] theorem ofByte_121 : Opcode.ofByte 121 = .pick := rfl

/-- Byte `0x7a` means `roll`. -/
@[arun_simps] theorem ofByte_122 : Opcode.ofByte 122 = .roll := rfl

/-- Byte `0x7b` means `rot`. -/
@[arun_simps] theorem ofByte_123 : Opcode.ofByte 123 = .rot := rfl

/-- Byte `0x7c` means `swap`. -/
@[arun_simps] theorem ofByte_124 : Opcode.ofByte 124 = .swap := rfl

/-- Byte `0x7d` means `tuck`. -/
@[arun_simps] theorem ofByte_125 : Opcode.ofByte 125 = .tuck := rfl

/-- Byte `0x82` means `size`. -/
@[arun_simps] theorem ofByte_130 : Opcode.ofByte 130 = .size := rfl

/-- Byte `0x87` means `equal false`. -/
@[arun_simps] theorem ofByte_135 : Opcode.ofByte 135 = .equal false := rfl

/-- Byte `0x88` means `equal true`. -/
@[arun_simps] theorem ofByte_136 : Opcode.ofByte 136 = .equal true := rfl

/-- Byte `0x8b` means `oneAdd`. -/
@[arun_simps] theorem ofByte_139 : Opcode.ofByte 139 = .oneAdd := rfl

/-- Byte `0x90` means `abs`. -/
@[arun_simps] theorem ofByte_144 : Opcode.ofByte 144 = .abs := rfl

/-- Byte `0x93` means `add`. -/
@[arun_simps] theorem ofByte_147 : Opcode.ofByte 147 = .add := rfl

/-- Byte `0x9c` means `numEqual false`. -/
@[arun_simps] theorem ofByte_156 : Opcode.ofByte 156 = .numEqual false := rfl

/-- Byte `0x9d` means `numEqual true`. -/
@[arun_simps] theorem ofByte_157 : Opcode.ofByte 157 = .numEqual true := rfl

/-- Byte `0xa8` means `sha256`. -/
@[arun_simps] theorem ofByte_168 : Opcode.ofByte 168 = .sha256 := rfl

/-- Byte `0xac` means `checkSig false`. -/
@[arun_simps] theorem ofByte_172 : Opcode.ofByte 172 = .checkSig false := rfl

/-- Byte `0xad` means `checkSig true`. -/
@[arun_simps] theorem ofByte_173 : Opcode.ofByte 173 = .checkSig true := rfl

/-- Byte `0xb1` means `checkLockTimeVerify`. -/
@[arun_simps] theorem ofByte_177 : Opcode.ofByte 177 = .checkLockTimeVerify := rfl

/-- Under layertree's table byte `0` is not active. -/
@[arun_simps] theorem active_0 :
    ExtOpcodes.layertree.active .tapscript 0 = Option.none := by decide

/-- Under layertree's table byte `1` is not active. -/
@[arun_simps] theorem active_1 :
    ExtOpcodes.layertree.active .tapscript 1 = Option.none := by decide

/-- Under layertree's table byte `2` is not active. -/
@[arun_simps] theorem active_2 :
    ExtOpcodes.layertree.active .tapscript 2 = Option.none := by decide

/-- Under layertree's table byte `3` is not active. -/
@[arun_simps] theorem active_3 :
    ExtOpcodes.layertree.active .tapscript 3 = Option.none := by decide

/-- Under layertree's table byte `4` is not active. -/
@[arun_simps] theorem active_4 :
    ExtOpcodes.layertree.active .tapscript 4 = Option.none := by decide

/-- Under layertree's table byte `5` is not active. -/
@[arun_simps] theorem active_5 :
    ExtOpcodes.layertree.active .tapscript 5 = Option.none := by decide

/-- Under layertree's table byte `6` is not active. -/
@[arun_simps] theorem active_6 :
    ExtOpcodes.layertree.active .tapscript 6 = Option.none := by decide

/-- Under layertree's table byte `7` is not active. -/
@[arun_simps] theorem active_7 :
    ExtOpcodes.layertree.active .tapscript 7 = Option.none := by decide

/-- Under layertree's table byte `8` is not active. -/
@[arun_simps] theorem active_8 :
    ExtOpcodes.layertree.active .tapscript 8 = Option.none := by decide

/-- Under layertree's table byte `9` is not active. -/
@[arun_simps] theorem active_9 :
    ExtOpcodes.layertree.active .tapscript 9 = Option.none := by decide

/-- Under layertree's table byte `10` is not active. -/
@[arun_simps] theorem active_10 :
    ExtOpcodes.layertree.active .tapscript 10 = Option.none := by decide

/-- Under layertree's table byte `11` is not active. -/
@[arun_simps] theorem active_11 :
    ExtOpcodes.layertree.active .tapscript 11 = Option.none := by decide

/-- Under layertree's table byte `12` is not active. -/
@[arun_simps] theorem active_12 :
    ExtOpcodes.layertree.active .tapscript 12 = Option.none := by decide

/-- Under layertree's table byte `13` is not active. -/
@[arun_simps] theorem active_13 :
    ExtOpcodes.layertree.active .tapscript 13 = Option.none := by decide

/-- Under layertree's table byte `14` is not active. -/
@[arun_simps] theorem active_14 :
    ExtOpcodes.layertree.active .tapscript 14 = Option.none := by decide

/-- Under layertree's table byte `15` is not active. -/
@[arun_simps] theorem active_15 :
    ExtOpcodes.layertree.active .tapscript 15 = Option.none := by decide

/-- Under layertree's table byte `16` is not active. -/
@[arun_simps] theorem active_16 :
    ExtOpcodes.layertree.active .tapscript 16 = Option.none := by decide

/-- Under layertree's table byte `17` is not active. -/
@[arun_simps] theorem active_17 :
    ExtOpcodes.layertree.active .tapscript 17 = Option.none := by decide

/-- Under layertree's table byte `18` is not active. -/
@[arun_simps] theorem active_18 :
    ExtOpcodes.layertree.active .tapscript 18 = Option.none := by decide

/-- Under layertree's table byte `19` is not active. -/
@[arun_simps] theorem active_19 :
    ExtOpcodes.layertree.active .tapscript 19 = Option.none := by decide

/-- Under layertree's table byte `20` is not active. -/
@[arun_simps] theorem active_20 :
    ExtOpcodes.layertree.active .tapscript 20 = Option.none := by decide

/-- Under layertree's table byte `21` is not active. -/
@[arun_simps] theorem active_21 :
    ExtOpcodes.layertree.active .tapscript 21 = Option.none := by decide

/-- Under layertree's table byte `22` is not active. -/
@[arun_simps] theorem active_22 :
    ExtOpcodes.layertree.active .tapscript 22 = Option.none := by decide

/-- Under layertree's table byte `23` is not active. -/
@[arun_simps] theorem active_23 :
    ExtOpcodes.layertree.active .tapscript 23 = Option.none := by decide

/-- Under layertree's table byte `24` is not active. -/
@[arun_simps] theorem active_24 :
    ExtOpcodes.layertree.active .tapscript 24 = Option.none := by decide

/-- Under layertree's table byte `25` is not active. -/
@[arun_simps] theorem active_25 :
    ExtOpcodes.layertree.active .tapscript 25 = Option.none := by decide

/-- Under layertree's table byte `26` is not active. -/
@[arun_simps] theorem active_26 :
    ExtOpcodes.layertree.active .tapscript 26 = Option.none := by decide

/-- Under layertree's table byte `27` is not active. -/
@[arun_simps] theorem active_27 :
    ExtOpcodes.layertree.active .tapscript 27 = Option.none := by decide

/-- Under layertree's table byte `28` is not active. -/
@[arun_simps] theorem active_28 :
    ExtOpcodes.layertree.active .tapscript 28 = Option.none := by decide

/-- Under layertree's table byte `29` is not active. -/
@[arun_simps] theorem active_29 :
    ExtOpcodes.layertree.active .tapscript 29 = Option.none := by decide

/-- Under layertree's table byte `30` is not active. -/
@[arun_simps] theorem active_30 :
    ExtOpcodes.layertree.active .tapscript 30 = Option.none := by decide

/-- Under layertree's table byte `31` is not active. -/
@[arun_simps] theorem active_31 :
    ExtOpcodes.layertree.active .tapscript 31 = Option.none := by decide

/-- Under layertree's table byte `32` is not active. -/
@[arun_simps] theorem active_32 :
    ExtOpcodes.layertree.active .tapscript 32 = Option.none := by decide

/-- Under layertree's table byte `33` is not active. -/
@[arun_simps] theorem active_33 :
    ExtOpcodes.layertree.active .tapscript 33 = Option.none := by decide

/-- Under layertree's table byte `34` is not active. -/
@[arun_simps] theorem active_34 :
    ExtOpcodes.layertree.active .tapscript 34 = Option.none := by decide

/-- Under layertree's table byte `35` is not active. -/
@[arun_simps] theorem active_35 :
    ExtOpcodes.layertree.active .tapscript 35 = Option.none := by decide

/-- Under layertree's table byte `36` is not active. -/
@[arun_simps] theorem active_36 :
    ExtOpcodes.layertree.active .tapscript 36 = Option.none := by decide

/-- Under layertree's table byte `37` is not active. -/
@[arun_simps] theorem active_37 :
    ExtOpcodes.layertree.active .tapscript 37 = Option.none := by decide

/-- Under layertree's table byte `38` is not active. -/
@[arun_simps] theorem active_38 :
    ExtOpcodes.layertree.active .tapscript 38 = Option.none := by decide

/-- Under layertree's table byte `39` is not active. -/
@[arun_simps] theorem active_39 :
    ExtOpcodes.layertree.active .tapscript 39 = Option.none := by decide

/-- Under layertree's table byte `40` is not active. -/
@[arun_simps] theorem active_40 :
    ExtOpcodes.layertree.active .tapscript 40 = Option.none := by decide

/-- Under layertree's table byte `41` is not active. -/
@[arun_simps] theorem active_41 :
    ExtOpcodes.layertree.active .tapscript 41 = Option.none := by decide

/-- Under layertree's table byte `42` is not active. -/
@[arun_simps] theorem active_42 :
    ExtOpcodes.layertree.active .tapscript 42 = Option.none := by decide

/-- Under layertree's table byte `43` is not active. -/
@[arun_simps] theorem active_43 :
    ExtOpcodes.layertree.active .tapscript 43 = Option.none := by decide

/-- Under layertree's table byte `44` is not active. -/
@[arun_simps] theorem active_44 :
    ExtOpcodes.layertree.active .tapscript 44 = Option.none := by decide

/-- Under layertree's table byte `45` is not active. -/
@[arun_simps] theorem active_45 :
    ExtOpcodes.layertree.active .tapscript 45 = Option.none := by decide

/-- Under layertree's table byte `46` is not active. -/
@[arun_simps] theorem active_46 :
    ExtOpcodes.layertree.active .tapscript 46 = Option.none := by decide

/-- Under layertree's table byte `47` is not active. -/
@[arun_simps] theorem active_47 :
    ExtOpcodes.layertree.active .tapscript 47 = Option.none := by decide

/-- Under layertree's table byte `48` is not active. -/
@[arun_simps] theorem active_48 :
    ExtOpcodes.layertree.active .tapscript 48 = Option.none := by decide

/-- Under layertree's table byte `49` is not active. -/
@[arun_simps] theorem active_49 :
    ExtOpcodes.layertree.active .tapscript 49 = Option.none := by decide

/-- Under layertree's table byte `50` is not active. -/
@[arun_simps] theorem active_50 :
    ExtOpcodes.layertree.active .tapscript 50 = Option.none := by decide

/-- Under layertree's table byte `51` is not active. -/
@[arun_simps] theorem active_51 :
    ExtOpcodes.layertree.active .tapscript 51 = Option.none := by decide

/-- Under layertree's table byte `52` is not active. -/
@[arun_simps] theorem active_52 :
    ExtOpcodes.layertree.active .tapscript 52 = Option.none := by decide

/-- Under layertree's table byte `53` is not active. -/
@[arun_simps] theorem active_53 :
    ExtOpcodes.layertree.active .tapscript 53 = Option.none := by decide

/-- Under layertree's table byte `54` is not active. -/
@[arun_simps] theorem active_54 :
    ExtOpcodes.layertree.active .tapscript 54 = Option.none := by decide

/-- Under layertree's table byte `55` is not active. -/
@[arun_simps] theorem active_55 :
    ExtOpcodes.layertree.active .tapscript 55 = Option.none := by decide

/-- Under layertree's table byte `56` is not active. -/
@[arun_simps] theorem active_56 :
    ExtOpcodes.layertree.active .tapscript 56 = Option.none := by decide

/-- Under layertree's table byte `57` is not active. -/
@[arun_simps] theorem active_57 :
    ExtOpcodes.layertree.active .tapscript 57 = Option.none := by decide

/-- Under layertree's table byte `58` is not active. -/
@[arun_simps] theorem active_58 :
    ExtOpcodes.layertree.active .tapscript 58 = Option.none := by decide

/-- Under layertree's table byte `59` is not active. -/
@[arun_simps] theorem active_59 :
    ExtOpcodes.layertree.active .tapscript 59 = Option.none := by decide

/-- Under layertree's table byte `60` is not active. -/
@[arun_simps] theorem active_60 :
    ExtOpcodes.layertree.active .tapscript 60 = Option.none := by decide

/-- Under layertree's table byte `61` is not active. -/
@[arun_simps] theorem active_61 :
    ExtOpcodes.layertree.active .tapscript 61 = Option.none := by decide

/-- Under layertree's table byte `62` is not active. -/
@[arun_simps] theorem active_62 :
    ExtOpcodes.layertree.active .tapscript 62 = Option.none := by decide

/-- Under layertree's table byte `63` is not active. -/
@[arun_simps] theorem active_63 :
    ExtOpcodes.layertree.active .tapscript 63 = Option.none := by decide

/-- Under layertree's table byte `64` is not active. -/
@[arun_simps] theorem active_64 :
    ExtOpcodes.layertree.active .tapscript 64 = Option.none := by decide

/-- Under layertree's table byte `65` is not active. -/
@[arun_simps] theorem active_65 :
    ExtOpcodes.layertree.active .tapscript 65 = Option.none := by decide

/-- Under layertree's table byte `66` is not active. -/
@[arun_simps] theorem active_66 :
    ExtOpcodes.layertree.active .tapscript 66 = Option.none := by decide

/-- Under layertree's table byte `67` is not active. -/
@[arun_simps] theorem active_67 :
    ExtOpcodes.layertree.active .tapscript 67 = Option.none := by decide

/-- Under layertree's table byte `68` is not active. -/
@[arun_simps] theorem active_68 :
    ExtOpcodes.layertree.active .tapscript 68 = Option.none := by decide

/-- Under layertree's table byte `69` is not active. -/
@[arun_simps] theorem active_69 :
    ExtOpcodes.layertree.active .tapscript 69 = Option.none := by decide

/-- Under layertree's table byte `70` is not active. -/
@[arun_simps] theorem active_70 :
    ExtOpcodes.layertree.active .tapscript 70 = Option.none := by decide

/-- Under layertree's table byte `71` is not active. -/
@[arun_simps] theorem active_71 :
    ExtOpcodes.layertree.active .tapscript 71 = Option.none := by decide

/-- Under layertree's table byte `72` is not active. -/
@[arun_simps] theorem active_72 :
    ExtOpcodes.layertree.active .tapscript 72 = Option.none := by decide

/-- Under layertree's table byte `73` is not active. -/
@[arun_simps] theorem active_73 :
    ExtOpcodes.layertree.active .tapscript 73 = Option.none := by decide

/-- Under layertree's table byte `74` is not active. -/
@[arun_simps] theorem active_74 :
    ExtOpcodes.layertree.active .tapscript 74 = Option.none := by decide

/-- Under layertree's table byte `75` is not active. -/
@[arun_simps] theorem active_75 :
    ExtOpcodes.layertree.active .tapscript 75 = Option.none := by decide

/-- Under layertree's table byte `79` is not active. -/
@[arun_simps] theorem active_79 :
    ExtOpcodes.layertree.active .tapscript 79 = Option.none := by decide

/-- Under layertree's table byte `81` is not active. -/
@[arun_simps] theorem active_81 :
    ExtOpcodes.layertree.active .tapscript 81 = Option.none := by decide

/-- Under layertree's table byte `82` is not active. -/
@[arun_simps] theorem active_82 :
    ExtOpcodes.layertree.active .tapscript 82 = Option.none := by decide

/-- Under layertree's table byte `83` is not active. -/
@[arun_simps] theorem active_83 :
    ExtOpcodes.layertree.active .tapscript 83 = Option.none := by decide

/-- Under layertree's table byte `84` is not active. -/
@[arun_simps] theorem active_84 :
    ExtOpcodes.layertree.active .tapscript 84 = Option.none := by decide

/-- Under layertree's table byte `85` is not active. -/
@[arun_simps] theorem active_85 :
    ExtOpcodes.layertree.active .tapscript 85 = Option.none := by decide

/-- Under layertree's table byte `86` is not active. -/
@[arun_simps] theorem active_86 :
    ExtOpcodes.layertree.active .tapscript 86 = Option.none := by decide

/-- Under layertree's table byte `87` is not active. -/
@[arun_simps] theorem active_87 :
    ExtOpcodes.layertree.active .tapscript 87 = Option.none := by decide

/-- Under layertree's table byte `88` is not active. -/
@[arun_simps] theorem active_88 :
    ExtOpcodes.layertree.active .tapscript 88 = Option.none := by decide

/-- Under layertree's table byte `89` is not active. -/
@[arun_simps] theorem active_89 :
    ExtOpcodes.layertree.active .tapscript 89 = Option.none := by decide

/-- Under layertree's table byte `90` is not active. -/
@[arun_simps] theorem active_90 :
    ExtOpcodes.layertree.active .tapscript 90 = Option.none := by decide

/-- Under layertree's table byte `91` is not active. -/
@[arun_simps] theorem active_91 :
    ExtOpcodes.layertree.active .tapscript 91 = Option.none := by decide

/-- Under layertree's table byte `92` is not active. -/
@[arun_simps] theorem active_92 :
    ExtOpcodes.layertree.active .tapscript 92 = Option.none := by decide

/-- Under layertree's table byte `93` is not active. -/
@[arun_simps] theorem active_93 :
    ExtOpcodes.layertree.active .tapscript 93 = Option.none := by decide

/-- Under layertree's table byte `94` is not active. -/
@[arun_simps] theorem active_94 :
    ExtOpcodes.layertree.active .tapscript 94 = Option.none := by decide

/-- Under layertree's table byte `95` is not active. -/
@[arun_simps] theorem active_95 :
    ExtOpcodes.layertree.active .tapscript 95 = Option.none := by decide

/-- Under layertree's table byte `96` is not active. -/
@[arun_simps] theorem active_96 :
    ExtOpcodes.layertree.active .tapscript 96 = Option.none := by decide

/-- Under layertree's table byte `99` is not active. -/
@[arun_simps] theorem active_99 :
    ExtOpcodes.layertree.active .tapscript 99 = Option.none := by decide

/-- Under layertree's table byte `100` is not active. -/
@[arun_simps] theorem active_100 :
    ExtOpcodes.layertree.active .tapscript 100 = Option.none := by decide

/-- Under layertree's table byte `103` is not active. -/
@[arun_simps] theorem active_103 :
    ExtOpcodes.layertree.active .tapscript 103 = Option.none := by decide

/-- Under layertree's table byte `104` is not active. -/
@[arun_simps] theorem active_104 :
    ExtOpcodes.layertree.active .tapscript 104 = Option.none := by decide

/-- Under layertree's table byte `105` is not active. -/
@[arun_simps] theorem active_105 :
    ExtOpcodes.layertree.active .tapscript 105 = Option.none := by decide

/-- Under layertree's table byte `107` is not active. -/
@[arun_simps] theorem active_107 :
    ExtOpcodes.layertree.active .tapscript 107 = Option.none := by decide

/-- Under layertree's table byte `108` is not active. -/
@[arun_simps] theorem active_108 :
    ExtOpcodes.layertree.active .tapscript 108 = Option.none := by decide

/-- Under layertree's table byte `109` is not active. -/
@[arun_simps] theorem active_109 :
    ExtOpcodes.layertree.active .tapscript 109 = Option.none := by decide

/-- Under layertree's table byte `110` is not active. -/
@[arun_simps] theorem active_110 :
    ExtOpcodes.layertree.active .tapscript 110 = Option.none := by decide

/-- Under layertree's table byte `111` is not active. -/
@[arun_simps] theorem active_111 :
    ExtOpcodes.layertree.active .tapscript 111 = Option.none := by decide

/-- Under layertree's table byte `112` is not active. -/
@[arun_simps] theorem active_112 :
    ExtOpcodes.layertree.active .tapscript 112 = Option.none := by decide

/-- Under layertree's table byte `113` is not active. -/
@[arun_simps] theorem active_113 :
    ExtOpcodes.layertree.active .tapscript 113 = Option.none := by decide

/-- Under layertree's table byte `114` is not active. -/
@[arun_simps] theorem active_114 :
    ExtOpcodes.layertree.active .tapscript 114 = Option.none := by decide

/-- Under layertree's table byte `115` is not active. -/
@[arun_simps] theorem active_115 :
    ExtOpcodes.layertree.active .tapscript 115 = Option.none := by decide

/-- Under layertree's table byte `117` is not active. -/
@[arun_simps] theorem active_117 :
    ExtOpcodes.layertree.active .tapscript 117 = Option.none := by decide

/-- Under layertree's table byte `118` is not active. -/
@[arun_simps] theorem active_118 :
    ExtOpcodes.layertree.active .tapscript 118 = Option.none := by decide

/-- Under layertree's table byte `119` is not active. -/
@[arun_simps] theorem active_119 :
    ExtOpcodes.layertree.active .tapscript 119 = Option.none := by decide

/-- Under layertree's table byte `120` is not active. -/
@[arun_simps] theorem active_120 :
    ExtOpcodes.layertree.active .tapscript 120 = Option.none := by decide

/-- Under layertree's table byte `121` is not active. -/
@[arun_simps] theorem active_121 :
    ExtOpcodes.layertree.active .tapscript 121 = Option.none := by decide

/-- Under layertree's table byte `122` is not active. -/
@[arun_simps] theorem active_122 :
    ExtOpcodes.layertree.active .tapscript 122 = Option.none := by decide

/-- Under layertree's table byte `123` is not active. -/
@[arun_simps] theorem active_123 :
    ExtOpcodes.layertree.active .tapscript 123 = Option.none := by decide

/-- Under layertree's table byte `124` is not active. -/
@[arun_simps] theorem active_124 :
    ExtOpcodes.layertree.active .tapscript 124 = Option.none := by decide

/-- Under layertree's table byte `125` is not active. -/
@[arun_simps] theorem active_125 :
    ExtOpcodes.layertree.active .tapscript 125 = Option.none := by decide

/-- Under layertree's table byte `130` is not active. -/
@[arun_simps] theorem active_130 :
    ExtOpcodes.layertree.active .tapscript 130 = Option.none := by decide

/-- Under layertree's table byte `135` is not active. -/
@[arun_simps] theorem active_135 :
    ExtOpcodes.layertree.active .tapscript 135 = Option.none := by decide

/-- Under layertree's table byte `136` is not active. -/
@[arun_simps] theorem active_136 :
    ExtOpcodes.layertree.active .tapscript 136 = Option.none := by decide

/-- Under layertree's table byte `139` is not active. -/
@[arun_simps] theorem active_139 :
    ExtOpcodes.layertree.active .tapscript 139 = Option.none := by decide

/-- Under layertree's table byte `144` is not active. -/
@[arun_simps] theorem active_144 :
    ExtOpcodes.layertree.active .tapscript 144 = Option.none := by decide

/-- Under layertree's table byte `147` is not active. -/
@[arun_simps] theorem active_147 :
    ExtOpcodes.layertree.active .tapscript 147 = Option.none := by decide

/-- Under layertree's table byte `156` is not active. -/
@[arun_simps] theorem active_156 :
    ExtOpcodes.layertree.active .tapscript 156 = Option.none := by decide

/-- Under layertree's table byte `157` is not active. -/
@[arun_simps] theorem active_157 :
    ExtOpcodes.layertree.active .tapscript 157 = Option.none := by decide

/-- Under layertree's table byte `168` is not active. -/
@[arun_simps] theorem active_168 :
    ExtOpcodes.layertree.active .tapscript 168 = Option.none := by decide

/-- Under layertree's table byte `172` is not active. -/
@[arun_simps] theorem active_172 :
    ExtOpcodes.layertree.active .tapscript 172 = Option.none := by decide

/-- Under layertree's table byte `173` is not active. -/
@[arun_simps] theorem active_173 :
    ExtOpcodes.layertree.active .tapscript 173 = Option.none := by decide

/-- Under layertree's table byte `177` is not active. -/
@[arun_simps] theorem active_177 :
    ExtOpcodes.layertree.active .tapscript 177 = Option.none := by decide

/-- Under layertree's table byte `126` is active. -/
@[arun_simps] theorem active_126 :
    ExtOpcodes.layertree.active .tapscript 126 = some .cat := by decide

/-- Under layertree's table byte `191` is active. -/
@[arun_simps] theorem active_191 :
    ExtOpcodes.layertree.active .tapscript 191 = some .tx := by decide

/-- Under layertree's table byte `193` is active. -/
@[arun_simps] theorem active_193 :
    ExtOpcodes.layertree.active .tapscript 193 = some .ccv := by decide

/-- Under layertree's table byte `204` is active. -/
@[arun_simps] theorem active_204 :
    ExtOpcodes.layertree.active .tapscript 204 = some .csfs := by decide


/-! ## Push opcodes of computed lengths -/

/-- `UInt8.ofNat 0` is the byte `0`. -/
@[arun_simps] theorem uint8_ofNat_0 : UInt8.ofNat 0 = 0 := rfl
/-- `UInt8.ofNat 1` is the byte `1`. -/
@[arun_simps] theorem uint8_ofNat_1 : UInt8.ofNat 1 = 1 := rfl
/-- `UInt8.ofNat 2` is the byte `2`. -/
@[arun_simps] theorem uint8_ofNat_2 : UInt8.ofNat 2 = 2 := rfl
/-- `UInt8.ofNat 3` is the byte `3`. -/
@[arun_simps] theorem uint8_ofNat_3 : UInt8.ofNat 3 = 3 := rfl
/-- `UInt8.ofNat 4` is the byte `4`. -/
@[arun_simps] theorem uint8_ofNat_4 : UInt8.ofNat 4 = 4 := rfl
/-- `UInt8.ofNat 5` is the byte `5`. -/
@[arun_simps] theorem uint8_ofNat_5 : UInt8.ofNat 5 = 5 := rfl
/-- `UInt8.ofNat 6` is the byte `6`. -/
@[arun_simps] theorem uint8_ofNat_6 : UInt8.ofNat 6 = 6 := rfl
/-- `UInt8.ofNat 7` is the byte `7`. -/
@[arun_simps] theorem uint8_ofNat_7 : UInt8.ofNat 7 = 7 := rfl
/-- `UInt8.ofNat 8` is the byte `8`. -/
@[arun_simps] theorem uint8_ofNat_8 : UInt8.ofNat 8 = 8 := rfl
/-- `UInt8.ofNat 9` is the byte `9`. -/
@[arun_simps] theorem uint8_ofNat_9 : UInt8.ofNat 9 = 9 := rfl
/-- `UInt8.ofNat 10` is the byte `10`. -/
@[arun_simps] theorem uint8_ofNat_10 : UInt8.ofNat 10 = 10 := rfl
/-- `UInt8.ofNat 11` is the byte `11`. -/
@[arun_simps] theorem uint8_ofNat_11 : UInt8.ofNat 11 = 11 := rfl
/-- `UInt8.ofNat 12` is the byte `12`. -/
@[arun_simps] theorem uint8_ofNat_12 : UInt8.ofNat 12 = 12 := rfl
/-- `UInt8.ofNat 13` is the byte `13`. -/
@[arun_simps] theorem uint8_ofNat_13 : UInt8.ofNat 13 = 13 := rfl
/-- `UInt8.ofNat 14` is the byte `14`. -/
@[arun_simps] theorem uint8_ofNat_14 : UInt8.ofNat 14 = 14 := rfl
/-- `UInt8.ofNat 15` is the byte `15`. -/
@[arun_simps] theorem uint8_ofNat_15 : UInt8.ofNat 15 = 15 := rfl
/-- `UInt8.ofNat 16` is the byte `16`. -/
@[arun_simps] theorem uint8_ofNat_16 : UInt8.ofNat 16 = 16 := rfl
/-- `UInt8.ofNat 17` is the byte `17`. -/
@[arun_simps] theorem uint8_ofNat_17 : UInt8.ofNat 17 = 17 := rfl
/-- `UInt8.ofNat 18` is the byte `18`. -/
@[arun_simps] theorem uint8_ofNat_18 : UInt8.ofNat 18 = 18 := rfl
/-- `UInt8.ofNat 19` is the byte `19`. -/
@[arun_simps] theorem uint8_ofNat_19 : UInt8.ofNat 19 = 19 := rfl
/-- `UInt8.ofNat 20` is the byte `20`. -/
@[arun_simps] theorem uint8_ofNat_20 : UInt8.ofNat 20 = 20 := rfl
/-- `UInt8.ofNat 21` is the byte `21`. -/
@[arun_simps] theorem uint8_ofNat_21 : UInt8.ofNat 21 = 21 := rfl
/-- `UInt8.ofNat 22` is the byte `22`. -/
@[arun_simps] theorem uint8_ofNat_22 : UInt8.ofNat 22 = 22 := rfl
/-- `UInt8.ofNat 23` is the byte `23`. -/
@[arun_simps] theorem uint8_ofNat_23 : UInt8.ofNat 23 = 23 := rfl
/-- `UInt8.ofNat 24` is the byte `24`. -/
@[arun_simps] theorem uint8_ofNat_24 : UInt8.ofNat 24 = 24 := rfl
/-- `UInt8.ofNat 25` is the byte `25`. -/
@[arun_simps] theorem uint8_ofNat_25 : UInt8.ofNat 25 = 25 := rfl
/-- `UInt8.ofNat 26` is the byte `26`. -/
@[arun_simps] theorem uint8_ofNat_26 : UInt8.ofNat 26 = 26 := rfl
/-- `UInt8.ofNat 27` is the byte `27`. -/
@[arun_simps] theorem uint8_ofNat_27 : UInt8.ofNat 27 = 27 := rfl
/-- `UInt8.ofNat 28` is the byte `28`. -/
@[arun_simps] theorem uint8_ofNat_28 : UInt8.ofNat 28 = 28 := rfl
/-- `UInt8.ofNat 29` is the byte `29`. -/
@[arun_simps] theorem uint8_ofNat_29 : UInt8.ofNat 29 = 29 := rfl
/-- `UInt8.ofNat 30` is the byte `30`. -/
@[arun_simps] theorem uint8_ofNat_30 : UInt8.ofNat 30 = 30 := rfl
/-- `UInt8.ofNat 31` is the byte `31`. -/
@[arun_simps] theorem uint8_ofNat_31 : UInt8.ofNat 31 = 31 := rfl
/-- `UInt8.ofNat 32` is the byte `32`. -/
@[arun_simps] theorem uint8_ofNat_32 : UInt8.ofNat 32 = 32 := rfl
/-- `UInt8.ofNat 33` is the byte `33`. -/
@[arun_simps] theorem uint8_ofNat_33 : UInt8.ofNat 33 = 33 := rfl
/-- `UInt8.ofNat 34` is the byte `34`. -/
@[arun_simps] theorem uint8_ofNat_34 : UInt8.ofNat 34 = 34 := rfl
/-- `UInt8.ofNat 35` is the byte `35`. -/
@[arun_simps] theorem uint8_ofNat_35 : UInt8.ofNat 35 = 35 := rfl
/-- `UInt8.ofNat 36` is the byte `36`. -/
@[arun_simps] theorem uint8_ofNat_36 : UInt8.ofNat 36 = 36 := rfl
/-- `UInt8.ofNat 37` is the byte `37`. -/
@[arun_simps] theorem uint8_ofNat_37 : UInt8.ofNat 37 = 37 := rfl
/-- `UInt8.ofNat 38` is the byte `38`. -/
@[arun_simps] theorem uint8_ofNat_38 : UInt8.ofNat 38 = 38 := rfl
/-- `UInt8.ofNat 39` is the byte `39`. -/
@[arun_simps] theorem uint8_ofNat_39 : UInt8.ofNat 39 = 39 := rfl
/-- `UInt8.ofNat 40` is the byte `40`. -/
@[arun_simps] theorem uint8_ofNat_40 : UInt8.ofNat 40 = 40 := rfl
/-- `UInt8.ofNat 41` is the byte `41`. -/
@[arun_simps] theorem uint8_ofNat_41 : UInt8.ofNat 41 = 41 := rfl
/-- `UInt8.ofNat 42` is the byte `42`. -/
@[arun_simps] theorem uint8_ofNat_42 : UInt8.ofNat 42 = 42 := rfl
/-- `UInt8.ofNat 43` is the byte `43`. -/
@[arun_simps] theorem uint8_ofNat_43 : UInt8.ofNat 43 = 43 := rfl
/-- `UInt8.ofNat 44` is the byte `44`. -/
@[arun_simps] theorem uint8_ofNat_44 : UInt8.ofNat 44 = 44 := rfl
/-- `UInt8.ofNat 45` is the byte `45`. -/
@[arun_simps] theorem uint8_ofNat_45 : UInt8.ofNat 45 = 45 := rfl
/-- `UInt8.ofNat 46` is the byte `46`. -/
@[arun_simps] theorem uint8_ofNat_46 : UInt8.ofNat 46 = 46 := rfl
/-- `UInt8.ofNat 47` is the byte `47`. -/
@[arun_simps] theorem uint8_ofNat_47 : UInt8.ofNat 47 = 47 := rfl
/-- `UInt8.ofNat 48` is the byte `48`. -/
@[arun_simps] theorem uint8_ofNat_48 : UInt8.ofNat 48 = 48 := rfl
/-- `UInt8.ofNat 49` is the byte `49`. -/
@[arun_simps] theorem uint8_ofNat_49 : UInt8.ofNat 49 = 49 := rfl
/-- `UInt8.ofNat 50` is the byte `50`. -/
@[arun_simps] theorem uint8_ofNat_50 : UInt8.ofNat 50 = 50 := rfl
/-- `UInt8.ofNat 51` is the byte `51`. -/
@[arun_simps] theorem uint8_ofNat_51 : UInt8.ofNat 51 = 51 := rfl
/-- `UInt8.ofNat 52` is the byte `52`. -/
@[arun_simps] theorem uint8_ofNat_52 : UInt8.ofNat 52 = 52 := rfl
/-- `UInt8.ofNat 53` is the byte `53`. -/
@[arun_simps] theorem uint8_ofNat_53 : UInt8.ofNat 53 = 53 := rfl
/-- `UInt8.ofNat 54` is the byte `54`. -/
@[arun_simps] theorem uint8_ofNat_54 : UInt8.ofNat 54 = 54 := rfl
/-- `UInt8.ofNat 55` is the byte `55`. -/
@[arun_simps] theorem uint8_ofNat_55 : UInt8.ofNat 55 = 55 := rfl
/-- `UInt8.ofNat 56` is the byte `56`. -/
@[arun_simps] theorem uint8_ofNat_56 : UInt8.ofNat 56 = 56 := rfl
/-- `UInt8.ofNat 57` is the byte `57`. -/
@[arun_simps] theorem uint8_ofNat_57 : UInt8.ofNat 57 = 57 := rfl
/-- `UInt8.ofNat 58` is the byte `58`. -/
@[arun_simps] theorem uint8_ofNat_58 : UInt8.ofNat 58 = 58 := rfl
/-- `UInt8.ofNat 59` is the byte `59`. -/
@[arun_simps] theorem uint8_ofNat_59 : UInt8.ofNat 59 = 59 := rfl
/-- `UInt8.ofNat 60` is the byte `60`. -/
@[arun_simps] theorem uint8_ofNat_60 : UInt8.ofNat 60 = 60 := rfl
/-- `UInt8.ofNat 61` is the byte `61`. -/
@[arun_simps] theorem uint8_ofNat_61 : UInt8.ofNat 61 = 61 := rfl
/-- `UInt8.ofNat 62` is the byte `62`. -/
@[arun_simps] theorem uint8_ofNat_62 : UInt8.ofNat 62 = 62 := rfl
/-- `UInt8.ofNat 63` is the byte `63`. -/
@[arun_simps] theorem uint8_ofNat_63 : UInt8.ofNat 63 = 63 := rfl
/-- `UInt8.ofNat 64` is the byte `64`. -/
@[arun_simps] theorem uint8_ofNat_64 : UInt8.ofNat 64 = 64 := rfl
/-- `UInt8.ofNat 65` is the byte `65`. -/
@[arun_simps] theorem uint8_ofNat_65 : UInt8.ofNat 65 = 65 := rfl
/-- `UInt8.ofNat 66` is the byte `66`. -/
@[arun_simps] theorem uint8_ofNat_66 : UInt8.ofNat 66 = 66 := rfl
/-- `UInt8.ofNat 67` is the byte `67`. -/
@[arun_simps] theorem uint8_ofNat_67 : UInt8.ofNat 67 = 67 := rfl
/-- `UInt8.ofNat 68` is the byte `68`. -/
@[arun_simps] theorem uint8_ofNat_68 : UInt8.ofNat 68 = 68 := rfl
/-- `UInt8.ofNat 69` is the byte `69`. -/
@[arun_simps] theorem uint8_ofNat_69 : UInt8.ofNat 69 = 69 := rfl
/-- `UInt8.ofNat 70` is the byte `70`. -/
@[arun_simps] theorem uint8_ofNat_70 : UInt8.ofNat 70 = 70 := rfl
/-- `UInt8.ofNat 71` is the byte `71`. -/
@[arun_simps] theorem uint8_ofNat_71 : UInt8.ofNat 71 = 71 := rfl
/-- `UInt8.ofNat 72` is the byte `72`. -/
@[arun_simps] theorem uint8_ofNat_72 : UInt8.ofNat 72 = 72 := rfl
/-- `UInt8.ofNat 73` is the byte `73`. -/
@[arun_simps] theorem uint8_ofNat_73 : UInt8.ofNat 73 = 73 := rfl
/-- `UInt8.ofNat 74` is the byte `74`. -/
@[arun_simps] theorem uint8_ofNat_74 : UInt8.ofNat 74 = 74 := rfl
/-- `UInt8.ofNat 75` is the byte `75`. -/
@[arun_simps] theorem uint8_ofNat_75 : UInt8.ofNat 75 = 75 := rfl

/-! ## Ground numbers -/

/-- `-1` encodes as `[0x81]`. -/
@[arun_simps] theorem encode_neg1 : ScriptNum.encode (-1) = [0x81] := by decide +kernel
/-- `1` encodes as `[1]`. -/
@[arun_simps] theorem encode_1 : ScriptNum.encode 1 = [1] := by decide +kernel
/-- `2` encodes as `[2]`. -/
@[arun_simps] theorem encode_2 : ScriptNum.encode 2 = [2] := by decide +kernel
/-- `3` encodes as `[3]`. -/
@[arun_simps] theorem encode_3 : ScriptNum.encode 3 = [3] := by decide +kernel
/-- `4` encodes as `[4]`. -/
@[arun_simps] theorem encode_4 : ScriptNum.encode 4 = [4] := by decide +kernel
/-- `5` encodes as `[5]`. -/
@[arun_simps] theorem encode_5 : ScriptNum.encode 5 = [5] := by decide +kernel
/-- `6` encodes as `[6]`. -/
@[arun_simps] theorem encode_6 : ScriptNum.encode 6 = [6] := by decide +kernel
/-- `7` encodes as `[7]`. -/
@[arun_simps] theorem encode_7 : ScriptNum.encode 7 = [7] := by decide +kernel
/-- `8` encodes as `[8]`. -/
@[arun_simps] theorem encode_8 : ScriptNum.encode 8 = [8] := by decide +kernel
/-- `9` encodes as `[9]`. -/
@[arun_simps] theorem encode_9 : ScriptNum.encode 9 = [9] := by decide +kernel
/-- `10` encodes as `[10]`. -/
@[arun_simps] theorem encode_10 : ScriptNum.encode 10 = [10] := by decide +kernel
/-- `11` encodes as `[11]`. -/
@[arun_simps] theorem encode_11 : ScriptNum.encode 11 = [11] := by decide +kernel
/-- `12` encodes as `[12]`. -/
@[arun_simps] theorem encode_12 : ScriptNum.encode 12 = [12] := by decide +kernel
/-- `13` encodes as `[13]`. -/
@[arun_simps] theorem encode_13 : ScriptNum.encode 13 = [13] := by decide +kernel
/-- `14` encodes as `[14]`. -/
@[arun_simps] theorem encode_14 : ScriptNum.encode 14 = [14] := by decide +kernel
/-- `15` encodes as `[15]`. -/
@[arun_simps] theorem encode_15 : ScriptNum.encode 15 = [15] := by decide +kernel
/-- `16` encodes as `[16]`. -/
@[arun_simps] theorem encode_16 : ScriptNum.encode 16 = [16] := by decide +kernel
/-- `0x10800` encodes as `[0x00, 0x08, 0x01]`. -/
@[arun_simps] theorem encode_selInputAmount :
    ScriptNum.encode selInputAmount = [0x00, 0x08, 0x01] := by decide +kernel
/-- `0x4300` encodes as `[0x00, 0x43]`. -/
@[arun_simps] theorem encode_selOutputSingle :
    ScriptNum.encode selOutputSingle = [0x00, 0x43] := by decide +kernel
/-- The minimal read of `[]` is `0`. -/
@[arun_simps] theorem read_nil (r : Bool) : ScriptNum.read r 4 [] = some 0 := by
  cases r <;> decide
/-- The minimal read of `[0x81]` is `-1`. -/
@[arun_simps] theorem read_neg1 (r : Bool) : ScriptNum.read r 4 [0x81] = some (-1) := by
  cases r <;> decide
/-- The minimal read of `[0x00, 0x08, 0x01]` is `0x10800`. -/
@[arun_simps] theorem read_selInputAmount (r : Bool) :
    ScriptNum.read r 4 [0x00, 0x08, 0x01] = some selInputAmount := by
  cases r <;> decide +kernel
/-- The minimal read of `[0x00, 0x43]` is `0x4300`. -/
@[arun_simps] theorem read_selOutputSingle (r : Bool) :
    ScriptNum.read r 4 [0x00, 0x43] = some selOutputSingle := by
  cases r <;> decide +kernel
/-- The read of `[1]` is `1`. -/
@[arun_simps] theorem read_1 (r : Bool) : ScriptNum.read r 4 [1] = some 1 := by
  cases r <;> decide
/-- The read of `[2]` is `2`. -/
@[arun_simps] theorem read_2 (r : Bool) : ScriptNum.read r 4 [2] = some 2 := by
  cases r <;> decide
/-- The read of `[3]` is `3`. -/
@[arun_simps] theorem read_3 (r : Bool) : ScriptNum.read r 4 [3] = some 3 := by
  cases r <;> decide
/-- The read of `[4]` is `4`. -/
@[arun_simps] theorem read_4 (r : Bool) : ScriptNum.read r 4 [4] = some 4 := by
  cases r <;> decide
/-- The read of `[5]` is `5`. -/
@[arun_simps] theorem read_5 (r : Bool) : ScriptNum.read r 4 [5] = some 5 := by
  cases r <;> decide
/-- The read of `[6]` is `6`. -/
@[arun_simps] theorem read_6 (r : Bool) : ScriptNum.read r 4 [6] = some 6 := by
  cases r <;> decide
/-- The read of `[7]` is `7`. -/
@[arun_simps] theorem read_7 (r : Bool) : ScriptNum.read r 4 [7] = some 7 := by
  cases r <;> decide
/-- The read of `[8]` is `8`. -/
@[arun_simps] theorem read_8 (r : Bool) : ScriptNum.read r 4 [8] = some 8 := by
  cases r <;> decide
/-- The read of `[9]` is `9`. -/
@[arun_simps] theorem read_9 (r : Bool) : ScriptNum.read r 4 [9] = some 9 := by
  cases r <;> decide
/-- The read of `[10]` is `10`. -/
@[arun_simps] theorem read_10 (r : Bool) : ScriptNum.read r 4 [10] = some 10 := by
  cases r <;> decide
/-- The read of `[11]` is `11`. -/
@[arun_simps] theorem read_11 (r : Bool) : ScriptNum.read r 4 [11] = some 11 := by
  cases r <;> decide
/-- The read of `[12]` is `12`. -/
@[arun_simps] theorem read_12 (r : Bool) : ScriptNum.read r 4 [12] = some 12 := by
  cases r <;> decide
/-- The read of `[13]` is `13`. -/
@[arun_simps] theorem read_13 (r : Bool) : ScriptNum.read r 4 [13] = some 13 := by
  cases r <;> decide
/-- The read of `[14]` is `14`. -/
@[arun_simps] theorem read_14 (r : Bool) : ScriptNum.read r 4 [14] = some 14 := by
  cases r <;> decide
/-- The read of `[15]` is `15`. -/
@[arun_simps] theorem read_15 (r : Bool) : ScriptNum.read r 4 [15] = some 15 := by
  cases r <;> decide
/-- The read of `[16]` is `16`. -/
@[arun_simps] theorem read_16 (r : Bool) : ScriptNum.read r 4 [16] = some 16 := by
  cases r <;> decide
/-- Mode `-1` is the input check. -/
@[arun_simps] theorem ofInt_neg1 : CcvMode.ofInt (-1) = some .checkInput := rfl
/-- Mode `0` is the default amount semantic. -/
@[arun_simps] theorem ofInt_0 : CcvMode.ofInt 0 = some .default := rfl
/-- Mode `1` ignores amounts. -/
@[arun_simps] theorem ofInt_1 : CcvMode.ofInt 1 = some .ignore := rfl
/-- Mode `2` is the deduct amount semantic. -/
@[arun_simps] theorem ofInt_2 : CcvMode.ofInt 2 = some .deduct := rfl

end LeanScript.Bytes
