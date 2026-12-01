import Txscript.Tokenizer.Table
import Txscript.Tokenizer.State

/-!
  # The opcode table's initialisation

  The fork declares the opcode table as one composite literal,
  `var opcodeArray = [256]opcode{K: {K, "NAME", LEN}, ...}`, listing all 256
  keys, and `tokenizer.go`'s `init` stores `&opcodeArray` in
  `opcodeArrayRef`. `generate_txscript.py` writes that initialisation into
  its translated copy of the module as `spendPathOpcodeInit`: one assignment
  `opcodeArray[K] = opcode{K, "NAME", LEN}` per keyed element, key and
  element copied verbatim in the literal's order, then the `opcodeArrayRef`
  store. On the zero-valued variable the assignments leave the same array as
  the literal.

  The translated body is 256 statements of one shape. `entryStmt` is that
  shape, with the key, name and length expression as parameters, and
  `wpEntryStmt` its triple, proved once. `opcodeEntries` lists the 256
  parameters; `spendPathOpcodeInit_impl` checks by `rfl` that the
  translated body is `entryStmts opcodeEntries opcodeRefStmt`. The triple of
  the whole body (`wpTxscriptOpcodeInit`) follows by induction on the list,
  without stepping the 256 statements symbolically, and its final array is
  compared with `opcodeTableVal` by `decide` on the list of field values.
  This replaces the transcribed hypothesis: the `length` metadata of
  `Table.lean` (`opcodeLengths`) is now checked against the translated
  literal.

  Checked claims:
  * `wpEntryStmt`: one statement `opcodeArray[k] = opcode{k, nm, len}`
    stores `opcode.mk (W8 k) nm len` at entry `k`, then runs the rest.
  * `subst_entryStmt`, `subst_opcodeRefStmt`: the statements do not mention
    the variable the preceding statement binds.
  * `spendPathOpcodeInit_impl`: the translated body is the 256 statements of
    `opcodeEntries`, then the `opcodeArrayRef` store.
  * `wpEntryStmts`: the statements of a list of entries, on an array
    points-to, update it entry by entry.
  * `opcodeEntries_table`: the array the 256 statements leave, from the zero
    array, is `opcodeTableVal` for the entries' names.
  * `wpTxscriptOpcodeInit`: from the zero-valued `opcodeArray` and
    `opcodeArrayRef`, `spendPathOpcodeInit()` returns with `isOpcodeTable`
    for the address of `opcodeArray`, read-only.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptInit

/-- The expression of an entry's `length` in the translated literal: a
`W64` literal, or the negation of an untyped constant converted to `int`
(`-1`, `-2`, `-4` for the three `OP_PUSHDATA`s). -/
noncomputable def lenExpr [GooseExts] [GoGlobalContext] : w64 ⊕ Int → Expr
  | .inl w => Val #w
  | .inr n => App (Val (GoInstruction (Convert go.untypedInt go.int)))
      (App (Val (GoInstruction (GoUnOp GoNeg go.untypedInt))) (Val #n))

/-- The `length` value an entry's expression evaluates to. -/
noncomputable def lenVal : w64 ⊕ Int → w64
  | .inl w => w
  | .inr n => W64 (-n)

open txscript.v2 in
/-- One statement of the translated `spendPathOpcodeInit`,
`opcodeArray[k] = opcode{k, nm, len}`, Goose's translation copied with the
key, the name and the length expression as parameters, followed by the rest
of the body `rest`. -/
noncomputable def entryStmt [GooseExts] [GoGlobalContext] (k : Int) (nm : GoString)
    (len : w64 ⊕ Int) (rest : Expr) : Expr :=
  Let "$r0" (Let "$v0" (App (Val (GoInstruction (Convert go.untypedInt go.byte))) (Val #k))
  (Let "$v1" (Val #nm)
  (Let "$v2" (lenExpr len)
  (App (Val (GoInstruction (CompositeLiteral opcode.ty)))
    (LiteralValue [(KeyedElement none (ElementExpression go.byte (Var "$v0"))),
      (KeyedElement none (ElementExpression go.string (Var "$v1"))),
      (KeyedElement none (ElementExpression go.int (Var "$v2")))])))))
  (App (App (Val exceptionSeq) (Lam BAnon rest))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore opcode.ty)))
    (Pair (App (Val (GoInstruction (IndexRef (go.GoType.ArrayType 256 opcode.ty))))
      (Pair (App (Val (GoInstruction (GlobalVarAddr opcodeArray))) (Val #()))
        (App (Val (GoInstruction (Convert go.untypedInt go.int))) (Val #k))))
      (Var "$r0")))))

/-- The statements of the entries `es`, in order, followed by `tail`. -/
noncomputable def entryStmts [GooseExts] [GoGlobalContext] :
    List (Int × GoString × (w64 ⊕ Int)) → Expr → Expr
  | [], tail => tail
  | (k, nm, len) :: es, tail => entryStmt k nm len (entryStmts es tail)

open txscript.v2 in
/-- The last statement of the translated `spendPathOpcodeInit`,
`opcodeArrayRef = &opcodeArray`. -/
noncomputable def opcodeRefStmt [GooseExts] [GoGlobalContext] : Expr :=
  Let "$r0" (App (Val (GoInstruction (GlobalVarAddr opcodeArray))) (Val #()))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore (go.GoType.PointerType (go.GoType.ArrayType 256 opcode.ty)))))
    (Pair (App (Val (GoInstruction (GlobalVarAddr opcodeArrayRef))) (Val #())) (Var "$r0"))))

/-- The key, name and length expression of each statement of the translated
`spendPathOpcodeInit`, in order (the order of the fork's literal). -/
noncomputable def opcodeEntries : List (Int × GoString × (w64 ⊕ Int)) := [
  (0, go!"OP_0", .inl (W64 1)),
  (1, go!"OP_DATA_1", .inl (W64 2)),
  (2, go!"OP_DATA_2", .inl (W64 3)),
  (3, go!"OP_DATA_3", .inl (W64 4)),
  (4, go!"OP_DATA_4", .inl (W64 5)),
  (5, go!"OP_DATA_5", .inl (W64 6)),
  (6, go!"OP_DATA_6", .inl (W64 7)),
  (7, go!"OP_DATA_7", .inl (W64 8)),
  (8, go!"OP_DATA_8", .inl (W64 9)),
  (9, go!"OP_DATA_9", .inl (W64 10)),
  (10, go!"OP_DATA_10", .inl (W64 11)),
  (11, go!"OP_DATA_11", .inl (W64 12)),
  (12, go!"OP_DATA_12", .inl (W64 13)),
  (13, go!"OP_DATA_13", .inl (W64 14)),
  (14, go!"OP_DATA_14", .inl (W64 15)),
  (15, go!"OP_DATA_15", .inl (W64 16)),
  (16, go!"OP_DATA_16", .inl (W64 17)),
  (17, go!"OP_DATA_17", .inl (W64 18)),
  (18, go!"OP_DATA_18", .inl (W64 19)),
  (19, go!"OP_DATA_19", .inl (W64 20)),
  (20, go!"OP_DATA_20", .inl (W64 21)),
  (21, go!"OP_DATA_21", .inl (W64 22)),
  (22, go!"OP_DATA_22", .inl (W64 23)),
  (23, go!"OP_DATA_23", .inl (W64 24)),
  (24, go!"OP_DATA_24", .inl (W64 25)),
  (25, go!"OP_DATA_25", .inl (W64 26)),
  (26, go!"OP_DATA_26", .inl (W64 27)),
  (27, go!"OP_DATA_27", .inl (W64 28)),
  (28, go!"OP_DATA_28", .inl (W64 29)),
  (29, go!"OP_DATA_29", .inl (W64 30)),
  (30, go!"OP_DATA_30", .inl (W64 31)),
  (31, go!"OP_DATA_31", .inl (W64 32)),
  (32, go!"OP_DATA_32", .inl (W64 33)),
  (33, go!"OP_DATA_33", .inl (W64 34)),
  (34, go!"OP_DATA_34", .inl (W64 35)),
  (35, go!"OP_DATA_35", .inl (W64 36)),
  (36, go!"OP_DATA_36", .inl (W64 37)),
  (37, go!"OP_DATA_37", .inl (W64 38)),
  (38, go!"OP_DATA_38", .inl (W64 39)),
  (39, go!"OP_DATA_39", .inl (W64 40)),
  (40, go!"OP_DATA_40", .inl (W64 41)),
  (41, go!"OP_DATA_41", .inl (W64 42)),
  (42, go!"OP_DATA_42", .inl (W64 43)),
  (43, go!"OP_DATA_43", .inl (W64 44)),
  (44, go!"OP_DATA_44", .inl (W64 45)),
  (45, go!"OP_DATA_45", .inl (W64 46)),
  (46, go!"OP_DATA_46", .inl (W64 47)),
  (47, go!"OP_DATA_47", .inl (W64 48)),
  (48, go!"OP_DATA_48", .inl (W64 49)),
  (49, go!"OP_DATA_49", .inl (W64 50)),
  (50, go!"OP_DATA_50", .inl (W64 51)),
  (51, go!"OP_DATA_51", .inl (W64 52)),
  (52, go!"OP_DATA_52", .inl (W64 53)),
  (53, go!"OP_DATA_53", .inl (W64 54)),
  (54, go!"OP_DATA_54", .inl (W64 55)),
  (55, go!"OP_DATA_55", .inl (W64 56)),
  (56, go!"OP_DATA_56", .inl (W64 57)),
  (57, go!"OP_DATA_57", .inl (W64 58)),
  (58, go!"OP_DATA_58", .inl (W64 59)),
  (59, go!"OP_DATA_59", .inl (W64 60)),
  (60, go!"OP_DATA_60", .inl (W64 61)),
  (61, go!"OP_DATA_61", .inl (W64 62)),
  (62, go!"OP_DATA_62", .inl (W64 63)),
  (63, go!"OP_DATA_63", .inl (W64 64)),
  (64, go!"OP_DATA_64", .inl (W64 65)),
  (65, go!"OP_DATA_65", .inl (W64 66)),
  (66, go!"OP_DATA_66", .inl (W64 67)),
  (67, go!"OP_DATA_67", .inl (W64 68)),
  (68, go!"OP_DATA_68", .inl (W64 69)),
  (69, go!"OP_DATA_69", .inl (W64 70)),
  (70, go!"OP_DATA_70", .inl (W64 71)),
  (71, go!"OP_DATA_71", .inl (W64 72)),
  (72, go!"OP_DATA_72", .inl (W64 73)),
  (73, go!"OP_DATA_73", .inl (W64 74)),
  (74, go!"OP_DATA_74", .inl (W64 75)),
  (75, go!"OP_DATA_75", .inl (W64 76)),
  (76, go!"OP_PUSHDATA1", .inr 1),
  (77, go!"OP_PUSHDATA2", .inr 2),
  (78, go!"OP_PUSHDATA4", .inr 4),
  (79, go!"OP_1NEGATE", .inl (W64 1)),
  (80, go!"OP_RESERVED", .inl (W64 1)),
  (81, go!"OP_1", .inl (W64 1)),
  (82, go!"OP_2", .inl (W64 1)),
  (83, go!"OP_3", .inl (W64 1)),
  (84, go!"OP_4", .inl (W64 1)),
  (85, go!"OP_5", .inl (W64 1)),
  (86, go!"OP_6", .inl (W64 1)),
  (87, go!"OP_7", .inl (W64 1)),
  (88, go!"OP_8", .inl (W64 1)),
  (89, go!"OP_9", .inl (W64 1)),
  (90, go!"OP_10", .inl (W64 1)),
  (91, go!"OP_11", .inl (W64 1)),
  (92, go!"OP_12", .inl (W64 1)),
  (93, go!"OP_13", .inl (W64 1)),
  (94, go!"OP_14", .inl (W64 1)),
  (95, go!"OP_15", .inl (W64 1)),
  (96, go!"OP_16", .inl (W64 1)),
  (97, go!"OP_NOP", .inl (W64 1)),
  (98, go!"OP_VER", .inl (W64 1)),
  (99, go!"OP_IF", .inl (W64 1)),
  (100, go!"OP_NOTIF", .inl (W64 1)),
  (101, go!"OP_VERIF", .inl (W64 1)),
  (102, go!"OP_VERNOTIF", .inl (W64 1)),
  (103, go!"OP_ELSE", .inl (W64 1)),
  (104, go!"OP_ENDIF", .inl (W64 1)),
  (105, go!"OP_VERIFY", .inl (W64 1)),
  (106, go!"OP_RETURN", .inl (W64 1)),
  (177, go!"OP_CHECKLOCKTIMEVERIFY", .inl (W64 1)),
  (178, go!"OP_CHECKSEQUENCEVERIFY", .inl (W64 1)),
  (107, go!"OP_TOALTSTACK", .inl (W64 1)),
  (108, go!"OP_FROMALTSTACK", .inl (W64 1)),
  (109, go!"OP_2DROP", .inl (W64 1)),
  (110, go!"OP_2DUP", .inl (W64 1)),
  (111, go!"OP_3DUP", .inl (W64 1)),
  (112, go!"OP_2OVER", .inl (W64 1)),
  (113, go!"OP_2ROT", .inl (W64 1)),
  (114, go!"OP_2SWAP", .inl (W64 1)),
  (115, go!"OP_IFDUP", .inl (W64 1)),
  (116, go!"OP_DEPTH", .inl (W64 1)),
  (117, go!"OP_DROP", .inl (W64 1)),
  (118, go!"OP_DUP", .inl (W64 1)),
  (119, go!"OP_NIP", .inl (W64 1)),
  (120, go!"OP_OVER", .inl (W64 1)),
  (121, go!"OP_PICK", .inl (W64 1)),
  (122, go!"OP_ROLL", .inl (W64 1)),
  (123, go!"OP_ROT", .inl (W64 1)),
  (124, go!"OP_SWAP", .inl (W64 1)),
  (125, go!"OP_TUCK", .inl (W64 1)),
  (126, go!"OP_CAT", .inl (W64 1)),
  (127, go!"OP_SUBSTR", .inl (W64 1)),
  (128, go!"OP_LEFT", .inl (W64 1)),
  (129, go!"OP_RIGHT", .inl (W64 1)),
  (130, go!"OP_SIZE", .inl (W64 1)),
  (131, go!"OP_INVERT", .inl (W64 1)),
  (132, go!"OP_AND", .inl (W64 1)),
  (133, go!"OP_OR", .inl (W64 1)),
  (134, go!"OP_XOR", .inl (W64 1)),
  (135, go!"OP_EQUAL", .inl (W64 1)),
  (136, go!"OP_EQUALVERIFY", .inl (W64 1)),
  (137, go!"OP_RESERVED1", .inl (W64 1)),
  (138, go!"OP_RESERVED2", .inl (W64 1)),
  (139, go!"OP_1ADD", .inl (W64 1)),
  (140, go!"OP_1SUB", .inl (W64 1)),
  (141, go!"OP_2MUL", .inl (W64 1)),
  (142, go!"OP_2DIV", .inl (W64 1)),
  (143, go!"OP_NEGATE", .inl (W64 1)),
  (144, go!"OP_ABS", .inl (W64 1)),
  (145, go!"OP_NOT", .inl (W64 1)),
  (146, go!"OP_0NOTEQUAL", .inl (W64 1)),
  (147, go!"OP_ADD", .inl (W64 1)),
  (148, go!"OP_SUB", .inl (W64 1)),
  (149, go!"OP_MUL", .inl (W64 1)),
  (150, go!"OP_DIV", .inl (W64 1)),
  (151, go!"OP_MOD", .inl (W64 1)),
  (152, go!"OP_LSHIFT", .inl (W64 1)),
  (153, go!"OP_RSHIFT", .inl (W64 1)),
  (154, go!"OP_BOOLAND", .inl (W64 1)),
  (155, go!"OP_BOOLOR", .inl (W64 1)),
  (156, go!"OP_NUMEQUAL", .inl (W64 1)),
  (157, go!"OP_NUMEQUALVERIFY", .inl (W64 1)),
  (158, go!"OP_NUMNOTEQUAL", .inl (W64 1)),
  (159, go!"OP_LESSTHAN", .inl (W64 1)),
  (160, go!"OP_GREATERTHAN", .inl (W64 1)),
  (161, go!"OP_LESSTHANOREQUAL", .inl (W64 1)),
  (162, go!"OP_GREATERTHANOREQUAL", .inl (W64 1)),
  (163, go!"OP_MIN", .inl (W64 1)),
  (164, go!"OP_MAX", .inl (W64 1)),
  (165, go!"OP_WITHIN", .inl (W64 1)),
  (166, go!"OP_RIPEMD160", .inl (W64 1)),
  (167, go!"OP_SHA1", .inl (W64 1)),
  (168, go!"OP_SHA256", .inl (W64 1)),
  (169, go!"OP_HASH160", .inl (W64 1)),
  (170, go!"OP_HASH256", .inl (W64 1)),
  (171, go!"OP_CODESEPARATOR", .inl (W64 1)),
  (172, go!"OP_CHECKSIG", .inl (W64 1)),
  (173, go!"OP_CHECKSIGVERIFY", .inl (W64 1)),
  (174, go!"OP_CHECKMULTISIG", .inl (W64 1)),
  (175, go!"OP_CHECKMULTISIGVERIFY", .inl (W64 1)),
  (186, go!"OP_CHECKSIGADD", .inl (W64 1)),
  (176, go!"OP_NOP1", .inl (W64 1)),
  (179, go!"OP_NOP4", .inl (W64 1)),
  (180, go!"OP_NOP5", .inl (W64 1)),
  (181, go!"OP_NOP6", .inl (W64 1)),
  (182, go!"OP_NOP7", .inl (W64 1)),
  (183, go!"OP_NOP8", .inl (W64 1)),
  (184, go!"OP_NOP9", .inl (W64 1)),
  (185, go!"OP_NOP10", .inl (W64 1)),
  (187, go!"OP_UNKNOWN187", .inl (W64 1)),
  (188, go!"OP_UNKNOWN188", .inl (W64 1)),
  (189, go!"OP_UNKNOWN189", .inl (W64 1)),
  (190, go!"OP_UNKNOWN190", .inl (W64 1)),
  (191, go!"OP_UNKNOWN191", .inl (W64 1)),
  (192, go!"OP_UNKNOWN192", .inl (W64 1)),
  (193, go!"OP_UNKNOWN193", .inl (W64 1)),
  (194, go!"OP_UNKNOWN194", .inl (W64 1)),
  (195, go!"OP_UNKNOWN195", .inl (W64 1)),
  (196, go!"OP_UNKNOWN196", .inl (W64 1)),
  (197, go!"OP_UNKNOWN197", .inl (W64 1)),
  (198, go!"OP_UNKNOWN198", .inl (W64 1)),
  (199, go!"OP_UNKNOWN199", .inl (W64 1)),
  (200, go!"OP_UNKNOWN200", .inl (W64 1)),
  (201, go!"OP_UNKNOWN201", .inl (W64 1)),
  (202, go!"OP_UNKNOWN202", .inl (W64 1)),
  (203, go!"OP_UNKNOWN203", .inl (W64 1)),
  (204, go!"OP_UNKNOWN204", .inl (W64 1)),
  (205, go!"OP_UNKNOWN205", .inl (W64 1)),
  (206, go!"OP_UNKNOWN206", .inl (W64 1)),
  (207, go!"OP_UNKNOWN207", .inl (W64 1)),
  (208, go!"OP_UNKNOWN208", .inl (W64 1)),
  (209, go!"OP_UNKNOWN209", .inl (W64 1)),
  (210, go!"OP_UNKNOWN210", .inl (W64 1)),
  (211, go!"OP_UNKNOWN211", .inl (W64 1)),
  (212, go!"OP_UNKNOWN212", .inl (W64 1)),
  (213, go!"OP_UNKNOWN213", .inl (W64 1)),
  (214, go!"OP_UNKNOWN214", .inl (W64 1)),
  (215, go!"OP_UNKNOWN215", .inl (W64 1)),
  (216, go!"OP_UNKNOWN216", .inl (W64 1)),
  (217, go!"OP_UNKNOWN217", .inl (W64 1)),
  (218, go!"OP_UNKNOWN218", .inl (W64 1)),
  (219, go!"OP_UNKNOWN219", .inl (W64 1)),
  (220, go!"OP_UNKNOWN220", .inl (W64 1)),
  (221, go!"OP_UNKNOWN221", .inl (W64 1)),
  (222, go!"OP_UNKNOWN222", .inl (W64 1)),
  (223, go!"OP_UNKNOWN223", .inl (W64 1)),
  (224, go!"OP_UNKNOWN224", .inl (W64 1)),
  (225, go!"OP_UNKNOWN225", .inl (W64 1)),
  (226, go!"OP_UNKNOWN226", .inl (W64 1)),
  (227, go!"OP_UNKNOWN227", .inl (W64 1)),
  (228, go!"OP_UNKNOWN228", .inl (W64 1)),
  (229, go!"OP_UNKNOWN229", .inl (W64 1)),
  (230, go!"OP_UNKNOWN230", .inl (W64 1)),
  (231, go!"OP_UNKNOWN231", .inl (W64 1)),
  (232, go!"OP_UNKNOWN232", .inl (W64 1)),
  (233, go!"OP_UNKNOWN233", .inl (W64 1)),
  (234, go!"OP_UNKNOWN234", .inl (W64 1)),
  (235, go!"OP_UNKNOWN235", .inl (W64 1)),
  (236, go!"OP_UNKNOWN236", .inl (W64 1)),
  (237, go!"OP_UNKNOWN237", .inl (W64 1)),
  (238, go!"OP_UNKNOWN238", .inl (W64 1)),
  (239, go!"OP_UNKNOWN239", .inl (W64 1)),
  (240, go!"OP_UNKNOWN240", .inl (W64 1)),
  (241, go!"OP_UNKNOWN241", .inl (W64 1)),
  (242, go!"OP_UNKNOWN242", .inl (W64 1)),
  (243, go!"OP_UNKNOWN243", .inl (W64 1)),
  (244, go!"OP_UNKNOWN244", .inl (W64 1)),
  (245, go!"OP_UNKNOWN245", .inl (W64 1)),
  (246, go!"OP_UNKNOWN246", .inl (W64 1)),
  (247, go!"OP_UNKNOWN247", .inl (W64 1)),
  (248, go!"OP_UNKNOWN248", .inl (W64 1)),
  (249, go!"OP_UNKNOWN249", .inl (W64 1)),
  (250, go!"OP_SMALLINTEGER", .inl (W64 1)),
  (251, go!"OP_PUBKEYS", .inl (W64 1)),
  (252, go!"OP_UNKNOWN252", .inl (W64 1)),
  (253, go!"OP_PUBKEYHASH", .inl (W64 1)),
  (254, go!"OP_PUBKEY", .inl (W64 1)),
  (255, go!"OP_INVALIDOPCODE", .inl (W64 1))
]

section
variable [GooseExts] [GoGlobalContext]

set_option maxRecDepth 100000 in
/-- The translated body of `spendPathOpcodeInit` is the statements of
`opcodeEntries`, then the `opcodeArrayRef` store. -/
theorem spendPathOpcodeInit_impl :
    txscript.v2.spendPathOpcodeInit.impl =
      LamV BAnon (Seq (App (Val exceptionDo) (entryStmts opcodeEntries opcodeRefStmt))
        (Val #())) := rfl

/-- A statement does not mention `$r0` free: it binds it before use. -/
theorem subst_entryStmt (v : val) (k : Int) (nm : GoString) (len : w64 ⊕ Int) (rest : Expr) :
    subst "$r0" v (entryStmt k nm len rest) = entryStmt k nm len rest := by
  cases len <;> simp [entryStmt, lenExpr, subst, substKeyedElements, substKeyedElement,
    substOptKey, substElement]

/-- The `opcodeArrayRef` store does not mention `$r0` free. -/
theorem subst_opcodeRefStmt (v : val) : subst "$r0" v opcodeRefStmt = opcodeRefStmt := by
  simp [opcodeRefStmt, subst]

/-- The statements of any entries, followed by the `opcodeArrayRef` store,
do not mention `$r0` free. -/
theorem subst_entryStmts (v : val) (es : List (Int × GoString × (w64 ⊕ Int))) :
    subst "$r0" v (entryStmts es opcodeRefStmt) = entryStmts es opcodeRefStmt := by
  cases es with
  | nil => exact subst_opcodeRefStmt v
  | cons e es => obtain ⟨k, nm, len⟩ := e; exact subst_entryStmt v k nm len _

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.opcode.TypeAssumptions]

/-- **One statement.** If entry `k` (`0 ≤ k < 256`) of `opcodeArray` is
owned, `opcodeArray[k] = opcode{k, nm, len}` stores
`opcode.mk (W8 k) nm (lenVal len)` there and runs the rest of the body,
which does not mention `$r0`. -/
theorem wpEntryStmt (k : Int) (hk : 0 ≤ k ∧ k < 256) (nm : GoString) (len : w64 ⊕ Int)
    (rest : Expr) (hrest : ∀ v, subst "$r0" v rest = rest) (v₀ : txscript.v2.opcode)
    (Φ : val → IProp GF) :
    (arrayIndexRef txscript.v2.opcode k (globalAddr txscript.v2.opcodeArray) ↦ v₀ ∗
      (arrayIndexRef txscript.v2.opcode k (globalAddr txscript.v2.opcodeArray) ↦
        txscript.v2.opcode.mk (W8 k) nm (lenVal len) -∗
        WP (App (Val exceptionDo) rest) {{ Φ }}) : IProp GF) ⊢
      WP (App (Val exceptionDo) (entryStmt k nm len rest)) {{ Φ }} := by
  iintro ⟨H, HΦ⟩
  have hz : sint.Z (W64 k) = k := by
    obtain ⟨h0, h1⟩ := hk
    simp only [W64, sint.Z]
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  cases len <;> unfold entryStmt lenExpr lenVal <;> wp_auto <;> rw [hrest, hz] <;>
    simp only [hk, and_self, ↓reduceIte] <;> wp_auto <;> iapply HΦ $$ H

/-- The value statement `(k, nm, len)` stores. -/
noncomputable def entryVal (e : Int × GoString × (w64 ⊕ Int)) : txscript.v2.opcode :=
  txscript.v2.opcode.mk (W8 e.1) e.2.1 (lenVal e.2.2)

/-- The array the statements of `es` leave from `a`: each entry's value
stored at its key, in order. -/
noncomputable def applyEntries (a : List txscript.v2.opcode)
    (es : List (Int × GoString × (w64 ⊕ Int))) : List txscript.v2.opcode :=
  es.foldl (fun a e => a.set e.1.toNat (entryVal e)) a

/-- **The statements of a list of entries.** If `opcodeArray` holds a
256-entry array `a`, the statements of `es` (keys in range) store each
entry's value at its key, then run `tail`, which does not mention `$r0`. -/
theorem wpEntryStmts (es : List (Int × GoString × (w64 ⊕ Int)))
    (hes : ∀ e ∈ es, 0 ≤ e.1 ∧ e.1 < 256) (tail : Expr)
    (htail : ∀ v, subst "$r0" v tail = tail) (a : List txscript.v2.opcode)
    (ha : a.length = 256) (Φ : val → IProp GF) :
    (globalAddr txscript.v2.opcodeArray ↦ (array.mk 256 a : GoArray txscript.v2.opcode 256) ∗
      (globalAddr txscript.v2.opcodeArray ↦
          (array.mk 256 (applyEntries a es) : GoArray txscript.v2.opcode 256) -∗
        WP (App (Val exceptionDo) tail) {{ Φ }}) : IProp GF) ⊢
      WP (App (Val exceptionDo) (entryStmts es tail)) {{ Φ }} := by
  induction es generalizing a with
  | nil =>
    simp only [applyEntries, List.foldl_nil, entryStmts]
    iintro ⟨H, HΦ⟩; iapply HΦ $$ H
  | cons e es ih =>
    obtain ⟨k, nm, len⟩ := e
    have hk := hes _ List.mem_cons_self
    have hes' : ∀ e ∈ es, 0 ≤ e.1 ∧ e.1 < 256 := fun e h => hes e (List.mem_cons_of_mem _ h)
    have hlt : k.toNat < a.length := by rw [ha]; omega
    have happ : applyEntries a ((k, nm, len) :: es) =
        applyEntries (a.set k.toNat (entryVal (k, nm, len))) es := rfl
    rw [happ, entryStmts]
    iintro ⟨H, HΦ⟩
    icases array_acc _ k _ 256 (array.mk 256 a : GoArray txscript.v2.opcode 256) a[k.toNat]
      hk.1 (List.getElem?_eq_getElem hlt) $$ H with ⟨He, Hrest⟩
    have hrest : ∀ v, subst "$r0" v (entryStmts es tail) = entryStmts es tail := by
      intro v
      cases es with
      | nil => exact htail v
      | cons e es => obtain ⟨k', nm', len'⟩ := e; exact subst_entryStmt v k' nm' len' _
    iapply wpEntryStmt k hk nm len (entryStmts es tail) hrest a[k.toNat]
    iframe He
    iintro He
    ihave H := Hrest $$ %(entryVal (k, nm, len)) [He]
    · unfold entryVal; iexact He
    iapply ih hes' (a.set k.toNat (entryVal (k, nm, len))) (by rw [List.length_set, ha])
    iframe H
    iexact HΦ


/-- The name `spendPathOpcodeInit` stores at entry `i`: that of the entry of
`opcodeEntries` with key `i`. -/
noncomputable def opcodeNames (i : Nat) : GoString :=
  ((opcodeEntries.find? (fun e => e.1 == (i : Int))).map (·.2.1)).getD []

/-- Every key of `opcodeEntries` is in `[0, 256)`. -/
theorem opcodeEntries_keys : ∀ e ∈ opcodeEntries, 0 ≤ e.1 ∧ e.1 < 256 := by
  decide +kernel

/-- The fields an entry's statement stores, as a tuple. -/
noncomputable def entryFields (e : Int × GoString × (w64 ⊕ Int)) : w8 × GoString × w64 :=
  (W8 e.1, e.2.1, lenVal e.2.2)

/-- **The table, field by field.** From the zero tuple, storing each entry's
fields at its key gives value `i`, the entry's name and `opcodeLength i` at
every `i < 256`: the keys of `opcodeEntries` are a permutation of `0..255`
and its lengths are `Table.lean`'s `opcodeLengths`. -/
theorem opcodeEntries_fields :
    opcodeEntries.foldl (fun a e => a.set e.1.toNat (entryFields e))
        (List.replicate 256 (zero_val w8, zero_val GoString, zero_val w64)) =
      (List.range 256).map fun (i : Nat) =>
        (W8 (i : Int), opcodeNames i, W64 (TxscriptTokenizer.opcodeLength i)) := by
  decide +kernel

/-- The fields of an opcode as a tuple. -/
private def fields (o : txscript.v2.opcode) : w8 × GoString × w64 :=
  (o.value', o.name', o.length')

private theorem fields_injective : Function.Injective fields := by
  intro a b h
  cases a; cases b
  simp only [fields, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1 h2 h3; rfl

private theorem map_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    ∀ {l₁ l₂ : List α}, l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l₁, b :: l₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf h.1, map_injective hf h.2]

private theorem fields_applyEntries (es : List (Int × GoString × (w64 ⊕ Int))) :
    ∀ a, (applyEntries a es).map fields =
      es.foldl (fun a e => a.set e.1.toNat (entryFields e)) (a.map fields) := by
  induction es with
  | nil => intro a; rfl
  | cons e es ih =>
    intro a
    simp only [applyEntries, List.foldl_cons] at ih ⊢
    rw [ih, List.map_set]
    rfl

omit [txscript.v2.opcode.TypeAssumptions] in
/-- **The array the 256 statements leave.** From the zero array, storing
each entry of `opcodeEntries` at its key gives the fork's opcode table
`opcodeTableVal` (value `i` and `length` `opcodeLength i` at entry `i`),
with the entries' names. -/
theorem opcodeEntries_table :
    applyEntries (List.replicate 256 (zero_val txscript.v2.opcode)) opcodeEntries =
      (TxscriptTokenizer.opcodeTableVal opcodeNames).arr := by
  apply map_injective fields_injective
  rw [fields_applyEntries, List.map_replicate]
  refine opcodeEntries_fields.trans ?_
  simp only [TxscriptTokenizer.opcodeTableVal, List.map_map]
  rfl

variable [FuncUnfold txscript.v2.spendPathOpcodeInit [] txscript.v2.spendPathOpcodeInit.impl]

/-- **The opcode table's initialisation.** From the zero-valued
`opcodeArray` and `opcodeArrayRef`, `spendPathOpcodeInit()` leaves the
fork's opcode table in `opcodeArray`, with the entries' names, and its
address in `opcodeArrayRef`. -/
theorem wpTxscriptOpcodeInit :
    {{ (globalAddr txscript.v2.opcodeArray ↦ (zero_val (GoArray txscript.v2.opcode 256)) ∗
        globalAddr txscript.v2.opcodeArrayRef ↦ (zero_val Loc) : IProp GF) }}
      (App (Val #(functions txscript.v2.spendPathOpcodeInit [])) (Val #()))
    {{ RET #(); globalAddr txscript.v2.opcodeArrayRef ↦ globalAddr txscript.v2.opcodeArray ∗
        globalAddr txscript.v2.opcodeArray ↦ TxscriptTokenizer.opcodeTableVal opcodeNames }} := by
  rw [FuncUnfold.func_unfold (f := txscript.v2.spendPathOpcodeInit) (type_args := []),
    spendPathOpcodeInit_impl]
  wp_start as ⟨Ha, Hr⟩
  wp_bind (App (Val exceptionDo) (entryStmts opcodeEntries opcodeRefStmt))
  iapply wpEntryStmts opcodeEntries opcodeEntries_keys opcodeRefStmt subst_opcodeRefStmt
    (List.replicate 256 (zero_val txscript.v2.opcode)) (List.length_replicate ..)
  have hz : (zero_val (GoArray txscript.v2.opcode 256)) =
      (array.mk 256 (List.replicate 256 (zero_val txscript.v2.opcode)) : GoArray _ 256) := rfl
  isplitl [Ha]
  · rw [← hz]; iexact Ha
  iintro Ha
  unfold opcodeRefStmt
  wp_auto
  iapply HΦ
  rw [opcodeEntries_table]
  iframe

end

end TxscriptInit
end Perennial
