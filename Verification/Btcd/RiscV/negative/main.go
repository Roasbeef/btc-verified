// Command negative checks that changes which decode successfully break the linked proofs.
package main

import (
	"encoding/binary"
	"fmt"
	"io"
	"io/fs"
	"log"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"

	"btc-verified/verification/btcd/riscv/internal/artifact"
)

const riscv = "BtcVerified/Impl/Btcd/RiscV"
const script = "BtcVerified/Script"
const namespace = "BtcVerified.Impl.Btcd.RiscV"

type edit struct {
	old, new string
}

type instruction struct {
	offset   int
	width    int
	old, new uint32
}

type control struct {
	image, symbol, digest, namespace string
	mutation                         instruction
	prerequisites                    []string
	target                           string
	edits                            []edit
	check                            string
	result                           string
}

var controls = []control{
	{
		image:     "SuccessEqual8Image",
		symbol:    artifact.Equal8Name,
		digest:    artifact.Equal8Digest,
		namespace: namespace + ".SuccessScan.Equal8",
		mutation:  instruction{12, 4, 0x0012b513, 0x00100513},
		target:    "SuccessProbeKey",
		edits: []edit{{
			"symbol_step (Equal8.entry, Equal8.image, code) 12 4 (.sltiu 10 5 1)",
			"symbol_step (Equal8.entry, Equal8.image, code) 12 4 (.addi 10 0 1)",
		}},
		check:  "change (if (readLE m (r 10) 1 - readLE m (r 11) 1).toNat < _ then _ else _) = _",
		result: "Mutated ADDI x10,x0,1 decoded. The map key equality proof failed as expected.",
	},
	{
		image:     "SuccessScanImage",
		symbol:    artifact.SuccessScanName,
		digest:    artifact.SuccessScanDigest,
		namespace: namespace + ".SuccessScan",
		mutation:  instruction{234, 2, 0x4505, 0x4501},
		target:    "SuccessScan",
		edits: []edit{{
			"symbol_step (entry, image, mapped) 234 2 (.addi 10 0 1)",
			"symbol_step (entry, image, mapped) 234 2 (.addi 10 0 0)",
		}},
		check:  "((Text.readText (by decide) mapped 240 4 (by decide)).trans (by decide))\n  exact",
		result: "Mutated C.LI x10,0 decoded. The OP_SUCCESS hit return proof failed as expected.",
	},
	{
		image:     "SuccessScanImage",
		symbol:    artifact.SuccessScanName,
		digest:    artifact.SuccessScanDigest,
		namespace: namespace + ".SuccessScan",
		mutation:  instruction{244, 2, 0x4501, 0x4505},
		target:    "SuccessScan",
		edits: []edit{{
			"symbol_step (entry, image, mapped) 244 2 (.addi 10 0 0)",
			"symbol_step (entry, image, mapped) 244 2 (.addi 10 0 1)",
		}},
		check:  "((Text.readText (by decide) mapped 250 4 (by decide)).trans (by decide))\n  exact",
		result: "Mutated C.LI x10,1 decoded. The scanner exhaustion return proof failed as expected.",
	},
	{
		image: "TokenizerImage", symbol: artifact.TokenizerName, digest: artifact.TokenizerDigest,
		namespace: namespace + ".Tokenizer",
		mutation:  instruction{52, 4, 0x0062c863, 0x00535863},
		target:    "Tokenizer",
		edits:     []edit{{"token_step 52 4 (.blt 5 6 16)", "token_step 52 4 (.bge 6 5 16)"}},
		check:     "rw [if_pos more]",
		result:    "Mutated BGE decoded. The tokenizer stopping proof failed as expected.",
	},
	{
		image: "TokenizerImage", symbol: artifact.TokenizerName, digest: artifact.TokenizerDigest,
		namespace:     namespace + ".Tokenizer",
		mutation:      instruction{114, 4, 0x02800693, 0x02000693},
		prerequisites: []string{"Tokenizer"},
		target:        "TokenizerLookup",
		edits:         []edit{{"token_step 114 4 (.addi 13 0 40)", "token_step 114 4 (.addi 13 0 32)"}},
		check:         "rw [width]",
		result:        "Mutated 32-byte stride decoded. The linked record width proof failed as expected.",
	},
	{
		image: "TokenizerImage", symbol: artifact.TokenizerName, digest: artifact.TokenizerDigest,
		namespace:     namespace + ".Tokenizer",
		mutation:      instruction{136, 2, 0x0305, 0x0309},
		prerequisites: []string{"Tokenizer", "TokenizerLookup"},
		target:        "TokenizerOneByte",
		// The store and flag lemmas must describe the altered cursor while the
		// theorem still requires the original cursor contract.
		edits: []edit{
			{"token_step 136 2 (.addi 6 6 1)", "token_step 136 2 (.addi 6 6 2)"},
			{"mapped.afterStore 4 (r 6 + 1)", "mapped.afterStore 4 (r 6 + 2)"},
			{"have loadFlag : readLE (storeLE 4 m (r 10 + 28) (r 6 + 1))",
				"have loadFlag : readLE (storeLE 4 m (r 10 + 28) (r 6 + 2))"},
			{"read_store m (r 6 + 1)", "read_store m (r 6 + 2)"},
		},
		check:  "rw [if_pos (beq_iff_eq.mpr disabled)]\n    refine ⟨_, .refl, rfl, ?_⟩",
		result: "Mutated C.ADDI decoded. The one-byte cursor proof failed as expected.",
	},
	{
		image: "TokenizerImage", symbol: artifact.TokenizerName, digest: artifact.TokenizerDigest,
		namespace:     namespace + ".Tokenizer",
		mutation:      instruction{238, 2, 0x9332, 0x932e},
		prerequisites: []string{"Tokenizer", "TokenizerLookup", "TokenizerDirectPush"},
		target:        "TokenizerDirectPayload",
		edits: []edit{
			{"token_step 238 2 (.add 6 6 12)", "token_step 238 2 (.add 6 6 11)"},
			{"rw [h6, h12]", "rw [h6]"},
		},
		check:  "exact ⟨_, .refl, rfl, rfl, rfl⟩",
		result: "Mutated C.ADD decoded. The direct-push cursor proof failed as expected.",
	},
	{
		image: "BarrierReserveImage", symbol: artifact.ReserveName, digest: artifact.ReserveDigest,
		namespace: namespace + ".WriteBarrier.Reserve",
		mutation:  instruction{38, 4, 0x00bfef63, 0x01f5ff63},
		target:    "WriteBarrier",
		edits:     []edit{{"38 4 (.bltu 31 11 30)", "38 4 (.bgeu 11 31 30)"}},
		check:     "rw [if_neg (fun h => bound (of_decide_eq_true h))]",
		result:    "The altered buffer check decoded. The exact-fit reservation proof failed as expected.",
	},
	{
		image: "Image", symbol: artifact.FinalityName, digest: artifact.FinalityDigest,
		namespace:     namespace,
		mutation:      instruction{92, 4, 0x00734963, 0x0063d963},
		prerequisites: []string{"Execution", "Heap"},
		target:        "Proof",
		edits:         []edit{{"rv 92 4 (.blt 6 7 18)", "rv 92 4 (.bge 7 6 18)"}},
		check:         "rv 110 2 (.addi 10 0 1)",
		result:        "Mutated BGE decoded. The finality cutoff proof failed as expected.",
	},
	{
		target: "OpcodeTable",
		check:  "widths[byte.toNat]! = width byte := by decide +kernel",
		result: "The altered Lean parser compiled. The unchanged ELF table rejected its push cutoff.",
	},
}

func (m instruction) apply(body []byte) ([]byte, error) {
	if m.offset < 0 || m.offset+m.width > len(body) {
		return nil, fmt.Errorf("invalid mutation at symbol offset %d", m.offset)
	}
	mutant := append([]byte(nil), body...)
	slot := mutant[m.offset:]
	var original uint32
	switch m.width {
	case 2:
		original = uint32(binary.LittleEndian.Uint16(slot))
		binary.LittleEndian.PutUint16(slot, uint16(m.new))
	case 4:
		original = binary.LittleEndian.Uint32(slot)
		binary.LittleEndian.PutUint32(slot, m.new)
	default:
		return nil, fmt.Errorf("unsupported instruction width %d", m.width)
	}
	if original != m.old {
		return nil, fmt.Errorf("unexpected instruction %#x at symbol offset %d", original, m.offset)
	}
	return mutant, nil
}

func renderImage(address uint64, body []byte, namespace string) string {
	var source strings.Builder
	fmt.Fprintf(&source, "import BtcVerified.Impl.Btcd.RiscV.Machine\n\nnamespace %s\n\n", namespace)
	fmt.Fprintf(&source, "def entry : Word := 0x%x\n\ndef image : Array (BitVec 8) := #[\n    ", address)
	for i, b := range body {
		if i > 0 {
			if i%12 == 0 {
				source.WriteString(",\n    ")
			} else {
				source.WriteString(", ")
			}
		}
		fmt.Fprintf(&source, "0x%02x", b)
	}
	fmt.Fprintf(&source, "]\n\nend %s\n", namespace)
	return source.String()
}

type workspace struct {
	repo, root, leanPath string
}

func (w workspace) source(pkg, module string, edits ...edit) (string, error) {
	raw, err := os.ReadFile(filepath.Join(w.repo, pkg, module+".lean"))
	if err != nil {
		return "", err
	}
	source := string(raw)
	for _, edit := range edits {
		if strings.Count(source, edit.old) != 1 {
			return "", fmt.Errorf("%s: missing or ambiguous proof annotation %q", module, edit.old)
		}
		source = strings.Replace(source, edit.old, edit.new, 1)
	}
	return source, nil
}

func (w workspace) compile(pkg, module, source, check string) error {
	dst := filepath.Join(w.root, pkg, module)
	if err := os.WriteFile(dst+".lean", []byte(source), 0o600); err != nil {
		return err
	}
	cmd := exec.Command("lean", "--root="+w.root, "-o", dst+".olean", dst+".lean")
	cmd.Dir = w.repo
	cmd.Env = append(cmd.Environ(), "LEAN_PATH="+w.leanPath, "LC_ALL=C")
	output, err := cmd.CombinedOutput()
	if check == "" {
		if err != nil {
			return fmt.Errorf("compiling %s: %w\n%s", module, err, output)
		}
		return nil
	}

	// A compile failure alone also admits broken imports, decoding failures,
	// and elaboration errors. Require the first error to follow the annotated
	// instruction and land in the targeted semantic check.
	if strings.Count(source, check) != 1 {
		return fmt.Errorf("%s: missing or ambiguous semantic check %q", module, check)
	}
	checkEnd := strings.Index(source, check) + len(check)
	wantLine := 1 + strings.Count(source[:checkEnd], "\n")
	match := leanError.FindStringSubmatch(string(output))
	if status, ok := err.(*exec.ExitError); ok && status.ExitCode() == 1 &&
		match != nil && filepath.Base(match[1]) == module+".lean" && match[2] == strconv.Itoa(wantLine) {
		return nil
	}
	return fmt.Errorf("%s: expected the first Lean error at line %d (%q, exit %v)\n%s",
		module, wantLine, check, err, output)
}

var leanError = regexp.MustCompile(`(?m)^(.+\.lean):(\d+):\d+: error(?:\([^)]*\))?:`)

func (w workspace) compileSource(pkg, module string, edits ...edit) error {
	source, err := w.source(pkg, module, edits...)
	if err != nil {
		return err
	}
	return w.compile(pkg, module, source, "")
}

func (c control) run(elf *artifact.Artifact, w workspace) error {
	if c.image != "" {
		image := elf.Code(c.symbol, c.digest)
		body, err := c.mutation.apply(image.Bytes)
		if err != nil {
			return err
		}
		if err := w.compile(riscv, c.image, renderImage(image.Address, body, c.namespace), ""); err != nil {
			return err
		}
		for _, module := range c.prerequisites {
			if err := w.compileSource(riscv, module); err != nil {
				return err
			}
		}
	} else {
		// Keep the ELF table fixed while changing the Lean parser's direct push cutoff.
		if err := w.compileSource(script, "Token", edit{"op.toNat ≤ 75", "op.toNat ≤ 74"}); err != nil {
			return err
		}
	}
	source, err := w.source(riscv, c.target, c.edits...)
	if err != nil {
		return err
	}
	return w.compile(riscv, c.target, source, c.check)
}

func copyPackage(src, dst string) error {
	return filepath.WalkDir(src, func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		relative, err := filepath.Rel(src, path)
		if err != nil {
			return err
		}
		target := filepath.Join(dst, relative)
		if entry.IsDir() {
			return os.Mkdir(target, 0o700)
		}
		return copyFile(path, target)
	})
}

func copyFile(src, dst string) error {
	in, err := os.Open(src)
	if err != nil {
		return err
	}
	defer in.Close()
	out, err := os.Create(dst)
	if err != nil {
		return err
	}
	_, err = io.Copy(out, in)
	closeErr := out.Close()
	if err != nil {
		return err
	}
	return closeErr
}

func run(elf *artifact.Artifact, repo string) error {
	cmd := exec.Command("lake", "env", "printenv", "LEAN_PATH")
	cmd.Dir = repo
	lakePath, err := cmd.Output()
	if err != nil {
		return fmt.Errorf("getting Lake's Lean path: %w", err)
	}
	root, err := os.MkdirTemp("", "btc-verified-negative-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(root)

	// Lean resolves a top-level package from one directory. Copy the build
	// before replacing images and recompiling their immediate dependents.
	build := filepath.Join(repo, ".lake", "build", "lib", "lean", "BtcVerified")
	if err := copyPackage(build, filepath.Join(root, "BtcVerified")); err != nil {
		return err
	}
	w := workspace{repo: repo, root: root,
		leanPath: root + string(os.PathListSeparator) + strings.TrimSpace(string(lakePath))}
	for _, control := range controls {
		if err := control.run(elf, w); err != nil {
			return err
		}
		fmt.Println(control.result)
	}
	return nil
}

func main() {
	log.SetFlags(0)
	if len(os.Args) != 2 {
		log.Fatal("usage: negative ELF")
	}
	elf := artifact.Read(os.Args[1])
	if err := run(elf, artifact.Root()); err != nil {
		log.Fatal(err)
	}
}
