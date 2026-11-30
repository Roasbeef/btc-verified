// Command replay authenticates the pinned Linux/RV64 btcd executable and
// builds the Lean leaves that consume its mapped bytes.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"log"
	"os"
	"os/exec"
	"path/filepath"

	"btclean/verification/btcd/riscv/internal/artifact"
)

const (
	btcd      = "github.com/btcsuite/btcd"
	version   = "v0.26.0"
	moduleSum = "h1:yntnSshlG3+H7dTwIOR4LTFXDPojVBsFORBNN5y5c/c="
	goVersion = "1.26.11"
)

func check(err error) {
	if err != nil {
		log.Fatal(err)
	}
}

func command(dir, name string, args ...string) *exec.Cmd {
	cmd := exec.Command(name, args...)
	cmd.Dir = dir
	cmd.Stdout = os.Stdout
	cmd.Stderr = os.Stderr
	return cmd
}

// Rebuild downloads the published module into Go's verified module cache.
// A disposable go.mod checks the exact released version and checksum before
// the cross-compiler builds from the released module's own dependency graph.
func rebuild(out string) error {
	work, err := os.MkdirTemp("", "btclean-replay-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)

	mod := fmt.Sprintf("module proof.local/replay\n\ngo %s\n\nrequire %s %s\n", goVersion, btcd, version)
	if err := os.WriteFile(filepath.Join(work, "go.mod"), []byte(mod), 0o644); err != nil {
		return err
	}
	goCommand := func(dir string, args ...string) *exec.Cmd {
		cmd := command(dir, "go", args...)
		// Disable host configuration that could drift the generated code or
		// build metadata. Cmd uses the last value for duplicate env keys.
		cmd.Env = append(os.Environ(),
			"GOENV=off", "GOFLAGS=", "GOEXPERIMENT=", "GOWORK=off",
			"GOTOOLCHAIN=go"+goVersion, "GOOS=linux", "GOARCH=riscv64",
			"GORISCV64=rva20u64", "CGO_ENABLED=0")
		return cmd
	}
	download := goCommand(work, "mod", "download", "-json", btcd+"@"+version)
	download.Stdout = nil
	metadata, err := download.Output()
	if err != nil {
		return fmt.Errorf("download pinned btcd module: %w\n%s", err, metadata)
	}
	var module struct{ Sum, Dir string }
	if err := json.Unmarshal(metadata, &module); err != nil {
		return err
	}
	if module.Sum != moduleSum {
		return fmt.Errorf("unexpected btcd module digest %q", module.Sum)
	}
	for _, dir := range []string{work, module.Dir} {
		if err := goCommand(dir, "mod", "verify").Run(); err != nil {
			return fmt.Errorf("verify Go modules in %s: %w", dir, err)
		}
	}
	if err := os.MkdirAll(filepath.Dir(out), 0o755); err != nil {
		return err
	}
	return goCommand(module.Dir, "build", "-mod=readonly", "-trimpath", "-buildvcs=false", "-o", out, ".").Run()
}

func main() {
	log.SetFlags(0)
	path := flag.String("elf", "", "check an existing ELF instead of cross-compiling")
	flag.Parse()
	if flag.NArg() != 0 {
		log.Fatal("usage: replay [--elf <pinned btcd RV64 ELF>]")
	}

	root := artifact.Root()
	binary := *path
	if binary == "" {
		binary = filepath.Join(root, ".lake", "btcd-riscv64", "btcd")
		check(rebuild(binary))
	}
	artifact.CheckImages(root, binary, false)
	check(command(root, "lake", "build",
		"BtcLean.Impl.Btcd.RiscV.Proof",
		"BtcLean.Impl.Btcd.RiscV.CodeSeparator",
		"BtcLean.Impl.Btcd.RiscV.TokenizerBarrier",
		"BtcLean.Impl.Btcd.RiscV.FlushDiscard",
		"BtcLean.Impl.Btcd.RiscV.FlushSystemStack",
		"BtcLean.Impl.Btcd.RiscV.SystemStackDispatch",
		"BtcLean.Impl.Btcd.RiscV.SystemStackRestore",
		"BtcLean.Impl.Btcd.RiscV.FlushCallback",
		"BtcLean.Impl.Btcd.RiscV.FlushWorkPrefix",
		"BtcLean.Impl.Btcd.RiscV.FlushWorkOrdinary",
		"BtcLean.Impl.Btcd.RiscV.FlushWorkThroughReset",
		"BtcLean.Impl.Btcd.RiscV.FlushWorkShadeBranch",
		"BtcLean.Impl.Btcd.RiscV.FlushWorkZeroShade",
		"BtcLean.Impl.Btcd.RiscV.FlushWorkScanFirst",
		"BtcLean.Impl.Btcd.RiscV.FlushWorkZeroExit",
		"BtcLean.Impl.Btcd.RiscV.SuccessConstructor",
		"BtcLean.Impl.Btcd.RiscV.SuccessMapCall",
		"BtcLean.Impl.Btcd.RiscV.SuccessScanEmpty",
		"BtcLean.Impl.Btcd.RiscV.SuccessMapHashReturn",
		"BtcLean.Impl.Btcd.RiscV.SuccessMapKeys",
		"BtcLean.Impl.Btcd.RiscV.SuccessFirstProbe",
		"BtcLean.Impl.Btcd.RiscV.SuccessFirstProbeHit",
		"BtcLean.Impl.Btcd.RiscV.SuccessProbeKey",
		"BtcLean.Impl.Btcd.RiscV.SuccessProbeSequence",
		"BtcLean.Impl.Btcd.RiscV.SuccessLookupReturn",
		"BtcLean.Impl.Btcd.RiscV.SuccessCollisionMiss",
		"BtcLean.Impl.Btcd.RiscV.SuccessScanOneHit",
		"BtcLean.Impl.Btcd.RiscV.SuccessScanCollision",
		"BtcLean.Impl.Btcd.RiscV.SuccessScanTokenCall",
		"BtcLean.Impl.Btcd.RiscV.SuccessAssignHash",
		"BtcLean.Impl.Btcd.RiscV.SuccessAssignHashReturn",
		"BtcLean.Impl.Btcd.RiscV.SuccessAssignTableEntry",
		"BtcLean.Impl.Btcd.RiscV.SuccessAssignEmptyGroup",
		"BtcLean.Impl.Btcd.RiscV.SuccessAssignVacancy",
		"BtcLean.Impl.Btcd.RiscV.SuccessAssignSlot",
		"BtcLean.Impl.Btcd.RiscV.SuccessAssignFirstCopyCall",
		"BtcLean.Impl.Btcd.RiscV.SuccessTypedCopy",
		"BtcLean.Impl.Btcd.RiscV.SuccessRuntimeTypedCopyPrefix",
		"BtcLean.Impl.Btcd.RiscV.SuccessMemmoveOneByte",
		"BtcLean.Impl.Btcd.RiscV.SuccessTypedCopyReturn",
		"BtcLean.Impl.Btcd.RiscV.SuccessMapInit",
		"BtcLean.Impl.Btcd.RiscV.TokenizerDirectPush",
		"BtcLean.Impl.Btcd.RiscV.TokenizerDirectPayload",
		"BtcLean.Impl.Btcd.RiscV.TokenizerDirectBarrierChoice",
		"BtcLean.Impl.Btcd.RiscV.TokenizerDirectPublishPrefix",
		"BtcLean.Impl.Btcd.RiscV.TokenizerDirectComplete",
		"BtcLean.Impl.Btcd.RiscV.TokenizerDirectReadbacks",
		"Tests.AxiomAudit",
	).Run())
}
