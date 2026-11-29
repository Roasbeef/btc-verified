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

	"btc-verified/verification/btcd/riscv/internal/artifact"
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
	work, err := os.MkdirTemp("", "btc-verified-replay-")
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
		"BtcVerified.Impl.Btcd.RiscV.Proof",
		"BtcVerified.Impl.Btcd.RiscV.CodeSeparator",
		"BtcVerified.Impl.Btcd.RiscV.TokenizerBarrier",
		"BtcVerified.Impl.Btcd.RiscV.FlushDiscard",
		"BtcVerified.Impl.Btcd.RiscV.FlushSystemStack",
		"BtcVerified.Impl.Btcd.RiscV.SystemStackDispatch",
		"BtcVerified.Impl.Btcd.RiscV.SystemStackRestore",
		"BtcVerified.Impl.Btcd.RiscV.FlushCallback",
		"BtcVerified.Impl.Btcd.RiscV.FlushWorkPrefix",
		"BtcVerified.Impl.Btcd.RiscV.FlushWorkOrdinary",
		"BtcVerified.Impl.Btcd.RiscV.FlushWorkThroughReset",
		"BtcVerified.Impl.Btcd.RiscV.FlushWorkShadeBranch",
		"BtcVerified.Impl.Btcd.RiscV.FlushWorkZeroShade",
		"BtcVerified.Impl.Btcd.RiscV.FlushWorkScanFirst",
		"BtcVerified.Impl.Btcd.RiscV.FlushWorkZeroExit",
		"BtcVerified.Impl.Btcd.RiscV.SuccessConstructor",
		"BtcVerified.Impl.Btcd.RiscV.SuccessMapCall",
		"BtcVerified.Impl.Btcd.RiscV.SuccessScanEmpty",
		"BtcVerified.Impl.Btcd.RiscV.SuccessMapHashReturn",
		"BtcVerified.Impl.Btcd.RiscV.SuccessMapKeys",
		"BtcVerified.Impl.Btcd.RiscV.SuccessFirstProbe",
		"BtcVerified.Impl.Btcd.RiscV.SuccessFirstProbeHit",
		"BtcVerified.Impl.Btcd.RiscV.SuccessProbeKey",
		"BtcVerified.Impl.Btcd.RiscV.SuccessProbeSequence",
		"BtcVerified.Impl.Btcd.RiscV.SuccessLookupReturn",
		"BtcVerified.Impl.Btcd.RiscV.SuccessCollisionMiss",
		"BtcVerified.Impl.Btcd.RiscV.SuccessScanOneHit",
		"BtcVerified.Impl.Btcd.RiscV.SuccessScanCollision",
		"BtcVerified.Impl.Btcd.RiscV.SuccessScanTokenCall",
		"BtcVerified.Impl.Btcd.RiscV.SuccessAssignHash",
		"BtcVerified.Impl.Btcd.RiscV.SuccessAssignHashReturn",
		"BtcVerified.Impl.Btcd.RiscV.SuccessAssignTableEntry",
		"BtcVerified.Impl.Btcd.RiscV.SuccessAssignEmptyGroup",
		"BtcVerified.Impl.Btcd.RiscV.SuccessAssignVacancy",
		"BtcVerified.Impl.Btcd.RiscV.SuccessAssignSlot",
		"BtcVerified.Impl.Btcd.RiscV.SuccessAssignFirstCopyCall",
		"BtcVerified.Impl.Btcd.RiscV.SuccessTypedCopy",
		"BtcVerified.Impl.Btcd.RiscV.SuccessRuntimeTypedCopyPrefix",
		"BtcVerified.Impl.Btcd.RiscV.SuccessMemmoveOneByte",
		"BtcVerified.Impl.Btcd.RiscV.SuccessTypedCopyReturn",
		"BtcVerified.Impl.Btcd.RiscV.SuccessMapInit",
		"BtcVerified.Impl.Btcd.RiscV.TokenizerDirectPush",
		"BtcVerified.Impl.Btcd.RiscV.TokenizerDirectPayload",
		"BtcVerified.Impl.Btcd.RiscV.TokenizerDirectBarrierChoice",
		"BtcVerified.Impl.Btcd.RiscV.TokenizerDirectPublishPrefix",
		"BtcVerified.Impl.Btcd.RiscV.TokenizerDirectComplete",
		"BtcVerified.Impl.Btcd.RiscV.TokenizerDirectReadbacks",
		"Tests.AxiomAudit",
	).Run())
}
