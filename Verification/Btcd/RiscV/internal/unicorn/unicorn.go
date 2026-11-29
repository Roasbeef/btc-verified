// Package unicorn binds the RV64 Unicorn calls used by the CLI fixtures.
package unicorn

/*
#include <stdint.h>
#include <unicorn/unicorn.h>
#include <unicorn/riscv.h>

typedef struct {
	uint64_t address;
	int size;
	uint64_t value;
} write_event;

typedef struct {
	write_event writes[256];
	size_t count;
	size_t watch_count;
	uint64_t watch_regs[32];
	uc_err hook_error;
	bool watched;
} trace;

static uc_err read_regs(uc_engine *cpu, uint64_t *regs) {
	for (int i = 0; i < 32; i++) {
		uc_err error = uc_reg_read(cpu, UC_RISCV_REG_X0 + i, &regs[i]);
		if (error != UC_ERR_OK) {
			return error;
		}
	}
	return UC_ERR_OK;
}

static void record_write(uc_engine *cpu, uc_mem_type type, uint64_t address,
						 int size, int64_t value, void *data) {
	trace *t = data;
	if (t->count == sizeof(t->writes) / sizeof(t->writes[0])) {
		t->hook_error = UC_ERR_RESOURCE;
		uc_emu_stop(cpu);
		return;
	}
	t->writes[t->count++] = (write_event){address, size, (uint64_t)value};
}

static void record_watch(uc_engine *cpu, uint64_t address,
							   uint32_t size, void *data) {
	trace *t = data;
	if (t->watched) {
		t->hook_error = UC_ERR_EXCEPTION;
		uc_emu_stop(cpu);
		return;
	}
	t->watched = true;
	t->watch_count = t->count;
	t->hook_error = read_regs(cpu, t->watch_regs);
	if (t->hook_error != UC_ERR_OK) {
		uc_emu_stop(cpu);
	}
}

static void stop_at_entry(uc_engine *cpu, uint64_t address,
						  uint32_t size, void *data) {
	trace *t = data;
	t->hook_error = uc_emu_stop(cpu);
}

// Keep callback state in C and live only during synchronous emulation.
static uc_err execute(uc_engine *cpu, uint64_t entry, uint64_t ret,
					  uint64_t watch, uint64_t stop, uint64_t extra_stop, size_t count, trace *result) {
	uc_hook writes, watched = 0, stopped = 0, extra_stopped = 0;
	uc_err error = uc_hook_add(cpu, &writes, UC_HOOK_MEM_WRITE, record_write, result, 1, 0);
	if (error != UC_ERR_OK) {
		return error;
	}
	if (watch != 0) {
		error = uc_hook_add(cpu, &watched, UC_HOOK_CODE, record_watch, result, watch, watch);
	}
	if (error == UC_ERR_OK && stop != 0) {
		error = uc_hook_add(cpu, &stopped, UC_HOOK_CODE, stop_at_entry, result, stop, stop);
	}
	if (error == UC_ERR_OK && extra_stop != 0) {
		error = uc_hook_add(cpu, &extra_stopped, UC_HOOK_CODE, stop_at_entry, result, extra_stop, extra_stop);
	}
	if (error == UC_ERR_OK) {
		error = uc_emu_start(cpu, entry, ret, 0, count);
	}
	if (extra_stopped != 0) {
		uc_hook_del(cpu, extra_stopped);
	}
	if (stopped != 0) {
		uc_hook_del(cpu, stopped);
	}
	if (watched != 0) {
		uc_hook_del(cpu, watched);
	}
	uc_hook_del(cpu, writes);
	return error;
}

static uc_err execute_once(uc_engine *cpu, uint64_t entry, uint64_t ret,
						   uint64_t watch, uint64_t stop, uint64_t extra_stop, size_t count, trace *result) {
	trace local = {0};
	uc_err error = execute(cpu, entry, ret, watch, stop, extra_stop, count, &local);
	*result = local;
	return error;
}
*/
import "C"

import (
	"log"
	"unsafe"
)

// Store is one guest memory write, in the order emitted by Unicorn.
type Store struct {
	Address uint64
	Size    int
	Value   uint64
}

// VM wraps one RV64 Unicorn engine and its mapped pages.
type VM struct {
	cpu   *C.uc_engine
	pages map[uint64]bool
}

func ucCheck(operation string, status C.uc_err) {
	if status != C.UC_ERR_OK {
		log.Fatalf("%s: %s", operation, C.GoString(C.uc_strerror(status)))
	}
}

// New opens an RV64 engine.
func New() *VM {
	vm := &VM{pages: make(map[uint64]bool)}
	var cpu *C.uc_engine
	ucCheck("open Unicorn RV64", C.uc_open(C.UC_ARCH_RISCV, C.UC_MODE_RISCV64, &cpu))
	vm.cpu = cpu
	return vm
}

// Close releases the Unicorn engine.
func (vm *VM) Close() {
	ucCheck("close Unicorn", C.uc_close(vm.cpu))
}

const pageSize = 4096

// Map allocates a page-aligned guest range.
func (vm *VM) Map(address, size uint64) {
	ucCheck("map guest memory", C.uc_mem_map(vm.cpu, C.uint64_t(address), C.uint64_t(size), C.UC_PROT_ALL))
	for page := address; page < address+size; page += pageSize {
		vm.pages[page] = true
	}
}

// Write loads bytes into an already mapped guest range.
func (vm *VM) Write(address uint64, body []byte) {
	if len(body) > 0 {
		ucCheck("write guest memory", C.uc_mem_write(vm.cpu, C.uint64_t(address),
			unsafe.Pointer(&body[0]), C.uint64_t(len(body))))
	}
}

// MapBytes maps missing pages and loads bytes at their guest address.
func (vm *VM) MapBytes(address uint64, body []byte) {
	if len(body) == 0 {
		return
	}
	for page := address &^ (pageSize - 1); page < address+uint64(len(body)); page += pageSize {
		if !vm.pages[page] {
			vm.Map(page, pageSize)
		}
	}
	vm.Write(address, body)
}

// Read copies bytes out of guest memory.
func (vm *VM) Read(address uint64, size int) []byte {
	buf := make([]byte, size)
	if size == 0 {
		return buf
	}
	ucCheck("read guest memory", C.uc_mem_read(vm.cpu, C.uint64_t(address),
		unsafe.Pointer(&buf[0]), C.uint64_t(size)))
	return buf
}

// SetRegs initializes the integer register file.
func (vm *VM) SetRegs(regs [32]uint64) {
	for i, value := range regs {
		data := C.uint64_t(value)
		ucCheck("set guest register", C.uc_reg_write(vm.cpu, C.UC_RISCV_REG_X0+C.int(i), unsafe.Pointer(&data)))
	}
}

// Observation records the endpoint, ordered guest writes, and optional watch snapshot.
type Observation struct {
	PC         uint64
	Regs       [32]uint64
	Writes     []Store
	Watched    bool
	WatchCount int
	WatchRegs  [32]uint64
}

// Run executes up to instructionCount instructions, stopping before ret or stop.
// A nonzero watch captures the register file and number of stores before that instruction.
// A zero stop disables that stopping point. At most one extra stop is supported.
func (vm *VM) Run(entry, ret, watch, stop, instructionCount uint64, extraStop ...uint64) Observation {
	var secondStop uint64
	switch len(extraStop) {
	case 0:
	case 1:
		secondStop = extraStop[0]
	default:
		log.Fatal("Unicorn replay supports at most two code stop addresses")
	}
	var trace C.trace
	ucCheck("execute guest", C.execute_once(vm.cpu, C.uint64_t(entry), C.uint64_t(ret),
		C.uint64_t(watch), C.uint64_t(stop), C.uint64_t(secondStop), C.size_t(instructionCount), &trace))
	ucCheck("collect guest trace", trace.hook_error)

	var pc C.uint64_t
	var regs [32]C.uint64_t
	ucCheck("read guest PC", C.uc_reg_read(vm.cpu, C.UC_RISCV_REG_PC, unsafe.Pointer(&pc)))
	ucCheck("read guest registers", C.read_regs(vm.cpu, &regs[0]))
	out := Observation{
		PC:         uint64(pc),
		Watched:    bool(trace.watched),
		WatchCount: int(trace.watch_count),
	}
	for i := range regs {
		out.Regs[i] = uint64(regs[i])
		out.WatchRegs[i] = uint64(trace.watch_regs[i])
	}
	for _, event := range trace.writes[:trace.count] {
		out.Writes = append(out.Writes, Store{uint64(event.address), int(event.size), uint64(event.value)})
	}
	return out
}
