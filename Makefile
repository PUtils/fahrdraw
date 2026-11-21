# fahrdraw's milestone-1 build: FahrGPU's interpreter, with nanoFahr's loader and its test harness, from the pinned submodule.
# CAKE is the directory of CakeML's compiler for this machine.
CAKE ?= $(HOME)/CLionProjects/proof-tools/cake-arm8/cake-arm8-64
TARGET ?= arm8
NF := third_party/nanoFahr/hol/gpu/interp

all: build/fdinterp

build/fdinterp: $(NF)/test/harness_load.pnk $(NF)/gpu.pnk $(NF)/gpuops.pnk $(NF)/gpuload.pnk $(NF)/test/harness_ffi.c
	mkdir -p build
	cat $(NF)/test/harness_load.pnk $(NF)/gpu.pnk $(NF)/gpuops.pnk $(NF)/gpuload.pnk > build/fdinterp.pnk
	"$(CAKE)/cake" --pancake --target=$(TARGET) < build/fdinterp.pnk > build/fdinterp.S
	cc -O2 -o $@ build/fdinterp.S $(NF)/test/harness_ffi.c "$(CAKE)/basis_ffi.c"

test: build/fdinterp
	tools/fahrdraw kernel --words build/check.fgk && cmp build/check.fgk kernel/raster.fgk   # the shipped words are the generator's
	tools/fahrdraw kernel --hol-words build/fdWordsScript.sml && cmp build/fdWordsScript.sml hol/fdWordsScript.sml
	python3 tests/test_rule.py
	python3 tests/test_raster.py

clean:
	rm -rf build

.PHONY: all test clean
