# fahrdraw's milestone-1 build: FahrGPU's interpreter, with nanoFahr's loader and its test harness, from the pinned submodule.
# CAKE is the directory of CakeML's compiler for this machine.
CAKE ?= $(HOME)/CLionProjects/proof-tools/cake-arm8/cake-arm8-64
TARGET ?= arm8
NF := third_party/nanoFahr/hol/gpu/interp

all: build/fdinterp build/libfahrdraw.a build/fdcore_test

# The library: core/fd.pnk compiled by CakeML, with its C entry points, and the C side over them.
build/fd_pk.S: core/fd.pnk
	mkdir -p build
	"$(CAKE)/cake" --pancake --target=$(TARGET) --main_return=true < core/fd.pnk > $@

build/libfahrdraw.a: build/fd_pk.S src/fahrdraw.c src/fd_kernel.c include/fahrdraw.h
	cc -O2 -c -o build/fd_pk.o build/fd_pk.S
	cc -O2 -std=c11 -Wall -Wextra -Iinclude -c -o build/fahrdraw.o src/fahrdraw.c
	cc -O2 -std=c11 -Wall -Wextra -Iinclude -c -o build/fd_kernel.o src/fd_kernel.c
	ar rcs $@ build/fd_pk.o build/fahrdraw.o build/fd_kernel.o

build/libfahrdraw.dylib: build/fd_pk.S src/fahrdraw.c src/fd_kernel.c include/fahrdraw.h
	cc -O2 -std=c11 -Iinclude -shared -o $@ build/fd_pk.S src/fahrdraw.c src/fd_kernel.c

build/fdcore_test: tests/fdcore_test.c build/libfahrdraw.a
	cc -O2 -std=c11 -Wall -Iinclude -o $@ tests/fdcore_test.c build/libfahrdraw.a

build/fdinterp: $(NF)/test/harness_load.pnk $(NF)/gpu.pnk $(NF)/gpuops.pnk $(NF)/gpuload.pnk $(NF)/test/harness_ffi.c
	mkdir -p build
	cat $(NF)/test/harness_load.pnk $(NF)/gpu.pnk $(NF)/gpuops.pnk $(NF)/gpuload.pnk > build/fdinterp.pnk
	"$(CAKE)/cake" --pancake --target=$(TARGET) < build/fdinterp.pnk > build/fdinterp.S
	cc -O2 -o $@ build/fdinterp.S $(NF)/test/harness_ffi.c "$(CAKE)/basis_ffi.c"

test: build/fdinterp build/fdcore_test build/libfahrdraw.dylib
	tools/fahrdraw kernel --words build/check.fgk && cmp build/check.fgk kernel/raster.fgk   # the shipped words are the generator's
	tools/fahrdraw kernel --hol-words build/fdWordsScript.sml && cmp build/fdWordsScript.sml hol/fdWordsScript.sml
	tools/fahrdraw kernel --c build/fd_kernel.c && cmp build/fd_kernel.c src/fd_kernel.c
	python3 tests/test_core.py
	python3 tests/test_binding.py
	python3 tests/test_rule.py
	python3 tests/test_raster.py

clean:
	rm -rf build

.PHONY: all test clean
