# fahrdraw's milestone-1 build: FahrGPU's interpreter, with nanoFahr's loader and its test harness, from the pinned submodule.
# CAKE is the directory of CakeML's compiler for this machine.
CAKE ?= $(HOME)/CLionProjects/proof-tools/cake-arm8/cake-arm8-64
TARGET ?= arm8
NF := third_party/nanoFahr/hol/gpu/interp

all: build/fdinterp build/libfahrdraw.a build/fdcore_test

# The library: core/fd.pnk compiled by CakeML, with its C entry points, and the C side over them.
build/fd_pk.S: core/fd.pnk core/bins.pnk
	mkdir -p build
	cat core/fd.pnk core/bins.pnk | "$(CAKE)/cake" --pancake --target=$(TARGET) --main_return=true > $@

build/libfahrdraw.a: build/fd_pk.S src/fahrdraw.c src/fd_kernel.c include/fahrdraw.h
	cc -O2 -c -o build/fd_pk.o build/fd_pk.S
	cc -O2 -std=c11 -Wall -Wextra -Iinclude -c -o build/fahrdraw.o src/fahrdraw.c
	cc -O2 -std=c11 -Wall -Wextra -Iinclude -c -o build/fd_kernel.o src/fd_kernel.c
	ar rcs $@ build/fd_pk.o build/fahrdraw.o build/fd_kernel.o

build/libfahrdraw.dylib: build/fd_pk.S src/fahrdraw.c src/fd_kernel.c include/fahrdraw.h
	cc -O2 -std=c11 -Iinclude -shared -Wl,-install_name,@rpath/libfahrdraw.dylib -o $@ build/fd_pk.S src/fahrdraw.c src/fd_kernel.c

build/fdcore_test: tests/fdcore_test.c build/libfahrdraw.a
	cc -O2 -std=c11 -Wall -Iinclude -o $@ tests/fdcore_test.c build/libfahrdraw.a

build/fdinterp: $(NF)/test/harness_load.pnk $(NF)/gpu.pnk $(NF)/gpuops.pnk $(NF)/gpuload.pnk $(NF)/test/harness_ffi.c
	mkdir -p build
	cat $(NF)/test/harness_load.pnk $(NF)/gpu.pnk $(NF)/gpuops.pnk $(NF)/gpuload.pnk > build/fdinterp.pnk
	"$(CAKE)/cake" --pancake --target=$(TARGET) < build/fdinterp.pnk > build/fdinterp.S
	cc -O2 -o $@ build/fdinterp.S $(NF)/test/harness_ffi.c "$(CAKE)/basis_ffi.c"

# The shared vectors every binding replays, written from the Python reference.
build/vectors.txt: tests/make_vectors.py tests/test_core.py tests/test_glyph.py tests/test_image.py tests/test_raster.py tests/test_text.py \
  tests/test_gradient.py tests/test_clip.py tests/test_shape.py \
  tools/fdtools/commands.py tools/fdtools/kernel.py tools/fdtools/text.py
	mkdir -p build
	python3 tests/make_vectors.py $@

# Zig 0.15's linker cannot read a macOS 26 SDK's libSystem, so on macOS it links for macOS 15, which runs on 26.
ZIG ?= zig
ZIG_MACOS := $(if $(filter Darwin,$(shell uname)),-target $(subst arm64,aarch64,$(shell uname -m))-macos.15.0)

# Each binding against the built library, on the vectors. The JavaScript one needs koffi: `npm install` in bindings/js, or NODE_PATH
# naming a node_modules that has it. The Zig one runs when $(ZIG) is found (ZIG=path/to/zig).
test-bindings: build/vectors.txt build/libfahrdraw.a build/libfahrdraw.dylib
	c++ -std=c++17 -O2 -Wall -Wextra -Iinclude -o build/cpp_test bindings/cpp/test.cpp build/libfahrdraw.a
	build/cpp_test build/vectors.txt
	cd bindings/rust && FAHRDRAW_LIB_DIR=$(CURDIR)/build cargo test --offline -q
	cd bindings/js && FAHRDRAW_LIB=$(CURDIR)/build/libfahrdraw.dylib node --test test.js
	rm -rf build/jvm && javac -d build/jvm bindings/jvm/src/main/java/fahrdraw/Fahrdraw.java bindings/jvm/src/test/java/VectorsTest.java
	java --enable-native-access=ALL-UNNAMED -Dfahrdraw.lib=build/libfahrdraw.dylib -cp build/jvm VectorsTest build/vectors.txt
	if command -v $(ZIG) >/dev/null; then cd bindings/zig && $(ZIG) test src/test.zig -I../../include -L../../build -lfahrdraw -lc \
	  -rpath $(CURDIR)/build $(ZIG_MACOS); else echo "$(ZIG) not found: the Zig binding is not tested"; fi

test: build/fdinterp build/fdcore_test build/libfahrdraw.dylib test-bindings
	tools/fahrdraw kernel --words build/check.fgk && cmp build/check.fgk kernel/raster.fgk   # the shipped words are the generator's
	tools/fahrdraw kernel --tiled-words build/check_t.fgk && cmp build/check_t.fgk kernel/tiled.fgk
	tools/fahrdraw kernel --hol-words build/fdWordsScript.sml && cmp build/fdWordsScript.sml hol/fdWordsScript.sml
	tools/fahrdraw kernel --c build/fd_kernel.c && cmp build/fd_kernel.c src/fd_kernel.c
	python3 tests/test_core.py
	python3 tests/test_binding.py
	python3 tests/test_bins.py
	python3 tests/test_tiled.py
	python3 tests/test_rule.py
	python3 tests/test_raster.py
	python3 tests/test_image.py
	python3 tests/test_glyph.py
	python3 tests/test_text.py
	python3 tests/test_gradient.py
	python3 tests/test_clip.py
	python3 tests/test_shape.py

clean:
	rm -rf build

.PHONY: all test test-bindings clean
