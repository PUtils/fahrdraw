# fahrdraw's bindings

Each binding is a thin wrapper over [`fahrdraw.h`](../include/fahrdraw.h), the library's flat C ABI, as Dragoman's are: it moves
arguments and answers, turns an answer other than `FD_OK` into the language's error, and decides nothing. Every check is the
library's, so a binding cannot accept what the checker refuses.

| Binding | How it reaches the ABI | Where |
|---|---|---|
| C | the header itself | [`include/fahrdraw.h`](../include/fahrdraw.h) |
| C++ | a header-only wrapper, C++17 | [`include/fahrdraw.hpp`](../include/fahrdraw.hpp) |
| Python | `ctypes` | [`python/fahrdraw`](python/fahrdraw/__init__.py) |
| Rust | `extern "C"`, one lock over every call, so the API is safe from any thread | [`rust`](rust/src/lib.rs) |
| JavaScript | koffi, as Dragoman's | [`js`](js/index.js) |
| JVM | `java.lang.foreign` (Java 22 and later): no native shim, no dependency | [`jvm`](jvm/src/main/java/fahrdraw/Fahrdraw.java) |
| Zig | `@cImport` of the header, Zig 0.15 | [`zig`](zig/src/fahrdraw.zig) |

## Tested

`make test-bindings` writes [shared vectors](../tests/make_vectors.py) from the Python reference: the kernel's words, checks of valid
and mutated buffers (images, glyphs, paints, clips and shapes among them), encodings with every call's answer and the buffer's words, bins, the
standard angle tables, and text laid out in random fonts with fd_text's answer, pen and words. Each binding replays them through its own API,
and each must give every answer and every word. Each test was run once on vectors with one word altered, and failed.

The Zig binding is tested where Zig 0.15 is found (`make test-bindings ZIG=path/to/zig`). On macOS it links for macOS 15, because
Zig 0.15's linker cannot read a macOS 26 SDK's libSystem; the result runs on 26.
