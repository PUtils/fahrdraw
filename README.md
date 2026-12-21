<h1><img src="docs/logo/fahrdraw.svg" alt="fahrdraw" height="64"></h1>

> **Work in progress — not finished.** fahrdraw is under active development: its API, rendering, and proofs are still changing, there are known gaps, and it is not ready for production use. It is public so the work can be followed and built on as it develops.

A rendering library for [FahrGPU](https://github.com/PUtils/nanoFahr/blob/main/docs/design/graphics.md), the exact GPU machine of
nanoFahr: draw commands in, a display buffer of pixels out, the same image on every GPU and on FahrGPU's interpreter on the CPU. The
core is proved, and it is called from many languages through one flat C ABI, as [Dragoman](https://github.com/Pr1nted/dragoman) is.

**Status: milestones 1 to 3 of [the plan](docs/design.md).** The raster kernel draws clear, rectangles, triangles and blending, and
is proved in HOL4 to draw exactly what the specification says, under FahrGPU's definition. The library around it is built: the
encoder and the checker in Pancake, compiled by CakeML, under a flat C ABI, with bindings for C++, Python, Rust, JavaScript, the JVM
and Zig. The checker is proved to accept exactly the buffers the specification decodes, the encoder to write only such buffers, and
the entry points C calls to do just that.

<img src="docs/demo.png" alt="The demo scene, drawn by the kernel on FahrGPU's interpreter" width="384">

## Trying it

```bash
git submodule update --init      # nanoFahr, pinned: FahrGPU's definition and its interpreter
make                             # builds FahrGPU's interpreter with the loader (needs CakeML's cake; CAKE=its directory)
tools/fahrdraw demo -o demo.fdc
tools/fahrdraw render demo.fdc -o demo.ppm
make test
cd hol && $HOLDIR/bin/Holmake    # the proofs; HOL4 and CakeML (HOLDIR, CAKEMLDIR) at the versions nanoFahr pins
```

| Piece | What it is |
|---|---|
| [`tools/fdtools/commands.py`](tools/fdtools/commands.py) | The command format: the encoder, and the checker that refuses any buffer the kernel must not see |
| [`tools/fdtools/reference.py`](tools/fdtools/reference.py) | The specification, run: what image a command buffer draws, pixel by pixel |
| [`tools/fdtools/kernel.py`](tools/fdtools/kernel.py) | The raster kernel, from which its loader words and its HOL term are both written |
| [`kernel/raster.fgk`](kernel/raster.fgk) | The kernel's words, as nanoFahr's loader reads them |
| [`hol/fdWordsScript.sml`](hol/fdWordsScript.sml) | The shipped words, proved to decode to the kernel the proofs are about |
| [`hol/fdKernelScript.sml`](hol/fdKernelScript.sml) | The kernel as a statement of FahrGPU's definition, for the proofs; it builds against nanoFahr's `gpuMachine` |
| [`tools/fahrdraw`](tools/fahrdraw) | `render` a command buffer to a PPM image on the interpreter; `demo`; `spin`, a page that draws a logo and a photo cube or pyramid turning, live on the interpreter, with its frame rate; `atlas`, a font rasterised into a glyph atlas and its table; `kernel` |

## The library

```c
#include "fahrdraw.h"

fd_init(64 << 20);
fd_buf *b;
fd_begin(320, 200, 4096, &b);                       /* a 320 x 200 image */
fd_clear(b, fd_rgba(20, 24, 40, 255));
fd_blend(b, FD_OVER);
fd_tri(b, 16 * 10, 16 * 180, 16 * 160, 16 * 20, 16 * 310, 16 * 180, fd_rgba(63, 63, 209, 230));
fd_image(b, 0, 32, 32, 32, 200, 20, 264, 84,      /* a 32 x 32 image at word 0 of the sources, */
         0, 0, 32, 32, FD_BILINEAR, 255);          /* drawn twice its size */
fd_text(b, &font, "Hello", 5, 16, 40,              /* a string from a glyph atlas in the sources, */
        fd_rgba(255, 255, 255, 255), &px, &py);    /* its baseline at y 40; the pen ends at px, py */
size_t n; fd_words(b, words, cap, &n);              /* the command buffer, for FahrGPU's buffer 0 */
fd_check(words, n, sources_len, &info);            /* the sources, buffer 2, must hold every image */
size_t kn; const uint32_t *k = fd_kernel(&kn);      /* the raster kernel's words, for FahrGPU's loader */
```

| Piece | What it is |
|---|---|
| [`core/fd.pnk`](core/fd.pnk) | The checker and the encoder, in Pancake, with their C entry points; CakeML compiles them |
| [`include/fahrdraw.h`](include/fahrdraw.h) | The flat C99 ABI: `fd_begin`, `fd_clear`, `fd_rect`, `fd_tri`, `fd_image`, `fd_glyph`, `fd_text`, `fd_paint`, `fd_angle_table`, `fd_clip`, `fd_cover`, `fd_shape`, `fd_blend`, `fd_words`, `fd_check`, `fd_kernel`, `fd_rgba`, and an ABI version (2) |
| [`src/fahrdraw.c`](src/fahrdraw.c) | The C side: sets CakeML's runtime up and lays buffers out in the Pancake program's memory; it decides nothing |
| [`src/fd_kernel.c`](src/fd_kernel.c) | The kernel's words, written from `kernel/raster.fgk` |
| [`include/fahrdraw.hpp`](include/fahrdraw.hpp) | The C++ binding, header-only |
| [`bindings`](bindings/README.md) | Python, Rust, JavaScript, the JVM and Zig, each a thin wrapper over the header |

Every call answers `FD_OK` or why not, the reasons numbered as the checker's, and a refused call changes nothing. `make` builds
`build/libfahrdraw.a`, and `make build/libfahrdraw.dylib` the shared library the Python binding loads.

## Proved

**`raster_correct`** ([`hol/fdRasterScript.sml`](hol/fdRasterScript.sml)): a dispatch of the raster kernel, over at least one thread per
pixel, on a command buffer that the specification's `decode` accepts, an image of its size, and a sources buffer that holds every
image the commands draw from, leaves every buffer as it was but the image, which becomes the specification's `draw` of the commands. It is stated against nanoFahr's FahrGPU definition, `dispatch`,
so it holds on every GPU that computes the definition and on FahrGPU's proved interpreter. No cheat, oracle or axiom.

It is built from:

- **`barrier_free_dispatch`** ([`hol/fdRunScript.sml`](hol/fdRunScript.sml)), about any kernel without a barrier: a dispatch leaves
  the memory its threads leave run one after another, each to its end, given by a big-step semantics of statements (`bexec`, proved
  against the threads' own steps). It follows from nanoFahr's `dispatch_sweep`, and is meant for nanoFahr too.
- **The kernel's parts against the specification:** source-over in 32-bit words is the specification's integer formula, for every
  premultiplied colour (`over_word`); a triangle's edge tests in words are the specification's in integers, the top-left rule
  included (`inside_w`, `tri_run`); rectangles, clear and blend likewise; one step of the loop does the specification's step on
  whichever command is next (`step_run`), and the loop does its fold (`loop_run`); and one thread draws its pixel and touches
  nothing else (`raster_thread`).
- **The specification** ([`hol/fdSpecScript.sml`](hol/fdSpecScript.sml)): the command format decoded, and `draw`, which agrees with
  the Python reference on the scenes evaluated in both.

**`raster_words_load`** ([`hol/fdWordsScript.sml`](hol/fdWordsScript.sml)): the words in [`kernel/raster.fgk`](kernel/raster.fgk),
read from that file into HOL, decode under nanoFahr's `dkernel` to exactly the kernel `raster_correct` is about. nanoFahr's
`load_correct` proves its loader, `gpuload.pnk`, builds what `dkernel` decodes; so the words this library ships, loaded by FahrGPU,
are the proved kernel. Building the proofs builds nanoFahr's loader theory in the submodule first, which needs CakeML (`CAKEMLDIR`).

**`check_correct`** ([`hol/fdCoreScript.sml`](hol/fdCoreScript.sml)): the checker `check` in [`core/fd.pnk`](core/fd.pnk), run
under CakeML's Pancake semantics on a buffer of words in its memory, answers 0 exactly when the specification's `decode` accepts the
words and every image lies inside the sources, whose length the caller gives, and then writes the width, the height and the number of commands and nothing else; otherwise it answers a reason and writes
nothing. It is built from the loop over the commands (`check_loop_correct`, by induction on the commands left) and from `csize`'s
and `cmd_ok`'s bodies (`cmd_ok_correct`: 0 exactly when a command's words are valid), each used through a call lemma.

**`begin_correct`** and **`emit_correct`** ([`hol/fdEmitScript.sml`](hol/fdEmitScript.sml)): `begin` writes an empty buffer's header when the size is in range and there is room,
and otherwise writes nothing; `emit` appends a command's words, copied in a loop (`copy_loop`), and adds one to the count when the command is valid and fits, writing
nothing but the buffer's new cells, its count and the words-used cell, and otherwise answers why not and writes nothing. They assume
what the C side keeps: the buffer does not overlap the control block, its words used are within its room, and the count is below
2^32 - 1. **`encode_check`**: the header `begin` writes decodes to the size and no commands, and appending a command `emit` accepts to
a buffer that decodes to commands `cs` gives one that decodes to `cs` and that command. So every buffer the encoder writes passes the
checker, with the commands it was given.

**`fd_pk_check_correct`**, **`fd_pk_begin_correct`**, **`fd_pk_emit_correct`** ([`hol/fdEntryScript.sml`](hol/fdEntryScript.sml)): the
export funs C calls each run their core function and store its answer in the control block, and change nothing else.

**Tiles.** `tiled_correct` ([`hol/fdTileScript.sml`](hol/fdTileScript.sml)): the tiled kernel, given bins that list, for each
tile, the commands that can touch it, draws the same image as the raster kernel. `bins_sound` and `tiled_draws`
([`hol/fdBinsScript.sml`](hol/fdBinsScript.sml)): the bins `bins` specifies, for any tile size from 1 to 2048, are such bins, so the
tiled kernel on them draws `draw`. `tiled_words_load`: the shipped words of [`kernel/tiled.fgk`](kernel/tiled.fgk) decode to that
kernel. **`bins_correct`** and **`fd_pk_bins_correct`** ([`hol/fdBinCoreScript.sml`](hol/fdBinCoreScript.sml)): the Pancake
binner in [`core/bins.pnk`](core/bins.pnk), on a buffer the checker passes, answers 11 for a tile size outside 1 to 2048, 9 when
the bins do not fit the room given, and otherwise 0, having written exactly the words of `bins` and the count and the longest list,
and nothing else; its entry point stores that answer. Whatever the answer, it writes no memory but the bins' room and the
control block's answer cells.

**Gradients.** [`hol/fdGradScript.sml`](hol/fdGradScript.sml): the kernel's paint code computes the specification's fill for every
pixel. The linear gradient's projection is divided a bit a step (`divchain`, `linear_run`), the radial one's distance is an integer
square root a bit a step (`sqchain`, `radial_run`), and the conic one's angle interpolates the table (`conic_run`). The stop search
and the premultiplied mix in 256ths are the specification's (`stops_run`, `grad_run`), and so is the whole fill (`fill_run`). With them,
`raster_correct`, `tiled_correct`, `check_correct`, `emit_correct` and `bins_correct` cover the paint command.

**Clipping.** The specification carries whether the pixel is inside the clip, and skips every draw, a clear included, when it is not.
The kernel keeps the same bit in a register (`gst` in [`hol/fdRasterScript.sml`](hol/fdRasterScript.sml)), set by the clip command and
tested before each draw. `raster_correct`, `tiled_correct`, `check_correct`, `emit_correct` and `bins_correct` cover the clip
command. The binner lists a clip command in every tile.

**Antialiasing.** The specification's shape is a set of 16 samples a pixel; the kernel's is a register, a bit a sample.
[`hol/fdShapeScript.sml`](hol/fdShapeScript.sml) proves that the kernel's code for a triangle changes exactly the samples the
specification's `scovers` covers (`wound_run`), by either rule. The two tests that skip a triangle are sound: a covered sample lies in
the triangle's bounding box (`covers_at_box`), and if an edge excludes the corner of the samples where its value is largest, it excludes
every sample (`best_corner`). The bits added up are the samples counted (`bits_sum`), and the colour scaled by their share is the
specification's and stays premultiplied (`shade16_run`, `premul_share`). `raster_correct`, `tiled_correct`, `check_correct`,
`emit_correct` and `bins_correct` cover both shape commands. A tile's list leaves out a triangle of a shape whose bounding box misses
the tile, and always has the command that paints the shape.

Not proved: the few lines of C that lay the buffers out and call the entry points, and the link from Pancake's semantics to the
compiled object. CakeML's compiler theorem for Pancake (`pan_to_target_compile_semantics`) is about a whole program run from `main`;
it says nothing about an `export fun` called from C after `main` has returned, which is how this library is used.

## Tested

- **The kernel against the specification:** [`tests/test_raster.py`](tests/test_raster.py) runs random scenes through the kernel on
  FahrGPU's interpreter (nanoFahr's proved `gpu.pnk`, with its loader) and compares every pixel with the reference: rectangles,
  triangles of either winding, degenerate ones, vertices at the ends of the fixed-point range, translucent tilings, blend modes
  switched midway, and images that start non-zero. Two scenes run source-over for every source alpha against every destination
  value, through rectangles and through triangles. 4,506 scenes over three seeds, no difference.
- **The fill rule:** [`tests/test_rule.py`](tests/test_rule.py) tiles images with triangle fans and grids, edges through pixel
  centres included, and every pixel is drawn exactly once.
- **The tests catch bugs:** [`tests/test_mutants.py`](tests/test_mutants.py) plants one bug at a time in the kernel (a comparison
  made strict or not, signed made unsigned, a rounding term or an offset off by one). Of 40, all are caught but two that cannot
  change a pixel: a thread one past the image, whose load and store are outside it, and an edge test that differs only for a
  triangle with two equal vertices, which is never drawn.
- **The library's core against the reference:** [`tests/test_core.py`](tests/test_core.py) runs `fd_check` on random command
  buffers and mutations of them (words cut, added, flipped or out of range) and the encoder on random command sequences (sizes,
  room and arguments at and past their limits): 46,000 of each over three seeds, every answer and every word the Python reference's.
- **Every binding against the library:** `make test-bindings` has C++, Rust, JavaScript, the JVM and Zig replay shared vectors from
  the Python reference (the kernel's words, 400 checks, 400 encodings), every answer and every word the reference's. Each test fails
  on vectors with one word altered. The Zig one runs where Zig 0.15 is found.
- **The Python binding, end to end:** [`tests/test_binding.py`](tests/test_binding.py) writes random scenes through it, checks them
  with the library, and renders them with the library's kernel words on FahrGPU's interpreter: 500 scenes, each image the reference's.
- **Images:** [`tests/test_image.py`](tests/test_image.py) runs random sources buffers (premultiplied or not, so the channel clamp
  is exercised), images at offsets with strides wider than their rows, source rects stretched up and down over destination rects
  that run off the image, both filters, every opacity and both blend modes through the kernel on FahrGPU's interpreter, mixed with
  the other commands: 300 scenes, every pixel the reference's. The checker refuses bad image fields and images past the sources.
- **Text:** [`tests/test_glyph.py`](tests/test_glyph.py) runs random atlases, glyph rects at every byte of a word, placed partly off
  the image, in random colours under both blend modes and mixed with the other commands, through both kernels: 300 scenes, every
  pixel the reference's; the checker refuses bad glyph fields and glyphs past the sources. [`tests/test_text.py`](tests/test_text.py)
  lays 2000 random strings out with `fd_text` (broken UTF-8, missing glyphs, kerning, newlines, pens off the image, buffers that
  run out part way) and compares every answer, pen and word with the reference layout.
- **Gradients:** [`tests/test_gradient.py`](tests/test_gradient.py) runs linear, radial and conic paints with random stops (in order
  or not, hard edges, colours premultiplied or not, positions past a turn), the standard angle tables and random ones, points near,
  far and on the pixels, set and reset between rectangles, triangles, glyphs and images under both blend modes, through both kernels:
  300 scenes, every pixel the reference's; the checker refuses bad paint fields and stops or tables past the sources.
- **Clipping:** [`tests/test_clip.py`](tests/test_clip.py) sets and replaces clips between every other command, empty, inverted and
  one-pixel ones included, through both kernels: 300 scenes, every pixel the reference's, and the reference checked against drawing
  each pixel with only the draws its clips let through.
- **Shapes:** [`tests/test_shape.py`](tests/test_shape.py) adds triangles and polygon fans by both rules, paints them in colours and
  gradients under both blend modes and any clip, or never, through both kernels: 300 scenes, every pixel the reference's. The
  reference's even-odd fans are checked against counting crossings from each sample, and discs cut into triangles for seams.
- **The checker** refuses a short header, a wrong magic or count, sizes out of range, colours not premultiplied, an unknown command,
  and coordinates out of range.

## What it is

A program builds a list of draw commands (clear, rectangles, triangles, smooth-edged shapes, images, glyphs, gradient paints, clipping, blending) in a language-neutral command buffer.
fahrdraw's kernels, run as one FahrGPU dispatch, turn the commands into pixels in a display buffer, and the program presents it:

```
buffer cmds  = gpu.create(n);                 // the command buffer, written with fahrdraw's encoder
buffer srcs  = gpu.create(m);                 // the images' pixels, uploaded once
buffer image = gpu.create_image(W, H);        // a display buffer: shown, never downloaded
kernel k     = gpu.load(fahrdraw_raster);
gpu.dispatch(k, tiles, 64, [cmds, image, srcs], [W, H, count, FD_STOP_BOUND]);
gpu.present(image, W, H);
```

Every rule is exact: coordinates are fixed-point integers, coverage is decided by integer edge functions with a stated fill rule, and
blending is integer arithmetic. Colours are 8-bit sRGB, premultiplied by alpha, and are mixed as those bytes, not in linear light; a
pixel is one 32-bit word with red in the low byte, then green, blue and alpha. So an image is a function of its commands, and the
same commands give the same pixels everywhere.

## How it is built

| Part | What it is | How it is trusted |
|---|---|---|
| The specification | What image a list of commands draws, in HOL4 | It is the definition |
| The kernels | FahrGPU kernels that draw the commands | Proved to compute the specification under FahrGPU's `dispatch` |
| The core | The command encoder and checker, in Pancake, compiled by CakeML | Proved against the specification under Pancake's semantics |
| The C ABI | `fahrdraw.h`: a flat C99 header over the core's exported functions | A few trusted lines, as nanoFahr's `nf_vm.c` |
| The bindings | C, C++, Python, Rust, JavaScript, Zig, JVM, and nanoFahr's Fahr | Each wraps the same ABI; each is tested in CI |
| Presenting | Writing a frame to an image file first, then each platform's pixel copy | A few trusted lines per port |

## License

MIT. See [LICENSE](LICENSE).
