<h1><img src="logo/fahrdraw-mark.svg" alt="" height="32"> fahrdraw: design</h1>

Step 4 of nanoFahr's [graphics design](https://github.com/PUtils/nanoFahr/blob/main/docs/design/graphics.md): the rendering library
over FahrGPU, so that every platform draws. This page is the plan; the README says what of it is built.

## What is wanted

- **One image for one list of commands**, on every GPU backend and on FahrGPU's interpreter on the CPU, because every rule is exact.
- **A proof** that the kernels draw what the specification says, under FahrGPU's definition, and that the encoder writes only
  well-formed commands.
- **Every language**, through one flat C ABI and thin bindings, as Dragoman does, and nanoFahr's own programs through the channel.
- **Frames never come back to the CPU.** The image is a display buffer; the program presents it and cannot download it.

Not wanted, at least at first: the GPU's fixed-function rasterizer and texture units, antialiasing by hardware, and any rule whose
result depends on the card.

## The pixel and the coordinates

- **A pixel is one 32-bit word:** red in the low byte, then green, blue and alpha, as nanoFahr's gradient example writes it and as the
  bytes of a web canvas lie in memory. Colours are premultiplied by alpha, so blending is one integer formula.
- **Colour is sRGB, and is mixed as it is stored.** Red, green and blue are 8-bit sRGB values, multiplied by alpha in those same
  bytes. Blending, gradients, image sampling, opacity and edge coverage all mix the bytes directly, never in linear light, as
  browsers and most 2D libraries do by default. So white half covering black is 128, where linear light would give 188.
- **A presented frame is opaque:** its red, green and blue are shown as they are, which is the image over black, and its alpha is
  ignored. A screen that wants its bytes in another order has them swapped by that platform's `present`; the word never changes.
- **Coordinates are fixed-point:** 4 bits of fraction, so a vertex can sit between pixels and still be exact. An image is at most
  2048 pixels a side and a vertex lies in it, so every edge function's products fit in 32 bits, which is what the kernel computes in.
- **Coverage is decided at pixel centres** by integer edge functions, with the top-left fill rule: a pixel on an edge shared by two
  triangles is drawn by exactly one of them.
- **Blending is source-over on premultiplied colour,** each channel `s + d * (255 - sa) / 255` with the division rounded as the
  specification says, once and for all. Other modes are commands of their own.

## The command format

A command buffer is FahrGPU words, the same in every language:

| Words | Meaning |
|---|---|
| `0x57524446` (`FDRW`), version, count, width, height | The header: the size is here because a kernel cannot read a dispatch's bounds; the count is the first of the dispatch's two bounds, and drives the kernel's loop; the second, `FD_STOP_BOUND`, the most stop pairs a gradient walks |
| `1, colour` | Clear every pixel |
| `2, x0, y0, x1, y1, colour` | A rectangle, pixel coordinates, `x0 <= x < x1`, `y0 <= y < y1` |
| `3, x0, y0, x1, y1, x2, y2, colour` | A triangle, fixed-point vertices, either winding |
| `4, mode` | The blend mode for the commands after it: 0 replace, 1 source-over |
| `5, off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filter, opacity` | An image: the `iw` x `ih` pixels at word `off` of the sources buffer, row `y` at `off + y * stride`; its source rect `sx0 <= x < sx1`, `sy0 <= y < sy1` drawn over the pixels `dx0 <= x < dx1`, `dy0 <= y < dy1` |
| `6, off, stride, gx, gy, gw, gh, dx, dy, colour` | A glyph: the `gw` x `gh` coverage rect at `gx`, `gy` of the atlas at word `off` of the sources buffer, drawn 1:1 over the pixels `dx <= x < dx + gw`, `dy <= y < dy + gh` in `colour` scaled by the coverage |
| `7, kind, off, n, a, b, c, d, toff, tn` | The paint for the rectangles, triangles and glyphs after it: 0 solid (each its own colour again, every other field 0), 1 linear from `a`, `b` to `c`, `d`, 2 radial about `a`, `b` of radius `c`, 3 conic about `a`, `b` from the angle `c`, its angles from the table of `tn + 1` words at `toff` of the sources; the `n` stops at word `off` of the sources |
| `8, x0, y0, x1, y1` | The clip for the commands after it: only the pixels `x0 <= x < x1`, `y0 <= y < y1` change. Pixel coordinates, at most 2048 |
| `9, rule, x0, y0, x1, y1, x2, y2` | A triangle, vertices as `3`'s, added to the shape: the samples it covers join the shape's (rule 0, union) or are flipped in it (rule 1, even-odd) |
| `10, colour` | The shape painted with smooth edges in `colour`, then emptied |

**Images** live in a sources buffer of premultiplied words, bound to the dispatch beside the command buffer and uploaded once, so a
frame's commands stay small. A destination pixel's centre maps into the source rect in 1/256 source pixels; nearest takes the pixel
it falls in, bilinear mixes the four nearest with weights in 256ths, rounded to nearest, and both clamp to the source rect, so an
atlas cell never bleeds into its neighbours. The sample is scaled by `opacity / 255`, a colour channel above alpha is read as alpha
(so any source words give a premultiplied colour), and it is painted in the current blend mode as a rectangle's colour is. The kernel
cannot know a buffer's length, so the checker is given the sources' length and refuses an image that reaches past it.

**Text** is drawn from glyph atlases: a font rasterised once, outside fahrdraw, into 8-bit coverages, four to a word (pixel `x` of a
row in byte `x % 4` of word `x // 4`), kept in the sources buffer beside the images. A glyph command copies one glyph's coverage
rect 1:1 to whole-pixel positions, so text is as crisp as its atlas; each pixel gets the command's premultiplied colour with every
channel scaled by the coverage, `(c * coverage + 127) / 255`, rounded down, painted in the current blend mode (in replace mode the
glyph's whole rect is replaced, its uncovered pixels by 0). One atlas serves every colour. The library lays a string out from a
glyph table (each glyph's rect, bearing and advance, and kerning pairs): left to right from a pen position, one glyph command a
visible glyph, newlines back to the start a line height down. It parses no fonts; a tool turns a font into an atlas and its table.

**Gradients** are a paint: a paint command sets what the rectangles, triangles and glyphs after it are filled with, in place of
their colours, until a solid paint ends it (a glyph's coverage scales the paint as it scales a colour). Each pixel's centre, in 1/16
pixel, gives a `t` from 0 to 65536: on a linear gradient its projection on the line from the first point to the second, exactly; on
a radial one its distance from the centre (the integer square root) over the radius; on a conic one its angle from the start,
clockwise on screen, from the quadrant's pseudo-angle `|dy| / (|dx| + |dy|)` looked up in a table of 64 or 256 steps in the
sources and mixed in 256ths between entries (`fd_angle_table` gives the standard ones; both cost the kernel the same, the larger
is closer to the true angle). Past either end `t` stays at the end. The stops, 1 to 256, are two words each in the sources, a
position 0..65536 in order and a premultiplied colour; before the first and past the last the end colours carry on, and between two
the two are mixed channel by channel in 256ths, rounded to nearest, so the paint stays premultiplied. The kernel walks the stop
pairs in a loop of the dispatch's second bound, `FD_STOP_BOUND`. The checker refuses a paint whose stops or table reach past the
sources.

**Clipping** is one rectangle of whole pixels. A clip command replaces the clip before it, and at the start the clip is the whole
image, so `8, 0, 0, W, H` takes it away. Every draw after it, a clear too, changes only the pixels `x0 <= x < x1`, `y0 <= y < y1`; an
empty or inverted rectangle leaves none. The blend mode and the paint are set whatever the clip is.

**Antialiasing** is by shapes. A pixel has 16 sample points on the 1/16-pixel grid, one in every column and every row of it, so a
nearly flat edge has 16 steps of coverage, and the edge tests at them are as exact as at a pixel's centre. A cover command adds a
triangle to the shape, sample by sample, with the top-left rule; a shape command paints each pixel once, its colour or the paint with
every channel scaled by the samples covered, `(c * n + 8) / 16`, rounded down, in the current blend mode, and empties the shape.
Triangles that meet inside a shape leave no seam, since each sample on the edge they share is in exactly one of them; two shapes that
meet are blended one after the other, and can show one. Under the even-odd rule the fan of triangles from a polygon's first vertex
gives its even-odd inside, whether it is convex or crosses itself, so a filled outline needs no triangulation. The clip applies when
the shape is painted, not when a triangle is added. A pixel with no sample covered is left alone in either mode; in replace mode one
partly covered is replaced by the scaled colour. A shape never painted draws nothing. The triangle command `3` stays as it is, decided
at pixel centres. In the kernel a shape is one register, a bit a sample, and a triangle is skipped when its bounding box or one of
its edges leaves all of the pixel's samples out; the binner lists a cover command in every tile its bounding box meets.

A command the kernel does not know, or a buffer whose count does not match its words, is refused by the encoder's checker before any
dispatch, so the kernel never sees one.

## The kernel

**One thread per pixel.** Thread `t` draws pixel `(t mod W, t div W)`: it starts from the pixel's value, runs the commands in order in a
FahrGPU loop bounded by `count`, and stores its pixel once at the end. No thread reads or writes another's pixel, so the dispatch has
no race and its result is the same in every schedule without appeal to schedule independence. Tiles, binning commands to the tiles
they touch, are a faster kernel proved equal to this one: the binner runs on the CPU, in the Pancake core, for a tile size from 1 to
2048, and the tiled kernel's threads run only their tile's list.

**Written as the definition's own syntax.** The kernel is a FahrGPU `stmt` in HOL, so the proofs speak about it directly, and its words
are computed from it in HOL (the loader's format, by an encoder proved to read back) and emitted as a C array and a `.fgk` file. Once
nanoFahr has a FahrGPU compiler (its step 6), the kernel is also written in Fahr's `lang fahrgpu` and the two are proved equal.

## What is proved

| Theorem | Says |
|---|---|
| `raster_correct` | Dispatching the kernel on a checked command buffer and an image gives `draw cmds image`, the specification |
| `pointwise_dispatch` | A kernel each of whose threads reads shared inputs and writes only its own word computes that word's function; a FahrGPU lemma, contributed to nanoFahr |
| `encode_check` | Every buffer the encoder writes passes the checker; every buffer the checker passes decodes to commands |
| `check_correct`, `begin_correct`, `emit_correct` | The Pancake checker and encoder compute those functions under Pancake's semantics, as nanoFahr's VM is proved against `step` |

The specification `draw` is a fold of the commands over each pixel, written for reading, not for speed.

## The library and its ABI

**The core** is Pancake, compiled by CakeML to an object for each target, with `export fun` entry points, as nanoFahr's `api.pnk` is.
**`include/fahrdraw.h`** is a flat C99 header over them: `fd_begin`, `fd_clear`, `fd_rect`, `fd_tri`, `fd_blend`, `fd_check`, and
`fd_kernel`, which hands out the kernel's words. Errors are codes, never aborts. An ABI version, bumped only when a symbol changes
meaning, lets a binding refuse a library it cannot speak to, and one `VERSION` file is checked against the header and every package.

**Bindings,** each a thin wrapper over the header and each run against a freshly built library in CI: C, C++, Python, Rust,
JavaScript, Zig and the JVM, as Dragoman's are; and a Fahr module that writes the same words through nanoFahr's GPU channel.

**A command-line tool,** `fahrdraw render cmds.fdc -o frame.ppm`, runs the kernel on FahrGPU's interpreter (nanoFahr's proved
`gpu.pnk`, linked in) and writes the frame as an image file. It is how frames are presented until nanoFahr's channel can show them,
and how the tests look at them.

## Tested

- A Python reference, written from the specification and independent of the kernel, run against the interpreter on random command
  lists, as nanoFahr's interpreter is tested against its definition.
- Golden images for fixed scenes, compared by hash.
- Shared edges: random triangle fans, where every pixel must be drawn exactly once.
- Each binding against the built library.

## Depends on

[nanoFahr](https://github.com/PUtils/nanoFahr): FahrGPU's definition (`hol/gpu`) for the proofs and its interpreter for running on the
CPU, as a submodule pinned to a commit. HOL4 and CakeML at the versions nanoFahr pins.

## Order

1. The specification, the per-pixel kernel for clear, rectangles, triangles and blending, the Python reference and `render` to PPM.
   **Done,** but for the specification in HOL, which comes with the proofs.
2. `pointwise_dispatch` and `raster_correct`. **Done:** `pointwise_dispatch` became `barrier_free_dispatch`, which needs no
   condition on what threads read, since a kernel without a barrier runs its threads one after another.
3. The Pancake core, `fahrdraw.h`, and the C and Python bindings, then the rest. **Done:** the core, the C ABI and the Python
   binding, built and tested, and the core proved (`encode_check`, `check_correct`, `begin_correct`, `emit_correct`). The other
   bindings (C++, Rust, JavaScript, the JVM, Zig) are built and tested against shared vectors, and the entry points proved.
4. Tiles; images and sampling; text. **Tiles done:** the tiled kernel proved equal to the raster kernel (`tiled_correct`,
   `tiled_draws`), and the Pancake binner proved to write the specified bins (`bins_correct`). **Images done:** the image command, nearest or
   bilinear from a sources buffer, with an opacity, in the specification, both kernels, the checker and the encoder, all proved
   (`raster_correct`, `tiled_correct`, `check_correct`, `emit_correct`, `bins_correct` with the sources) and tested. **Text done:** the
   glyph command, 8-bit coverages four to a word drawn 1:1 in a colour, in the specification, both kernels, the checker, the encoder
   and the binner, all proved, and tested; the library's layout (`fd_text`) and the atlas tool are tested against a reference.
5. Gradients. **Done:** the paint command, linear, radial and conic with stops in the sources, in the specification, both
   kernels, the checker, the encoder and the binner, all proved (`raster_correct`, `tiled_correct`, `check_correct`, `emit_correct`,
   `bins_correct` with paints; the kernel's gradient arithmetic in `fdGrad`), and tested.
6. Clipping rectangles. **Done:** the clip command, one rectangle of whole pixels, in the specification, both kernels, the
   checker, the encoder and the binner, all proved (`raster_correct`, `tiled_correct`, `check_correct`, `emit_correct`,
   `bins_correct` with clips), and tested; the C ABI and every binding have it.
7. Antialiasing. **Done:** the shape commands, 16 samples a pixel, in the specification, both kernels, the checker, the encoder and the
   binner, all proved (`raster_correct`, `tiled_correct`, `check_correct`, `emit_correct`, `bins_correct` with shapes; a triangle's
   samples in `fdShape`), and tested; the C ABI and every binding have them.
8. Colour and the pixel format. **Done:** sRGB bytes, mixed as they are, red in the low byte, as under "The pixel and the coordinates";
   it is what the specification and the kernels compute already.

## Open

- **Linear light:** a blend mode of its own, beside the two there are, could mix in linear light. It would divide alpha out, decode
  and encode by an exactly specified table, and need its own proofs; buffers written without it would draw as they do now.
- **Speed on the interpreter.** One thread per pixel over every command is slow for big scenes on the CPU; the tiled kernel is about
  50 times faster on the test scenes.
