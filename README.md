<h1><img src="docs/logo/fahrdraw.svg" alt="fahrdraw" height="64"></h1>

A rendering library for [FahrGPU](https://github.com/PUtils/nanoFahr/blob/main/docs/design/graphics.md), the exact GPU machine of
nanoFahr: draw commands in, a display buffer of pixels out, the same image on every GPU and on FahrGPU's interpreter on the CPU. The
core is proved, and it is called from many languages through one flat C ABI, as [Dragoman](https://github.com/Pr1nted/dragoman) is.

**Status: milestone 1 of [the plan](docs/design.md).** The raster kernel draws clear, rectangles, triangles and blending on FahrGPU's
interpreter, exactly as the specification does, on thousands of random scenes. Nothing is proved yet: that is milestone 2.

<img src="docs/demo.png" alt="The demo scene, drawn by the kernel on FahrGPU's interpreter" width="384">

## Trying it

```bash
git submodule update --init      # nanoFahr, pinned: FahrGPU's definition and its interpreter
make                             # builds FahrGPU's interpreter with the loader (needs CakeML's cake; CAKE=its directory)
tools/fahrdraw demo -o demo.fdc
tools/fahrdraw render demo.fdc -o demo.ppm
make test
```

| Piece | What it is |
|---|---|
| [`tools/fdtools/commands.py`](tools/fdtools/commands.py) | The command format: the encoder, and the checker that refuses any buffer the kernel must not see |
| [`tools/fdtools/reference.py`](tools/fdtools/reference.py) | The specification, run: what image a command buffer draws, pixel by pixel |
| [`tools/fdtools/kernel.py`](tools/fdtools/kernel.py) | The raster kernel, from which its loader words and its HOL term are both written |
| [`kernel/raster.fgk`](kernel/raster.fgk) | The kernel's words, as nanoFahr's loader reads them |
| [`hol/fdKernelScript.sml`](hol/fdKernelScript.sml) | The kernel as a statement of FahrGPU's definition, for the proofs; it builds against nanoFahr's `gpuMachine` |
| [`tools/fahrdraw`](tools/fahrdraw) | `render` a command buffer to a PPM image on the interpreter; `demo`; `kernel` |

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
- **The checker** refuses a short header, a wrong magic or count, sizes out of range, colours not premultiplied, an unknown command,
  and coordinates out of range.

## What it is

A program builds a list of draw commands (clear, rectangles, triangles, images, blending) in a language-neutral command buffer.
fahrdraw's kernels, run as one FahrGPU dispatch, turn the commands into pixels in a display buffer, and the program presents it:

```
buffer cmds  = gpu.create(n);                 // the command buffer, written with fahrdraw's encoder
buffer image = gpu.create_image(W, H);        // a display buffer: shown, never downloaded
kernel k     = gpu.load(fahrdraw_raster);
gpu.dispatch(k, tiles, 64, [cmds, image], [W, H, count]);
gpu.present(image, W, H);
```

Every rule is exact: coordinates are fixed-point integers, coverage is decided by integer edge functions with a stated fill rule, and
blending is integer arithmetic. So an image is a function of its commands, and the same commands give the same pixels everywhere.

## How it is built

| Part | What it is | How it is trusted |
|---|---|---|
| The specification | What image a list of commands draws, in HOL4 | It is the definition |
| The kernels | FahrGPU kernels that draw the commands | Proved to compute the specification under FahrGPU's `dispatch` |
| The core | The command encoder and checker, in Pancake, compiled by CakeML | Proved against the specification |
| The C ABI | `fahrdraw.h`: a flat C99 header over the core's exported functions | A few trusted lines, as nanoFahr's `nf_vm.c` |
| The bindings | C, C++, Python, Rust, JavaScript, Zig, JVM, and nanoFahr's Fahr | Each wraps the same ABI; each is tested in CI |
| Presenting | Writing a frame to an image file first, then each platform's pixel copy | A few trusted lines per port |

## License

MIT. See [LICENSE](LICENSE).
