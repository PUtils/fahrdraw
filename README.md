<h1><img src="docs/logo/fahrdraw.svg" alt="fahrdraw" height="64"></h1>

A rendering library for [FahrGPU](https://github.com/PUtils/nanoFahr/blob/main/docs/design/graphics.md), the exact GPU machine of
nanoFahr: draw commands in, a display buffer of pixels out, the same image on every GPU and on FahrGPU's interpreter on the CPU. The
core is proved, and it is called from many languages through one flat C ABI, as [Dragoman](https://github.com/Pr1nted/dragoman) is.

**Status: design.** Nothing is built yet. [docs/design.md](docs/design.md) is the plan; this page will say what is proved and tested
as it is.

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
