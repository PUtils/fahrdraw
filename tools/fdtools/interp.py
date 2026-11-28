"""Running a command buffer through the raster kernel on FahrGPU's interpreter: nanoFahr's proved gpu.pnk, with its loader, compiled
into build/fdinterp by `make`. Each dispatch is one line to the harness: the kernel's words, the buffers and the arena, laid out as
nanoFahr's loader test lays them out; the harness loads the kernel, lays out the dispatch, runs it and prints every cell."""
import os
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'third_party', 'nanoFahr', 'hol', 'gpu', 'interp', 'test'))
from check import line_of, regs_of, sdepth          # noqa: E402
from checkload import image as cells_of, scells     # noqa: E402

from . import kernel                                  # noqa: E402
from .commands import check                           # noqa: E402

VM = os.path.join(ROOT, 'build', 'fdinterp')
GS = 64


def layout(words, img, body=None, extra=None, bound=None, src=None):
    """One harness line for a dispatch of the raster kernel: the command buffer, the image, the sources (one word if none), then any
    extra buffers; the first bound the command count unless given, the second the most stop pairs a gradient walks."""
    body = body or kernel.raster()
    src = list(src) if src else [0]
    w, h, cmds = check(words, len(src))
    bufs = [list(words), list(img), src] + [list(x) for x in (extra or [])]
    kw = kernel.words(body)
    nr = max(regs_of(body, set()) | {-1}) + 1
    ng = (w * h + GS - 1) // GS
    cap = 8 + scells(body)
    asz = GS * nr + GS * sdepth(body) * 5 + GS
    cells, where = cells_of(kw, cap, asz, bufs, list(range(len(bufs))), [len(cmds) if bound is None else bound, kernel.MAX_STOPS - 1], ng, GS)
    return line_of(cells), where


def run(jobs, body=None):
    """jobs: (words, image) pairs, or (words, image, extra buffers, bound, sources). The images the interpreter leaves, in order; None for a
    dispatch the loader or prep refused."""
    lines, wheres = [], []
    for job in jobs:
        words, img = job[0], job[1]
        line, where = layout(words, img, body, *job[2:])
        lines.append(line)
        wheres.append((where[1], len(img)))
    out = subprocess.run([VM], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=3600)
    got = out.stdout.splitlines()
    if len(got) != len(jobs):
        raise RuntimeError('interpreter gave %d results for %d dispatches: %s' % (len(got), len(jobs), out.stderr[-300:]))
    res = []
    for g, (at, n) in zip(got, wheres):
        cells = [int(x, 16) for x in g.split()]
        res.append([cells[at // 8 + i] for i in range(n)] if cells[33] == 3 else None)
    return res
