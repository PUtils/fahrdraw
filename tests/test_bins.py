"""The library's binner (core/fd.pnk's bins, through fd_bins) against the reference binner (tools/fdtools/bins.py), and the library's
tiled kernel on FahrGPU's interpreter: random scenes written through the Python binding, binned at tile sizes from 1 to bigger than
the image, every bins word the reference's, sizes outside 1 to 2048 refused, and every image the specification's.
Usage: test_bins.py [--count N] [--seed S]."""
import argparse, os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'tools'))
sys.path.insert(0, os.path.join(here, '..', 'bindings', 'python'))
sys.path.insert(0, here)
import fahrdraw  # noqa: E402
from fdtools import bins as B, commands as C, interp, kernel, reference  # noqa: E402
from test_raster import scene  # noqa: E402
from test_image import iscene  # noqa: E402
from test_glyph import gscene  # noqa: E402
import test_gradient, test_clip, test_shape  # noqa: E402,E401

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--count', type=int, default=300)
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    r = random.Random(a.seed)
    assert fahrdraw.kernel_tiled() == kernel.words(kernel.tiled())
    bad, binnings, jobs, wants = 0, 0, [], []
    for _ in range(a.count):
        k = r.random()
        if k < 0.25: (words, img), src = scene(r), [0]
        elif k < 0.4: words, img, src = iscene(r)
        elif k < 0.55: words, img, src = gscene(r)
        elif k < 0.65: words, img, src = test_gradient.gscene(r)
        else:
            w, h, cmds, img, src = test_clip.cscene(r) if k < 0.75 else test_shape.sscene(r)
            words = C.encode(w, h, cmds)
        w, h, cmds = C.check(words, len(src))
        b = fahrdraw.Buffer(w, h, len(words))
        for c in cmds:
            op = c[0]
            if op == C.CLEAR: b.clear(c[1])
            elif op == C.RECT: b.rect(*c[1:])
            elif op == C.TRI: b.tri(*c[1:])
            elif op == C.IMAGE: b.image(*c[1:])
            elif op == C.GLYPH: b.glyph(*c[1:])
            elif op == C.BLEND: b.blend(c[1])
            elif op == C.PAINT: b.paint(*c[1:])
            elif op == C.CLIP: b.clip(*c[1:])
            elif op == C.COVER: b.cover(*c[1:])
            else: b.shape(c[1])
        for T in (1, 2, 3, 5, 8, 16, 2048, r.randrange(1, 40)):
            got, longest = b.bins(T)
            want = B.bins(words, T, len(src))
            binnings += 1
            if got != want or longest != want[3]: bad += 1
        for T in (0, 2049, 0xFFFFFFFF):
            try:
                b.bins(T)
                bad += 1
            except fahrdraw.FdError as e:
                bad += e.code != 11
        bw, longest = b.bins(r.choice([1, 2, 4, 7, 16]))
        jobs.append((words, img, [bw], longest, src))
        wants.append(reference.draw(words, img, src))
    for want, have in zip(wants, interp.run(jobs, kernel.tiled())):
        if have != want: bad += 1
    print('%d binnings and %d tiled images through the library, %d wrong' % (binnings, a.count, bad))
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
