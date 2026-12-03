"""The Python binding, end to end: random scenes written through it (and so through the library's encoder) give the reference
encoder's words, the library's checker accepts them, and FahrGPU's interpreter, running the library's kernel words on them, draws the
reference's image. Also gradient, clip and shape scenes written through it give the reference encoder's words, and its angle tables are the
reference's. Usage: test_binding.py [--count N] [--seed S]."""
import argparse, os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'tools'))
sys.path.insert(0, os.path.join(here, '..', 'bindings', 'python'))
import fahrdraw  # noqa: E402
from fdtools import commands as C, interp, reference  # noqa: E402
from test_raster import scene  # noqa: E402
import test_gradient  # noqa: E402
import test_clip  # noqa: E402
import test_shape  # noqa: E402

def clip_scene(r):
    w, h, cmds, _img, src = test_clip.cscene(r)
    return C.encode(w, h, cmds), src

def shape_scene(r):
    w, h, cmds, _img, src = test_shape.sscene(r)
    return C.encode(w, h, cmds), src

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--count', type=int, default=300)
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    r = random.Random(a.seed)
    jobs, bad = [], 0
    for _ in range(a.count):
        words, img = scene(r)
        w, h, cmds = C.check(words)
        b = fahrdraw.Buffer(w, h, len(words))
        for c in cmds:
            op = c[0]
            if op == C.CLEAR: b.clear(c[1])
            elif op == C.RECT: b.rect(*c[1:])
            elif op == C.TRI: b.tri(*c[1:])
            else: b.blend(c[1])
        got = b.words()
        if got != words or fahrdraw.check(got) != (w, h, len(cmds)): bad += 1; continue
        jobs.append((got, img))
    for i in range(3 * a.count):
        words, src = test_gradient.gscene(r)[::2] if i < a.count else clip_scene(r) if i < 2 * a.count else shape_scene(r)
        w, h, cmds = C.check(words, len(src))
        b = fahrdraw.Buffer(w, h, len(words))
        for c in cmds:
            op = c[0]
            if op == C.CLEAR: b.clear(c[1])
            elif op == C.RECT: b.rect(*c[1:])
            elif op == C.TRI: b.tri(*c[1:])
            elif op == C.BLEND: b.blend(c[1])
            elif op == C.IMAGE: b.image(*c[1:])
            elif op == C.GLYPH: b.glyph(*c[1:])
            elif op == C.PAINT: b.paint(*c[1:])
            elif op == C.CLIP: b.clip(*c[1:])
            elif op == C.COVER: b.cover(*c[1:])
            else: b.shape(*c[1:])
        if b.words() != words: bad += 1
    for steps in (0, 63, 64, 65, 256, 257):
        if fahrdraw.angle_table(steps) != (reference.angle_table(steps) if steps in (64, 256) else None): bad += 1
    assert fahrdraw.kernel() == interp.kernel.words(interp.kernel.raster())
    images = interp.run(jobs)
    for (words, img), have in zip(jobs, images):
        if have != reference.draw(words, img): bad += 1
    print('%d scenes through the binding, %d wrong' % (a.count, bad))
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
