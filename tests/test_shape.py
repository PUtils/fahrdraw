"""Shapes on FahrGPU's interpreter against the reference, through both kernels: triangles added by union and even-odd, fans of random
polygons, shapes painted in a colour or a gradient under both blend modes and any clip, painted twice, or never, with every other
command between. Then what a shape means, independently of the reference's triangles: a polygon's fan gives its even-odd inside at
every sample, by counting the edges a ray from the sample crosses, and a disc cut into triangles by union has no seam. Also the
checker's refusals.
Usage: test_shape.py [--count N] [--seed S] [--reference-only]."""
import argparse, math, os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.path.insert(0, os.path.join(here, '..', 'tools'))
from fdtools import bins as B, commands as C, interp, kernel, reference  # noqa: E402
from test_raster import colour  # noqa: E402
from test_image import image_cmd  # noqa: E402
from test_glyph import glyph_cmd  # noqa: E402
from test_gradient import paint_cmd  # noqa: E402
import test_clip  # noqa: E402


def fan(rule, ps):
    return [('cover', rule) + ps[0] + ps[i] + ps[i + 1] for i in range(1, len(ps) - 1)]


def shape_cmds(r, w, h):
    """One shape's commands: triangles and fans under either rule, then mostly the paint."""
    def pt():
        k = r.random()
        if k < 0.1: return (16 * r.randrange(w + 1), 16 * r.randrange(h + 1))                   # a pixel's corner
        if k < 0.4:                                                                              # a sample point: edges through it
            x, y = r.choice(reference.SAMPLES)
            return (16 * r.randrange(w) + x, 16 * r.randrange(h) + y)
        if k < 0.45: return (r.choice([0, 32767, 16 * w]), r.choice([0, 32767, 16 * h]))
        return (r.randrange(16 * w + 24), r.randrange(16 * h + 24))
    out = []
    for _ in range(r.randrange(1, 4)):
        rule, k = r.randrange(2), r.random()
        if k < 0.4: out.append(('cover', rule) + pt() + pt() + pt())
        elif k < 0.5: p = pt(); out.append(('cover', rule) + p + p + pt())                      # no area
        else: out += fan(rule, [pt() for _ in range(r.randrange(3, 7))])
    if r.random() < 0.9: out.append(('shape', colour(r)))
    return out


def sscene(r):
    w, h = r.randrange(1, 24), r.randrange(1, 16)
    src = [r.getrandbits(32) if r.random() < 0.6 else r.choice([0, 0xFFFFFFFF]) for _ in range(r.randrange(90, 160))]
    cmds = []
    if r.random() < 0.7: cmds.append(('clear', colour(r)))
    if r.random() < 0.7: cmds.append(('blend', 1))
    for _ in range(r.randrange(1, 6)):
        k = r.random()
        if k < 0.55:
            s = shape_cmds(r, w, h)
            if r.random() < 0.3: s.insert(r.randrange(len(s) + 1), test_clip.clip_cmd(r, w, h))   # a clip part-way through a shape
            if r.random() < 0.2: s.insert(r.randrange(len(s) + 1), ('rect', 0, 0, w, h, colour(r)))
            cmds += s
        elif k < 0.62: cmds.append(test_clip.clip_cmd(r, w, h))
        elif k < 0.7: cmds.append(('blend', r.randrange(2)))
        elif k < 0.82: cmds.append(paint_cmd(r, w, h, src))
        elif k < 0.88: cmds.append(('shape', colour(r)))                                          # an empty shape, or an unpainted one
        elif k < 0.92: cmds.append(('tri', *[r.randrange(16 * min(w, h) + 9) for _ in range(6)], colour(r)))
        elif k < 0.96: cmds.append(glyph_cmd(r, w, h, 90))
        else: cmds.append(image_cmd(r, w, h, 90, True))
    img = [0xFF000000 | r.getrandbits(24) if r.random() < 0.5 else 0 for _ in range(w * h)]
    return w, h, cmds, img, src


def polygons(r, count):
    """A fan under the even-odd rule, against a ray to the right of each sample; samples on an edge left out, as its rule is the
    triangle's."""
    bad = 0
    for _ in range(count):
        ps = [(r.randrange(160), r.randrange(160)) for _ in range(r.randrange(3, 10))]
        edges = list(zip(ps, ps[1:] + ps[:1]))
        for py in range(10):
            for px in range(10):
                want = have = 0
                for x, y in reference.SAMPLES:
                    X, Y = 16 * px + x, 16 * py + y
                    if any(reference.edge(*a, *b, X, Y) == 0 and min(a[0], b[0]) <= X <= max(a[0], b[0]) and
                           min(a[1], b[1]) <= Y <= max(a[1], b[1]) for a, b in edges): continue
                    want += sum((a[1] > Y) != (b[1] > Y) and (X - a[0]) * abs(b[1] - a[1]) < (b[0] - a[0]) * (Y - a[1]) * (1 if b[1] > a[1] else -1)
                                for a, b in edges) % 2
                    have += sum(reference.covers_at(c[2:], X, Y) for c in fan(1, ps)) % 2
                bad += want != have
    return bad


def seams(r, count):
    """A white disc cut into triangles about a point, on black: every pixel well inside it white, under either rule."""
    bad = 0
    for i in range(count):
        cx, cy, n = 160 + r.randrange(16), 160 + r.randrange(16), r.randrange(5, 14)
        ring = [(int(cx + 150 * math.cos(2 * math.pi * k / n)), int(cy + 150 * math.sin(2 * math.pi * k / n))) for k in range(n)]
        cmds = [('clear', 0xFF000000), ('blend', 1)] + [('cover', i % 2, cx, cy) + ring[k] + ring[(k + 1) % n] for k in range(n)] + [('shape', 0xFFFFFFFF)]
        img = reference.draw(C.encode(20, 20, cmds))
        bad += sum(img[20 * y + x] != 0xFFFFFFFF for y in range(7, 14) for x in range(7, 14))
    return bad


def refusals():
    wrong, v = 0, (0, 0, 16, 0, 0, 16)
    for ok in [('cover', 0) + v, ('cover', 1) + v, ('cover', 0) + (C.MAX_FIXED - 1,) * 6, ('shape', 0), ('shape', 0xFFFFFFFF)]:
        try: C.check(C.encode(4, 4, [ok]))
        except C.Refused: wrong += 1; print('REFUSED', ok)
    for bad in [('cover', 2) + v, ('cover', 0xFFFFFFFF) + v, ('shape', 0x00000001)] + \
               [('cover', 0) + v[:i] + (C.MAX_FIXED,) + v[i + 1:] for i in range(6)]:
        try: C.check(C.encode(4, 4, [bad])); wrong += 1; print('NOT REFUSED', bad)
        except C.Refused: pass
    return wrong


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--count', type=int, default=300)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--reference-only', action='store_true', help='check the reference against the meaning only, no kernels')
    a = ap.parse_args()
    r = random.Random(a.seed)
    assert list(reference.SAMPLES) == kernel.SAMPLES
    assert sorted(x for x, _ in kernel.SAMPLES) == sorted(y for _, y in kernel.SAMPLES) == list(range(16))
    bad = polygons(r, 60) + seams(r, 20) + refusals()
    if bad: print('REFERENCE DISAGREES WITH THE MEANING', bad)
    scenes = [sscene(r) for _ in range(a.count)]
    if not a.reference_only:
        wants = [reference.draw(C.encode(w, h, cmds), img, src) for w, h, cmds, img, src in scenes]
        raster = interp.run([(C.encode(w, h, cmds), img, None, None, src) for w, h, cmds, img, src in scenes])
        tjobs = []
        for w, h, cmds, img, src in scenes:
            words = C.encode(w, h, cmds)
            bw = B.bins(words, r.choice([1, 2, 3, 4, 5, 8, 16, 2048]), len(src))
            tjobs.append((words, img, [bw], bw[3], src))
        tiled = interp.run(tjobs, kernel.tiled())
        for (w, h, cmds, img, src), want, h1, h2 in zip(scenes, wants, raster, tiled):
            for name, have in (('raster', h1), ('tiled', h2)):
                if have != want:
                    bad += 1
                    if bad <= 3: print('MISMATCH', name, cmds, [i for i in range(len(want)) if have is None or have[i] != want[i]][:8])
    print('%d shape scenes%s, %d bad' % (len(scenes), '' if a.reference_only else ' through both kernels', bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
