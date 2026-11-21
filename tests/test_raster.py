"""The raster kernel on FahrGPU's interpreter against the reference, on random scenes: rectangles, triangles of either winding,
degenerate ones, vertices at the ends of the fixed-point range, translucent tilings (where a pixel drawn twice would show), blend
modes switched midway, and images that start non-zero. Also the checker's refusals. Usage: test_raster.py [--count N] [--seed S]."""
import argparse, os, random, sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'tools'))
from fdtools import commands as C, interp, reference  # noqa: E402
from test_rule import fan, grid  # noqa: E402

def colour(r):
    a = r.choice([0, 255, r.randrange(256)])
    return C.rgba(r.randrange(256), r.randrange(256), r.randrange(256), a)

def scene(r):
    w, h = r.randrange(1, 24), r.randrange(1, 20)
    cmds = []
    if r.random() < 0.7: cmds.append(('clear', colour(r)))
    for _ in range(r.randrange(0, 8)):
        k = r.random()
        if k < 0.15: cmds.append(('blend', r.randrange(2)))
        elif k < 0.4:
            xs, ys = sorted(r.randrange(w + 2) for _ in range(2)), sorted(r.randrange(h + 2) for _ in range(2))
            cmds.append(('rect', xs[0], ys[0], xs[1], ys[1], colour(r)))
        elif k < 0.5:     # a degenerate triangle: draws nothing
            x, y = r.randrange(w * 16), r.randrange(h * 16)
            cmds.append(('tri', x, y, x + 5, y + 5, x + 10, y + 10, colour(r)))
        elif k < 0.6:     # vertices at the ends of the range
            v = [r.choice([0, C.MAX_FIXED - 1, r.randrange(C.MAX_FIXED)]) for _ in range(6)]
            cmds.append(('tri', *v, colour(r)))
        else:
            v = [r.randrange(-16, w * 16 + 16) for _ in range(3)] + [r.randrange(-16, h * 16 + 16) for _ in range(3)]
            v = [min(max(x, 0), C.MAX_FIXED - 1) for x in v]
            cmds.append(('tri', v[0], v[3], v[1], v[4], v[2], v[5], colour(r)))
    if r.random() < 0.3:  # a translucent tiling, drawn source-over: a pixel drawn twice would come out darker
        cmds.append(('blend', 1))
        col = C.rgba(200, 40, 40, 100)
        for t in (fan(r, w, h) if r.random() < 0.5 else grid(r, w, h)):
            v = [t[0:2], t[2:4], t[4:6]]
            k = r.randrange(3)
            v = v[k:] + v[:k]                    # each edge of a tiling in each of the three places of a command
            if r.random() < 0.5: v = v[::-1]     # and either winding
            cmds.append(('tri', *v[0], *v[1], *v[2], col))
    img = [r.getrandbits(32) & 0x00FFFFFF | 0xFF000000 if r.random() < 0.5 else 0 for _ in range(w * h)]
    img = [p if C.premultiplied(p) else 0xFF000000 for p in img]
    return C.encode(w, h, cmds), img

def refusals():
    ok = C.encode(4, 4, [('clear', C.rgba(1, 2, 3))])
    bad = [ok[:4], [0] + ok[1:], ok[:2] + [2] + ok[3:], ok + [0], C.encode(0, 4, []), C.encode(4, C.MAX_SIDE + 1, []),
           C.encode(4, 4, [('clear', 0x10FF0000)]), C.encode(4, 4, [('blend', 2)]), ok[:5] + [9, 0],
           C.encode(4, 4, [('tri', 0, 0, C.MAX_FIXED, 0, 0, 16, C.rgba(1, 1, 1))]),
           C.encode(4, 4, [('rect', 0, 0, C.MAX_SIDE + 1, 1, C.rgba(1, 1, 1))])]
    wrong = 0
    for words in bad:
        try: C.check(words); wrong += 1; print('NOT REFUSED', words)
        except C.Refused: pass
    return wrong

def blends(tris=False):
    """Source-over for every source alpha and every destination value: pixel (x, y) starts grey x of alpha x, and row y has a
    rectangle (or two triangles, so the triangle's path is checked too) of alpha y drawn over it, its colour channels y, y // 2, 0."""
    w = h = 256
    cmds = [('blend', 1)]
    for y in range(h):
        col = y | ((y // 2) << 8) | (y << 24)
        if tris:
            cmds += [('tri', 0, 16 * y, 16 * w, 16 * y, 16 * w, 16 * y + 16, col),
                     ('tri', 0, 16 * y, 16 * w, 16 * y + 16, 0, 16 * y + 16, col)]
        else:
            cmds.append(('rect', 0, y, w, y + 1, col))
    img = [(t % w) * 0x01010101 for t in range(w * h)]
    return C.encode(w, h, cmds), img

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--count', type=int, default=500)
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    r = random.Random(a.seed)
    jobs = [blends(), blends(True)] + [scene(r) for _ in range(a.count)]
    got = interp.run(jobs)
    bad = 0
    for i, ((words, img), g) in enumerate(zip(jobs, got)):
        want = reference.draw(words, img)
        if g != want:
            bad += 1
            if bad <= 3: print('MISMATCH scene %d: %s' % (i, C.check(words)))
    wrong = refusals()
    print('%d scenes on the interpreter, %d wrong; %d buffers not refused that should be' % (len(jobs), bad, wrong))
    return 1 if bad or wrong else 0

if __name__ == '__main__':
    sys.exit(main())
