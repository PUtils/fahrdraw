"""The fill rule: pixels on shared edges and vertices are drawn exactly once. Triangle fans around a centre, and grids of triangles,
in the reference, at random positions including ones on pixel centres."""
import os, random, sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'tools'))
from fdtools.reference import covers  # noqa: E402

def count(tris, w, h):
    return [[sum(covers(t, x, y) for t in tris) for x in range(w)] for y in range(h)]

def fan(r, w, h):
    cx, cy = r.randrange(w * 16), r.randrange(h * 16)
    if r.random() < 0.5: cx, cy = (cx // 16) * 16 + 8, (cy // 16) * 16 + 8      # the centre on a pixel centre
    pts = [(0, 0), (w * 16 - 1, 0), (w * 16 - 1, h * 16 - 1), (0, h * 16 - 1)]
    ring = []                                                                     # points around the border, in order
    for i in range(4):
        a, b = pts[i], pts[(i + 1) % 4]
        n = r.randrange(1, 4)
        ring += [(a[0] + (b[0] - a[0]) * k // n, a[1] + (b[1] - a[1]) * k // n) for k in range(n)]
    return [(cx, cy, *ring[i], *ring[(i + 1) % len(ring)]) for i in range(len(ring))]

def grid(r, w, h):
    xs = sorted(set([0, w * 16 - 1] + [r.randrange(w * 16) for _ in range(2)]))
    ys = sorted(set([0, h * 16 - 1] + [r.randrange(h * 16) for _ in range(2)]))
    if r.random() < 0.5: xs = sorted(set([0, w * 16 - 1] + [x * 16 + 8 for x in range(0, w, 3)]))   # edges through pixel centres
    if r.random() < 0.5: ys = sorted(set([0, h * 16 - 1] + [y * 16 + 8 for y in range(0, h, 3)]))
    tris = []
    for i in range(len(xs) - 1):
        for j in range(len(ys) - 1):
            a, b, c, d = (xs[i], ys[j]), (xs[i + 1], ys[j]), (xs[i + 1], ys[j + 1]), (xs[i], ys[j + 1])
            if r.random() < 0.5: tris += [(*a, *b, *c), (*a, *c, *d)]
            else: tris += [(*a, *b, *d), (*b, *c, *d)]
    return tris

def main():
    r = random.Random(1)
    bad = 0
    for k in range(400):
        w, h = r.randrange(1, 12), r.randrange(1, 12)
        tris = fan(r, w, h) if k % 2 else grid(r, w, h)
        if r.random() < 0.5: tris = [(t[0], t[1], t[4], t[5], t[2], t[3]) for t in tris]   # either winding
        c = count(tris, w, h)
        if any(v != 1 for row in c for v in row):
            bad += 1
            if bad <= 3: print('not drawn exactly once:', w, h, tris, c)
    print('400 tilings, %d wrong' % bad)
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
