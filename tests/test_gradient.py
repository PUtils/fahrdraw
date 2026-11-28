"""Gradient paint on FahrGPU's interpreter against the reference, through both kernels: linear, radial and conic gradients with
random stops (in order or not, colours premultiplied or not, positions past a turn), the standard angle tables and random ones, set
and reset between rectangles, triangles, glyphs and images under both blend modes; points anywhere in the fixed-point range, so
near, far and on the pixels. Also the checker's refusals of paint commands. Usage: test_gradient.py [--count N] [--seed S]."""
import argparse, os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'tools'))
sys.path.insert(0, here)
from fdtools import bins as B, commands as C, interp, kernel, reference  # noqa: E402
from test_raster import colour  # noqa: E402
from test_image import image_cmd  # noqa: E402
from test_glyph import glyph_cmd  # noqa: E402


def point(r, w, h):
    """A point in 1/16 pixel: mostly on or near the image, sometimes anywhere in the fixed-point range."""
    if r.random() < 0.8: return r.randrange(-40, 16 * w + 40) % C.MAX_FIXED, r.randrange(-40, 16 * h + 40) % C.MAX_FIXED
    return r.randrange(C.MAX_FIXED), r.randrange(C.MAX_FIXED)


def stops(r):
    n = r.choice([1, 2, 2, 3, 4, r.randrange(1, 12)])
    pos = sorted(r.randrange(C.TURN + 1) for _ in range(n))
    if r.random() < 0.3: pos[0], pos[-1] = 0, C.TURN
    if r.random() < 0.15: pos = [r.choice([r.randrange(C.TURN + 1), r.getrandbits(32)]) for _ in range(n)]
    if n > 2 and r.random() < 0.2: pos[1] = pos[2]                          # a hard edge
    out = []
    for p in pos: out += [p, colour(r) if r.random() < 0.85 else r.getrandbits(32)]
    return out


def table(r, tn):
    if r.random() < 0.8: return reference.angle_table(tn)
    return [r.getrandbits(32) if r.random() < 0.3 else r.randrange(16385) for _ in range(tn + 1)]


def paint_cmd(r, w, h, src):
    """A valid paint command, its stops (and table) appended to the sources src."""
    kind = r.choice([1, 1, 2, 2, 3, 3, 0])
    if kind == 0: return ('paint', 0, 0, 0, 0, 0, 0, 0, 0, 0)
    off = len(src)
    st = stops(r); src += st
    a, b = point(r, w, h)
    if kind == 1:
        c, d = point(r, w, h)
        if (c, d) == (a, b): c = (c + 1) % C.MAX_FIXED
        return ('paint', 1, off, len(st) // 2, a, b, c, d, 0, 0)
    if kind == 2:
        return ('paint', 2, off, len(st) // 2, a, b, r.choice([r.randrange(1, 16 * max(w, h) + 1), r.randrange(1, C.MAX_FIXED)]), 0, 0, 0)
    tn = r.choice([64, 256])
    toff = len(src); src += table(r, tn)
    return ('paint', 3, off, len(st) // 2, a, b, r.randrange(C.TURN), 0, toff, tn)


def gscene(r):
    w, h = r.randrange(1, 24), r.randrange(1, 16)
    src = [r.getrandbits(32) if r.random() < 0.6 else r.choice([0, 0xFFFFFFFF]) for _ in range(r.randrange(90, 160))]
    cmds = []
    if r.random() < 0.7: cmds.append(('clear', colour(r)))
    if r.random() < 0.85: cmds.append(paint_cmd(r, w, h, src))
    for _ in range(r.randrange(1, 9)):
        k = r.random()
        if k < 0.15: cmds.append(paint_cmd(r, w, h, src))
        elif k < 0.25: cmds.append(('blend', r.randrange(2)))
        elif k < 0.55:
            if r.random() < 0.5: xs, ys = [0, w], [0, h]
            else: xs, ys = sorted(r.randrange(w + 2) for _ in range(2)), sorted(r.randrange(h + 2) for _ in range(2))
            cmds.append(('rect', xs[0], ys[0], xs[1], ys[1], colour(r)))
        elif k < 0.75:
            v = [r.randrange(-30, 16 * w + 30) % C.MAX_FIXED if i % 2 == 0 else r.randrange(-30, 16 * h + 30) % C.MAX_FIXED
                 for i in range(6)]
            cmds.append(('tri', *v, colour(r)))
        elif k < 0.9: cmds.append(glyph_cmd(r, w, h, 90))
        else: cmds.append(image_cmd(r, w, h, 90, True))
    img = [0xFF000000 | r.getrandbits(24) if r.random() < 0.5 else 0 for _ in range(w * h)]
    return C.encode(w, h, cmds), img, src


def refusals():
    src_len = 200
    good = [('paint', 0, 0, 0, 0, 0, 0, 0, 0, 0), ('paint', 1, 0, 3, 0, 0, 100, 50, 0, 0), ('paint', 2, 10, 2, 5, 5, 1, 0, 0, 0),
            ('paint', 3, 0, 1, 32767, 32767, 65535, 0, 100, 64), ('paint', 3, 0, 1, 0, 0, 0, 0, 0, 64)]
    wrong = 0
    for ok in good:
        try: C.check(C.encode(4, 4, [ok]), src_len)
        except C.Refused: wrong += 1; print('REFUSED', ok)
    bad = [('paint', 4, 0, 1, 0, 0, 1, 1, 0, 0), ('paint', 0, 1, 0, 0, 0, 0, 0, 0, 0), ('paint', 0, 0, 0, 0, 0, 0, 0, 0, 64),
           ('paint', 1, 0, 0, 0, 0, 1, 1, 0, 0), ('paint', 1, 0, 257, 0, 0, 1, 1, 0, 0), ('paint', 1, 0, 1, 5, 5, 5, 5, 0, 0),
           ('paint', 1, 0, 1, 32768, 0, 1, 1, 0, 0), ('paint', 1, 0, 1, 0, 0, 32768, 1, 0, 0), ('paint', 1, 0, 1, 0, 0, 1, 1, 1, 0),
           ('paint', 2, 0, 1, 0, 0, 0, 0, 0, 0), ('paint', 2, 0, 1, 0, 0, 32768, 0, 0, 0), ('paint', 2, 0, 1, 0, 0, 5, 1, 0, 0),
           ('paint', 3, 0, 1, 0, 0, 65536, 0, 0, 64), ('paint', 3, 0, 1, 0, 0, 0, 0, 0, 65), ('paint', 3, 0, 1, 0, 0, 0, 1, 0, 64)]
    for c in bad:
        try: C.check(C.encode(4, 4, [c]), 1 << 30); wrong += 1; print('NOT REFUSED', c)
        except C.Refused: pass
    for c in [('paint', 1, 195, 3, 0, 0, 1, 1, 0, 0), ('paint', 3, 0, 1, 0, 0, 0, 0, 136, 64)]:
        try: C.check(C.encode(4, 4, [c]), src_len); wrong += 1; print('NOT REFUSED: short sources', c)
        except C.Refused: pass
    return wrong


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--count', type=int, default=300)
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    r = random.Random(a.seed)
    scenes = [gscene(r) for _ in range(a.count)]
    raster = interp.run([(words, img, None, None, src) for words, img, src in scenes])
    tjobs = []
    for words, img, src in scenes:
        bw = B.bins(words, r.choice([1, 2, 3, 4, 5, 8, 16, 2048]), len(src))
        tjobs.append((words, img, [bw], bw[3], src))
    tiled = interp.run(tjobs, kernel.tiled())
    bad = 0
    for (words, img, src), h1, h2 in zip(scenes, raster, tiled):
        want = reference.draw(words, img, src)
        for name, have in (('raster', h1), ('tiled', h2)):
            if have != want:
                bad += 1
                if bad <= 3: print('MISMATCH', name, words, [i for i in range(len(want)) if have is None or have[i] != want[i]][:8])
    bad += refusals()
    print('%d gradient scenes through both kernels, %d bad' % (len(scenes), bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
