"""Clipping rectangles on FahrGPU's interpreter against the reference, through both kernels: clips set and replaced between every
other command (clear, rectangles, triangles, images, glyphs, gradient paints) under both blend modes; clips empty, inverted, the
whole image, past its edges and one pixel wide. Each scene is also checked against what a clip means, independently of the
reference's loop: a pixel outside every clip in force at a draw keeps that draw's result out. Also the checker's refusals.
Usage: test_clip.py [--count N] [--seed S]."""
import argparse, os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'tools'))
sys.path.insert(0, here)
from fdtools import bins as B, commands as C, interp, kernel, reference  # noqa: E402
from test_raster import colour  # noqa: E402
from test_image import image_cmd  # noqa: E402
from test_glyph import glyph_cmd  # noqa: E402
from test_gradient import paint_cmd  # noqa: E402


def clip_cmd(r, w, h):
    k = r.random()
    if k < 0.15: return ('clip', 0, 0, w, h)
    if k < 0.25: return ('clip', 0, 0, C.MAX_SIDE, C.MAX_SIDE)
    if k < 0.35:                                              # empty or inverted
        x, y = r.randrange(w + 1), r.randrange(h + 1)
        return ('clip', x, y, r.randrange(x + 1), r.randrange(y + 1))
    if k < 0.45:                                              # one pixel wide or high
        x, y = r.randrange(w), r.randrange(h)
        return ('clip', x, 0, x + 1, h) if r.random() < 0.5 else ('clip', 0, y, w, y + 1)
    xs, ys = sorted(r.randrange(w + 3) for _ in range(2)), sorted(r.randrange(h + 3) for _ in range(2))
    return ('clip', xs[0], ys[0], xs[1], ys[1])


def cscene(r):
    w, h = r.randrange(1, 24), r.randrange(1, 16)
    src = [r.getrandbits(32) if r.random() < 0.6 else r.choice([0, 0xFFFFFFFF]) for _ in range(r.randrange(90, 160))]
    cmds = []
    if r.random() < 0.5: cmds.append(clip_cmd(r, w, h))
    if r.random() < 0.7: cmds.append(('clear', colour(r)))
    for _ in range(r.randrange(1, 10)):
        k = r.random()
        if k < 0.25: cmds.append(clip_cmd(r, w, h))
        elif k < 0.32: cmds.append(('clear', colour(r)))
        elif k < 0.4: cmds.append(('blend', r.randrange(2)))
        elif k < 0.47: cmds.append(paint_cmd(r, w, h, src))
        elif k < 0.67:
            xs, ys = sorted(r.randrange(w + 2) for _ in range(2)), sorted(r.randrange(h + 2) for _ in range(2))
            cmds.append(('rect', xs[0], ys[0], xs[1], ys[1], colour(r)))
        elif k < 0.82:
            v = [r.randrange(-30, 16 * w + 30) % C.MAX_FIXED if i % 2 == 0 else r.randrange(-30, 16 * h + 30) % C.MAX_FIXED
                 for i in range(6)]
            cmds.append(('tri', *v, colour(r)))
        elif k < 0.92: cmds.append(glyph_cmd(r, w, h, 90))
        else: cmds.append(image_cmd(r, w, h, 90, True))
    img = [0xFF000000 | r.getrandbits(24) if r.random() < 0.5 else 0 for _ in range(w * h)]
    return w, h, cmds, img, src


def unclipped(cmds, px, py):
    """The commands as pixel (px, py) sees them with clips taken away: each draw a clip leaves it out of dropped."""
    out, inside = [], True
    for c in cmds:
        if c[0] == 'clip': inside = c[1] <= px < c[3] and c[2] <= py < c[4]
        elif c[0] in ('blend', 'paint') or inside: out.append(c)
    return out


def meaning(w, h, cmds, img, src):
    """The image per pixel, each pixel drawn by the reference with no clips and only the draws its clips let through."""
    ops = {'clear': C.CLEAR, 'rect': C.RECT, 'tri': C.TRI, 'blend': C.BLEND, 'image': C.IMAGE, 'glyph': C.GLYPH, 'paint': C.PAINT}
    return [reference.pixel([(ops[c[0]],) + tuple(c[1:]) for c in unclipped(cmds, t % w, t // w)], t % w, t // w, img[t], src)
            for t in range(w * h)]


def refusals():
    wrong = 0
    for ok in [('clip', 0, 0, 0, 0), ('clip', 5, 5, 1, 1), ('clip', 0, 0, C.MAX_SIDE, C.MAX_SIDE)]:
        try: C.check(C.encode(4, 4, [ok]))
        except C.Refused: wrong += 1; print('REFUSED', ok)
    for bad in [('clip', C.MAX_SIDE + 1, 0, 0, 0), ('clip', 0, 0, 0, C.MAX_SIDE + 1), ('clip', 0, 0, 1 << 31, 1)]:
        try: C.check(C.encode(4, 4, [bad])); wrong += 1; print('NOT REFUSED', bad)
        except C.Refused: pass
    try: C.check(C.encode(4, 4, [('clip', 0, 0, 1, 1)])[:-1]); wrong += 1; print('NOT REFUSED: short clip')
    except C.Refused: pass
    return wrong


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--count', type=int, default=300)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--reference-only', action='store_true', help='check the reference against the meaning only, no kernels')
    a = ap.parse_args()
    r = random.Random(a.seed)
    scenes = [cscene(r) for _ in range(a.count)]
    bad = 0
    wants = []
    for w, h, cmds, img, src in scenes:
        want = reference.draw(C.encode(w, h, cmds), img, src)
        wants.append(want)
        if want != meaning(w, h, cmds, img, src):
            bad += 1
            if bad <= 3: print('REFERENCE DISAGREES WITH THE MEANING', w, h, cmds)
    if not a.reference_only:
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
    bad += refusals()
    print('%d clip scenes%s, %d bad' % (len(scenes), '' if a.reference_only else ' through both kernels', bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
