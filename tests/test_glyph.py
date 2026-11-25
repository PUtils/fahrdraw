"""The glyph command on FahrGPU's interpreter against the reference, through both kernels: random atlases (any coverage bytes), glyph
rects at every byte offset in a word, placed partly off the image, in random colours under both blend modes, mixed with rectangles
and images. Also the checker's refusals of glyph commands. Usage: test_glyph.py [--count N] [--seed S]."""
import argparse, os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'tools'))
sys.path.insert(0, here)
from fdtools import bins as B, commands as C, interp, kernel, reference  # noqa: E402
from test_raster import colour  # noqa: E402
from test_image import image_cmd  # noqa: E402


def glyph_cmd(r, w, h, src_len):
    """A valid glyph command over a w x h target, its coverages somewhere in a sources buffer of src_len words."""
    stride = r.randrange(1, 5)
    gw = r.randrange(1, 4 * stride + 1); gx = r.randrange(4 * stride - gw + 1)
    gh = r.randrange(1, 7)
    rows = (src_len - (gx + gw - 1) // 4 - 1) // stride + 1          # rows that fit when the atlas starts at word 0
    gy = r.randrange(max(1, rows - gh + 1))
    off = r.randrange(src_len - ((gy + gh - 1) * stride + (gx + gw - 1) // 4))
    return ('glyph', off, stride, gx, gy, gw, gh, r.randrange(w + 2), r.randrange(h + 2), colour(r))


def gscene(r):
    w, h = r.randrange(1, 20), r.randrange(1, 16)
    src = [r.getrandbits(32) if r.random() < 0.6 else
           r.choice([0, 0xFFFFFFFF]) for _ in range(r.randrange(90, 160))]
    cmds = []
    if r.random() < 0.7: cmds.append(('clear', colour(r)))
    for _ in range(r.randrange(1, 8)):
        k = r.random()
        if k < 0.15: cmds.append(('blend', r.randrange(2)))
        elif k < 0.25:
            xs, ys = sorted(r.randrange(w + 2) for _ in range(2)), sorted(r.randrange(h + 2) for _ in range(2))
            cmds.append(('rect', xs[0], ys[0], xs[1], ys[1], colour(r)))
        elif k < 0.32: cmds.append(image_cmd(r, w, h, len(src), True))
        else: cmds.append(glyph_cmd(r, w, h, len(src)))
    img = [0xFF000000 | r.getrandbits(24) if r.random() < 0.5 else 0 for _ in range(w * h)]
    return C.encode(w, h, cmds), img, src


def refusals():
    ok = ('glyph', 0, 2, 1, 0, 6, 2, 0, 0, C.rgba(255, 255, 255))
    wrong = 0
    try: C.check(C.encode(4, 4, [ok]), 4)
    except C.Refused: wrong += 1; print('REFUSED', ok)
    for i, v in [(2, 0), (2, 2049), (3, 3), (5, 0), (5, 8), (6, 0), (6, 2049), (4, 65535), (7, 2049), (8, 2049),
                 (9, 0x80FFFFFF)]:
        bad = list(ok); bad[i] = v
        try: C.check(C.encode(4, 4, [tuple(bad)]), 1 << 30); wrong += 1; print('NOT REFUSED', bad)
        except C.Refused: pass
    try: C.check(C.encode(4, 4, [ok]), 3); wrong += 1; print('NOT REFUSED: short sources')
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
    print('%d glyph scenes through both kernels, %d bad' % (len(scenes), bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
