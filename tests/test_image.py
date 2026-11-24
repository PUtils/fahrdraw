"""The image command on FahrGPU's interpreter against the reference: random sources buffers (any words, premultiplied or not, so the
channel clamp is exercised), images at offsets with strides wider than their rows, source rects stretched up and down over
destination rects that run off the image, both filters, every kind of opacity, under both blend modes, mixed with the other commands.
Also the checker's refusals of image commands. Usage: test_image.py [--count N] [--seed S]."""
import argparse, os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'tools'))
sys.path.insert(0, here)
from fdtools import commands as C, interp, reference  # noqa: E402
from test_raster import colour  # noqa: E402

def image_cmd(r, w, h, src_len, place):
    """A valid image command over a w x h target, its image somewhere in a sources buffer of src_len words."""
    iw, ih = r.randrange(1, 9), r.randrange(1, 9)
    stride = iw + r.choice([0, 0, r.randrange(4)])
    off = r.randrange(src_len - ((ih - 1) * stride + iw) + 1)
    sx0 = r.randrange(iw); sx1 = r.randrange(sx0 + 1, iw + 1)
    sy0 = r.randrange(ih); sy1 = r.randrange(sy0 + 1, ih + 1)
    xs = sorted(r.randrange(w + 3) for _ in range(2)); ys = sorted(r.randrange(h + 3) for _ in range(2))
    opa = r.choice([255, 0, 128, r.randrange(256)])
    return ('image', off, iw, ih, stride, xs[0], ys[0], xs[1], ys[1], sx0, sy0, sx1, sy1, r.randrange(2), opa)

def iscene(r):
    w, h = r.randrange(1, 20), r.randrange(1, 16)
    src = [r.getrandbits(32) if r.random() < 0.3 else C.rgba(r.randrange(256), r.randrange(256), r.randrange(256), r.randrange(256))
           for _ in range(r.randrange(90, 160))]
    cmds = []
    if r.random() < 0.7: cmds.append(('clear', colour(r)))
    for _ in range(r.randrange(1, 7)):
        k = r.random()
        if k < 0.15: cmds.append(('blend', r.randrange(2)))
        elif k < 0.3:
            xs, ys = sorted(r.randrange(w + 2) for _ in range(2)), sorted(r.randrange(h + 2) for _ in range(2))
            cmds.append(('rect', xs[0], ys[0], xs[1], ys[1], colour(r)))
        else: cmds.append(image_cmd(r, w, h, len(src), True))
    img = [0xFF000000 | r.getrandbits(24) if r.random() < 0.5 else 0 for _ in range(w * h)]
    return C.encode(w, h, cmds), img, src

def refusals():
    ok = ('image', 0, 2, 2, 2, 0, 0, 4, 4, 0, 0, 2, 2, 1, 255)
    wrong = 0
    try: C.check(C.encode(4, 4, [ok]), 4)
    except C.Refused: wrong += 1; print('REFUSED', ok)
    for i, v in [(2, 0), (3, 0), (2, 2049), (4, 1), (5, 2049), (9, 2), (10, 2), (11, 3), (12, 0), (13, 2), (14, 256), (1, 1)]:
        bad = list(ok); bad[i] = v
        try: C.check(C.encode(4, 4, [tuple(bad)]), 4); wrong += 1; print('NOT REFUSED', bad)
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
    scenes = [iscene(r) for _ in range(a.count)]
    got = interp.run([(words, img, None, None, src) for words, img, src in scenes])
    bad = 0
    for (words, img, src), have in zip(scenes, got):
        want = reference.draw(words, img, src)
        if have != want:
            bad += 1
            if bad <= 3: print('MISMATCH', words, src[:8], [i for i in range(len(want)) if have is None or have[i] != want[i]][:8])
    bad += refusals()
    print('%d image scenes, %d bad' % (len(scenes), bad))
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
