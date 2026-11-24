"""The tiled kernel on FahrGPU's interpreter against the reference: the scenes of test_raster.py, binned by the reference binner at
tile sizes from 1 pixel to bigger than the image, every pixel the specification's. And the binner's lists against a direct reading
of which commands change which pixels: a command missing from a pixel's tile list never changes that pixel.
Usage: test_tiled.py [--count N] [--seed S]."""
import argparse, os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'tools'))
sys.path.insert(0, here)
from fdtools import bins as B, commands as C, interp, kernel, reference  # noqa: E402
from test_raster import scene  # noqa: E402
from test_image import iscene  # noqa: E402

NAME = {C.CLEAR: 'clear', C.RECT: 'rect', C.TRI: 'tri', C.BLEND: 'blend', C.IMAGE: 'image'}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--count', type=int, default=300)
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    r = random.Random(a.seed)
    jobs, wants, bad, skipped = [], [], 0, 0
    for _ in range(a.count):
        if r.random() < 0.5: (words, img), src = scene(r), [0]
        else: words, img, src = iscene(r)
        w, h, cmds = C.check(words, len(src))
        T = r.choice([1, 2, 3, 4, 5, 7, 8, 16, 17, 32, 64, 2048])
        bw = B.bins(words, T, len(src))
        # Every command that changes a pixel, drawn alone over a pixel value it would change, is in that pixel's tile list.
        tw, at, pc = bw[1], [], 5
        for c in cmds: at.append(pc); pc += C.SIZE[c[0]]
        for y in range(h):
            for x in range(w):
                t = (y // T) * tw + x // T
                lst = set(bw[bw[4 + t]:bw[5 + t]])
                for k, cmd in enumerate(cmds):
                    if at[k] in lst: continue
                    for mode in (0, 1):
                        one = C.encode(w, h, [('blend', mode), (NAME[cmd[0]],) + cmd[1:]])
                        base = [0x12345678 if q % 2 else 0x01020304 for q in range(w * h)]
                        if reference.draw(one, base, src)[y * w + x] != base[y * w + x]:
                            bad += 1
        jobs.append((words, img, [bw], bw[3], src))
        wants.append(reference.draw(words, img, src))
    images = interp.run(jobs, kernel.tiled())
    for want, have in zip(wants, images):
        if have != want: bad += 1
    print('%d scenes through the tiled kernel, %d wrong' % (a.count, bad))
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
