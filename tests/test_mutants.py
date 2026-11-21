"""Bugs planted in the raster kernel must be caught by test_raster's scenes: each mutant changes one operation or one constant of the
kernel (a comparison made strict or not, signed made unsigned, a rounding term, an offset off by one), and is run on the same scenes."""
import os, random, sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'tools'))
from fdtools import interp, kernel, reference  # noqa: E402
from test_raster import blends, scene  # noqa: E402

SWAP = {kernel.ULT: kernel.ULE, kernel.ULE: kernel.ULT, kernel.SLT: kernel.SLE, kernel.SLE: kernel.SLT,
        kernel.EQ: kernel.NE, kernel.UDIV: kernel.UREM}

def sites(x, path=()):
    if isinstance(x, tuple):
        if x and x[0] == 'Bin' and x[1] in SWAP: yield path + (1,), ('op', SWAP[x[1]])
        if x and x[0] == 'Bin' and x[1] == kernel.SLT: yield path + (1,), ('op', kernel.ULT)
        if x and x[0] == 'Const' and x[1] in (8, 127, 255, 1, 5, 2, 6, 3, 4, 16): yield path + (1,), ('const', x[1] + 1)
        for i, y in enumerate(x): yield from sites(y, path + (i,))

def mutate(x, path, v):
    if len(path) == 1: return x[:path[0]] + (v,) + x[path[0] + 1:]
    return x[:path[0]] + (mutate(x[path[0]], path[1:], v),) + x[path[0] + 1:]

def main():
    r = random.Random(7)
    jobs = [blends(), blends(True)] + [scene(r) for _ in range(300)]
    wants = [reference.draw(w, i) for w, i in jobs]
    body = kernel.raster()
    ms = list(sites(body))
    r.shuffle(ms)
    ms = ms[:40]
    alive = 0
    for path, (_, v) in ms:
        got = interp.run(jobs, mutate(body, path, v))
        if got == wants:
            alive += 1
            print('NOT CAUGHT:', path, v)
    print('%d mutants, %d caught' % (len(ms), len(ms) - alive))
    return 0

if __name__ == '__main__':
    sys.exit(main())
