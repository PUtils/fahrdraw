"""Test vectors for the bindings, written from the Python reference: every binding replays them through its own API and must give
the same answers and the same words. One test a line, numbers separated by spaces, fields by '|':
    K | n w1 ... wn                                    the raster kernel's words (fd_kernel)
    T | n w1 ... wn                                    the tiled kernel's words (fd_kernel_tiled)
    C | S | n w1 ... wn | answer [width height commands]   fd_check on n words, with a sources buffer of S words
    E | W H CAP m | op a1 ... a14 (m times) | a0 a1 ... am | n w1 ... wn
        fd_begin(W, H, CAP), then m commands (op 1 clear, 2 rect, 3 tri, 4 blend, 5 image, 6 glyph; arguments padded with 0 to
        14); the answer of fd_begin and of each command; the buffer's words, or n = 0 if fd_begin refused.
    B | W H CAP m | op a1 ... a14 (m times) | tile | answer | n w1 ... wn
        a buffer written as for E, every command taken, then fd_bins at that tile size: the answer, and the bins (n = 0 if refused),
        whose fourth word is the longest list fd_bins also gives.
    X | W H CAP PRE | off stride line_height x y colour | g (cp gx gy gw gh bx by advance) | k (left right adjust) | n b1 ... bn
      | answer pen_x pen_y | n w1 ... wn
        fd_begin(W, H, CAP), which takes it, then PRE clears of colour 0, then fd_text with the font of g glyphs (8 numbers each,
        sorted by codepoint) and k kerning pairs (3 numbers each, sorted by left, then right), its atlas at off, stride words a row,
        on the n bytes b1 ... bn of UTF-8 from the pen at (x, y) in colour: fd_text's answer, the pen's end (0 0 if refused), and
        the buffer's words after it (the PRE clears alone if refused). Signed numbers (line_height, x, y, bx, by, advance, adjust,
        pen_x, pen_y) are written as their 32-bit two's complement, so every field holds unsigned decimals.
Usage: make_vectors.py OUT [--count N] [--seed S]."""
import argparse, os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.path.insert(0, os.path.join(here, '..', 'tools'))
from fdtools import bins as BN, commands as C, kernel  # noqa: E402
from test_core import code, mutate, op_answer  # noqa: E402
from test_raster import scene  # noqa: E402
from test_image import iscene, image_cmd  # noqa: E402
from test_glyph import gscene, glyph_cmd  # noqa: E402
import test_text  # noqa: E402
from fdtools import text as TX  # noqa: E402

OPS = {'clear': 1, 'rect': 2, 'tri': 3, 'blend': 4, 'image': 5, 'glyph': 6}

def s32(v):
    """A signed number as its 32-bit two's complement."""
    return v & 0xFFFFFFFF

def text_vector(r):
    """An X line: a random font, UTF-8 and pen, as tests/test_text.py makes them, with the answer, pen and words from the layout."""
    f = test_text.font(r)
    bs = test_text.text(r, f)
    w, h = r.randrange(1, 64), r.randrange(1, 40)
    x, y = r.randrange(-10, w // 2 + 2), r.randrange(-6, h // 2 + 12)
    col = r.choice([C.rgba(r.randrange(256), r.randrange(256), r.randrange(256), r.randrange(256)), r.getrandbits(32)])
    pre = r.randrange(0, 3)
    cmds, pen = TX.layout(f, bs, x, y, col, w, h)
    cap = r.choice([1000, 5 + 2 * pre + 10 * len(cmds), 5 + 2 * pre + 10 * max(0, len(cmds) - 1), 5 + 2 * pre])
    # Each glyph command checked as the encoder checks it, in order; the first refusal is the answer, and the buffer keeps only
    # the clears.
    answer, used = 0, 5 + 2 * pre
    for c in cmds:
        q = op_answer(c, used, cap)
        if q: answer = q; break
        used += C.SIZE[C.GLYPH]
    words = C.encode(w, h, [('clear', 0)] * pre + (cmds if answer == 0 else []))
    if answer: pen = (0, 0)
    gl = [(cp,) + f['glyphs'][cp] for cp in sorted(f['glyphs'])]
    kl = [k + (v,) for k, v in sorted(f['kerns'].items())]
    return 'X | %d %d %d %d | %d %d %d %d %d %d | %s | %s | %s | %d %d %d | %s' % (
        w, h, cap, pre, f['off'], f['stride'], s32(f['line_height']), s32(x), s32(y), col,
        ' '.join([str(len(gl))] + ['%d %d %d %d %d %d %d %d' % (g[:5] + tuple(s32(v) for v in g[5:])) for g in gl]),
        ' '.join([str(len(kl))] + ['%d %d %d' % (k[0], k[1], s32(k[2])) for k in kl]),
        nums(bs), answer, s32(pen[0]), s32(pen[1]), nums(words))

def nums(xs):
    xs = list(xs)
    return ' '.join(map(str, [len(xs)] + xs))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('--count', type=int, default=400)
    ap.add_argument('--seed', type=int, default=7)
    a = ap.parse_args()
    r = random.Random(a.seed)
    lines = ['K | ' + nums(kernel.words(kernel.raster())), 'T | ' + nums(kernel.words(kernel.tiled()))]
    names = {C.CLEAR: 'clear', C.RECT: 'rect', C.TRI: 'tri', C.BLEND: 'blend'}
    for _ in range(a.count // 2):
        k = r.random()
        if k < 0.4: words, ilen = scene(r)[0], 0
        else: words, _img, src = iscene(r) if k < 0.7 else gscene(r); ilen = len(src)
        w, h, cmds = C.check(words, ilen)
        ops = ' | '.join(' '.join(map(str, (c + (0,) * 15)[:15])) for c in cmds)
        T = r.choice([0, 1, 2, 3, 5, 8, 16, 2048, 2049, r.randrange(1, 40)])
        if 0 < T <= C.MAX_SIDE: ans, bw = 0, BN.bins(words, T, ilen)
        else: ans, bw = 11, []
        lines.append('B | %d %d %d %d | %s%s | %d | %s' % (w, h, len(words), len(cmds), ops + ' | ' if cmds else '', T, ans, nums(bw)))
    for _ in range(a.count):
        k = r.random()
        if k < 0.4: words, ilen = scene(r)[0], r.choice([0, 1, 100])
        else:
            words, _img, src = iscene(r) if k < 0.7 else gscene(r)
            ilen = r.choice([len(src), len(src), r.randrange(len(src)), 0xFFFFFFFF])
        if r.random() < 0.6: words = mutate(r, words)
        lines.append('C | %d | %s | %s' % (ilen, nums(words), ' '.join(map(str, code(words, ilen)))))
    for _ in range(a.count):
        w, h = r.choice([0, 1, r.randrange(1, 64), 2048, 2049]), r.choice([0, 1, r.randrange(1, 64), 2048, 2049])
        cap = r.choice([4, 5, 7, r.randrange(5, 60), 1000])
        cmds = []
        for _ in range(r.randrange(0, 10)):
            k = r.random()
            col = r.choice([C.rgba(r.randrange(256), r.randrange(256), r.randrange(256), r.randrange(256)), r.getrandbits(32)])
            if k < 0.2: cmds.append(('clear', col))
            elif k < 0.45: cmds.append(('rect',) + tuple(r.choice([0, 2047, 2048, 2049, r.randrange(70)]) for _ in range(4)) + (col,))
            elif k < 0.7: cmds.append(('tri',) + tuple(r.choice([0, 32767, 32768, r.randrange(2000)]) for _ in range(6)) + (col,))
            elif k < 0.8:
                c = list(image_cmd(r, 40, 40, 200, True))
                if r.random() < 0.4: c[r.randrange(1, 15)] = r.choice([0, 1, 2, 255, 256, 2048, 2049, 0xFFFFFFFF - 5, 0xFFFFFFFF, r.getrandbits(32)])
                cmds.append(tuple(c))
            elif k < 0.9:
                c = list(glyph_cmd(r, 40, 40, 200))
                if r.random() < 0.4: c[r.randrange(1, 10)] = r.choice([0, 1, 2, 3, 255, 256, 2048, 2049, 65535, 65536, 0xFFFFFFFF - 5, 0xFFFFFFFF, r.getrandbits(32)])
                cmds.append(tuple(c))
            else: cmds.append(('blend', r.choice([0, 1, 2, r.getrandbits(32)])))
        ops = ' | '.join(' '.join(map(str, ((OPS[c[0]],) + c[1:] + (0,) * 15)[:15])) for c in cmds)
        if not (0 < w <= C.MAX_SIDE and 0 < h <= C.MAX_SIDE): answers, words = [2], []
        elif cap < 5: answers, words = [9], []
        else:
            answers, taken, used = [0], [], 5
            for c in cmds:
                q = op_answer(c, used, cap)
                answers.append(q)
                if q == 0: taken.append(c); used += len(c)
            words = C.encode(w, h, taken)
        lines.append('E | %d %d %d %d | %s%s | %s' % (w, h, cap, len(cmds), ops + ' | ' if cmds else '',
                                                    ' '.join(map(str, answers)), nums(words)))
    for _ in range(a.count):
        lines.append(text_vector(r))
    with open(a.out, 'w') as f:
        f.write('\n'.join(lines) + '\n')

if __name__ == '__main__':
    main()
