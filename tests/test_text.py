"""fd_text against tools/fdtools/text.py: random glyph tables (some glyphs empty, some out of range, kerning pairs), random UTF-8
(valid, cut short, overlong, surrogates, stray bytes, newlines), pens partly or wholly off the image, and buffers that run out part
way, which must leave the buffer as it was. Every answer, pen and word the reference's. Usage: test_text.py [--count N] [--seed S]."""
import argparse, os, random, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'tools'))
from fdtools import commands as C, text as T  # noqa: E402
from test_core import op_answer  # noqa: E402

BIN = os.path.join(os.path.dirname(__file__), '..', 'build', 'fdcore_test')


def font(r):
    stride = r.choice([1, 2, 8, 64])
    cps = sorted(set(r.choice([r.randrange(32, 127), r.randrange(128, 0x800), r.randrange(0x800, 0x10000), 0xFFFD, 63, 0x1F600])
                     for _ in range(r.choice([0, r.randrange(1, 30)]))))
    glyphs = {}
    for cp in cps:
        gw, gh = (0, 0) if r.random() < 0.15 else (r.randrange(1, 9), r.randrange(1, 12))
        gx = r.randrange(0, max(1, 4 * stride - gw + 1)) if r.random() < 0.95 else 4 * stride
        glyphs[cp] = (gx, r.randrange(0, 40), gw, gh, r.randrange(-3, 4), r.randrange(-2, 12), r.randrange(-2, 10))
    kerns = {}
    for _ in range(r.randrange(0, 8)):
        if cps: kerns[(r.choice(cps), r.choice(cps))] = r.randrange(-4, 5)
    return {'off': r.randrange(0, 100), 'stride': stride, 'line_height': r.randrange(0, 16), 'glyphs': glyphs, 'kerns': kerns}


def text(r, f):
    out = bytearray()
    cps = list(f['glyphs']) or [65]
    for _ in range(r.randrange(0, 40)):
        k = r.random()
        if k < 0.7: out += chr(r.choice(cps)).encode('utf-8', 'surrogatepass')
        elif k < 0.76: out += b'\n'
        elif k < 0.86: out += chr(r.randrange(32, 0x10000) if r.random() < 0.9 else r.randrange(0x10000, 0x110000)).encode('utf-8', 'surrogatepass')
        else: out += bytes(r.choice([[0x80], [0xC0, 0x80], [0xE0, 0x80, 0x80], [0xED, 0xA0, 0x80], [0xF4, 0x90, 0x80, 0x80],
                                     [0xFF], [0xE2, 0x82], [0xF0], [r.randrange(256)]]))
    return bytes(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--count', type=int, default=2000)
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    r = random.Random(a.seed)
    lines, wants = [], []
    for _ in range(a.count):
        f = font(r)
        bs = text(r, f)
        w, h = r.randrange(1, 64), r.randrange(1, 40)
        x, y = r.randrange(-10, w // 2 + 2), r.randrange(-6, h // 2 + 12)
        col = r.choice([C.rgba(r.randrange(256), r.randrange(256), r.randrange(256), r.randrange(256)), r.getrandbits(32)])
        pre = r.randrange(0, 3)
        cmds, pen = T.layout(f, bs, x, y, col, w, h)
        cap = r.choice([1000, 5 + 2 * pre + 10 * len(cmds), 5 + 2 * pre + 10 * max(0, len(cmds) - 1), 5 + 2 * pre])
        gl = [(cp,) + f['glyphs'][cp] for cp in sorted(f['glyphs'])]
        kl = [k + (v,) for k, v in sorted(f['kerns'].items())]
        lines.append('text %d %d %d %d %d %d %d %d %d %d %d %s %d %s %d %s' % (
            w, h, cap, pre, f['off'], f['stride'], f['line_height'], x, y, col,
            len(gl), ' '.join(' '.join(map(str, g)) for g in gl), len(kl), ' '.join(' '.join(map(str, k)) for k in kl),
            len(bs), ' '.join(map(str, bs))))
        # The reference: each glyph command checked as the encoder checks it, in order; the first refusal is the answer, and the
        # buffer keeps only the clears.
        base = [('clear', 0)] * pre
        answer, used = 0, 5 + 2 * pre
        for c in cmds:
            q = op_answer(c, used, cap)
            if q: answer = q; break
            used += 10
        words = C.encode(w, h, base + (cmds if answer == 0 else []))
        wants.append((answer, pen if answer == 0 else (0, 0), words))
    out = subprocess.run([BIN], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=600)
    got = out.stdout.splitlines()
    if len(got) != len(lines):
        print('the driver gave %d answers for %d tests: %s' % (len(got), len(lines), out.stderr[-300:])); return 1
    bad = 0
    for line, (ans, pen, words), g in zip(lines, wants, got):
        head, _, tail = g.partition('|')
        have = [int(v) for v in head.split()]
        ok = have == [ans, pen[0], pen[1]] and [int(v) for v in tail.split()] == words
        if not ok:
            bad += 1
            if bad <= 5: print('WRONG: %s\n  want %s %s %s\n  have %s' % (line[:300], ans, pen, words[:20], g[:200]))
    print('%d texts laid out, %d wrong' % (a.count, bad))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
