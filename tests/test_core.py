"""The library's core (core/fd.pnk, through fahrdraw.h) against the Python reference: fd_check against commands.check, every refusal
with the same reason, on valid buffers and mutations of them; and the encoder against commands.encode, every call's answer as the
rules say, and the buffer's words exactly the reference's. Usage: test_core.py [--count N] [--seed S]."""
import argparse, os, random, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'tools'))
from fdtools import commands as C  # noqa: E402
from test_raster import scene  # noqa: E402
from test_image import iscene, image_cmd  # noqa: E402
from test_glyph import gscene, glyph_cmd  # noqa: E402
import test_gradient  # noqa: E402
import test_clip  # noqa: E402
import test_shape  # noqa: E402

BIN = os.path.join(os.path.dirname(__file__), '..', 'build', 'fdcore_test')
REASON = {'header': 1, 'size': 2, 'colour not premultiplied': 4, 'rectangle': 5, 'triangle': 6, 'blend mode': 7, 'trailing words': 8,
          'image': 12, 'sources': 13, 'glyph': 14, 'paint': 15, 'clip': 16, 'shape rule': 17}

def code(words, ilen):
    try:
        w, h, cmds = C.check(words, ilen)
        return (0, w, h, len(cmds))
    except C.Refused as e:
        r = str(e)
        return (3,) if r.startswith('command') else (REASON[r],)

def mutate(r, words):
    words = list(words)
    k = r.randrange(8)
    if k == 0 and words: words.pop(r.randrange(len(words)))
    elif k == 1: words.insert(r.randrange(len(words) + 1), r.getrandbits(32))
    elif k == 2 and words: words[r.randrange(len(words))] = r.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 64, 256, 2048, 2049, 8192, 32767, 32768, 65536, 0xFFFFFFFF, r.getrandbits(32)])
    elif k == 3 and len(words) > 2: words[2] = r.choice([0, words[2] + 1, max(words[2] - 1, 0), 0xFFFFFFFF])
    elif k == 4: words = words[:r.randrange(len(words) + 1)]
    elif k == 5 and len(words) > 4: words[r.choice([3, 4])] = r.choice([0, 1, 2048, 2049, 0xFFFFFFFF])
    elif k == 6 and words: words[0] ^= 1 << r.randrange(32)
    return words

def op_answer(cmd, used, cap):
    """What the encoder must answer for one command: its checks first, then room."""
    op, args = cmd[0], cmd[1:]
    if op == 'cover' and args[0] not in (0, 1): return 17
    if op == 'cover' and not all(0 <= v < C.MAX_FIXED for v in args[1:]): return 6
    if op in ('clear', 'rect', 'tri', 'glyph', 'shape') and not C.premultiplied(args[-1]): return 4
    if op == 'rect' and not all(0 <= v <= C.MAX_SIDE for v in args[:4]): return 5
    if op == 'tri' and not all(0 <= v < C.MAX_FIXED for v in args[:6]): return 6
    if op == 'blend' and args[0] not in (0, 1): return 7
    if op == 'image' and not C.image_ok(args): return 12
    if op == 'image' and not C.image_fits(args, 0xFFFFFFFF): return 13
    if op == 'glyph' and not C.glyph_ok(args): return 14
    if op == 'glyph' and not C.glyph_fits(args, 0xFFFFFFFF): return 13
    if op == 'paint' and not C.paint_ok(args): return 15
    if op == 'paint' and not C.paint_fits(args, 0xFFFFFFFF): return 13
    if op == 'clip' and not all(0 <= v <= C.MAX_SIDE for v in args): return 16
    if used + 1 + len(args) > cap: return 9
    return 0

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--count', type=int, default=3000)
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    r = random.Random(a.seed)
    lines, wants = [], []
    for _ in range(a.count):
        k = r.random()
        if k < 0.4: words, ilen = scene(r)[0], r.choice([0, 1, 100])
        else:
            if k < 0.9: words, _img, src = iscene(r) if k < 0.55 else gscene(r) if k < 0.7 else test_gradient.gscene(r)
            else:
                w, h, cmds, _img, src = test_clip.cscene(r) if k < 0.95 else test_shape.sscene(r)
                words = C.encode(w, h, cmds)
            ilen = r.choice([len(src), len(src), r.randrange(len(src)), 0xFFFFFFFF])
        if r.random() < 0.7: words = mutate(r, words)
        lines.append('check %d %d %s' % (ilen, len(words), ' '.join(map(str, words))))
        wants.append(('check', code(words, ilen)))
    ops = {'clear': 1, 'rect': 2, 'tri': 3, 'blend': 4, 'image': 5, 'glyph': 6, 'paint': 7, 'clip': 8, 'cover': 9, 'shape': 10}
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
            elif k < 0.78:
                c = list(glyph_cmd(r, 40, 40, 200))
                if r.random() < 0.4: c[r.randrange(1, 10)] = r.choice([0, 1, 3, 4, 2048, 2049, 8192, 65535, 65536, 0xFFFFFFFF, r.getrandbits(32)])
                cmds.append(tuple(c))
            elif k < 0.85:
                c = list(image_cmd(r, 40, 40, 200, True))
                if r.random() < 0.4: c[r.randrange(1, 15)] = r.choice([0, 1, 2, 255, 256, 2048, 2049, 0xFFFFFFFF - 5, 0xFFFFFFFF, r.getrandbits(32)])
                cmds.append(tuple(c))
            elif k < 0.93:
                src = [0] * 200
                c = list(test_gradient.paint_cmd(r, 40, 40, src))
                if r.random() < 0.4: c[r.randrange(1, 10)] = r.choice([0, 1, 2, 3, 4, 63, 64, 65, 256, 257, 32767, 32768, 65535, 65536,
                                                                      0xFFFFFFFF, r.getrandbits(32)])
                cmds.append(tuple(c))
            elif k < 0.945: cmds.append(('cover', r.choice([0, 1, 1, 2, r.getrandbits(32)])) +
                                        tuple(r.choice([0, 32767, r.randrange(2000), r.randrange(2000), 32768, 0xFFFFFFFF]) for _ in range(6)))
            elif k < 0.955: cmds.append(('shape', col))
            elif k < 0.97: cmds.append(('clip',) + tuple(r.choice([0, 2047, 2048, 2049, 0xFFFFFFFF, r.randrange(70)]) for _ in range(4)))
            else: cmds.append(('blend', r.choice([0, 1, 2, r.getrandbits(32)])))
        lines.append('encode %d %d %d %s' % (w, h, cap, ' ; '.join(' '.join(map(str, (ops[c[0]],) + c[1:])) for c in cmds)))
        # The reference: begin, then each command the encoder takes.
        if not (0 < w <= C.MAX_SIDE and 0 < h <= C.MAX_SIDE): wants.append(('encode', [2], None)); continue
        if cap < 5: wants.append(('encode', [9], None)); continue
        answers, taken, used = [0], [], 5
        for c in cmds:
            q = op_answer(c, used, cap)
            answers.append(q)
            if q == 0: taken.append(c); used += 1 + len(c) - 1
        wants.append(('encode', answers, C.encode(w, h, taken)))
    out = subprocess.run([BIN], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=600)
    got = out.stdout.splitlines()
    if len(got) != len(lines):
        print('the driver gave %d answers for %d tests: %s' % (len(got), len(lines), out.stderr[-300:])); return 1
    bad = 0
    for line, want, g in zip(lines, wants, got):
        if want[0] == 'check':
            have = tuple(int(x) for x in g.split())
            ok = have == want[1]
        else:
            head, _, tail = g.partition('|')
            have_answers = [int(x) for x in head.split()]
            ok = have_answers == want[1] and (want[2] is None or [int(x) for x in tail.split()] == want[2])
        if not ok:
            bad += 1
            if bad <= 5: print('WRONG: %s\n  want %s\n  have %s' % (line[:200], want, g[:200]))
    print('%d checks and %d encodings, %d wrong' % (a.count, a.count, bad))
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
