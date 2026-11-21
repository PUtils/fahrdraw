"""fahrdraw's command format: encoding a list of commands as FahrGPU words, and checking a buffer of words.

A command buffer is:  MAGIC, VERSION, count, width, height,  then count commands, each an opcode and its words:

    1 colour                          clear: every pixel becomes colour
    2 x0 y0 x1 y1 colour              rectangle, pixel coordinates: x0 <= x < x1, y0 <= y < y1
    3 x0 y0 x1 y1 x2 y2 colour        triangle, fixed-point vertices (1/16 pixel), either winding
    4 mode                            blend mode for the commands after it: 0 replace, 1 source-over

The width and height are in the header because a FahrGPU kernel cannot read a dispatch's bounds; the only bound is count, which drives
the kernel's loop. The checker's limits keep every value the kernel computes inside 32 bits, so the kernel and the specification agree.
"""

MAGIC = 0x57524446          # 'FDRW', little-endian
VERSION = 1
HEADER = 5
MAX_SIDE = 2048             # pixels; so every fixed-point coordinate is below 2^15
SUB = 16                    # fixed-point steps per pixel
MAX_FIXED = MAX_SIDE * SUB  # vertices are 0 <= v < MAX_FIXED

CLEAR, RECT, TRI, BLEND = 1, 2, 3, 4
SIZE = {CLEAR: 2, RECT: 6, TRI: 8, BLEND: 2}
REPLACE, OVER = 0, 1


def rgba(r, g, b, a=255):
    """A premultiplied pixel from straight 8-bit channels."""
    pm = lambda c: (c * a + 127) // 255
    return pm(r) | (pm(g) << 8) | (pm(b) << 16) | (a << 24)


def premultiplied(c):
    a = c >> 24
    return all(((c >> (8 * i)) & 255) <= a for i in range(3))


def encode(width, height, cmds):
    """cmds: tuples ('clear', colour), ('rect', x0, y0, x1, y1, colour), ('tri', x0, y0, x1, y1, x2, y2, colour), ('blend', mode)."""
    ops = {'clear': CLEAR, 'rect': RECT, 'tri': TRI, 'blend': BLEND}
    words = [MAGIC, VERSION, len(cmds), width, height]
    for c in cmds:
        words += [ops[c[0]]] + list(c[1:])
    return words


class Refused(Exception):
    pass


def check(words):
    """The checker: the commands, if the buffer is one the kernel may run; otherwise Refused, with why."""
    if len(words) < HEADER or words[0] != MAGIC or words[1] != VERSION:
        raise Refused('header')
    count, w, h = words[2], words[3], words[4]
    if not (0 < w <= MAX_SIDE and 0 < h <= MAX_SIDE):
        raise Refused('size')
    cmds, pc = [], HEADER
    for _ in range(count):
        if pc >= len(words) or words[pc] not in SIZE or pc + SIZE[words[pc]] > len(words):
            raise Refused('command %d' % len(cmds))
        op, args = words[pc], words[pc + 1:pc + SIZE[words[pc]]]
        if op in (CLEAR, RECT, TRI) and not premultiplied(args[-1]):
            raise Refused('colour not premultiplied')
        if op == RECT and not all(0 <= v <= MAX_SIDE for v in args[:4]):
            raise Refused('rectangle')
        if op == TRI and not all(0 <= v < MAX_FIXED for v in args[:6]):
            raise Refused('triangle')
        if op == BLEND and args[0] not in (REPLACE, OVER):
            raise Refused('blend mode')
        cmds.append((op,) + tuple(args))
        pc += SIZE[op]
    if pc != len(words):
        raise Refused('trailing words')
    return w, h, cmds
