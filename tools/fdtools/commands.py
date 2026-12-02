"""fahrdraw's command format: encoding a list of commands as FahrGPU words, and checking a buffer of words.

A command buffer is:  MAGIC, VERSION, count, width, height,  then count commands, each an opcode and its words:

    1 colour                          clear: every pixel becomes colour
    2 x0 y0 x1 y1 colour              rectangle, pixel coordinates: x0 <= x < x1, y0 <= y < y1
    3 x0 y0 x1 y1 x2 y2 colour        triangle, fixed-point vertices (1/16 pixel), either winding
    4 mode                            blend mode for the commands after it: 0 replace, 1 source-over
    5 off iw ih stride dx0 dy0 dx1 dy1 sx0 sy0 sx1 sy1 filter opacity
                                      an image: the iw x ih pixels at off in the sources buffer, row y at off + y * stride, its
                                      source rect sx0 <= x < sx1, sy0 <= y < sy1 drawn over the pixels dx0 <= x < dx1, dy0 <= y < dy1,
                                      sampled at pixel centres, nearest (filter 0) or bilinear (1), scaled by opacity / 255
    6 off stride gx gy gw gh dx dy colour
                                      a glyph: the gw x gh coverage rect at gx, gy of the atlas at off in the sources buffer, four
                                      8-bit coverages a word, row y at off + y * stride, pixel x in byte x % 4 of word x // 4; drawn
                                      1:1 over the pixels dx <= x < dx + gw, dy <= y < dy + gh as colour scaled by the coverage
    7 kind off n a b c d toff tn      the paint for the rectangles, triangles and glyphs after it, in place of their colours: kind 0
                                      solid (each its own colour; every other field 0), 1 linear from (a, b) to (c, d), 2 radial
                                      about (a, b) of radius c, 3 conic about (a, b) from the angle c (1/65536 turns, clockwise from
                                      +x), its angles from the table of tn + 1 words at toff (tn 64 or 256); points in 1/16 pixel.
                                      Its n stops are 2 words each at off in the sources: a position 0..65536 and a colour
    8 x0 y0 x1 y1                     the clip for the commands after it, pixel coordinates: only x0 <= x < x1, y0 <= y < y1 change;
                                      it replaces the clip before it, and at the start the clip is the whole image
    9 rule x0 y0 x1 y1 x2 y2          a triangle, as 3's, added to the shape: of each pixel's 16 samples (SAMPLES), those it covers join
                                      the shape's (rule 0, union) or are flipped in it (rule 1, even-odd)
    10 colour                         the shape painted in colour, or the paint, scaled by the share of the samples covered; then emptied

The width and height are in the header because a FahrGPU kernel cannot read a dispatch's bounds; the only bound is count, which drives
the kernel's loop. The checker's limits keep every value the kernel computes inside 32 bits, so the kernel and the specification agree.
"""

MAGIC = 0x57524446          # 'FDRW', little-endian
VERSION = 1
HEADER = 5
MAX_SIDE = 2048             # pixels; so every fixed-point coordinate is below 2^15
SUB = 16                    # fixed-point steps per pixel
MAX_FIXED = MAX_SIDE * SUB  # vertices are 0 <= v < MAX_FIXED

CLEAR, RECT, TRI, BLEND, IMAGE, GLYPH, PAINT, CLIP, COVER, SHAPE = 1, 2, 3, 4, 5, 6, 7, 8, 9, 10
SIZE = {CLEAR: 2, RECT: 6, TRI: 8, BLEND: 2, IMAGE: 15, GLYPH: 10, PAINT: 10, CLIP: 5, COVER: 8, SHAPE: 2}
MAX_ATLAS_ROWS = 65536      # a glyph's rows lie in the atlas's first MAX_ATLAS_ROWS rows
REPLACE, OVER = 0, 1
UNION, EVENODD = 0, 1
NEAREST, BILINEAR = 0, 1
SOLID, LINEAR, RADIAL, CONIC = 0, 1, 2, 3
MAX_STOPS = 256
TURN = 65536                # a conic's angles, and every gradient's t, run 0..TURN


def rgba(r, g, b, a=255):
    """A premultiplied pixel from straight 8-bit channels."""
    pm = lambda c: (c * a + 127) // 255
    return pm(r) | (pm(g) << 8) | (pm(b) << 16) | (a << 24)


def premultiplied(c):
    a = c >> 24
    return all(((c >> (8 * i)) & 255) <= a for i in range(3))


def encode(width, height, cmds):
    """cmds: tuples ('clear', colour), ('rect', x0, y0, x1, y1, colour), ('tri', x0, y0, x1, y1, x2, y2, colour), ('blend', mode),
    ('image', off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filter, opacity),
    ('glyph', off, stride, gx, gy, gw, gh, dx, dy, colour), ('paint', kind, off, n, a, b, c, d, toff, tn), ('clip', x0, y0, x1, y1),
    ('cover', rule, x0, y0, x1, y1, x2, y2), ('shape', colour)."""
    ops = {'clear': CLEAR, 'rect': RECT, 'tri': TRI, 'blend': BLEND, 'image': IMAGE, 'glyph': GLYPH, 'paint': PAINT, 'clip': CLIP,
           'cover': COVER, 'shape': SHAPE}
    words = [MAGIC, VERSION, len(cmds), width, height]
    for c in cmds:
        words += [ops[c[0]]] + list(c[1:])
    return words


class Refused(Exception):
    pass


def image_ok(args):
    """Whether an image command's fields are valid: a nonempty image of at most MAX_SIDE a side, a nonempty source rect inside the image, a destination rect inside the largest image, a filter, an opacity."""
    off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filt, opa = args
    return (0 < iw <= MAX_SIDE and 0 < ih <= MAX_SIDE and iw <= stride <= MAX_SIDE and
            all(0 <= v <= MAX_SIDE for v in (dx0, dy0, dx1, dy1)) and sx0 < sx1 <= iw and sy0 < sy1 <= ih and
            filt in (NEAREST, BILINEAR) and opa <= 255)


def image_fits(args, ilen):
    """Whether an image command's image lies inside a sources buffer of ilen words."""
    off, iw, ih, stride = args[:4]
    return off + (ih - 1) * stride + iw <= ilen


def glyph_ok(args):
    """Whether a glyph command's fields are valid: a nonempty rect of at most MAX_SIDE a side, inside an atlas row of stride words
    and the atlas's first MAX_ATLAS_ROWS rows, placed inside the largest image. (Its colour is checked as every colour is.)"""
    off, stride, gx, gy, gw, gh, dx, dy, col = args
    return (0 < stride <= MAX_SIDE and 0 < gw <= MAX_SIDE and 0 < gh <= MAX_SIDE and gx + gw <= 4 * stride and
            gy + gh <= MAX_ATLAS_ROWS and dx <= MAX_SIDE and dy <= MAX_SIDE)


def glyph_fits(args, ilen):
    """Whether a glyph command's coverages lie inside a sources buffer of ilen words."""
    off, stride, gx, gy, gw, gh = args[:6]
    return off + (gy + gh - 1) * stride + (gx + gw - 1) // 4 < ilen


def paint_ok(args):
    """Whether a paint command's fields are valid: solid with every other field 0; or 1 to MAX_STOPS stops and points inside the
    fixed-point range, a linear gradient's two points apart, a radial one's radius above 0, a conic one's start below a turn and its
    table 64 or 256 steps; the fields a kind does not use 0."""
    kind, off, n, a, b, c, d, toff, tn = args
    if kind == SOLID:
        return all(v == 0 for v in args)
    if kind not in (LINEAR, RADIAL, CONIC) or not (0 < n <= MAX_STOPS and a < MAX_FIXED and b < MAX_FIXED):
        return False
    if kind == LINEAR:
        return c < MAX_FIXED and d < MAX_FIXED and (a, b) != (c, d) and toff == 0 and tn == 0
    if kind == RADIAL:
        return 0 < c < MAX_FIXED and d == 0 and toff == 0 and tn == 0
    return c < TURN and d == 0 and tn in (64, 256)


def paint_fits(args, ilen):
    """Whether a paint command's stops, and a conic one's table, lie inside a sources buffer of ilen words."""
    kind, off, n = args[:3]
    toff, tn = args[7:9]
    return kind == SOLID or (off + 2 * n <= ilen and (kind != CONIC or toff + tn + 1 <= ilen))


def check(words, ilen=0):
    """The checker: the commands, if the buffer is one the kernel may run with a sources buffer of ilen words; otherwise Refused, with
    why."""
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
        if op in (CLEAR, RECT, TRI, GLYPH, SHAPE) and not premultiplied(args[-1]):
            raise Refused('colour not premultiplied')
        if op == RECT and not all(0 <= v <= MAX_SIDE for v in args[:4]):
            raise Refused('rectangle')
        if op == CLIP and not all(0 <= v <= MAX_SIDE for v in args):
            raise Refused('clip')
        if op == TRI and not all(0 <= v < MAX_FIXED for v in args[:6]):
            raise Refused('triangle')
        if op == COVER and args[0] not in (UNION, EVENODD):
            raise Refused('shape rule')
        if op == COVER and not all(0 <= v < MAX_FIXED for v in args[1:]):
            raise Refused('triangle')
        if op == BLEND and args[0] not in (REPLACE, OVER):
            raise Refused('blend mode')
        if op == IMAGE and not image_ok(args):
            raise Refused('image')
        if op == IMAGE and not image_fits(args, ilen):
            raise Refused('sources')
        if op == GLYPH and not glyph_ok(args):
            raise Refused('glyph')
        if op == GLYPH and not glyph_fits(args, ilen):
            raise Refused('sources')
        if op == PAINT and not paint_ok(args):
            raise Refused('paint')
        if op == PAINT and not paint_fits(args, ilen):
            raise Refused('sources')
        cmds.append((op,) + tuple(args))
        pc += SIZE[op]
    if pc != len(words):
        raise Refused('trailing words')
    return w, h, cmds
