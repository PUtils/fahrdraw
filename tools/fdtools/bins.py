"""Binning: which commands can touch each tile of an image, for the tiled kernel. The reference for core/fd.pnk's binner.

A tile is T x T pixels, T from 1 to MAX_SIDE; the image's tiles are tw = ceil(W / T) across and th = ceil(H / T) down, numbered row by
row. A command can touch a tile when:
  clear, blend, paint, clip, shape
                 always (each sets state every later command draws with: a mode, a paint, a clip, an empty shape);
  rectangle      its pixels x0 <= x < x1, y0 <= y < y1 meet the tile's;
  image          its destination rect's pixels meet the tile's, as a rectangle's;
  triangle       its bounding box, in 1/16 pixel, meets the tile's pixel centres, 16 x + 8 for the tile's pixels x, and the same in y;
  cover          its bounding box meets the tile's pixels, 16 x to 16 x + 15, so no sample it covers is missed.
A triangle covers only pixel centres inside its bounding box, so a command that cannot touch a tile leaves its pixels as they were.

The bins buffer, 32-bit words:
  T, tw, th, longest      the tile size, the tiles across and down, and the longest tile's list
  off[0] ... off[tw*th]   where each tile's list starts, as an index into this buffer; tile t's list is words off[t] to off[t+1]
  the lists               each entry the word offset in the command buffer of a command that can touch the tile, in command order
"""
from .commands import CLEAR, RECT, TRI, BLEND, IMAGE, GLYPH, PAINT, CLIP, COVER, SHAPE, SIZE, MAX_SIDE, check

HEAD = 4


def touches(T, tx, ty, op, args):
    if op in (CLEAR, BLEND, PAINT, CLIP, SHAPE): return True
    lo_x, hi_x, lo_y, hi_y = tx * T, (tx + 1) * T, ty * T, (ty + 1) * T      # the tile's pixels: lo <= x < hi
    if op in (RECT, IMAGE):
        x0, y0, x1, y1 = args[:4] if op == RECT else args[4:8]
        return x0 < hi_x and lo_x < x1 and y0 < hi_y and lo_y < y1
    if op == GLYPH:
        gw, gh, dx, dy = args[4:8]
        return dx < hi_x and lo_x < dx + gw and dy < hi_y and lo_y < dy + gh
    if op == COVER:
        xs, ys = args[1:7:2], args[2:7:2]
        return min(xs) < 16 * hi_x and 16 * lo_x <= max(xs) and min(ys) < 16 * hi_y and 16 * lo_y <= max(ys)
    xs, ys = args[0:6:2], args[1:6:2]
    return (min(xs) <= 16 * (hi_x - 1) + 8 and 16 * lo_x + 8 <= max(xs) and
            min(ys) <= 16 * (hi_y - 1) + 8 and 16 * lo_y + 8 <= max(ys))


def bins(words, T, ilen=None):
    """The bins buffer for a checked command buffer and tile size T; the sources' length matters only to the check."""
    if not (0 < T <= MAX_SIDE): raise ValueError('tile size %d' % T)
    w, h, cmds = check(words, 1 << 32 if ilen is None else ilen)
    tw, th = (w + T - 1) // T, (h + T - 1) // T
    at, pc = [], 5
    for c in cmds:
        at.append(pc)
        pc += SIZE[c[0]]
    lists = [[at[i] for i, c in enumerate(cmds) if touches(T, tx, ty, c[0], c[1:])] for ty in range(th) for tx in range(tw)]
    off, n = [], HEAD + tw * th + 1
    for l in lists:
        off.append(n)
        n += len(l)
    off.append(n)
    return [T, tw, th, max(map(len, lists))] + off + [e for l in lists for e in l]
