"""The specification, run: what image a checked command buffer draws, pixel by pixel. Written for reading, not speed, and independent
of the kernel: it is what the kernel is tested against, and what the HOL specification `draw` will say."""

import math

from .commands import CLEAR, RECT, TRI, BLEND, IMAGE, GLYPH, PAINT, CLIP, COVER, SHAPE, UNION, OVER, BILINEAR, SUB, SOLID, LINEAR, RADIAL, TURN, check


def over(s, d):
    """Source-over on premultiplied colour, each channel s + d * (255 - sa) / 255, rounded to nearest."""
    inv = 255 - (s >> 24)
    out = 0
    for i in range(4):
        sc, dc = (s >> (8 * i)) & 255, (d >> (8 * i)) & 255
        out |= (sc + (dc * inv + 127) // 255) << (8 * i)
    return out


def edge(ax, ay, bx, by, px, py):
    return (bx - ax) * (py - ay) - (by - ay) * (px - ax)


def top_left(ax, ay, bx, by):
    """Whether a point exactly on edge a->b is inside, for a triangle wound so its inside is where edge() > 0. Of the two directions an
    edge can be walked in, exactly one is top-left, so a pixel on an edge two triangles share is drawn by one of them."""
    dx, dy = bx - ax, by - ay
    return dy < 0 or (dy == 0 and dx > 0)


def covers_at(v, cx, cy):
    """Whether triangle v covers the point (cx, cy), in 1/16 pixel."""
    x0, y0, x1, y1, x2, y2 = v
    area = edge(x0, y0, x1, y1, x2, y2)
    if area == 0:
        return False
    if area < 0:
        x1, y1, x2, y2 = x2, y2, x1, y1
    for ax, ay, bx, by in ((x0, y0, x1, y1), (x1, y1, x2, y2), (x2, y2, x0, y0)):
        e = edge(ax, ay, bx, by, cx, cy)
        if e < 0 or (e == 0 and not top_left(ax, ay, bx, by)):
            return False
    return True


def covers(v, px, py):
    """Whether triangle v covers the centre of pixel (px, py)."""
    return covers_at(v, px * SUB + SUB // 2, py * SUB + SUB // 2)


# The 16 points of a pixel a shape is sampled at, in 1/16 pixel from its corner: one in every column and every row of the pixel's grid.
SAMPLES = ((9, 9), (7, 5), (5, 10), (12, 7), (3, 6), (10, 13), (13, 11), (11, 3), (6, 14), (8, 1), (4, 2), (2, 12), (0, 8), (15, 4),
           (14, 15), (1, 0))


def share(col, n):
    """A colour scaled by n of 16 samples, each channel rounded to nearest."""
    return sum(((((col >> (8 * i)) & 255) * n + 8) // 16) << (8 * i) for i in range(4))


def coord(d0, d1, s0, s1, p):
    """Where the centre of destination pixel p falls in the source, in 1/256 source pixels: the source rect s0 <= u < s1 stretched
    over the destination pixels d0 <= p < d1."""
    return 256 * s0 + (256 * (2 * (p - d0) + 1) * (s1 - s0)) // (2 * (d1 - d0))


def taps(u, s0, s1):
    """The two source pixels a bilinear sample at u (1/256 pixels) mixes, and the second's weight in 256ths, clamped to the source
    rect: a pixel's centre is at 256 i + 128, so before the first centre and after the last the edge pixel is read alone."""
    i, f = (s0, 0) if u < 256 * s0 + 128 else ((u - 128) // 256, (u - 128) % 256)
    return i, (i + 1 if i + 1 < s1 else i), f


def sample(src, c, px, py):
    """An image command's colour at destination pixel (px, py), premultiplied: nearest or bilinear, then scaled by the opacity, and a
    channel above alpha read as alpha, so any source words give a premultiplied colour."""
    off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filt, opa = c
    u, v = coord(dx0, dx1, sx0, sx1, px), coord(dy0, dy1, sy0, sy1, py)
    at = lambda x, y: src[off + y * stride + x]
    if filt == BILINEAR:
        x0, x1, fx = taps(u, sx0, sx1)
        y0, y1, fy = taps(v, sy0, sy1)
        ws = [(at(x0, y0), (256 - fx) * (256 - fy)), (at(x1, y0), fx * (256 - fy)),
              (at(x0, y1), (256 - fx) * fy), (at(x1, y1), fx * fy)]
        col = [(sum(((t >> (8 * i)) & 255) * wt for t, wt in ws) + 32768) // 65536 for i in range(4)]
    else:
        t = at(u // 256, v // 256)
        col = [(t >> (8 * i)) & 255 for i in range(4)]
    col = [(ch * opa + 127) // 255 for ch in col]
    a = col[3]
    return min(col[0], a) | (min(col[1], a) << 8) | (min(col[2], a) << 16) | (a << 24)


def coverage(src, off, stride, x, y):
    """The atlas's coverage at (x, y): byte x % 4 of word off + y * stride + x // 4."""
    return (src[off + y * stride + x // 4] >> (8 * (x % 4))) & 255


def glyph(src, c, px, py):
    """A glyph command's colour at destination pixel (px, py): its colour, premultiplied, with every channel scaled by the coverage
    of the atlas pixel copied there, rounded to nearest."""
    off, stride, gx, gy, gw, gh, dx, dy, col = c
    cov = coverage(src, off, stride, gx + px - dx, gy + py - dy)
    return sum((((col >> (8 * i)) & 255) * cov + 127) // 255 << (8 * i) for i in range(4))


# ---- Gradients ----

def angle_table(n):
    """The standard angle table of n steps (n + 1 words): entry i is a quadrant's angle, in 1/65536 turns, where the pseudo-angle
    |dy| / (|dx| + |dy|) is i / n, rounded to nearest; so it runs 0 to TURN / 4. Any table may be given; these are the library's."""
    return [int(math.floor(TURN / 4 * math.atan2(i, n - i) / (math.pi / 2) + 0.5)) for i in range(n + 1)]


def isqrt(v):
    """The integer square root: the largest r with r * r <= v."""
    return math.isqrt(v)


def clamp_pm(c):
    """A colour with each channel above alpha read as alpha, so any word is a premultiplied colour."""
    a = c >> 24
    return sum(min((c >> (8 * i)) & 255, a) << (8 * i) for i in range(3)) | (a << 24)


def lerp(c0, c1, w):
    """Two colours mixed, the second weighted w / 256, each channel rounded to nearest."""
    return sum(((((c0 >> (8 * i)) & 255) * (256 - w) + ((c1 >> (8 * i)) & 255) * w + 128) >> 8) << (8 * i) for i in range(4))


def stops_colour(src, off, n, t):
    """The colour at t (0..TURN) of the n stops at off: each a position (read as at most TURN) and a colour (read premultiplied).
    Before the first stop its colour, past the last the last's; between two the two mixed in 256ths. Read in order, each stop past t
    leaving the colour as it is, so stops in order give the usual gradient and any words give some colour."""
    pos = lambda k: min(src[off + 2 * k], TURN)
    col = lambda k: clamp_pm(src[off + 2 * k + 1])
    c = col(0)
    for k in range(n - 1):
        a, b = pos(k), pos(k + 1)
        if t >= b: c = col(k + 1)
        elif t >= a: c = lerp(col(k), col(k + 1), ((t - a) << 8) // (b - a))
    return c


def grad_t(src, g, px, py):
    """Where pixel (px, py)'s centre falls on gradient g, 0..TURN (a conic's below TURN)."""
    kind, off, n, a, b, c, d, toff, tn = g
    cx, cy = SUB * px + SUB // 2, SUB * py + SUB // 2
    if kind == LINEAR:
        ex, ey = c - a, d - b
        num, den = (cx - a) * ex + (cy - b) * ey, ex * ex + ey * ey
        return 0 if num <= 0 else TURN if num >= den else (num * TURN) // den
    if kind == RADIAL:
        r = isqrt((cx - a) ** 2 + (cy - b) ** 2)
        return TURN if r >= c else (r * TURN) // c
    dx, dy = cx - a, cy - b
    ax, ay = abs(dx), abs(dy)
    u = 0 if ax + ay == 0 else (ay * TURN) // (ax + ay)
    tab = lambda i: src[toff + i] & 0xFFFF
    j, f = (u * tn) >> 16, ((u * tn) >> 8) & 255
    qa = tab(tn) if j == tn else tab(j) + (((tab(j + 1) - tab(j)) * f) >> 8)
    th = qa if dx >= 0 and dy >= 0 else TURN // 2 - qa if dy >= 0 else TURN // 2 + qa if dx < 0 else TURN - qa
    return (th - c) % TURN


def paint_colour(src, g, px, py):
    """Gradient g's colour at pixel (px, py)."""
    return stops_colour(src, g[1], g[2], grad_t(src, g, px, py))


def pixel(cmds, px, py, p, src=()):
    mode, g, inclip, shape = 0, None, True, set()
    for c in cmds:
        op = c[0]
        if op == CLIP:
            x0, y0, x1, y1 = c[1:]
            inclip = x0 <= px < x1 and y0 <= py < y1
        elif op == BLEND:
            mode = c[1]
        elif op == PAINT:
            g = None if c[1] == SOLID else c[1:]
        elif op == COVER:
            got = {(x, y) for x, y in SAMPLES if covers_at(c[2:8], px * SUB + x, py * SUB + y)}
            shape = shape | got if c[1] == UNION else shape ^ got
        elif op == SHAPE:
            n, shape = len(shape), set()
            if inclip and n:
                col = share(c[1] if g is None else paint_colour(src, g, px, py), n)
                p = over(col, p) if mode == OVER else col
        elif not inclip:
            pass
        elif op == CLEAR:
            p = c[1]
        else:
            fill = lambda col: col if g is None else paint_colour(src, g, px, py)
            if op == RECT:
                x0, y0, x1, y1, col = c[1:]
                hit = x0 <= px < x1 and y0 <= py < y1
                col = fill(col) if hit else 0
            elif op == IMAGE:
                dx0, dy0, dx1, dy1 = c[5:9]
                hit = dx0 <= px < dx1 and dy0 <= py < dy1
                col = sample(src, c[1:], px, py) if hit else 0
            elif op == GLYPH:
                gw, gh, dx, dy, col = c[5:10]
                hit = dx <= px < dx + gw and dy <= py < dy + gh
                col = glyph(src, c[1:9] + (fill(col),), px, py) if hit else 0
            else:
                hit = covers(c[1:7], px, py)
                col = fill(c[7]) if hit else 0
            if hit:
                p = over(col, p) if mode == OVER else col
    return p


def draw(words, image=None, src=()):
    """The image a command buffer draws over image (all 0 if none), its images read from the sources buffer src: a list of
    width * height pixels, row by row."""
    w, h, cmds = check(words, len(src))
    image = list(image) if image is not None else [0] * (w * h)
    return [pixel(cmds, t % w, t // w, image[t], src) for t in range(w * h)]
