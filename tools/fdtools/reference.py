"""The specification, run: what image a checked command buffer draws, pixel by pixel. Written for reading, not speed, and independent
of the kernel: it is what the kernel is tested against, and what the HOL specification `draw` will say."""

from .commands import CLEAR, RECT, TRI, BLEND, IMAGE, GLYPH, OVER, BILINEAR, SUB, check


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


def covers(v, px, py):
    """Whether triangle v covers the centre of pixel (px, py)."""
    x0, y0, x1, y1, x2, y2 = v
    area = edge(x0, y0, x1, y1, x2, y2)
    if area == 0:
        return False
    if area < 0:
        x1, y1, x2, y2 = x2, y2, x1, y1
    cx, cy = px * SUB + SUB // 2, py * SUB + SUB // 2
    for ax, ay, bx, by in ((x0, y0, x1, y1), (x1, y1, x2, y2), (x2, y2, x0, y0)):
        e = edge(ax, ay, bx, by, cx, cy)
        if e < 0 or (e == 0 and not top_left(ax, ay, bx, by)):
            return False
    return True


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


def pixel(cmds, px, py, p, src=()):
    mode = 0
    for c in cmds:
        op = c[0]
        if op == CLEAR:
            p = c[1]
        elif op == BLEND:
            mode = c[1]
        else:
            if op == RECT:
                x0, y0, x1, y1, col = c[1:]
                hit = x0 <= px < x1 and y0 <= py < y1
            elif op == IMAGE:
                dx0, dy0, dx1, dy1 = c[5:9]
                hit = dx0 <= px < dx1 and dy0 <= py < dy1
                col = sample(src, c[1:], px, py) if hit else 0
            elif op == GLYPH:
                gw, gh, dx, dy = c[5:9]
                hit = dx <= px < dx + gw and dy <= py < dy + gh
                col = glyph(src, c[1:], px, py) if hit else 0
            else:
                col = c[7]
                hit = covers(c[1:7], px, py)
            if hit:
                p = over(col, p) if mode == OVER else col
    return p


def draw(words, image=None, src=()):
    """The image a command buffer draws over image (all 0 if none), its images read from the sources buffer src: a list of
    width * height pixels, row by row."""
    w, h, cmds = check(words, len(src))
    image = list(image) if image is not None else [0] * (w * h)
    return [pixel(cmds, t % w, t // w, image[t], src) for t in range(w * h)]
