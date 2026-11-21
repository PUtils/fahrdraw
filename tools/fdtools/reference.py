"""The specification, run: what image a checked command buffer draws, pixel by pixel. Written for reading, not speed, and independent
of the kernel: it is what the kernel is tested against, and what the HOL specification `draw` will say."""

from .commands import CLEAR, RECT, TRI, BLEND, OVER, SUB, check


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


def pixel(cmds, px, py, p):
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
            else:
                col = c[7]
                hit = covers(c[1:7], px, py)
            if hit:
                p = over(col, p) if mode == OVER else col
    return p


def draw(words, image=None):
    """The image a command buffer draws over image (all 0 if none): a list of width * height pixels, row by row."""
    w, h, cmds = check(words)
    image = list(image) if image is not None else [0] * (w * h)
    return [pixel(cmds, t % w, t // w, image[t]) for t in range(w * h)]
