"""Text: the layout fd_text does, run, which the library's C is tested against; and atlases made from fonts.

A font for layout is a dict: off, stride (the atlas in the sources buffer), line_height, glyphs {codepoint: (gx, gy, gw, gh, bx, by,
advance)} and kerns {(left, right): adjust}. The layout is not proved; each glyph command it gives is checked like any other.
"""
from . import commands as C


def codepoints(bs):
    """UTF-8 bytes as codepoints, as the library reads them: a sequence that is cut short, overlong, a surrogate or past U+10FFFF,
    and a byte that cannot start one, each read as U+FFFD for its first byte, the rest read again from the next byte."""
    out, i = [], 0
    while i < len(bs):
        c = bs[i]
        n = 0 if c < 0x80 else 1 if c & 0xE0 == 0xC0 else 2 if c & 0xF0 == 0xE0 else 3 if c & 0xF8 == 0xF0 else -1
        if n == 0: out.append(c); i += 1; continue
        if n < 0 or i + n >= len(bs): out.append(0xFFFD); i += 1; continue
        cp = c & (0x3F >> n)
        ok = True
        for j in range(1, n + 1):
            d = bs[i + j]
            if d & 0xC0 != 0x80: ok = False; break
            cp = (cp << 6) | (d & 0x3F)
        if not ok or cp < (0, 0x80, 0x800, 0x10000)[n] or cp > 0x10FFFF or 0xD800 <= cp <= 0xDFFF:
            out.append(0xFFFD); i += 1; continue
        out.append(cp); i += n + 1
    return out


def layout(font, bs, x, y, colour, w, h):
    """The glyph commands fd_text writes for UTF-8 bytes bs from the pen at (x, y) on a w x h image, and where the pen ends."""
    cmds, px, py, prev = [], x, y, None
    g = font['glyphs']
    for cp in codepoints(bs):
        if cp == 10: px, py, prev = x, py + font['line_height'], None; continue
        key = cp if cp in g else 0xFFFD if 0xFFFD in g else 63 if 63 in g else None
        if key is None: continue
        if prev is not None: px += font['kerns'].get((prev, key), 0)
        prev = key
        gx, gy, gw, gh, bx, by, adv = g[key]
        dx, dy = px + bx, py - by
        if dx < 0: gx, gw, dx = gx - dx, gw + dx, 0
        if dy < 0: gy, gh, dy = gy - dy, gh + dy, 0
        if gw > 0 and gh > 0 and dx < w and dy < h:
            cmds.append(('glyph', font['off'], font['stride'], gx, gy, gw, gh, dx, dy, colour))
        px += adv
    return cmds, (px, py)


def pack(coverages, width):
    """Rows of 8-bit coverages, width pixels a row (a multiple of 4), as atlas words: pixel x in byte x % 4 of word x // 4."""
    words = []
    for row in coverages:
        for k in range(0, width, 4):
            words.append(sum(row[k + j] << (8 * j) for j in range(4)))
    return words


def atlas(path, size, chars, width=512):
    """A font file rasterised by Pillow at size pixels into an atlas width pixels wide: (words, font) with the font's off 0. Glyphs
    are packed in shelves, a pixel apart; kerning is what Pillow's layout puts between each pair, rounded to whole pixels."""
    from PIL import Image, ImageDraw, ImageFont
    f = ImageFont.truetype(path, size)
    asc, desc = f.getmetrics()
    chars = sorted(set(chars) | {'?'})
    glyphs, shelves, cx, cy, sh = {}, [], 0, 0, 0
    masks = {}
    for ch in chars:
        l, t, r, b = f.getbbox(ch, anchor='ls')
        gw, gh = max(0, r - l), max(0, b - t)
        if gw > width: raise ValueError('a glyph wider than the atlas')
        if cx + gw > width: cx, cy, sh = 0, cy + sh + 1, 0
        if gw and gh:
            im = Image.new('L', (gw, gh), 0)
            ImageDraw.Draw(im).text((-l, -t), ch, font=f, fill=255, anchor='ls')
            masks[ch] = (cx, cy, im)
        glyphs[ord(ch)] = (cx, cy, gw, gh, l, -t, round(f.getlength(ch)))
        cx += gw + 1; sh = max(sh, gh)
    rows = cy + sh
    cov = [[0] * width for _ in range(rows)]
    for ch, (x0, y0, im) in masks.items():
        px = im.load()
        for yy in range(im.height):
            for xx in range(im.width): cov[y0 + yy][x0 + xx] = px[xx, yy]
    kerns = {}
    for a in chars:
        for b in chars:
            k = round(f.getlength(a + b) - f.getlength(a) - f.getlength(b))
            if k: kerns[(ord(a), ord(b))] = k
    font = {'off': 0, 'stride': width // 4, 'line_height': asc + desc, 'glyphs': glyphs, 'kerns': kerns}
    return pack(cov, width), font
