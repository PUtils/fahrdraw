"""fahrdraw for Python: a thin binding over fahrdraw.h, the library's flat C ABI. Every check is the library's (core/fd.pnk); this
module only moves arguments and answers, and turns an answer other than FD_OK into an FdError.

    import fahrdraw
    b = fahrdraw.Buffer(320, 200)
    b.clear(fahrdraw.rgba(20, 24, 40))
    b.blend(fahrdraw.OVER)
    b.tri(16 * 10, 16 * 180, 16 * 160, 16 * 20, 16 * 310, 16 * 180, fahrdraw.rgba(63, 63, 209, 230))
    words = b.words()              # the command buffer, for FahrGPU
    kernel = fahrdraw.kernel()     # the raster kernel's words, for FahrGPU's loader
"""
import ctypes
import os

ABI_VERSION = 2
REPLACE, OVER = 0, 1
UNION, EVENODD = 0, 1
MAX_SIDE, SUB, MAX_FIXED = 2048, 16, 32768
SOLID, LINEAR, RADIAL, CONIC = 0, 1, 2, 3
MAX_STOPS, TURN = 256, 65536  # a gradient's positions and a conic's angles run 0..TURN
STOP_BOUND = MAX_STOPS - 1    # the kernels' second dispatch bound
REASONS = {1: 'header', 2: 'size', 3: 'command', 4: 'colour not premultiplied', 5: 'rectangle out of range',
           6: 'triangle out of range', 7: 'blend mode', 8: 'trailing words', 9: 'no room in the buffer',
           10: 'library state', 11: 'argument', 12: 'image out of range', 13: 'image, glyph, stops or angle table past the sources',
           14: 'glyph out of range', 15: 'paint out of range', 16: 'clip out of range', 17: 'shape rule'}


class FdError(Exception):
    def __init__(self, code):
        super().__init__(REASONS.get(code, 'error %d' % code))
        self.code = code


def _load():
    names = [os.environ.get('FAHRDRAW_LIB', '')]
    here = os.path.dirname(os.path.abspath(__file__))
    for d in (here, os.path.join(here, '..', '..', '..', 'build')):
        names += [os.path.join(d, n) for n in ('libfahrdraw.dylib', 'libfahrdraw.so', 'fahrdraw.dll')]
    for n in names:
        if n and os.path.exists(n):
            return ctypes.CDLL(n)
    raise OSError('libfahrdraw not found; build it with `make build/libfahrdraw.dylib` or set FAHRDRAW_LIB')


_lib = _load()
_u32, _p = ctypes.c_uint32, ctypes.c_void_p
_lib.fd_abi_version.restype = ctypes.c_int
_lib.fd_init.argtypes = [ctypes.c_uint64]
_lib.fd_begin.argtypes = [_u32, _u32, _u32, ctypes.POINTER(_p)]
_lib.fd_clear.argtypes = [_p, _u32]
_lib.fd_rect.argtypes = [_p] + [_u32] * 5
_lib.fd_tri.argtypes = [_p] + [_u32] * 7
_lib.fd_blend.argtypes = [_p, _u32]
_lib.fd_image.argtypes = [_p] + [_u32] * 14
_lib.fd_glyph.argtypes = [_p] + [_u32] * 9
_lib.fd_paint.argtypes = [_p] + [_u32] * 9
_lib.fd_clip.argtypes = [_p] + [_u32] * 4
_lib.fd_cover.argtypes = [_p] + [_u32] * 7
_lib.fd_shape.argtypes = [_p, _u32]
_lib.fd_angle_table.argtypes = [_u32, ctypes.POINTER(ctypes.c_size_t)]
_lib.fd_angle_table.restype = ctypes.POINTER(_u32)


class _GlyphInfo(ctypes.Structure):
    _fields_ = [('codepoint', _u32), ('gx', _u32), ('gy', _u32), ('gw', _u32), ('gh', _u32),
                ('bx', ctypes.c_int32), ('by', ctypes.c_int32), ('advance', ctypes.c_int32)]


class _Kern(ctypes.Structure):
    _fields_ = [('left', _u32), ('right', _u32), ('adjust', ctypes.c_int32)]


class _Font(ctypes.Structure):
    _fields_ = [('off', _u32), ('stride', _u32), ('line_height', ctypes.c_int32), ('nglyphs', _u32),
                ('glyphs', ctypes.POINTER(_GlyphInfo)), ('nkerns', _u32), ('kerns', ctypes.POINTER(_Kern))]


_lib.fd_text.argtypes = [_p, ctypes.POINTER(_Font), ctypes.c_char_p, ctypes.c_size_t, ctypes.c_int32, ctypes.c_int32, _u32,
                         ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32)]
_lib.fd_words.argtypes = [_p, ctypes.POINTER(_u32), ctypes.c_size_t, ctypes.POINTER(ctypes.c_size_t)]
_lib.fd_check.argtypes = [ctypes.POINTER(_u32), ctypes.c_size_t, ctypes.c_size_t, ctypes.POINTER(_u32 * 3)]
_lib.fd_kernel.argtypes = [ctypes.POINTER(ctypes.c_size_t)]
_lib.fd_kernel.restype = ctypes.POINTER(_u32)
_lib.fd_bins.argtypes = [_p, _u32, ctypes.POINTER(_u32), ctypes.c_size_t, ctypes.POINTER(ctypes.c_size_t), ctypes.POINTER(_u32)]
_lib.fd_kernel_tiled.argtypes = [ctypes.POINTER(ctypes.c_size_t)]
_lib.fd_kernel_tiled.restype = ctypes.POINTER(_u32)
_lib.fd_rgba.argtypes = [ctypes.c_uint8] * 4
_lib.fd_rgba.restype = _u32

if _lib.fd_abi_version() != ABI_VERSION:
    raise OSError('libfahrdraw speaks ABI %d, this binding %d' % (_lib.fd_abi_version(), ABI_VERSION))
_r = _lib.fd_init(64 << 20)
if _r != 0:
    raise FdError(_r)


def _ok(r):
    if r != 0:
        raise FdError(r)


def rgba(r, g, b, a=255):
    """A premultiplied pixel from straight 8-bit channels."""
    return _lib.fd_rgba(r, g, b, a)


class Buffer:
    """A command buffer for a width x height image, with room for capacity words."""
    def __init__(self, width, height, capacity=4096):
        self._b = _p()
        _ok(_lib.fd_begin(width, height, capacity, ctypes.byref(self._b)))

    def clear(self, colour): _ok(_lib.fd_clear(self._b, colour))
    def rect(self, x0, y0, x1, y1, colour): _ok(_lib.fd_rect(self._b, x0, y0, x1, y1, colour))
    def tri(self, x0, y0, x1, y1, x2, y2, colour): _ok(_lib.fd_tri(self._b, x0, y0, x1, y1, x2, y2, colour))
    def blend(self, mode): _ok(_lib.fd_blend(self._b, mode))
    def image(self, off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filter=0, opacity=255):
        """The iw x ih image at word off of the sources buffer, its source rect drawn over the destination rect."""
        _ok(_lib.fd_image(self._b, off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filter, opacity))

    def glyph(self, off, stride, gx, gy, gw, gh, dx, dy, colour):
        """The gw x gh coverage rect at gx, gy of the atlas at word off, copied 1:1 to dx, dy in colour."""
        _ok(_lib.fd_glyph(self._b, off, stride, gx, gy, gw, gh, dx, dy, colour))

    def paint(self, kind, off=0, n=0, a=0, b=0, c=0, d=0, toff=0, tn=0):
        """The paint for the rectangles, triangles and glyphs after it, in place of their colours: SOLID (every other argument 0),
        or a LINEAR gradient from (a, b) to (c, d), a RADIAL one about (a, b) of radius c, or a CONIC one about (a, b) from the
        angle c, its angles from the table of tn + 1 words at toff of the sources buffer (angle_table). Its n stops are two words
        each at off: a position 0..TURN and a premultiplied colour. Points in 1/16 pixel."""
        _ok(_lib.fd_paint(self._b, kind, off, n, a, b, c, d, toff, tn))

    def clip(self, x0, y0, x1, y1):
        """The clip for the commands after it, clear among them: only the pixels x0 <= x < x1, y0 <= y < y1 change. It replaces the clip
        before it, and at the start the clip is the whole image. An empty or inverted rectangle leaves nothing to draw on."""
        _ok(_lib.fd_clip(self._b, x0, y0, x1, y1))

    def cover(self, rule, x0, y0, x1, y1, x2, y2):
        """A triangle added to the shape, at 16 samples a pixel: its samples join the shape's (UNION) or are flipped in it (EVENODD,
        so the triangles (p0, p1, p2), (p0, p2, p3), ... of any polygon give its even-odd inside)."""
        _ok(_lib.fd_cover(self._b, rule, x0, y0, x1, y1, x2, y2))

    def shape(self, colour):
        """The shape painted with smooth edges, each pixel by the share of its samples covered, in the colour or the paint; then
        emptied."""
        _ok(_lib.fd_shape(self._b, colour))

    def text(self, font, s, x, y, colour):
        """s (str or UTF-8 bytes) laid out from the pen at (x, y) on the baseline in a Font, one glyph command a visible glyph;
        the pen's end."""
        bs = s.encode('utf-8') if isinstance(s, str) else bytes(s)
        px, py = ctypes.c_int32(), ctypes.c_int32()
        _ok(_lib.fd_text(self._b, ctypes.byref(font._f), bs, len(bs), x, y, colour, ctypes.byref(px), ctypes.byref(py)))
        return px.value, py.value

    def words(self):
        n = ctypes.c_size_t()
        _ok(_lib.fd_words(self._b, None, 0, ctypes.byref(n)))
        out = (_u32 * n.value)()
        _ok(_lib.fd_words(self._b, out, n.value, ctypes.byref(n)))
        return list(out)

    def bins(self, tile):
        """The bins for the tiled kernel, tiles tile x tile pixels, and the longest list, the kernel's first bound."""
        n, longest = ctypes.c_size_t(), _u32()
        _ok(_lib.fd_bins(self._b, tile, None, 0, ctypes.byref(n), ctypes.byref(longest)))
        out = (_u32 * n.value)()
        _ok(_lib.fd_bins(self._b, tile, out, n.value, ctypes.byref(n), ctypes.byref(longest)))
        return list(out), longest.value


class Font:
    """A glyph table for Buffer.text: the atlas at word off of the sources buffer, stride words a row; glyphs {codepoint: (gx, gy,
    gw, gh, bx, by, advance)}; kerns {(left, right): adjust}. tools/fahrdraw atlas makes one from a font file."""
    def __init__(self, off, stride, line_height, glyphs, kerns=None):
        gl = sorted(glyphs.items())
        kl = sorted((kerns or {}).items())
        self._g = (_GlyphInfo * max(1, len(gl)))(*[_GlyphInfo(cp, *v) for cp, v in gl])
        self._k = (_Kern * max(1, len(kl)))(*[_Kern(l, r, v) for (l, r), v in kl])
        self._f = _Font(off, stride, line_height, len(gl), self._g, len(kl), self._k)


def check(words, sources=0):
    """(width, height, commands) of a command buffer the kernel may run with a sources buffer of that many words; FdError otherwise."""
    arr = (_u32 * len(words))(*words)
    info = (_u32 * 3)()
    _ok(_lib.fd_check(arr, len(words), sources, ctypes.byref(info)))
    return tuple(info)


def angle_table(steps):
    """The standard angle table of steps 64 or 256 (steps + 1 words), to put in the sources buffer for a CONIC paint; None for
    other steps."""
    n = ctypes.c_size_t()
    p = _lib.fd_angle_table(steps, ctypes.byref(n))
    return [p[i] for i in range(n.value)] if p else None


def kernel():
    """The raster kernel's words, for FahrGPU's loader: buffer 0 the commands, buffer 1 the image, buffer 2 the sources; two
    bounds, the command count and STOP_BOUND."""
    n = ctypes.c_size_t()
    p = _lib.fd_kernel(ctypes.byref(n))
    return [p[i] for i in range(n.value)]


def kernel_tiled():
    """The tiled kernel's words: buffer 2 the sources, buffer 3 the bins; two bounds, the longest list and STOP_BOUND."""
    n = ctypes.c_size_t()
    p = _lib.fd_kernel_tiled(ctypes.byref(n))
    return [p[i] for i in range(n.value)]
