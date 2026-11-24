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
MAX_SIDE, SUB, MAX_FIXED = 2048, 16, 32768
REASONS = {1: 'header', 2: 'size', 3: 'command', 4: 'colour not premultiplied', 5: 'rectangle out of range',
           6: 'triangle out of range', 7: 'blend mode', 8: 'trailing words', 9: 'no room in the buffer',
           10: 'library state', 11: 'argument', 12: 'image out of range', 13: 'image past the sources'}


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

    def words(self):
        n = ctypes.c_size_t()
        _ok(_lib.fd_words(self._b, None, 0, ctypes.byref(n)))
        out = (_u32 * n.value)()
        _ok(_lib.fd_words(self._b, out, n.value, ctypes.byref(n)))
        return list(out)

    def bins(self, tile):
        """The bins for the tiled kernel, tiles tile x tile pixels, and the longest list, the kernel's one bound."""
        n, longest = ctypes.c_size_t(), _u32()
        _ok(_lib.fd_bins(self._b, tile, None, 0, ctypes.byref(n), ctypes.byref(longest)))
        out = (_u32 * n.value)()
        _ok(_lib.fd_bins(self._b, tile, out, n.value, ctypes.byref(n), ctypes.byref(longest)))
        return list(out), longest.value


def check(words, sources=0):
    """(width, height, commands) of a command buffer the kernel may run with a sources buffer of that many words; FdError otherwise."""
    arr = (_u32 * len(words))(*words)
    info = (_u32 * 3)()
    _ok(_lib.fd_check(arr, len(words), sources, ctypes.byref(info)))
    return tuple(info)


def kernel():
    """The raster kernel's words, for FahrGPU's loader."""
    n = ctypes.c_size_t()
    p = _lib.fd_kernel(ctypes.byref(n))
    return [p[i] for i in range(n.value)]


def kernel_tiled():
    """The tiled kernel's words: buffer 2 the bins, the one bound the longest list."""
    n = ctypes.c_size_t()
    p = _lib.fd_kernel_tiled(ctypes.byref(n))
    return [p[i] for i in range(n.value)]
