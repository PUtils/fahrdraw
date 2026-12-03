//! fahrdraw: an exact rendering library for FahrGPU. A thin binding over `fahrdraw.h`, the library's flat C ABI: every check is the
//! library's (`core/fd.pnk`), and this crate only moves arguments and answers, turning an answer other than `FD_OK` into an
//! [`Error`].
//!
//! ```no_run
//! let mut b = fahrdraw::Buffer::new(320, 200, 4096)?;
//! b.clear(fahrdraw::rgba(20, 24, 40, 255))?;
//! b.blend(fahrdraw::OVER)?;
//! b.tri(16 * 10, 16 * 180, 16 * 160, 16 * 20, 16 * 310, 16 * 180, fahrdraw::rgba(63, 63, 209, 230))?;
//! let words = b.words()?;            // the command buffer, for FahrGPU
//! let kernel = fahrdraw::kernel()?;  // the raster kernel's words, for FahrGPU's loader
//! # Ok::<(), fahrdraw::Error>(())
//! ```
//!
//! The library is not thread safe and must be initialised once; this crate holds one lock over every call and initialises the
//! library on first use (with [`init`] to choose its memory), so the API is safe from any thread. A buffer lives in the library's
//! memory for as long as the library does: there is nothing to free.

mod ffi;

use std::fmt;
use std::sync::{Mutex, MutexGuard};

/// The ABI this crate was written against.
pub const ABI_VERSION: i32 = 2;
pub const REPLACE: u32 = 0;
pub const OVER: u32 = 1;
/// [`Buffer::cover`]'s rules.
pub const UNION: u32 = 0;
pub const EVENODD: u32 = 1;
pub const NEAREST: u32 = 0;
pub const BILINEAR: u32 = 1;
pub const MAX_SIDE: u32 = 2048;
pub const SUB: u32 = 16;
pub const MAX_FIXED: u32 = 32768;
pub const SOLID: u32 = 0;
pub const LINEAR: u32 = 1;
pub const RADIAL: u32 = 2;
pub const CONIC: u32 = 3;
pub const MAX_STOPS: u32 = 256;
/// A gradient's positions and a conic's angles run 0..`TURN`.
pub const TURN: u32 = 65536;
/// The kernels' second dispatch bound.
pub const STOP_BOUND: u32 = MAX_STOPS - 1;

/// An answer other than `FD_OK`: [`Error::code`] is the `FD_E_*` number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Error(pub i32);

impl Error {
    pub fn code(self) -> i32 {
        self.0
    }
    pub fn reason(self) -> &'static str {
        match self.0 {
            1 => "header",
            2 => "size",
            3 => "command",
            4 => "colour not premultiplied",
            5 => "rectangle out of range",
            6 => "triangle out of range",
            7 => "blend mode",
            8 => "trailing words",
            9 => "no room in the buffer",
            10 => "library state",
            11 => "argument",
            12 => "image out of range",
            13 => "image, glyph, stops or angle table past the sources",
            14 => "glyph out of range",
            15 => "paint out of range",
            16 => "clip out of range",
            17 => "shape rule",
            _ => "error",
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "fahrdraw: {} ({})", self.reason(), self.0)
    }
}

impl std::error::Error for Error {}

const NO_ABI: i32 = -1;
static LIB: Mutex<bool> = Mutex::new(false);

fn ok(r: i32) -> Result<(), Error> {
    if r == 0 { Ok(()) } else { Err(Error(r)) }
}

fn start(heap_bytes: u64) -> Result<MutexGuard<'static, bool>, Error> {
    let mut g = LIB.lock().unwrap_or_else(|e| e.into_inner());
    if !*g {
        if unsafe { ffi::fd_abi_version() } != ABI_VERSION {
            return Err(Error(NO_ABI));
        }
        ok(unsafe { ffi::fd_init(heap_bytes) })?;
        *g = true;
    }
    Ok(g)
}

fn lib() -> Result<MutexGuard<'static, bool>, Error> {
    start(64 << 20)
}

/// Initialises the library with `heap_bytes` of memory for command buffers. Optional: the first call of anything else does it with
/// 64 MiB. An error if the library is already initialised.
pub fn init(heap_bytes: u64) -> Result<(), Error> {
    let g = LIB.lock().unwrap_or_else(|e| e.into_inner());
    if *g {
        return Err(Error(10));
    }
    drop(g);
    start(heap_bytes).map(|_| ())
}

/// A premultiplied pixel from straight 8-bit channels.
pub fn rgba(r: u8, g: u8, b: u8, a: u8) -> u32 {
    unsafe { ffi::fd_rgba(r, g, b, a) }
}

/// What [`check`] found in a buffer it accepts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Info {
    pub width: u32,
    pub height: u32,
    pub commands: u32,
}

/// A glyph of a [`Font`]: its coverage rect `gx, gy, gw, gh` in the atlas (`gw` or `gh` 0 for one with no pixels), the rect's
/// top-left corner `bx` right and `by` up from the pen on the baseline, and how far the pen moves after it. `fahrdraw.h`'s
/// `fd_glyph_info`.
pub use ffi::FdGlyphInfo as Glyph;
/// A kerning pair of a [`Font`]: `adjust` is added to the pen between codepoints `left` and `right`. `fahrdraw.h`'s `fd_kern`.
pub use ffi::FdKern as Kern;

/// A glyph table for [`Buffer::text`]: the atlas at word `off` of the sources buffer, `stride` words a row, how far a newline moves
/// the baseline down, and the glyphs and kerning pairs (in any order: they are sorted here, as `fd_text` needs). `tools/fahrdraw
/// atlas` makes one from a font file.
#[derive(Clone, Debug)]
pub struct Font {
    pub off: u32,
    pub stride: u32,
    pub line_height: i32,
    glyphs: Vec<Glyph>,
    kerns: Vec<Kern>,
}

impl Font {
    pub fn new(off: u32, stride: u32, line_height: i32, mut glyphs: Vec<Glyph>, mut kerns: Vec<Kern>) -> Font {
        glyphs.sort_by_key(|g| g.codepoint);
        kerns.sort_by_key(|k| (k.left, k.right));
        Font { off, stride, line_height, glyphs, kerns }
    }
    pub fn glyphs(&self) -> &[Glyph] {
        &self.glyphs
    }
    pub fn kerns(&self) -> &[Kern] {
        &self.kerns
    }
}

/// A command buffer for a `width` x `height` image, with room for `capacity` words.
pub struct Buffer {
    b: *mut ffi::FdBuf,
}

// Every use of the pointer is under LIB's lock.
unsafe impl Send for Buffer {}

impl Buffer {
    pub fn new(width: u32, height: u32, capacity: u32) -> Result<Buffer, Error> {
        let _g = lib()?;
        let mut b = std::ptr::null_mut();
        ok(unsafe { ffi::fd_begin(width, height, capacity, &mut b) })?;
        Ok(Buffer { b })
    }
    pub fn clear(&mut self, colour: u32) -> Result<(), Error> {
        let _g = lib()?;
        ok(unsafe { ffi::fd_clear(self.b, colour) })
    }
    pub fn rect(&mut self, x0: u32, y0: u32, x1: u32, y1: u32, colour: u32) -> Result<(), Error> {
        let _g = lib()?;
        ok(unsafe { ffi::fd_rect(self.b, x0, y0, x1, y1, colour) })
    }
    #[allow(clippy::too_many_arguments)]
    pub fn tri(&mut self, x0: u32, y0: u32, x1: u32, y1: u32, x2: u32, y2: u32, colour: u32) -> Result<(), Error> {
        let _g = lib()?;
        ok(unsafe { ffi::fd_tri(self.b, x0, y0, x1, y1, x2, y2, colour) })
    }
    pub fn blend(&mut self, mode: u32) -> Result<(), Error> {
        let _g = lib()?;
        ok(unsafe { ffi::fd_blend(self.b, mode) })
    }
    /// The `iw` x `ih` image at word `off` of the sources buffer, its source rect drawn over the destination rect, sampled with
    /// `filter` ([`NEAREST`] or [`BILINEAR`]) and scaled by `opacity` / 255.
    #[allow(clippy::too_many_arguments)]
    pub fn image(
        &mut self, off: u32, iw: u32, ih: u32, stride: u32, dx0: u32, dy0: u32, dx1: u32, dy1: u32, sx0: u32, sy0: u32, sx1: u32,
        sy1: u32, filter: u32, opacity: u32,
    ) -> Result<(), Error> {
        let _g = lib()?;
        ok(unsafe { ffi::fd_image(self.b, off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filter, opacity) })
    }
    /// The `gw` x `gh` coverage rect at `gx, gy` of the atlas at word `off` of the sources buffer, `stride` words a row, copied 1:1
    /// to the pixels from `dx, dy` in `colour`.
    #[allow(clippy::too_many_arguments)]
    pub fn glyph(
        &mut self, off: u32, stride: u32, gx: u32, gy: u32, gw: u32, gh: u32, dx: u32, dy: u32, colour: u32,
    ) -> Result<(), Error> {
        let _g = lib()?;
        ok(unsafe { ffi::fd_glyph(self.b, off, stride, gx, gy, gw, gh, dx, dy, colour) })
    }
    /// The paint for the rectangles, triangles and glyphs after it, in place of their colours: [`SOLID`] (every other argument 0),
    /// or a [`LINEAR`] gradient from `(a, b)` to `(c, d)`, a [`RADIAL`] one about `(a, b)` of radius `c`, or a [`CONIC`] one about
    /// `(a, b)` from the angle `c`, its angles from the table of `tn + 1` words at `toff` of the sources buffer ([`angle_table`]).
    /// Its `n` stops are two words each at `off`: a position 0..[`TURN`] and a premultiplied colour. Points in 1/16 pixel.
    #[allow(clippy::too_many_arguments)]
    pub fn paint(
        &mut self, kind: u32, off: u32, n: u32, a: u32, b: u32, c: u32, d: u32, toff: u32, tn: u32,
    ) -> Result<(), Error> {
        let _g = lib()?;
        ok(unsafe { ffi::fd_paint(self.b, kind, off, n, a, b, c, d, toff, tn) })
    }
    /// The clip for the commands after it, [`Buffer::clear`] among them: only the pixels `x0 <= x < x1`, `y0 <= y < y1` change. It
    /// replaces the clip before it, and at the start the clip is the whole image. An empty or inverted rectangle leaves nothing to
    /// draw on.
    pub fn clip(&mut self, x0: u32, y0: u32, x1: u32, y1: u32) -> Result<(), Error> {
        let _g = lib()?;
        ok(unsafe { ffi::fd_clip(self.b, x0, y0, x1, y1) })
    }
    /// A triangle added to the shape, at 16 samples a pixel: its samples join the shape's ([`UNION`]) or are flipped in it
    /// ([`EVENODD`], so the triangles (p0, p1, p2), (p0, p2, p3), ... of any polygon give its even-odd inside).
    #[allow(clippy::too_many_arguments)]
    pub fn cover(&mut self, rule: u32, x0: u32, y0: u32, x1: u32, y1: u32, x2: u32, y2: u32) -> Result<(), Error> {
        let _g = lib()?;
        ok(unsafe { ffi::fd_cover(self.b, rule, x0, y0, x1, y1, x2, y2) })
    }
    /// The shape painted with smooth edges, each pixel by the share of its samples covered, in the colour or the paint; then
    /// emptied.
    pub fn shape(&mut self, colour: u32) -> Result<(), Error> {
        let _g = lib()?;
        ok(unsafe { ffi::fd_shape(self.b, colour) })
    }
    /// UTF-8 laid out in `font` from the pen at `(x, y)`, the left end of the first line's baseline, one glyph command a visible
    /// glyph; where the pen ends. Bytes that are not UTF-8 are read as U+FFFD, so any bytes will do.
    pub fn text(&mut self, font: &Font, utf8: &[u8], x: i32, y: i32, colour: u32) -> Result<(i32, i32), Error> {
        let _g = lib()?;
        let t = ffi::FdFont {
            off: font.off,
            stride: font.stride,
            line_height: font.line_height,
            nglyphs: font.glyphs.len() as u32,
            glyphs: font.glyphs.as_ptr(),
            nkerns: font.kerns.len() as u32,
            kerns: font.kerns.as_ptr(),
        };
        let (mut px, mut py) = (0i32, 0i32);
        ok(unsafe { ffi::fd_text(self.b, &t, utf8.as_ptr().cast(), utf8.len(), x, y, colour, &mut px, &mut py) })?;
        Ok((px, py))
    }
    /// The buffer's words.
    pub fn words(&self) -> Result<Vec<u32>, Error> {
        let _g = lib()?;
        let mut n = 0usize;
        ok(unsafe { ffi::fd_words(self.b, std::ptr::null_mut(), 0, &mut n) })?;
        let mut out = vec![0u32; n];
        ok(unsafe { ffi::fd_words(self.b, out.as_mut_ptr(), out.len(), &mut n) })?;
        out.truncate(n);
        Ok(out)
    }
    /// The bins for the tiled kernel, tiles `tile` x `tile` pixels, and the longest tile's list, the kernel's first bound.
    pub fn bins(&self, tile: u32) -> Result<(Vec<u32>, u32), Error> {
        let _g = lib()?;
        let (mut n, mut longest) = (0usize, 0u32);
        ok(unsafe { ffi::fd_bins(self.b, tile, std::ptr::null_mut(), 0, &mut n, &mut longest) })?;
        let mut out = vec![0u32; n];
        ok(unsafe { ffi::fd_bins(self.b, tile, out.as_mut_ptr(), out.len(), &mut n, &mut longest) })?;
        out.truncate(n);
        Ok((out, longest))
    }
}

/// The shape of a command buffer the kernel may run with a sources buffer of `sources` words, or why it may not.
pub fn check(words: &[u32], sources: usize) -> Result<Info, Error> {
    let _g = lib()?;
    let mut i = ffi::FdInfo::default();
    ok(unsafe { ffi::fd_check(words.as_ptr(), words.len(), sources, &mut i) })?;
    Ok(Info { width: i.width, height: i.height, commands: i.commands })
}

/// The standard angle table of `steps` 64 or 256 (`steps + 1` words), to put in the sources buffer for a [`CONIC`] paint; `None`
/// for other steps.
pub fn angle_table(steps: u32) -> Result<Option<Vec<u32>>, Error> {
    let _g = lib()?;
    let mut n = 0usize;
    let p = unsafe { ffi::fd_angle_table(steps, &mut n) };
    Ok(if p.is_null() { None } else { Some(unsafe { std::slice::from_raw_parts(p, n) }.to_vec()) })
}

/// The raster kernel's words, for FahrGPU's loader: buffer 0 the commands, buffer 1 the image, buffer 2 the sources; two bounds,
/// the command count and [`STOP_BOUND`].
pub fn kernel() -> Result<Vec<u32>, Error> {
    let _g = lib()?;
    let mut n = 0usize;
    let p = unsafe { ffi::fd_kernel(&mut n) };
    Ok(unsafe { std::slice::from_raw_parts(p, n) }.to_vec())
}

/// The tiled kernel's words: buffer 2 the sources, buffer 3 the bins; two bounds, the longest list and [`STOP_BOUND`].
pub fn kernel_tiled() -> Result<Vec<u32>, Error> {
    let _g = lib()?;
    let mut n = 0usize;
    let p = unsafe { ffi::fd_kernel_tiled(&mut n) };
    Ok(unsafe { std::slice::from_raw_parts(p, n) }.to_vec())
}
