//! fahrdraw.h, declared once. Private: the safe API in the crate root is the only thing that touches it (it re-exports the two
//! plain structs, as `Glyph` and `Kern`).
use std::os::raw::{c_char, c_int};

#[repr(C)]
pub(crate) struct FdBuf {
    _private: [u8; 0],
}

#[repr(C)]
#[derive(Default)]
pub(crate) struct FdInfo {
    pub width: u32,
    pub height: u32,
    pub commands: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FdGlyphInfo {
    pub codepoint: u32,
    pub gx: u32,
    pub gy: u32,
    pub gw: u32,
    pub gh: u32,
    pub bx: i32,
    pub by: i32,
    pub advance: i32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FdKern {
    pub left: u32,
    pub right: u32,
    pub adjust: i32,
}

#[repr(C)]
pub(crate) struct FdFont {
    pub off: u32,
    pub stride: u32,
    pub line_height: i32,
    pub nglyphs: u32,
    pub glyphs: *const FdGlyphInfo,
    pub nkerns: u32,
    pub kerns: *const FdKern,
}

extern "C" {
    pub(crate) fn fd_abi_version() -> c_int;
    pub(crate) fn fd_init(heap_bytes: u64) -> c_int;
    pub(crate) fn fd_begin(width: u32, height: u32, capacity: u32, out: *mut *mut FdBuf) -> c_int;
    pub(crate) fn fd_clear(b: *mut FdBuf, colour: u32) -> c_int;
    pub(crate) fn fd_rect(b: *mut FdBuf, x0: u32, y0: u32, x1: u32, y1: u32, colour: u32) -> c_int;
    pub(crate) fn fd_tri(b: *mut FdBuf, x0: u32, y0: u32, x1: u32, y1: u32, x2: u32, y2: u32, colour: u32) -> c_int;
    pub(crate) fn fd_blend(b: *mut FdBuf, mode: u32) -> c_int;
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fd_image(
        b: *mut FdBuf, off: u32, iw: u32, ih: u32, stride: u32, dx0: u32, dy0: u32, dx1: u32, dy1: u32, sx0: u32, sy0: u32, sx1: u32,
        sy1: u32, filter: u32, opacity: u32,
    ) -> c_int;
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fd_glyph(
        b: *mut FdBuf, off: u32, stride: u32, gx: u32, gy: u32, gw: u32, gh: u32, dx: u32, dy: u32, colour: u32,
    ) -> c_int;
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fd_paint(
        b: *mut FdBuf, kind: u32, off: u32, n: u32, a: u32, bb: u32, c: u32, d: u32, toff: u32, tn: u32,
    ) -> c_int;
    pub(crate) fn fd_clip(b: *mut FdBuf, x0: u32, y0: u32, x1: u32, y1: u32) -> c_int;
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fd_cover(b: *mut FdBuf, rule: u32, x0: u32, y0: u32, x1: u32, y1: u32, x2: u32, y2: u32) -> c_int;
    pub(crate) fn fd_shape(b: *mut FdBuf, colour: u32) -> c_int;
    pub(crate) fn fd_angle_table(steps: u32, n: *mut usize) -> *const u32;
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fd_text(
        b: *mut FdBuf, font: *const FdFont, utf8: *const c_char, len: usize, x: i32, y: i32, colour: u32, pen_x: *mut i32,
        pen_y: *mut i32,
    ) -> c_int;
    pub(crate) fn fd_words(b: *const FdBuf, out: *mut u32, cap: usize, n: *mut usize) -> c_int;
    pub(crate) fn fd_check(words: *const u32, n: usize, sources: usize, info: *mut FdInfo) -> c_int;
    pub(crate) fn fd_kernel(n: *mut usize) -> *const u32;
    pub(crate) fn fd_kernel_tiled(n: *mut usize) -> *const u32;
    pub(crate) fn fd_bins(b: *const FdBuf, tile: u32, out: *mut u32, cap: usize, n: *mut usize, longest: *mut u32) -> c_int;
    pub(crate) fn fd_rgba(r: u8, g: u8, b: u8, a: u8) -> u32;
}
