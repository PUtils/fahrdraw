//! fahrdraw.h, declared once. Private: the safe API in the crate root is the only thing that touches it.
use std::os::raw::c_int;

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
    pub(crate) fn fd_words(b: *const FdBuf, out: *mut u32, cap: usize, n: *mut usize) -> c_int;
    pub(crate) fn fd_check(words: *const u32, n: usize, sources: usize, info: *mut FdInfo) -> c_int;
    pub(crate) fn fd_kernel(n: *mut usize) -> *const u32;
    pub(crate) fn fd_kernel_tiled(n: *mut usize) -> *const u32;
    pub(crate) fn fd_bins(b: *const FdBuf, tile: u32, out: *mut u32, cap: usize, n: *mut usize, longest: *mut u32) -> c_int;
    pub(crate) fn fd_rgba(r: u8, g: u8, b: u8, a: u8) -> u32;
}
