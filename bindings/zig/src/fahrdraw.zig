//! fahrdraw for Zig: a thin binding over fahrdraw.h, the library's flat C ABI, whose declarations come from the header itself
//! through @cImport, so there is no second copy of the ABI to drift from it. Every check is the library's (core/fd.pnk); this file
//! only moves arguments and answers, and turns an answer other than FD_OK into an Error. Written for Zig 0.15.
//!
//!     try fahrdraw.init(64 << 20);
//!     const b = try fahrdraw.Buffer.begin(320, 200, 4096);
//!     try b.clear(fahrdraw.rgba(20, 24, 40, 255));
//!     try b.blend(fahrdraw.over);
//!     try b.tri(16 * 10, 16 * 180, 16 * 160, 16 * 20, 16 * 310, 16 * 180, fahrdraw.rgba(63, 63, 209, 230));
//!     const words = try b.words(allocator);   // the command buffer, for FahrGPU; the caller frees it
//!     const k = fahrdraw.kernel();            // the raster kernel's words, for FahrGPU's loader; the library's memory
//!
//! The rules of fahrdraw.h hold: init once, before anything else; not thread safe. A buffer lives in the library's memory for as
//! long as the library does, so a Buffer is a handle, and there is nothing to free.
const std = @import("std");
const c = @cImport(@cInclude("fahrdraw.h"));

/// The ABI this binding was written against.
pub const abi_version = 2;
pub const replace: u32 = c.FD_REPLACE;
pub const over: u32 = c.FD_OVER;
/// cover's rules.
pub const union_: u32 = c.FD_UNION;
pub const evenodd: u32 = c.FD_EVENODD;
pub const nearest: u32 = c.FD_NEAREST;
pub const bilinear: u32 = c.FD_BILINEAR;
pub const max_side: u32 = c.FD_MAX_SIDE;
pub const sub: u32 = c.FD_SUB;
pub const max_fixed: u32 = c.FD_MAX_FIXED;
pub const solid: u32 = c.FD_SOLID;
pub const linear: u32 = c.FD_LINEAR;
pub const radial: u32 = c.FD_RADIAL;
pub const conic: u32 = c.FD_CONIC;
pub const max_stops: u32 = c.FD_MAX_STOPS;
/// A gradient's positions and a conic's angles run 0..turn.
pub const turn: u32 = c.FD_TURN;
/// The kernels' second dispatch bound.
pub const stop_bound: u32 = c.FD_STOP_BOUND;

pub const Error = error{ Header, Size, Command, Colour, Rect, Triangle, Blend, Trailing, Full, State, Arg, Image, Sources, Glyph, Paint, Clip, Shape, Abi, Unknown };

fn ok(r: c_int) Error!void {
    return switch (r) {
        0 => {},
        1 => error.Header,
        2 => error.Size,
        3 => error.Command,
        4 => error.Colour,
        5 => error.Rect,
        6 => error.Triangle,
        7 => error.Blend,
        8 => error.Trailing,
        9 => error.Full,
        10 => error.State,
        11 => error.Arg,
        12 => error.Image,
        13 => error.Sources,
        14 => error.Glyph,
        15 => error.Paint,
        16 => error.Clip,
        17 => error.Shape,
        else => error.Unknown,
    };
}

/// The FD_E_* number of an Error, or 0 for error.Abi and error.Unknown, which the library does not answer.
pub fn code(e: Error) u32 {
    return switch (e) {
        error.Header => 1,
        error.Size => 2,
        error.Command => 3,
        error.Colour => 4,
        error.Rect => 5,
        error.Triangle => 6,
        error.Blend => 7,
        error.Trailing => 8,
        error.Full => 9,
        error.State => 10,
        error.Arg => 11,
        error.Image => 12,
        error.Sources => 13,
        error.Glyph => 14,
        error.Paint => 15,
        error.Clip => 16,
        error.Shape => 17,
        error.Abi, error.Unknown => 0,
    };
}

/// Checks the library speaks this binding's ABI, then fd_init. Call once, before anything else.
pub fn init(heap_bytes: u64) Error!void {
    if (c.fd_abi_version() != abi_version) return error.Abi;
    try ok(c.fd_init(heap_bytes));
}

/// A premultiplied pixel from straight 8-bit channels.
pub fn rgba(r: u8, g: u8, b: u8, a: u8) u32 {
    return c.fd_rgba(r, g, b, a);
}

/// What check found in a buffer it accepts.
pub const Info = struct { width: u32, height: u32, commands: u32 };

/// A glyph of a Font: its coverage rect gx, gy, gw, gh in the atlas (gw or gh 0 for one with no pixels), the rect's top-left corner
/// bx right and by up from the pen on the baseline, and how far the pen moves after it. fahrdraw.h's fd_glyph_info.
pub const Glyph = c.fd_glyph_info;
/// A kerning pair of a Font: adjust is added to the pen between codepoints left and right. fahrdraw.h's fd_kern.
pub const Kern = c.fd_kern;

/// Where text left the pen.
pub const Pen = struct { x: i32, y: i32 };

/// A glyph table for Buffer.text: the atlas at word off of the sources buffer, stride words a row, how far a newline moves the
/// baseline down, and the glyphs, sorted by codepoint, and kerning pairs, sorted by left, then right. Font.init sorts them. The
/// slices are the caller's, and must outlive the Font. tools/fahrdraw atlas makes one from a font file.
pub const Font = struct {
    off: u32,
    stride: u32,
    line_height: i32,
    glyphs: []const Glyph,
    kerns: []const Kern,

    /// A Font over glyphs and kerns, which it sorts in place, as fd_text needs.
    pub fn init(off: u32, stride: u32, line_height: i32, glyphs: []Glyph, kerns: []Kern) Font {
        std.mem.sort(Glyph, glyphs, {}, struct {
            fn less(_: void, x: Glyph, y: Glyph) bool {
                return x.codepoint < y.codepoint;
            }
        }.less);
        std.mem.sort(Kern, kerns, {}, struct {
            fn less(_: void, x: Kern, y: Kern) bool {
                return x.left < y.left or (x.left == y.left and x.right < y.right);
            }
        }.less);
        return .{ .off = off, .stride = stride, .line_height = line_height, .glyphs = glyphs, .kerns = kerns };
    }
};

/// A command buffer for a width x height image, with room for capacity words.
pub const Buffer = struct {
    b: *c.fd_buf,

    pub fn begin(width: u32, height: u32, capacity: u32) Error!Buffer {
        var p: ?*c.fd_buf = null;
        try ok(c.fd_begin(width, height, capacity, &p));
        return .{ .b = p orelse return error.Unknown };
    }
    pub fn clear(self: Buffer, colour: u32) Error!void {
        return ok(c.fd_clear(self.b, colour));
    }
    pub fn rect(self: Buffer, x0: u32, y0: u32, x1: u32, y1: u32, colour: u32) Error!void {
        return ok(c.fd_rect(self.b, x0, y0, x1, y1, colour));
    }
    pub fn tri(self: Buffer, x0: u32, y0: u32, x1: u32, y1: u32, x2: u32, y2: u32, colour: u32) Error!void {
        return ok(c.fd_tri(self.b, x0, y0, x1, y1, x2, y2, colour));
    }
    pub fn blend(self: Buffer, mode: u32) Error!void {
        return ok(c.fd_blend(self.b, mode));
    }
    /// The iw x ih image at word off of the sources buffer, its source rect drawn over the destination rect, sampled with filter
    /// (nearest or bilinear) and scaled by opacity / 255.
    pub fn image(self: Buffer, off: u32, iw: u32, ih: u32, stride: u32, dx0: u32, dy0: u32, dx1: u32, dy1: u32, sx0: u32, sy0: u32, sx1: u32, sy1: u32, filter: u32, opacity: u32) Error!void {
        return ok(c.fd_image(self.b, off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filter, opacity));
    }
    /// The gw x gh coverage rect at gx, gy of the atlas at word off, stride words a row, copied 1:1 to dx, dy in colour.
    pub fn glyph(self: Buffer, off: u32, stride: u32, gx: u32, gy: u32, gw: u32, gh: u32, dx: u32, dy: u32, colour: u32) Error!void {
        return ok(c.fd_glyph(self.b, off, stride, gx, gy, gw, gh, dx, dy, colour));
    }
    /// The paint for the rectangles, triangles and glyphs after it, in place of their colours: solid (every other argument 0), or a
    /// linear gradient from (a, b) to (c, d), a radial one about (a, b) of radius c, or a conic one about (a, b) from the angle c,
    /// its angles from the table of tn + 1 words at toff of the sources buffer (angleTable). Its n stops are two words each at off:
    /// a position 0..turn and a premultiplied colour. Points in 1/16 pixel.
    pub fn paint(self: Buffer, kind: u32, off: u32, n: u32, a: u32, b: u32, c_: u32, d: u32, toff: u32, tn: u32) Error!void {
        return ok(c.fd_paint(self.b, kind, off, n, a, b, c_, d, toff, tn));
    }
    /// The clip for the commands after it, clear among them: only the pixels x0 <= x < x1, y0 <= y < y1 change. It replaces the clip
    /// before it, and at the start the clip is the whole image. An empty or inverted rectangle leaves nothing to draw on.
    pub fn clip(self: Buffer, x0: u32, y0: u32, x1: u32, y1: u32) Error!void {
        return ok(c.fd_clip(self.b, x0, y0, x1, y1));
    }
    /// A triangle added to the shape, at 16 samples a pixel: its samples join the shape's (union_) or are flipped in it (evenodd,
    /// so the triangles (p0, p1, p2), (p0, p2, p3), ... of any polygon give its even-odd inside).
    pub fn cover(self: Buffer, rule: u32, x0: u32, y0: u32, x1: u32, y1: u32, x2: u32, y2: u32) Error!void {
        return ok(c.fd_cover(self.b, rule, x0, y0, x1, y1, x2, y2));
    }
    /// The shape painted with smooth edges, each pixel by the share of its samples covered, in the colour or the paint; then
    /// emptied.
    pub fn shape(self: Buffer, colour: u32) Error!void {
        return ok(c.fd_shape(self.b, colour));
    }
    /// UTF-8 laid out in a font from the pen at (x, y), the left end of the first line's baseline, one glyph command a visible
    /// glyph; where the pen ends. Bytes that are not UTF-8 are read as U+FFFD.
    pub fn text(self: Buffer, font: Font, utf8: []const u8, x: i32, y: i32, colour: u32) Error!Pen {
        const t = c.fd_font{
            .off = font.off,
            .stride = font.stride,
            .line_height = font.line_height,
            .nglyphs = @intCast(font.glyphs.len),
            .glyphs = font.glyphs.ptr,
            .nkerns = @intCast(font.kerns.len),
            .kerns = font.kerns.ptr,
        };
        var pen: Pen = .{ .x = 0, .y = 0 };
        try ok(c.fd_text(self.b, &t, utf8.ptr, utf8.len, x, y, colour, &pen.x, &pen.y));
        return pen;
    }
    /// The buffer's words, in memory from allocator that the caller frees.
    pub fn words(self: Buffer, allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]u32 {
        var n: usize = 0;
        try ok(c.fd_words(self.b, null, 0, &n));
        const out = try allocator.alloc(u32, n);
        errdefer allocator.free(out);
        try ok(c.fd_words(self.b, out.ptr, out.len, &n));
        return out;
    }
    /// The bins for the tiled kernel, tiles tile x tile pixels, in memory from allocator that the caller frees, and the longest
    /// tile's list, the kernel's first bound.
    pub fn bins(self: Buffer, allocator: std.mem.Allocator, tile: u32) (Error || std.mem.Allocator.Error)!Bins {
        var n: usize = 0;
        var longest: u32 = 0;
        try ok(c.fd_bins(self.b, tile, null, 0, &n, &longest));
        const out = try allocator.alloc(u32, n);
        errdefer allocator.free(out);
        try ok(c.fd_bins(self.b, tile, out.ptr, out.len, &n, &longest));
        return .{ .words = out, .longest = longest };
    }
};

/// A buffer's bins for the tiled kernel, and the longest tile's list.
pub const Bins = struct { words: []u32, longest: u32 };

/// The shape of a command buffer the kernel may run with a sources buffer of that many words, or why it may not.
pub fn check(w: []const u32, sources: usize) Error!Info {
    var i: c.fd_info = undefined;
    try ok(c.fd_check(w.ptr, w.len, sources, &i));
    return .{ .width = i.width, .height = i.height, .commands = i.commands };
}

/// The standard angle table of steps 64 or 256 (steps + 1 words), to put in the sources buffer for a conic paint; null for other
/// steps. They are the library's: do not free them.
pub fn angleTable(steps: u32) ?[]const u32 {
    var n: usize = 0;
    const p = c.fd_angle_table(steps, &n);
    if (p == null) return null;
    return p[0..n];
}

/// The raster kernel's words, for FahrGPU's loader: buffer 0 the commands, buffer 1 the image, buffer 2 the sources; two bounds,
/// the command count and stop_bound. They are the library's: do not free them.
pub fn kernel() []const u32 {
    var n: usize = 0;
    const p = c.fd_kernel(&n);
    return p[0..n];
}

/// The tiled kernel's words: buffer 2 the sources, buffer 3 the bins; two bounds, the longest list and stop_bound. They are the
/// library's: do not free them.
pub fn kernelTiled() []const u32 {
    var n: usize = 0;
    const p = c.fd_kernel_tiled(&n);
    return p[0..n];
}
