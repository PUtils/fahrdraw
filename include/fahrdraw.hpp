// fahrdraw for C++: a header-only wrapper over fahrdraw.h, the library's flat C ABI. Every check is the library's (core/fd.pnk);
// this header only moves arguments and answers, and turns an answer other than FD_OK into a fahrdraw::error. C++17.
//
//     fahrdraw::init();
//     fahrdraw::buffer b(320, 200);
//     b.clear(fahrdraw::rgba(20, 24, 40));
//     b.blend(fahrdraw::over);
//     b.tri(16 * 10, 16 * 180, 16 * 160, 16 * 20, 16 * 310, 16 * 180, fahrdraw::rgba(63, 63, 209, 230));
//     std::vector<uint32_t> words = b.words();    // the command buffer, for FahrGPU
//     auto k = fahrdraw::kernel();                 // the raster kernel's words, for FahrGPU's loader
//
// The rules of fahrdraw.h hold: init once, before anything else; not thread safe. A buffer lives in the library's memory for as
// long as the library does, so a fahrdraw::buffer is a handle, cheap to copy, and there is nothing to free.
#ifndef FAHRDRAW_HPP
#define FAHRDRAW_HPP

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "fahrdraw.h"

namespace fahrdraw {

constexpr int abi_version = 2;    // the ABI this header was written against
constexpr uint32_t replace = FD_REPLACE, over = FD_OVER;
constexpr uint32_t union_ = FD_UNION, evenodd = FD_EVENODD; // cover's rules
constexpr uint32_t nearest = FD_NEAREST, bilinear = FD_BILINEAR;
constexpr uint32_t max_side = FD_MAX_SIDE, sub = FD_SUB, max_fixed = FD_MAX_FIXED;
constexpr uint32_t solid = FD_SOLID, linear = FD_LINEAR, radial = FD_RADIAL, conic = FD_CONIC;
constexpr uint32_t max_stops = FD_MAX_STOPS, turn = FD_TURN, stop_bound = FD_STOP_BOUND;

inline const char *reason(int code) {
    switch (code) {
    case FD_E_HEADER: return "header";
    case FD_E_SIZE: return "size";
    case FD_E_COMMAND: return "command";
    case FD_E_COLOUR: return "colour not premultiplied";
    case FD_E_RECT: return "rectangle out of range";
    case FD_E_TRIANGLE: return "triangle out of range";
    case FD_E_BLEND: return "blend mode";
    case FD_E_TRAILING: return "trailing words";
    case FD_E_FULL: return "no room in the buffer";
    case FD_E_STATE: return "library state";
    case FD_E_ARG: return "argument";
    case FD_E_IMAGE: return "image out of range";
    case FD_E_SOURCES: return "image, glyph, stops or angle table past the sources";
    case FD_E_GLYPH: return "glyph out of range";
    case FD_E_PAINT: return "paint out of range";
    case FD_E_CLIP: return "clip out of range";
    case FD_E_SHAPE: return "shape rule";
    default: return "error";
    }
}

// An answer other than FD_OK; code() is the FD_E_* number.
class error : public std::runtime_error {
public:
    explicit error(int code) : std::runtime_error(reason(code)), code_(code) {}
    int code() const noexcept { return code_; }
private:
    int code_;
};

inline void ok(int r) { if (r != FD_OK) throw error(r); }

// Checks the library speaks this header's ABI, then fd_init. Call once.
inline void init(uint64_t heap_bytes = 64ull << 20) {
    if (fd_abi_version() != abi_version) throw std::runtime_error("libfahrdraw speaks another ABI");
    ok(fd_init(heap_bytes));
}

inline uint32_t rgba(uint8_t r, uint8_t g, uint8_t b, uint8_t a = 255) { return fd_rgba(r, g, b, a); }

// What check found in a buffer it accepts.
struct info { uint32_t width, height, commands; };

// A buffer's bins for the tiled kernel, and the longest tile's list, its one bound.
struct bins_t { std::vector<uint32_t> words; uint32_t longest; };

// A glyph of a font: {codepoint, gx, gy, gw, gh, bx, by, advance}; a kerning pair: {left, right, adjust}. fahrdraw.h says what each is.
using glyph_info = fd_glyph_info;
using kern = fd_kern;

// Where text left the pen.
struct pen { int32_t x, y; };

// A glyph table for buffer::text: the atlas at word off of the sources buffer, stride words a row, and its glyphs and kerning pairs
// (in any order: they are sorted here, as fd_text needs). tools/fahrdraw atlas makes one from a font file.
class font {
public:
    font(uint32_t off, uint32_t stride, int32_t line_height, std::vector<glyph_info> glyphs, std::vector<kern> kerns = {})
        : off_(off), stride_(stride), line_height_(line_height), glyphs_(std::move(glyphs)), kerns_(std::move(kerns)) {
        std::sort(glyphs_.begin(), glyphs_.end(), [](const glyph_info &a, const glyph_info &b) { return a.codepoint < b.codepoint; });
        std::sort(kerns_.begin(), kerns_.end(),
                  [](const kern &a, const kern &b) { return a.left != b.left ? a.left < b.left : a.right < b.right; });
    }
    // The table as fd_text reads it; it points into this font, so it lives no longer.
    fd_font table() const {
        return {off_, stride_, line_height_, uint32_t(glyphs_.size()), glyphs_.data(), uint32_t(kerns_.size()), kerns_.data()};
    }
private:
    uint32_t off_, stride_;
    int32_t line_height_;
    std::vector<glyph_info> glyphs_;
    std::vector<kern> kerns_;
};

class buffer {
public:
    buffer(uint32_t width, uint32_t height, uint32_t capacity = 4096) { ok(fd_begin(width, height, capacity, &b_)); }
    void clear(uint32_t colour) { ok(fd_clear(b_, colour)); }
    void rect(uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1, uint32_t colour) { ok(fd_rect(b_, x0, y0, x1, y1, colour)); }
    void tri(uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1, uint32_t x2, uint32_t y2, uint32_t colour) {
        ok(fd_tri(b_, x0, y0, x1, y1, x2, y2, colour));
    }
    void blend(uint32_t mode) { ok(fd_blend(b_, mode)); }
    // The iw x ih image at word off of the sources buffer, its source rect drawn over the destination rect.
    void image(uint32_t off, uint32_t iw, uint32_t ih, uint32_t stride, uint32_t dx0, uint32_t dy0, uint32_t dx1, uint32_t dy1,
               uint32_t sx0, uint32_t sy0, uint32_t sx1, uint32_t sy1, uint32_t filter = FD_NEAREST, uint32_t opacity = 255) {
        ok(fd_image(b_, off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filter, opacity));
    }
    // The gw x gh coverage rect at gx, gy of the atlas at word off, copied 1:1 to dx, dy in colour.
    void glyph(uint32_t off, uint32_t stride, uint32_t gx, uint32_t gy, uint32_t gw, uint32_t gh, uint32_t dx, uint32_t dy,
               uint32_t colour) {
        ok(fd_glyph(b_, off, stride, gx, gy, gw, gh, dx, dy, colour));
    }
    // The paint for the rectangles, triangles and glyphs after it: solid, or a linear, radial or conic gradient of n stops at word
    // off of the sources buffer. fahrdraw.h's fd_paint says what a, b, c, d, toff and tn are for each kind.
    void paint(uint32_t kind, uint32_t off = 0, uint32_t n = 0, uint32_t a = 0, uint32_t b = 0, uint32_t c = 0, uint32_t d = 0,
               uint32_t toff = 0, uint32_t tn = 0) {
        ok(fd_paint(b_, kind, off, n, a, b, c, d, toff, tn));
    }
    // The clip for the commands after it, clear among them: only the pixels x0 <= x < x1, y0 <= y < y1 change. It replaces the clip
    // before it, and at the start the clip is the whole image. An empty or inverted rectangle leaves nothing to draw on.
    void clip(uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1) { ok(fd_clip(b_, x0, y0, x1, y1)); }
    // A triangle added to the shape, at 16 samples a pixel: its samples join the shape's (union_) or are flipped in it (evenodd, so
    // the triangles (p0, p1, p2), (p0, p2, p3), ... of any polygon give its even-odd inside).
    void cover(uint32_t rule, uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1, uint32_t x2, uint32_t y2) {
        ok(fd_cover(b_, rule, x0, y0, x1, y1, x2, y2));
    }
    // The shape painted with smooth edges, each pixel by the share of its samples covered, in the colour or the paint; then
    // emptied.
    void shape(uint32_t colour) { ok(fd_shape(b_, colour)); }
    // UTF-8 laid out in a font from the pen at (x, y) on the baseline, one glyph command a visible glyph; where the pen ends.
    pen text(const font &f, std::string_view utf8, int32_t x, int32_t y, uint32_t colour) {
        fd_font t = f.table();
        pen p{0, 0};
        ok(fd_text(b_, &t, utf8.data(), utf8.size(), x, y, colour, &p.x, &p.y));
        return p;
    }
    std::vector<uint32_t> words() const {
        size_t n = 0;
        ok(fd_words(b_, nullptr, 0, &n));
        std::vector<uint32_t> out(n);
        ok(fd_words(b_, out.data(), out.size(), &n));
        out.resize(n);
        return out;
    }
    // The bins for the tiled kernel, tiles tile x tile pixels.
    bins_t bins(uint32_t tile) const {
        size_t n = 0;
        uint32_t longest = 0;
        ok(fd_bins(b_, tile, nullptr, 0, &n, &longest));
        std::vector<uint32_t> out(n);
        ok(fd_bins(b_, tile, out.data(), out.size(), &n, &longest));
        out.resize(n);
        return {out, longest};
    }
private:
    fd_buf *b_ = nullptr;
};

// The shape of a command buffer the kernel may run with a sources buffer of that many words; throws fahrdraw::error otherwise.
inline info check(const std::vector<uint32_t> &words, size_t sources = 0) {
    fd_info i{};
    ok(fd_check(words.data(), words.size(), sources, &i));
    return {i.width, i.height, i.commands};
}

// The standard angle table of steps 64 or 256 (steps + 1 words), to put in the sources for a conic paint; empty for other steps.
inline std::vector<uint32_t> angle_table(uint32_t steps) {
    size_t n = 0;
    const uint32_t *p = fd_angle_table(steps, &n);
    return p ? std::vector<uint32_t>(p, p + n) : std::vector<uint32_t>();
}

// The raster kernel's words, for FahrGPU's loader: buffer 0 the commands, buffer 1 the image, buffer 2 the sources; two bounds,
// the command count and stop_bound.
inline std::vector<uint32_t> kernel() {
    size_t n = 0;
    const uint32_t *p = fd_kernel(&n);
    return std::vector<uint32_t>(p, p + n);
}

// The tiled kernel's words: buffer 2 the sources, buffer 3 the bins; two bounds, the longest list and stop_bound.
inline std::vector<uint32_t> kernel_tiled() {
    size_t n = 0;
    const uint32_t *p = fd_kernel_tiled(&n);
    return std::vector<uint32_t>(p, p + n);
}

}  // namespace fahrdraw

#endif
