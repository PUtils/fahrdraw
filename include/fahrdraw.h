/* fahrdraw: an exact rendering library for FahrGPU.

   A program writes draw commands into a command buffer with fd_begin and the fd_clear ... fd_blend calls, hands the buffer's words
   and the raster kernel's words (fd_kernel) to FahrGPU, and dispatches the kernel over one thread per pixel: the image it leaves is
   the specification's, proved in HOL4 (hol/fdRasterScript.sml, raster_correct). The checker and the encoder behind this header are
   Pancake (core/fd.pnk), compiled by CakeML; docs/design.md says what is proved of them and what is not.

   Rules for the caller:
   1. Call fd_init once, before anything else. The library is not thread safe.
   2. A command buffer lives in the library's memory; read its words only through fd_words.
   3. Every call answers FD_OK or why not, and a refused call changes nothing. Nothing aborts. */
#ifndef FAHRDRAW_H
#define FAHRDRAW_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define FD_ABI_VERSION 2    /* bumped only when an existing symbol changes meaning */
#define FD_VERSION "0.1.0"

enum {
    FD_OK = 0,
    FD_E_HEADER = 1,       /* not a command buffer: too short, a wrong magic word or version */
    FD_E_SIZE = 2,         /* width or height 0, or more than FD_MAX_SIDE */
    FD_E_COMMAND = 3,      /* a command missing, cut short or unknown */
    FD_E_COLOUR = 4,       /* a colour not premultiplied: red, green or blue more than alpha */
    FD_E_RECT = 5,         /* a rectangle coordinate more than FD_MAX_SIDE */
    FD_E_TRIANGLE = 6,     /* a triangle vertex FD_MAX_FIXED or more */
    FD_E_BLEND = 7,        /* a blend mode other than FD_REPLACE or FD_OVER */
    FD_E_TRAILING = 8,     /* words after the last command */
    FD_E_FULL = 9,         /* no room in the buffer */
    FD_E_STATE = 10,       /* fd_init not called, called twice, or out of memory */
    FD_E_ARG = 11,         /* a null pointer or a size that cannot be, a tile size among them */
    FD_E_IMAGE = 12,       /* an image out of range: its size, stride, rects, filter or opacity */
    FD_E_SOURCES = 13,     /* an image, glyph, gradient's stops or angle table reaching past the end of the sources fd_check was given */
    FD_E_GLYPH = 14,       /* a glyph out of range: its stride, rect or position */
    FD_E_PAINT = 15,       /* a paint out of range: its kind, stops, points, radius, start angle or table, or a field it does not use not 0 */
    FD_E_CLIP = 16,        /* a clip coordinate more than FD_MAX_SIDE */
    FD_E_SHAPE = 17        /* a shape's rule other than FD_UNION or FD_EVENODD */
};

#define FD_MAX_SIDE 2048     /* pixels a side */
#define FD_SUB 16            /* fixed-point steps per pixel */
#define FD_MAX_FIXED 32768   /* vertices are 0 <= v < FD_MAX_FIXED, in 1/16 pixel */
#define FD_REPLACE 0
#define FD_OVER 1
#define FD_UNION 0           /* fd_cover's rules */
#define FD_EVENODD 1
#define FD_NEAREST 0
#define FD_BILINEAR 1
#define FD_SOLID 0
#define FD_LINEAR 1
#define FD_RADIAL 2
#define FD_CONIC 3
#define FD_MAX_STOPS 256
#define FD_TURN 65536        /* a gradient's positions and a conic's angles run 0..FD_TURN */
#define FD_STOP_BOUND (FD_MAX_STOPS - 1)  /* the kernels' second dispatch bound */

typedef struct fd_buf fd_buf;

/* What fd_check found in a buffer it accepts. */
typedef struct {
    uint32_t width, height, commands;
} fd_info;

int fd_abi_version(void);
const char *fd_version(void);

/* heap_bytes: memory for command buffers; at least 1 MiB is used. */
int fd_init(uint64_t heap_bytes);

/* A new command buffer for a width x height image, with room for capacity words (each command takes 2 to 8, the header 5). */
int fd_begin(uint32_t width, uint32_t height, uint32_t capacity, fd_buf **out);
int fd_clear(fd_buf *b, uint32_t colour);
int fd_rect(fd_buf *b, uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1, uint32_t colour);
int fd_tri(fd_buf *b, uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1, uint32_t x2, uint32_t y2, uint32_t colour);
int fd_blend(fd_buf *b, uint32_t mode);
/* The iw x ih image at word off of the sources buffer, row y at off + y * stride, its source rect sx0 <= x < sx1, sy0 <= y < sy1
   drawn over the pixels dx0 <= x < dx1, dy0 <= y < dy1: sampled at pixel centres, FD_NEAREST or FD_BILINEAR, clamped to the source
   rect, scaled by opacity / 255, and painted in the current blend mode. */
int fd_image(fd_buf *b, uint32_t off, uint32_t iw, uint32_t ih, uint32_t stride, uint32_t dx0, uint32_t dy0, uint32_t dx1, uint32_t dy1,
             uint32_t sx0, uint32_t sy0, uint32_t sx1, uint32_t sy1, uint32_t filter, uint32_t opacity);

/* A glyph: the gw x gh coverage rect at gx, gy of the atlas at word off of the sources buffer (stride words a row, four 8-bit
   coverages a word, pixel x of a row in byte x % 4 of word x / 4), copied 1:1 to the pixels dx <= x < dx + gw, dy <= y < dy + gh:
   each pixel colour with every channel scaled by its coverage, painted in the current blend mode. */
int fd_glyph(fd_buf *b, uint32_t off, uint32_t stride, uint32_t gx, uint32_t gy, uint32_t gw, uint32_t gh, uint32_t dx, uint32_t dy,
             uint32_t colour);

/* The paint for the rectangles, triangles and glyphs after it, in place of their colours (a glyph's coverage scales the paint):
   FD_SOLID, each its own colour again, every other argument 0; FD_LINEAR from (a, b) to (c, d), t the pixel centre's projection
   on that line; FD_RADIAL about (a, b) of radius c, t the distance over the radius; FD_CONIC about (a, b) from the angle c (in
   1/FD_TURN turns, clockwise from +x on screen), its angles from the table of tn + 1 words at toff in the sources (tn 64 or 256;
   fd_angle_table gives the standard ones). Points are in 1/16 pixel, below FD_MAX_FIXED. The n stops (1 to FD_MAX_STOPS) are two
   words each at off in the sources: a position 0..FD_TURN, in order, and a premultiplied colour; past the ends the end colours
   carry on, between two stops the two are mixed in premultiplied colour. Fields a kind does not use are 0. */
int fd_paint(fd_buf *b, uint32_t kind, uint32_t off, uint32_t n, uint32_t a, uint32_t bb, uint32_t c, uint32_t d, uint32_t toff,
             uint32_t tn);
/* The clip for the commands after it, fd_clear among them: only the pixels x0 <= x < x1, y0 <= y < y1 change. It replaces the clip
   before it; at the start the clip is the whole image, so fd_clip(b, 0, 0, width, height) takes it away. An empty or inverted
   rectangle leaves nothing to draw on. */
int fd_clip(fd_buf *b, uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1);
/* Smooth edges: a shape is the triangles fd_cover adds, sampled at 16 points a pixel, and fd_shape paints it once, so triangles that
   meet leave no seam between them. With FD_UNION a triangle's samples join the shape; with FD_EVENODD they are flipped in it, so the
   triangles (p0, p1, p2), (p0, p2, p3), ... of any polygon give its even-odd inside. Vertices as fd_tri's. fd_shape paints each pixel
   in the colour, or the paint, scaled by the share of its samples covered, in the blend mode and the clip, and empties the shape; a
   shape never painted draws nothing. */
int fd_cover(fd_buf *b, uint32_t rule, uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1, uint32_t x2, uint32_t y2);
int fd_shape(fd_buf *b, uint32_t colour);
/* The standard angle table of steps 64 or 256 (steps + 1 words, *n), to put in the sources for FD_CONIC; NULL for other steps. Both
   cost the kernel the same per pixel; the larger is closer to the true angle. */
const uint32_t *fd_angle_table(uint32_t steps, size_t *n);

/* A font's glyph table, for fd_text. The atlas is made outside the library (tools/fahrdraw atlas); the library parses no fonts. */
typedef struct {
    uint32_t codepoint;
    uint32_t gx, gy, gw, gh;   /* its coverage rect in the atlas; gw or gh 0 for a glyph with no pixels, such as a space */
    int32_t bx, by;            /* the rect's top-left corner, from the pen on the baseline: bx right, by up */
    int32_t advance;           /* how far the pen moves right after the glyph */
} fd_glyph_info;
typedef struct {
    uint32_t left, right;      /* a pair of codepoints */
    int32_t adjust;            /* added to the pen between them */
} fd_kern;
typedef struct {
    uint32_t off, stride;      /* the atlas, at word off of the sources buffer, stride words a row */
    int32_t line_height;       /* how far a newline moves the baseline down */
    uint32_t nglyphs;
    const fd_glyph_info *glyphs; /* sorted by codepoint */
    uint32_t nkerns;
    const fd_kern *kerns;      /* sorted by left, then right */
} fd_font;

/* Lays len bytes of UTF-8 text out from the pen at (x, y), the left end of the first line's baseline, and writes one glyph command
   for each glyph with pixels, as fd_glyph would, clipped to the image. The pen moves right by each glyph's advance, plus the kerning
   of each pair; a newline moves it back to x, line_height down. A codepoint the font lacks is drawn as U+FFFD, else '?', else
   skipped; bytes that are not UTF-8 are read as U+FFFD. The pen's end in *pen_x, *pen_y when they are not null. Either every
   glyph is written or, with the reason, none. */
int fd_text(fd_buf *b, const fd_font *font, const char *utf8, size_t len, int32_t x, int32_t y, uint32_t colour,
            int32_t *pen_x, int32_t *pen_y);

/* The buffer's words: how many in *n, and, if out is not null, up to cap of them copied there. */
int fd_words(const fd_buf *b, uint32_t *out, size_t cap, size_t *n);

/* Whether n words are a command buffer the kernel may run, and if so its shape. */
int fd_check(const uint32_t *words, size_t n, size_t sources, fd_info *info);

/* The raster kernel's words, for FahrGPU's loader: buffer 0 the commands, buffer 1 the image, buffer 2 the sources; two bounds,
   the command count and FD_STOP_BOUND. */
const uint32_t *fd_kernel(size_t *n);

/* The bins of a buffer for the tiled kernel, tiles tile x tile pixels (1 to FD_MAX_SIDE): how many words in *n and, if out is not
   null, up to cap of them copied there; the longest tile's list in *longest, if it is not null. */
int fd_bins(const fd_buf *b, uint32_t tile, uint32_t *out, size_t cap, size_t *n, uint32_t *longest);

/* The tiled kernel's words: buffer 0 the commands, buffer 1 the image, buffer 2 the sources, buffer 3 the bins; two bounds, the
   longest list and FD_STOP_BOUND. It draws
   what the raster kernel draws (hol/fdBinsScript.sml, tiled_draws), each pixel running only its tile's commands. */
const uint32_t *fd_kernel_tiled(size_t *n);

/* A premultiplied pixel from straight 8-bit sRGB channels: red in the low byte, then green, blue and alpha. Everything that mixes
   colours mixes these bytes as they are, not in linear light. */
uint32_t fd_rgba(uint8_t r, uint8_t g, uint8_t b, uint8_t a);

#ifdef __cplusplus
}
#endif

#endif
