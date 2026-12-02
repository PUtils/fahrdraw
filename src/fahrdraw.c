/* The C side of fahrdraw.h: CakeML's runtime set up once, command buffers laid out in the Pancake program's memory, and the calls
   handed to core/fd.pnk's entry points. It moves words and decides nothing fd.pnk decides: every check of a command or a buffer is
   fd.pnk's. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "fahrdraw.h"

extern void cml_main(void);
extern void *cml_heap;
extern void *cml_stack;
extern void *cml_stackend;
extern void fd_pk_check(uint64_t k);
extern void fd_pk_begin(uint64_t k);
extern void fd_pk_emit(uint64_t k);
extern void fd_pk_bins(uint64_t k);

#define MIB (1024ULL * 1024ULL)
#define BLOCK 176   /* a control block: 22 cells */

struct fd_buf {
    uint8_t *k;     /* its control block in the Pancake memory; its words follow it */
    uint32_t cap;
};

static uint8_t *base, *next, *top;
static int ready;

void cml_exit(int arg) {
    fprintf(stderr, "fahrdraw: the CakeML runtime stopped with code %d\n", arg);
    abort();
}

void cml_err(int arg) { cml_exit(arg); }

/* main's only foreign call: where the Pancake program's memory starts. */
void ffifdbase(uint8_t *c, long clen, uint8_t *a, long alen) {
    (void)c; (void)clen; (void)alen;
    base = a;
}

static void put(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static uint64_t get(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

int fd_abi_version(void) { return FD_ABI_VERSION; }
const char *fd_version(void) { return FD_VERSION; }

int fd_init(uint64_t heap_bytes) {
    if (ready) return FD_E_STATE;
    uint64_t heap = (heap_bytes + MIB - 1) / MIB * MIB, stack = 8 * MIB;
    if (heap < MIB) heap = MIB;
    if (heap > (1ULL << 40)) return FD_E_STATE;
    cml_heap = malloc((size_t)(heap + stack));
    if (cml_heap == NULL) return FD_E_STATE;
    cml_stack = (uint8_t *)cml_heap + heap;
    cml_stackend = (uint8_t *)cml_stack + stack;
    cml_main();
    if (base == NULL || base < (uint8_t *)cml_heap || base >= (uint8_t *)cml_stack) return FD_E_STATE;
    next = base + 64;
    top = cml_stack;
    ready = 1;
    return FD_OK;
}

int fd_begin(uint32_t width, uint32_t height, uint32_t capacity, fd_buf **out) {
    if (!ready) return FD_E_STATE;
    if (out == NULL) return FD_E_ARG;
    uint64_t need = BLOCK + 8ULL * capacity;
    if ((uint64_t)(top - next) < need) return FD_E_STATE;
    fd_buf *b = malloc(sizeof *b);
    if (b == NULL) return FD_E_STATE;
    uint8_t *k = next;
    memset(k, 0, BLOCK);
    put(k, (uint64_t)(uintptr_t)(k + BLOCK));
    put(k + 8, capacity);
    put(k + 16, width);
    put(k + 24, height);
    fd_pk_begin((uint64_t)(uintptr_t)k);
    int r = (int)get(k + 32);
    if (r != FD_OK) { free(b); return r; }
    next += need;
    b->k = k;
    b->cap = capacity;
    *out = b;
    return FD_OK;
}

static int emit(fd_buf *b, uint32_t op, const uint32_t *args, int n) {
    if (!ready) return FD_E_STATE;
    if (b == NULL) return FD_E_ARG;
    put(b->k + 48, op);
    for (int i = 0; i < 14; i++) put(b->k + 56 + 8 * i, i < n ? args[i] : 0);
    fd_pk_emit((uint64_t)(uintptr_t)b->k);
    return (int)get(b->k + 32);
}

int fd_clear(fd_buf *b, uint32_t colour) { uint32_t a[] = {colour}; return emit(b, 1, a, 1); }
int fd_rect(fd_buf *b, uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1, uint32_t colour) {
    uint32_t a[] = {x0, y0, x1, y1, colour};
    return emit(b, 2, a, 5);
}
int fd_tri(fd_buf *b, uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1, uint32_t x2, uint32_t y2, uint32_t colour) {
    uint32_t a[] = {x0, y0, x1, y1, x2, y2, colour};
    return emit(b, 3, a, 7);
}
int fd_blend(fd_buf *b, uint32_t mode) { uint32_t a[] = {mode}; return emit(b, 4, a, 1); }
int fd_image(fd_buf *b, uint32_t off, uint32_t iw, uint32_t ih, uint32_t stride, uint32_t dx0, uint32_t dy0, uint32_t dx1, uint32_t dy1,
             uint32_t sx0, uint32_t sy0, uint32_t sx1, uint32_t sy1, uint32_t filter, uint32_t opacity) {
    uint32_t a[] = {off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filter, opacity};
    return emit(b, 5, a, 14);
}

int fd_glyph(fd_buf *b, uint32_t off, uint32_t stride, uint32_t gx, uint32_t gy, uint32_t gw, uint32_t gh, uint32_t dx, uint32_t dy,
             uint32_t colour) {
    uint32_t a[] = {off, stride, gx, gy, gw, gh, dx, dy, colour};
    return emit(b, 6, a, 9);
}

int fd_paint(fd_buf *b, uint32_t kind, uint32_t off, uint32_t n, uint32_t a0, uint32_t b0, uint32_t c, uint32_t d, uint32_t toff,
             uint32_t tn) {
    uint32_t a[] = {kind, off, n, a0, b0, c, d, toff, tn};
    return emit(b, 7, a, 9);
}

int fd_clip(fd_buf *b, uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1) {
    uint32_t a[] = {x0, y0, x1, y1};
    return emit(b, 8, a, 4);
}

int fd_cover(fd_buf *b, uint32_t rule, uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1, uint32_t x2, uint32_t y2) {
    uint32_t a[] = {rule, x0, y0, x1, y1, x2, y2};
    return emit(b, 9, a, 7);
}

int fd_shape(fd_buf *b, uint32_t colour) {
    return emit(b, 10, &colour, 1);
}

/* Text layout: the one part of the library that decides something in C. It is tested against tools/fdtools/text.py, not proved;
   every glyph command it writes still goes through the proved emit. */
static uint32_t utf8_next(const unsigned char *s, size_t len, size_t *i) {
    unsigned c = s[*i];
    int n = c < 0x80 ? 0 : (c & 0xE0) == 0xC0 ? 1 : (c & 0xF0) == 0xE0 ? 2 : (c & 0xF8) == 0xF0 ? 3 : -1;
    if (n == 0) { (*i)++; return c; }
    if (n < 0 || *i + n >= len) { (*i)++; return 0xFFFD; }
    uint32_t cp = c & (0x3F >> n);
    for (int j = 1; j <= n; j++) {
        unsigned d = s[*i + j];
        if ((d & 0xC0) != 0x80) { (*i)++; return 0xFFFD; }
        cp = (cp << 6) | (d & 0x3F);
    }
    static const uint32_t least[] = {0, 0x80, 0x800, 0x10000};
    if (cp < least[n] || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) { (*i)++; return 0xFFFD; }
    *i += n + 1;
    return cp;
}

static const fd_glyph_info *find_glyph(const fd_font *f, uint32_t cp) {
    uint32_t lo = 0, hi = f->nglyphs;
    while (lo < hi) {
        uint32_t m = lo + (hi - lo) / 2;
        if (f->glyphs[m].codepoint < cp) lo = m + 1; else hi = m;
    }
    return lo < f->nglyphs && f->glyphs[lo].codepoint == cp ? &f->glyphs[lo] : NULL;
}

static int32_t kerning(const fd_font *f, uint32_t l, uint32_t r) {
    uint32_t lo = 0, hi = f->nkerns;
    while (lo < hi) {
        uint32_t m = lo + (hi - lo) / 2;
        const fd_kern *k = &f->kerns[m];
        if (k->left < l || (k->left == l && k->right < r)) lo = m + 1; else hi = m;
    }
    return lo < f->nkerns && f->kerns[lo].left == l && f->kerns[lo].right == r ? f->kerns[lo].adjust : 0;
}

int fd_text(fd_buf *b, const fd_font *font, const char *utf8, size_t len, int32_t x, int32_t y, uint32_t colour,
            int32_t *pen_x, int32_t *pen_y) {
    if (!ready) return FD_E_STATE;
    if (b == NULL || font == NULL || (utf8 == NULL && len > 0) || (font->glyphs == NULL && font->nglyphs > 0) ||
        (font->kerns == NULL && font->nkerns > 0)) return FD_E_ARG;
    uint8_t *w = b->k + BLOCK;
    uint64_t used = get(b->k + 40), count = get(w + 16);
    int64_t W = (int64_t)get(w + 24), H = (int64_t)get(w + 32);
    int64_t px = x, py = y;
    uint32_t prev = 0;
    int have_prev = 0;
    size_t i = 0;
    while (i < len) {
        uint32_t cp = utf8_next((const unsigned char *)utf8, len, &i);
        if (cp == '\n') { px = x; py += font->line_height; have_prev = 0; continue; }
        const fd_glyph_info *g = find_glyph(font, cp);
        if (g == NULL) g = find_glyph(font, 0xFFFD);
        if (g == NULL) g = find_glyph(font, '?');
        if (g == NULL) continue;
        if (have_prev) px += kerning(font, prev, g->codepoint);
        prev = g->codepoint; have_prev = 1;
        int64_t dx = px + g->bx, dy = py - g->by, gx = g->gx, gy = g->gy, gw = g->gw, gh = g->gh;
        if (dx < 0) { gx -= dx; gw += dx; dx = 0; }
        if (dy < 0) { gy -= dy; gh += dy; dy = 0; }
        if (gw > 0 && gh > 0 && dx < W && dy < H) {
            int r = fd_glyph(b, font->off, font->stride, (uint32_t)gx, (uint32_t)gy, (uint32_t)gw, (uint32_t)gh, (uint32_t)dx,
                             (uint32_t)dy, colour);
            if (r != FD_OK) { put(b->k + 40, used); put(w + 16, count); return r; }
        }
        px += g->advance;
    }
    if (pen_x != NULL) *pen_x = (int32_t)px;
    if (pen_y != NULL) *pen_y = (int32_t)py;
    return FD_OK;
}

int fd_words(const fd_buf *b, uint32_t *out, size_t cap, size_t *n) {
    if (!ready) return FD_E_STATE;
    if (b == NULL || n == NULL) return FD_E_ARG;
    uint64_t used = get(b->k + 40);
    *n = (size_t)used;
    if (out != NULL) {
        uint8_t *w = b->k + BLOCK;
        for (uint64_t i = 0; i < used && i < cap; i++) out[i] = (uint32_t)get(w + 8 * i);
    }
    return FD_OK;
}

int fd_check(const uint32_t *words, size_t n, size_t sources, fd_info *info) {
    if (!ready) return FD_E_STATE;
    if (words == NULL && n > 0) return FD_E_ARG;
    uint64_t need = BLOCK + 8ULL * n;
    if ((uint64_t)(top - next) < need) return FD_E_STATE;
    uint8_t *k = next, *w = next + BLOCK;   /* free memory, used for the call only */
    memset(k, 0, BLOCK);
    for (size_t i = 0; i < n; i++) put(w + 8 * i, words[i]);
    put(k, (uint64_t)(uintptr_t)w);
    put(k + 8, n);
    put(k + 48, sources > 0xFFFFFFFFu ? 0xFFFFFFFFu : sources);
    fd_pk_check((uint64_t)(uintptr_t)k);
    int r = (int)get(k + 16);
    if (r == FD_OK && info != NULL) {
        info->width = (uint32_t)get(k + 24);
        info->height = (uint32_t)get(k + 32);
        info->commands = (uint32_t)get(k + 40);
    }
    return r;
}

int fd_bins(const fd_buf *b, uint32_t tile, uint32_t *out, size_t cap, size_t *n, uint32_t *longest) {
    if (!ready) return FD_E_STATE;
    if (b == NULL || n == NULL) return FD_E_ARG;
    uint64_t avail = (uint64_t)(top - next);
    if (avail < BLOCK + 64) return FD_E_STATE;
    uint8_t *k = next, *o = next + BLOCK;   /* free memory, used for the call only */
    memset(k, 0, BLOCK);
    put(k, get(b->k));
    put(k + 16, tile);
    put(k + 24, (uint64_t)(uintptr_t)o);
    put(k + 32, (avail - BLOCK) / 8);
    fd_pk_bins((uint64_t)(uintptr_t)k);
    int r = (int)get(k + 40);
    if (r != FD_OK) return r;
    uint64_t used = get(k + 48);
    *n = (size_t)used;
    if (longest != NULL) *longest = (uint32_t)get(k + 56);
    if (out != NULL)
        for (uint64_t i = 0; i < used && i < cap; i++) out[i] = (uint32_t)get(o + 8 * i);
    return FD_OK;
}

uint32_t fd_rgba(uint8_t r, uint8_t g, uint8_t b, uint8_t a) {
    uint32_t pr = ((uint32_t)r * a + 127) / 255, pg = ((uint32_t)g * a + 127) / 255, pb = ((uint32_t)b * a + 127) / 255;
    return pr | (pg << 8) | (pb << 16) | ((uint32_t)a << 24);
}
