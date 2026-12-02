/* Drives fahrdraw.h for tests/test_core.py. Each stdin line is a test:
     check S n w0 w1 ...          prints the answer of fd_check, sources of S words, then width height commands if it accepted
     encode W H CAP op args ; ... prints the answer of fd_begin and of each command, then the buffer's words
     text W H CAP PRE off stride lh x y colour NG (cp gx gy gw gh bx by adv)* NK (l r adj)* NB bytes...
                                  writes PRE clears, then fd_text; prints its answer, the pen, then the buffer's words
   Test code only. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "fahrdraw.h"

static char line[1 << 22];

int main(void) {
    if (fd_init(256ULL << 20) != FD_OK) { fprintf(stderr, "fd_init failed\n"); return 1; }
    size_t kn; const uint32_t *k = fd_kernel(&kn);
    if (kn == 0 || k[0] != 0) { fprintf(stderr, "fd_kernel\n"); return 1; }
    static uint32_t words[1 << 20];
    while (fgets(line, sizeof line, stdin)) {
        char *p = line;
        if (strncmp(p, "check", 5) == 0) {
            p += 5;
            size_t sources = strtoull(p, &p, 10);
            size_t n = strtoull(p, &p, 10);
            for (size_t i = 0; i < n; i++) words[i] = (uint32_t)strtoull(p, &p, 10);
            fd_info info;
            int r = fd_check(words, n, sources, &info);
            if (r == FD_OK) printf("%d %u %u %u\n", r, info.width, info.height, info.commands);
            else printf("%d\n", r);
        } else if (strncmp(p, "encode", 6) == 0) {
            p += 6;
            uint32_t w = (uint32_t)strtoul(p, &p, 10), h = (uint32_t)strtoul(p, &p, 10), cap = (uint32_t)strtoul(p, &p, 10);
            fd_buf *b;
            int r = fd_begin(w, h, cap, &b);
            printf("%d", r);
            if (r != FD_OK) { printf("\n"); continue; }
            while (1) {
                while (*p == ' ' || *p == ';') p++;
                if (*p == '\n' || *p == 0) break;
                uint32_t op = (uint32_t)strtoul(p, &p, 10), a[14] = {0};
                int na = op == 1 || op == 4 ? 1 : op == 2 ? 5 : op == 3 ? 7 : op == 5 ? 14 : op == 6 || op == 7 ? 9 : op == 8 ? 4 : op == 9 ? 7 : op == 10 ? 1 : 0;
                for (int i = 0; i < na; i++) a[i] = (uint32_t)strtoul(p, &p, 10);
                int q = op == 1 ? fd_clear(b, a[0]) : op == 2 ? fd_rect(b, a[0], a[1], a[2], a[3], a[4])
                      : op == 3 ? fd_tri(b, a[0], a[1], a[2], a[3], a[4], a[5], a[6]) : op == 4 ? fd_blend(b, a[0])
                      : op == 5 ? fd_image(b, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13])
                      : op == 6 ? fd_glyph(b, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8])
                      : op == 7 ? fd_paint(b, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8])
                      : op == 8 ? fd_clip(b, a[0], a[1], a[2], a[3])
                      : op == 9 ? fd_cover(b, a[0], a[1], a[2], a[3], a[4], a[5], a[6]) : op == 10 ? fd_shape(b, a[0]) : -1;
                printf(" %d", q);
            }
            size_t n;
            fd_words(b, words, sizeof words / sizeof *words, &n);
            printf(" |");
            for (size_t i = 0; i < n; i++) printf(" %u", words[i]);
            printf("\n");
        } else if (strncmp(p, "text", 4) == 0) {
            p += 4;
            uint32_t w = (uint32_t)strtoul(p, &p, 10), h = (uint32_t)strtoul(p, &p, 10), cap = (uint32_t)strtoul(p, &p, 10);
            uint32_t pre = (uint32_t)strtoul(p, &p, 10);
            static fd_glyph_info gs[4096];
            static fd_kern ks[4096];
            static char bytes[1 << 16];
            fd_font f;
            f.off = (uint32_t)strtoul(p, &p, 10); f.stride = (uint32_t)strtoul(p, &p, 10); f.line_height = (int32_t)strtol(p, &p, 10);
            int32_t x = (int32_t)strtol(p, &p, 10), y = (int32_t)strtol(p, &p, 10);
            uint32_t col = (uint32_t)strtoul(p, &p, 10);
            f.nglyphs = (uint32_t)strtoul(p, &p, 10);
            for (uint32_t i = 0; i < f.nglyphs; i++) {
                fd_glyph_info *g = &gs[i];
                g->codepoint = (uint32_t)strtoul(p, &p, 10); g->gx = (uint32_t)strtoul(p, &p, 10); g->gy = (uint32_t)strtoul(p, &p, 10);
                g->gw = (uint32_t)strtoul(p, &p, 10); g->gh = (uint32_t)strtoul(p, &p, 10);
                g->bx = (int32_t)strtol(p, &p, 10); g->by = (int32_t)strtol(p, &p, 10); g->advance = (int32_t)strtol(p, &p, 10);
            }
            f.nkerns = (uint32_t)strtoul(p, &p, 10);
            for (uint32_t i = 0; i < f.nkerns; i++) {
                ks[i].left = (uint32_t)strtoul(p, &p, 10); ks[i].right = (uint32_t)strtoul(p, &p, 10); ks[i].adjust = (int32_t)strtol(p, &p, 10);
            }
            f.glyphs = gs; f.kerns = ks;
            size_t nb = strtoull(p, &p, 10);
            for (size_t i = 0; i < nb; i++) bytes[i] = (char)strtoul(p, &p, 10);
            fd_buf *b;
            int r = fd_begin(w, h, cap, &b);
            if (r != FD_OK) { printf("B%d\n", r); continue; }
            for (uint32_t i = 0; i < pre; i++) fd_clear(b, 0);
            int32_t px = 0, py = 0;
            r = fd_text(b, &f, bytes, nb, x, y, col, &px, &py);
            printf("%d %d %d |", r, r == FD_OK ? px : 0, r == FD_OK ? py : 0);
            size_t n;
            fd_words(b, words, sizeof words / sizeof *words, &n);
            for (size_t i = 0; i < n; i++) printf(" %u", words[i]);
            printf("\n");
        }
    }
    return 0;
}
