// fahrdraw for the JVM: a thin binding over fahrdraw.h, the library's flat C ABI, through java.lang.foreign (Java 22 and later), so
// there is no native shim and no dependency. Every check is the library's (core/fd.pnk); this class only moves arguments and
// answers, and turns an answer other than FD_OK into an FdException. Java and Kotlin read it alike.
//
//     Fahrdraw.Buffer b = new Fahrdraw.Buffer(320, 200, 4096);
//     b.clear(Fahrdraw.rgba(20, 24, 40, 255));
//     b.blend(Fahrdraw.OVER);
//     b.tri(16 * 10, 16 * 180, 16 * 160, 16 * 20, 16 * 310, 16 * 180, Fahrdraw.rgba(63, 63, 209, 230));
//     int[] words = b.words();           // the command buffer, for FahrGPU (each int an unsigned 32-bit word)
//     int[] kernel = Fahrdraw.kernel();  // the raster kernel's words, for FahrGPU's loader
//
// The library is found at the system property fahrdraw.lib, then the environment variable FAHRDRAW_LIB, then on java.library.path.
// Run with --enable-native-access=ALL-UNNAMED (or the module's name). The library is not thread safe: every call here holds one lock,
// and the library is initialised on first use (init chooses its memory). A buffer lives in the library's memory for as long as the
// library does: there is nothing to free.
package fahrdraw;

import java.lang.foreign.AddressLayout;
import java.lang.foreign.Arena;
import java.lang.foreign.FunctionDescriptor;
import java.lang.foreign.Linker;
import java.lang.foreign.MemoryLayout;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.StructLayout;
import java.lang.foreign.SymbolLookup;
import java.lang.foreign.ValueLayout;
import java.lang.invoke.MethodHandle;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.Comparator;

public final class Fahrdraw {
    public static final int ABI_VERSION = 2;
    public static final int REPLACE = 0, OVER = 1;
    /** cover's rules. */
    public static final int UNION = 0, EVENODD = 1;
    public static final int NEAREST = 0, BILINEAR = 1;
    public static final int MAX_SIDE = 2048, SUB = 16, MAX_FIXED = 32768;
    public static final int SOLID = 0, LINEAR = 1, RADIAL = 2, CONIC = 3;
    /** A gradient's positions and a conic's angles run 0..TURN; STOP_BOUND is the kernels' second dispatch bound. */
    public static final int MAX_STOPS = 256, TURN = 65536, STOP_BOUND = MAX_STOPS - 1;

    private Fahrdraw() {}

    /** An answer other than FD_OK; code() is the FD_E_* number. */
    public static final class FdException extends RuntimeException {
        private final int code;
        public FdException(int code) { super(reason(code)); this.code = code; }
        public int code() { return code; }
    }

    public static String reason(int code) {
        switch (code) {
            case 1: return "header";
            case 2: return "size";
            case 3: return "command";
            case 4: return "colour not premultiplied";
            case 5: return "rectangle out of range";
            case 6: return "triangle out of range";
            case 7: return "blend mode";
            case 8: return "trailing words";
            case 9: return "no room in the buffer";
            case 10: return "library state";
            case 11: return "argument";
            case 12: return "image out of range";
            case 13: return "image, glyph, stops or angle table past the sources";
            case 14: return "glyph out of range";
            case 15: return "paint out of range";
            case 16: return "clip out of range";
            case 17: return "shape rule";
            default: return "error " + code;
        }
    }

    /** What check found in a buffer it accepts. */
    public record Info(int width, int height, int commands) {}

    /** A buffer's bins for the tiled kernel, and the longest tile's list, its first bound. */
    public record Bins(int[] words, int longest) {}

    /** Where text left the pen. */
    public record Pen(int x, int y) {}

    /** A glyph of a Font: its coverage rect gx, gy, gw, gh in the atlas (gw or gh 0 for one with no pixels), the rect's top-left
     *  corner bx right and by up from the pen on the baseline, and how far the pen moves after it. fahrdraw.h's fd_glyph_info. */
    public record Glyph(int codepoint, int gx, int gy, int gw, int gh, int bx, int by, int advance) {}

    /** A kerning pair of a Font: adjust is added to the pen between codepoints left and right. fahrdraw.h's fd_kern. */
    public record Kern(int left, int right, int adjust) {}

    /** A glyph table for Buffer.text: the atlas at word off of the sources buffer, stride words a row, how far a newline moves the
     *  baseline down, and the glyphs and kerning pairs (in any order: they are sorted here, as fd_text needs). tools/fahrdraw atlas
     *  makes one from a font file. */
    public static final class Font {
        public final int off, stride, lineHeight;
        private final Glyph[] glyphs;
        private final Kern[] kerns;

        public Font(int off, int stride, int lineHeight, Glyph[] glyphs, Kern[] kerns) {
            this.off = off; this.stride = stride; this.lineHeight = lineHeight;
            this.glyphs = glyphs.clone();
            this.kerns = kerns.clone();
            Arrays.sort(this.glyphs, (a, b) -> Integer.compareUnsigned(a.codepoint(), b.codepoint()));
            Arrays.sort(this.kerns, Comparator.<Kern>comparingLong(k -> Integer.toUnsignedLong(k.left()))
                                              .thenComparingLong(k -> Integer.toUnsignedLong(k.right())));
        }

        public Glyph[] glyphs() { return glyphs.clone(); }
        public Kern[] kerns() { return kerns.clone(); }

        // The table as fd_text reads it, in memory from a.
        MemorySegment table(Arena a) {
            MemorySegment g = a.allocate(GLYPH, Math.max(glyphs.length, 1));
            for (int i = 0; i < glyphs.length; i++) {
                Glyph x = glyphs[i];
                int[] v = {x.codepoint(), x.gx(), x.gy(), x.gw(), x.gh(), x.bx(), x.by(), x.advance()};
                MemorySegment.copy(v, 0, g, U32, i * GLYPH.byteSize(), 8);
            }
            MemorySegment k = a.allocate(KERN, Math.max(kerns.length, 1));
            for (int i = 0; i < kerns.length; i++) {
                int[] v = {kerns[i].left(), kerns[i].right(), kerns[i].adjust()};
                MemorySegment.copy(v, 0, k, U32, i * KERN.byteSize(), 3);
            }
            MemorySegment f = a.allocate(FONT);
            f.set(U32, FONT.byteOffset(MemoryLayout.PathElement.groupElement("off")), off);
            f.set(U32, FONT.byteOffset(MemoryLayout.PathElement.groupElement("stride")), stride);
            f.set(U32, FONT.byteOffset(MemoryLayout.PathElement.groupElement("line_height")), lineHeight);
            f.set(U32, FONT.byteOffset(MemoryLayout.PathElement.groupElement("nglyphs")), glyphs.length);
            f.set(PTR, FONT.byteOffset(MemoryLayout.PathElement.groupElement("glyphs")), g);
            f.set(U32, FONT.byteOffset(MemoryLayout.PathElement.groupElement("nkerns")), kerns.length);
            f.set(PTR, FONT.byteOffset(MemoryLayout.PathElement.groupElement("kerns")), k);
            return f;
        }
    }

    private static final Object LOCK = new Object();
    private static final ValueLayout.OfInt U32 = ValueLayout.JAVA_INT;
    private static final ValueLayout.OfLong SIZE = ValueLayout.JAVA_LONG;
    private static final AddressLayout PTR = ValueLayout.ADDRESS;
    private static final StructLayout GLYPH = MemoryLayout.structLayout(U32.withName("codepoint"), U32.withName("gx"),
        U32.withName("gy"), U32.withName("gw"), U32.withName("gh"), U32.withName("bx"), U32.withName("by"), U32.withName("advance"));
    private static final StructLayout KERN = MemoryLayout.structLayout(U32.withName("left"), U32.withName("right"),
        U32.withName("adjust"));
    private static final StructLayout FONT = MemoryLayout.structLayout(U32.withName("off"), U32.withName("stride"),
        U32.withName("line_height"), U32.withName("nglyphs"), PTR.withName("glyphs"), U32.withName("nkerns"),
        MemoryLayout.paddingLayout(PTR.byteSize() - 4), PTR.withName("kerns"));
    private static MethodHandle abi, init, begin, clear, rect, tri, blend, image, glyph, paint, clip, cover, shape, text, words, check,
        angleTable, kernel, kernelTiled, bins, rgba;
    private static boolean loaded, started;

    private static MethodHandle fn(SymbolLookup l, String name, FunctionDescriptor d) {
        return Linker.nativeLinker().downcallHandle(l.find(name).orElseThrow(() -> new UnsatisfiedLinkError(name)), d);
    }

    private static void load() {
        if (loaded) return;
        String p = System.getProperty("fahrdraw.lib", System.getenv("FAHRDRAW_LIB"));
        SymbolLookup l = p != null ? SymbolLookup.libraryLookup(Path.of(p), Arena.global())
                                   : SymbolLookup.libraryLookup(System.mapLibraryName("fahrdraw"), Arena.global());
        FunctionDescriptor i = FunctionDescriptor.of(U32);
        abi = fn(l, "fd_abi_version", i);
        init = fn(l, "fd_init", FunctionDescriptor.of(U32, ValueLayout.JAVA_LONG));
        begin = fn(l, "fd_begin", FunctionDescriptor.of(U32, U32, U32, U32, PTR));
        clear = fn(l, "fd_clear", FunctionDescriptor.of(U32, PTR, U32));
        rect = fn(l, "fd_rect", FunctionDescriptor.of(U32, PTR, U32, U32, U32, U32, U32));
        tri = fn(l, "fd_tri", FunctionDescriptor.of(U32, PTR, U32, U32, U32, U32, U32, U32, U32));
        blend = fn(l, "fd_blend", FunctionDescriptor.of(U32, PTR, U32));
        image = fn(l, "fd_image", FunctionDescriptor.of(U32, PTR, U32, U32, U32, U32, U32, U32, U32, U32, U32, U32, U32, U32, U32, U32));
        glyph = fn(l, "fd_glyph", FunctionDescriptor.of(U32, PTR, U32, U32, U32, U32, U32, U32, U32, U32, U32));
        paint = fn(l, "fd_paint", FunctionDescriptor.of(U32, PTR, U32, U32, U32, U32, U32, U32, U32, U32, U32));
        clip = fn(l, "fd_clip", FunctionDescriptor.of(U32, PTR, U32, U32, U32, U32));
        cover = fn(l, "fd_cover", FunctionDescriptor.of(U32, PTR, U32, U32, U32, U32, U32, U32, U32));
        shape = fn(l, "fd_shape", FunctionDescriptor.of(U32, PTR, U32));
        angleTable = fn(l, "fd_angle_table", FunctionDescriptor.of(PTR, U32, PTR));
        text = fn(l, "fd_text", FunctionDescriptor.of(U32, PTR, PTR, PTR, SIZE, U32, U32, U32, PTR, PTR));
        words = fn(l, "fd_words", FunctionDescriptor.of(U32, PTR, PTR, SIZE, PTR));
        check = fn(l, "fd_check", FunctionDescriptor.of(U32, PTR, SIZE, SIZE, PTR));
        kernel = fn(l, "fd_kernel", FunctionDescriptor.of(PTR, PTR));
        kernelTiled = fn(l, "fd_kernel_tiled", FunctionDescriptor.of(PTR, PTR));
        bins = fn(l, "fd_bins", FunctionDescriptor.of(U32, PTR, U32, PTR, SIZE, PTR, PTR));
        rgba = fn(l, "fd_rgba", FunctionDescriptor.of(U32, ValueLayout.JAVA_BYTE, ValueLayout.JAVA_BYTE, ValueLayout.JAVA_BYTE, ValueLayout.JAVA_BYTE));
        int a = (int) call(abi);
        if (a != ABI_VERSION) throw new UnsatisfiedLinkError("libfahrdraw speaks ABI " + a + ", this binding " + ABI_VERSION);
        loaded = true;
    }

    private static Object call(MethodHandle h, Object... args) {
        try {
            return h.invokeWithArguments(args);
        } catch (RuntimeException | Error e) {
            throw e;
        } catch (Throwable t) {
            throw new IllegalStateException(t);
        }
    }

    private static void ok(Object r) {
        int c = (int) r;
        if (c != 0) throw new FdException(c);
    }

    private static void ready() {
        load();
        if (!started) { ok(call(init, 64L << 20)); started = true; }
    }

    /** Initialises the library with heapBytes of memory for command buffers; optional, the first use does it with 64 MiB. */
    public static void init(long heapBytes) {
        synchronized (LOCK) {
            load();
            if (started) throw new FdException(10);
            ok(call(init, heapBytes));
            started = true;
        }
    }

    /** A premultiplied pixel from straight 8-bit channels (0 to 255 each), as an unsigned 32-bit word in an int. */
    public static int rgba(int r, int g, int b, int a) {
        synchronized (LOCK) {
            load();
            return (int) call(rgba, (byte) r, (byte) g, (byte) b, (byte) a);
        }
    }

    /** A command buffer for a width x height image, with room for capacity words. Arguments are unsigned 32-bit words in ints. */
    public static final class Buffer {
        private final MemorySegment b;

        public Buffer(int width, int height, int capacity) {
            synchronized (LOCK) {
                ready();
                try (Arena a = Arena.ofConfined()) {
                    MemorySegment out = a.allocate(PTR);
                    ok(call(begin, width, height, capacity, out));
                    b = out.get(ValueLayout.ADDRESS, 0);
                }
            }
        }

        public void clear(int colour) { synchronized (LOCK) { ok(call(clear, b, colour)); } }
        public void rect(int x0, int y0, int x1, int y1, int colour) { synchronized (LOCK) { ok(call(rect, b, x0, y0, x1, y1, colour)); } }
        public void tri(int x0, int y0, int x1, int y1, int x2, int y2, int colour) {
            synchronized (LOCK) { ok(call(tri, b, x0, y0, x1, y1, x2, y2, colour)); }
        }
        public void blend(int mode) { synchronized (LOCK) { ok(call(blend, b, mode)); } }
        /** The iw x ih image at word off of the sources buffer, its source rect drawn over the destination rect. */
        public void image(int off, int iw, int ih, int stride, int dx0, int dy0, int dx1, int dy1, int sx0, int sy0, int sx1, int sy1,
                          int filter, int opacity) {
            synchronized (LOCK) { ok(call(image, b, off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filter, opacity)); }
        }
        /** image with FD_NEAREST and full opacity. */
        public void image(int off, int iw, int ih, int stride, int dx0, int dy0, int dx1, int dy1, int sx0, int sy0, int sx1, int sy1) {
            image(off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, NEAREST, 255);
        }

        /** The gw x gh coverage rect at gx, gy of the atlas at word off, stride words a row, copied 1:1 to dx, dy in colour. */
        public void glyph(int off, int stride, int gx, int gy, int gw, int gh, int dx, int dy, int colour) {
            synchronized (LOCK) { ok(call(glyph, b, off, stride, gx, gy, gw, gh, dx, dy, colour)); }
        }

        /** The paint for the rectangles, triangles and glyphs after it, in place of their colours: SOLID (every other argument 0),
         *  or a LINEAR gradient from (a, b) to (c, d), a RADIAL one about (a, b) of radius c, or a CONIC one about (a, b) from the
         *  angle c, its angles from the table of tn + 1 words at toff of the sources buffer (angleTable). Its n stops are two words
         *  each at off: a position 0..TURN and a premultiplied colour. Points in 1/16 pixel. */
        public void paint(int kind, int off, int n, int a, int bb, int c, int d, int toff, int tn) {
            synchronized (LOCK) { ok(call(paint, b, kind, off, n, a, bb, c, d, toff, tn)); }
        }

        /** The solid paint: each rectangle, triangle and glyph after it in its own colour again. */
        public void solid() { paint(SOLID, 0, 0, 0, 0, 0, 0, 0, 0); }

        /** The clip for the commands after it, clear among them: only the pixels x0 <= x < x1, y0 <= y < y1 change. It replaces the clip
         *  before it, and at the start the clip is the whole image. An empty or inverted rectangle leaves nothing to draw on. */
        public void clip(int x0, int y0, int x1, int y1) { synchronized (LOCK) { ok(call(clip, b, x0, y0, x1, y1)); } }

        /** A triangle added to the shape, at 16 samples a pixel: its samples join the shape's (UNION) or are flipped in it
         *  (EVENODD, so the triangles (p0, p1, p2), (p0, p2, p3), ... of any polygon give its even-odd inside). */
        public void cover(int rule, int x0, int y0, int x1, int y1, int x2, int y2) {
            synchronized (LOCK) { ok(call(cover, b, rule, x0, y0, x1, y1, x2, y2)); }
        }

        /** The shape painted with smooth edges, each pixel by the share of its samples covered, in the colour or the paint; then
         *  emptied. */
        public void shape(int colour) { synchronized (LOCK) { ok(call(shape, b, colour)); } }

        /** UTF-8 bytes laid out in a font from the pen at (x, y), the left end of the first line's baseline, one glyph command a
         *  visible glyph; where the pen ends. Bytes that are not UTF-8 are read as U+FFFD. */
        public Pen text(Font font, byte[] utf8, int x, int y, int colour) {
            synchronized (LOCK) {
                try (Arena a = Arena.ofConfined()) {
                    MemorySegment f = font.table(a);
                    MemorySegment s = a.allocate(Math.max(utf8.length, 1));
                    MemorySegment.copy(utf8, 0, s, ValueLayout.JAVA_BYTE, 0, utf8.length);
                    MemorySegment px = a.allocate(U32), py = a.allocate(U32);
                    ok(call(text, b, f, s, (long) utf8.length, x, y, colour, px, py));
                    return new Pen(px.get(U32, 0), py.get(U32, 0));
                }
            }
        }

        /** A string laid out as its UTF-8. */
        public Pen text(Font font, String s, int x, int y, int colour) {
            return text(font, s.getBytes(StandardCharsets.UTF_8), x, y, colour);
        }

        /** The buffer's words. */
        public int[] words() {
            synchronized (LOCK) {
                try (Arena a = Arena.ofConfined()) {
                    MemorySegment n = a.allocate(SIZE);
                    ok(call(words, b, MemorySegment.NULL, 0L, n));
                    long count = n.get(SIZE, 0);
                    MemorySegment out = a.allocate(U32, Math.max(count, 1));
                    ok(call(words, b, out, count, n));
                    return out.asSlice(0, n.get(SIZE, 0) * 4).toArray(U32);
                }
            }
        }

        /** The bins for the tiled kernel, tiles tile x tile pixels. */
        public Bins bins(int tile) {
            synchronized (LOCK) {
                try (Arena a = Arena.ofConfined()) {
                    MemorySegment n = a.allocate(SIZE), longest = a.allocate(U32);
                    ok(call(bins, b, tile, MemorySegment.NULL, 0L, n, longest));
                    long count = n.get(SIZE, 0);
                    MemorySegment out = a.allocate(U32, Math.max(count, 1));
                    ok(call(bins, b, tile, out, count, n, longest));
                    return new Bins(out.asSlice(0, n.get(SIZE, 0) * 4).toArray(U32), longest.get(U32, 0));
                }
            }
        }
    }

    /** The shape of a command buffer the kernel may run with no sources buffer; throws FdException otherwise. */
    public static Info check(int[] w) { return check(w, 0); }

    /** The shape of a command buffer the kernel may run with a sources buffer of that many words; throws FdException otherwise. */
    public static Info check(int[] w, long sources) {
        synchronized (LOCK) {
            ready();
            try (Arena a = Arena.ofConfined()) {
                MemorySegment in = a.allocate(U32, Math.max(w.length, 1));
                MemorySegment.copy(w, 0, in, U32, 0, w.length);
                MemorySegment info = a.allocate(U32, 3);
                ok(call(check, in, (long) w.length, sources, info));
                return new Info(info.getAtIndex(U32, 0), info.getAtIndex(U32, 1), info.getAtIndex(U32, 2));
            }
        }
    }

    /** The standard angle table of steps 64 or 256 (steps + 1 words), to put in the sources buffer for a CONIC paint; null for
     *  other steps. */
    public static int[] angleTable(int steps) {
        synchronized (LOCK) {
            ready();
            try (Arena a = Arena.ofConfined()) {
                MemorySegment n = a.allocate(SIZE);
                MemorySegment p = (MemorySegment) call(angleTable, steps, n);
                if (p.equals(MemorySegment.NULL)) return null;
                return p.reinterpret(n.get(SIZE, 0) * 4).toArray(U32);
            }
        }
    }

    /** The raster kernel's words, for FahrGPU's loader: buffer 0 the commands, buffer 1 the image, buffer 2 the sources; two bounds,
     *  the command count and STOP_BOUND. */
    public static int[] kernel() {
        synchronized (LOCK) {
            ready();
            try (Arena a = Arena.ofConfined()) {
                MemorySegment n = a.allocate(SIZE);
                MemorySegment p = (MemorySegment) call(kernel, n);
                long count = n.get(SIZE, 0);
                return p.reinterpret(count * 4).toArray(U32);
            }
        }
    }

    /** The tiled kernel's words: buffer 2 the sources, buffer 3 the bins; two bounds, the longest list and STOP_BOUND. */
    public static int[] kernelTiled() {
        synchronized (LOCK) {
            ready();
            try (Arena a = Arena.ofConfined()) {
                MemorySegment n = a.allocate(SIZE);
                MemorySegment p = (MemorySegment) call(kernelTiled, n);
                return p.reinterpret(n.get(SIZE, 0) * 4).toArray(U32);
            }
        }
    }
}
