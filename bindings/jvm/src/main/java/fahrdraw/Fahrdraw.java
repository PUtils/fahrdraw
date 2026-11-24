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

import java.lang.foreign.Arena;
import java.lang.foreign.FunctionDescriptor;
import java.lang.foreign.Linker;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.SymbolLookup;
import java.lang.foreign.ValueLayout;
import java.lang.invoke.MethodHandle;
import java.nio.file.Path;

public final class Fahrdraw {
    public static final int ABI_VERSION = 2;
    public static final int REPLACE = 0, OVER = 1;
    public static final int NEAREST = 0, BILINEAR = 1;
    public static final int MAX_SIDE = 2048, SUB = 16, MAX_FIXED = 32768;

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
            case 13: return "image past the sources";
            default: return "error " + code;
        }
    }

    /** What check found in a buffer it accepts. */
    public record Info(int width, int height, int commands) {}

    /** A buffer's bins for the tiled kernel, and the longest tile's list, its one bound. */
    public record Bins(int[] words, int longest) {}

    private static final Object LOCK = new Object();
    private static final ValueLayout.OfInt U32 = ValueLayout.JAVA_INT;
    private static final ValueLayout.OfLong SIZE = ValueLayout.JAVA_LONG;
    private static final ValueLayout PTR = ValueLayout.ADDRESS;
    private static MethodHandle abi, init, begin, clear, rect, tri, blend, image, words, check, kernel, kernelTiled, bins, rgba;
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

    /** The raster kernel's words, for FahrGPU's loader. */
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

    /** The tiled kernel's words: buffer 2 the bins, the one bound the longest list. */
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
