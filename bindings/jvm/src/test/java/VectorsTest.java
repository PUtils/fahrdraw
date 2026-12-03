// The binding against the library, on the shared vectors (tests/make_vectors.py, written to build/vectors.txt by `make`): every
// answer and every word the reference's. Usage: java ... VectorsTest VECTORS
import fahrdraw.Fahrdraw;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

public class VectorsTest {
    static long[][] fields(String line) {
        String[] fs = line.split("\\|");
        long[][] out = new long[fs.length][];
        for (int i = 0; i < fs.length; i++) {
            String t = fs[i].trim();
            out[i] = t.isEmpty() || i == 0 ? new long[0] : Arrays.stream(t.split("\\s+")).mapToLong(Long::parseLong).toArray();
        }
        return out;
    }

    static int[] counted(long[] f) {
        int[] r = new int[(int) f[0]];
        for (int i = 0; i < r.length; i++) r[i] = (int) f[1 + i];
        return r;
    }

    static long[] unsigned(List<Long> xs) { return xs.stream().mapToLong(Long::longValue).toArray(); }

    interface Act { void run(); }

    static long code(Act a) {
        try { a.run(); return 0; } catch (Fahrdraw.FdException e) { return e.code(); }
    }

    public static void main(String[] args) throws Exception {
        int tests = 0, bad = 0;
        for (String line : Files.readAllLines(Path.of(args[0]))) {
            if (line.isEmpty()) continue;
            long[][] f = fields(line);
            boolean good;
            char kind = line.charAt(0);
            if (kind == 'K') {
                good = Arrays.equals(Fahrdraw.kernel(), counted(f[1]));
            } else if (kind == 'T') {
                good = Arrays.equals(Fahrdraw.kernelTiled(), counted(f[1]));
            } else if (kind == 'A') {
                int[] t = Fahrdraw.angleTable((int) f[1][0]);
                good = Arrays.equals(t == null ? new int[0] : t, counted(f[2]));
            } else if (kind == 'B') {
                int m = (int) f[1][3];
                Fahrdraw.Buffer b = new Fahrdraw.Buffer((int) f[1][0], (int) f[1][1], (int) f[1][2]);
                for (int c = 0; c < m; c++) {
                    long[] x = f[2 + c];
                    int[] u = new int[15];
                    for (int k = 0; k < 15; k++) u[k] = (int) x[k];
                    switch (u[0]) {
                        case 1 -> b.clear(u[1]);
                        case 2 -> b.rect(u[1], u[2], u[3], u[4], u[5]);
                        case 3 -> b.tri(u[1], u[2], u[3], u[4], u[5], u[6], u[7]);
                        case 5 -> b.image(u[1], u[2], u[3], u[4], u[5], u[6], u[7], u[8], u[9], u[10], u[11], u[12], u[13], u[14]);
                        case 6 -> b.glyph(u[1], u[2], u[3], u[4], u[5], u[6], u[7], u[8], u[9]);
                        case 7 -> b.paint(u[1], u[2], u[3], u[4], u[5], u[6], u[7], u[8], u[9]);
                        case 8 -> b.clip(u[1], u[2], u[3], u[4]);
                        case 9 -> b.cover(u[1], u[2], u[3], u[4], u[5], u[6], u[7]);
                        case 10 -> b.shape(u[1]);
                        default -> b.blend(u[1]);
                    }
                }
                int[] want = counted(f[4 + m]);
                Fahrdraw.Bins[] got = {null};
                long r = code(() -> got[0] = b.bins((int) f[2 + m][0]));
                good = r == f[3 + m][0] && (r != 0 || (Arrays.equals(got[0].words(), want) && got[0].longest() == want[3]));
            } else if (kind == 'X') {
                // Signed numbers are written as their 32-bit two's complement: (int) of the long is the number.
                long[] s = f[2], g = f[3], k = f[4];
                Fahrdraw.Glyph[] gl = new Fahrdraw.Glyph[(int) g[0]];
                for (int i = 0; i < gl.length; i++) {
                    int e = 1 + 8 * i;
                    gl[i] = new Fahrdraw.Glyph((int) g[e], (int) g[e + 1], (int) g[e + 2], (int) g[e + 3], (int) g[e + 4], (int) g[e + 5],
                                               (int) g[e + 6], (int) g[e + 7]);
                }
                Fahrdraw.Kern[] kl = new Fahrdraw.Kern[(int) k[0]];
                for (int i = 0; i < kl.length; i++) kl[i] = new Fahrdraw.Kern((int) k[1 + 3 * i], (int) k[2 + 3 * i], (int) k[3 + 3 * i]);
                Fahrdraw.Font font = new Fahrdraw.Font((int) s[0], (int) s[1], (int) s[2], gl, kl);
                int[] bs = counted(f[5]);
                byte[] bytes = new byte[bs.length];
                for (int i = 0; i < bs.length; i++) bytes[i] = (byte) bs[i];
                Fahrdraw.Buffer b = new Fahrdraw.Buffer((int) f[1][0], (int) f[1][1], (int) f[1][2]);
                for (int i = 0; i < f[1][3]; i++) b.clear(0);
                Fahrdraw.Pen[] p = {new Fahrdraw.Pen(0, 0)};
                long r = code(() -> p[0] = b.text(font, bytes, (int) s[3], (int) s[4], (int) s[5]));
                good = r == f[6][0] && p[0].x() == (int) f[6][1] && p[0].y() == (int) f[6][2] && Arrays.equals(b.words(), counted(f[7]));
            } else if (kind == 'C') {
                List<Long> have = new ArrayList<>();
                try {
                    Fahrdraw.Info i = Fahrdraw.check(counted(f[2]), f[1][0]);
                    have.addAll(List.of(0L, (long) i.width(), (long) i.height(), (long) i.commands()));
                } catch (Fahrdraw.FdException e) { have.add((long) e.code()); }
                good = Arrays.equals(unsigned(have), f[3]);
            } else {
                int w = (int) f[1][0], h = (int) f[1][1], cap = (int) f[1][2], m = (int) f[1][3];
                List<Long> have = new ArrayList<>();
                int[] words = new int[0];
                Fahrdraw.Buffer[] b = {null};
                have.add(code(() -> b[0] = new Fahrdraw.Buffer(w, h, cap)));
                if (b[0] != null) {
                    for (int c = 0; c < m; c++) {
                        long[] a = f[2 + c];
                        int[] u = new int[15];
                        for (int k = 0; k < 15; k++) u[k] = (int) a[k];
                        have.add(code(() -> {
                            switch (u[0]) {
                                case 1 -> b[0].clear(u[1]);
                                case 2 -> b[0].rect(u[1], u[2], u[3], u[4], u[5]);
                                case 3 -> b[0].tri(u[1], u[2], u[3], u[4], u[5], u[6], u[7]);
                                case 5 -> b[0].image(u[1], u[2], u[3], u[4], u[5], u[6], u[7], u[8], u[9], u[10], u[11], u[12], u[13], u[14]);
                                case 6 -> b[0].glyph(u[1], u[2], u[3], u[4], u[5], u[6], u[7], u[8], u[9]);
                                case 7 -> b[0].paint(u[1], u[2], u[3], u[4], u[5], u[6], u[7], u[8], u[9]);
                                case 8 -> b[0].clip(u[1], u[2], u[3], u[4]);
                                case 9 -> b[0].cover(u[1], u[2], u[3], u[4], u[5], u[6], u[7]);
                                case 10 -> b[0].shape(u[1]);
                                default -> b[0].blend(u[1]);
                            }
                        }));
                    }
                    words = b[0].words();
                }
                good = Arrays.equals(unsigned(have), f[2 + m]) && Arrays.equals(words, counted(f[3 + m]));
            }
            tests++;
            if (!good && ++bad <= 5) System.err.println("WRONG: " + line.substring(0, Math.min(160, line.length())));
        }
        try { new Fahrdraw.Buffer(0, 1, 100); bad++; } catch (Fahrdraw.FdException e) { if (e.code() != 2 || !e.getMessage().equals("size")) bad++; }
        try { Fahrdraw.init(1 << 20); bad++; } catch (Fahrdraw.FdException e) { if (e.code() != 10) bad++; }
        System.out.println(tests + " vectors through the JVM binding, " + bad + " wrong");
        System.exit(bad == 0 ? 0 : 1);
    }
}
