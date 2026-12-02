"""fahrdraw's raster kernel, as a FahrGPU statement, and its two outputs: the loader's words (gpuload.pnk's format) and the HOL term of
FahrGPU's `stmt` type, which the proofs are about.

One thread per pixel: thread t draws pixel (t mod W, t div W). It reads the pixel, runs every command in order in a loop bounded by
the dispatch's one bound (the command count), and stores the pixel once. Buffer 0 is the command buffer, buffer 1 the image.

Statements and expressions are tuples, as nanoFahr's interpreter tests write them: ('Set', r, e), ('Load', r, ('Buf', b), e),
('Bin', op, e1, e2), ...
"""

ADD, SUB, MUL, UDIV, UREM, AND, OR, XOR, SHL, SHR, SSHR, EQ, NE, ULT, SLT, ULE, SLE = 0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18
STOP_BOUND = 1      # the dispatch's second bound: MAX_STOPS - 1, the most stop pairs a gradient walks
MAX_STOPS = 256
BINOP = ['IAdd', 'ISub', 'IMul', 'UDiv', 'SDiv', 'URem', 'SRem', 'IAnd', 'IOr', 'IXor', 'IShl', 'UShr', 'SShr',
         'IEq', 'INe', 'ULt', 'SLt', 'ULe', 'SLe']

# A pixel's 16 sample points, in 1/16 pixel from its corner: every column and every row of the 16 x 16 grid holds one. Sample i is bit i of a shape.
SAMPLES = [(9, 9), (7, 5), (5, 10), (12, 7), (3, 6), (10, 13), (13, 11), (11, 3), (6, 14), (8, 1), (4, 2), (2, 12), (0, 8), (15, 4),
           (14, 15), (1, 0)]

CMDS, IMAGE, SRCS = ('Buf', 0), ('Buf', 1), ('Buf', 2)
SKIP = ('Skip',)


def c(v): return ('Const', v & 0xFFFFFFFF)
def b(op, x, y): return ('Bin', op, x, y)


class Regs:
    """Named registers, numbered in the order they are first named."""
    def __init__(self): self.n = {}
    def __getitem__(self, name):
        if name not in self.n: self.n[name] = len(self.n)
        return ('Reg', self.n[name])
    def num(self, name):
        self[name]
        return self.n[name]


def seq(*ss):
    ss = [s for s in ss if s != SKIP] or [SKIP]
    out = ss[-1]
    for s in reversed(ss[:-1]): out = ('Seq', s, out)
    return out


def iff(e, s1, s2=SKIP): return ('If', e, s1, s2)


def raster(named=False):
    """The kernel's body; with named, also its named parts (each a statement of the body, shared, not copied) and the registers."""
    R = Regs()
    # The registers the kernels had before images, first and in their order, so the proofs' register numbers stay put: raster's,
    # then the tiled kernel's further ones, then the image command's.
    for n in ('col inv q p mode pc x0 y0 x1 y1 px py y2 x2 a tmp cy cx op t w h i ts tw tile lo hi '
              'u sx0 ix0 fx sx1 ix1 v sy0 iy0 fy sy1 iy1 off stride t00 t10 t01 t11 c0 c1 c2 c3 filt opa').split(): R.num(n)
    parts = {}
    def set_(name, e): return ('Set', R.num(name), e)
    def load(name, buf, e): return ('Load', R.num(name), buf, e)
    def arg(name, k): return load(name, CMDS, b(ADD, R['pc'], c(k)))
    def chan(x, i): return b(AND, b(SHR, x, c(8 * i)), c(255))

    # Source-over of col onto p, premultiplied, each channel s + (d * (255 - sa) + 127) / 255.
    over = [set_('inv', b(SUB, c(255), b(SHR, R['col'], c(24)))), set_('q', c(0))]
    for i in range(4):
        over.append(set_('q', b(OR, R['q'], b(SHL, b(ADD, chan(R['col'], i),
                                                   b(UDIV, b(ADD, b(MUL, chan(R['p'], i), R['inv']), c(127)), c(255))), c(8 * i)))))
    over.append(set_('p', R['q']))
    paint = iff(b(EQ, R['mode'], c(0)), set_('p', R['col']), seq(*over))

    # ---- The paint: a gradient's colour at the pixel, for the rectangles, triangles and glyphs while one is set ----
    for n in ('pk goff gn ga gb gc gd gto gtn gt ex ey num den rr q bit cand d2 ax ay gu gj gf tj tj1 qa th k sa sb ca cb gw clp sh rule m e0 e1 e2 f0 f1 f2 g0 g1 g2 b0 b1 b2').split():
        R.num(n)
    def clamp(x):                              # each colour channel of register x above alpha read as alpha
        return seq(set_('c3', b(SHR, R[x], c(24))),
                   *[seq(set_('c%d' % i, chan(R[x], i)), iff(b(ULT, R['c3'], R['c%d' % i]), set_('c%d' % i, R['c3']))) for i in range(3)],
                   set_(x, b(OR, b(OR, R['c0'], b(SHL, R['c1'], c(8))), b(OR, b(SHL, R['c2'], c(16)), b(SHL, R['c3'], c(24))))))
    divstep = seq(set_('rr', b(SHL, R['rr'], c(1))), set_('q', b(SHL, R['q'], c(1))),
                  iff(b(ULE, R['den'], R['rr']), seq(set_('rr', b(SUB, R['rr'], R['den'])), set_('q', b(ADD, R['q'], c(1))))))
    sqstep = seq(set_('cand', b(ADD, R['q'], R['bit'])),
                 iff(b(ULE, b(MUL, R['cand'], R['cand']), R['d2']), set_('q', R['cand'])),
                 set_('bit', b(SHR, R['bit'], c(1))))
    linear = seq(set_('ex', b(SUB, R['gc'], R['ga'])), set_('ey', b(SUB, R['gd'], R['gb'])),
                 set_('num', b(ADD, b(MUL, b(SUB, R['cx'], R['ga']), R['ex']), b(MUL, b(SUB, R['cy'], R['gb']), R['ey']))),
                 set_('den', b(ADD, b(MUL, R['ex'], R['ex']), b(MUL, R['ey'], R['ey']))),
                 iff(b(SLE, R['num'], c(0)), set_('gt', c(0)),
                     iff(b(ULE, R['den'], R['num']), set_('gt', c(65536)),
                         seq(set_('rr', R['num']), set_('q', c(0)), *[divstep] * 16, set_('gt', R['q'])))))
    radial = seq(set_('ex', b(SUB, R['cx'], R['ga'])), set_('ey', b(SUB, R['cy'], R['gb'])),
                 set_('d2', b(ADD, b(MUL, R['ex'], R['ex']), b(MUL, R['ey'], R['ey']))),
                 set_('q', c(0)), set_('bit', c(1 << 15)), *[sqstep] * 16,
                 iff(b(ULE, R['gc'], R['q']), set_('gt', c(65536)), set_('gt', b(UDIV, b(SHL, R['q'], c(16)), R['gc']))))
    def absv(dst, src): return iff(b(SLE, c(0), R[src]), set_(dst, R[src]), set_(dst, b(SUB, c(0), R[src])))
    conic = seq(set_('ex', b(SUB, R['cx'], R['ga'])), set_('ey', b(SUB, R['cy'], R['gb'])), absv('ax', 'ex'), absv('ay', 'ey'),
                set_('gu', b(UDIV, b(SHL, R['ay'], c(16)),
                             b(ADD, b(ADD, R['ax'], R['ay']), b(EQ, b(ADD, R['ax'], R['ay']), c(0))))),
                set_('gj', b(SHR, b(MUL, R['gu'], R['gtn']), c(16))), set_('gf', b(AND, b(SHR, b(MUL, R['gu'], R['gtn']), c(8)), c(255))),
                load('tj', SRCS, b(ADD, R['gto'], R['gj'])), set_('tj', b(AND, R['tj'], c(0xFFFF))),
                iff(b(EQ, R['gj'], R['gtn']), set_('qa', R['tj']),
                    seq(load('tj1', SRCS, b(ADD, b(ADD, R['gto'], R['gj']), c(1))), set_('tj1', b(AND, R['tj1'], c(0xFFFF))),
                        set_('qa', b(ADD, R['tj'], b(SSHR, b(MUL, b(SUB, R['tj1'], R['tj']), R['gf']), c(8)))))),
                iff(b(SLE, c(0), R['ey']),
                    iff(b(SLE, c(0), R['ex']), set_('th', R['qa']), set_('th', b(SUB, c(32768), R['qa']))),
                    iff(b(SLT, R['ex'], c(0)), set_('th', b(ADD, c(32768), R['qa'])), set_('th', b(SUB, c(65536), R['qa'])))),
                set_('gt', b(AND, b(SUB, R['th'], R['gc']), c(0xFFFF))))
    def stop_at(dst, kk):                      # stop kk's position, read as at most 65536
        return seq(load(dst, SRCS, b(ADD, R['goff'], b(MUL, c(2), kk))), iff(b(ULT, c(65536), R[dst]), set_(dst, c(65536))))
    kk = R['k']
    lerp = set_('col', b(OR, b(OR, *[b(SHL, b(SHR, b(ADD, b(ADD, b(MUL, chan(R['ca'], i), b(SUB, c(256), R['gw'])),
                                                              b(MUL, chan(R['cb'], i), R['gw'])), c(128)), c(8)), c(8 * i))
                                     for i in range(2)]),
                            b(OR, *[b(SHL, b(SHR, b(ADD, b(ADD, b(MUL, chan(R['ca'], i), b(SUB, c(256), R['gw'])),
                                                          b(MUL, chan(R['cb'], i), R['gw'])), c(128)), c(8)), c(8 * i))
                                    for i in range(2, 4)])))
    clampcol, clampca, clampcb = clamp('col'), clamp('ca'), clamp('cb')
    stopa, stopb = stop_at('sa', kk), stop_at('sb', b(ADD, kk, c(1)))
    stopstep = iff(b(ULT, b(ADD, kk, c(1)), R['gn']), seq(
        stopa, stopb,
        iff(b(ULE, R['sb'], R['gt']), seq(load('cb', SRCS, b(ADD, R['goff'], b(ADD, b(MUL, c(2), kk), c(3)))), clampcb,
                                          set_('col', R['cb'])),
            iff(b(ULE, R['sa'], R['gt']), seq(
                set_('gw', b(UDIV, b(SHL, b(SUB, R['gt'], R['sa']), c(8)), b(SUB, R['sb'], R['sa']))),
                load('ca', SRCS, b(ADD, R['goff'], b(ADD, b(MUL, c(2), kk), c(1)))), clampca,
                load('cb', SRCS, b(ADD, R['goff'], b(ADD, b(MUL, c(2), kk), c(3)))), clampcb,
                lerp)))))
    stops = seq(load('col', SRCS, b(ADD, R['goff'], c(1))), clampcol, ('Loop', R.num('k'), STOP_BOUND, stopstep))
    grad = seq(iff(b(EQ, R['pk'], c(1)), linear, iff(b(EQ, R['pk'], c(2)), radial, conic)), stops)
    fill = iff(b(NE, R['pk'], c(0)), grad)
    paintcmd = seq(*[arg(n, i + 1) for i, n in enumerate(('pk goff gn ga gb gc gd gto gtn').split())],
                   set_('pc', b(ADD, R['pc'], c(10))))

    # A rectangle: x0 <= px < x1 and y0 <= py < y1, as 0/1 values anded together.
    rect = seq(arg('x0', 1), arg('y0', 2), arg('x1', 3), arg('y1', 4), arg('col', 5),
               iff(b(AND, b(AND, b(ULE, R['x0'], R['px']), b(ULT, R['px'], R['x1'])),
                        b(AND, b(ULE, R['y0'], R['py']), b(ULT, R['py'], R['y1']))), seq(fill, paint)),
               set_('pc', b(ADD, R['pc'], c(6))))

    # A triangle: wound so its area is positive, then inside each edge, a point on an edge inside only if the edge is top-left.
    def edge(ax, ay, bx, by):
        return b(SUB, b(MUL, b(SUB, R[bx], R[ax]), b(SUB, R['cy'], R[ay])), b(MUL, b(SUB, R[by], R[ay]), b(SUB, R['cx'], R[ax])))
    def bias(ax, ay, bx, by):
        dy, dx = b(SUB, R[by], R[ay]), b(SUB, R[bx], R[ax])
        top_left = b(OR, b(SLT, dy, c(0)), b(AND, b(EQ, dy, c(0)), b(SLT, c(0), dx)))
        return b(SUB, c(1), top_left)                      # 0 for a top-left edge, 1 otherwise: inside iff bias <= e
    def inside(ax, ay, bx, by):
        return b(SLE, bias(ax, ay, bx, by), edge(ax, ay, bx, by))
    area = b(SUB, b(MUL, b(SUB, R['x1'], R['x0']), b(SUB, R['y2'], R['y0'])), b(MUL, b(SUB, R['y1'], R['y0']), b(SUB, R['x2'], R['x0'])))
    tri = seq(arg('x0', 1), arg('y0', 2), arg('x1', 3), arg('y1', 4), arg('x2', 5), arg('y2', 6), arg('col', 7),
              set_('a', area),
              iff(b(NE, R['a'], c(0)), seq(
                  iff(b(SLT, R['a'], c(0)), seq(set_('tmp', R['x1']), set_('x1', R['x2']), set_('x2', R['tmp']),
                                                 set_('tmp', R['y1']), set_('y1', R['y2']), set_('y2', R['tmp']))),
                  iff(b(AND, b(AND, inside('x0', 'y0', 'x1', 'y1'), inside('x1', 'y1', 'x2', 'y2')), inside('x2', 'y2', 'x0', 'y0')),
                      seq(fill, paint)))),
              set_('pc', b(ADD, R['pc'], c(8))))

    # An image: inside its destination rect, the source sampled at the pixel's centre (nearest or bilinear, clamped to the source
    # rect), scaled by the opacity, each colour channel above alpha read as alpha, then painted as a rectangle's colour is.
    def coord(d0, d1, s0, s1, p):
        return b(ADD, b(MUL, c(256), R[s0]),
                 b(UDIV, b(MUL, b(MUL, c(256), b(ADD, b(MUL, c(2), b(SUB, R[p], R[d0])), c(1))), b(SUB, R[s1], R[s0])),
                   b(MUL, c(2), b(SUB, R[d1], R[d0]))))
    def taps(u, s0, s1, i0, i1, f):
        return seq(iff(b(ULT, R[u], b(ADD, b(MUL, c(256), R[s0]), c(128))), seq(set_(i0, R[s0]), set_(f, c(0))),
                       seq(set_(i0, b(UDIV, b(SUB, R[u], c(128)), c(256))), set_(f, b(UREM, b(SUB, R[u], c(128)), c(256))))),
                   iff(b(ULT, b(ADD, R[i0], c(1)), R[s1]), set_(i1, b(ADD, R[i0], c(1))), set_(i1, R[i0])))
    def at(x, y): return b(ADD, R['off'], b(ADD, b(MUL, R[y], R['stride']), R[x]))
    def mix(i):
        return b(UDIV, b(ADD, b(ADD, b(ADD, b(ADD, b(MUL, chan(R['t00'], i), b(MUL, b(SUB, c(256), R['fx']), b(SUB, c(256), R['fy']))),
                                                b(MUL, chan(R['t10'], i), b(MUL, R['fx'], b(SUB, c(256), R['fy'])))),
                                          b(MUL, chan(R['t01'], i), b(MUL, b(SUB, c(256), R['fx']), R['fy']))),
                                    b(MUL, chan(R['t11'], i), b(MUL, R['fx'], R['fy']))), c(32768)), c(65536))
    bilinear = seq(taps('u', 'sx0', 'sx1', 'ix0', 'ix1', 'fx'), taps('v', 'sy0', 'sy1', 'iy0', 'iy1', 'fy'),
                   load('t00', SRCS, at('ix0', 'iy0')), load('t10', SRCS, at('ix1', 'iy0')),
                   load('t01', SRCS, at('ix0', 'iy1')), load('t11', SRCS, at('ix1', 'iy1')),
                   *[set_('c%d' % i, mix(i)) for i in range(4)])
    nearest = seq(load('t00', SRCS, b(ADD, R['off'], b(ADD, b(MUL, b(UDIV, R['v'], c(256)), R['stride']), b(UDIV, R['u'], c(256))))),
                  *[set_('c%d' % i, chan(R['t00'], i)) for i in range(4)])
    shade = seq(*[set_('c%d' % i, b(UDIV, b(ADD, b(MUL, R['c%d' % i], R['opa']), c(127)), c(255))) for i in range(4)],
                *[iff(b(ULT, R['c3'], R['c%d' % i]), set_('c%d' % i, R['c3'])) for i in range(3)],
                set_('col', b(OR, b(OR, R['c0'], b(SHL, R['c1'], c(8))), b(OR, b(SHL, R['c2'], c(16)), b(SHL, R['c3'], c(24))))),
                paint)
    image = seq(arg('off', 1), arg('stride', 4), arg('x0', 5), arg('y0', 6), arg('x1', 7), arg('y1', 8),
                arg('sx0', 9), arg('sy0', 10), arg('sx1', 11), arg('sy1', 12), arg('filt', 13), arg('opa', 14),
                iff(b(AND, b(AND, b(ULE, R['x0'], R['px']), b(ULT, R['px'], R['x1'])),
                         b(AND, b(ULE, R['y0'], R['py']), b(ULT, R['py'], R['y1']))), seq(
                    set_('u', coord('x0', 'x1', 'sx0', 'sx1', 'px')), set_('v', coord('y0', 'y1', 'sy0', 'sy1', 'py')),
                    iff(b(EQ, R['filt'], c(1)), bilinear, nearest),
                    shade)),
                set_('pc', b(ADD, R['pc'], c(15))))

    # A glyph: inside its destination rect dx <= px < dx + gw, dy <= py < dy + gh, the atlas's coverage at (gx + px - dx,
    # gy + py - dy), byte u % 4 of word off + v * stride + u / 4; the colour's channels scaled by it, then painted.
    tint = seq(*[set_('c%d' % i, b(UDIV, b(ADD, b(MUL, chan(R['col'], i), R['fx']), c(127)), c(255))) for i in range(4)],
               set_('col', b(OR, b(OR, R['c0'], b(SHL, R['c1'], c(8))), b(OR, b(SHL, R['c2'], c(16)), b(SHL, R['c3'], c(24))))),
               paint)
    glyph = seq(arg('off', 1), arg('stride', 2), arg('sx0', 3), arg('sy0', 4), arg('sx1', 5), arg('sy1', 6),
                arg('x0', 7), arg('y0', 8), arg('col', 9),
                iff(b(AND, b(AND, b(ULE, R['x0'], R['px']), b(ULT, R['px'], b(ADD, R['x0'], R['sx1']))),
                         b(AND, b(ULE, R['y0'], R['py']), b(ULT, R['py'], b(ADD, R['y0'], R['sy1'])))), seq(
                    fill, set_('u', b(ADD, R['sx0'], b(SUB, R['px'], R['x0']))), set_('v', b(ADD, R['sy0'], b(SUB, R['py'], R['y0']))),
                    load('t00', SRCS, b(ADD, R['off'], b(ADD, b(MUL, R['v'], R['stride']), b(UDIV, R['u'], c(4))))),
                    set_('fx', chan(b(SHR, R['t00'], b(MUL, c(8), b(UREM, R['u'], c(4)))), 0)),
                    tint)),
                set_('pc', b(ADD, R['pc'], c(10))))

    clear = seq(arg('col', 1), set_('p', R['col']), set_('pc', b(ADD, R['pc'], c(2))))
    blend = seq(arg('mode', 1), set_('pc', b(ADD, R['pc'], c(2))))

    # The clip: clp is 1 while the pixel is in the clip rectangle, 0 outside it; a draw outside it only moves on to the next command.
    clip = seq(arg('x0', 1), arg('y0', 2), arg('x1', 3), arg('y1', 4),
               set_('clp', b(AND, b(AND, b(ULE, R['x0'], R['px']), b(ULT, R['px'], R['x1'])),
                                  b(AND, b(ULE, R['y0'], R['py']), b(ULT, R['py'], R['y1'])))),
               set_('pc', b(ADD, R['pc'], c(5))))
    def clipped(draw, size): return iff(b(NE, R['clp'], c(0)), draw, set_('pc', b(ADD, R['pc'], c(size))))

    # A shape: sh holds the pixel's 16 samples (SAMPLES) the shape covers, a bit each. A cover command adds a triangle's samples to it,
    # by or (rule 0) or xor (rule 1), wherever the clip is; a shape command paints the pixel in the share of the samples covered, and
    # empties the shape. The edge functions and biases are tri's, e0 e1 e2 at the pixel's corner; one step right changes edge k by
    # -gk, one down by fk.
    edges = (('x0', 'y0', 'x1', 'y1'), ('x1', 'y1', 'x2', 'y2'), ('x2', 'y2', 'x0', 'y0'))
    corner = seq(*[x for k, (ax, ay, bx, by) in enumerate(edges) for x in (
        set_('f%d' % k, b(SUB, R[bx], R[ax])), set_('g%d' % k, b(SUB, R[by], R[ay])), set_('b%d' % k, bias(ax, ay, bx, by)),
        set_('e%d' % k, b(SUB, b(MUL, R['f%d' % k], b(SUB, b(SUB, R['cy'], c(8)), R[ay])),
                          b(MUL, R['g%d' % k], b(SUB, b(SUB, R['cx'], c(8)), R[ax])))))])
    def at_sample(k, x, y): return b(SLE, R['b%d' % k], b(SUB, b(ADD, R['e%d' % k], b(MUL, R['f%d' % k], c(y))), b(MUL, R['g%d' % k], c(x))))
    def sample(i):
        x, y = SAMPLES[i]
        return set_('m', b(OR, R['m'], b(SHL, b(AND, b(AND, at_sample(0, x, y), at_sample(1, x, y)), at_sample(2, x, y)), c(i))))
    samples = seq(set_('m', c(0)), *[sample(i) for i in range(16)])
    def near(v0, v1, v2, at):                  # some vertex not before the pixel and some not past it, along one axis
        return b(AND, b(OR, b(OR, b(ULE, b(SUB, R[at], c(8)), R[v0]), b(ULE, b(SUB, R[at], c(8)), R[v1])), b(ULE, b(SUB, R[at], c(8)), R[v2])),
                      b(OR, b(OR, b(ULE, R[v0], b(ADD, R[at], c(7))), b(ULE, R[v1], b(ADD, R[at], c(7)))), b(ULE, R[v2], b(ADD, R[at], c(7)))))
    def most(k):                               # edge k's value at the corner of the pixel's samples where it is largest
        return b(ADD, b(ADD, R['e%d' % k], b(MUL, b(SLT, c(0), R['f%d' % k]), b(MUL, R['f%d' % k], c(15)))),
                      b(MUL, b(SLT, R['g%d' % k], c(0)), b(MUL, b(SUB, c(0), R['g%d' % k]), c(15))))
    def reach(k): return b(SLE, R['b%d' % k], most(k))
    add = iff(b(EQ, R['rule'], c(0)), set_('sh', b(OR, R['sh'], R['m'])), set_('sh', b(XOR, R['sh'], R['m'])))
    sampled = seq(samples, add)                # the samples, unless one edge has them all outside, or the bounding box does
    sampled = iff(b(AND, b(AND, reach(0), reach(1)), reach(2)), sampled)
    wound = seq(set_('a', area), iff(b(NE, R['a'], c(0)), seq(
                    iff(b(SLT, R['a'], c(0)), seq(set_('tmp', R['x1']), set_('x1', R['x2']), set_('x2', R['tmp']),
                                                   set_('tmp', R['y1']), set_('y1', R['y2']), set_('y2', R['tmp']))),
                    corner, sampled)))
    wound = iff(b(AND, near('x0', 'x1', 'x2', 'cx'), near('y0', 'y1', 'y2', 'cy')), wound)
    cover = seq(arg('rule', 1), arg('x0', 2), arg('y0', 3), arg('x1', 4), arg('y1', 5), arg('x2', 6), arg('y2', 7), wound,
                set_('pc', b(ADD, R['pc'], c(8))))
    count = b(AND, R['sh'], c(1))
    for i in range(1, 16): count = b(ADD, count, b(AND, b(SHR, R['sh'], c(i)), c(1)))
    shade16 = seq(set_('fx', count), *[set_('c%d' % i, b(UDIV, b(ADD, b(MUL, chan(R['col'], i), R['fx']), c(8)), c(16))) for i in range(4)],
                  set_('col', b(OR, b(OR, R['c0'], b(SHL, R['c1'], c(8))), b(OR, b(SHL, R['c2'], c(16)), b(SHL, R['c3'], c(24))))), paint)
    shape = seq(arg('col', 1), iff(b(AND, R['clp'], b(NE, R['sh'], c(0))), seq(fill, shade16)), set_('sh', c(0)),
                set_('pc', b(ADD, R['pc'], c(2))))

    step = seq(load('op', CMDS, R['pc']),
               iff(b(EQ, R['op'], c(1)), clipped(clear, 2),
                   iff(b(EQ, R['op'], c(2)), clipped(rect, 6),
                       iff(b(EQ, R['op'], c(3)), clipped(tri, 8),
                           iff(b(EQ, R['op'], c(4)), blend,
                               iff(b(EQ, R['op'], c(5)), clipped(image, 15),
                                   iff(b(EQ, R['op'], c(6)), clipped(glyph, 10),
                                       iff(b(EQ, R['op'], c(7)), paintcmd,
                                           iff(b(EQ, R['op'], c(8)), clip,
                                               iff(b(EQ, R['op'], c(9)), cover,
                                                   iff(b(EQ, R['op'], c(10)), shape)))))))))))

    parts.update(clampcol=clampcol, clampca=clampca, clampcb=clampcb, lerp=lerp, stopa=stopa, stopb=stopb)
    parts.update(divstep=divstep, sqstep=sqstep, linear=linear, radial=radial, conic=conic, stopstep=stopstep, stops=stops,
                 grad=grad, fill=fill, paintcmd=paintcmd)
    parts.update(over=seq(*over), paint=paint, rect=rect, tri=tri, clear=clear, blend=blend, bilinear=bilinear, nearest=nearest,
                 shade=shade, image=image, tint=tint, glyph=glyph, clip=clip, corner=corner, samples=samples, add=add, sampled=sampled, wound=wound, cover=cover, shade16=shade16,
                 shape=shape, step=step)
    body = seq(set_('t', ('GlobalId',)),
               load('w', CMDS, c(3)), load('h', CMDS, c(4)),
               iff(b(ULT, R['t'], b(MUL, R['w'], R['h'])), seq(
                   set_('px', b(UREM, R['t'], R['w'])), set_('py', b(UDIV, R['t'], R['w'])),
                   set_('cx', b(ADD, b(MUL, R['px'], c(16)), c(8))), set_('cy', b(ADD, b(MUL, R['py'], c(16)), c(8))),
                   load('p', IMAGE, R['t']),
                   set_('mode', c(0)), set_('pk', c(0)), set_('clp', c(1)), set_('sh', c(0)), set_('pc', c(5)),
                   ('Loop', R.num('i'), 0, step),
                   ('Store', IMAGE, R['t'], R['p']))))
    if named: return body, parts, dict(R.n)
    return body


BINS = ('Buf', 3)


def tiled(named=False):
    """The tiled kernel: one thread per pixel, as raster, but it runs only the commands its tile's list names (fdtools.bins), in a
    loop bounded by the dispatch's first bound, the longest list (its second is STOP_BOUND's, as raster's). Buffer 0 the commands, 1 the image, 2 the sources, 3 the bins. Its step is raster's,
    the same statement, so what is proved of one command holds of both."""
    _, parts, regs = raster(named=True)
    R = Regs()
    R.n = dict(regs)
    def set_(name, e): return ('Set', R.num(name), e)
    def load(name, buf, e): return ('Load', R.num(name), buf, e)
    body = seq(set_('t', ('GlobalId',)),
               load('w', CMDS, c(3)), load('h', CMDS, c(4)),
               iff(b(ULT, R['t'], b(MUL, R['w'], R['h'])), seq(
                   set_('px', b(UREM, R['t'], R['w'])), set_('py', b(UDIV, R['t'], R['w'])),
                   set_('cx', b(ADD, b(MUL, R['px'], c(16)), c(8))), set_('cy', b(ADD, b(MUL, R['py'], c(16)), c(8))),
                   load('p', IMAGE, R['t']),
                   set_('mode', c(0)), set_('pk', c(0)), set_('clp', c(1)), set_('sh', c(0)),
                   load('ts', BINS, c(0)), load('tw', BINS, c(1)),
                   set_('tile', b(ADD, b(MUL, b(UDIV, R['py'], R['ts']), R['tw']), b(UDIV, R['px'], R['ts']))),
                   load('lo', BINS, b(ADD, R['tile'], c(4))), load('hi', BINS, b(ADD, R['tile'], c(5))),
                   ('Loop', R.num('i'), 0,
                    iff(b(ULT, b(ADD, R['lo'], R['i']), R['hi']),
                        seq(load('pc', BINS, b(ADD, R['lo'], R['i'])), parts['step']))),
                   ('Store', IMAGE, R['t'], R['p']))))
    if named: return body, parts, dict(R.n)
    return body


# ---- The loader's words ----

ETAG = {'Const': 0, 'Reg': 1, 'GlobalId': 2, 'LocalId': 3, 'GroupId': 4, 'GroupSize': 5, 'NumGroups': 6, 'Un': 7, 'Bin': 8}
spc = lambda sp: 0 if sp[0] == 'Shared' else sp[1] + 1


def enc_e(e):
    t = e[0]
    if t in ('Const', 'Reg'): return [ETAG[t], e[1]]
    if t == 'Un': return [7, e[1]] + enc_e(e[2])
    if t == 'Bin': return [8, e[1]] + enc_e(e[2]) + enc_e(e[3])
    return [ETAG[t]]


def enc_s(s):
    k = s[0]
    if k == 'Skip': return [0]
    if k == 'Barrier': return [5]
    if k == 'Set': return [1, s[1]] + enc_e(s[2])
    if k == 'Load': return [2, s[1], spc(s[2])] + enc_e(s[3])
    if k == 'Store': return [3, spc(s[1])] + enc_e(s[2]) + enc_e(s[3])
    if k == 'Atomic': return [4, s[1], spc(s[2])] + enc_e(s[3]) + enc_e(s[4])
    if k == 'Seq': return [6] + enc_s(s[1]) + enc_s(s[2])
    if k == 'If': return [7] + enc_e(s[1]) + enc_s(s[2]) + enc_s(s[3])
    if k == 'Loop': return [8, s[1], s[2]] + enc_s(s[3])
    raise ValueError(k)


def words(body, shared=0):
    """The kernel's words: the workgroup memory's size, then the body."""
    return [shared] + enc_s(body)


# ---- The HOL term ----

def hol_e(e):
    t = e[0]
    if t == 'Const': return '(Const %dw)' % e[1]
    if t == 'Reg': return '(Reg %d)' % e[1]
    if t == 'Bin': return '(Bin %s %s %s)' % (BINOP[e[1]], hol_e(e[2]), hol_e(e[3]))
    return t


def hol_sp(sp): return 'Shared' if sp[0] == 'Shared' else '(Buf %d)' % sp[1]


def hol_s(s, ind=0, names=()):
    for n, t in names:
        if s is t: return n
    k, pad = s[0], '\n' + '  ' * (ind + 1)
    if k in ('Skip', 'Barrier'): return k
    if k == 'Set': return '(Set %d %s)' % (s[1], hol_e(s[2]))
    if k == 'Load': return '(Load %d %s %s)' % (s[1], hol_sp(s[2]), hol_e(s[3]))
    if k == 'Store': return '(Store %s %s %s)' % (hol_sp(s[1]), hol_e(s[2]), hol_e(s[3]))
    if k == 'Seq': return '(Seq %s%s%s)' % (hol_s(s[1], ind + 1, names), pad, hol_s(s[2], ind + 1, names))
    if k == 'If': return '(If %s%s%s%s%s)' % (hol_e(s[1]), pad, hol_s(s[2], ind + 1, names), pad, hol_s(s[3], ind + 1, names))
    if k == 'Loop': return '(Loop %d %d%s%s)' % (s[1], s[2], pad, hol_s(s[3], ind + 1, names))
    raise ValueError(k)


ORDER = ['over', 'paint', 'divstep', 'sqstep', 'linear', 'radial', 'conic', 'clampcol', 'clampca', 'clampcb', 'lerp', 'stopa', 'stopb', 'stopstep', 'stops', 'grad', 'fill', 'paintcmd', 'clear', 'blend',
         'rect', 'tri', 'bilinear', 'nearest', 'shade', 'image', 'tint', 'glyph', 'clip', 'corner', 'samples', 'add', 'sampled', 'wound', 'cover', 'shade16', 'shape', 'step']


def hol_theory():
    """The kernel as a HOL theory: each named part a definition, the bigger ones naming the smaller, and the registers listed."""
    body, parts, regs = raster(named=True)
    out = ["(* fahrdraw's raster kernel, as statements of FahrGPU's definition: one thread per pixel, running every command of the command",
           "   buffer (buffer 0) over its pixel of the image (buffer 1), reading images from the sources (buffer 2). Generated by `tools/fahrdraw kernel --hol` from tools/fdtools/kernel.py,",
           "   the one source of the kernel, which also writes its loader words to kernel/raster.fgk. Its parts are named so that each is proved",
           "   on its own. The registers: " + ', '.join('%s %d' % (n, r) for n, r in sorted(regs.items(), key=lambda x: x[1])) + '. *)',
           'Theory fdKernel', 'Ancestors', '  gpuMachine', '']
    named = []
    for n in ORDER:
        t = parts[n]
        term = hol_s(t, 1, named)
        out += ['Definition rk_%s_def:' % n, '  rk_%s =' % n, '  ' + term, 'End', '']
        named.append(('rk_' + n, t))
    out += ['Definition raster_def:', '  raster =', '  ' + hol_s(body, 1, named), 'End', '',
            'Definition raster_kernel_def:', '  raster_kernel = <| body := raster ; shared := 0 |>', 'End', '']
    tbody, tparts, tregs = tiled(named=True)
    tnamed = [('rk_' + n, tparts[n]) for n in ORDER]
    new = sorted(((n, r) for n, r in tregs.items() if n in ('ts', 'tw', 'tile', 'lo', 'hi')), key=lambda x: x[1])
    out += ['(* The tiled kernel: raster\'s step over only the commands its tile\'s list names (buffer 3, the bins). Its further registers: ' +
            ', '.join('%s %d' % (n, r) for n, r in new) + '. *)',
            'Definition tiled_def:', '  tiled =', '  ' + hol_s(tbody, 1, tnamed), 'End', '',
            'Definition tiled_kernel_def:', '  tiled_kernel = <| body := tiled ; shared := 0 |>', 'End', '']
    return '\n'.join(out)
