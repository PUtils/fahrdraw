'use strict';
// fahrdraw for Node: a thin binding over fahrdraw.h, the library's flat C ABI, through koffi (as Dragoman's is: the ABI is a few
// integers and an opaque pointer, so a compiled addon would buy nothing). Every check is the library's (core/fd.pnk); this module
// only moves arguments and answers, and turns an answer other than FD_OK into an FdError.
//
//   const fd = require('fahrdraw');
//   const b = new fd.Buffer(320, 200);
//   b.clear(fd.rgba(20, 24, 40));
//   b.blend(fd.OVER);
//   b.tri(16 * 10, 16 * 180, 16 * 160, 16 * 20, 16 * 310, 16 * 180, fd.rgba(63, 63, 209, 230));
//   const words = b.words();     // the command buffer, for FahrGPU: a Uint32Array
//   const kernel = fd.kernel();  // the raster kernel's words, for FahrGPU's loader
//
// The library is initialised on first use (call init first to choose its memory). Node runs this module on one thread, which is
// what the library needs. A buffer lives in the library's memory for as long as the library does: there is nothing to free.
const koffi = require('koffi');
const path = require('node:path');

const ABI_VERSION = 2;
const REPLACE = 0, OVER = 1;
const UNION = 0, EVENODD = 1; // cover's rules
const NEAREST = 0, BILINEAR = 1;
const MAX_SIDE = 2048, SUB = 16, MAX_FIXED = 32768;
const SOLID = 0, LINEAR = 1, RADIAL = 2, CONIC = 3;
const MAX_STOPS = 256, TURN = 65536, STOP_BOUND = MAX_STOPS - 1;
const REASONS = {1: 'header', 2: 'size', 3: 'command', 4: 'colour not premultiplied', 5: 'rectangle out of range',
  6: 'triangle out of range', 7: 'blend mode', 8: 'trailing words', 9: 'no room in the buffer', 10: 'library state', 11: 'argument',
  12: 'image out of range', 13: 'image, glyph, stops or angle table past the sources', 14: 'glyph out of range',
  15: 'paint out of range', 16: 'clip out of range', 17: 'shape rule'};

class FdError extends Error {
  constructor(code) {
    super(REASONS[code] || 'error ' + code);
    this.name = 'FdError';
    this.code = code;
  }
}

function libraryNames() {
  if (process.platform === 'darwin') return ['libfahrdraw.dylib'];
  if (process.platform === 'win32') return ['fahrdraw.dll'];
  return ['libfahrdraw.so'];
}

let lib = null;
let started = false;

/** Loads the native library: FAHRDRAW_LIB, then native/ beside this file, then ../../build, then the system's paths. */
function load() {
  if (lib) return lib;
  const tried = [];
  const candidates = [process.env.FAHRDRAW_LIB].filter(Boolean);
  for (const n of libraryNames()) {
    candidates.push(path.join(__dirname, 'native', n), path.join(__dirname, '..', '..', 'build', n), n);
  }
  let native = null;
  for (const c of candidates) {
    tried.push(c);
    try { native = koffi.load(c); break; } catch { /* the next */ }
  }
  if (!native) throw new Error('libfahrdraw not found; looked for ' + tried.join(', ') + '. Set FAHRDRAW_LIB.');
  koffi.opaque('fd_buf');
  const info = koffi.struct('fd_info', {width: 'uint32_t', height: 'uint32_t', commands: 'uint32_t'});
  koffi.struct('fd_glyph_info', {codepoint: 'uint32_t', gx: 'uint32_t', gy: 'uint32_t', gw: 'uint32_t', gh: 'uint32_t',
    bx: 'int32_t', by: 'int32_t', advance: 'int32_t'});
  koffi.struct('fd_kern', {left: 'uint32_t', right: 'uint32_t', adjust: 'int32_t'});
  koffi.struct('fd_font', {off: 'uint32_t', stride: 'uint32_t', line_height: 'int32_t', nglyphs: 'uint32_t',
    glyphs: 'const fd_glyph_info *', nkerns: 'uint32_t', kerns: 'const fd_kern *'});
  lib = {
    abi: native.func('int fd_abi_version()'),
    init: native.func('int fd_init(uint64_t)'),
    begin: native.func('int fd_begin(uint32_t, uint32_t, uint32_t, _Out_ fd_buf **)'),
    clear: native.func('int fd_clear(fd_buf *, uint32_t)'),
    rect: native.func('int fd_rect(fd_buf *, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t)'),
    tri: native.func('int fd_tri(fd_buf *, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t)'),
    blend: native.func('int fd_blend(fd_buf *, uint32_t)'),
    image: native.func('int fd_image(fd_buf *, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, ' +
      'uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t)'),
    glyph: native.func('int fd_glyph(fd_buf *, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, ' +
      'uint32_t)'),
    paint: native.func('int fd_paint(fd_buf *, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, ' +
      'uint32_t)'),
    clip: native.func('int fd_clip(fd_buf *, uint32_t, uint32_t, uint32_t, uint32_t)'),
    cover: native.func('int fd_cover(fd_buf *, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t)'),
    shape: native.func('int fd_shape(fd_buf *, uint32_t)'),
    angleTable: native.func('const uint32_t *fd_angle_table(uint32_t, _Out_ size_t *)'),
    text: native.func('int fd_text(fd_buf *, const fd_font *, const uint8_t *, size_t, int32_t, int32_t, uint32_t, _Out_ int32_t *, ' +
      '_Out_ int32_t *)'),
    words: native.func('int fd_words(const fd_buf *, _Out_ uint32_t *, size_t, _Out_ size_t *)'),
    check: native.func('int fd_check(const uint32_t *, size_t, size_t, _Out_ fd_info *)'),
    kernel: native.func('const uint32_t *fd_kernel(_Out_ size_t *)'),
    kernelTiled: native.func('const uint32_t *fd_kernel_tiled(_Out_ size_t *)'),
    bins: native.func('int fd_bins(const fd_buf *, uint32_t, _Out_ uint32_t *, size_t, _Out_ size_t *, _Out_ uint32_t *)'),
    rgba: native.func('uint32_t fd_rgba(uint8_t, uint8_t, uint8_t, uint8_t)'),
    info,
  };
  if (lib.abi() !== ABI_VERSION) {
    const a = lib.abi();
    lib = null;
    throw new Error('libfahrdraw speaks ABI ' + a + ', this binding ' + ABI_VERSION);
  }
  return lib;
}

function ok(r) {
  if (r !== 0) throw new FdError(r);
}

/** Initialises the library with heapBytes of memory for command buffers; optional, the first use does it with 64 MiB. */
function init(heapBytes = 64 * 1024 * 1024) {
  const l = load();
  if (started) throw new FdError(10);
  ok(l.init(heapBytes));
  started = true;
}

function ready() {
  if (!started) init();
  return lib;
}

/** A premultiplied pixel from straight 8-bit channels. */
function rgba(r, g, b, a = 255) {
  return load().rgba(r, g, b, a);
}

const u32 = (x) => x >>> 0;
const i32 = (x) => x | 0;

/**
 * A glyph table for Buffer.text: the atlas at word off of the sources buffer, stride words a row; how far a newline moves the
 * baseline down; glyphs, objects {codepoint, gx, gy, gw, gh, bx, by, advance}; kerns, objects {left, right, adjust}. In any order:
 * they are sorted here, as fd_text needs. tools/fahrdraw atlas makes one from a font file.
 */
class Font {
  constructor(off, stride, lineHeight, glyphs, kerns = []) {
    this.off = u32(off);
    this.stride = u32(stride);
    this.lineHeight = i32(lineHeight);
    this.glyphs = glyphs.map((g) => ({codepoint: u32(g.codepoint), gx: u32(g.gx), gy: u32(g.gy), gw: u32(g.gw), gh: u32(g.gh),
      bx: i32(g.bx), by: i32(g.by), advance: i32(g.advance)})).sort((a, b) => a.codepoint - b.codepoint);
    this.kerns = kerns.map((k) => ({left: u32(k.left), right: u32(k.right), adjust: i32(k.adjust)}))
      .sort((a, b) => a.left - b.left || a.right - b.right);
  }
}

/** A command buffer for a width x height image, with room for capacity words. */
class Buffer {
  constructor(width, height, capacity = 4096) {
    const out = [null];
    ok(ready().begin(u32(width), u32(height), u32(capacity), out));
    this._b = out[0];
  }
  clear(colour) { ok(lib.clear(this._b, u32(colour))); }
  rect(x0, y0, x1, y1, colour) { ok(lib.rect(this._b, u32(x0), u32(y0), u32(x1), u32(y1), u32(colour))); }
  tri(x0, y0, x1, y1, x2, y2, colour) {
    ok(lib.tri(this._b, u32(x0), u32(y0), u32(x1), u32(y1), u32(x2), u32(y2), u32(colour)));
  }
  blend(mode) { ok(lib.blend(this._b, u32(mode))); }
  /** The iw x ih image at word off of the sources buffer, its source rect drawn over the destination rect. */
  image(off, iw, ih, stride, dx0, dy0, dx1, dy1, sx0, sy0, sx1, sy1, filter = NEAREST, opacity = 255) {
    ok(lib.image(this._b, u32(off), u32(iw), u32(ih), u32(stride), u32(dx0), u32(dy0), u32(dx1), u32(dy1), u32(sx0), u32(sy0),
      u32(sx1), u32(sy1), u32(filter), u32(opacity)));
  }
  /** The gw x gh coverage rect at gx, gy of the atlas at word off, stride words a row, copied 1:1 to dx, dy in colour. */
  glyph(off, stride, gx, gy, gw, gh, dx, dy, colour) {
    ok(lib.glyph(this._b, u32(off), u32(stride), u32(gx), u32(gy), u32(gw), u32(gh), u32(dx), u32(dy), u32(colour)));
  }
  /**
   * The paint for the rectangles, triangles and glyphs after it, in place of their colours: SOLID (every other argument 0), or a
   * LINEAR gradient from (a, b) to (c, d), a RADIAL one about (a, b) of radius c, or a CONIC one about (a, b) from the angle c, its
   * angles from the table of tn + 1 words at toff of the sources buffer (angleTable). Its n stops are two words each at off: a
   * position 0..TURN and a premultiplied colour. Points in 1/16 pixel.
   */
  paint(kind, off = 0, n = 0, a = 0, b = 0, c = 0, d = 0, toff = 0, tn = 0) {
    ok(lib.paint(this._b, u32(kind), u32(off), u32(n), u32(a), u32(b), u32(c), u32(d), u32(toff), u32(tn)));
  }
  /**
   * The clip for the commands after it, clear among them: only the pixels x0 <= x < x1, y0 <= y < y1 change. It replaces the clip
   * before it, and at the start the clip is the whole image. An empty or inverted rectangle leaves nothing to draw on.
   */
  clip(x0, y0, x1, y1) { ok(lib.clip(this._b, u32(x0), u32(y0), u32(x1), u32(y1))); }
  /**
   * A triangle added to the shape, at 16 samples a pixel: its samples join the shape's (UNION) or are flipped in it (EVENODD, so
   * the triangles (p0, p1, p2), (p0, p2, p3), ... of any polygon give its even-odd inside).
   */
  cover(rule, x0, y0, x1, y1, x2, y2) {
    ok(lib.cover(this._b, u32(rule), u32(x0), u32(y0), u32(x1), u32(y1), u32(x2), u32(y2)));
  }
  /**
   * The shape painted with smooth edges, each pixel by the share of its samples covered, in the colour or the paint; then emptied.
   */
  shape(colour) { ok(lib.shape(this._b, u32(colour))); }
  /**
   * Text (a string, or UTF-8 bytes in a Uint8Array) laid out in a Font from the pen at (x, y), the left end of the first line's
   * baseline, one glyph command a visible glyph; where the pen ends, {x, y}. Bytes that are not UTF-8 are read as U+FFFD.
   */
  text(font, s, x, y, colour) {
    const bytes = typeof s === 'string' ? new TextEncoder().encode(s) : Uint8Array.from(s);
    const f = {off: font.off, stride: font.stride, line_height: font.lineHeight, nglyphs: font.glyphs.length, glyphs: font.glyphs,
      nkerns: font.kerns.length, kerns: font.kerns};
    const px = [0], py = [0];
    ok(lib.text(this._b, f, bytes, bytes.length, i32(x), i32(y), u32(colour), px, py));
    return {x: px[0], y: py[0]};
  }
  /** The buffer's words, as a Uint32Array. */
  words() {
    const n = [0];
    ok(lib.words(this._b, null, 0, n));
    const out = new Uint32Array(n[0]);
    ok(lib.words(this._b, out, out.length, n));
    return out.subarray(0, n[0]);
  }
  /** The bins for the tiled kernel, tiles tile x tile pixels: {words, longest}, longest the kernel's first bound. */
  bins(tile) {
    const n = [0], longest = [0];
    ok(lib.bins(this._b, u32(tile), null, 0, n, longest));
    const out = new Uint32Array(n[0]);
    ok(lib.bins(this._b, u32(tile), out, out.length, n, longest));
    return {words: out.subarray(0, n[0]), longest: longest[0]};
  }
}

/** {width, height, commands} of a command buffer the kernel may run with a sources buffer of that many words; FdError otherwise. */
function check(words, sources = 0) {
  const w = Uint32Array.from(words);
  const info = {};
  ok(ready().check(w, w.length, sources, info));
  return {width: info.width, height: info.height, commands: info.commands};
}

/**
 * The standard angle table of steps 64 or 256 (steps + 1 words, a Uint32Array), to put in the sources buffer for a CONIC paint;
 * null for other steps.
 */
function angleTable(steps) {
  const n = [0];
  const p = ready().angleTable(u32(steps), n);
  return p === null ? null : Uint32Array.from(koffi.decode(p, 'uint32_t', n[0]));
}

/**
 * The raster kernel's words, for FahrGPU's loader, as a Uint32Array: buffer 0 the commands, buffer 1 the image, buffer 2 the
 * sources; two bounds, the command count and STOP_BOUND.
 */
function kernel() {
  const n = [0];
  const p = ready().kernel(n);
  return Uint32Array.from(koffi.decode(p, 'uint32_t', n[0]));
}

/** The tiled kernel's words: buffer 2 the sources, buffer 3 the bins; two bounds, the longest list and STOP_BOUND. */
function kernelTiled() {
  const n = [0];
  const p = ready().kernelTiled(n);
  return Uint32Array.from(koffi.decode(p, 'uint32_t', n[0]));
}

module.exports = {ABI_VERSION, REPLACE, OVER, UNION, EVENODD, NEAREST, BILINEAR, MAX_SIDE, SUB, MAX_FIXED, SOLID, LINEAR, RADIAL,
  CONIC, MAX_STOPS, TURN, STOP_BOUND, FdError, init, rgba, Buffer, Font, check, angleTable, kernel, kernelTiled};
