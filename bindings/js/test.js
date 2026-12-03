'use strict';
// The binding against the library, on the shared vectors (tests/make_vectors.py, written to build/vectors.txt by `make`): every
// answer and every word the reference's. FAHRDRAW_VECTORS names another file.
const test = require('node:test');
const assert = require('node:assert');
const fs = require('node:fs');
const path = require('node:path');
const fd = require('./index.js');

const fields = (line) => line.split('|').map((f) => f.trim().split(/\s+/).filter(Boolean).map(Number));
const counted = (f) => f.slice(1, 1 + f[0]);
const s32 = (v) => v | 0;  // a signed number, written as its 32-bit two's complement
const code = (f) => { try { f(); return 0; } catch (e) { if (e instanceof fd.FdError) return e.code; throw e; } };

test('the vectors', () => {
  const file = process.env.FAHRDRAW_VECTORS || path.join(__dirname, '..', '..', 'build', 'vectors.txt');
  let tests = 0, bad = 0;
  for (const line of fs.readFileSync(file, 'utf8').split('\n')) {
    if (!line) continue;
    const f = fields(line);
    let good;
    if (line[0] === 'K') {
      good = JSON.stringify(Array.from(fd.kernel())) === JSON.stringify(counted(f[1]));
    } else if (line[0] === 'T') {
      good = JSON.stringify(Array.from(fd.kernelTiled())) === JSON.stringify(counted(f[1]));
    } else if (line[0] === 'A') {
      good = JSON.stringify(Array.from(fd.angleTable(f[1][0]) || [])) === JSON.stringify(counted(f[2]));
    } else if (line[0] === 'B') {
      const m = f[1][3];
      const b = new fd.Buffer(f[1][0], f[1][1], f[1][2]);
      for (const a of f.slice(2, 2 + m)) {
        if (a[0] === 1) b.clear(a[1]);
        else if (a[0] === 2) b.rect(a[1], a[2], a[3], a[4], a[5]);
        else if (a[0] === 3) b.tri(a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
        else if (a[0] === 5) b.image(...a.slice(1, 15));
        else if (a[0] === 6) b.glyph(...a.slice(1, 10));
        else if (a[0] === 7) b.paint(...a.slice(1, 10));
        else if (a[0] === 8) b.clip(...a.slice(1, 5));
        else if (a[0] === 9) b.cover(...a.slice(1, 8));
        else if (a[0] === 10) b.shape(a[1]);
        else b.blend(a[1]);
      }
      const want = counted(f[4 + m]);
      let got = null;
      const r = code(() => { got = b.bins(f[2 + m][0]); });
      good = r === f[3 + m][0] && (r !== 0 || (JSON.stringify(Array.from(got.words)) === JSON.stringify(want) && got.longest === want[3]));
    } else if (line[0] === 'X') {
      const [s, g, k] = [f[2], f[3], f[4]];
      const glyphs = [];
      for (let i = 0; i < g[0]; i++) {
        const [codepoint, gx, gy, gw, gh, bx, by, advance] = g.slice(1 + 8 * i, 9 + 8 * i);
        glyphs.push({codepoint, gx, gy, gw, gh, bx: s32(bx), by: s32(by), advance: s32(advance)});
      }
      const kerns = [];
      for (let i = 0; i < k[0]; i++) kerns.push({left: k[1 + 3 * i], right: k[2 + 3 * i], adjust: s32(k[3 + 3 * i])});
      const font = new fd.Font(s[0], s[1], s32(s[2]), glyphs, kerns);
      const b = new fd.Buffer(f[1][0], f[1][1], f[1][2]);
      for (let i = 0; i < f[1][3]; i++) b.clear(0);
      let pen = {x: 0, y: 0};
      const r = code(() => { pen = b.text(font, Uint8Array.from(counted(f[5])), s32(s[3]), s32(s[4]), s[5]); });
      good = r === f[6][0] && pen.x === s32(f[6][1]) && pen.y === s32(f[6][2]) &&
        JSON.stringify(Array.from(b.words())) === JSON.stringify(counted(f[7]));
    } else if (line[0] === 'C') {
      let have;
      try { const i = fd.check(counted(f[2]), f[1][0]); have = [0, i.width, i.height, i.commands]; }
      catch (e) { if (!(e instanceof fd.FdError)) throw e; have = [e.code]; }
      good = JSON.stringify(have) === JSON.stringify(f[3]);
    } else {
      const [w, h, cap, m] = f[1];
      const have = [];
      let words = [];
      let b = null;
      have.push(code(() => { b = new fd.Buffer(w, h, cap); }));
      if (b) {
        for (const a of f.slice(2, 2 + m)) {
          have.push(code(() => {
            if (a[0] === 1) b.clear(a[1]);
            else if (a[0] === 2) b.rect(a[1], a[2], a[3], a[4], a[5]);
            else if (a[0] === 3) b.tri(a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
            else if (a[0] === 5) b.image(...a.slice(1, 15));
            else if (a[0] === 6) b.glyph(...a.slice(1, 10));
            else if (a[0] === 7) b.paint(...a.slice(1, 10));
            else if (a[0] === 8) b.clip(...a.slice(1, 5));
            else if (a[0] === 9) b.cover(...a.slice(1, 8));
            else if (a[0] === 10) b.shape(a[1]);
            else b.blend(a[1]);
          }));
        }
        words = Array.from(b.words());
      }
      good = JSON.stringify(have) === JSON.stringify(f[2 + m]) && JSON.stringify(words) === JSON.stringify(counted(f[3 + m]));
    }
    tests++;
    if (!good && ++bad <= 5) console.error('WRONG: ' + line.slice(0, 160));
  }
  console.log(tests + ' vectors through the JS binding, ' + bad + ' wrong');
  assert.strictEqual(bad, 0);
});

test('errors name their reason', () => {
  assert.throws(() => new fd.Buffer(0, 1, 100), (e) => e instanceof fd.FdError && e.code === 2 && e.message === 'size');
  assert.throws(() => fd.init(), (e) => e.code === 10);
});
