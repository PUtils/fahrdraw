// fahrdraw for Node: the types of index.js.
export const ABI_VERSION: number;
export const REPLACE: 0;
export const OVER: 1;
export const UNION: 0;
export const EVENODD: 1;
export const NEAREST: 0;
export const BILINEAR: 1;
export const MAX_SIDE: 2048;
export const SUB: 16;
export const MAX_FIXED: 32768;
export const SOLID: 0;
export const LINEAR: 1;
export const RADIAL: 2;
export const CONIC: 3;
export const MAX_STOPS: 256;
export const TURN: 65536;
export const STOP_BOUND: 255;

/** An answer other than FD_OK; code is the FD_E_* number. */
export class FdError extends Error {
  code: number;
}

export function init(heapBytes?: number): void;
export function rgba(r: number, g: number, b: number, a?: number): number;

/** A glyph of a Font; fahrdraw.h's fd_glyph_info. */
export interface Glyph {
  codepoint: number;
  gx: number;
  gy: number;
  gw: number;
  gh: number;
  bx: number;
  by: number;
  advance: number;
}

/** A kerning pair of a Font; fahrdraw.h's fd_kern. */
export interface Kern {
  left: number;
  right: number;
  adjust: number;
}

/** A glyph table for Buffer.text; glyphs and kerns in any order. */
export class Font {
  constructor(off: number, stride: number, lineHeight: number, glyphs: Glyph[], kerns?: Kern[]);
  readonly off: number;
  readonly stride: number;
  readonly lineHeight: number;
  readonly glyphs: Glyph[];
  readonly kerns: Kern[];
}

export class Buffer {
  constructor(width: number, height: number, capacity?: number);
  clear(colour: number): void;
  rect(x0: number, y0: number, x1: number, y1: number, colour: number): void;
  tri(x0: number, y0: number, x1: number, y1: number, x2: number, y2: number, colour: number): void;
  blend(mode: number): void;
  image(off: number, iw: number, ih: number, stride: number, dx0: number, dy0: number, dx1: number, dy1: number, sx0: number,
        sy0: number, sx1: number, sy1: number, filter?: number, opacity?: number): void;
  glyph(off: number, stride: number, gx: number, gy: number, gw: number, gh: number, dx: number, dy: number, colour: number): void;
  paint(kind: number, off?: number, n?: number, a?: number, b?: number, c?: number, d?: number, toff?: number, tn?: number): void;
  clip(x0: number, y0: number, x1: number, y1: number): void;
  cover(rule: number, x0: number, y0: number, x1: number, y1: number, x2: number, y2: number): void;
  shape(colour: number): void;
  text(font: Font, s: string | ArrayLike<number>, x: number, y: number, colour: number): {x: number; y: number};
  words(): Uint32Array;
  bins(tile: number): {words: Uint32Array; longest: number};
}

export interface Info {
  width: number;
  height: number;
  commands: number;
}

export function check(words: ArrayLike<number>, sources?: number): Info;
export function angleTable(steps: number): Uint32Array | null;
export function kernel(): Uint32Array;
export function kernelTiled(): Uint32Array;
