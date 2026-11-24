// fahrdraw for Node: the types of index.js.
export const ABI_VERSION: number;
export const REPLACE: 0;
export const OVER: 1;
export const NEAREST: 0;
export const BILINEAR: 1;
export const MAX_SIDE: 2048;
export const SUB: 16;
export const MAX_FIXED: 32768;

/** An answer other than FD_OK; code is the FD_E_* number. */
export class FdError extends Error {
  code: number;
}

export function init(heapBytes?: number): void;
export function rgba(r: number, g: number, b: number, a?: number): number;

export class Buffer {
  constructor(width: number, height: number, capacity?: number);
  clear(colour: number): void;
  rect(x0: number, y0: number, x1: number, y1: number, colour: number): void;
  tri(x0: number, y0: number, x1: number, y1: number, x2: number, y2: number, colour: number): void;
  blend(mode: number): void;
  image(off: number, iw: number, ih: number, stride: number, dx0: number, dy0: number, dx1: number, dy1: number, sx0: number,
        sy0: number, sx1: number, sy1: number, filter?: number, opacity?: number): void;
  words(): Uint32Array;
  bins(tile: number): {words: Uint32Array; longest: number};
}

export interface Info {
  width: number;
  height: number;
  commands: number;
}

export function check(words: ArrayLike<number>, sources?: number): Info;
export function kernel(): Uint32Array;
export function kernelTiled(): Uint32Array;
