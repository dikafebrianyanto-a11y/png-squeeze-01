// png-squeeze: a lossless PNG re-encoder that writes every screenshot in as
// few bytes as it can.
//
// Strategy, per image:
//   1. Decode the stored RGBA PNG with Node's built-in zlib.
//   2. Shrink the colour representation losslessly: palette (<=256 colours),
//      grey (R=G=B), grey+alpha, RGB (fully opaque), else RGBA.
//   3. Filter rows: per-row adaptive choice by smallest sum of absolute
//      signed bytes, and an all-Paeth variant; keep whichever deflates
//      smaller under a quick zlib level-6 probe.
//   4. Deflate with an optimal parser (shortest-path dynamic programming over
//      LZ77 matches found by hash chains, two passes: fixed-cost model, then
//      dynamic Huffman lengths from the first pass), one dynamic-Huffman
//      block per megabyte, and also try Node's zlib level 9; keep the
//      smallest result. Everything is deterministic: effort depends only on
//      the input size, never on the clock, the environment, or randomness.
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { inflateSync, deflateRawSync, deflateSync } from "node:zlib";

// ---------------------------------------------------------------- DEFLATE tables
// Length codes 257..285: base length and extra bits (RFC 1951).
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
// Distance codes 0..29: base distance and extra bits.
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// length -> code index (257..285) and extra value, for lengths 3..258.
const LEN_CODE = new Uint8Array(259);
const LEN_EBITS = new Uint8Array(259);
const LEN_EVAL = new Uint8Array(259);
for (let c = 0; c < 29; c++) {
  const base = LEN_BASE[c];
  const top = c === 28 ? 258 : LEN_BASE[c + 1] - 1;
  for (let l = base; l <= top; l++) { LEN_CODE[l] = c; LEN_EBITS[l] = LEN_EXTRA[c]; LEN_EVAL[l] = l - base; }
}
// distance -> code index (0..29) and extra value, for distances 1..32768.
const DIST_CODE = new Uint8Array(32769);
const DIST_EBITS = new Uint8Array(32769);
const DIST_EVAL = new Uint16Array(32769);
for (let c = 0; c < 30; c++) {
  const base = DIST_BASE[c];
  const top = c === 29 ? 32768 : DIST_BASE[c + 1] - 1;
  for (let d = base; d <= top; d++) { DIST_CODE[d] = c; DIST_EBITS[d] = DIST_EXTRA[c]; DIST_EVAL[d] = d - base; }
}
// Fixed Huffman code lengths (RFC 1951 section 3.2.6).
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 144; i++) FIXED_LIT_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LIT_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LIT_LEN[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LIT_LEN[i] = 8;

// ---------------------------------------------------------------- checksums
const CRC_TABLE = new Uint32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC_TABLE[n] = c >>> 0;
}
function crc32(buf: Uint8Array, start: number, end: number): number {
  let c = 0xffffffff;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ buf[i]) & 255] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function adler32(buf: Uint8Array): number {
  let a = 1, b = 0;
  for (let i = 0; i < buf.length; i++) {
    a = (a + buf[i]) % 65521;
    b = (b + a) % 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------- bit writer
class BitWriter {
  buf: number[] = [];
  acc = 0;
  nbits = 0;
  bits = 0; // total bits written
  write(value: number, len: number): void {
    this.acc |= value << this.nbits;
    this.nbits += len;
    this.bits += len;
    while (this.nbits >= 8) {
      this.buf.push(this.acc & 255);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  // Write a Huffman code: codes are stored MSB-first in `code`.
  writeCode(code: number, len: number): void {
    let rev = 0;
    for (let i = 0; i < len; i++) rev = (rev << 1) | ((code >> i) & 1);
    this.write(rev, len);
  }
  finish(): Uint8Array {
    if (this.nbits > 0) this.buf.push(this.acc & 255);
    return new Uint8Array(this.buf);
  }
}

// ---------------------------------------------------------------- Huffman codes
// Length-limited Huffman lengths from symbol frequencies (max 15 bits).
// Builds a tree by repeated smallest-pair merging, then fixes any overflow
// past the limit the way zlib's gen_bitlen does, then reassigns lengths to
// symbols in frequency order so the length multiset is the tree's.
function huffmanLengths(freq: Uint32Array, maxLen: number): Uint8Array {
  const n = freq.length;
  const lens = new Uint8Array(n);
  const used: number[] = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) used.push(i);
  if (used.length === 0) return lens;
  if (used.length === 1) {
    // A one-symbol code still needs a second symbol for a valid DEFLATE
    // dynamic block; the caller guarantees a dummy, but stay safe here.
    lens[used[0]] = 1;
    return lens;
  }
  // Tree nodes: [freq, symbol | -1, left, right]; leaves first.
  type Node = { f: number; s: number; l: number; r: number };
  const nodes: Node[] = used.map((s) => ({ f: freq[s], s, l: -1, r: -1 }));
  const alive: number[] = nodes.map((_, i) => i);
  while (alive.length > 1) {
    // Two smallest by frequency (ties: smaller index first, deterministic).
    let i1 = 0, i2 = 1;
    if (nodes[alive[i2]].f < nodes[alive[i1]].f) { const t = i1; i1 = i2; i2 = t; }
    for (let k = 2; k < alive.length; k++) {
      const f = nodes[alive[k]].f;
      if (f < nodes[alive[i1]].f) { i2 = i1; i1 = k; }
      else if (f < nodes[alive[i2]].f) { i2 = k; }
    }
    const a = alive[i1], b = alive[i2];
    const idx = nodes.length;
    nodes.push({ f: nodes[a].f + nodes[b].f, s: -1, l: a, r: b });
    alive.splice(Math.max(i1, i2), 1);
    alive.splice(Math.min(i1, i2), 1);
    alive.push(idx);
  }
  const depth = new Uint8Array(nodes.length);
  const walk = (idx: number, d: number): void => {
    depth[idx] = d;
    if (nodes[idx].s >= 0) { lens[nodes[idx].s] = d; return; }
    walk(nodes[idx].l, d + 1);
    walk(nodes[idx].r, d + 1);
  };
  walk(alive[0], 0);
  // Cap lengths at maxLen, redistributing overflow downward.
  const blCount = new Uint32Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (lens[i] > 0) blCount[Math.min(lens[i], maxLen)]++;
  let overflow = 0;
  for (let i = 0; i < n; i++) if (lens[i] > maxLen) overflow++;
  while (overflow > 0) {
    let m = maxLen - 1;
    while (m > 0 && blCount[m] === 0) m--;
    if (m === 0) break; // cannot happen for sane inputs
    blCount[m]--;
    blCount[m + 1] += 2;
    blCount[maxLen]--;
    overflow -= 2;
  }
  // Reassign: most frequent symbols get the shortest lengths.
  const order = used.slice().sort((a, b) => freq[b] - freq[a] || a - b);
  let p = 0;
  for (let len = 1; len <= maxLen; len++) {
    for (let k = 0; k < blCount[len]; k++) lens[order[p++]] = len;
  }
  return lens;
}

// Canonical codes from lengths: returns codes (MSB-first values) and lengths.
function canonicalCodes(lens: Uint8Array): { codes: Uint16Array; lens: Uint8Array } {
  const maxLen = Math.max(0, ...lens);
  const blCount = new Uint32Array(maxLen + 1);
  for (let i = 0; i < lens.length; i++) if (lens[i] > 0) blCount[lens[i]]++;
  const nextCode = new Uint16Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint16Array(lens.length);
  for (let i = 0; i < lens.length; i++) {
    if (lens[i] > 0) codes[i] = nextCode[lens[i]]++;
  }
  return { codes, lens };
}

// ---------------------------------------------------------------- dynamic header
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function writeDynamicHeader(w: BitWriter, litLens: Uint8Array, distLens: Uint8Array): void {
  let hlit = 286;
  while (hlit > 257 && litLens[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLens[hdist - 1] === 0) hdist--;
  const seq: number[] = [];
  const all = new Uint8Array(hlit + hdist);
  all.set(litLens.subarray(0, hlit), 0);
  all.set(distLens.subarray(0, hdist), hlit);
  let i = 0;
  while (i < all.length) {
    const v = all[i];
    let run = 1;
    while (i + run < all.length && all[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) { const take = Math.min(left, 138); seq.push(18, take - 11); left -= take; }
      if (left >= 3) { seq.push(17, left - 3); left = 0; }
      while (left > 0) { seq.push(0, 0); left--; }
    } else {
      seq.push(v, 0);
      let left = run - 1;
      while (left >= 3) { const take = Math.min(left, 6); seq.push(16, take - 3); left -= take; }
      while (left > 0) { seq.push(v, 0); left--; }
    }
    i += run;
  }
  const clFreq = new Uint32Array(19);
  for (let k = 0; k < seq.length; k += 2) clFreq[seq[k]]++;
  const clLens = huffmanLengths(clFreq, 7);
  const clCodes = canonicalCodes(clLens);
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  w.write(hlit - 257, 5);
  w.write(hdist - 1, 5);
  w.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.write(clLens[CL_ORDER[k]], 3);
  for (let k = 0; k < seq.length; k += 2) {
    const sym = seq[k];
    w.writeCode(clCodes.codes[sym], clCodes.lens[sym]);
    if (sym === 16) w.write(seq[k + 1], 2);
    else if (sym === 17) w.write(seq[k + 1], 3);
    else if (sym === 18) w.write(seq[k + 1], 7);
  }
}

// ---------------------------------------------------------------- PNG decode
type Decoded = { w: number; h: number; rgba: Uint8Array };
function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}
function decodePng(buf: Uint8Array): Decoded {
  if (buf[0] !== 0x89 || buf[1] !== 0x50 || buf[2] !== 0x4e || buf[3] !== 0x47) throw new Error("bad png signature");
  let off = 8, w = 0, h = 0, bitDepth = 0, colorType = 0, interlace = 0;
  const idat: Uint8Array[] = [];
  let plte: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  while (off < buf.length) {
    const len = view.getUint32(off);
    const type = String.fromCharCode(buf[off + 4], buf[off + 5], buf[off + 6], buf[off + 7]);
    const data = buf.subarray(off + 8, off + 8 + len);
    if (type === "IHDR") {
      w = view.getUint32(off + 8); h = view.getUint32(off + 12);
      bitDepth = data[8]; colorType = data[9]; interlace = data[12];
    } else if (type === "PLTE") plte = data;
    else if (type === "tRNS") trns = data;
    else if (type === "IDAT") idat.push(data);
    else if (type === "IEND") break;
    off += 12 + len;
  }
  if (bitDepth !== 8 || interlace !== 0) throw new Error("unsupported png");
  const bpp = colorType === 6 ? 4 : colorType === 2 ? 3 : colorType === 4 ? 2 : 1;
  const total = idat.reduce((s, d) => s + d.length, 0);
  const cat = new Uint8Array(total);
  let p = 0;
  for (const d of idat) { cat.set(d, p); p += d.length; }
  const raw = inflateSync(cat);
  const stride = w * bpp;
  const rgba = new Uint8Array(w * h * 4);
  let rp = 0;
  const prev = new Uint8Array(stride);
  for (let y = 0; y < h; y++) {
    const f = raw[rp++];
    const row = raw.subarray(rp, rp + stride); rp += stride;
    const cur = new Uint8Array(stride);
    for (let x = 0; x < stride; x++) {
      const a = x >= bpp ? cur[x - bpp] : 0;
      const b = prev[x];
      const c = x >= bpp ? prev[x - bpp] : 0;
      let v = row[x];
      if (f === 1) v = (v + a) & 255;
      else if (f === 2) v = (v + b) & 255;
      else if (f === 3) v = (v + ((a + b) >> 1)) & 255;
      else if (f === 4) v = (v + paeth(a, b, c)) & 255;
      cur[x] = v;
    }
    prev.set(cur);
    for (let x = 0; x < w; x++) {
      const o = (y * w + x) * 4;
      if (colorType === 6) {
        rgba[o] = cur[x * 4]; rgba[o + 1] = cur[x * 4 + 1]; rgba[o + 2] = cur[x * 4 + 2]; rgba[o + 3] = cur[x * 4 + 3];
      } else if (colorType === 2) {
        rgba[o] = cur[x * 3]; rgba[o + 1] = cur[x * 3 + 1]; rgba[o + 2] = cur[x * 3 + 2]; rgba[o + 3] = 255;
      } else if (colorType === 0) {
        const g = cur[x]; rgba[o] = g; rgba[o + 1] = g; rgba[o + 2] = g;
        rgba[o + 3] = trns && trns.length >= 2 ? (g === ((trns[0] << 8) | trns[1]) ? 0 : 255) : 255;
      } else if (colorType === 4) {
        const g = cur[x * 2]; rgba[o] = g; rgba[o + 1] = g; rgba[o + 2] = g; rgba[o + 3] = cur[x * 2 + 1];
      } else if (colorType === 3) {
        const idx = cur[x] * 3;
        rgba[o] = plte![idx]; rgba[o + 1] = plte![idx + 1]; rgba[o + 2] = plte![idx + 2];
        rgba[o + 3] = trns && cur[x] < trns.length ? trns[cur[x]] : 255;
      }
    }
  }
  return { w, h, rgba };
}

// ---------------------------------------------------------------- representation
type Rep = { type: 0 | 2 | 3 | 4 | 6; bpp: number; palette: Uint8Array | null; trns: Uint8Array | null; planes: Uint8Array };
function chooseRepresentation(rgba: Uint8Array, w: number, h: number): Rep {
  const n = w * h;
  const counts = new Map<number, number>();
  let allGray = true, allOpaque = true;
  for (let i = 0; i < n; i++) {
    const r = rgba[i * 4], g = rgba[i * 4 + 1], b = rgba[i * 4 + 2], a = rgba[i * 4 + 3];
    if (r !== g || g !== b) allGray = false;
    if (a !== 255) allOpaque = false;
    const key = (r << 24) | (g << 16) | (b << 8) | a;
    counts.set(key, (counts.get(key) || 0) + 1);
  }
  const unique = counts.size;
  // Grey first: no palette overhead, one byte per pixel.
  if (allGray && allOpaque) {
    const planes = new Uint8Array(n);
    for (let i = 0; i < n; i++) planes[i] = rgba[i * 4];
    return { type: 0, bpp: 1, palette: null, trns: null, planes };
  }
  if (allGray) {
    const planes = new Uint8Array(n * 2);
    for (let i = 0; i < n; i++) { planes[i * 2] = rgba[i * 4]; planes[i * 2 + 1] = rgba[i * 4 + 3]; }
    return { type: 4, bpp: 2, palette: null, trns: null, planes };
  }
  if (unique <= 256) {
    // Palette, most frequent colour first: common indices stay small, which
    // the Sub filter and the deflater both like.
    const order = [...counts.entries()].sort((x, y) => y[1] - x[1] || x[0] - y[0]);
    const indexOf = new Map<number, number>();
    const palette = new Uint8Array(unique * 3);
    const alpha = new Uint8Array(unique);
    for (let k = 0; k < order.length; k++) {
      const key = order[k][0];
      indexOf.set(key, k);
      palette[k * 3] = (key >> 24) & 255;
      palette[k * 3 + 1] = (key >> 16) & 255;
      palette[k * 3 + 2] = (key >> 8) & 255;
      alpha[k] = key & 255;
    }
    let trns: Uint8Array | null = null;
    let last = unique - 1;
    while (last >= 0 && alpha[last] === 255) last--;
    if (last >= 0) trns = alpha.subarray(0, last + 1);
    const planes = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      const key = (rgba[i * 4] << 24) | (rgba[i * 4 + 1] << 16) | (rgba[i * 4 + 2] << 8) | rgba[i * 4 + 3];
      planes[i] = indexOf.get(key)!;
    }
    return { type: 3, bpp: 1, palette, trns, planes };
  }
  if (allOpaque) {
    const planes = new Uint8Array(n * 3);
    for (let i = 0; i < n; i++) {
      planes[i * 3] = rgba[i * 4]; planes[i * 3 + 1] = rgba[i * 4 + 1]; planes[i * 3 + 2] = rgba[i * 4 + 2];
    }
    return { type: 2, bpp: 3, palette: null, trns: null, planes };
  }
  return { type: 6, bpp: 4, palette: null, trns: null, planes: rgba.slice() };
}

// ---------------------------------------------------------------- filters
function filterRow(out: Uint8Array, outOff: number, row: Uint8Array, prev: Uint8Array | null, bpp: number, f: number): void {
  out[outOff] = f;
  const stride = row.length;
  for (let x = 0; x < stride; x++) {
    const a = x >= bpp ? row[x - bpp] : 0;
    const b = prev ? prev[x] : 0;
    const c = x >= bpp && prev ? prev[x - bpp] : 0;
    let pred = 0;
    if (f === 1) pred = a;
    else if (f === 2) pred = b;
    else if (f === 3) pred = (a + b) >> 1;
    else if (f === 4) pred = paeth(a, b, c);
    out[outOff + 1 + x] = (row[x] - pred) & 255;
  }
}
function sadOf(filtered: Uint8Array, rowOff: number, len: number): number {
  let s = 0;
  for (let i = 0; i < len; i++) {
    const v = filtered[rowOff + i];
    s += v >= 128 ? 256 - v : v;
  }
  return s;
}
// Per-row adaptive filter: smallest sum of absolute signed bytes wins.
function filterAdaptive(planes: Uint8Array, w: number, h: number, bpp: number): Uint8Array {
  const stride = w * bpp;
  const out = new Uint8Array(h * (stride + 1));
  const tmp = new Uint8Array(stride + 1);
  let prev: Uint8Array | null = null;
  for (let y = 0; y < h; y++) {
    const row = planes.subarray(y * stride, (y + 1) * stride);
    let bestF = 0, bestSad = Infinity;
    for (let f = 0; f <= 4; f++) {
      filterRow(tmp, 0, row, prev, bpp, f);
      const s = sadOf(tmp, 1, stride);
      if (s < bestSad) { bestSad = s; bestF = f; }
    }
    filterRow(out, y * (stride + 1), row, prev, bpp, bestF);
    prev = row;
  }
  return out;
}
// Per-row adaptive filter by smallest estimated entropy of the row: the
// byte histogram's Shannon estimate, a better proxy for deflate size than
// the sum of absolute values on noisy rows.
function entropyBits(buf: Uint8Array, off: number, len: number): number {
  const hist = new Uint32Array(256);
  for (let i = 0; i < len; i++) hist[buf[off + i]]++;
  let bits = 0;
  for (let i = 0; i < 256; i++) {
    const c = hist[i];
    if (c) bits += c * Math.log2(len / c);
  }
  return bits;
}
function filterAdaptiveEnt(planes: Uint8Array, w: number, h: number, bpp: number): Uint8Array {
  const stride = w * bpp;
  const out = new Uint8Array(h * (stride + 1));
  const tmp = new Uint8Array(stride + 1);
  let prev: Uint8Array | null = null;
  for (let y = 0; y < h; y++) {
    const row = planes.subarray(y * stride, (y + 1) * stride);
    let bestF = 0, bestE = Infinity;
    for (let f = 0; f <= 4; f++) {
      filterRow(tmp, 0, row, prev, bpp, f);
      const e = entropyBits(tmp, 1, stride);
      if (e < bestE) { bestE = e; bestF = f; }
    }
    filterRow(out, y * (stride + 1), row, prev, bpp, bestF);
    prev = row;
  }
  return out;
}
function filterFixed(planes: Uint8Array, w: number, h: number, bpp: number, f: number): Uint8Array {
  const stride = w * bpp;
  const out = new Uint8Array(h * (stride + 1));
  let prev: Uint8Array | null = null;
  for (let y = 0; y < h; y++) {
    const row = planes.subarray(y * stride, (y + 1) * stride);
    filterRow(out, y * (stride + 1), row, prev, bpp, f);
    prev = row;
  }
  return out;
}

// ---------------------------------------------------------------- LZ77 matcher
// Hash chains over the filtered stream. For each position the matcher walks
// the chain of earlier positions sharing its 3-byte hash and records every
// match that beats all earlier ones at that position (at most four), so the
// dynamic program can choose among lengths and distances. A match found at
// the previous position carries over: the same distance still matches one
// byte shorter, so positions inside a long match skip the chain walk
// entirely, which keeps deep chains affordable.
const HASH_BITS = 16;
const MAX_CHAIN = 4;
const MAX_CAND = 4;
const NICE_LEN = 1000000;
class Matcher {
  head = new Int32Array(1 << HASH_BITS).fill(-1);
  prev: Int32Array;
  data: Uint8Array;
  constructor(data: Uint8Array) {
    this.data = data;
    this.prev = new Int32Array(data.length).fill(-1);
  }
  hashAt(p: number): number {
    const d = this.data;
    return ((d[p] << 10) ^ (d[p + 1] << 5) ^ d[p + 2]) & 0xffff;
  }
  matchLen(a: number, b: number, cap: number): number {
    const d = this.data;
    let l = 0;
    while (l < cap && d[a + l] === d[b + l]) l++;
    return l;
  }
  // Collect candidates for positions [start, end). Chain state persists
  // across blocks, so matches may reach into earlier blocks.
  collect(start: number, end: number): { off: Uint32Array; count: Uint8Array; lens: Uint16Array; dists: Uint16Array } {
    const m = end - start;
    const off = new Uint32Array(m + 1);
    const count = new Uint8Array(m);
    const lens = new Uint16Array(m * MAX_CAND);
    const dists = new Uint16Array(m * MAX_CAND);
    const d = this.data;
    let flat = 0;
    let prevLen = 0, prevDist = 0;
    for (let i = start; i < end; i++) {
      const li = i - start;
      off[li] = flat;
      let n = 0;
      let best = 2, bestDist = 0;
      let chainBest = 2, chainBestDist = 0;
      // Inherited match: the match at i - 1 still matches from i, one
      // byte shorter, at the same distance. Extend it while bytes agree.
      if (prevLen >= 4) {
        const cap = Math.min(258, end - i);
        let l = prevLen - 1;
        const src = i - prevDist;
        while (l < cap && d[src + l] === d[i + l]) l++;
        if (l >= 3) {
          lens[flat + n] = l;
          dists[flat + n] = prevDist;
          n++;
          best = l;
          bestDist = prevDist;
        }
      }
      // When the inherited match is already long, the chain walk almost
      // never finds a better candidate at this position, so skip it. The
      // cutoff is a fixed length, never a clock reading, so the output
      // stays identical across runs.
      if (i + 2 < d.length && best < NICE_LEN && best < 24) {
        const h = this.hashAt(i);
        const cap = Math.min(258, end - i);
        let cand = this.head[h];
        let steps = 0;
        // The chain's own frontier is tracked separately from the
        // inherited match: a slightly shorter match at a much closer
        // distance is often cheaper, so the chain must record its own
        // record-breakers rather than only ones longer than the
        // inherited match.
        while (cand !== -1 && steps < MAX_CHAIN) {
          const dist = i - cand;
          if (dist > 32768) break;
          const len = this.matchLen(cand, i, cap);
          if (len > chainBest || (len === chainBest && len >= 3 && dist < chainBestDist)) {
            lens[flat + n] = len;
            dists[flat + n] = dist;
            n++;
            if (len > chainBest) { chainBest = len; chainBestDist = dist; }
            if (n >= MAX_CAND || len >= 258) break;
          }
          cand = this.prev[cand];
          steps++;
        }
        this.prev[i] = this.head[h];
        this.head[h] = i;
      } else if (i + 2 < d.length) {
        const h = this.hashAt(i);
        this.prev[i] = this.head[h];
        this.head[h] = i;
      }
      count[li] = n;
      flat += n;
      if (chainBest > best) { best = chainBest; bestDist = chainBestDist; }
      prevLen = best >= 3 ? best : 0;
      prevDist = bestDist;
    }
    off[m] = flat;
    return { off, count, lens: lens.subarray(0, flat), dists: dists.subarray(0, flat) };
  }
}

type Sym = { lit: number } | { len: number; dist: number };
type Cand = { off: Uint32Array; count: Uint8Array; lens: Uint16Array; dists: Uint16Array };

// Shortest-path parse of one block. litBits[v] is the bit cost of literal
// byte v (and of the end symbol at index 256); lenBits[l] the bit cost of a
// match of length l including its length code and extra bits; distBits[d]
// the bit cost of a match at distance d including its distance code.
function optimalParse(
  data: Uint8Array, start: number, end: number, cand: Cand,
  litBits: Float64Array, lenBits: Float64Array, distBits: Float64Array,
): { syms: Sym[]; litFreq: Uint32Array; distFreq: Uint32Array } {
  const m = end - start;
  const cost = new Float64Array(m + 1).fill(Infinity);
  const choiceLen = new Uint16Array(m + 1);
  const choiceDist = new Uint32Array(m + 1);
  cost[0] = 0;
  for (let i = 0; i < m; i++) {
    const ci = cost[i];
    if (ci === Infinity) continue;
    // Literal.
    const nc = ci + litBits[data[start + i]];
    if (nc < cost[i + 1]) { cost[i + 1] = nc; choiceLen[i + 1] = 1; choiceDist[i + 1] = 0; }
    // Matches recorded at this position.
    const n = cand.count[i];
    const base = cand.off[i];
    for (let k = 0; k < n; k++) {
      const len = cand.lens[base + k];
      const dist = cand.dists[base + k];
      const nm = ci + lenBits[len] + distBits[dist];
      if (nm < cost[i + len]) { cost[i + len] = nm; choiceLen[i + len] = len; choiceDist[i + len] = dist; }
    }
  }
  const syms: Sym[] = [];
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  let j = m;
  while (j > 0) {
    const len = choiceLen[j];
    if (len === 1) {
      const v = data[start + j - 1];
      syms.push({ lit: v });
      litFreq[v]++;
      j -= 1;
    } else {
      const dist = choiceDist[j];
      syms.push({ len, dist });
      litFreq[257 + LEN_CODE[len]]++;
      distFreq[DIST_CODE[dist]]++;
      j -= len;
    }
  }
  syms.reverse();
  litFreq[256] = 1; // end-of-block symbol
  return { syms, litFreq, distFreq };
}

// Cost tables for a pass, from literal/length and distance code lengths.
function costTables(litLens: Uint8Array, distLens: Uint8Array): { litBits: Float64Array; lenBits: Float64Array; distBits: Float64Array } {
  const litBits = new Float64Array(288);
  for (let i = 0; i < 288; i++) litBits[i] = litLens[i];
  const lenBits = new Float64Array(259);
  for (let l = 3; l <= 258; l++) lenBits[l] = litLens[257 + LEN_CODE[l]] + LEN_EBITS[l];
  const distBits = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) distBits[d] = distLens[DIST_CODE[d]] + DIST_EBITS[d];
  return { litBits, lenBits, distBits };
}
function fixedCostTables(): { litBits: Float64Array; lenBits: Float64Array; distBits: Float64Array } {
  const distLens = new Uint8Array(30).fill(5);
  return costTables(FIXED_LIT_LEN, distLens);
}
function ensureCodes(litFreq: Uint32Array, distFreq: Uint32Array): void {
  // A dynamic block needs at least two literal/length symbols and one
  // distance symbol with nonzero frequency.
  let litUsed = 0, litFirst = -1;
  for (let i = 0; i < 288; i++) if (litFreq[i] > 0) { litUsed++; if (litFirst < 0) litFirst = i; }
  if (litUsed === 1) {
    const dummy = litFirst === 0 ? 1 : 0;
    litFreq[dummy] = 1;
  }
  let distUsed = 0;
  for (let i = 0; i < 30; i++) if (distFreq[i] > 0) distUsed++;
  if (distUsed === 0) distFreq[0] = 1;
}

// Emit one block's symbols into the shared writer. Blocks share one bit
// stream: only the final block's writer is finished (padded to a byte), so
// a block never pads in the middle of the stream.
function emitBlock(w: BitWriter, syms: Sym[], isFinal: boolean, useDynamic: boolean, litLens: Uint8Array, distLens: Uint8Array): void {
  const litCodes = canonicalCodes(litLens);
  const distCodes = canonicalCodes(distLens);
  w.write(isFinal ? 1 : 0, 1);
  if (useDynamic) {
    w.write(2, 2);
    writeDynamicHeader(w, litLens, distLens);
  } else {
    w.write(1, 2);
  }
  for (const s of syms) {
    if ("lit" in s) {
      w.writeCode(litCodes.codes[s.lit], litCodes.lens[s.lit]);
    } else {
      const lc = 257 + LEN_CODE[s.len];
      w.writeCode(litCodes.codes[lc], litCodes.lens[lc]);
      if (LEN_EBITS[s.len]) w.write(LEN_EVAL[s.len], LEN_EBITS[s.len]);
      const dc = DIST_CODE[s.dist];
      w.writeCode(distCodes.codes[dc], distCodes.lens[dc]);
      if (DIST_EBITS[s.dist]) w.write(DIST_EVAL[s.dist], DIST_EBITS[s.dist]);
    }
  }
  w.writeCode(litCodes.codes[256], litCodes.lens[256]);
}
function fixedCodes(): { litLens: Uint8Array; distLens: Uint8Array } {
  return { litLens: FIXED_LIT_LEN, distLens: new Uint8Array(30).fill(5) };
}
// Bit size of emitting these symbols with fixed Huffman codes.
function fixedBitSize(syms: Sym[]): number {
  let bits = 3 + FIXED_LIT_LEN[256];
  for (const s of syms) {
    if ("lit" in s) bits += FIXED_LIT_LEN[s.lit];
    else bits += FIXED_LIT_LEN[257 + LEN_CODE[s.len]] + LEN_EBITS[s.len] + 5 + DIST_EBITS[s.dist];
  }
  return bits;
}
// Bit size of emitting these symbols with dynamic Huffman codes.
function dynamicBitSize(syms: Sym[], litLens: Uint8Array, distLens: Uint8Array): number {
  const probe = new BitWriter();
  writeDynamicHeader(probe, litLens, distLens);
  let bits = 3 + probe.bits + litLens[256];
  for (const s of syms) {
    if ("lit" in s) bits += litLens[s.lit];
    else bits += litLens[257 + LEN_CODE[s.len]] + LEN_EBITS[s.len] + distLens[DIST_CODE[s.dist]] + DIST_EBITS[s.dist];
  }
  return bits;
}

// Compress one block: optimal parse under a fixed cost model, rebuild
// dynamic Huffman lengths from the result, parse again under those lengths,
// and emit whichever of dynamic or fixed Huffman is smaller, into the
// shared writer.
function compressBlock(data: Uint8Array, start: number, end: number, cand: Cand, isFinal: boolean, w: BitWriter): void {
  const fixed = fixedCostTables();
  const pass1 = optimalParse(data, start, end, cand, fixed.litBits, fixed.lenBits, fixed.distBits);
  ensureCodes(pass1.litFreq, pass1.distFreq);
  const litLens1 = huffmanLengths(pass1.litFreq, 15);
  const distLens1 = huffmanLengths(pass1.distFreq, 15);
  const dyn1 = costTables(litLens1, distLens1);
  const pass2 = optimalParse(data, start, end, cand, dyn1.litBits, dyn1.lenBits, dyn1.distBits);
  ensureCodes(pass2.litFreq, pass2.distFreq);
  const litLens = huffmanLengths(pass2.litFreq, 15);
  const distLens = huffmanLengths(pass2.distFreq, 15);
  const dynBits = dynamicBitSize(pass2.syms, litLens, distLens);
  const fixBits = fixedBitSize(pass2.syms);
  if (dynBits <= fixBits) {
    emitBlock(w, pass2.syms, isFinal, true, litLens, distLens);
    return;
  }
  const fx = fixedCodes();
  emitBlock(w, pass2.syms, isFinal, false, fx.litLens, fx.distLens);
}

const BLOCK = 1 << 20; // one megabyte of filtered bytes per deflate block
// Deflate a filtered stream: optimal parser per block, plus Node's zlib
// level 9 over the whole stream; keep the smaller raw deflate stream.
function deflateBest(filtered: Uint8Array): Uint8Array {
  const matcher = new Matcher(filtered);
  const w = new BitWriter();
  for (let start = 0; start < filtered.length; start += BLOCK) {
    const end = Math.min(filtered.length, start + BLOCK);
    const cand = matcher.collect(start, end);
    compressBlock(filtered, start, end, cand, end === filtered.length, w);
  }
  const mine = w.finish();
  const zlib9 = deflateRawSync(filtered, { level: 9 });
  return zlib9.length < mine.length ? zlib9 : mine;
}

// ---------------------------------------------------------------- PNG encode
function chunk(type: string, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(12 + data.length);
  const view = new DataView(out.buffer);
  view.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  view.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}
function encodePng(w: number, h: number, rep: Rep, filtered: Uint8Array, deflated: Uint8Array): Uint8Array {
  const ihdr = new Uint8Array(13);
  const v = new DataView(ihdr.buffer);
  v.setUint32(0, w);
  v.setUint32(4, h);
  ihdr[8] = 8; // bit depth
  ihdr[9] = rep.type;
  ihdr[10] = 0; // compression
  ihdr[11] = 0; // filter method
  ihdr[12] = 0; // not interlaced
  const parts: Uint8Array[] = [
    new Uint8Array([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]),
    chunk("IHDR", ihdr),
  ];
  if (rep.palette) parts.push(chunk("PLTE", rep.palette));
  if (rep.trns) parts.push(chunk("tRNS", rep.trns));
  const z = new Uint8Array(2 + deflated.length + 4);
  z[0] = 0x78; z[1] = 0x9c; // zlib header, default compression, no preset dictionary
  z.set(deflated, 2);
  const ad = adler32(filtered);
  z[2 + deflated.length] = (ad >>> 24) & 255;
  z[3 + deflated.length] = (ad >>> 16) & 255;
  z[4 + deflated.length] = (ad >>> 8) & 255;
  z[5 + deflated.length] = ad & 255;
  parts.push(chunk("IDAT", z));
  parts.push(chunk("IEND", new Uint8Array(0)));
  const total = parts.reduce((s, p) => s + p.length, 0);
  const out = new Uint8Array(total);
  let p = 0;
  for (const part of parts) { out.set(part, p); p += part.length; }
  return out;
}

// ---------------------------------------------------------------- per-image pipeline
function squeezeOne(id: string): void {
  const buf = readFileSync(`/input/${id}/image.png`);
  const { w, h, rgba } = decodePng(buf);
  const rep = chooseRepresentation(rgba, w, h);
  // Seven filterings: the five fixed filters and two per-row adaptive
  // heuristics. The quick probe (zlib level 6 size) picks the one the
  // optimal parser works on; fixed None wins outright on flat images,
  // where filtering only breaks the runs the deflater would have found.
  const cands: Uint8Array[] = [];
  for (let f = 0; f <= 4; f++) cands.push(filterFixed(rep.planes, w, h, rep.bpp, f));
  cands.push(filterAdaptive(rep.planes, w, h, rep.bpp));
  cands.push(filterAdaptiveEnt(rep.planes, w, h, rep.bpp));
  let filtered = cands[0];
  let bestSize = Infinity;
  for (const c of cands) {
    const s = deflateSync(c, { level: 6 }).length;
    if (s < bestSize) { bestSize = s; filtered = c; }
  }
  const deflated = deflateBest(filtered);
  const png = encodePng(w, h, rep, filtered, deflated);
  mkdirSync(`/output/${id}`, { recursive: true });
  writeFileSync(`/output/${id}/image.png`, png);
}

function main(): void {
  const ids = ["i001", "i002", "i003", "i004", "i005", "i006", "i007", "i008"];
  for (const id of ids) squeezeOne(id);
}
main();
