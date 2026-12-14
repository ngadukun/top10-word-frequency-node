// Top-10 word frequency, built for speed.
//
// Strategy: read the whole input once as a Buffer and scan its bytes in a
// single pass. A word of at most twenty letters is packed into one or two
// exact integers (a sentinel 1 followed by five bits per letter, a=1 ..
// z=26, ten letters per integer), so counting it needs no string
// allocation at all: the packed values are the key in a custom
// open-addressing hash table backed by typed arrays. Words longer than
// twenty letters fall back to a Map keyed by the materialised string,
// which keeps every distinct long word distinct no matter how long a
// prefix it shares with another. Only the ten winners are ever turned
// back into strings.
//
// Tie handling: from a packed chunk we derive a lexicographic key by
// dropping the sentinel and shifting the letter groups to the top, so
// numeric order on (first chunk, second chunk) is exactly
// byte-lexicographic order: a word that is a prefix of another sorts
// first, because its missing letters read as zero, below every letter.

const { readFileSync, readdirSync, writeFileSync, mkdirSync } = require('node:fs');

const names = readdirSync('/input');
let inName = names[0];
for (let k = 0; k < names.length; k++) {
  if (names[k].endsWith('.in')) { inName = names[k]; break; }
}
const id = inName.endsWith('.in') ? inName.slice(0, -3) : inName;
const raw = readFileSync('/input/' + inName);
// A plain Uint8Array view over the same bytes: element loads on it are
// the cheapest the engine offers, and the scan below is load-bound.
const buf = new Uint8Array(raw.buffer, raw.byteOffset, raw.length);
const n = buf.length;

// Hash table sized from the input length, growing if the distinct-word
// load ever passes 70%: distinct words are bounded by the byte count,
// and an eighth of it keeps the table cache-friendly on prose while the
// distinct-heavy tests still sit at a moderate load.
let cap = 16384;
let capShift = 18; // 32 - log2(cap), for the multiplicative hash below
while (cap < n / 8 && cap < 524288) { cap *= 2; capShift--; }
let keys = new Float64Array(cap);    // first packed chunk, 0 = empty
let keys2 = new Float64Array(cap);   // second chunk, 0 if word <= 10
let counts = new Uint32Array(cap);   // occurrences per slot
let growAt = (cap * 7) / 10;
let mask = cap - 1;
let slotList = new Int32Array(Math.min(131072, Math.max(1024, (n / 6) | 0)));
let slotLen = new Uint8Array(slotList.length);
let distinct = 0;

const longWords = new Map(); // string -> count, words over twenty letters
let sepBytes = null; // separator bytes present in the input, found lazily

let i = 0;
while (i < n) {
  let c = buf[i];
  if (c < 97 || c > 122) { i++; continue; }

  const start = i;
  let key = 1;
  // Pack up to ten letters; buf[n] is undefined, which fails the range
  // test, so no explicit bounds check is needed inside the pack loops.
  // The word length is recovered afterwards as i - start, keeping the
  // per-byte loop down to a load, a range test and the packing step.
  const limit = start + 10;
  while (i < limit) {
    c = buf[i];
    if (!(c >= 97 && c <= 122)) break;
    key = key * 32 + (c - 96);
    i++;
  }
  let key2 = 0;
  c = buf[i];
  if (c >= 97 && c <= 122) {
    // Eleventh letter: pack a second chunk of up to ten more.
    key2 = 1;
    const limit2 = start + 20;
    while (i < limit2) {
      c = buf[i];
      if (!(c >= 97 && c <= 122)) break;
      key2 = key2 * 32 + (c - 96);
      i++;
    }
    c = buf[i];
    if (c >= 97 && c <= 122) {
      // Twenty-first letter: a genuinely long word. When the whole
      // input uses a single separator byte, Buffer.indexOf finds the
      // word's end with a C++ memchr instead of a per-byte JavaScript
      // loop over what may be thousands of letters. With several
      // separator bytes that search is a trap — a byte that occurs
      // once, say the final LF, would send every search scanning to
      // end of file — so then the end is found by scanning bytes.
      // Either way the materialised string is counted in the Map, so
      // shared prefixes of any length can never merge two words.
      if (sepBytes === null) {
        sepBytes = [];
        if (raw.includes(32)) sepBytes.push(32);
        if (raw.includes(10)) sepBytes.push(10);
        if (raw.includes(9)) sepBytes.push(9);
        if (raw.includes(13)) sepBytes.push(13);
      }
      if (sepBytes.length === 1) {
        const p = raw.indexOf(sepBytes[0], i);
        i = p === -1 ? n : p;
      } else {
        while (i < n) {
          c = buf[i];
          if (c < 97 || c > 122) break;
          i++;
        }
      }
      const word = raw.toString('latin1', start, i);
      const prev = longWords.get(word);
      longWords.set(word, prev === undefined ? 1 : prev + 1);
      i++; // step over the separator that ended the word (or past EOF)
      continue;
    }
  }

  if (distinct >= growAt) {
    // Cold path: double the table and reinsert every distinct word.
    const oldKeys = keys, oldKeys2 = keys2, oldCounts = counts;
    cap *= 2;
    capShift--;
    growAt = (cap * 7) / 10;
    mask = cap - 1;
    keys = new Float64Array(cap);
    keys2 = new Float64Array(cap);
    counts = new Uint32Array(cap);
    for (let d = 0; d < distinct; d++) {
      const oldSlot = slotList[d];
      const k1 = oldKeys[oldSlot];
      const k2 = oldKeys2[oldSlot];
      const folded = (k1 | 0) ^ (k2 | 0) ^ ((k1 / 4294967296) | 0);
      let slot = Math.imul(folded, 2654435761) >>> capShift;
      while (keys[slot] !== 0) slot = (slot + 1) & (cap - 1);
      keys[slot] = k1;
      keys2[slot] = k2;
      counts[slot] = oldCounts[oldSlot];
      slotList[d] = slot;
    }
  }

  // Probe the table for this packed word.
  const folded = (key | 0) ^ (key2 | 0) ^ ((key / 4294967296) | 0);
  let slot = Math.imul(folded, 2654435761) >>> capShift;
  while (true) {
    const existing = keys[slot];
    if (existing === key) {
      if (keys2[slot] === key2) { counts[slot]++; break; }
    } else if (existing === 0) {
      keys[slot] = key;
      keys2[slot] = key2;
      counts[slot] = 1;
      if (distinct === slotList.length) {
        const bigger = new Int32Array(slotList.length * 2);
        bigger.set(slotList);
        slotList = bigger;
        const biggerLen = new Uint8Array(slotLen.length * 2);
        biggerLen.set(slotLen);
        slotLen = biggerLen;
      }
      slotList[distinct] = slot;
      slotLen[distinct] = i - start;
      distinct++;
      break;
    }
    slot = (slot + 1) & mask;
  }
  i++; // step over the separator that ended the word (or past EOF)
}

// ---- select the top ten ------------------------------------------------

const POW32 = [1, 32, 1024, 32768, 1048576, 33554432, 1073741824,
  34359738368, 1099511627776, 35184372088832, 1125899906842624];

function decodeChunk(key, len, codes, offset) {
  let rest = key;
  for (let p = len - 1; p >= 0; p--) {
    codes[offset + p] = (rest % 32) + 96;
    rest = Math.floor(rest / 32);
  }
}

function decode(key, key2, len) {
  const codes = new Array(len);
  if (len <= 10) {
    decodeChunk(key, len, codes, 0);
  } else {
    decodeChunk(key, 10, codes, 0);
    decodeChunk(key2, len - 10, codes, 10);
  }
  return String.fromCharCode.apply(null, codes);
}

// Winners kept sorted best-first in parallel arrays.
const topCount = [];
const topLex = [];   // lexicographic keys for packed words, -1 for long
const topLex2 = [];
const topKey = [];   // packed chunks for packed words, 0 for long
const topKey2 = [];
const topLen = [];
const topWord = [];  // materialised word for long words (or decoded cache)

function wordOf(idx) {
  if (topWord[idx] === null) {
    topWord[idx] = decode(topKey[idx], topKey2[idx], topLen[idx]);
  }
  return topWord[idx];
}

// Is the candidate strictly better than the current winner at idx?
// word is non-null only for long (Map) candidates.
function better(count, lex, lex2, key, key2, len, word, idx) {
  if (count !== topCount[idx]) return count > topCount[idx];
  if (word === null && topLex[idx] >= 0) {
    if (lex !== topLex[idx]) return lex < topLex[idx];
    return lex2 < topLex2[idx];
  }
  const candWord = word === null ? decode(key, key2, len) : word;
  return candWord < wordOf(idx);
}

function consider(count, lex, lex2, key, key2, len, word) {
  const size = topCount.length;
  if (size === 10 && !better(count, lex, lex2, key, key2, len, word, 9)) return;
  let pos = size < 10 ? size : 9;
  while (pos > 0 && better(count, lex, lex2, key, key2, len, word, pos - 1)) pos--;
  const last = size < 10 ? size : 9;
  for (let k = last; k > pos; k--) {
    topCount[k] = topCount[k - 1];
    topLex[k] = topLex[k - 1];
    topLex2[k] = topLex2[k - 1];
    topKey[k] = topKey[k - 1];
    topKey2[k] = topKey2[k - 1];
    topLen[k] = topLen[k - 1];
    topWord[k] = topWord[k - 1];
  }
  topCount[pos] = count;
  topLex[pos] = lex;
  topLex2[pos] = lex2;
  topKey[pos] = key;
  topKey2[pos] = key2;
  topLen[pos] = len;
  topWord[pos] = word;
}

for (let d = 0; d < distinct; d++) {
  const slot = slotList[d];
  const count = counts[slot];
  if (topCount.length === 10 && count < topCount[9]) continue;
  const key = keys[slot];
  const key2 = keys2[slot];
  const len = slotLen[d];
  const len1 = len < 10 ? len : 10;
  const lex = (key - POW32[len1]) * POW32[10 - len1];
  const lex2 = len > 10 ? (key2 - POW32[len - 10]) * POW32[20 - len] : 0;
  if (topCount.length === 10 && count === topCount[9] && topLex[9] >= 0 &&
      (lex > topLex[9] || (lex === topLex[9] && lex2 > topLex2[9]))) continue;
  consider(count, lex, lex2, key, key2, len, null);
}
for (const [word, count] of longWords) {
  if (topCount.length === 10 && count < topCount[9]) continue;
  consider(count, -1, 0, 0, 0, word.length, word);
}

let out = '';
for (let k = 0; k < topCount.length; k++) {
  out += wordOf(k) + ' ' + topCount[k] + '\n';
}
try {
  writeFileSync('/output/' + id + '.out', out);
} catch (err) {
  mkdirSync('/output', { recursive: true });
  writeFileSync('/output/' + id + '.out', out);
}
