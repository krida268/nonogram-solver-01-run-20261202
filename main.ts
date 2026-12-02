// Deterministic nonogram solver: exact DP line solving, probing, and
// backtracking search with arrangement branching, lookahead cell choice and
// deterministic restarts. Work is budgeted by counted DP operations, never
// by the clock, so two runs agree byte for byte.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Global work budget in DP-cell units (calibrated so the whole set runs
// well inside the 60 s wall on a slower sandbox CPU).
const GLOBAL_WORK = 1100000000;

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const head = lines[0].trim().split(/\s+/).map(Number);
  const width = head[0];
  const height = head[1];
  const clue = (l) => {
    const t = l.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

// Build the automaton for one line clue. States: (block j, run r) for
// r = 0..clue[j], plus a final state (k, 0). Transitions on empty/filled.
function buildLine(clue, n) {
  const k = clue.length;
  const offsets = [];
  let S = 0;
  for (let j = 0; j < k; j++) {
    offsets.push(S);
    S += clue[j] + 1;
  }
  const finalState = S;
  S += 1;
  const transE = new Int32Array(S).fill(-1);
  const transF = new Int32Array(S).fill(-1);
  const accept = new Uint8Array(S);
  for (let j = 0; j < k; j++) {
    const o = offsets[j];
    const L = clue[j];
    transE[o] = o; // (j,0) on empty stays
    transF[o] = o + 1; // (j,0) on filled starts the block
    for (let r = 1; r < L; r++) transF[o + r] = o + r + 1;
    transE[o + L] = j + 1 < k ? offsets[j + 1] : finalState; // block done, separator
  }
  transE[finalState] = finalState;
  accept[finalState] = 1;
  if (k > 0) accept[offsets[k - 1] + clue[k - 1]] = 1; // last block ends at n
  const start = k > 0 ? offsets[0] : finalState;
  return { clue, n, k, S, transE, transF, accept, start };
}

// Scratch buffers reused across lines (max n = 70, max states ~ 72).
const MAXN = 80;
const MAXS = 96;
const fwdB = new Int32Array((MAXN + 1) * MAXS);
const bwdB = new Int32Array((MAXN + 1) * MAXS);
let dpGen = 0;
const fwdC = new Float64Array((MAXN + 1) * MAXS);
const bwdC = new Float64Array((MAXN + 1) * MAXS);
const logSF = new Float64Array(MAXN + 1);
const logSB = new Float64Array(MAXN + 1);
const lineCells = new Uint8Array(MAXN);
const forcedPos = new Int32Array(MAXN);
const forcedVal = new Uint8Array(MAXN);
// Active-state lists: fwdList[i] holds states reachable at position i.
const fwdList = new Int32Array((MAXN + 1) * MAXS);
const fwdCnt = new Int32Array(MAXN + 1);
const bwdList = new Int32Array((MAXN + 1) * MAXS);
const bwdCnt = new Int32Array(MAXN + 1);
const seenStamp = new Int32Array(MAXS);
let stampGen = 0;

// Boolean line solve. cells: Uint8Array of UNKNOWN/FILLED/EMPTY, length n.
// Returns -1 on contradiction, else count of forced cells written to
// forcedPos/forcedVal (positions where the cell is still UNKNOWN).
function lineSolve(line, cells) {
  const n = line.n;
  const S = line.S;
  const transE = line.transE;
  const transF = line.transF;
  const gen = ++dpGen;
  fwdB[line.start] = gen;
  fwdList[0] = line.start;
  fwdCnt[0] = 1;
  for (let i = 0; i < n; i++) {
    const c = cells[i];
    const nb = (i + 1) * S;
    const listBase = i * MAXS;
    const nListBase = (i + 1) * MAXS;
    let cnt = 0;
    stampGen++;
    const fc = fwdCnt[i];
    for (let a = 0; a < fc; a++) {
      const s = fwdList[listBase + a];
      if (c !== FILLED) {
        const t = transE[s];
        if (t >= 0 && seenStamp[t] !== stampGen) {
          seenStamp[t] = stampGen;
          fwdB[nb + t] = gen;
          fwdList[nListBase + cnt++] = t;
        }
      }
      if (c !== EMPTY) {
        const t = transF[s];
        if (t >= 0 && seenStamp[t] !== stampGen) {
          seenStamp[t] = stampGen;
          fwdB[nb + t] = gen;
          fwdList[nListBase + cnt++] = t;
        }
      }
    }
    fwdCnt[i + 1] = cnt;
    if (cnt === 0) return -1;
  }
  const nbase = n * S;
  let bc = 0;
  for (let s = 0; s < S; s++) {
    if (line.accept[s] && fwdB[nbase + s] === gen) {
      bwdB[nbase + s] = gen;
      bwdList[n * MAXS + bc++] = s;
    }
  }
  bwdCnt[n] = bc;
  if (bc === 0) return -1;
  for (let i = n - 1; i >= 0; i--) {
    const c = cells[i];
    const base = i * S;
    const nb = (i + 1) * S;
    const listBase = i * MAXS;
    const fc = fwdCnt[i];
    let cnt = 0;
    for (let a = 0; a < fc; a++) {
      const s = fwdList[listBase + a];
      let ok = 0;
      if (c !== FILLED) {
        const t = transE[s];
        if (t >= 0 && bwdB[nb + t] === gen) ok = 1;
      }
      if (!ok && c !== EMPTY) {
        const t = transF[s];
        if (t >= 0 && bwdB[nb + t] === gen) ok = 1;
      }
      if (ok) {
        bwdB[base + s] = gen;
        bwdList[listBase + cnt++] = s;
      }
    }
    bwdCnt[i] = cnt;
  }
  if (bwdB[line.start] !== gen) return -1;
  let fc2 = 0;
  for (let i = 0; i < n; i++) {
    if (cells[i] !== UNKNOWN) continue;
    const nb = (i + 1) * S;
    const listBase = i * MAXS;
    const bcnt = bwdCnt[i];
    let canE = 0;
    let canF = 0;
    for (let a = 0; a < bcnt; a++) {
      const s = bwdList[listBase + a];
      if (!canE) {
        const t = transE[s];
        if (t >= 0 && bwdB[nb + t] === gen) canE = 1;
      }
      if (!canF) {
        const t = transF[s];
        if (t >= 0 && bwdB[nb + t] === gen) canF = 1;
      }
      if (canE && canF) break;
    }
    if (canF && !canE) {
      forcedPos[fc2] = i;
      forcedVal[fc2] = FILLED;
      fc2++;
    } else if (canE && !canF) {
      forcedPos[fc2] = i;
      forcedVal[fc2] = EMPTY;
      fc2++;
    }
  }
  return fc2;
}

// Counting line solve: fills ratioOut[i] = P(cell i filled) over all
// completions (uniform), returns log(total completions), or -Infinity on
// contradiction. Counts are rescaled per layer to stay in float range.
// Only reachable states are visited.
function lineCount(line, cells, ratioOut) {
  return lineCountGen(line, cells, null, ratioOut);
}

function lineCountGen(line, cells, odds, ratioOut) {
  const n = line.n;
  const S = line.S;
  const transE = line.transE;
  const transF = line.transF;
  fwdC.fill(0, 0, (n + 1) * S);
  bwdC.fill(0, 0, (n + 1) * S);
  fwdC[line.start] = 1;
  fwdList[0] = line.start;
  fwdCnt[0] = 1;
  logSF[0] = 0;
  for (let i = 0; i < n; i++) {
    const c = cells[i];
    const base = i * S;
    const nb = (i + 1) * S;
    const listBase = i * MAXS;
    const nListBase = (i + 1) * MAXS;
    let cnt = 0;
    stampGen++;
    const w = odds ? odds[i] : 1;
    const fc = fwdCnt[i];
    for (let a = 0; a < fc; a++) {
      const s = fwdList[listBase + a];
      const v = fwdC[base + s];
      if (c !== FILLED) {
        const t = transE[s];
        if (t >= 0) {
          if (seenStamp[t] !== stampGen) {
            seenStamp[t] = stampGen;
            fwdList[nListBase + cnt++] = t;
          }
          fwdC[nb + t] += v;
        }
      }
      if (c !== EMPTY) {
        const t = transF[s];
        if (t >= 0) {
          if (seenStamp[t] !== stampGen) {
            seenStamp[t] = stampGen;
            fwdList[nListBase + cnt++] = t;
          }
          fwdC[nb + t] += v * w;
        }
      }
    }
    fwdCnt[i + 1] = cnt;
    if (cnt === 0) return -Infinity;
    let mx = 0;
    for (let a = 0; a < cnt; a++) {
      const v = fwdC[nb + fwdList[nListBase + a]];
      if (v > mx) mx = v;
    }
    if (mx === 0) return -Infinity;
    const inv = 1 / mx;
    for (let a = 0; a < cnt; a++) fwdC[nb + fwdList[nListBase + a]] *= inv;
    logSF[i + 1] = logSF[i] + Math.log(mx);
  }
  const nbase = n * S;
  let bc = 0;
  for (let a = 0; a < fwdCnt[n]; a++) {
    const s = fwdList[n * MAXS + a];
    if (line.accept[s]) {
      bwdC[nbase + s] = 1;
      bwdList[n * MAXS + bc++] = s;
    }
  }
  bwdCnt[n] = bc;
  if (bc === 0) return -Infinity;
  logSB[n] = 0;
  for (let i = n - 1; i >= 0; i--) {
    const c = cells[i];
    const base = i * S;
    const nb = (i + 1) * S;
    const listBase = i * MAXS;
    const w = odds ? odds[i] : 1;
    let cnt = 0;
    let mx = 0;
    const fc = fwdCnt[i];
    for (let a = 0; a < fc; a++) {
      const s = fwdList[listBase + a];
      let v = 0;
      if (c !== FILLED) {
        const t = transE[s];
        if (t >= 0) v += bwdC[nb + t];
      }
      if (c !== EMPTY) {
        const t = transF[s];
        if (t >= 0) v += bwdC[nb + t] * w;
      }
      if (v > 0) {
        bwdC[base + s] = v;
        bwdList[listBase + cnt++] = s;
        if (v > mx) mx = v;
      }
    }
    bwdCnt[i] = cnt;
    if (cnt === 0) return -Infinity;
    const inv = 1 / mx;
    for (let a = 0; a < cnt; a++) bwdC[base + bwdList[listBase + a]] *= inv;
    logSB[i] = logSB[i + 1] + Math.log(mx);
  }
  let tot = 0;
  for (let a = 0; a < fwdCnt[n]; a++) {
    const s = fwdList[n * MAXS + a];
    if (line.accept[s]) tot += fwdC[nbase + s];
  }
  if (tot === 0) return -Infinity;
  const logTotal = Math.log(tot) + logSF[n];
  for (let i = 0; i < n; i++) {
    const base = i * S;
    const nb = (i + 1) * S;
    const listBase = i * MAXS;
    const w = odds ? odds[i] : 1;
    let num = 0;
    let den = 0;
    for (let a = 0; a < bwdCnt[i]; a++) {
      const s = bwdList[listBase + a];
      const f = fwdC[base + s];
      den += f * bwdC[base + s];
      const t = transF[s];
      if (t >= 0) num += f * bwdC[nb + t] * w;
    }
    let r = den > 0 ? (num / den) * Math.exp(logSB[i + 1] - logSB[i]) : 0;
    if (r < 0) r = 0;
    if (r > 1) r = 1;
    ratioOut[i] = r;
  }
  return logTotal;
}

// Weighted counting DP for belief propagation: filled transitions are
// weighted by odds[i] (the other dimension's message for cell i), empty
// transitions by 1. Fills ratioOut with posterior filled probabilities.
function lineCountW(line, cells, odds, ratioOut) {
  return lineCountGen(line, cells, odds, ratioOut) === -Infinity ? -Infinity : 0;
}

// Enumerate completions of a line (full assignments consistent with cells),
// at most `limit` of them. Returns array of Uint8Array(n) or null if more
// than limit exist. Uses the boolean DP feasibility tables.
function enumerateLine(line, cells, limit) {
  const n = line.n;
  const S = line.S;
  const fc = lineSolve(line, cells);
  if (fc < 0) return [];
  const gen = dpGen;
  const out = [];
  const cur = new Uint8Array(n);
  const transE = line.transE;
  const transF = line.transF;
  let overflow = false;
  const walk = (i, s) => {
    if (overflow) return;
    if (i === n) {
      if (line.accept[s]) {
        if (out.length >= limit) {
          overflow = true;
          return;
        }
        out.push(Uint8Array.from(cur));
      }
      return;
    }
    const c = cells[i];
    const nb = (i + 1) * S;
    if (c !== EMPTY) {
      const t = transF[s];
      if (t >= 0 && bwdB[nb + t] === gen) {
        cur[i] = FILLED;
        walk(i + 1, t);
      }
    }
    if (overflow) return;
    if (c !== FILLED) {
      const t = transE[s];
      if (t >= 0 && bwdB[nb + t] === gen) {
        cur[i] = EMPTY;
        walk(i + 1, t);
      }
    }
  };
  walk(0, line.start);
  return overflow ? null : out;
}

// Deterministic PRNG (xoshiro128** core on 32-bit words), seeded only from
// puzzle content and the restart index.
function makeRng(seedWords) {
  let s0 = seedWords[0] >>> 0;
  let s1 = seedWords[1] >>> 0;
  let s2 = seedWords[2] >>> 0;
  let s3 = seedWords[3] >>> 0;
  const rotl = (x, k) => ((x << k) | (x >>> (32 - k))) >>> 0;
  return function next() {
    const result = rotl(Math.imul(s1, 5) >>> 0, 7);
    const out = Math.imul(result, 9) >>> 0;
    const t = (s1 << 9) >>> 0;
    s2 = (s2 ^ s0) >>> 0;
    s3 = (s3 ^ s1) >>> 0;
    s1 = (s1 ^ s2) >>> 0;
    s0 = (s0 ^ s3) >>> 0;
    s2 = (s2 ^ t) >>> 0;
    s3 = rotl(s3, 11);
    return out / 4294967296;
  };
}

function puzzleSeed(puzzle, restart) {
  let h1 = 2166136261 >>> 0;
  let h2 = 4242424242 >>> 0;
  const mix = (v) => {
    h1 = Math.imul(h1 ^ (v + 1), 16777619) >>> 0;
    h2 = Math.imul(h2 ^ (v + 7), 2654435761) >>> 0;
  };
  mix(puzzle.width);
  mix(puzzle.height);
  for (const c of puzzle.rows) {
    mix(c.length + 100);
    for (const v of c) mix(v);
  }
  for (const c of puzzle.cols) {
    mix(c.length + 200);
    for (const v of c) mix(v);
  }
  mix(restart + 1000);
  return [h1, h2, (h1 ^ 0x9e3779b9) >>> 0, (h2 ^ 0x85ebca6b) >>> 0];
}

const SOLVED = 1;
const FAILED = 0;
const ABORT = -1;

class Solver {
  constructor(puzzle, workBudget, salt = 0) {
    this.puzzle = puzzle;
    this.salt = salt;
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.rowLines = puzzle.rows.map((c) => buildLine(c, this.W));
    this.colLines = puzzle.cols.map((c) => buildLine(c, this.H));
    this.grid = new Int8Array(this.W * this.H);
    this.trail = new Int32Array(this.W * this.H + 8);
    this.trailLen = 0;
    this.unknown = this.W * this.H;
    this.work = 0;
    this.budget = workBudget;
    this.globalBudget = workBudget;
    this.timedOut = false;
    this.bpEvery = 12;
    this.bpIters = 2;
    this.queue = [];
    this.inQ = new Uint8Array(this.W + this.H);
    this.qHead = 0;
    this.lineLog = new Float64Array(this.W + this.H);
    this.lineRatio = [];
    for (let i = 0; i < this.W + this.H; i++) this.lineRatio.push(new Float64Array(MAXN));
    // Counting cache keyed by a hash of the line's cells.
    this.cacheHash1 = new Int32Array(this.W + this.H);
    this.cacheHash2 = new Int32Array(this.W + this.H);
    this.cacheValid = new Uint8Array(this.W + this.H);
    this.nodes = 0;
    this.nodeLimit = Infinity;
    this.restartNodes = 0;
    this.activity = new Float64Array(this.W * this.H);
    this.phase = new Int8Array(this.W * this.H);
    this.bpActive = false;
    this.bpAge = 0;
    this.mR = new Float64Array(this.W * this.H);
    this.mC = new Float64Array(this.W * this.H);
    this.bpP = new Float64Array(this.W * this.H);
    this.bpPost = new Float64Array(MAXN);
    this.bpOdds = new Float64Array(MAXN);
    this.rng = makeRng(puzzleSeed(puzzle, 0));
    this.restart = 0;
    this.rootTrail = 0;
    this.bestUnknown = this.unknown;
    this.bestGrid = null;
  }

  enqueue(lineId) {
    if (!this.inQ[lineId]) {
      this.inQ[lineId] = 1;
      this.queue.push(lineId);
    }
  }

  clearQueue() {
    this.queue.length = 0;
    this.qHead = 0;
    this.inQ.fill(0);
  }

  setCell(id, v) {
    this.grid[id] = v;
    this.trail[this.trailLen++] = id;
    this.unknown--;
    const y = (id / this.W) | 0;
    const x = id - y * this.W;
    this.enqueue(y);
    this.enqueue(this.H + x);
  }

  undo(to) {
    while (this.trailLen > to) {
      const id = this.trail[--this.trailLen];
      this.phase[id] = this.grid[id]; // phase saving for restarts
      this.grid[id] = UNKNOWN;
      this.unknown++;
    }
  }

  extractRow(y) {
    const W = this.W;
    const base = y * W;
    for (let x = 0; x < W; x++) lineCells[x] = this.grid[base + x];
  }

  extractCol(x) {
    const W = this.W;
    for (let y = 0; y < this.H; y++) lineCells[y] = this.grid[y * W + x];
  }

  // Propagate line solving to a fixed point. Returns false on contradiction
  // (or budget exhaustion, with this.timedOut set).
  propagate() {
    const H = this.H;
    const W = this.W;
    while (this.qHead < this.queue.length) {
      const lineId = this.queue[this.qHead++];
      this.inQ[lineId] = 0;
      let line;
      if (lineId < H) {
        line = this.rowLines[lineId];
        this.extractRow(lineId);
      } else {
        line = this.colLines[lineId - H];
        this.extractCol(lineId - H);
      }
      this.work += line.n * line.S;
      if (this.work > this.budget) {
        this.timedOut = true;
        return false;
      }
      const fc = lineSolve(line, lineCells);
      if (fc < 0) return false;
      for (let i = 0; i < fc; i++) {
        const p = forcedPos[i];
        const v = forcedVal[i];
        const id = lineId < H ? lineId * W + p : p * W + (lineId - H);
        if (this.grid[id] === UNKNOWN) this.setCell(id, v);
      }
    }
    this.clearQueue();
    return true;
  }

  resetQueueAll() {
    this.clearQueue();
    for (let i = 0; i < this.H + this.W; i++) this.enqueue(i);
  }

  hashCells(n) {
    let h1 = 0;
    let h2 = 0;
    for (let i = 0; i < n; i++) {
      const v = lineCells[i] + 1;
      h1 = (Math.imul(h1, 31) + v * (i + 3)) | 0;
      h2 = (Math.imul(h2, 131) + v * (i + 11)) | 0;
    }
    return [h1, h2];
  }

  // Counting DP for every line, cached by cell hash. False on contradiction.
  computeCounts() {
    const H = this.H;
    const W = this.W;
    for (let y = 0; y < H; y++) {
      this.extractRow(y);
      const [h1, h2] = this.hashCells(W);
      if (this.cacheValid[y] && this.cacheHash1[y] === h1 && this.cacheHash2[y] === h2) continue;
      this.work += this.rowLines[y].n * this.rowLines[y].S * 2;
      const lt = lineCount(this.rowLines[y], lineCells, this.lineRatio[y]);
      if (lt === -Infinity) return false;
      this.lineLog[y] = lt;
      this.cacheHash1[y] = h1;
      this.cacheHash2[y] = h2;
      this.cacheValid[y] = 1;
    }
    for (let x = 0; x < W; x++) {
      this.extractCol(x);
      const [h1, h2] = this.hashCells(H);
      const li = H + x;
      if (this.cacheValid[li] && this.cacheHash1[li] === h1 && this.cacheHash2[li] === h2) continue;
      this.work += this.colLines[x].n * this.colLines[x].S * 2;
      const lt = lineCount(this.colLines[x], lineCells, this.lineRatio[li]);
      if (lt === -Infinity) return false;
      this.lineLog[li] = lt;
      this.cacheHash1[li] = h1;
      this.cacheHash2[li] = h2;
      this.cacheValid[li] = 1;
    }
    return true;
  }

  lineUnknownCount(lineId) {
    let c = 0;
    if (lineId < this.H) {
      const base = lineId * this.W;
      for (let x = 0; x < this.W; x++) if (this.grid[base + x] === UNKNOWN) c++;
    } else {
      const x = lineId - this.H;
      for (let y = 0; y < this.H; y++) if (this.grid[y * this.W + x] === UNKNOWN) c++;
    }
    return c;
  }

  // Combined filled-probability estimate for a cell from its row and column
  // DP ratios (naive-Bayes combination).
  cellProb(x, y) {
    const rR = this.lineRatio[y][x];
    const rC = this.lineRatio[this.H + x][y];
    const a = rR * rC;
    const b = (1 - rR) * (1 - rC);
    const d = a + b;
    return d > 0 ? a / d : 0.5;
  }

  probOf(x, y) {
    return this.bpActive ? this.bpP[y * this.W + x] : this.cellProb(x, y);
  }

  // Belief propagation between row and column line constraints: each line's
  // weighted DP turns the other dimension's messages into extrinsic
  // messages back. Warm-started across calls; damped updates.
  computeBP(iters) {
    const W = this.W;
    const H = this.H;
    if (!this.bpActive) {
      if (!this.computeCounts()) return false;
      for (let y = 0; y < H; y++) {
        for (let x = 0; x < W; x++) {
          this.mR[y * W + x] = this.lineRatio[y][x];
          this.mC[y * W + x] = this.lineRatio[H + x][y];
        }
      }
      this.bpActive = true;
    }
    const clampP = (v) => (v < 1e-6 ? 1e-6 : v > 1 - 1e-6 ? 1 - 1e-6 : v);
    for (let it = 0; it < iters; it++) {
      for (let y = 0; y < H; y++) {
        this.extractRow(y);
        for (let x = 0; x < W; x++) {
          const m = clampP(this.mC[y * W + x]);
          this.bpOdds[x] = m / (1 - m);
        }
        this.work += this.rowLines[y].n * this.rowLines[y].S * 2;
        if (lineCountW(this.rowLines[y], lineCells, this.bpOdds, this.bpPost) === -Infinity) return false;
        for (let x = 0; x < W; x++) {
          const id = y * W + x;
          if (this.grid[id] !== UNKNOWN) continue;
          const r = clampP(this.bpPost[x]);
          const o = r / (1 - r) / this.bpOdds[x];
          const nm = o / (1 + o);
          this.mR[id] = 0.5 * this.mR[id] + 0.5 * nm;
        }
      }
      for (let x = 0; x < W; x++) {
        this.extractCol(x);
        for (let y = 0; y < H; y++) {
          const m = clampP(this.mR[y * W + x]);
          this.bpOdds[y] = m / (1 - m);
        }
        this.work += this.colLines[x].n * this.colLines[x].S * 2;
        if (lineCountW(this.colLines[x], lineCells, this.bpOdds, this.bpPost) === -Infinity) return false;
        for (let y = 0; y < H; y++) {
          const id = y * W + x;
          if (this.grid[id] !== UNKNOWN) continue;
          const r = clampP(this.bpPost[y]);
          const o = r / (1 - r) / this.bpOdds[y];
          const nm = o / (1 + o);
          this.mC[id] = 0.5 * this.mC[id] + 0.5 * nm;
        }
      }
    }
    for (let id = 0; id < W * H; id++) {
      const a = this.mR[id];
      const b = this.mC[id];
      const num = a * b;
      const den = num + (1 - a) * (1 - b);
      this.bpP[id] = den > 0 ? num / den : 0.5;
    }
    this.bpAge = 0;
    return true;
  }

  // One probing round over candidate cells (most constrained lines first).
  // Returns 2 if it fixed cells, 1 if no change, 0 contradiction, -1 budget.
  probe(candidateLimit) {
    const H = this.H;
    const W = this.W;
    if (!this.computeCounts()) return 0;
    const order = [];
    for (let i = 0; i < H + W; i++) if (this.lineUnknownCount(i) > 0) order.push(i);
    order.sort((a, b) => this.lineLog[a] - this.lineLog[b] || a - b);
    const seen = new Uint8Array(W * H);
    const candidates = [];
    for (const lineId of order) {
      if (candidates.length >= candidateLimit) break;
      if (lineId < H) {
        const base = lineId * W;
        for (let x = 0; x < W; x++) {
          const id = base + x;
          if (this.grid[id] === UNKNOWN && !seen[id]) {
            seen[id] = 1;
            candidates.push(id);
          }
        }
      } else {
        const x = lineId - H;
        for (let y = 0; y < H; y++) {
          const id = y * W + x;
          if (this.grid[id] === UNKNOWN && !seen[id]) {
            seen[id] = 1;
            candidates.push(id);
          }
        }
      }
    }
    let changed = false;
    for (const id of candidates) {
      if (this.work > this.budget) return -1;
      if (this.grid[id] !== UNKNOWN) continue;
      const tr = this.trialCell(id);
      if (tr === null) return this.timedOut ? -1 : 0;
      const { okF, implF, implFvals, okE, implE, implEvals } = tr;
      if (!okF && !okE) return 0;
      this.clearQueue();
      if (!okF) {
        this.setCell(id, EMPTY);
        if (!this.propagate()) return this.timedOut ? -1 : 0;
        changed = true;
        continue;
      }
      if (!okE) {
        this.setCell(id, FILLED);
        if (!this.propagate()) return this.timedOut ? -1 : 0;
        changed = true;
        continue;
      }
      let applied = false;
      for (let t = 0; t < implE.length; t++) {
        const c = implE[t];
        if (c === id || this.grid[c] !== UNKNOWN) continue;
        if (implFvals.get(c) === implEvals[t]) {
          this.setCell(c, implEvals[t]);
          applied = true;
        }
      }
      if (applied) {
        changed = true;
        if (!this.propagate()) return this.timedOut ? -1 : 0;
      }
      if (this.unknown === 0) break;
    }
    return changed ? 2 : 1;
  }

  // Trial a cell both ways under propagation; returns implication data or
  // null on budget exhaustion. Grid is restored on return.
  trialCell(id) {
    let cp = this.trailLen;
    this.clearQueue();
    this.setCell(id, FILLED);
    const okF = this.propagate();
    let implF = null;
    let implFvals = null;
    if (okF) {
      implF = [];
      implFvals = new Map();
      for (let t = cp; t < this.trailLen; t++) {
        implF.push(this.trail[t]);
        implFvals.set(this.trail[t], this.grid[this.trail[t]]);
      }
    }
    this.undo(cp);
    if (this.timedOut) return null;
    cp = this.trailLen;
    this.clearQueue();
    this.setCell(id, EMPTY);
    const okE = this.propagate();
    let implE = null;
    let implEvals = null;
    if (okE) {
      implE = [];
      implEvals = [];
      for (let t = cp; t < this.trailLen; t++) {
        implE.push(this.trail[t]);
        implEvals.push(this.grid[this.trail[t]]);
      }
    }
    this.undo(cp);
    if (this.timedOut) return null;
    return { okF, implF, implFvals, okE, implE, implEvals };
  }

  // Branch on the most confident unknown cell (combined row/column DP
  // probability farthest from a coin toss), majority value first. Only
  // when even the best confidence is low does it spend work probing the
  // top candidates. Returns {fixed:true} when probing fixed something,
  // {id, firstVal} for a branching cell, or null on contradiction.
  chooseBranch() {
    const H = this.H;
    const W = this.W;
    const cands = [];
    for (let y = 0; y < H; y++) {
      const base = y * W;
      for (let x = 0; x < W; x++) {
        const id = base + x;
        if (this.grid[id] !== UNKNOWN) continue;
        const p = this.probOf(x, y);
        const conf = Math.abs(2 * p - 1);
        const score = conf + Math.min(this.activity[id], 30) * 0.008;
        cands.push({ id, x, y, p, conf, score });
      }
    }
    if (cands.length === 0) return null;
    cands.sort((a, b) => b.score - a.score || a.id - b.id);
    const topK = cands.slice(0, Math.min(5, cands.length));
    if (topK[0].conf < 0.4) {
      // Low-confidence decision: probe the top candidate before branching.
      const cand = topK[0];
      const tr = this.trialCell(cand.id);
      if (tr === null) return null;
      if (!tr.okF && !tr.okE) return null;
      if (!tr.okF || !tr.okE) {
        this.clearQueue();
        this.setCell(cand.id, tr.okF ? FILLED : EMPTY);
        return { fixed: true };
      }
      let applied = false;
      this.clearQueue();
      for (let t = 0; t < tr.implE.length; t++) {
        const c = tr.implE[t];
        if (c === cand.id || this.grid[c] !== UNKNOWN) continue;
        if (tr.implFvals.get(c) === tr.implEvals[t]) {
          this.setCell(c, tr.implEvals[t]);
          applied = true;
        }
      }
      if (applied) return { fixed: true };
    }
    let pick = topK[0];
    if (this.restart > 0 && topK.length > 1) {
      let totalW = 0;
      for (const c of topK) totalW += 0.1 + c.conf;
      let r = this.rng() * totalW;
      for (const c of topK) {
        r -= 0.1 + c.conf;
        if (r <= 0) {
          pick = c;
          break;
        }
      }
    }
    let firstVal;
    if (this.restart > 0 && this.phase[pick.id] !== UNKNOWN) {
      firstVal = this.phase[pick.id];
    } else {
      firstVal = pick.p >= 0.5 ? FILLED : EMPTY;
    }
    if (this.restart > 0 && this.rng() < 0.05) {
      firstVal = firstVal === FILLED ? EMPTY : FILLED;
    }
    return { id: pick.id, firstVal };
  }

  // Depth-first search with a discrepancy budget: taking the heuristic's
  // preferred value costs 0, the other value costs 1. Iterating the budget
  // upward explores descents near the greedy path first.
  dfs(depth, discLeft) {
    if (this.work > this.budget) {
      this.timedOut = true;
      return ABORT;
    }
    this.nodes++;
    this.restartNodes++;
    if (this.restartNodes > this.nodeLimit) return ABORT;
    const cp = this.trailLen;
    for (;;) {
      if (!this.propagate()) {
        this.undo(cp);
        return this.timedOut ? ABORT : FAILED;
      }
      if (this.unknown === 0) return SOLVED;
      if (this.unknown < this.bestUnknown) {
        this.bestUnknown = this.unknown;
        this.bestGrid = Int8Array.from(this.grid);
      }
      if (!this.computeCounts()) {
        this.undo(cp);
        return FAILED;
      }
      if (this.unknown <= 400) {
        // Endgame: strong probing closes small remainders that the
        // discrepancy-limited descent keeps missing.
        const r = this.probe(200);
        if (r === 0) {
          this.undo(cp);
          return FAILED;
        }
        if (r === -1) {
          this.undo(cp);
          return ABORT;
        }
        if (r === 2) continue;
        break;
      }
      if (this.bpActive && ++this.bpAge >= this.bpEvery) {
        if (!this.computeBP(this.bpIters)) {
          this.undo(cp);
          return FAILED;
        }
      }
      break;
    }
    // Arrangement branching when some line has few completions.
    let bestLine = -1;
    let bestLog = Infinity;
    for (let i = 0; i < this.H + this.W; i++) {
      if (this.lineUnknownCount(i) === 0) continue;
      if (this.lineLog[i] < bestLog) {
        bestLog = this.lineLog[i];
        bestLine = i;
      }
    }
    const ARR_LIMIT = this.unknown <= 400 ? 1024 : 160;
    if (bestLine >= 0 && bestLog <= Math.log(ARR_LIMIT)) {
      const H = this.H;
      const W = this.W;
      const isRow = bestLine < H;
      const line = isRow ? this.rowLines[bestLine] : this.colLines[bestLine - H];
      if (isRow) this.extractRow(bestLine);
      else this.extractCol(bestLine - H);
      const cellsCopy = Uint8Array.from(lineCells.subarray(0, line.n));
      const arrangements = enumerateLine(line, cellsCopy, ARR_LIMIT);
      if (arrangements !== null && arrangements.length > 0) {
        const scored = arrangements.map((arr) => {
          let sc = 0;
          for (let p = 0; p < line.n; p++) {
            if (cellsCopy[p] !== UNKNOWN) continue;
            const x = isRow ? p : bestLine - H;
            const y = isRow ? bestLine : p;
            const pr = this.probOf(x, y);
            sc += Math.log(Math.max(arr[p] === FILLED ? pr : 1 - pr, 1e-9));
          }
          return { arr, sc };
        });
        scored.sort((a, b) => b.sc - a.sc);
        for (let ai = 0; ai < scored.length; ai++) {
          const cost = ai === 0 ? 0 : 1;
          if (cost > discLeft) break;
          const { arr } = scored[ai];
          const cp2 = this.trailLen;
          this.clearQueue();
          for (let p = 0; p < line.n; p++) {
            if (cellsCopy[p] !== UNKNOWN) continue;
            const id = isRow ? bestLine * W + p : p * W + (bestLine - H);
            if (this.grid[id] === UNKNOWN) this.setCell(id, arr[p]);
          }
          const r = this.dfs(depth + 1, discLeft - cost);
          if (r === SOLVED) return SOLVED;
          this.undo(cp2);
          if (r === ABORT) {
            this.undo(cp);
            return ABORT;
          }
        }
        this.undo(cp);
        return FAILED;
      }
    }
    // Cell branching with lookahead choice.
    const choice = this.chooseBranch();
    if (choice === null) {
      this.undo(cp);
      return this.timedOut ? ABORT : FAILED;
    }
    if (choice.fixed) {
      const r = this.dfs(depth + 1, discLeft);
      if (r === SOLVED) return SOLVED;
      this.undo(cp);
      return r;
    }
    const values = [choice.firstVal, choice.firstVal === FILLED ? EMPTY : FILLED];
    for (let vi = 0; vi < 2; vi++) {
      if (vi > discLeft) break;
      const cp2 = this.trailLen;
      this.clearQueue();
      this.setCell(choice.id, values[vi]);
      const r = this.dfs(depth + 1, discLeft - vi);
      if (r === SOLVED) return SOLVED;
      this.undo(cp2);
      if (r === ABORT) {
        this.undo(cp);
        return ABORT;
      }
    }
    this.activity[choice.id] += 1;
    this.undo(cp);
    return FAILED;
  }

  solve() {
    this.resetQueueAll();
    if (!this.propagate()) return false;
    if (this.unknown === 0) return true;
    const large = this.W * this.H > 2600;
    // Root probing while it keeps paying off. Small and mid puzzles get
    // full probing rounds (they cascade to near-solved); large ones probe
    // only the most constrained lines' cells under a tight work cap.
    const probeCap = large ? 500 : 100000;
    const probeWorkCap = large ? 0.12 : 0.5;
    const gainMin = large ? 0.015 : 0.004;
    for (let round = 0; round < 6; round++) {
      if (this.work > this.budget * probeWorkCap) break;
      const before = this.unknown;
      const r = this.probe(probeCap);
      if (r === 0) return false;
      if (r === -1) break;
      if (this.unknown === 0) return true;
      const gained = before - this.unknown;
      if (gained < Math.max(2, before * gainMin)) break;
    }
    this.rootTrail = this.trailLen;
    this.bestUnknown = this.unknown;
    this.bestGrid = Int8Array.from(this.grid);
    if (!large) {
      this.restart = 0;
      this.nodeLimit = Infinity;
      this.clearQueue();
      if (this.dfs(0, 1000000) === SOLVED) return true;
      this.undo(this.rootTrail);
    } else {
      // Belief propagation gives the large tier a far more accurate
      // descent heuristic; limited-discrepancy iterations then explore
      // near that descent. BP behaviour is instance-sensitive, so the
      // budget is split across attempts with different BP refresh
      // regimes, phases and activity carried across attempts.
      const configs = [
        { every: 12, iters: 2 },
        { every: 8, iters: 3 },
        { every: 20, iters: 4 },
        { every: 6, iters: 2 },
        { every: 10, iters: 3 },
        { every: 16, iters: 3 },
      ];
      const discSchedule = [0, 1, 2, 3, 4, 6, 8, 11, 15, 20, 28, 40, 60, 1000000];
      let iter = 0;
      outer: for (const disc of discSchedule) {
        for (const cfg of configs) {
          if (this.work >= this.globalBudget) break outer;
          this.bpEvery = cfg.every;
          this.bpIters = cfg.iters;
          this.bpActive = false;
          if (!this.computeBP(4)) return false;
          // Low-discrepancy rounds run clean (no saved phases or random
          // picks) so each BP regime gets its own pure descent; phases
          // join from discrepancy 2 upward.
          this.restart = disc >= 2 ? 1 : 0;
          this.rng = makeRng(puzzleSeed(this.puzzle, iter + this.salt * 10007));
          this.nodeLimit = disc >= 1000000 ? Infinity : 60000;
          this.restartNodes = 0;
          this.clearQueue();
          const r = this.dfs(0, disc);
          if (r === SOLVED) return true;
          this.undo(this.rootTrail);
          iter++;
          if (this.timedOut || this.work > this.budget) break outer;
        }
      }
    }
    // Fallback: the most-determined grid seen (valid format, scores 0).
    if (this.bestGrid) this.grid.set(this.bestGrid);
    return false;
  }

  solutionText() {
    const lines = [];
    for (let y = 0; y < this.H; y++) {
      let row = '';
      for (let x = 0; x < this.W; x++) {
        row += this.grid[y * this.W + x] === FILLED ? '#' : '.';
      }
      lines.push(row);
    }
    return lines.join('\n') + '\n';
  }
}

function main() {
  const ids = readdirSync(IN_DIR).sort();
  const jobs = [];
  for (const id of ids) {
    let puzzle;
    try {
      puzzle = parsePuzzle(readFileSync(join(IN_DIR, id, 'puzzle.txt'), 'utf8'));
    } catch {
      continue;
    }
    jobs.push({ id, puzzle, area: puzzle.width * puzzle.height });
  }
  // Easiest first. Each instance gets a tier base budget, capped so later
  // instances keep a minimum reserve; unused work flows forward.
  const baseOf = (area) => (area <= 800 ? 25000000 : area <= 2600 ? 260000000 : 340000000);
  const reserveOf = (area) => (area <= 800 ? 5000000 : area <= 2600 ? 70000000 : 90000000);
  const order = [...jobs].sort((a, b) => a.area - b.area);
  let remainingWork = GLOBAL_WORK;
  const results = new Map();
  for (let oi = 0; oi < order.length; oi++) {
    const job = order[oi];
    const laterReserve = order.slice(oi + 1).reduce((s, j) => s + reserveOf(j.area), 0);
    const share = Math.max(reserveOf(job.area), Math.min(baseOf(job.area), remainingWork - laterReserve));
    const solver = new Solver(job.puzzle, share);
    let solved = false;
    try {
      solved = solver.solve();
    } catch {
      solved = false;
    }
    remainingWork -= Math.min(solver.work, share);
    if (remainingWork < 0) remainingWork = 0;
    results.set(job.id, { solver, solved });
  }
  // Second passes: leftover work goes to unsolved instances with a
  // different search seed, so a regime that missed first time gets
  // another, differently-seeded attempt.
  for (let pass = 1; pass <= 2; pass++) {
    const unsolved = jobs.filter((j) => !results.get(j.id).solved);
    if (unsolved.length === 0 || remainingWork < 40000000) break;
    for (let ui = 0; ui < unsolved.length; ui++) {
      const job = unsolved[ui];
      const share = Math.floor(remainingWork / (unsolved.length - ui));
      if (share < 20000000) break;
      const solver = new Solver(job.puzzle, share, pass);
      let solved = false;
      try {
        solved = solver.solve();
      } catch {
        solved = false;
      }
      remainingWork -= Math.min(solver.work, share);
      if (remainingWork < 0) remainingWork = 0;
      if (solved) results.set(job.id, { solver, solved });
    }
  }
  for (const job of jobs) {
    const { solver } = results.get(job.id);
    mkdirSync(join(OUT_DIR, job.id), { recursive: true });
    writeFileSync(join(OUT_DIR, job.id, 'solution.txt'), solver.solutionText());
  }
}

main();
