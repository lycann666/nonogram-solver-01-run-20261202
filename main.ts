// Nonogram solver — written from scratch for make.fun nonogram-solver-01-run-20261202.
// Exact line solving by DP (prefix/suffix placement counts, capped at 1e5 so
// capped arithmetic stays exact in doubles), O(n*k) per line via prefix sums
// + range-add (difference array) for per-cell filled counts; queue-driven
// propagation to a fixed point; strong propagation by probing (placement
// intersection when the most-constrained line has few placements, single-cell
// probing otherwise); deterministic recursive search branching on the
// most-constrained line's placements (or its most balanced cell), majority
// value first. Node/probe budgets are by puzzle size, never by the clock, so
// two runs are byte-identical. Plain JavaScript, Node built-ins only.
// All DP scratch buffers are allocated once per puzzle (flat Int32Arrays),
// so a search node allocates almost nothing.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0, FILLED = 1, EMPTY = 2;
const CAP = 100000; // placement-count cap (counts only steer the search)

// Enumerate every placement of a line consistent with its known cells
// (full FILLED/EMPTY arrays), up to cap results.
function enumeratePlacements(cells, clues, cap) {
  const n = cells.length, k = clues.length;
  const out = [];
  const cur = new Int8Array(n).fill(EMPTY);
  const minLen = new Array(k + 1).fill(0);
  for (let j = k - 1; j >= 0; j--) minLen[j] = minLen[j + 1] + clues[j] + (j < k - 1 ? 1 : 0);
  function rec(pos, j) {
    if (out.length >= cap) return;
    if (j === k) {
      for (let t = pos; t < n; t++) if (cells[t] === FILLED) return;
      out.push(new Int8Array(cur));
      return;
    }
    const L = clues[j];
    const latest = n - minLen[j];
    for (let s = pos; s <= latest; s++) {
      let ok = true;
      for (let t = pos; t < s; t++) if (cells[t] === FILLED) { ok = false; break; }
      if (!ok) break; // a FILLED gap cell blocks every later start too
      for (let t = s; t < s + L; t++) if (cells[t] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      // The separator cell after the block must be empty-able (not FILLED).
      if (s + L < n && cells[s + L] === FILLED) continue;
      for (let t = s; t < s + L; t++) cur[t] = FILLED;
      rec(s + L + 1, j + 1);
      for (let t = s; t < s + L; t++) cur[t] = EMPTY;
      if (out.length >= cap) return;
    }
  }
  rec(0, 0);
  return out;
}

function parseClue(s) {
  s = s.trim();
  if (s === '0' || s === '') return [];
  return s.split(/\s+/).map(Number);
}

function parsePuzzle(text) {
  const lines = text.split('\n').filter((l) => l.trim() !== '');
  const [width, height] = lines[0].split(/\s+/).map(Number);
  const rowClues = [];
  for (let r = 0; r < height; r++) rowClues.push(parseClue(lines[1 + r]));
  const colClues = [];
  for (let c = 0; c < width; c++) colClues.push(parseClue(lines[1 + height + c]));
  return { width, height, rowClues, colClues };
}

function lineMatches(cells, n, clues) {
  const runs = [];
  let cur = 0;
  for (let i = 0; i < n; i++) {
    if (cells[i] === FILLED) cur++;
    else if (cur > 0) { runs.push(cur); cur = 0; }
  }
  if (cur > 0) runs.push(cur);
  if (runs.length !== clues.length) return false;
  for (let i = 0; i < runs.length; i++) if (runs[i] !== clues[i]) return false;
  return true;
}

function verifyGrid(grid, W, H, rowClues, colClues) {
  const line = new Int8Array(Math.max(W, H));
  for (let r = 0; r < H; r++) {
    for (let c = 0; c < W; c++) line[c] = grid[r * W + c];
    if (!lineMatches(line, W, rowClues[r])) return false;
  }
  for (let c = 0; c < W; c++) {
    for (let r = 0; r < H; r++) line[r] = grid[r * W + c];
    if (!lineMatches(line, H, colClues[c])) return false;
  }
  return true;
}

// ---- solver for one puzzle ----------------------------------------------
class Solver {
  constructor(W, H, rowClues, colClues, nodeLimit) {
    this.W = W; this.H = H;
    this.rowClues = rowClues; this.colClues = colClues;
    this.nodeLimit = nodeLimit;
    this.nodes = 0;
    this.exhausted = false;
    this.probeWork = 0;
    this.strongWork = 0;
    // Separate, small budget for per-node probing in propagateStrong; off
    // for large puzzles, where it burns seconds without forcing anything.
    this.strongLimit = W * H > 2500 ? 0 : 3000;
    // Deterministic work budget for probing (shared by full probing at the
    // root and the per-node probing in propagateStrong). Medium puzzles need
    // tens of thousands of probes to collapse; large ones stall after ~16k.
    this.probeLimit = W * H <= 900 ? 5000 : W * H <= 2500 ? 90000 : 40000;
    this.maxN = Math.max(W, H);
    let maxK = 0;
    for (const cl of rowClues) maxK = Math.max(maxK, cl.length);
    for (const cl of colClues) maxK = Math.max(maxK, cl.length);
    this.stride = maxK + 1;
    const sz = (this.maxN + 1) * this.stride;
    this.pref = new Int32Array(sz);
    this.suff = new Int32Array(sz);
    this.emptyPref = new Int32Array(this.maxN + 1);
    this.diff = new Float64Array(this.maxN + 1);
    this.filledWays = new Float64Array(this.maxN);
    this.emptyWays = new Float64Array(this.maxN);
    this.forced = new Int8Array(this.maxN);
    this.cntA = new Int32Array(this.maxN + 1);
    this.cntB = new Int32Array(this.maxN + 1);
    this.rowCells = new Int8Array(W);
    this.colCells = new Int8Array(H);
  }
  // Fill pref/suff scratch for one line; return total placements (0 = none).
  lineDP(cells, clues) {
    const n = cells.length, k = clues.length, st = this.stride;
    const pref = this.pref, suff = this.suff, ePref = this.emptyPref;
    pref.fill(0); // scratch is reused across lines: stale values would corrupt counts
    suff.fill(0);
    ePref[0] = 0;
    for (let i = 0; i < n; i++) ePref[i + 1] = ePref[i] + (cells[i] === EMPTY ? 1 : 0);
    for (let i = 0; i <= n; i++) pref[i * st] = 0;
    pref[0] = 1;
    for (let i = 1; i <= n; i++) pref[i * st] = cells[i - 1] !== FILLED ? pref[(i - 1) * st] : 0;
    for (let j = 1; j <= k; j++) {
      const L = clues[j - 1];
      for (let i = 1; i <= n; i++) {
        let v = cells[i - 1] !== FILLED ? pref[(i - 1) * st + j] : 0;
        if (i >= L && ePref[i] - ePref[i - L] === 0) {
          if (i - L === 0) { if (j === 1) v += 1; }
          else if (cells[i - L - 1] !== FILLED) v += pref[(i - L - 1) * st + j - 1];
        }
        pref[i * st + j] = v > CAP ? CAP : v;
      }
    }
    const total = pref[n * st + k];
    if (total === 0) return 0;
    for (let i = 0; i <= n; i++) suff[i * st + k] = 0;
    suff[n * st + k] = 1;
    for (let i = n - 1; i >= 0; i--) suff[i * st + k] = cells[i] !== FILLED ? suff[(i + 1) * st + k] : 0;
    for (let j = k - 1; j >= 0; j--) {
      const L = clues[j];
      for (let i = n - 1; i >= 0; i--) {
        let v = cells[i] !== FILLED ? suff[(i + 1) * st + j] : 0;
        if (i + L <= n && ePref[i + L] - ePref[i] === 0) {
          if (i + L === n) { if (j === k - 1) v += 1; }
          else if (cells[i + L] !== FILLED) v += suff[(i + L + 1) * st + j + 1];
        }
        suff[i * st + j] = v > CAP ? CAP : v;
      }
    }
    return total;
  }
  // Full line analysis into scratch: forced[], filledWays[], emptyWays[].
  // Returns total placements, or 0 on contradiction.
  analyzeLine(cells, clues) {
    const n = cells.length, k = clues.length, st = this.stride;
    const total = this.lineDP(cells, clues);
    if (total === 0) return 0;
    const pref = this.pref, suff = this.suff, ePref = this.emptyPref;
    const filledWays = this.filledWays, emptyWays = this.emptyWays, forced = this.forced;
    for (let p = 0; p < n; p++) {
      if (cells[p] === FILLED) { emptyWays[p] = 0; continue; }
      let s = 0;
      for (let j = 0; j <= k; j++) {
        const a = pref[p * st + j], b = suff[(p + 1) * st + j];
        if (a && b) { s += a * b; if (s > CAP) { s = CAP; break; } }
      }
      emptyWays[p] = s;
    }
    const diff = this.diff;
    for (let i = 0; i <= n; i++) diff[i] = 0;
    for (let b = 0; b < k; b++) {
      const L = clues[b];
      for (let s = 0; s + L <= n; s++) {
        if (ePref[s + L] - ePref[s] !== 0) continue;
        let before;
        if (s === 0) before = b === 0 ? 1 : 0;
        else if (cells[s - 1] !== FILLED) before = pref[(s - 1) * st + b];
        else continue;
        if (!before) continue;
        const e = s + L;
        let after;
        if (e === n) after = b === k - 1 ? 1 : 0;
        else if (cells[e] !== FILLED) after = suff[(e + 1) * st + b + 1];
        else continue;
        if (!after) continue;
        let contrib = before * after;
        if (contrib > CAP) contrib = CAP;
        diff[s] += contrib;
        diff[e] -= contrib;
      }
    }
    let run = 0;
    for (let p = 0; p < n; p++) {
      run += diff[p];
      filledWays[p] = run > CAP ? CAP : run < 0 ? 0 : run;
    }
    for (let p = 0; p < n; p++) {
      const f = filledWays[p], e = emptyWays[p];
      if (f > 0 && e === 0) forced[p] = FILLED;
      else if (e > 0 && f === 0) forced[p] = EMPTY;
      else if (f === 0 && e === 0) return 0; // contradiction
      else forced[p] = UNKNOWN;
    }
    return total;
  }
  // Cheap total-placement count (prefix DP only, O(n*k), O(n) scratch).
  countPlacements(cells, clues) {
    const n = cells.length, k = clues.length;
    const ePref = this.emptyPref;
    ePref[0] = 0;
    for (let i = 0; i < n; i++) ePref[i + 1] = ePref[i] + (cells[i] === EMPTY ? 1 : 0);
    let prev = this.cntA, cur = this.cntB;
    prev[0] = 1;
    for (let i = 1; i <= n; i++) prev[i] = cells[i - 1] !== FILLED ? prev[i - 1] : 0;
    for (let j = 1; j <= k; j++) {
      const L = clues[j - 1];
      cur[0] = 0;
      for (let i = 1; i <= n; i++) {
        let v = cells[i - 1] !== FILLED ? cur[i - 1] : 0;
        if (i >= L && ePref[i] - ePref[i - L] === 0) {
          if (i - L === 0) { if (j === 1) v += 1; }
          else if (cells[i - L - 1] !== FILLED) v += prev[i - L - 1];
        }
        cur[i] = v > CAP ? CAP : v;
      }
      const tmp = prev; prev = cur; cur = tmp;
    }
    return prev[n];
  }
  // Queue propagation on grid (mutates grid). Returns -1 contradiction, 0 ok.
  // seeds: line ids to start from (rows 0..H-1, cols H..H+W-1); null = all
  // lines. A child grid that differs from an already-propagated parent in
  // a few cells only needs the lines through those cells re-analysed.
  propagate(grid, seeds = null) {
    const { W, H } = this;
    const q = [];
    const inQ = new Uint8Array(H + W);
    const pushRow = (r) => { if (!inQ[r]) { inQ[r] = 1; q.push(r); } };
    const pushCol = (c) => { if (!inQ[H + c]) { inQ[H + c] = 1; q.push(H + c); } };
    if (seeds) {
      for (const id of seeds) { if (id < H) pushRow(id); else pushCol(id - H); }
    } else {
      for (let r = 0; r < H; r++) pushRow(r);
      for (let c = 0; c < W; c++) pushCol(c);
    }
    let head = 0;
    while (head < q.length) {
      const id = q[head++];
      if (id < H) {
        const r = id; inQ[r] = 0;
        for (let c = 0; c < W; c++) this.rowCells[c] = grid[r * W + c];
        if (this.analyzeLine(this.rowCells, this.rowClues[r]) === 0) return -1;
        for (let c = 0; c < W; c++) {
          if (this.forced[c] !== UNKNOWN && grid[r * W + c] === UNKNOWN) {
            grid[r * W + c] = this.forced[c];
            pushCol(c);
          }
        }
      } else {
        const c = id - H; inQ[H + c] = 0;
        for (let r = 0; r < H; r++) this.colCells[r] = grid[r * W + c];
        if (this.analyzeLine(this.colCells, this.colClues[c]) === 0) return -1;
        for (let r = 0; r < H; r++) {
          if (this.forced[r] !== UNKNOWN && grid[r * W + c] === UNKNOWN) {
            grid[r * W + c] = this.forced[r];
            pushRow(r);
          }
        }
      }
    }
    return 0;
  }
  isSolved(grid) {
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
    return true;
  }
  // Line with fewest placements (>1) among lines that still have unknowns.
  pickLine(grid) {
    const { W, H } = this;
    let best = null;
    for (let r = 0; r < H; r++) {
      let hasUnknown = false;
      for (let c = 0; c < W; c++) if (grid[r * W + c] === UNKNOWN) { hasUnknown = true; break; }
      if (!hasUnknown) continue;
      for (let c = 0; c < W; c++) this.rowCells[c] = grid[r * W + c];
      const t = this.countPlacements(this.rowCells, this.rowClues[r]);
      if (t > 1 && (!best || t < best.total)) best = { kind: 0, idx: r, total: t };
    }
    for (let c = 0; c < W; c++) {
      let hasUnknown = false;
      for (let r = 0; r < H; r++) if (grid[r * W + c] === UNKNOWN) { hasUnknown = true; break; }
      if (!hasUnknown) continue;
      for (let r = 0; r < H; r++) this.colCells[r] = grid[r * W + c];
      const t = this.countPlacements(this.colCells, this.colClues[c]);
      if (t > 1 && (!best || t < best.total)) best = { kind: 1, idx: c, total: t };
    }
    return best;
  }
  // Extract one line's cells into a fresh array (for branching/probing).
  lineCells(grid, line) {
    if (line.kind === 0) {
      const cells = new Int8Array(this.W);
      for (let c = 0; c < this.W; c++) cells[c] = grid[line.idx * this.W + c];
      return { cells, clues: this.rowClues[line.idx] };
    }
    const cells = new Int8Array(this.H);
    for (let r = 0; r < this.H; r++) cells[r] = grid[r * this.W + line.idx];
    return { cells, clues: this.colClues[line.idx] };
  }
  // Full-cell probing: try FILLED and EMPTY for every unknown cell; a
  // value that contradicts under (seeded) line propagation is ruled out,
  // forcing the other value. Rounds repeat while cells are forced. Sound
  // (a forced cell holds in every solution) and deterministic. This is
  // what collapses the medium puzzles, where line solving alone leaves
  // almost every cell unknown.
  fullProbe(grid) {
    let weakRounds = 0; // consecutive rounds forcing <1% of unknowns: probing has stalled
    for (let round = 0; round < 30; round++) {
      if (this.isSolved(grid)) return 0;
      if (this.probeWork >= this.probeLimit) return 0;
      if (weakRounds >= 2) return 0;
      const unknownsAtStart = (() => { let u = 0; for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u++; return u; })();
      const forcedCells = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const r = (i / this.W) | 0, c = i % this.W;
        let filledOk = false, emptyOk = false, complete = true;
        for (const v of [FILLED, EMPTY]) {
          if (this.probeWork >= this.probeLimit) { complete = false; break; }
          this.probeWork++;
          const child = new Int8Array(grid);
          child[i] = v;
          if (this.propagate(child, [r, this.H + c]) === 0) { if (v === FILLED) filledOk = true; else emptyOk = true; }
        }
        if (!complete) break; // budget hit mid-cell: decide nothing for it
        if (!filledOk && !emptyOk) return -1;
        if (filledOk && !emptyOk) forcedCells.push([i, FILLED]);
        else if (emptyOk && !filledOk) forcedCells.push([i, EMPTY]);
      }
      if (forcedCells.length === 0) return 0;
      // Large puzzles: round 0 is a detector — a probing-convergent puzzle
      // forces ~2% up front (like the medium ones); <0.5% never recovers.
      if (round === 0 && this.W * this.H > 2500 && forcedCells.length < Math.max(10, unknownsAtStart / 200)) return 0;
      if (forcedCells.length < Math.max(10, unknownsAtStart / 100)) weakRounds++;
      else weakRounds = 0;
      const seeds = [];
      const seen = new Uint8Array(this.H + this.W);
      for (const [i, v] of forcedCells) {
        grid[i] = v;
        const r = (i / this.W) | 0, c = i % this.W;
        if (!seen[r]) { seen[r] = 1; seeds.push(r); }
        if (!seen[this.H + c]) { seen[this.H + c] = 1; seeds.push(this.H + c); }
      }
      if (this.propagate(grid, seeds) === -1) return -1;
    }
    return 0;
  }
  // Strong propagation: line solving, then probing on the most-constrained
  // line — placement intersection when it has few placements, single-cell
  // probing otherwise. Repeats while it forces new cells. Deterministic;
  // bounded by probeWork.
  propagateStrong(grid, seeds = null) {
    for (;;) {
      if (this.propagate(grid, seeds) === -1) return -1;
      seeds = null;
      if (this.isSolved(grid)) return 0;
      if (this.strongWork >= this.strongLimit) return 0;
      const line = this.pickLine(grid);
      if (!line) return 0;
      if (line.total > 500) {
        let changed = false;
        const n = line.kind === 0 ? this.W : this.H;
        for (let pp = 0; pp < n; pp++) {
          const r = line.kind === 0 ? line.idx : pp;
          const c = line.kind === 0 ? pp : line.idx;
          if (grid[r * this.W + c] !== UNKNOWN) continue;
          let filledOk = false, emptyOk = false;
          for (const v of [FILLED, EMPTY]) {
            if (this.strongWork >= this.strongLimit) break;
            this.strongWork++;
            const child = new Int8Array(grid);
            child[r * this.W + c] = v;
            if (this.propagate(child, [r, this.H + c]) === 0) { if (v === FILLED) filledOk = true; else emptyOk = true; }
          }
          if (!filledOk && !emptyOk) return -1;
          // FILLED survives and EMPTY contradicts -> cell must be FILLED (and vice versa).
          if (filledOk && !emptyOk) { grid[r * this.W + c] = FILLED; changed = true; }
          else if (emptyOk && !filledOk) { grid[r * this.W + c] = EMPTY; changed = true; }
        }
        if (changed) continue;
        return 0;
      }
      const { cells, clues } = this.lineCells(grid, line);
      const placements = enumeratePlacements(cells, clues, 501);
      if (placements.length !== line.total || placements.length === 0) return 0;
      const survivors = [];
      for (const pl of placements) {
        if (this.strongWork >= this.strongLimit) break;
        this.strongWork++;
        const child = new Int8Array(grid);
        if (line.kind === 0) {
          for (let c = 0; c < this.W; c++) child[line.idx * this.W + c] = pl[c];
        } else {
          for (let r = 0; r < this.H; r++) child[r * this.W + line.idx] = pl[r];
        }
        const perp = [];
        if (line.kind === 0) { for (let c = 0; c < this.W; c++) perp.push(this.H + c); }
        else { for (let r = 0; r < this.H; r++) perp.push(r); }
        if (this.propagate(child, perp) === 0) survivors.push(child);
      }
      if (survivors.length === 0) return -1;
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const v = survivors[0][i];
        if (v === UNKNOWN) continue;
        let all = true;
        for (let s = 1; s < survivors.length; s++) if (survivors[s][i] !== v) { all = false; break; }
        if (all) { grid[i] = v; changed = true; }
      }
      if (!changed) return 0;
    }
  }
  // Most balanced unknown cell of one line (uses analyzeLine split counts).
  pickCellOnLine(grid, line) {
    const { cells, clues } = this.lineCells(grid, line);
    if (this.analyzeLine(cells, clues) === 0) return null;
    const n = cells.length;
    let best = null;
    for (let p = 0; p < n; p++) {
      if (cells[p] !== UNKNOWN) continue;
      const bal = Math.min(this.filledWays[p], this.emptyWays[p]);
      if (!best || bal > best.score) best = { p, score: bal, filledFirst: this.filledWays[p] >= this.emptyWays[p] };
    }
    if (!best) return null;
    if (line.kind === 0) return { r: line.idx, c: best.p, first: best.filledFirst ? FILLED : EMPTY };
    return { r: best.p, c: line.idx, first: best.filledFirst ? FILLED : EMPTY };
  }
  dfs(grid, seeds = null) {
    if (this.exhausted) return null;
    this.nodes++;
    if (this.nodes > this.nodeLimit) { this.exhausted = true; return null; }
    if (this.propagateStrong(grid, seeds) === -1) return null;
    if (this.isSolved(grid)) {
      return verifyGrid(grid, this.W, this.H, this.rowClues, this.colClues) ? grid : null;
    }
    const line = this.pickLine(grid);
    if (!line) return null;
    if (line.total <= 250) {
      const { cells, clues } = this.lineCells(grid, line);
      const placements = enumeratePlacements(cells, clues, 251);
      if (placements.length === line.total && placements.length > 0) {
        for (const pl of placements) {
          const child = new Int8Array(grid);
          if (line.kind === 0) {
            for (let c = 0; c < this.W; c++) child[line.idx * this.W + c] = pl[c];
          } else {
            for (let r = 0; r < this.H; r++) child[r * this.W + line.idx] = pl[r];
          }
          const perp = [];
          if (line.kind === 0) { for (let c = 0; c < this.W; c++) perp.push(this.H + c); }
          else { for (let r = 0; r < this.H; r++) perp.push(r); }
          const res = this.dfs(child, perp);
          if (res) return res;
          if (this.exhausted) return null;
        }
        return null;
      }
    }
    const br = this.pickCellOnLine(grid, line);
    if (!br) return null;
    const order = br.first === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of order) {
      const child = new Int8Array(grid);
      child[br.r * this.W + br.c] = v;
      const res = this.dfs(child, [br.r, this.H + br.c]);
      if (res) return res;
      if (this.exhausted) return null;
    }
    return null;
  }
  solve() {
    const grid = new Int8Array(this.W * this.H);
    if (this.propagate(grid) === 0 && !this.isSolved(grid)) this.fullProbe(grid);
    const solved = this.dfs(grid);
    if (solved) return solved;
    // Budget exhausted / unsolved: best-effort propagated partial grid
    // (unknowns become empty) so the file stays in valid format.
    const partial = new Int8Array(this.W * this.H);
    this.propagate(partial);
    return partial;
  }
}

function nodeLimitFor(cells) {
  if (cells <= 900) return 40000;
  if (cells <= 2500) return 20000;
  return 150;
}

// ---- main ----------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const { width: W, height: H, rowClues, colClues } = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(W, H, rowClues, colClues, nodeLimitFor(W * H));
  const grid = solver.solve();
  const ok = verifyGrid(grid, W, H, rowClues, colClues);
  const rows = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += grid[r * W + c] === FILLED ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
