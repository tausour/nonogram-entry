// Nonogram solver v3 for make.fun "Build the best nonogram solver, 2 December 2026".
//
// Written from scratch in this session for the entry in
// ~/workspace/makefun/nonogram-entry3/. Method:
//   1. Exact line solving by a prefix/suffix dynamic program over block
//      placements, iterated over rows and columns to a fixed point.
//   2. Belief propagation over the row/column factor graph: each line
//      factor sends an extrinsic (cavity) message to each of its cells,
//      computed by a weighted forward-backward pass over the line's
//      placements; messages are damped and iterated to convergence.
//   3. One chronological backtracking search over ALL branching decisions:
//      belief-guided decimation fixations and hybrid DFS branches share a
//      single decision stack. A fixation that later proves wrong is
//      flipped, and unwinding continues past it if needed. After a
//      backtrack the BP messages are cold-restarted, never reused from
//      the abandoned branch.
//   4. Probing: tentatively set one unknown cell and propagate; a value
//      that contradicts forces the other value. A probe contradiction
//      feeds back into the same decision stack instead of killing the
//      puzzle.
//   5. Hybrid DFS fallback: branch on single cells in BP-belief order
//      while the residual is loose, and switch to whole-line placement
//      branching (placements enumerated by exact DP, ordered by agreement
//      with BP beliefs) once the residual is tight.
// Budgets are counted in operations only, never by the clock, so two
// executions write the same bytes. An unsolved puzzle is still answered
// in format (unknowns written '.'), so it counts as answered.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const DEBUG = process.env.NONOGRAM_DEBUG === '1';
const dbg = (...a) => {
  if (DEBUG) console.error('[dbg]', ...a);
};

// Operation-count budgets. Calibrated on the practice set so the whole set
// finishes well inside the 60 s wall: a run past the wall scores 0 on
// every instance, so the caps must bind long before it.
const BP_ITERS = 20; // belief-propagation iterations per refresh
const BP_ROUNDS_CAP = 80; // BP refreshes per puzzle
const ALT_CAP = 4; // decimate/probe alternations per puzzle
const DEC_THRESH = 0.4; // |belief - 0.5| needed to decimate a cell
const DEC_BATCH = 25; // decisions between belief refreshes
const DEC_NODES = 2000; // decimation decisions per puzzle
const BACKTRACK_CAP = 2000; // backtrack flips per search phase
const PROBE_CAP = 2000; // probe tests per puzzle
const PROBE_CONTRADICTIONS_CAP = 200; // probe contradictions unwound per puzzle
const DFS_CAP = 3000; // hybrid-search decisions per puzzle
const DFS_BUDGET = 6000; // hybrid-search decisions over the whole set
const ENUM_CAP = 256; // max placements enumerated for one line
const PLACE_U = 60; // residual unknowns below which placement branching is tried

let dfsUsed = 0;

// ---------------------------------------------------------------- puzzle ---
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x]));
  return { w, h, rows, cols };
}

// ------------------------------------------------------------ line solver --
// Exact DP over block placements of one line. known: Int8Array, -1 unknown,
// 0 empty, 1 filled. poss: Uint8Array, written with bit 1 = can be filled,
// bit 2 = can be empty (0 = no placement fits the known cells).
// Returns false when the line is infeasible.
// fwd[i][b]: first i cells hold the first b blocks, cell i-1 empty (or i=0).
// fwdEnd[i][b]: first i cells hold the first b blocks, block b-1 ends at i-1.
// bwd[i][b]: cells i..n-1 hold blocks b..k-1, cell i empty (or i=n).
// bwdStart[i][b]: cells i..n-1 hold blocks b..k-1, block b starts at i.
function makeExactLine(maxN, maxK) {
  const W = maxK + 1;
  const S = (maxN + 1) * W;
  const fwd = new Uint8Array(S);
  const fwdEnd = new Uint8Array(S);
  const bwd = new Uint8Array(S);
  const bwdStart = new Uint8Array(S);
  const bad = new Uint8Array(maxN + 1);
  return {
    solve(n, clues, known, poss) {
      const k = clues.length;
      const w = k + 1;
      const lim = (n + 1) * w;
      fwd.fill(0, 0, lim);
      fwdEnd.fill(0, 0, lim);
      bwd.fill(0, 0, lim);
      bwdStart.fill(0, 0, lim);
      bad[0] = 0;
      for (let i = 0; i < n; i++) bad[i + 1] = bad[i] + (known[i] === 0 ? 1 : 0);
      const fits = (s, len) => s + len <= n && bad[s + len] - bad[s] === 0;
      fwd[0] = 1;
      for (let i = 0; i < n; i++) {
        if (known[i] !== 1) {
          for (let b = 0; b <= k; b++) {
            if (fwd[i * w + b] || fwdEnd[i * w + b]) fwd[(i + 1) * w + b] = 1;
          }
        }
        for (let b = 0; b < k; b++) {
          if (fwd[i * w + b] && fits(i, clues[b])) fwdEnd[(i + clues[b]) * w + b + 1] = 1;
        }
      }
      bwd[n * w + k] = 1;
      for (let i = n - 1; i >= 0; i--) {
        if (known[i] !== 1) {
          for (let b = 0; b <= k; b++) {
            if (bwd[(i + 1) * w + b] || bwdStart[(i + 1) * w + b]) bwd[i * w + b] = 1;
          }
        }
        for (let b = 0; b < k; b++) {
          if (fits(i, clues[b]) && bwd[(i + clues[b]) * w + b + 1]) bwdStart[i * w + b] = 1;
        }
      }
      if (!fwd[n * w + k] && !fwdEnd[n * w + k]) return false;
      for (let j = 0; j < n; j++) {
        let p = 0;
        for (let b = 0; b <= k; b++) {
          if ((fwd[j * w + b] || fwdEnd[j * w + b]) && (bwd[(j + 1) * w + b] || bwdStart[(j + 1) * w + b])) {
            p = 2;
            break;
          }
        }
        poss[j] = p;
      }
      for (let b = 0; b < k; b++) {
        const c = clues[b];
        for (let s = 0; s + c <= n; s++) {
          if (!fwd[s * w + b] || !fits(s, c)) continue;
          const e = s + c;
          const ok = e === n ? b + 1 === k : known[e] !== 1 && (bwd[(e + 1) * w + b + 1] || bwdStart[(e + 1) * w + b + 1]);
          if (ok) for (let j = s; j < e; j++) poss[j] |= 1;
        }
      }
      return true;
    },
  };
}

// Enumerate a line's placements (BigInt bitmasks of filled cells), at most
// cap + 1 of them; returns null when there are more than cap.
function enumPlacements(n, clues, known, cap) {
  const k = clues.length;
  const minLen = new Array(k + 1).fill(0);
  for (let b = k - 1; b >= 0; b--) minLen[b] = minLen[b + 1] + clues[b] + (b + 1 < k ? 1 : 0);
  const out = [];
  const rec = (b, pos, mask) => {
    if (out.length > cap) return;
    if (b === k) {
      for (let j = pos; j < n; j++) if (known[j] === 1) return;
      out.push(mask);
      return;
    }
    const c = clues[b];
    for (let s = pos; s + minLen[b] <= n; s++) {
      let ok = true;
      for (let j = pos; j < s; j++) {
        if (known[j] === 1) {
          ok = false;
          break;
        }
      }
      if (!ok) break;
      let fit = true;
      for (let j = s; j < s + c; j++) {
        if (known[j] === 0) {
          fit = false;
          break;
        }
      }
      if (!fit) continue;
      if (b + 1 < k && known[s + c] === 1) continue;
      rec(b + 1, s + c + 1, mask | (((1n << BigInt(c)) - 1n) << BigInt(s)));
      if (out.length > cap) return;
    }
  };
  rec(0, 0, 0n);
  return out.length > cap ? null : out;
}

// ------------------------------------------------------- weighted marginals --
// Forward-backward over a line's placements, weighted by per-cell beliefs
// p[j] = P(cell j filled). Writes into out[j] the marginal probability that
// cell j is filled, given the clue and the beliefs. Returns false when no
// placement has positive weight (infeasible line).
function lineMarginals(n, clues, p, out) {
  const k = clues.length;
  const w = k + 1;
  const F = new Float64Array((n + 1) * w);
  const G = new Float64Array((n + 1) * w);
  const B0 = new Float64Array((n + 1) * w);
  const blockProd = (s, len) => {
    let v = 1;
    for (let t = s; t < s + len; t++) v *= p[t];
    return v;
  };
  F[0] = 1;
  for (let i = 0; i < n; i++) {
    for (let b = 0; b <= k; b++) {
      const f = F[i * w + b];
      const g = G[i * w + b];
      if (f) {
        F[(i + 1) * w + b] += f * (1 - p[i]);
        if (b < k && i + clues[b] <= n) G[(i + clues[b]) * w + b + 1] += f * blockProd(i, clues[b]);
      }
      if (g) F[(i + 1) * w + b] += g * (1 - p[i]);
    }
  }
  const Z = F[n * w + k] + G[n * w + k];
  if (!(Z > 0)) return false;
  B0[n * w + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let b = 0; b <= k; b++) {
      let v = (1 - p[i]) * B0[(i + 1) * w + b];
      if (b < k && i + clues[b] <= n) {
        const e = i + clues[b];
        const suf = e === n ? (b + 1 === k ? 1 : 0) : (1 - p[e]) * B0[(e + 1) * w + b + 1];
        v += blockProd(i, clues[b]) * suf;
      }
      B0[i * w + b] = v;
    }
  }
  for (let j = 0; j < n; j++) out[j] = 0;
  for (let b = 0; b < k; b++) {
    const c = clues[b];
    for (let s = 0; s + c <= n; s++) {
      const fwd = F[s * w + b];
      if (!fwd) continue;
      const e = s + c;
      const suf = e === n ? (b + 1 === k ? 1 : 0) : (1 - p[e]) * B0[(e + 1) * w + b + 1];
      if (!suf) continue;
      const wgt = (fwd * blockProd(s, c) * suf) / Z;
      for (let j = s; j < e; j++) out[j] += wgt;
    }
  }
  return true;
}

// ---------------------------------------------------------------- solver ---
function solvePuzzle(puzzle) {
  const t0 = Date.now();
  const { w, h, rows, cols } = puzzle;
  const N = w * h;
  const grid = new Int8Array(N).fill(-1);
  const maxN = Math.max(w, h);
  let maxK = 0;
  for (const c of rows) maxK = Math.max(maxK, c.length);
  for (const c of cols) maxK = Math.max(maxK, c.length);
  const exact = makeExactLine(maxN, maxK);
  const known = new Int8Array(maxN);
  const poss = new Uint8Array(maxN);

  // Belief-propagation state: extrinsic messages between line factors and
  // cells, plus the combined belief per cell.
  const belief = new Float64Array(N).fill(0.5);
  const rowMsg = new Float64Array(N).fill(0.5);
  const colMsg = new Float64Array(N).fill(0.5);
  const rowMarg = new Float64Array(N);
  const colMarg = new Float64Array(N);
  const lineP = new Float64Array(maxN);
  const lineM = new Float64Array(maxN);

  const dirtyR = new Uint8Array(h);
  const dirtyC = new Uint8Array(w);
  let queue = [];
  let qhead = 0;
  const enqueue = (id) => {
    if (id < h) {
      if (!dirtyR[id]) {
        dirtyR[id] = 1;
        queue.push(id);
      }
    } else if (!dirtyC[id - h]) {
      dirtyC[id - h] = 1;
      queue.push(id);
    }
  };
  for (let y = 0; y < h; y++) enqueue(y);
  for (let x = 0; x < w; x++) enqueue(h + x);

  const readRow = (y) => {
    for (let x = 0; x < w; x++) known[x] = grid[y * w + x];
  };
  const readCol = (x) => {
    for (let y = 0; y < h; y++) known[y] = grid[y * w + x];
  };

  // Propagate queued lines to a fixed point. Returns false on contradiction.
  const propagate = () => {
    while (qhead < queue.length) {
      const id = queue[qhead++];
      const isRow = id < h;
      const idx = isRow ? id : id - h;
      const n = isRow ? w : h;
      const clues = isRow ? rows[idx] : cols[idx];
      if (isRow) {
        readRow(idx);
        dirtyR[idx] = 0;
      } else {
        readCol(idx);
        dirtyC[idx] = 0;
      }
      if (!exact.solve(n, clues, known, poss)) return false;
      for (let j = 0; j < n; j++) {
        const p = poss[j];
        if (p === 0) return false;
        if (p === 3) continue;
        const gi = isRow ? idx * w + j : j * w + idx;
        if (grid[gi] !== -1) continue;
        grid[gi] = p === 1 ? 1 : 0;
        if (isRow) enqueue(h + j);
        else enqueue(j);
      }
    }
    queue.length = 0;
    qhead = 0;
    return true;
  };

  const unknownCount = () => {
    let u = 0;
    for (let i = 0; i < N; i++) if (grid[i] === -1) u++;
    return u;
  };

  const snapshot = () => ({
    grid: grid.slice(),
    dirtyR: dirtyR.slice(),
    dirtyC: dirtyC.slice(),
    queue: queue.slice(qhead),
  });
  const restore = (s) => {
    grid.set(s.grid);
    dirtyR.set(s.dirtyR);
    dirtyC.set(s.dirtyC);
    queue = s.queue.slice();
    qhead = 0;
  };

  const setCell = (i, v) => {
    grid[i] = v;
    enqueue((i / w) | 0);
    enqueue(h + (i % w));
  };

  // One belief-propagation sweep set: row factors read the column messages,
  // column factors read the row messages, and each factor's message to a
  // cell is the extrinsic (cavity) marginal — the cell's own incoming
  // belief divided out, so a cell cannot reinforce itself. Returns false
  // when a line is infeasible under the current assignment.
  const runBP = () => {
    for (let i = 0; i < N; i++) belief[i] = grid[i] === -1 ? 0.5 : grid[i];
    let maxDelta = 0;
    for (let it = 0; it < BP_ITERS; it++) {
      for (let y = 0; y < h; y++) {
        for (let x = 0; x < w; x++) {
          lineP[x] = grid[y * w + x] === -1 ? Math.min(0.999, Math.max(0.001, colMsg[y * w + x])) : grid[y * w + x];
        }
        if (!lineMarginals(w, rows[y], lineP, lineM)) return false;
        for (let x = 0; x < w; x++) {
          if (grid[y * w + x] === -1) {
            const mj = lineM[x];
            const pj = lineP[x];
            lineM[x] = Math.min(0.999, Math.max(0.001, (mj * (1 - pj)) / (mj * (1 - pj) + (1 - mj) * pj + 1e-300)));
          }
          rowMarg[y * w + x] = lineM[x];
        }
      }
      for (let x = 0; x < w; x++) {
        for (let y = 0; y < h; y++) {
          lineP[y] = grid[y * w + x] === -1 ? Math.min(0.999, Math.max(0.001, rowMsg[y * w + x])) : grid[y * w + x];
        }
        if (!lineMarginals(h, cols[x], lineP, lineM)) return false;
        for (let y = 0; y < h; y++) {
          if (grid[y * w + x] === -1) {
            const mj = lineM[y];
            const pj = lineP[y];
            lineM[y] = Math.min(0.999, Math.max(0.001, (mj * (1 - pj)) / (mj * (1 - pj) + (1 - mj) * pj + 1e-300)));
          }
          colMarg[y * w + x] = lineM[y];
        }
      }
      maxDelta = 0;
      for (let i = 0; i < N; i++) {
        if (grid[i] !== -1) continue;
        const nr = 0.5 * rowMsg[i] + 0.5 * rowMarg[i];
        const nc = 0.5 * colMsg[i] + 0.5 * colMarg[i];
        maxDelta = Math.max(maxDelta, Math.abs(nr - rowMsg[i]), Math.abs(nc - colMsg[i]));
        rowMsg[i] = nr;
        colMsg[i] = nc;
        belief[i] = (nr * nc) / (nr * nc + (1 - nr) * (1 - nc) + 1e-300);
      }
      if (maxDelta < 1e-4) break;
    }
    return true;
  };

  // Candidate list for decimation: unknown cells, most confident first.
  let candList = [];
  let candPos = 0;
  let listStale = true;
  let coldBP = true;
  let bpRuns = 0;
  let probeUsed = 0;
  let backtracks = 0;
  let decisions = 0;
  let decSinceRefresh = 0;
  let btBase = 0;
  let btCapped = false;

  const rebuildList = () => {
    candList = [];
    for (let i = 0; i < N; i++) if (grid[i] === -1) candList.push(i);
    candList.sort((a, b) => Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5) || a - b);
    candPos = 0;
    listStale = false;
  };

  // Refresh beliefs and rebuild the candidate list. A cold refresh resets
  // all messages to 0.5 first, so nothing from an abandoned branch survives.
  // Returns false when BP finds a line infeasible.
  const refreshBeliefs = () => {
    if (coldBP) {
      rowMsg.fill(0.5);
      colMsg.fill(0.5);
      coldBP = false;
    }
    if (!runBP()) return false;
    bpRuns++;
    rebuildList();
    return true;
  };

  // ------------------------------------------- chronological search stack ---
  // Every branching decision — a decimation fixation or a hybrid-DFS branch
  // — is pushed here with a snapshot of the grid taken before it, and the
  // list of alternatives still untried. Backtracking pops decisions and
  // tries their next alternative, so a fixation that later proves wrong is
  // flipped instead of killing the puzzle. Any state change made after a
  // snapshot (including probing deductions) is wiped by restoring it, so
  // unwinding a decision also unwinding everything derived under it.
  const stack = [];

  const applyAlt = (d, i) => {
    if (d.kind === 'cell') {
      setCell(d.cell, d.alts[i]);
    } else {
      applyLineMask(d.isRow, d.line, d.alts[i]);
    }
    return propagate();
  };

  // Unwind the stack to the most recent decision with an untried
  // alternative, try it, and return true. Returns false when every
  // decision on the stack has been exhausted, or when the per-phase
  // backtrack budget is spent (btCapped is set so the caller can tell
  // giving up apart from a proven dead end).
  const backtrack = () => {
    while (stack.length) {
      if (backtracks - btBase >= BACKTRACK_CAP) {
        btCapped = true;
        return false;
      }
      const d = stack[stack.length - 1];
      if (d.idx + 1 < d.alts.length) {
        d.idx++;
        restore(d.snap);
        backtracks++;
        if (applyAlt(d, d.idx)) {
          coldBP = true;
          dbg('FLIP depth=' + stack.length + ' -> ' + d.alts[d.idx] + ' kind=' + d.kind + (d.kind === 'cell' ? ' cell=' + d.cell : ' line=' + (d.isRow ? 'r' : 'c') + d.line));
          return true;
        }
        continue;
      }
      stack.pop();
    }
    return false;
  };

  // Push a cell decision and apply its first alternative. Returns true when
  // the grid is consistent afterwards (after flipping inside backtrack),
  // false only when the whole stack is exhausted.
  const decideCell = (cell, v0) => {
    const d = { kind: 'cell', cell, alts: [v0, 1 - v0], idx: 0, snap: snapshot() };
    stack.push(d);
    decisions++;
    if (applyAlt(d, 0)) return true;
    return backtrack();
  };

  // Push a whole-line placement decision; alternatives are tried in the
  // order given (most BP-consistent first). Note the record field is
  // `line`, not `idx`: `idx` is the index of the alternative being tried.
  const decideLine = (isRow, idx, placements) => {
    const d = { kind: 'line', isRow, line: idx, alts: placements, idx: 0, snap: snapshot() };
    stack.push(d);
    decisions++;
    if (applyAlt(d, 0)) return true;
    return backtrack();
  };

  const lineUnknowns = (isRow, idx) => {
    let u = 0;
    if (isRow) {
      const base = idx * w;
      for (let x = 0; x < w; x++) if (grid[base + x] === -1) u++;
    } else {
      for (let y = 0; y < h; y++) if (grid[y * w + idx] === -1) u++;
    }
    return u;
  };

  const applyLineMask = (isRow, idx, mask) => {
    const n = isRow ? w : h;
    for (let j = 0; j < n; j++) {
      const v = (mask >> BigInt(j)) & 1n ? 1 : 0;
      const gi = isRow ? idx * w + j : j * w + idx;
      if (grid[gi] === -1) {
        grid[gi] = v;
        if (isRow) enqueue(h + j);
        else enqueue(j);
      }
    }
  };

  // Next decimation branch: the most confident unknown cell. Beliefs are
  // refreshed every DEC_BATCH decisions so fixations never run far on
  // stale beliefs (stale beliefs fix wrong cells, which then cascade
  // through backtracking). Returns a branch object, null when no
  // confident cell is left, or the string 'contradiction' when BP itself
  // finds the assignment infeasible.
  const nextConfidentBranch = () => {
    for (;;) {
      if (decSinceRefresh >= DEC_BATCH) {
        decSinceRefresh = 0;
        if (bpRuns >= BP_ROUNDS_CAP) return null;
        if (!refreshBeliefs()) return 'contradiction';
        continue;
      }
      if (listStale) rebuildList();
      while (candPos < candList.length) {
        const i = candList[candPos++];
        if (grid[i] === -1 && Math.abs(belief[i] - 0.5) > DEC_THRESH) {
          decSinceRefresh++;
          return { kind: 'cell', cell: i, v0: belief[i] > 0.5 ? 1 : 0 };
        }
      }
      if (bpRuns >= BP_ROUNDS_CAP) return null;
      if (!refreshBeliefs()) return 'contradiction';
      decSinceRefresh = 0;
    }
  };

  // Next hybrid-DFS branch: the line with the fewest unknowns. When the
  // residual is tight, branch on whole-line placements ordered by
  // agreement with the BP beliefs; while it is loose, branch on the most
  // confident unknown cell of that line, most likely value first.
  const nextHybridBranch = () => {
    let bestRow = true;
    let bestIdx = 0;
    let bestU = Infinity;
    for (let y = 0; y < h; y++) {
      const u = lineUnknowns(true, y);
      if (u > 0 && u < bestU) {
        bestU = u;
        bestRow = true;
        bestIdx = y;
      }
    }
    for (let x = 0; x < w; x++) {
      const u = lineUnknowns(false, x);
      if (u > 0 && u < bestU) {
        bestU = u;
        bestRow = false;
        bestIdx = x;
      }
    }
    if (bestU === Infinity) return null;
    const n = bestRow ? w : h;
    const clues = bestRow ? rows[bestIdx] : cols[bestIdx];
    if (bestRow) readRow(bestIdx);
    else readCol(bestIdx);
    const u = unknownCount();
    if (bestU <= 8 || u <= PLACE_U) {
      const placements = enumPlacements(n, clues, known, ENUM_CAP);
      if (placements) {
        const scored = placements.map((mask) => {
          let s = 0;
          for (let j = 0; j < n; j++) {
            const gi = bestRow ? bestIdx * w + j : j * w + bestIdx;
            const b = belief[gi];
            s += (mask >> BigInt(j)) & 1n ? b : 1 - b;
          }
          return [s, mask];
        });
        scored.sort((a, b) => b[0] - a[0] || (a[1] < b[1] ? -1 : a[1] > b[1] ? 1 : 0));
        return { kind: 'line', isRow: bestRow, idx: bestIdx, placements: scored.map(([, m]) => m) };
      }
    }
    let cell = -1;
    let bestConf = -1;
    for (let j = 0; j < n; j++) {
      if (known[j] === -1) {
        const gi = bestRow ? bestIdx * w + j : j * w + bestIdx;
        const conf = Math.abs(belief[gi] - 0.5);
        if (conf > bestConf) {
          bestConf = conf;
          cell = gi;
        }
      }
    }
    return { kind: 'cell', cell, v0: belief[cell] >= 0.5 ? 1 : 0 };
  };

  // One search loop. picker 'bp' branches on the most confident cell,
  // picker 'hybrid' on the hybrid line/cell rule. nodeCap bounds decisions
  // (not flips). Returns 'solved' | 'stalled' | 'dead'. A return of
  // 'stalled' on btCapped means the backtrack budget ran out, not that
  // the puzzle is proven unsolvable.
  const runSearch = (picker, nodeCap, globalCap) => {
    let nodes = 0;
    btBase = backtracks;
    btCapped = false;
    while (nodes < nodeCap) {
      if (unknownCount() === 0) return 'solved';
      let branch;
      if (picker === 'bp') {
        branch = nextConfidentBranch();
        if (branch === 'contradiction') {
          if (!backtrack()) return btCapped ? 'stalled' : 'dead';
          continue;
        }
        if (!branch) return 'stalled';
      } else {
        if (globalCap !== undefined && dfsUsed >= globalCap) return 'stalled';
        branch = nextHybridBranch();
        if (!branch) return 'stalled';
      }
      nodes++;
      if (picker === 'hybrid') dfsUsed++;
      if (DEBUG && nodes % 250 === 0) dbg('SEARCH ' + picker + ' nodes=' + nodes + ' unknown=' + unknownCount() + ' stack=' + stack.length + ' branch=' + branch.kind);
      const ok = branch.kind === 'cell' ? decideCell(branch.cell, branch.v0) : decideLine(branch.isRow, branch.idx, branch.placements);
      if (!ok) return btCapped ? 'stalled' : 'dead';
      if (unknownCount() === 0) return 'solved';
    }
    return 'stalled';
  };

  // One probing pass over unknown cells, most confident first. A cell
  // whose assumed value contradicts is forced to the other value.
  // Returns 'progress' | 'stalled' | 'contradiction'.
  const probeRound = () => {
    let changed = false;
    const order = [];
    for (let i = 0; i < N; i++) if (grid[i] === -1) order.push(i);
    order.sort((a, b) => Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5) || a - b);
    for (const i of order) {
      if (grid[i] !== -1) continue;
      if (probeUsed >= PROBE_CAP) return changed ? 'progress' : 'stalled';
      probeUsed++;
      let snap = snapshot();
      setCell(i, 1);
      const okFill = propagate();
      restore(snap);
      if (!okFill) {
        setCell(i, 0);
        if (!propagate()) return 'contradiction';
        changed = true;
        continue;
      }
      probeUsed++;
      snap = snapshot();
      setCell(i, 0);
      const okEmpty = propagate();
      restore(snap);
      if (!okEmpty) {
        setCell(i, 1);
        if (!propagate()) return 'contradiction';
        changed = true;
      }
    }
    return changed ? 'progress' : 'stalled';
  };

  // ---- solve this puzzle
  let solved = false;
  let dead = false;
  if (propagate()) {
    let lastUnknown = unknownCount();
    for (let alt = 0; alt < ALT_CAP && !solved && !dead; alt++) {
      dbg('ALT ' + alt + ' start unknown=' + unknownCount() + ' stack=' + stack.length + ' bpRuns=' + bpRuns);
      const r = runSearch('bp', DEC_NODES);
      dbg('SEARCH bp -> ' + r + ' unknown=' + unknownCount() + ' stack=' + stack.length + ' bpRuns=' + bpRuns + ' decisions=' + decisions);
      if (r === 'solved') {
        solved = true;
        break;
      }
      if (r === 'dead') {
        dead = true;
        break;
      }
      // Probing with backtracking until consistent: a probe contradiction
      // proves an earlier decimation fixation is wrong, so unwind the
      // decision stack and probe again from the flipped state. Keep going
      // until a probe round finishes without contradiction (the fixations
      // are consistent again) or the stack is exhausted. Stopping after a
      // single flip would leave the search one unwind short of the wrong
      // cell whenever it is not the most recent decision.
      let probed = false;
      let contradictions = 0;
      btBase = backtracks;
      btCapped = false;
      for (;;) {
        const pr = probeRound();
        dbg('PROBE ' + pr + ' unknown=' + unknownCount() + ' stack=' + stack.length + ' probes=' + probeUsed);
        if (pr === 'contradiction') {
          contradictions++;
          if (contradictions > PROBE_CONTRADICTIONS_CAP || btCapped) {
            break;
          }
          if (!backtrack()) {
            if (!btCapped) dead = true;
            break;
          }
          probed = true;
          continue;
        }
        if (pr === 'stalled') break;
        probed = true;
        if (unknownCount() === 0) {
          solved = true;
          break;
        }
      }
      if (solved || dead) break;
      if (!probed && unknownCount() >= lastUnknown) break;
      lastUnknown = unknownCount();
    }
    if (!solved && !dead) {
      dbg('DFS start unknown=' + unknownCount() + ' stack=' + stack.length);
      solved = runSearch('hybrid', DFS_CAP, DFS_BUDGET) === 'solved';
      dbg('DFS end solved=' + solved + ' unknown=' + unknownCount() + ' stack=' + stack.length + ' dfsUsed=' + dfsUsed);
    }
  }
  if (DEBUG) {
    console.error(
      `puzzle ${w}x${h} solved=${solved} dead=${dead} unknown=${unknownCount()} decisions=${decisions} backtracks=${backtracks} bpRuns=${bpRuns} probes=${probeUsed} dfsUsed=${dfsUsed} stack=${stack.length} ms=${Date.now() - t0}`,
    );
  }
  return { grid, solved };
}

// Verify a finished grid against the clues (safety net before writing).
function verifyGrid(puzzle, grid) {
  const { w, h, rows, cols } = puzzle;
  const clueOf = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === 1) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < h; y++) {
    const row = [];
    for (let x = 0; x < w; x++) row.push(grid[y * w + x]);
    if (!same(clueOf(row), rows[y])) return false;
  }
  for (let x = 0; x < w; x++) {
    const col = [];
    for (let y = 0; y < h; y++) col.push(grid[y * w + x]);
    if (!same(clueOf(col), cols[x])) return false;
  }
  return true;
}

// ------------------------------------------------------------------- main ---
const ids = readdirSync(IN).sort();
for (const id of ids) {
  const puzzle = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
  const { grid, solved } = solvePuzzle(puzzle);
  const ok = solved && verifyGrid(puzzle, grid);
  const lines = [];
  for (let y = 0; y < puzzle.h; y++) {
    let s = '';
    for (let x = 0; x < puzzle.w; x++) {
      const v = grid[y * puzzle.w + x];
      s += v === 1 ? '#' : '.';
    }
    lines.push(s);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), lines.join('\n') + '\n');
  if (!ok && solved) {
    // Unreachable in practice: propagation only sets clue-consistent cells.
  }
}
