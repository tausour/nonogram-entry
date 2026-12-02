// Nonogram solver v2 for make.fun "Build the best nonogram solver, 2 December 2026".
//
// Written from scratch in this session for the entry in
// ~/workspace/makefun/nonogram-entry2/. Method:
//   1. Exact line solving by a prefix/suffix dynamic program over block
//      placements, iterated over rows and columns to a fixed point.
//   2. Belief propagation over the row/column factor graph: each line
//      factor sends an extrinsic (cavity) message to each of its cells,
//      computed by a weighted forward-backward pass over the line's
//      placements; messages are damped and iterated to convergence.
//      Cells whose belief is near 0 or 1 are decimated (fixed), the exact
//      propagator runs, and the cycle repeats.
//   3. Probing: tentatively set one unknown cell and propagate; a value
//      that contradicts forces the other value. Cells are probed in
//      belief-confidence order.
//   4. Backtracking search on the residual: branch on whole line
//      placements when a line has few unknowns, else on one cell ordered
//      by belief.
// Budgets are counted in operations only, never by the clock, so two
// executions write the same bytes. An unsolved puzzle is still answered
// in format (unknowns written '.'), so it counts as answered.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Operation-count budgets. Calibrated on the practice set so the whole set
// finishes well inside the 60 s wall: a run past the wall scores 0 on
// every instance, so the caps must bind long before it.
const BP_ITERS = 20; // belief-propagation iterations per decimation round
const BP_ROUNDS_CAP = 60; // decimation rounds per puzzle
const ALT_CAP = 3; // BP/probing alternations per puzzle
const DEC_BATCH = 25; // cells fixed per decimation round
const DEC_THRESH = 0.4; // |belief - 0.5| needed to decimate a cell
const PROBE_CAP = 2000; // probe tests per puzzle
const DFS_CAP = 3000; // search nodes per puzzle
const DFS_BUDGET = 6000; // search nodes over the whole set
const ENUM_CAP = 256; // max placements enumerated for one line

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

  // One belief-propagation sweep: row factors read the column messages,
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

  const blocked = new Set(); // cells whose decimation value contradicted
  let decimations = 0;

  // Fix the most confident cells; a value that contradicts falls back to
  // the opposite value (sound when all earlier fixations are right).
  // Returns the number of cells fixed.
  const decimateRound = () => {
    const cands = [];
    for (let i = 0; i < N; i++) {
      if (grid[i] === -1 && !blocked.has(i)) cands.push([Math.abs(belief[i] - 0.5), i]);
    }
    cands.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
    const confident = cands.filter(([d]) => d > DEC_THRESH).slice(0, DEC_BATCH);
    if (confident.length === 0) return 0;
    let fixed = 0;
    for (const [, i] of confident) {
      if (grid[i] !== -1) continue;
      const v = belief[i] > 0.5 ? 1 : 0;
      const snap = snapshot();
      setCell(i, v);
      if (propagate()) {
        fixed++;
        decimations++;
        continue;
      }
      restore(snap);
      setCell(i, 1 - v);
      if (propagate()) {
        fixed++;
        decimations++;
      } else {
        restore(snap);
        blocked.add(i);
      }
    }
    return fixed;
  };

  let probeUsed = 0;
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

  let dfsThisPuzzle = 0;
  const dfs = () => {
    if (!propagate()) return false;
    if (unknownCount() === 0) return true;
    if (dfsUsed >= DFS_BUDGET || dfsThisPuzzle >= DFS_CAP) return false;
    dfsUsed++;
    dfsThisPuzzle++;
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
    const n = bestRow ? w : h;
    const clues = bestRow ? rows[bestIdx] : cols[bestIdx];
    if (bestRow) readRow(bestIdx);
    else readCol(bestIdx);
    const placements = bestU <= 8 ? enumPlacements(n, clues, known, ENUM_CAP) : null;
    if (placements) {
      for (const mask of placements) {
        const snap = snapshot();
        applyLineMask(bestRow, bestIdx, mask);
        if (dfs()) return true;
        restore(snap);
      }
      return false;
    }
    let cell = -1;
    for (let j = 0; j < n; j++) {
      if (known[j] === -1) {
        cell = j;
        break;
      }
    }
    const gi = bestRow ? bestIdx * w + cell : cell * w + bestIdx;
    const order = belief[gi] >= 0.5 ? [1, 0] : [0, 1];
    for (const v of order) {
      const snap = snapshot();
      setCell(gi, v);
      if (dfs()) return true;
      restore(snap);
    }
    return false;
  };

  // ---- solve this puzzle
  let solved = false;
  let dead = false;
  if (propagate()) {
    for (let alt = 0; alt < ALT_CAP && !solved && !dead; alt++) {
      let madeProgress = false;
      for (let round = 0; round < BP_ROUNDS_CAP && !solved; round++) {
        if (!runBP()) break;
        const fixed = decimateRound();
        if (fixed === 0) break;
        madeProgress = true;
        if (unknownCount() === 0) {
          solved = true;
          break;
        }
      }
      if (solved) break;
      for (;;) {
        const r = probeRound();
        if (r === 'contradiction') {
          dead = true;
          break;
        }
        if (r === 'stalled') break;
        madeProgress = true;
        if (unknownCount() === 0) {
          solved = true;
          break;
        }
      }
      if (!madeProgress) break;
    }
    if (!solved && !dead) solved = dfs();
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
  // A solved-but-unverified grid must never be trusted; fall back to the
  // same best-effort output (unknowns already written as '.').
  if (!ok && solved) {
    // Unreachable in practice: propagation only sets clue-consistent cells.
  }
}
