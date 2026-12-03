// Nonogram solver: exact line solving by a finite-automaton DP over each line's clue,
// constraint propagation between rows and columns, probing (each undecided cell tried
// both ways on a copy; a value that contradicts is ruled out, and cells both trials
// settle the same way are fixed), and depth-first search with probing at every node.
// All limits are deterministic work quotas counted in line solves, never the clock,
// so two runs on the same input produce byte-identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Line solving.
//
// A clue is a list of block lengths. Reading a line left to right is a walk
// through states (j, r): j blocks fully placed, and r cells of block j already
// filled (r = 0 means "in the gap before block j"). A filled cell advances r
// inside a block; an empty cell is allowed in a gap, or right after a block is
// complete (it is then the separator that closes the block). Forward and
// backward reachability over these states gives, for every cell, whether some
// consistent placement fills it and whether some consistent placement leaves
// it empty; a cell that only one placement class reaches is forced.
//
// Scratch buffers are module-level and grown on demand; solveLine is not
// re-entrant (propagation is strictly sequential), so sharing them is safe.
let scrF = new Int32Array(0); // forward reachable states, (L+1) x S
let scrB = new Int32Array(0); // backward reachable states, (L+1) x S
let scrFillNext = new Int32Array(0);
let scrEmptyNext = new Int32Array(0);
let scrBase = new Int32Array(0);

/**
 * Solve one line exactly. `line` holds the current cell values (length L),
 * `clue` the block lengths. Forced values are written into `out` (cells that
 * stay undecided keep their input value). Returns false on contradiction.
 */
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  // State ids: id(j, r) = base[j] + r, where base[j] counts the states of the
  // blocks before j (each block j owns clue[j] + 1 states: r = 0..clue[j]).
  // One extra state, id(k, 0), sits after the last block.
  if (scrBase.length < k + 1) scrBase = new Int32Array(k + 1);
  const base = scrBase;
  base[0] = 0;
  for (let j = 0; j < k; j++) base[j + 1] = base[j] + clue[j] + 1;
  const S = base[k] + 1;
  const need = (L + 1) * S;
  if (scrF.length < need) {
    scrF = new Int32Array(need);
    scrB = new Int32Array(need);
  }
  if (scrFillNext.length < S) {
    scrFillNext = new Int32Array(S);
    scrEmptyNext = new Int32Array(S);
  }
  const F = scrF;
  const B = scrB;
  F.fill(0, 0, need);
  B.fill(0, 0, need);
  // Transitions out of every state.
  for (let j = 0; j <= k; j++) {
    const maxR = j < k ? clue[j] : 0;
    for (let r = 0; r <= maxR; r++) {
      const s = base[j] + r;
      scrFillNext[s] = j < k && r < clue[j] ? s + 1 : -1;
      if (r === 0) scrEmptyNext[s] = s; // still in the gap: empty keeps the state
      else if (r === clue[j]) scrEmptyNext[s] = base[j + 1]; // separator closes block j
      else scrEmptyNext[s] = -1; // inside a block an empty cell is impossible
    }
  }
  // Forward pass: F[i * S + s] = state s reachable after consuming cells [0, i).
  F[0] = 1;
  for (let i = 0; i < L; i++) {
    const cur = i * S;
    const nxt = (i + 1) * S;
    const cell = line[i];
    for (let s = 0; s < S; s++) {
      if (F[cur + s] === 0) continue;
      if (cell !== EMPTY) {
        const t = scrFillNext[s];
        if (t >= 0) F[nxt + t] = 1;
      }
      if (cell !== FILLED) {
        const t = scrEmptyNext[s];
        if (t >= 0) F[nxt + t] = 1;
      }
    }
  }
  // Accepting states at the end: all blocks placed, with or without a
  // trailing separator consumed.
  const acceptA = base[k];
  const acceptB = k > 0 ? base[k - 1] + clue[k - 1] : -1;
  if (F[L * S + acceptA] === 0 && (acceptB < 0 || F[L * S + acceptB] === 0)) return false;
  // Backward pass: B[i * S + s] = the suffix [i, L) can be consumed from s
  // and finish in an accepting state.
  B[L * S + acceptA] = 1;
  if (acceptB >= 0) B[L * S + acceptB] = 1;
  for (let i = L - 1; i >= 0; i--) {
    const cur = i * S;
    const nxt = (i + 1) * S;
    const cell = line[i];
    for (let s = 0; s < S; s++) {
      let ok = 0;
      if (cell !== EMPTY) {
        const t = scrFillNext[s];
        if (t >= 0 && B[nxt + t] === 1) ok = 1;
      }
      if (ok === 0 && cell !== FILLED) {
        const t = scrEmptyNext[s];
        if (t >= 0 && B[nxt + t] === 1) ok = 1;
      }
      B[cur + s] = ok;
    }
  }
  // Deduce each cell from the states that are both forward- and
  // backward-reachable around it.
  for (let i = 0; i < L; i++) {
    const cur = i * S;
    const nxt = (i + 1) * S;
    let canFill = 0;
    let canEmpty = 0;
    for (let s = 0; s < S; s++) {
      if (F[cur + s] === 0) continue;
      if (canFill === 0) {
        const t = scrFillNext[s];
        if (t >= 0 && B[nxt + t] === 1) canFill = 1;
      }
      if (canEmpty === 0) {
        const t = scrEmptyNext[s];
        if (t >= 0 && B[nxt + t] === 1) canEmpty = 1;
      }
      if (canFill === 1 && canEmpty === 1) break;
    }
    if (canFill === 0 && canEmpty === 0) return false;
    if (canFill === 1 && canEmpty === 0) out[i] = FILLED;
    else if (canEmpty === 1 && canFill === 0) out[i] = EMPTY;
    else out[i] = line[i];
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation: solve dirty rows and columns until a fixed point. `budget`
// (optional) counts line solves in budget.used; when it runs out, propagation
// stops early with status 'stuck' and budget.over set. Returns 'solved',
// 'stuck' or 'contradiction'; mutates `grid`.
//
// Line solves are memoized by content: probing trials re-ask the same lines
// over and over, and solveLine is a pure function of (line, clue). The cache
// key is the line index (rows and columns numbered separately) plus an FNV
// hash of the line's cells; a hit still counts as one line solve for the
// budget, it is just cheaper in wall time.

const lineCache = new Map();
function solveLineCached(line, clue, out, keyBase) {
  let h = (keyBase * 2654435761) >>> 0;
  for (let i = 0; i < line.length; i++) {
    h ^= line[i] + 1;
    h = Math.imul(h, 16777619) >>> 0;
  }
  const key = keyBase * 4294967296 + h;
  const hit = lineCache.get(key);
  if (hit !== undefined) {
    let same = hit.src.length === line.length;
    for (let i = 0; same && i < line.length; i++) {
      if (hit.src[i] !== line[i]) same = false;
    }
    if (same) {
      if (hit.out === null) return false;
      out.set(hit.out);
      return true;
    }
  }
  const ok = solveLine(line, clue, out);
  if (lineCache.size > 60000) lineCache.clear();
  lineCache.set(key, { src: line.slice(0, line.length), out: ok ? out.slice(0, line.length) : null });
  return ok;
}

function propagate(p, grid, rowDirty, colDirty, budget) {
  const W = p.width;
  const H = p.height;
  const line = new Int8Array(Math.max(W, H));
  const out = new Int8Array(Math.max(W, H));
  for (;;) {
    let changed = false;
    for (let y = 0; y < H; y++) {
      if (rowDirty[y] === 0) continue;
      rowDirty[y] = 0;
      let open = 0;
      for (let x = 0; x < W; x++) {
        line[x] = grid[y * W + x];
        if (line[x] === UNKNOWN) open++;
      }
      if (open === 0) continue;
      if (budget !== null) {
        if (budget.used >= budget.limit) {
          budget.over = true;
          return 'stuck';
        }
        budget.used++;
      }
      if (!solveLineCached(line.subarray(0, W), p.rows[y], out, y + 1)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (out[x] !== line[x]) {
          grid[y * W + x] = out[x];
          colDirty[x] = 1;
          changed = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (colDirty[x] === 0) continue;
      colDirty[x] = 0;
      let open = 0;
      for (let y = 0; y < H; y++) {
        line[y] = grid[y * W + x];
        if (line[y] === UNKNOWN) open++;
      }
      if (open === 0) continue;
      if (budget !== null) {
        if (budget.used >= budget.limit) {
          budget.over = true;
          return 'stuck';
        }
        budget.used++;
      }
      if (!solveLineCached(line.subarray(0, H), p.cols[x], out, -(x + 1))) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (out[y] !== line[y]) {
          grid[y * W + x] = out[y];
          rowDirty[y] = 1;
          changed = true;
        }
      }
    }
    if (!changed) break;
  }
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] === UNKNOWN) return 'stuck';
  }
  // No unknown cell left, but a line that filled up was skipped above, so
  // 'solved' still has to be earned: every line must match its clue.
  return verify(p, grid) ? 'solved' : 'contradiction';
}

function propagateAll(p, grid, budget) {
  const dr = new Uint8Array(p.height).fill(1);
  const dc = new Uint8Array(p.width).fill(1);
  return propagate(p, grid, dr, dc, budget);
}

/**
 * Line solving with one cell set, on a copy: the copy and its status. The
 * trial's own propagation is capped at `trialLimit` line solves: a capped
 * trial is only 'stuck', never wrong — every cell it settles is a sound
 * deduction from the assumption, and a contradiction it finds is real.
 * The trial's spending is charged to the shared `budget`.
 */
function trial(p, grid, cell, value, budget, trialLimit) {
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(p.height);
  const dc = new Uint8Array(p.width);
  dr[(cell / p.width) | 0] = 1;
  dc[cell % p.width] = 1;
  const mini = { used: 0, limit: trialLimit, over: false };
  const status = propagate(p, g, dr, dc, mini);
  budget.used += mini.used;
  if (budget.used >= budget.limit) budget.over = true;
  return { grid: g, status };
}

// ---------------------------------------------------------------------------
// Probing: propagate, then try each undecided cell both ways on copies. A
// value whose trial contradicts is ruled out (the other trial's grid is
// adopted); cells both trials settle identically are fixed. Passes repeat
// while anything moves. Mutates `grid`; returns 'solved', 'stuck' or
// 'contradiction'. Trials are capped per pass, most-constrained lines first.

function probe(p, grid, budget, capCells) {
  const W = p.width;
  const H = p.height;
  let status = propagateAll(p, grid, budget);
  if (status !== 'stuck' || budget.over) return status;
  // Order cells by the tighter of their row/column unknown counts.
  const rowOpen = new Int32Array(H);
  const colOpen = new Int32Array(W);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        rowOpen[y]++;
        colOpen[x]++;
      }
    }
  }
  const cells = [];
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] === UNKNOWN) cells.push(i);
  }
  cells.sort((a, b) => {
    const ka = Math.min(rowOpen[(a / W) | 0], colOpen[a % W]);
    const kb = Math.min(rowOpen[(b / W) | 0], colOpen[b % W]);
    return ka - kb || a - b;
  });
  const cap = Math.min(cells.length, capCells);
  for (let moved = true; moved; ) {
    moved = false;
    for (let n = 0; n < cap; n++) {
      const cell = cells[n];
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(p, grid, cell, FILLED, budget, 64);
      if (budget.over) return 'stuck';
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(p, grid, cell, EMPTY, budget, 64);
      if (budget.over) return 'stuck';
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          status = propagateAll(p, grid, budget);
          if (status !== 'stuck' || budget.over) return status;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// Search: depth-first, probing at every node, branching on the first unknown
// cell of the row or column with the fewest unknown cells. `best` remembers
// the most-determined grid seen, as the fallback answer if the budget runs
// out.

function search(p, grid, budget, best) {
  const W = p.width;
  const H = p.height;
  const capCells = p.width * p.height > 2500 ? 300 : 900;
  const visit = (g, depth) => {
    // Probing is powerful but dear; below the first few levels plain
    // propagation carries the search.
    const status = depth <= 3 ? probe(p, g, budget, capCells) : propagateAll(p, g, budget);
    if (status === 'contradiction' || budget.over) return null;
    let unknowns = 0;
    let branchCell = -1;
    let branchOpen = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
        if (g[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      unknowns += n;
      if (n > 0 && n < branchOpen) {
        branchOpen = n;
        branchCell = first;
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        if (g[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < branchOpen) {
        branchOpen = n;
        branchCell = first;
      }
    }
    if (unknowns < best.unknowns) {
      best.unknowns = unknowns;
      best.grid.set(g);
    }
    if (status === 'solved') return g;
    for (const v of [FILLED, EMPTY]) {
      const child = g.slice();
      child[branchCell] = v;
      const found = visit(child, depth + 1);
      if (found !== null) return found;
      if (budget.over) return null;
    }
    return null;
  };
  return visit(grid, 0);
}

/** Whether a fully determined grid satisfies every clue. */
function verify(p, grid) {
  const W = p.width;
  const H = p.height;
  const clueOf = (get, n) => {
    const out = [];
    let run = 0;
    for (let i = 0; i < n; i++) {
      if (get(i) === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(clueOf((x) => grid[y * W + x], W), p.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    if (!same(clueOf((y) => grid[y * W + x], H), p.cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Driver.

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (s) => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function solvePuzzle(p, globalBudget) {
  const area = p.width * p.height;
  // Per-puzzle line-solve budget grows with the grid; the shared budget
  // keeps the whole set bounded even if several puzzles turn out hard.
  const own = area <= 900 ? 50000 : area <= 2500 ? 300000 : 600000;
  const budget = { used: 0, limit: Math.min(own, globalBudget.limit - globalBudget.used), over: false };
  if (budget.limit < 0) budget.limit = 0;
  const grid = new Int8Array(area);
  const status = propagateAll(p, grid, budget);
  let solved = null;
  if (status === 'solved') solved = grid;
  else if (status === 'stuck' && !budget.over) {
    const best = { grid: grid.slice(), unknowns: Infinity };
    let count = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) count++;
    best.unknowns = count;
    solved = search(p, grid, budget, best);
    if (solved === null) {
      globalBudget.used += budget.used;
      return best.grid; // partial progress; unknown cells are written empty
    }
  }
  globalBudget.used += budget.used;
  if (solved !== null && verify(p, solved)) return solved;
  return grid;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const globalBudget = { used: 0, limit: 3000000 };
for (const id of readdirSync(I).sort()) {
  const p = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(p, globalBudget);
  const rows = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
