// Nonogram solver: exact line solving by a finite-automaton DP over each line's clue,
// constraint propagation between rows and columns to a fixed point, then depth-first
// search (branching on the most constrained line) with propagation at every node.
// All limits are deterministic work quotas (search nodes), never the clock, so two
// runs of this program on the same input produce byte-identical output.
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
  const base = new Int32Array(k + 1);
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
// Propagation: solve dirty rows and columns until a fixed point. Returns
// 'solved', 'stuck' or 'contradiction'; mutates `grid`.

function propagate(p, grid, rowDirty, colDirty) {
  const W = p.width;
  const H = p.height;
  const line = new Int8Array(Math.max(W, H));
  const out = new Int8Array(Math.max(W, H));
  let anyUnknown = false;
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
      if (!solveLine(line.subarray(0, W), p.rows[y], out)) return 'contradiction';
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
      if (!solveLine(line.subarray(0, H), p.cols[x], out)) return 'contradiction';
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
  anyUnknown = false;
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] === UNKNOWN) {
      anyUnknown = true;
      break;
    }
  }
  return anyUnknown ? 'stuck' : 'solved';
}

// ---------------------------------------------------------------------------
// Search: depth-first, propagation at every node, branching on the first
// unknown cell of the row or column with the fewest unknown cells. `quota`
// bounds the number of branch nodes; `best` remembers the most-determined
// grid seen, as the fallback answer if the quota runs out.

function search(p, grid, quota, best) {
  const W = p.width;
  const H = p.height;
  const visit = (g, rowDirty, colDirty) => {
    const status = propagate(p, g, rowDirty, colDirty);
    if (status === 'contradiction') return null;
    // Count unknowns and find the most constrained line in the same scan.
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
    if (quota.nodes <= 0) return null;
    quota.nodes--;
    const bx = branchCell % W;
    const by = (branchCell / W) | 0;
    for (const v of [FILLED, EMPTY]) {
      const child = g.slice();
      child[branchCell] = v;
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      dr[by] = 1;
      dc[bx] = 1;
      const found = visit(child, dr, dc);
      if (found !== null) return found;
      if (quota.nodes <= 0) return null;
    }
    return null;
  };
  const dr = new Uint8Array(H).fill(1);
  const dc = new Uint8Array(W).fill(1);
  return visit(grid, dr, dc);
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

function solvePuzzle(p, globalQuota) {
  const area = p.width * p.height;
  // Per-puzzle node quota grows with the grid; the shared quota keeps the
  // whole set bounded even if several puzzles turn out hard.
  const own = area <= 900 ? 4000 : area <= 2500 ? 12000 : 30000;
  const quota = { nodes: Math.min(own, Math.max(globalQuota.nodes, 0)) };
  const spentBefore = quota.nodes;
  const best = { grid: new Int8Array(area), unknowns: Infinity };
  const solved = search(p, new Int8Array(area), quota, best);
  globalQuota.nodes -= spentBefore - quota.nodes;
  if (solved !== null && verify(p, solved)) return solved;
  return best.grid; // partial progress; unknown cells are written empty
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const globalQuota = { nodes: 120000 };
for (const id of readdirSync(I).sort()) {
  const p = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(p, globalQuota);
  const rows = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
