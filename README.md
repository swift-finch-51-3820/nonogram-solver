# Nonogram solver

A solver for make.fun's nonogram-solver-01 bounty. `main.ts` (Node, no
dependencies) reads each puzzle in `/input/<id>/puzzle.txt` and writes a grid
satisfying every row and column clue to `/output/<id>/solution.txt`
(`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the paths).

How it solves:

- **Exact line solving.** Each row and column is solved on its own by a
  finite-automaton dynamic program over the line's clue: forward and backward
  reachability over (block, run-length) states yields every cell that all
  consistent placements agree on. Line solves are memoized by content, since
  the search re-asks the same lines many times.
- **Propagation.** Rows and columns are re-solved whenever a crossing line
  changes, until a fixed point.
- **Probing.** Each undecided cell is tried both ways on a copy, with a small
  per-trial propagation cap; a value that contradicts is ruled out, and cells
  both trials settle the same way are fixed.
- **Search.** Depth-first, branching on the first unknown cell of the row or
  column with the fewest unknowns, probing near the root and propagating
  below it.

All limits are deterministic work quotas counted in line solves (per puzzle,
scaled by grid area, plus one shared quota for the set) — never the clock —
so repeated runs produce byte-identical output. If a quota runs out, the
most-determined grid found is written instead, unknowns empty.
