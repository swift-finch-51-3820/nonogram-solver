# Nonogram solver

A solver for make.fun's nonogram-solver-01 bounty. `main.ts` (Node, no
dependencies) reads each puzzle in `/input/<id>/puzzle.txt` and writes a grid
satisfying every row and column clue to `/output/<id>/solution.txt`
(`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the paths).

How it solves:

- **Exact line solving.** Each row and column is solved on its own by a
  finite-automaton dynamic program over the line's clue: forward and backward
  reachability over (block, run-length) states yields every cell that all
  consistent placements agree on.
- **Propagation.** Rows and columns are re-solved whenever a crossing line
  changes, until a fixed point.
- **Search.** If propagation stalls, depth-first search branches on the first
  unknown cell of the row or column with the fewest unknowns, propagating at
  every node.

Search is bounded by deterministic node quotas (per puzzle, scaled by grid
area, plus one shared quota for the set) — never by the clock — so repeated
runs produce byte-identical output. If a quota runs out, the most-determined
grid found is written instead, unknowns empty.
