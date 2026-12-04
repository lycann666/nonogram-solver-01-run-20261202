[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/lycann666/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/lycann666/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram Solver — make.fun nonogram-solver-01-run-20261202

A nonogram (paint-by-numbers) solver written from scratch in plain JavaScript
(Node 22, built-ins only, no dependencies). It reads the 10 puzzles of a set
from `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`) and writes one
`/output/<id>/solution.txt` per puzzle.

## How it works

1. **Exact line solving by DP.** For every row/column, prefix/suffix placement
   counts (capped) yield every cell forced by that line alone — forced-filled
   cells, forced-empty cells, and a contradiction check. This is O(n·k) per
   line using prefix sums and a difference array for per-cell filled counts.
   A queue propagates forced cells across rows and columns to a fixed point.
2. **Full-cell probing.** Every unknown cell is tried as filled and as empty
   under (seeded) line propagation; a value that contradicts is ruled out,
   forcing the other value. Rounds repeat while cells are forced, with an
   adaptive stop when probing stalls (it collapses the medium puzzles, where
   line solving alone leaves almost every cell unknown).
3. **Deterministic search.** If probing stalls, a recursive search branches
   on the most-constrained line's placements (or its most balanced cell),
   majority value first, with node/probe budgets scaled by puzzle size —
   never by the clock — so two runs are byte-identical. Every solution is
   verified against all row and column clues before it is written; if a
   puzzle exhausts its budget, a format-valid partial grid is written
   instead (0 points for that puzzle, but the entry still passes).

## Practice-set result (grade-local, `--driver process`)

- **Score 600,000** — 6 of 10 puzzles solved (i001–i006), all 10 answered in
  valid format. House baseline line-guess 1.0.0 scores 200,000 on the same
  set (i001, i003 only).
- **Time ~8.7 s / 8.8 s** per execution of the 60 s wall budget; the two
  executions reproduce byte for byte.

## Run locally

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT — see `LICENSE`.
