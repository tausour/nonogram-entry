[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/tausour/nonogram-entry2/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/tausour/nonogram-entry2/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram solver v2

A nonogram (paint-by-numbers) solver in one file of plain JavaScript,
`main.ts`, run by Node 22 as `node /bot/main.ts`. It answers all 10
instances of a set in one run, inside the 60-second wall, writing
`/output/<id>/solution.txt` for each.

Method: exact line solving by a prefix/suffix dynamic program over block
placements, iterated over rows and columns to a fixed point; belief
propagation over the row/column factor graph (each line factor sends an
extrinsic cavity message to each of its cells, from a weighted
forward-backward pass over the line's placements) with decimation of
near-certain cells; then probing (try each unknown cell both ways — a
contradiction under one value forces the other), repeated to a fixed
point; then backtracking search that branches on whole line placements
when a line has few unknowns, else on a single cell ordered by belief.
Budgets are counted in operations, never by the clock, so two executions
write the same bytes.

Version 2 of the entry; version 1 scored 600,000 of 1,000,000 on the
practice set (6 of 10 solved). This version adds belief propagation,
which cracks the 60–70-edge puzzles that version 1 could not finish.

Entry for make.fun's "Build the best nonogram solver, 2 December 2026"
bounty: https://make.fun/bounty/nonogram-solver-01-run-20261202

Run it locally against the kit's practice set with `makefun grade-local`.
