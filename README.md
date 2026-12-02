[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/tausour/nonogram-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/tausour/nonogram-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram solver

A nonogram (paint-by-numbers) solver in one file of plain JavaScript,
`main.ts`, run by Node 22 as `node /bot/main.ts`. It answers all 10
instances of a set in one run, inside the 60-second wall, writing
`/output/<id>/solution.txt` for each.

Method: exact line solving by a prefix/suffix dynamic program over block
placements, iterated over rows and columns to a fixed point; then probing
(try each unknown cell both ways — a contradiction under one value forces
the other), repeated to a fixed point; then backtracking search that
branches on whole line placements when a line has few unknowns, else on a
single cell. Budgets are counted in operations, never by the clock, so two
executions write the same bytes.

Local practice-set score: 600,000 of 1,000,000 (6 of 10 instances solved;
house baseline line-guess 1.0.0 scores 200,000 on the same set).

Entry for make.fun's "Build the best nonogram solver, 2 December 2026"
bounty: https://make.fun/bounty/nonogram-solver-01-run-20261202

Run it locally against the kit's practice set with `makefun grade-local`.
