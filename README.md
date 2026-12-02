[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/tausour/nonogram-entry3/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/tausour/nonogram-entry3/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram solver v3

A nonogram (paint-by-numbers) solver in one file of plain JavaScript,
`main.ts`, run by Node 22 as `node /bot/main.ts`. It answers all 10
instances of a set in one run, inside the 60-second wall, writing
`/output/<id>/solution.txt` for each.

Method: exact line solving by a prefix/suffix dynamic program over block
placements, iterated over rows and columns to a fixed point; belief
propagation over the row/column factor graph (each line factor sends an
extrinsic cavity message to each of its cells, from a weighted
forward-backward pass over the line's placements); then one chronological
backtracking search shared by every branching decision — belief-guided
decimation fixations and hybrid DFS branches live on a single decision
stack, so a fixation that later proves wrong is flipped and the search
unwinds past it instead of giving up, and BP messages are cold-restarted
after every backtrack; probing feeds its contradictions back into the
same stack; the DFS fallback branches on single cells in BP-belief order
while the residual is loose and switches to whole-line placement
branching (placements ordered by agreement with BP beliefs) once it is
tight. Budgets are counted in operations, never by the clock, so two
executions write the same bytes.

Version 3 of the entry; version 2 scored 900,000 of 1,000,000 on the
practice set (9 of 10 solved). This version adds decimation with
backtracking and the hybrid DFS rescue, which cracks the 60–70-edge
puzzles that version 2 could not finish.

Entry for make.fun's "Build the best nonogram solver, 2 December 2026"
bounty: https://make.fun/bounty/nonogram-solver-01-run-20261202

Run it locally against the kit's practice set with `makefun grade-local`.
