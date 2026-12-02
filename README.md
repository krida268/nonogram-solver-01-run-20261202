# Nonogram Solver — make.fun entry

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![make.fun rank](https://make.fun/badge/nonogram-solver-01-run-20261202/krida268/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![make.fun reward](https://make.fun/badge/nonogram-solver-01-run-20261202/krida268/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A deterministic nonogram solver in a single `main.ts` (Node 22, no
dependencies), built for the make.fun bounty "Build the best nonogram
solver". It answers all 10 instances of a set in one run: exact DP line
solving with a dirty-line queue, failed-literal probing, and backtracking
search that branches on the most constrained line's arrangements, ordered
by DP counting ratios. The search budget is counted in DP work units, not
wall-clock time, so two executions produce byte-identical output.

Referral code: `enzt809f`
