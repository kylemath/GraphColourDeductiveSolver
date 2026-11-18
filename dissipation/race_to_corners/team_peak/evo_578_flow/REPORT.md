# Evolutionary Branch A-NW (`evo_578_flow`) Report

- **Seed**: `team_peak/basecamp/rules/tier_s2_hull_c587_254.txt` (`C=587`, `R=254`, full-$S^2$).
- **Workspace**: `/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/evo_578_flow/`
- **Engine**: `fast_compress --mode sep` (`d=5..17`, `--no-cache`, `--threads 8`).

## Results Summary (Negative / Blocker)

1. **`C=582` (`swarm_3ball/frontier/active_582.txt`, drops `61, 315, 388, 500, 502`)**:
   - **Baseline (`tier_s2_hull_c587_254.txt`)**: `violated=115` (`d=7`: 28, `d=8`: 87; `d=5,6,9..17`: 0), `94.23s` (8 threads).
   - **Benders MILP (`[SEED_254, SEED_306, RULES_588]`, 892 unique parts)**: **INFEASIBLE** at Iter 1 (`115/115` cuts have `0` firing rules in the 892-part pool).
   - **1-ball rule synthesis (`cand_c582_1ball.txt`, 264 parts)**: Adding 10 1-ball rules for the 10 `(d, link)` patterns drives `d=8` to `0` violated, but overloads `d=5,6,7` (`74, 1788, 2079`; `total=3941` violated, `83.20s`).
   - **Benders MILP (`[SEED_254, SEED_306, cand_c582_1ball.txt]`, 362 parts, R and mirror(R))**: Iter 1 `R=10` (`R_viol=1437, M_viol=1255`), Iter 2 `R=18` (`R_viol=9177, M_viol=6631`), Iter 3 `R=35` (`R_viol=11657, M_viol=10165`), Iter 4 **INFEASIBLE**.

2. **`C=579` (`swarm_3ball/frontier/active_579_test.txt`, drops `335, 338, 341, 347, 359, 360, 394, 395, 412`, adds `1867`)**:
   - **Baseline (`tier_s2_hull_c587_254.txt`)**: `violated=2440` (all at `d=8`; `d=5..7, 9..17`: 0), `94.25s` (8 threads).
   - **Benders MILP (`[SEED_254, SEED_306, RULES_588]`, 892 unique parts)**: **INFEASIBLE** at Iter 1.

## Conclusion
Dropping to `C=582` or `C=579` in 2-ball closed-kite space (`fast_compress`, `SCALE 60`) cannot be closed by Benders MILP over `[SEED_254, SEED_306, RULES_588]` or 1-ball rule synthesis without overloading `d=5..7`. Closing `C=578..582` requires either 3-ball splits (`fast_compress_3b`, `SCALE 420`) or a larger 2-ball rule-synthesis pool.
