# Evolutionary Branch A-N (`@evo-a-603-chiral`) Report

## Objective
Seed from A1's verified Pareto knee `C=602, R=147` (`team_peak/basecamp/pareto_points/pareto_drop619_k15_s2_fable_u.txt`) and test S2 chiral/mirror-pair rule collapse around `C=602..603` to push `R < 64` (toward `(C=603, R=48)`), verified on `d=5..17` (`violated=0` on `R` and `mirror(R)`).

## Findings (Negative Result)
1. **Baseline Verification (`C=602, R=147`)**:
   - `pareto_drop619_k15_s2_fable_u.txt` on `pareto_drop619_k15_active.txt` passes `fast_compress --mode sep --no-cache` across `d=5..17` with `violated=0, thin=0` (`116.20s`).
2. **Chiral `a`-only Collapse (`C=602, R=77`)**:
   - Dropping the 70 `b`-mirror rules from `pareto_drop619_k15_s2_fable_u.txt` leaves `77` rules (`70` `a` + `7` unpaired), which fails immediately at `d=5` (`violated=361`) and `d=6` (`violated=7935`).
3. **Mirror-Pair Hull Collapse (`0/70` pairs survive `d=5..6`)**:
   - Testing component-wise hull merging `hull(r_a, r_b)` across all 70 mirror pairs in `pareto_drop619_k15_s2_fable_u.txt` (`hull_collapse.py`) yields `0/70` merges that pass `d=5..6` with `violated=0` (`R` remains `147`).

## Conclusion
`pareto_drop619_k15_s2_fable_u.txt` (`C=602, R=147`) is already `fable_u`-tight; S2 chiral/mirror-pair rule collapse cannot push `R` below `64` (or to `48`) at `C=602..603` under 2-ball discharging.
