# D3 (`@south-west-crossover`) Report: Pure-D (`subs = 0`) at `ring <= 14` Cannot Close Even at $R \to \infty$

## Executive Verdict

**Negative Result (Certified Farkas Obstruction):** Climbing onto the South Hill ($R = 450\text{--}1,200 \to \infty$) does **not** unlock 100% Pure-D (`subs = 0`, zero C-reducible ring contractions) discharging closure at `ring <= 14` on the `{5, 6, 7}` world.

Even with **all `8,894` `kc`-verified `Pure-D (ring <= 14)` configurations** (`2,991` `{5,6,7}`-only) and **arbitrary mirror-symmetric 2-ball edge discharging rules ($R \to \infty$)**, the `{5, 6, 7}` world has a **certified Farkas dual obstruction** with:
- **$t^* = 0.080042322688 > 0$**
- **`189` dual-support `{5, 6, 7}` 2-balls**, of which **`189 / 189` (`0 DEAD`)** survive full $p_{i,j}$ outer-ring instantiation (`check_pij_dual`)
- **Exact edge balance:** $\max_e |(A^T \lambda)_e| = 4.636 \times 10^{-16}$ across `244` mirror-symmetric edge classes, $\sum \lambda = 1$, and $\sum \lambda_i (6 - d_i) = 0.080042322688$.

Consequently, there is **no** Pure-D (`subs = 0`) `(C, R)` crossover ridge connecting the South Hill (`ring <= 14`, e.g. `AH-77` at `(1476, 487)`) into the West Pure-D Canyon (`ring >= 15/16`). South Hill closure at `ring <= 14` strictly depends on C-reducible (`subs > 0`) configurations, while Pure-D closure strictly requires `ring >= 15/16` regardless of rule count `R`.

---

## 1. `kc`-Verified Pure-D (`ring <= 14`) Bank

From the read-only megapool (`megapool_meta.json`, `12,068` total configurations, `11,436` `kind == "D"`), we extracted all **`8,894`** `kind == "D"` configurations with `ring <= 14`:
- Ring distribution: `r=6: 6`, `r=7: 7`, `r=8: 31`, `r=9: 47`, `r=10: 134`, `r=11: 361`, `r=12: 1176`, `r=13: 2728`, `r=14: 4404`.
- **`kc` verification (`verify_pured_r14.py` + `RSST_582` `kc` pass):** **`8,894 / 8,894` (`100%`)** verified `D=true` (`subs = 0`). Saved in [active_pured_r14_kc.txt](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/active_pured_r14_kc.txt) (`8,894` IDs).
- **`{5,6,7}`-only subset:** **`2,991`** configurations have all interior degrees in `{5, 6, 7}`.

---

## 2. `{5, 6, 7}`-World 2-Ball Enumeration & $p_{i,j}$-Oracle LP

1. **Enumeration ([world567_pured.cpp](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/world567_pured.cpp)):**
   - Enumerated all **`396,654`** canonical dihedral `{5,6,7}` 2-balls `(d, w, s)` (`d=5: 6,273`, `d=6: 45,456`, `d=7: 344,925`).
   - Filtered against all `2,991` `{5,6,7}`-only `Pure-D (r<=14)` configurations embedding in `{0} U w U s`, leaving **`196,858`** surviving 2-balls ([surviving_567_2balls.txt](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/surviving_567_2balls.txt): `d=5: 2,000`, `d=6: 17,014`, `d=7: 177,844`) in `68.91s`.

2. **Two `anti_goodharting.md` Failure Modes Caught & Eliminated:**
   - **Pitfall 1 (Omitting $p_{i,j}$ outer-ring vertices):** Without checking $p_{i,j}$ embeddings, the LP produced a spurious `t* = 0.0625 = 1/16` obstruction whose `d=7` support row `5665757 / 5656776` was `0/729` alive (`DEAD`) once $p_{i,j}$ vertices were instantiated.
   - **Pitfall 2 (Omitting mirror symmetry on dihedral-deduplicated rows):** Without enforcing `w(e) == w(mirror(e))`, chiral edge variables exploited the single-orientation dihedral representatives in `surviving_567_2balls.txt` to report a spurious `t* = 0` (`max_viol = 3.908e-14`), which immediately failed symmetrization at `SCALE 60` (`max_viol = 331`, `24,965` violated rows).

3. **Exact Mirror-Symmetric + $p_{i,j}$-Oracle Row Generation ([solve_567_pij_lazy.py](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/solve_567_pij_lazy.py)):**
   - Across `17` lazy $p_{i,j}$-oracle rounds (`check_pij_dual`), `1,092` $p_{i,j}$-dead 2-balls were pruned from `active_set` (`26,475` active rows, `max_viol = 5.995e-14`, `add = 0` across all `195,766` non-dead rows).
   - Converged to **`t* = 0.0800423227`** with `189` dual-support rows (`0 DEAD, 189 ALIVE`). Saved in [lp_567_pij_verified.json](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/lp_567_pij_verified.json).

---

## 3. Independent Verification & Empirical `fast_compress_3b` Baseline

- **Farkas Dual Verification ([verify_farkas_567.py](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/verify_farkas_567.py)):**
  - `Dual support size: 189`, `Sum(lam) = 1.000000000000`
  - `Degree masses`: `d=5: 0.401855486435`, `d=6: 0.276331349817`, `d=7: 0.321813163748`
  - `Excess lam*(6-d) = 0.080042322688`
  - `Max |A^T lam|_e = 4.636e-16` across `244` distinct edge classes
  - `Independent p_{i,j} check: 189 ALIVE, 0 DEAD (of 189)`

- **Empirical `fast_compress_3b --mode sep --degs 5,6,7` on `AH-77` (`rules_c1476_487.txt`, `R = 487`):**
  - Evaluated against all `8,894` `kc`-verified `Pure-D (r<=14)` configs (`active_pured_r14_kc.txt`):
    - `d=5`: `0 / 377` violated (`0.31s`)
    - `d=6`: `511 / 1,505` violated (`10.17s`)
    - `d=7`: `9,099` violated (`5,895` words, `144.27s`)
    - Total: **`9,610` violated words** (`exit code 1`, `156.53s`).

---

## 4. Artifacts in `team_south/west_crossover/`

- [active_pured_r14_kc.txt](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/active_pured_r14_kc.txt) — `8,894` `kc`-verified `D=true` (`ring <= 14`) IDs
- [world567_pured.cpp](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/world567_pured.cpp) — `{5,6,7}` 2-ball enumerator & `0+w+s` filter
- [check_pij_dual.cpp](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/check_pij_dual.cpp) — multithreaded $p_{i,j}$ outer-ring survival oracle
- [solve_567_pij_lazy.py](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/solve_567_pij_lazy.py) — mirror-symmetric lazy $p_{i,j}$-oracle LP solver
- [lp_567_pij_verified.json](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/lp_567_pij_verified.json) — certified Farkas dual obstruction (`t* = 0.0800423227`, `189` support rows)
- [verify_farkas_567.py](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/verify_farkas_567.py) — independent dual balance & $p_{i,j}$ survival verifier
- [measured_points.json](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/measured_points.json) — empty `measured_points` (no `violated=0` Pure-D `r<=14` point exists) + obstruction metadata
- [REPORT.md](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/REPORT.md) — this report
