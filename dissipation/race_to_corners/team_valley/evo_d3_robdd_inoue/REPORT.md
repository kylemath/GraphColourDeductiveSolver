# Evolutionary Branch D3 (`@evo-d3-robdd-inoue`): $O(n \log n)$ Inoue Bridge Analysis

## 1. Seed Reproduction (`C=633, R=64`)
We seeded from `team_valley/dag_bdd/` (`dag_bdd_engine color-bench`) using `active_633.txt` and `regC_k45_fable_u.txt` (`C=633, R=64`) across `n = 1,000 .. 100,000` (see [seed_jobs.txt](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/evo_d3_robdd_inoue/seed_jobs.txt) and [seed_out.json](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/evo_d3_robdd_inoue/seed_out.json)):

- **$n = 100,000$ (seed 1)**: `ops = 47,632,022` (**`Z = 7.678`**)
  - Discharging (`dis`): `29,828,798` (`62.6%`)
  - Rotation/Occurrence (`rot`): `9,905,580` (`20.8%`)
  - Kempe (`kmp`): `4,133,548` (`8.7%`)
  - Reduction (`red`): `~3,764,096` (`7.9%`)
- **$n = 100,000$ (`hub9`)**: `ops = 48,570,597` (`Z = 7.686`).

## 2. Verdict on Closing `Z = 7.68 -> 6.23` (or `6.80`) via `EV-ROBDD + Outside-854 / C=633..854`
**Negative result / Blocker**:
1. **No `Outside-854` (`C=854, R=79`) dataset exists in `/Users/fulkanjou/GraphColour/dissipation/`**: Searching the workspace for `854`, `inoue`, and `outside` returned no configuration or rule files.
2. **Quantitative Gap Analysis**:
   - Closing `Z = 7.68 -> 6.80` at $n = 100,000$ requires a **`7.6×` reduction** in total operations (`47.63M -> 6.31M`).
   - Closing `Z = 7.68 -> 6.23` (Inoue 2026) at $n = 100,000$ requires a **`28.0×` reduction** in total operations (`47.63M -> 1.70M`).
   - In `dag_bdd_engine`, `D2D_AUTOMATON_BYTECODE` is already $O(n)$ in graph size ($\alpha \approx 1.008$) and $O(1)$ in $R$. Even if Kempe recoloring were completely eliminated (`kmp = 0`), total operations would only drop from `47.63M` (`Z = 7.678`) to `43.50M` (`Z = 7.638`), a `-0.040` change in `Z`.
   - Therefore, changing `(C, R)` along `C = 633..854` within `dag_bdd_engine`'s operation model cannot close the `Z = 7.68 -> 6.23` (or `6.80`) gap. Closing that gap requires a fundamentally different operation model (e.g., Inoue 2026's $O(n \log n)$ algorithm without per-vertex 2-ball/3-ball discharging/rotocc loops), not a `(C=854, R=79)` rule bank on `EV-ROBDD`.
