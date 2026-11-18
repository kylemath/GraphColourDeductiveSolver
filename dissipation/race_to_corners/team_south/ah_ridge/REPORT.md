# Party D1 (`@south-ah-ridge`) — 1970s Appel–Haken–Koch Ridge Archeology & High-South-Ridge Probe

**Workspace**: `/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge/`  
**Engine & Tools**: `fast_compress` (`d = 5..17`, `tail_d0 = 15`, `SCALE 60`), `kc` (`ring <= 14`), `scipy.optimize.milp`  

---

## 1. Executive Summary
1. **Reconstructed & Certified `AH-77 (1476, 487)` and `AHK-76 (1936, 487)`**: Using `kc`-verified ring `<= 14` configurations and mirror-closed Benders/MILP pruning from `synth_rules_588.txt` (`604 -> 487`), both `rules_c1476_487.txt` and `rules_c1936_487.txt` pass full `fast_compress --mode cert` across **`d = 5..17`** (`tail_d0 = 15`, `0` violations, weighted mirror-closed).
2. **Why the 1970s Ridge Sits at High `Z`**:
   - **Above minimal compression**: Within the `synth_rules_588.txt` basis alone, MILP needs only `331` parts at `C = 1,476` and `299` parts at `C = 1,936`, so `R = 487` carries redundant rule checks (`~39` firings/word).
   - **Diminishing config utilization**: Climbing from `C = 1,100 -> 1,476 -> 1,936` drops config utilization (`56.91% -> 45.87% -> 41.68%`) while `kc` reducibility work (`kc_classes_sum: 44.5M -> 52.9M -> 69.0M`) grows linearly and `dfs_nodes` plateaus at `2.78B–2.91B`, locking `log10(ops)` at **`11.03–11.18`** (measured `dfs_nodes * avg_firings + kc_classes + kc_ext`).
3. **High-South-Ridge Probe (`C = 1,500..2,400, R = 500..1,150`)**:
   - At `R = 604`, `C = 1,100, 1,476, 1,936, 2,200, 2,400` all pass full `d = 5..17` (`violated = 0`).
   - Pushing `R` up to `850 / 1,000 / 1,150` by splitting broad spoke intervals into localized sub-rules causes `PreparedDFS` branching to explode (**32x more DFS nodes at `d = 7`** for `R = 850` vs `R = 487`: `2.68B` vs `83.9M` nodes).
   - **Verdict**: Climbing higher up the South Hill does **not** open a lower-cost saddle pass; the South Ridge is a **true local saddle ridge**.

---

## 2. `kc` Verification of the Ring `<= 14` Configuration Pool
- Script: [`verify_kc_pool.py`](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge/verify_kc_pool.py)
- Output: [`kc_pool_ring14.json`](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge/kc_pool_ring14.json)
- Verified all `4,090` configurations with `ring <= 14` in `pool_configs.json` in `1,065.33s` (8 threads):
  - `D=true`: **`3,463`** (`3,214` external `E2_CAND` + `249` RSST `D=true`)
  - `RSST` core: `633` (`249` `D=true` + `384` `C`-reducible)

---

## 3. Verified South Ridge Points & Telemetry

### 3.1 Full `d = 5..17` Certificate Metrics (`measure_south_metrics.py`)
| Point | `C` | `R` | `mirror_closed` | `dfs_nodes` | `kill_leaves` / total | Hit Rate | Distinct Cfgs Used | Config Util | Avg Firings/Word | `kc_classes_sum` | `log10(ops)` (`Z`) |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `c1100_604` | 1,100 | 604 | `True` | 3,765,935,704 | 238.9M / 2,693.1M | 8.87% | 626 | 56.91% | 40.13 | 44,526,452 | **11.179** |
| `c1476_487` (`AH-77`) | 1,476 | 487 | `True` | 2,778,851,582 | 189.2M / 1,984.5M | 9.53% | 677 | 45.87% | 38.90 | 52,852,596 | **11.034** |
| `c1936_487` (`AHK-76`) | 1,936 | 487 | `True` | 2,914,673,401 | 196.6M / 2,086.2M | 9.43% | 807 | 41.68% | 39.23 | 69,017,446 | **11.059** |

- **LP Slack (`SCALE 60`, `3,065` sampled `d=5..11` words)**: `ub0_min = -204`, `ub0_median = -78`, `min_margin_ub0_le0 = 0`, `mean_margin_ub0_le0 = 100.1` across all three points.

### 3.2 Full `d = 5..17` Separator Sweep at `R = 604` (`test_south_banks.py`)
All five high-`C` banks (`active_588` + `ext_D`) passed `fast_compress --mode sep` across `d = 5..17` (`tail_d0 = 15`, `violated = 0`, `thin = 0`):
- `C = 1,100`: `538.78s` ([`rules_c1100_604.txt`](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge/rules_c1100_604.txt))
- `C = 1,476`: `484.53s` ([`rules_c1476_604.txt`](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge/rules_c1476_604.txt))
- `C = 1,936`: `490.16s` ([`rules_c1936_604.txt`](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge/rules_c1936_604.txt))
- `C = 2,200`: `525.72s` ([`rules_c2200_604.txt`](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge/rules_c2200_604.txt))
- `C = 2,400`: `371.63s` ([`rules_c2400_604.txt`](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge/rules_c2400_604.txt))

### 3.3 High-`R` Probe (`R = 850, 1000, 1150`) — Branching Explosion
Splitting broad spoke intervals into localized sub-rules (`build_south_ridge.py`) preserved `d = 5..7` correctness (`violated = 0`) but caused `PreparedDFS` branching to explode:
- `C = 1,936, R = 850` (`cert`): `d = 6` jumped `362,647 -> 2,879,290` nodes (`7.9x`); `d = 7` jumped `83,923,951 -> 2,680,816,968` nodes (**`31.9x`**, `272.17s` for `d = 7` alone).
- `C = 2,200, R = 1,000` (`sep`): `d = 7` took `152.56s` (vs `6.45s` at `R = 604`).

---

## 4. Behavioral Negative Controls
1. **NC1 — Pure-D (`D=true` only) Ring `<= 14` Bank (`C = 3,463, R = 604`)**: Running all `3,463` `kc`-verified `D=true` ring `<= 14` configs against `synth_rules_588.txt` **FAILED** with **`rc = 1, violated = 15,323`** (`1,633.23s`), proving that C-reducible configurations remain essential at ring `<= 14` under 2-ball `R = 604` discharging.
2. **NC2 — Essential Rule Pair Drop (`C = 1,476, R = 487 -> 485`)**: Dropping the `drule1` / `drule1#2` mirror pair from `rules_c1476_487.txt` **FAILED** immediately at `d = 5` with **`rc = 1, violated = 740`**.

---

## 5. Artifacts
- [`measured_points.json`](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge/measured_points.json)
- [`south_ridge_metrics.json`](file:///Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge/south_ridge_metrics.json)
- Verified rule files: `rules_c1100_604.txt`, `rules_c1476_487.txt`, `rules_c1476_604.txt`, `rules_c1936_487.txt`, `rules_c1936_604.txt`, `rules_c2200_604.txt`, `rules_c2400_604.txt`
- Verified active banks: `active_c1100.txt`, `active_c1476.txt`, `active_c1936.txt`, `active_c2200.txt`, `active_c2400.txt`, `active_pured_3463.txt`
