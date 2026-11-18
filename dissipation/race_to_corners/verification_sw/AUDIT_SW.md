# Independent Zero-Trust Audit Log (`verification_sw/AUDIT_SW.md`)

## 1. B4 (`@valley-dag-bdd`) — **PASS**

- **Target Directory:** `/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/dag_bdd/`
- **Audit Scripts & Outputs:**
  - `audit_dag_bdd.py`
  - `dag_bench_audit.json`, `dag_sphere_audit.json`, `dag_bdd_nc_audit.json`, `color_audit.json`
- **Verified Claims:**
  1. **Soundness of Fine-Split `PARTS3B` Rule Banks (`rules_c587_{1204,2506,5004}.txt` on `active_587_drop619.txt`):**
     - `fast_compress_3b --mode sep --degs 5..17`:
       - `rules_c587_1204.txt`: `rc=0, scale_M=420, parts=1204, max_cp=252, tail_d0=15, chiral=0, violated=0, thin=0` (`388.70s`)
       - `rules_c587_2506.txt`: `rc=0, scale_M=420, parts=2506, max_cp=252, tail_d0=15, chiral=0, violated=0, thin=0` (`439.35s`)
       - `rules_c587_5004.txt`: `rc=0, scale_M=420, parts=5004, max_cp=252, tail_d0=15, chiral=0, violated=0, thin=0` (`433.79s`)
     - `verify_3ball.py`: weighted mirror-closed (`True`) and `+5040` (`12 * 420`) sphere conservation + `Window3Ball` bounds across `T_ico`, `T_mix`, `T_deg9`.
  2. **Bit-Exact Equivalence (`dag_bdd_engine dag-bench` + Pure-Python `verify_3ball.py`):**
     - Zero mismatches across `60,000` synthetic `Window3Ball` states per bank (`synth_mismatches_robdd=0, synth_mismatches_d2d=0`) and `311,183` planar mesh vertices (`mesh_mismatches=0, euler_12M_conserved=True`) across all 7 audited banks (`R=64, 71, 306, 604, 1204, 2506, 5004`).
     - Pure-Python `verify_3ball` matches C++ `naive_linear`, `pure_ev_robdd`, and `d2d_bytecode` bit-for-bit across all `28` sphere-bank pairs (`7` banks × `4` spheres).
     - `c633_r64_enan` and `c633_r71_rsst` compile to identical canonical `EV_ROBDD=452` / `FlatEV=71`.
     - M4 Pro PMU (`n=100,000` `n100000_seed1`): `NAIVE_LINEAR` scales `5,050 -> 60,193 inst/v` (`R=64 -> 5,004`) while `D2D_AUTOMATON_BYTECODE` stays flat at `431 -> 435 inst/v`.
  3. **Genuine `ops` Counting & Independent Constructive 4-Coloring (`color-bench` & `neg-controls`):**
     - Inspected `dag_bdd_engine.cpp` (`total_ops` sums real primitive counters; `valid_4coloring` checks all edges of original `T.rot`).
     - Independent `color-bench` run on `rules_c587_5004.txt` (`n=5,000, seed=77777`): `valid_4coloring=true, monochromatic_edges=0, total_ops=2,445,013` (`Z=6.38828`).
     - `dag_bdd_engine neg-controls`: all 4 negative controls pass (`NC1` `2650` mismatches; `NC2` `452==452` & `1.10301x`; `NC3` `16.2561x` vs `1.00199x`; `NC4` `281` monochromatic edges).
     - All `10` `measured_points.json` entries have `sep_violated=0` and consistent `logOps`; `202/202` `coloring_runs` in `dag_bdd_results.json` have `valid_4coloring=True, monochromatic_edges=0`.

## 2. D3 (`@south-west-crossover`) — **PASS (Certified Negative Obstruction)**

- **Target Directory:** `/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/`
- **Audit Scripts:** `verification_sw/audit_west_crossover.py`, `west_crossover/verify_farkas_567.py`
- **Verified Claims:**
  1. **Pure-D (`ring <= 14`) Bank (`active_pured_r14_kc.txt`):** `8,894/8,894` IDs verified `kind == "D"` and `ring <= 14` in `megapool_meta.json`; `200/200` random sample independently verified `D=true` in `kc`.
  2. **Farkas Dual Obstruction (`lp_567_pij_verified.json`):** Independently verified `dual_support` size `189`, `sum(lam) = 1.000000000000`, `excess = 0.080042322688 = t*`, `max |A^T lam|_e = 4.636e-16` across `244` mirror-symmetric edge classes, and `189 / 189 ALIVE` (`0 DEAD`) under `check_pij_dual`.
  3. **Honesty & Telemetry:** `measured_points.json` has `measured_points: []` (no fabricated `violated=0` points) and `verdict: "CERTIFIED_PURE_D_RING14_OBSTRUCTION"`.

## 3. Evolutionary Branch D3 (`@evo-d3-robdd-inoue`) — **PASS (Verified Negative Result & Blocker)**

- **Target Directory:** `/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/evo_d3_robdd_inoue/`
- **Verified Claims:**
  1. **Missing Asset Blocker:** Independently confirmed no `Outside-854` (`C=854, R=79`) config/rule bank exists under `/Users/fulkanjou/GraphColour/`.
  2. **Seed Reproduction & Structural Bottleneck (`seed_out.json`):** Verified `9/9` `dag_bdd_engine color-bench` runs (`C=633, R=64`, `n=1k..100k`) have `valid_4coloring=True, monochromatic_edges=0`. At `n=100,000` (`seed 1`): `total_ops=47,632,022` (`Z=7.678`), `dis=29,828,798` (`62.6%`), `rot=9,905,580` (`20.8%`), `kmp=4,133,548` (`8.7%`); even `kmp=0` only lowers `Z` to `7.638` (`-0.040`), whereas `Z=6.80` requires `7.55x` fewer ops and `Z=6.23` requires `28.05x` fewer ops.

## 4. Evolutionary Branch D1 (`@evo-d1-robdd-lowc`) — **PASS (Verified Negative Result for `Z ~ 7.50`)**

- **Target Directory:** `/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/evo_d1_robdd_lowc/`
- **Verified Claims:**
  1. **`color_test_out.json` (`12/12` runs):** All `12` `dag_bdd_engine color-bench` runs (`C = 587, 584, 582, 578` with `tier_s2_c587_306.txt`, `n = 1k, 10k, 100k`) have `valid_4coloring = True, monochromatic_edges = 0`.
  2. **OLS Scaling & `Z(100k)` Flatness:** Independently recomputed `alpha_inc`: `1.0101` (`C=587`), `1.0100` (`C=584`), `1.0104` (`C=582`), `1.0080` (`C=578`), with `Z(100k)` flat at `7.6741 -> 7.6737` (`-0.0004`) because `discharge_ops ~ 30.0M` and `rotocc_ops ~ 9.4M` dominate.
  3. **`dag_bench_d1.json`:** `4/4` banks have `synth_mismatches_robdd=0, synth_mismatches_d2d=0, mesh_mismatches=0, euler_12M_conserved=True`.
