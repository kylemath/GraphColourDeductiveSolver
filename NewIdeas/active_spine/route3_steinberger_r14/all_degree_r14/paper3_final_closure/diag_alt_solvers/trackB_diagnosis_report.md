# Track B Diagnosis & Isolated Solver Report (`Milestone 2`)

## Executive Summary

1. **No Joint `(H ∪ B) + I` Farkas Obstruction Exists (Crossover-Verified):**
   - On the `169,509`-shell `paper3_v8_state.pkl` snapshot (`M = 39`, `CAP_5G = 0.59880`, `box_rad = 2.60`), the pre-crossover `M39_PURE_V8BOX` IPM solve reported `z_pure = +0.002169` (`supp = 2,684` shells; barrier saved to `diag_alt_solvers/v8_snap_dual_barrier.npz`).
   - With `sh_seams = 0` (`X0_ZERO_SEAM_V8BOX`), **crossover-verified LP solving** (`run_crossover=True`, `ipm_optimality_tolerance=1e-8`, `res.success=True`, `res.status=0`) gives **`z_pure = 0.0`** across ALL `169,509` shells (`max_sh_all = 9.27e-15`, `max_fc_all = 8.60e-8`, `max_g9_all = 0.0`, `box_viol = 0.0`), proving zero internal `(H ∪ B)` impossibility.
   - Incorporating Track A's newly certified free-`al` EPs alongside `p3_dw_ep_02..05.npz` (`M = 50` in `run_m48_closure_probe.py`) **collapses exact crossover-verified `z_pure` from `+0.002169` to `0.0`** (`res.success=True`, `res.status=0`, `max_sh_all = 1.22e-9`, `max_fc_all = 6.25e-8`, `max_g9_all = 1.11e-16`, `box_viol = 0.0`) across all `169,509` shells, placing **`40.37%` convex weight** on `trackA_dw_v8_free_al.npz` (`0.31706`) and `trackA_dw_v5_free_al.npz` (`0.08664`).
   - **Root Cause of `M = 39` Stall:** `v8`'s `price_v5_dw_I_ep.py` restricted `al` to the `L = 22` template hull (`P_I(L=22)`), whereas full free-`al` pricing (`P_I(free-al)`) unlocks `RC = -0.029540` (`trackA_dw_v8_free_al.npz`), eliminating the seam barrier.

2. **`H`-Frozen Decoupling Is Strictly Infeasible (`B ↔ H` 2-Ring Coupling Is Indispensable):**
   - Even with `M = 49` EPs, freezing `hitsH | is_nu8` at a C++-verified `H`-closed anchor (`w_full_hf`: `m5g = 0.598801`, `open_d9..14 = 0`, `open_d8 = 96`) yields uncrossed IPM lower bound **`z_pure >= +0.251999`** on the `132,949` `B`-shells (`H_FROZEN_BB_ONLY`).
   - Even freeing all 1-ring `H23` + `t0` rules while freezing only 2-ring `B → H` conditional rules (`NO_2RING_BH`) yields uncrossed IPM lower bound **`z_pure >= +0.138229`** across `169,509` shells.

3. **Algorithmic Findings, Crossover Verification & Isolated `M = 49` Solver Progress:**
   - `highs-ds` (dual simplex) hung `> 58 min` on a single `24.6k`-shell LP, whereas `highs-ipm` (`run_crossover=False`) solved in `44–180s`.
   - **Gate 2 Crossover Repair:** Earlier uncrossed `highs-ipm` (`c_tie = 1e-5`, `run_crossover=False`) left `max_sh_all = +4.890e-4` / `max_fc_all = +1.535e-5` / `max_g9_all = 0.5988599` outside the active-row check, while `c_tie = 1e-6` with `run_crossover=True` stalled crossover on degenerate basis ties. Upgrading to **`c_tie = 1e-4`** (`>> 1e-8` dual tolerance) + **`run_crossover=True`** (`ipm_optimality_tolerance=1e-8`) + **full-matrix residual checks across all `169,509` shells** gives exact basic LP optima (`<= 8.60e-8` max violation).
   - Our isolated `M = 49` joint proximal solver (`run_priority3_joint_solver.py`) reached `z_lp = 0.0` in `[ALT O1.I1]` (`ns = 175,558`, `open_w = 7,010`) and `[ALT O1.I2]` (`ns = 182,093`, `open_w = 7,397`, `69.4%` weight on Track A free-`al` EPs), after which `[mid H]` added `1,167` shells before `it=3` hit the `1500s` wall-clock cap; final disk checkpoint `alt_v8_state.pkl` has `183,260` shells, `10,125` `active_sh_set`, and `7,829` active-set open words.

---

## 1. Priority 1 — `v8` Dual Barrier & `X0_ZERO_SEAM` Separation

| Run (`CAP_5G = 0.59880`, `box_rad = 2.60`, `ns = 169,509`) | `M` EPs | Solver Mode | `res.success` / `status` | `z_pure` | Full-Matrix Max Residual (`sh / fc / g9 / box`) | `supp` |
| :--- | ---: | :--- | :---: | ---: | :--- | ---: |
| `M39_PURE_V8BOX` (`v8_snap_dual_barrier.npz`) | `39` | `highs-ipm` (`run_crossover=False`, pre-patch) | uncrossed | `+0.002169` | pre-patch uncrossed artifact | `2,684` |
| `X0_ZERO_SEAM_V8BOX` (`sh_seams = 0`) | `50` | `highs-ipm` + `run_crossover=True` (`1e-8`) | `True / 0` | `0.0` | `9.27e-15 / 8.60e-8 / 0.0 / 0.0` | `493` |
| `M50_ALL_EPS_V8BOX` (with Track A EPs) | `50` | `highs-ipm` + `run_crossover=True` (`1e-8`) | `True / 0` | `0.0` | `1.22e-9 / 6.25e-8 / 1.11e-16 / 0.0` | `1,714` |

- `v8_snap_dual_barrier.npz` (`M = 39`, pre-patch uncrossed IPM): `sum_y = 0.994421`, normalized dual mass `d5: 30.5%, d6: 36.0%, d7: 18.0%, d8: 8.4%, d9: 6.5%, d10: 0.6%`; `g_E` has `261` nonzero entries, `g_F` has `12`, `g_tau = [0.0394, 0.0014, 0.0010]`, best `M = 39` dot product `+0.103265` (`p3_dw_ep_01.npz`).
- `M50_ALL_EPS_V8BOX` (`m48_pure_feas_anchor.npz`, crossover-verified): convex EP weights `p3_dw_ep_01.npz: 0.34791`, `trackA_dw_v8_free_al.npz: 0.31706`, `joint_HBI_tpl_free_trueg12_box35.npz: 0.24839`, `trackA_dw_v5_free_al.npz: 0.08664`.

---

## 2. Priority 2 — C++ `node_cap = 0` Open-Word Anatomy (`v8` Snapshot)

Evaluated via `cpp_eval_words_per_shift(..., node_cap = 0)` at `raw_max_5g = 431,569 / 720,720 = 0.598803` (`d >= 15` upper bound `-0.01796 < 0`):

| Degree | Open / Total Words | `max_q` (with seam) | `med_q` | `vc >= 200` (2-ring fan) | `I`-corner present | Without Seam (`open / max_q`) |
| :---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `d=5` | `242 / 338` | `+0.08969` | `+0.00505` | `240 / 242` | `130 / 242` | `237 / +0.24077` |
| `d=6` | `433 / 1,413` | `+0.04776` | `+0.00331` | `432 / 433` | `336 / 433` | `347 / +0.07897` |
| `d=7` | `459 / 5,697` | `+0.06148` | `+0.00435` | `459 / 459` | `317 / 459` | `216 / +0.06703` |
| `d=8` | `3,367 / 25,395` | `+0.08423` | `+0.00586` | `3,359 / 3,367` | `3,322 / 3,367` | — |
| `d=9` | `3,700 / 10,303` | `+0.05218` | `+0.00455` | `3,694 / 3,700` | `3,693 / 3,700` | — |
| `d=10` | `9 / 1,724` | `+0.01259` | `+0.00277` | `9 / 9` | `9 / 9` | — |
| `d=11..14` | `0 / 51` | `0.00000` | `0.00000` | `0 / 0` | `0 / 0` | — |

Key observations:
- `1,131 / 1,134` (`99.7%`) open `B`-words (`d <= 7`) and `7,062 / 7,076` (`99.8%`) open `d = 8..10` words invoke `vc >= 200` 2-ring fan constraints.
- Removing the `(B, I)` seam drives `d = 5` `max_q` from `+0.08969` up to `+0.24077`, confirming the seam bears critical discharging load on pentagons.

---

## 3. Priority 3 — Decomposition, Acceleration & Isolated `M = 49` Solver

1. **Decoupling Benchmarks (`run_priority3_h_frozen_bench.py`, `M = 49`, uncrossed `highs-ipm`):**
   - `H_FROZEN_BB_ONLY` (`Kf = 4,141`, `132,949` `B`-shells): `z_pure >= +0.251999` (`385.47s`).
   - `NO_2RING_BH` (`Kf = 4,567`, `169,509` shells): `z_pure >= +0.138229` (`812.94s`).
2. **LP, Crossover & Active-Set Benchmarks (`run_m48_closure_probe.py`):**
   - `highs-ds` hung `> 58 min`; `highs-ipm` (`run_crossover=False`) solved in `44–180s`.
   - 2-phase `c_tie = 1e-4` anchor tie-breaker + `run_crossover=True` (`ipm_optimality_tolerance=1e-8`) + full-matrix residual verification eliminated uncrossed IPM residuals (`<= 8.60e-8` across all `169,509` shells) without triggering the degeneracy stall observed at `c_tie = 1e-6`.
3. **Isolated `M = 49` Joint Proximal Solver (`run_priority3_joint_solver.py`):**
   - `[ALT O1.I1]`: `ns = 175,558`, `z_lp = +0.00000`, `dl1 = 11.92`, `m5g = 0.598807`, `open_w = 7,010` (`{5: 233, 6: 414, 7: 396, 8: 2824, 9: 3131, 10: 12}`).
   - `[ALT O1.I2]`: `ns = 182,093`, `z_lp = +0.00000`, `dl1 = 27.70`, `m5g = 0.598803`, `open_w = 7,397` (`{5: 237, 6: 395, 7: 527, 8: 2740, 9: 3482, 10: 16}`), placing `52.1%` on `trackA_dw_v8_free_al.npz` and `17.3%` on `trackA_dw_v5_free_al.npz`.
   - **Final Disk Checkpoint (`alt_v8_state.pkl`):** Following `[ALT O1.I2]`, `[mid H]` added `1,167` shells before `it=3` hit the `1500s` wall-clock cap cleanly; on disk `alt_v8_state.pkl` holds `ns = 183,260` shells, `active_sh_set = 10,125` (`act_by_d = {8: 4548, 9: 5167, 10: 89, 11: 0, 12: 0, 13: 0, 14: 0}`), and `7,829` active-set open words.

---

## 4. Artifact Inventory (`paper3_final_closure/diag_alt_solvers/`)

- `v8_snap_dual_barrier.npz` — `M = 39` `v8` dual barrier (`z_pure = +0.002169`, `y_sh`, `g_E`, `g_F`, `g_tau`, `alpha`, `supp_idx`; pre-patch uncrossed IPM).
- `m48_pure_feas_anchor.npz` — `M = 50` crossover-verified `z_pure = 0.0` global LP witness (`w_out`, `f_out`, `a_out`, `res_success=1.0`, `max_sh_all=1.22e-9`, `max_fc_all=6.25e-8`, `max_g9_all=1.11e-16`, `box_viol=0.0`).
- `alt_v8_state.pkl` — Isolated `M = 49` proximal solver checkpoint (`183,260` shells, `10,125` `active_sh_set`, `7,829` active-set open words).
- `priority2_anatomy_summary.json`, `priority2b_ep_zpure_summary.json`, `priority3_h_frozen_bench.json`, `priority3_joint_solver_log.json`.
- `trackB_diagnosis_report.json`, `trackB_diagnosis_report.md`.
- Scripts (all updated with Gate 2 `res.success`/`res.status`, full-matrix residual, and crossover / dead-code repairs): `run_priority1_barrier.py`, `run_priority2_anatomy.py`, `run_priority2b_ep_zpure.py`, `run_m48_closure_probe.py`, `run_priority3_h_frozen_bench.py`, `run_priority3_joint_solver.py`.
