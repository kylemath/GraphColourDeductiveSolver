# Research Handoff Summary (`handoffs.md`)

> **Date:** `2026-12-21` (`15:26 CST`)  
> **Branch / Base:** `main` (`4` commits ahead of `origin/main` at `6fa584f7e`: `62da2142f` → `94e669f14` → `ceecb9970` → `5de9edd24` + Phase VIII commit below)  
> **PR #4 Note:** Pull request **`#4`** (`farkas`) is already **`MERGED`** into `main` (`0` ahead, `50` behind `main`). Nothing was pushed to `origin` (`AGENTS.md` discipline). Open a new PR / push `main` once approved.  
> **Protected Baseline:** `FourColor/`, `SimpleGraph/`, `Challenge.lean`, and `referee_kit/` are **100% untouched** (`[GATE 1 PASS]`).

---

## 1. Headline Verified Wins (Phases II–VIII, Zero-Trust)

1. **Human-Interpretability & Pure-Kernel Lean 4 Totals (`audit_human_interpretability.py`, `EXIT 0`):**
   - **`21` standalone zero-import pure-kernel Lean 4 modules**, **`851` theorems**, **`19,427` total LOC** (`22.8` LOC/theorem average, `0` imports, `0 sorry`, `0 native_decide`, `0` custom axioms, all `<= 1,463` LOC and `< 65%` numeric-table ratio).
   - **`6 / 6` companion manuscripts** pass zero-list, zero-`[pending]`, and zero-undefined-ref hygiene (`paper1`–`paper6`).
   - Added in Phase VIII (`NewIdeas/active_spine/phase8_goal_closure/`):
     - [`PropBLowerM5Ge33.lean`](NewIdeas/active_spine/phase8_goal_closure/PropBLowerM5Ge33.lean) (`560` LOC, `30` thms, `18.7` LOC/thm, `table_ratio = 9.5%`, `propertyB_m5_ge_33_kernel_core` axioms: `[propext, Quot.sound]`; all `7` `v = 20..25` theorems: `[propext]` only).
     - [`PureRSSTR13_567Theorems.lean`](NewIdeas/active_spine/phase8_goal_closure/PureRSSTR13_567Theorems.lean) (`412` LOC, `31` thms, `13.3` LOC/thm, `table_ratio = 4.1%`, `pure_rsst_r13_567_end_to_end` axioms: `[propext, Classical.choice, Quot.sound]`; `e_cr3_disjoint_rev`: no axioms).

2. **World-Record Lower Bound `m(5) ≥ 33` (Erdős #901, beating Grill & Linzmayer 2024's `m(5) ≥ 32`) — UNCONDITIONALLY VERIFIED IN EXACT `ℚ`:**
   - Complete zero-gap, zero-float verifier: [`verify_m5_ge_33_complete_exact_q.py`](NewIdeas/active_spine/phase8_goal_closure/verify_m5_ge_33_complete_exact_q.py) (`62.87s`, [`m5_ge33_exact_proof_summary.json`](NewIdeas/active_spine/phase8_goal_closure/m5_ge33_exact_proof_summary.json)).
   - Covers **every `v ≥ 1`**:
     - `v ≤ 8`: trivially 2-colorable (`(≤ 4, ≤ 4)` split).
     - `9 ≤ v ≤ 18`: exact balanced random coloring `LB ≥ 34 > 32` (`PropBLowerM5Ge33.m5_random_coloring_9_18`).
     - `v = 19, 20, 21`: **Independent-Prefix Permanent-Red Left-Locking** (`r ≤ 3`, ALL `d₁ ≤ 32`) — `v = 19` closes at `r = 1`; `v = 20` needs `2` integer Farkas vectors; `v = 21` needs `7` integer Farkas vectors (kernel-checked in `PropBLowerM5Ge33.lean`).
     - `v = 22`: exact integer Farkas (`r ≤ 4`, `d₁ ∈ [8..15]` via `r = 4`, `d₁ ∈ [16..32]` via `r = 1`, `memo = 2,159`).
     - `v = 23`: `d_min ∈ {2..5}` `0` surviving `s = 2` partitions; `d_min = 6, d_max = 7` exact Farkas `r = 4` (`memo = 139`); `|S₆| ≥ 3` (all `d_max ≥ 9`) closed by `s = 2, 3`; `d_max = 8, |S₆| = 2` (`1×8, 20×7, 2×6`) forces `∑ L_{0y} ≤ 23 < 24`.
     - `v = 24`: `d_min ∈ {2, 3}` pigeonhole + `s = 3`; `d_min ∈ {4, 5}` `0` unclosed partitions (`2/2`, `11/11`); `d_min = 6` `s = 2, 3` + **all `70/70` canonical `s = 4` hypergraphs** (`deg ≤ 6, L_{ij} ∈ {1, 2}`, worst `0.999762 < 1` at `[1, 12, 13, 14]`, kernel-checked in `m5_v24_d6_all70_lt1`).
     - `v = 25`: `d_min ∈ {2, 3, 4, 5}` all subcases closed exact `ℚ` (and kernel-checked in `m5_v25_dmin_2_to_4`, `m5_v25_dmin_5`); `d_min = 6` closed by a 6-lemma textbook proof (`L1..L7`: `s = 2` kills `L ≥ 4`, `s = 3` kills `L = 3` incl. `L₁₂₃ > 0`, `L = 0`, and adjacent `L = 2` in `S₆`, `s = 5` kills `5`-edges `≤ 0.941653`, `s = 4` kills `L = 2` inside any `4`-edge `≤ 26609/27132 = 0.980724`, quad pigeonhole `4 n₄ ≥ (15 + t)(t + 2) > 2|S₆|` forces two `4`-edges sharing `1` vertex, `s = 7` kills **all `34/34` `K_{3,3}` matchings** `≤ 9483/9724 = 0.975216`, kernel-checked in `m5_v25_d6_L1_L6` + `m5_v25_d6_L7_all34`).
     - `v ≥ 26`: exact Schoenheim `LB(5, 26) = 37 > 32`, monotone for all `v ≥ 26` (`m5_schoenheim_cutoff_all_v`).
   - Independent clean-room `exact_s_bound_indep` matched `propB_lower_s_multi.exact_s_bound` identically on every query, plus `12/12` exact brute-force permutation audits on `n = 3` (`Fano`, `v = 8, m = 8`) and `20,000`-trial Monte Carlo Pluhár checks (`0.0258 ≤ 0.9792`, `0.0367 ≤ 0.9693`, `0.0322 ≤ 0.9998`).

3. **Pure-RSST `r ≤ 13` `{5, 6, 7}` Lean 4 Promotion (Target 5 — DONE):**
   - [`PureRSSTR13_567Theorems.lean`](NewIdeas/active_spine/phase8_goal_closure/PureRSSTR13_567Theorems.lean): concrete 10-tuple dart classes `E_BC`, `E_TINF`, `E_CR3` (mirror-closed, reverse-disjoint), `double2Ball_pair_nonneg` at `SCALE = 10⁸`, and `pure_rsst_r13_567_end_to_end` (`12·10⁸ > -4,775,256`), backed by `72` MVP Pure-RSST `r ≤ 13` C-reducers (`71` from `RSST_582`, `1` from `RSST_2o126_LEAN`, `0` non-RSST, `0` wheel-lifting).

4. **Paper 6 Nonlinear Positive-Web-Cone Positivity at `u = 1` & Exact `ℤ`/`ℚ` `W₈₀` Pullbacks (Target 4 — DONE):**
   - [`probe8_paper6_summary.json`](NewIdeas/active_spine/phase8_goal_closure/probe8_paper6_summary.json), [`probe8_paper6_w22_exact_cone_summary.json`](NewIdeas/active_spine/phase8_goal_closure/probe8_paper6_w22_exact_cone_summary.json), [`probe8_paper6_w22_beam_summary.json`](NewIdeas/active_spine/phase8_goal_closure/probe8_paper6_w22_beam_summary.json), [`probe8_paper6_w22_limit_summary.json`](NewIdeas/active_spine/phase8_goal_closure/probe8_paper6_w22_limit_summary.json).
   - Exact `ℚ` `LDLᵀ` on `W₈₀`: `Pent2₀` = **`(80, 0, 0)`** at `u ∈ {1/10, 1/2, 1, 3/2, 2}`; `Hex33₀` = **`(22, 0, 58)`** at `u = 1`; **`Bipent33₀` = `(68, 1, 11)`** at `u = 1` (`λ_min / λ_max = -4.180 × 10⁻⁷`, invisible to float64 `-0.000000` — logged in Barrier `#25`).
   - Exact `ℤ` `W₂₂` (`(21, 1, 0)`): negative eigenvector `u₀` lies strictly outside the tested `I6C` positive web cone — **`0` negative planar rays** across `33/33` seeds, `8,627` `I6C` rays (`FW min = +2.3486 × 10⁻⁴`), depth-25 beam (`best_q = +2.039 × 10⁻⁴`, `max |cos(u₀)| = 0.9671`), and `342` periodic Perron limit rays.

5. **`g₅(17) = 7` / `g₅(18) = 7` Partial Theorems (Target 2B — MAJOR PROGRESS, PARTIALLY OPEN):**
   - **Proved unconditionally:** Every `17`-vertex `K₅`-free graph containing `C̄₁₃(1, 5)` (**all `11/11`** non-isomorphic induced `H` on 4 added vertices) is `7`-colorable (`global k2` exact count + `CaDiCaL153 UNSAT` on `K₃, K₃+K₁, paw, K₄, diamond`, [`probe8_g5_17_c13_all11_sat_summary.json`](NewIdeas/active_spine/phase8_goal_closure/probe8_g5_17_c13_all11_sat_summary.json)).
   - **Bonus `g₅(14)`:** `C₅ + C₅ ⊈ C̄₁₃(1, 5)`, **no `14`-vertex `K₅`-free `7`-vertex-critical graph contains `C₅ + C₅`** (`CaDiCaL153 UNSAT`, `0.88s`), `0` `14v` `7`-critical witnesses in `140` SA restarts, and `10v` `K₅`-free `χ = 6` CEGAR returned only `|E| = 35, degs = [7]*10` (`C₅ + C₅`).
   - **Still open:** General non-`C̄₁₃(1, 5)`, non-`C₅+C₅` `14`-vertex `K₅`-free `7`-critical graphs and `g₅(18) = 7`. *(Note: `C̄₁₃(1, 5)` has `α = 2`, `χ = 7`, so `g₅(13) = 7`.)*

6. **`Y3(a)` Non-Zonal `ϑ(Ḡ) ≤ μ(G) + 1` & `α(G) ≥ n/4` Beyond `3/13` (Target 3 — SHARP CHARACTERIZATION):**
   - [`probe8_y3a_green_scaling_summary.json`](NewIdeas/active_spine/phase8_goal_closure/probe8_y3a_green_scaling_summary.json) & [`probe8_y3a_cdv_aniso_summary.json`](NewIdeas/active_spine/phase8_goal_closure/probe8_y3a_cdv_aniso_summary.json): Under strict `diag(M) = 0`, 6-point isotropic `(sI + L)⁻¹` crosses `4.0` at `Tube7_50v` (`4.1324`) and `Kleetope_I12` (`4.2272`); adding degree-anisotropic `D⁻¹/²(sI + L)⁻¹D⁻¹/²` holds nanotube duals below `4.0` through `Tube15_98v` (`3.9158`, `L+DL2 = 3.8553`) and hits exact `4.0000` on `Kleetope_I12`, yet still crosses `4.0` on `Kleetope_C24*` (`4.0967`), `Apol_16v` (`4.3360`), `Apol_28v` (`4.4642`), and `K2_I12_72v` (`4.5184`). Bare `Y3(a)` survives without counterexample.
   - `I₁₂` has `max_ind_triangle_free = 6 = 0.5n` and `max_ind_forest = 6 = 0.5n` (`probe8_y3a_and_alpha_summary.json`). Cranston–Rabern `3/13` remains open past `3/13`.

7. **Earlier Phases V–VII Already Locked on `main` (`5de9edd24`):**
   - `19` zero-import Lean 4 modules (`790` thms), `χ'_q(J_{2m+1}) = χ'_{qc}(J_{2m+1}) = 4` for all odd `k` (`[propext, Quot.sound]`), complete `dS³/ℍ²/ℝ²/𝕊²` circle-packing curvature phase diagram, Barriers `#14`–`#24` (plus `#25` added in Phase VIII).

---

## 2. Active Vulcan HPC Job & All-Degree `r_max ≤ 13` Audit (Target 1 — IN PROGRESS)

**Critical zero-trust audit finding (saved us from a false claim!):**
- Wave 1 (`3150423`, `IT 51`, `6,685.9s`, `unlock_base = True`) and Wave 2 (`3151427`, cancelled at `IT 16`) reduced `HOT(222w)` down to **1 `d = 7` word** (`(7, '5676776')`), **and** collapsing `64` point-pinned `TH2B_1003` rules into `WILD5676776` (`checkpoint_alldeg_r13_w3_wild.txt`, `1,810` parts) cleared every `[102, 7]` box — **but** the full `D5-8` zero-trust scan (`3152024`, cancelled after `D5-8`) caught that `unlock_base = True` had stolen `28/420` from the universal `d = 5` base rule `BASE_7` (`84 → 56`), causing `343/377` (`31,774`) `d = 5` violations (while `d = 6` was `0/1,505`, `d = 8` was `0/25,395`, `d = 7` was `1/5,895`).
- Full `D5-8` audit of Phase VII's `w7b_checkpoint_rules.txt` (`3152183`, cancelled after `D5-8`) showed `d = 5: 0/377` (`BASE_7 = 84` intact, `lambda* = 252`), but `d = 6: 922/1,505` (`236,201`), `d = 7: 273/5,895` (`499,970`), `d = 8: 12/25,395` (`19,374`) due to lowered `BASE_11/13/14`.
- **Currently running on Vulcan (`rack08-05`, `16` CPUs, `64G`, `45m`):** SLURM job **`3152274`** (`r13_locked_base`, `3:27` elapsed at `15:26 CST`), running [`alldeg_r13_locked_base.py`](NewIdeas/active_spine/phase8_goal_closure/alldeg_r13_locked_base.py) with **`unlock_base = False`** (all `383` verified `sub582` base rules incl. `BASE_7 = 84` strictly frozen!).
- **Unrelated user job running on Vulcan (DO NOT TOUCH):** `3083361_2` (`suth_4ct_nanod`, `rack15-10`, `14:15:43`).

---

## 3. Exact Next Steps to Resume

1. **Check Vulcan job `3152274`:**
   ```bash
   ssh kylemath@vulcan.alliancecan.ca "squeue -u kylemath; tail -n 30 /scratch/kylemath/alldeg_r13_4ct/logs/slurm_3152274.out"
   ```
   - If `unlock_base = False` hits LP infeasible on `HOT(222w)`, that proves `sub582` base rules must be loosened **jointly** across `d = 5, 6, 7, 8` (include `d = 5, 6` in every hot scan or pin `BASE_7 = 84`, `BASE_11/13/14 = 42`!).
   - If `unlock_base = False` closes `HOT(222w)` → `0`, it automatically runs the full `33,172`-word `D5-8` scan; then run the full `6,457`-word `D9-14` scan and verify locally with `referee_r13_alldeg --no-ext`.
2. **Optional `m(5) ≥ 33` polish:** Formalize the remaining two `r = 4` Farkas subtrees (`v = 22, d₁ ∈ [8..13]` and `v = 23, d_min = 6, d_max = 7`) plus `v = 24, d_min ∈ {4, 5}` in Lean 4 so 100% of `v = 1..∞` sits inside the Lean kernel (currently all of those are verified zero-float in exact Python `int`/`Fraction` by `verify_m5_ge_33_complete_exact_q.py`).
3. **Optional `g₅(17)` / `g₅(18)` push:** Search/SAT-exclude non-`C̄₁₃(1, 5)`, non-`C₅ + C₅` `14`-vertex `K₅`-free `7`-vertex-critical graphs on Vulcan (`11v` `K₅`-free `χ = 6` classification).
4. **Update `STATUS.md` and `PLAN.md`** once `3152274` concludes, and decide on GitHub PR strategy (remember PR `#4` `farkas` is already `MERGED`).

---

## 4. Fast Verification Commands

```bash
# Full interpretability & baseline gate (21 zero-import Lean modules, 851 thms, 6 PDFs, EXIT 0)
python3 NewIdeas/active_spine/audit_human_interpretability.py

# Complete zero-gap exact-Q verification of m(5) >= 33 (all v >= 1, ~63s)
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 .venv/bin/python NewIdeas/active_spine/phase8_goal_closure/verify_m5_ge_33_complete_exact_q.py

# Pure-kernel Lean 4 modules added in Phase VIII (0 imports, 0 sorry, 0 native_decide)
lean NewIdeas/active_spine/phase8_goal_closure/PropBLowerM5Ge33.lean
lean NewIdeas/active_spine/phase8_goal_closure/PureRSSTR13_567Theorems.lean

# Protected main 4CT baseline + promoted ZeroKempe kernel audit (95 footprints, EXIT 0)
zsh referee_kit/run_kernel_audit.sh
```
