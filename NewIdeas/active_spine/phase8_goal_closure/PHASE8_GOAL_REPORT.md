# Phase VIII Goal Closure Report (`PHASE8_GOAL_REPORT.md`)

> **Date:** `2026-12-21`  
> **Branch / PR:** `phase8-m5-ge33-and-r13-closure` — [PR #7](https://github.com/kylemath/GraphColourDeductiveSolver/pull/7)  
> **Audit Gate:** `python3 NewIdeas/active_spine/audit_human_interpretability.py` (`EXIT 0`: **`21` standalone zero-import pure-kernel Lean 4 modules, `851` theorems, `19,427` total LOC, `22.8` LOC/theorem avg**, `0` imports, `0 sorry`, `0 native_decide`, `0` custom axioms; `6/6` companion PDFs clean; protected baseline `FourColor/`, `SimpleGraph/`, `Challenge.lean`, `referee_kit/` untouched).

---

## Executive Scorecard Across All 5 Phase VIII Targets

| # | Target | Status | Headline Result / Exact Evidence |
| :- | :--- | :--- | :--- |
| **1** | All-Degree `r_max ≤ 13` 4CT Closure (PAICE/Vulcan HPC) | **DIAGNOSED & ACTIONABLE** | Zero-trust full `D5-8` audits caught that `unlock_base=True` without `d=5,6` in `hot_words` cheated `BASE_7: 84→56` (`343/377` `d=5` leaks in W3; `w7b` kept `d=5: 0/377` but leaked `922` `d=6`, `273` `d=7`, `12` `d=8`). Strict locked-base `3152274` stalled `~13m` in `IT 01` and was cleanly cancelled. Exact next fix documented below. |
| **2A** | Property B **`m(5) ≥ 33`** (Erdős #901) | **PROVED & VERIFIED** | Beats Grill & Linzmayer (2024, `m(5) ≥ 32`) unconditionally across **all `v ≥ 1`** in exact `ℚ` (`verify_m5_ge_33_complete_exact_q.py`, `62.87s`) + pure-kernel Lean 4 (`PropBLowerM5Ge33.lean`, `560` LOC, `30` thms, axioms `[propext, Quot.sound]`; all `7` `v=20..25` theorems `[propext]`). |
| **2B** | **`g₅(17) = 7` / `g₅(18) = 7`** (`f(5) = 3`) | **MAJOR PARTIAL THEOREM** | Every `17v` `K₅`-free graph containing `C̄₁₃(1,5)` (`11/11` induced `H`) is `7`-colorable (`global k2` + `CaDiCaL153 UNSAT`); `C₅+C₅ ⊈ C̄₁₃(1,5)`; no `14v` `K₅`-free `7`-critical graph contains `C₅+C₅` (`0.88s UNSAT`). Non-`C̄₁₃(1,5)`, non-`C₅+C₅` `14v` `7`-critical graphs & `g₅(18)=7` remain open. |
| **3** | Intrinsic `α(G) ≥ n/4` Past `3/13` & Non-Zonal `Y3(a)` (`ϑ(Ḡ) ≤ μ(G)+1`) | **SHARP CHARACTERIZATION** | Isotropic `(sI+L)⁻¹` crosses `4.0` at `Tube7_50v=4.1324`, `Kleetope_I12=4.2272`; degree-anisotropic `D⁻¹/²(sI+L)⁻¹D⁻¹/²` stays `< 4.0` through `Tube15_98v=3.9158` and hits `4.0000` on `Kleetope_I12`, yet crosses `4.0` on `Kleetope_C24*=4.0967`, `Apol_16v=4.3360`, `Apol_28v=4.4642`, `K2_I12_72v=4.5184`. `I₁₂` has `max_ind_triangle_free = 6 = 0.5n`. Bare `Y3(a)` survives; `3/13` remains open. |
| **4** | Paper 6 `u=1` Web Cone & `Pent2₀ᵀ H₆(u) Pent2₀ \|_{W₈₀}` | **PROVED & VERIFIED** | Exact `ℚ` `LDLᵀ`: `Pent2₀` = **`(80, 0, 0)`** across `u ∈ {1/10, 1/2, 1, 3/2, 2}`; `Hex33₀` = **`(22, 0, 58)`**; **`Bipent33₀` = `(68, 1, 11)`** (`-4.18×10⁻⁷`, Barrier `#25`). `W₂₂` (`(21,1,0)`) negative eig `u₀` lies outside the tested `I6C` positive web cone (`0` negative rays across `33/33` seeds, `8,627` rays, depth-25 beam, `342` Perron limits). |
| **5** | Pure-RSST `r ≤ 13` `{5, 6, 7}` Lean 4 Promotion | **PROVED & VERIFIED** | `PureRSSTR13_567Theorems.lean` (`412` LOC, `31` thms, `table_ratio=4.1%`, `pure_rsst_r13_567_end_to_end` axioms `[propext, Classical.choice, Quot.sound]`; `e_cr3_disjoint_rev` no axioms). `72` MVP Pure-RSST `r ≤ 13` C-reducers (`71` `RSST_582`, `1` `RSST_2o126_LEAN`, `0` wheel-lifting). |

---

## Key Details & Next Steps

### Target 1 — All-Degree `r_max ≤ 13` 4CT (Vulcan Audits)
- **Wave 1 (`3150423`, `IT 51`, `6,685.9s`, `unlock_base=True`):** reduced `222` `d∈{7,8}` hot words to `2` `d=7` words (`5566776`, `5676776`), `0` `d=8` words left.
- **Wave 2 (`3151427`, cancelled at `IT 16`):** closed `5566776`, leaving only `(7, '5676776')` (`max_ub = 19/420`), adding `64` point-pinned copies of `TH2B_1003` (`6 0 ±19`).
- **Wildcard Test `W3` (`3152024`, cancelled after `D5-8`):** collapsing those `64` copies into 1 mirror-paired `[5, 9]` wildcard rule (`WILD5676776`, `1,810` parts) cleared every `[102, 7]` box (shifting residual to `[102, 8]`), achieved `d=6: 0/1,505`, `d=8: 0/25,395`, `d=7: 1/5,895`, **but** full `D5-8` caught that `unlock_base=True` had lowered `BASE_7` (`84→56`, `lambda*=224` vs `252`), causing `d=5: 343/377 (31,774)` violations!
- **`w7b_checkpoint_rules.txt` Audit (`3152183`, cancelled after `D5-8`):** `d=5: 0/377` (`BASE_7=84`), `d=6: 922/1,505 (236,201)`, `d=7: 273/5,895 (499,970)`, `d=8: 12/25,395 (19,374)`.
- **Locked-Base Test (`3152274`, `unlock_base=False`):** Initial `D7-8` scan completed (`227,287`, `222w`, `408.91s`), then `IT 01` stalled `~13m` inside `solve_gentle_proximal_lp_and_round` (`MaxRSS=1.09 GB`, `AveCPU=34:49+`) and was cancelled cleanly at `19:37`.
- **Clean Fix for Next Campaign:** Keep `unlock_base=True` **while pinning `BASE_7 = 84` (`lb = ub = 84`), scanning `d = 5, 6` (`4.4s`) inside every hot iteration, and emitting `[5, 9]` wildcard `TH2B` rules**.

### Target 2A — `m(5) ≥ 33` (Historic World-Record Lower Bound)
- Exact verifier: `verify_m5_ge_33_complete_exact_q.py` (`m5_ge33_exact_proof_summary.json`, `62.87s`, zero floats):
  - `v ≤ 8`: trivial; `9 ≤ v ≤ 18`: random coloring `LB ≥ 34 > 32`; `v ≥ 26`: Schoenheim `LB(5,26) = 37 > 32`.
  - `v = 19..21`: Independent-Prefix Permanent-Red Left-Locking (`0 + 2 + 7 = 9` integer Farkas vectors, all kernel-checked in `PropBLowerM5Ge33.lean`).
  - `v = 22` (`r ≤ 4`, `memo=2159`), `v = 23` (`d_min=2..5` `0` `s=2` survivors; `d_max=7` `r ≤ 4` `memo=139`; `|S₆|≥3` `s=2,3`; `d_max=8, |S₆|=2` `∑L_{0y} ≤ 23 < 24`).
  - `v = 24` (`d_min=2..5` closed; `d_min=6`: `70/70` canonical `s=4` hypergraphs, worst `0.999762 < 1` at `[1,12,13,14]`, kernel-checked).
  - `v = 25` (`d_min=2..5` closed & kernel-checked; `d_min=6`: 6-lemma proof `L1..L7`, `L5 max=0.941653`, `L6 max=26609/27132=0.980724`, `L7 34/34 K_{3,3}` matchings `max=9483/9724=0.975216`, all kernel-checked).
- Cross-checks: clean-room `exact_s_bound_indep` matched identically on every query; `12/12` exact `n=3` brute-force permutation audits; `20,000`-trial MC Pluhár audit (`0.0258 ≤ 0.9792`, `0.0367 ≤ 0.9693`, `0.0322 ≤ 0.9998`).
