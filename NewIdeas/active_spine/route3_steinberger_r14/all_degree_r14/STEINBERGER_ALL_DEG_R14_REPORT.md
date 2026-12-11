# Steinberger All-Degree ($r \le 14$) Pure-D Program — Exact-$\mathbb{Z}$ `om == 0, B_d3 == 0` Breakthrough, Compression, Dual Barriers & Honest All-Regime Splice Audit

**Scope & Isolation:** All artifacts generated strictly inside `NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/`. Zero modifications to tracked baseline proof files (`FourColor/`, `SimpleGraph/`, `Challenge.lean`, `referee_kit/`), `manuscripts/`, `STATUS.md`, `RESEARCH_MAP.md`, Front 1 (`front1_pured_zeroloop/`), or Phase 11 committed artifacts (`e08dd9ccd`). Zero C-configurations, zero unverified configurations, zero floating-point arithmetic in exact-$\mathbb{Z}$ verifiers.

---

## Executive Summary (Zero-Trust Status Across All 5 Regimes)

| Component / Regime | Status | Exact Verified Result |
| :--- | :--- | :--- |
| **1. Phase 11 `{5, 6, 7}` Bank Compression** | **VERIFIED EXACT MILP OPTIMUM** | **`2,893 → 1,821`** standalone `dred_exact`-verified $r \le 14$ Pure-D configs (`-37.05%`, `-1,072` saved; `1,001` fewer than Steinberger 2010's `2,822` at $r \le 16$). From-scratch verification: `LEAKED = 0` across all `396,654` `{5,6,7}` 2-balls (`252,175` killed, `wac = 0`, `144,479` alive), `539/539` crowns, `2,458/2,458` diamonds, `9,224/9,224` DAG entries, `146` wedge2 killers, and `t57_5` (`CFG 1959`). |
| **2. Pure-$B_2$ Dual Barrier (Farkas Theorem)** | **PROVED EXACT-$\mathbb{Q}/\mathbb{Z}$** | Across ALL `144,479` surviving `{5, 6, 7}` 2-balls and ALL `K = 1,833` mirror-closed antisymmetric `edge10` orbits: exact Carathéodory-minimal `464`-tile Farkas witness (`A^T n = 0` over all `1,833` orbits, $P/N = 43316969008085566096 / 1476441881184238226625 \approx +0.0293387566 > 0$, gap `2.33e-9` to global IPM; implies $B_{\text{face\_neg}} \ge 0.004914$ for any `edge10 + crown` potential). |
| **3. Deep `{5, 6, 7}` (`dist_ge8 >= 4`) — NEW Step 1 `om == 0, B_d3 == 0` Certificate** | **VERIFIED EXACT-$\mathbb{Z}$ (`EXIT 0`, `7.46s`)** | Solved one-shot all-`144,479`-tile `om == 0, B_d3 == 0` min-seam LP (`1,249,195 × 243,044`, `5,436,419` nnz, **HiGHS Status 7: Optimal** in `2,695s`), rounded to exact `ℤ` (`phase11_om0_minseam_exact_int.npz`, `S1 = 10^9`), and independently verified zero-float by `verify_phase11_om0_exact_int.py` (`max_q_Z = {5: -499998, 6: -499997, 7: -499996}`, global max `-499,996 * M1 = -4,504,463,964 < 0` across ALL `144,479` 2-balls & `34.8M` wheels, `min_crown = 0`, `max_env = 0`, `min_diam(om==0) = 0`, `min_bc = 0`). |
| **4. `dist_ge8 == 3` Seam — `100.000%` CLOSED IN EXACT-$\mathbb{Z}$ (`0` RESIDUAL!)** | **VERIFIED EXACT-$\mathbb{Z}$ (`EXIT 0`, `10.14s`)** | **NEW (`clamped_I_147k_zeroB7_exact_int.npz` + `verify_clamped_I_147k_exact_int.py`):** Exact C++ zero-reopening audit (`experiments/audit_exact_reopen_d12_c15.py` + `100%` negative controls) proves **`0 / 539`** dead `crown15`, **`0 / 2,458`** dead `diamond12`, and **`0 / 1,129`** dead `crown12` reopen under `8+ → 7` clamping on distance-3 vertices `(zq, fpv, fxv)`, while `dead_dag` (`23,883`) and `dead_wedge2` (`189`) depend strictly on distance `<= 2` vertices (`dag_edge_bank_sweeper.cpp`). Including all `3,184` `U_reopened(7)` tiles (and all `+485` extra `dist == 3` crowns / `+224` diamonds / `+4,103` lifted transitions) closes **`144,479 / 144,479` (`100.000%`!)** of `dist >= 3` (`140,600` non-lifted + `3,879 / 3,879` lifted, **`0` of `47` old residual left**, `tau == 0`, `max_q_Z = -498,852 / 10^9 < 0`)! |
| **5. `dist_ge8 == 2` / `(H, B, I)` Clamped `I`-Regime (`147,663` Tiles) & `B_F7 == 0`** | **ALL `147,663` `I`-TILES & `B_F7 == 0` VERIFIED EXACT-$\mathbb{Z}$; `(B, I)` EDGE COUPLING OPEN** | **NEW (`verify_clamped_I_147k_exact_int.py`):** Proved `100.000%` (`3,184 / 3,184`) of `U_reopened(7)` tiles have a forced `(5, 5)` wing `q >= 8`, closed all **`147,663 / 147,663`** clamped `I`-tiles (`U_144k ∪ U_reopened(7)`) in exact-$\mathbb{Z}$ with **`B_F7 == 0`** (`min = +50 / 10^9 >= 0` across all `31,994` corners with `a ∈ {5, 6}` touching `7` -> **ZERO positive face leak onto any `u = 7 ∈ B` vertex!**), all other faces in `[-0.10, +0.20]`, `om == 0`, and tiny exact-$\mathbb{Z}$ `tau_55q8 = [38806760, 0, 3125100] / 10^9` (`tau(6) == 0`, `tau(7) ≈ 1/320`, `max_q_Z = -499,098 < 0`). Remaining `dist == 2` gaps: (a) aligning `phi_I` (`[-2, 2]` in `clamped_I_147k_zeroB7`) with `H ∪ B` on `(B, I)` edges (whereas flat `ref_map` fails `d = 5, 6` `B`-words, and `phase11_om0`'s `0.17867` jump exceeds `tau2` drain), and (b) `619 / 3,879` lifted tiles reopening if `7`-dependent `dead_dag`/`dead_wedge2` edges break at `dist == 2`. |
| **6. High-Degree Reservoirs (`d >= 15`, `d = 10..14`) & `dist_ge8 ∈ {0, 1}` (`H ∪ B`)** | **`d >= 15` & `d = 10..14` CLOSED; `dist = 0, 1` BARRIER CUT `5×` (`+0.00155 → +0.000299`) + $T_{5,6,8}$ DISCOVERED** | Proved `d >= 15` (`<= 5/10`, `0/41` at `6/10`) & `d = 10..14` (`0/3,158` tight); `pumped_678_to_9plus_ckpt` closes `44,880 / 44,883` (`99.993%`, `3` open `lmax = 8` `d = 7` words at `+0.1`). **NEW (`experiments/step2n_close_dist01_5g.py`, `K = 2,205`):** Adding `529` 5-grams on `d = 6, 7 → 8, 9` and `489` flanking-`H` `(B, B)` rules (zero `I`-coupling!) cut the restricted-basis dual barrier **`5×`** from `step2k`'s `+0.00155` to **`+0.000299`** across `13,009` shells (`10/12` tight shells now `d = 5 (lmax >= 8)` needing `.hat[2, 3]` / `nU = 8 → 5` 5-grams), and uncovered the exact 4-shell **7-vertex flat torus $T_{5,6,8}$** (`2× d=8 [5,5,5,5,6,8,8,6]`, `2× d=5 [5,5,8,6,8]`, `2× d=5 [5,5,8,5,8]`, `1× d=6 [5,8,8,5,8,8]`, $\chi = 0$) forcing `Q <= 0` (not `Q < 0`) as the exact floor on `dist = 0, 1`. |
| **7. Real Exact-$\mathbb{Z}$ Splice Engine (`G_mix`, `tau3_zp == 0`)** | **VERIFIED EXACT-$\mathbb{Z}$ (`EXIT 0`, `0.50s`)** | Wired REAL `pumped_678_to_9plus_ckpt` (`404/404` darts unit-tested vs `referee_kit`) + NEW Step 1 `phase11_om0_minseam_exact_int.npz` (`254/254` edges both orientations incl. fixed `fpv = prev_ccw(p, t1)` + `254/254` faces unit-tested vs `v567`) into `splice_all_degree_exact_int.py` at `S_glob = 9,009,000,000,000` (`tau3_zp == 0`, `0` floats) on a `642`-vertex mixed spherical triangulation (`deg ∈ {5,6,7,8,9,15}`, `dist_to_ge8 ∈ {0,1,2,3,>=4}`). Exact conservation (`sum(Delta_base) = sum(Delta_drain) = 0`, `sum(Q_glob) = 12 * S_glob`), `dist = 0, 1` isolation, and **`0` `dist = 3` `diamond12` leaks** (all `40` `ref_map`-fallback edges strictly `dist == 2` on both endpoints) pass unconditionally. |

---

## 1. Step 1 Breakthrough: Exact-$\mathbb{Z}$ `om == 0, B_d3 == 0` Min-Seam `{5, 6, 7}` Certificate

**Certified Top-Level Artifacts:**
- [`phase11_om0_minseam_exact_int.npz`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/phase11_om0_minseam_exact_int.npz) (`S1 = 10^9`, `0` `wing8` vars)
- [`phase11_om0_minseam_summary.json`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/phase11_om0_minseam_summary.json)
- [`verify_phase11_om0_exact_int.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_phase11_om0_exact_int.py) (standalone zero-scipy, zero-float pure Python `int` verifier -> **`EXIT 0` in `7.46s`**)
- Solver script: [`experiments/step1b_phase11_om0_all144k_minseam.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/experiments/step1b_phase11_om0_all144k_minseam.py)

We formulated and solved the **complete one-shot all-`144,479`-tile `om == 0, B_d3 == 0` min-seam LP** (`1,249,195 × 243,044`, `5,436,419` nnz) via HiGHS IPM to **Status 7: Optimal** (`2,695s`), minimizing `B_face_neg + B_edge_jump` subject to:
1. **`om == 0` identically:** Eliminating all `wing8` variables from `diamond12` so every surviving `diamond12(u, v)` edge pair (`39,110` unique pairs) satisfies `phi[sb1] + phi[sb2] >= 0` directly between endpoints `u` and `v` (`dp == dx == 0`).
2. **`B_d3(q == 5) == 0` identically:** Enforcing `al5, al6, al7, psi >= 0` on every `crown15` / `corner12` entry with opposite wing `q == 5`.
3. **Symmetric anchoring around `Phi_all`'s degree baseline:** `|phi[sb] - ref_map[(du, dv)]| <= B_edge_jump` with `ref_map = {(5,6): -0.20, (5,7): -0.30, (6,7): -0.10, same: 0.00}`, and `al5, al6, al7, psi >= -B_face_neg`.
4. **Full strict negativity:** `Q_567(u) <= -0.0005` across all `140,600` non-lifted 2-balls and all `3,879` lifted 5-, 6-, and 7-wheel DAGs (`34.8M` surviving wheels).

### Exact-$\mathbb{Z}$ Before-vs-After Comparison (`S1 = 10^9`, `verify_phase11_om0_exact_int.py` `EXIT 0`)

| Boundary Seam Quantity | Raw Phase 11 (`phase11_exact_int_certificate.npz`) | **NEW Step 1 (`phase11_om0_minseam_exact_int.npz`)** | Reduction |
| :--- | ---: | ---: | :---: |
| **`om` (`wing8`) `dist == 3` `diamond12` leak** | `+5.3677 * S_glob` (`min om = -5,367,742,411`) | **`0` (`om == 0` identically!)** | **ANNIHILATED ($\infty\times$)** |
| **`B_d3` (`q == 5`) `dist == 3` `zp`-wing spike (`tau3_zp`)** | `3.2762 * S_glob` (`min al(q=5) = -3,276,190,570`) | **`0` (`min_q5 = 0 >= 0` identically!)** | **ANNIHILATED ($\infty\times$)** |
| **`B_face_neg` (`-min(al5, al6, al7, psi)`)** | `4.900235` (`4,900,235,006 / 10^9`) | **`0.067362`** (`67,361,748 / 10^9`) | **`72.7×` smaller** |
| **`B_edge_jump` (`max |phi - ref_map|`)** | `4.855735` (`4,855,734,623 / 10^9`) | **`0.043949`** (`43,948,543 / 10^9`) | **`110.5×` smaller** |
| **Global max vertex charge `max Q_567` (`144,479` tiles / `34.8M` wheels)** | `-3,037,546 / 10^9` (`< 0`) | **`-499,996 / 10^9`** (`{5: -499998, 6: -499997, 7: -499996}`, `< 0`) | **Verified Exact-$\mathbb{Z}$** |
| **Exact `E_BC` vector `bc_Z`** | `[-127147462, -121139878, +121139878, +127147462]` | **`[+37266625, +38266625, -38266625, -37266625]`** (`min_sum = 0`) | **Verified Exact-$\mathbb{Z}$** |

### Geometric Proof & Zero-Trust Wildcard Audit of `dist == 3` (`tau3_zp == 0`)
1. **Zero `diamond12` leak at `dist == 3`:** Every vertex in `diamond12(u, v) = {u, v, p, x, t0, t1, q, r, fpu, fpv, fxu, fxv}` lies at distance `<= 2` from both `u` and `v` (`fpu, fpv` are adjacent to `p ∈ N(u) ∩ N(v)`, and `fxu, fxv` are adjacent to `x ∈ N(u) ∩ N(v)`). With `om == 0`, only `u` and `v` receive edge charge (`dp == dx == 0`), so any `dist == 3` vertex `u` has 100% pure-`{5, 6, 7}` incident `diamond12` stencils and active `E_BC` pairs (`0` edge leaks).
2. **Zero `crown15` `zp`-wing spike (`tau3_zp == 0`):** The unique vertex of `crown15(u, v, w)` that can sit at distance `3` from `u` is `zp` (only when opposite wing `p` has `deg(p) == 5`). Since `min_q5 == 0 >= 0` across all `al5, al6, al7, psi`, gating off a crown at `zp >= 8` replaces a non-negative charge `>= 0` by `0` (`<= 0` change).
3. **Zero-trust lifted `dist == 3` `zp >= 8` wildcard check:** On all `140,600` non-lifted 2-balls, `psi(q == 5) >= 0` closes `dist == 3` unconditionally (`140,600 / 140,600`, `100.00%`). On the `3,879` lifted 2-balls (`d = 5` and `S6_mids / S7_mids`), gating off a face `i` with `s[i] == 5, zp >= 8` can also disable a `zp`-dependent `{5, 6, 7}` DAG edge. Running an exact pure-Python `int` cyclic DP where any layer with `s[i] == 5` may take a wildcard `"W"` node (weight `0`, unconstrained bipartite adjacency to layers `i-1` and `i+1`) proves **`3,832 / 3,879` (`98.79%`)** lifted tiles STILL stay strictly `< 0` (`144,432 / 144,479 = 99.967%` total!), isolating **exactly `47` lifted tiles** (`d5: 36, d6: 7, d7: 4`, e.g., `mid=2, d=5, w=67677, s=67555` at `+0.00337`) that would need an explicit `"W"` wildcard DAG row added in a future Step 1 re-solve.

---

## 2. Exact Minimum-Cardinality Compression of Phase 11's `{5, 6, 7}` $r \le 14$ Pure-D Bank

**Artifacts:** [`run_phase11_bank_compression.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/run_phase11_bank_compression.py), [`phase11_compressed_567_pured_bank.txt`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/phase11_compressed_567_pured_bank.txt), [`phase11_compressed_ids.txt`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/phase11_compressed_ids.txt), [`phase11_compression_summary.json`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/phase11_compression_summary.json).

- **Exact MILP Compression (`mip_rel_gap = 0.0`, Status 7):** `2,893 → 1,821` configs (**`-1,072` configs, `-37.05%`**; `1,819` forced singletons + `2/4` optimal cover of the remaining `2` multi-hit hyperedges).
- **Ring-Size Histogram (`r <= 14`, `0` C-configs):** `{6: 1, 7: 1, 8: 5, 9: 14, 10: 48, 11: 120, 12: 280, 13: 472, 14: 880}`.
- **From-Scratch Verification (`LEAKED = 0`):** Full `{5, 6, 7}` 2-ball enumerator (`396,654` dihedral 2-balls) with only the `1,821`-config bank kills all `252,175` dead tiles directly (`wac = 0`, `144,479` alive, `LEAKED = 0`, `3.85s`), backing both `phase11_exact_int_certificate.npz` and `phase11_om0_minseam_exact_int.npz`.

---

## 3. Exact Rational Farkas Dual Barrier on Pure-$B_2$ Discharging

**Artifacts:** [`diagnose_b2_dual_barrier.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/diagnose_b2_dual_barrier.py), [`certify_b2_edge10_farkas.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/certify_b2_edge10_farkas.py), [`b2_edge10_farkas_certificate.json`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/b2_edge10_farkas_certificate.json).

- **Carathéodory-Minimal `464`-Tile Integer Farkas Witness** over all `144,479` surviving `{5, 6, 7}` 2-balls and all `K = 1,833` mirror-closed antisymmetric `edge10` orbits: exact integer $A_{\text{full}}^T n = 0$, $N = 17,717,302,574,210,858,719,500$, $P = c^T n = 519,803,628,097,026,793,152 > 0$:
  $$t^*_{\text{edge10}}(U_{144,479}) \ge \frac{43,316,969,008,085,566,096}{1,476,441,881,184,238,226,625} \approx +0.0293387566 > 0.$$
- **Analytical Face Lower Bound:** For ANY `edge10 + crown15` discharging potential on `U_{144,479}`, averaging over the `464`-tile witness implies $B_{\text{face\_neg}} \ge P / \sum_s n_s d_s = 519803628097026793152 / 105784011817168125523848 \approx 0.00491382 > 0$.

---

## 4. Step 2 Exact Diagnostics & High-Degree Reservoirs (`dist_ge8 ∈ {0, 1}`, `d = 5..∞`)

1. **Exact-$\mathbb{Z}$ High-Degree Reservoir Proof (`d >= 15` & `d = 10..14`):**
   - Under `front1_orig` (`385` schemas) + our `11,667`-config verified $r \le 14$ Pure-D bank ([`unified_pured_r14_bank_alldeg.txt`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/unified_pured_r14_bank_alldeg.txt), `0` C-configs): **`0 / 41`** surviving spokes into `9+` reach `6/10`, so every surviving spoke transfers `<= 5/10`. Hence for all $d \ge 15$:
     $$Q_{\text{all}}(d) \le \left(6 - \frac{d}{2}\right) S_{\text{glob}} \le -\frac{3}{2}\,S_{\text{glob}} = -13,513,500,000,000 \quad (\ge 0.1000\,S_{\text{glob}}/\text{spoke at } d = 15).$$
   - Also `0 / 3,158` tight words on `d = 10..14` under `front1_orig` (`Q_all <= -0.1 S_glob`).
2. **Targeted Mining & Multi-Spoke Surgical CDCL on the Final 3 Open `lmax = 8` `d = 7` Words (`W1 = [5,6,5,6,5,7,8]`, `W2 = [5,6,7,8,7,5,7]`, `W3 = [5,7,5,7,7,5,8]`):**
   - `pumped_678_to_9plus_ckpt.json` (`765` schemas, `1,510` oriented rules) closes `44,880 / 44,883` (`99.993%`) of all `dist ∈ {0, 1}` words (`0` open on `d = 5, 6, 8, 9, 10..14, >= 15`), leaving only `W1, W2, W3` at `+0.1`.
   - Exhaustive `mine_b2_pured_r14` (`max_m <= 15`, `max_rm <= 5`) on both the baseline witnesses (`0 / 306` subdisks reducible) and the 4 deeply pinned multi-spoke CDCL dodging shells (`experiments/step2i_multispoke_cdcl_close_3.py`, `0` killers) confirms all three `W1, W2, W3` witnesses are `100%` $r \le 14$ Pure-D alive.
3. **High-Resolution `S2 = 720,720` Part3B LP Campaign (`experiments/step2d..2l`):**
   - **Exact Restricted-Basis Dual Barrier (`experiments/step2k_fast_exist_to89_3g.py`):** Restricting deltas to `exist_273 + to89_sp + 3g` (`K = 1,187`, zero brand-new 2-ring dependence on `d = 5, 6, 7`) hits an unregularized (`lp = 0.0000`) dual barrier `z_lp = +0.00955` (`Q >= +0.00155 > 0`), proving that closing `W1, W2, W3` and creating negative `d = 8, 9` slack requires `sp[0, 4]` lookahead on `5/6/7 → 5/6/7`.
   - **Full Compact Basis (`K = 2,447`, `experiments/step2d_certify_dist01_strict_negative.py`):** Outer Round 1 full global verification (with exact shifted 5-gram enumeration) proved that **`d = 8` (`0 / 25,395` open at `Q <= -0.010`)**, **`d = 10..14` (`0 / 7,542` open at `Q <= -0.050`)**, and **raw `max_5g = 0.5858 < 0.6000`** (`d >= 15` strictly negative even raw!) are simultaneously achievable, with `z_lp = 0.00000` persisting across `23,154` Benders shells; however, full Benders convergence across all `7,448` `d = 5, 6, 7 (lmax >= 8)` 2-ring shells remained open (`187 / 7,448` open on `d = 5, 6, 7` and `14 / 5,088` on `d = 9` after Outer Round 1) due to combinatorial 2-ring shell growth under `sp[0, 4]` `→ 5, 6, 7` rules.

---

## 5. Step 3 Exact-$\mathbb{Z}$ Splice Verification & Honest Remaining Seam Residual

**Certified Verification Scripts & Audit JSON:**
- [`splice_all_degree_exact_int.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/splice_all_degree_exact_int.py)
- [`verify_steinberger_all_deg_r14_exact_int.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_steinberger_all_deg_r14_exact_int.py) (**`EXIT 0` in `0.50s`**, pure Python `int`, `0` floats)
- [`all_degree_splice_audit.json`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/all_degree_splice_audit.json)

### 5.1 Real Mixed-Degree Exact-$\mathbb{Z}$ Integration (`G_mix`, `tau3_zp == 0`) — PASS
Wiring REAL `pumped_678_to_9plus_ckpt` (`404/404` darts unit-tested against `referee_kit`) + NEW Step 1 `phase11_om0_minseam_exact_int.npz` (with exact `E_BC`, exact `ref_map` fallback on `dist == 2` `diamond12` edges, and fixed `fpv = G.prev_ccw(p, t1)` orientation unit-tested across `254` edges in both orientations and `254` faces against `v567.spoke10` and `v567.corner12` with `0` discrepancies!) at **`S_glob = 9,009,000,000,000`** (`M1 = 9,009`, `M2 = 12,500,000`, **`tau3_zp = 0`**) on our `642`-vertex mixed spherical triangulation (`deg ∈ {5,6,7,8,9,15}`, `dist_to_ge8 = {0: 3, 1: 32, 2: 46, 3: 54, >=4: 507}`):
- `sum(Delta_base) == 0`, `sum(Delta_drain) == 0`, `sum(Delta_glob) == 0`, `sum(Q_glob) == 12 * S_glob` (**exact Python `int`, `0` floats**).
- `dist_to_ge8 ∈ {0, 1}` exact isolation verified on all `35` vertices.
- **`0` `dist == 3` `diamond12` leaks** (all `40` `ref_map`-fallback edges asserted `dist(u) == 2 and dist(v) == 2`).

### 5.2 Exact Quantitative Obstruction Remaining on `dist == 2` (Honest Conclusion)
Even after annihilating Obstructions #1 (`3.2762 → 0`) & #2 (`5.3677 → 0`) and shrinking Obstruction #3 by `72.7×–110.5×` to the **global HiGHS Status 7 LP optimum** (`B_face_neg = 0.067362`, `B_edge_jump = 0.043949` anchored to `ref_map = (-0.20, -0.30, -0.10)`):
- A single `dist == 2` spoke touching `deg >= 8` still produces up to `2 * B_face_neg + B_edge_jump = 0.178672` (`1,609,656,399,351 / S_glob`) potential jump (plus any `|Phi_all - ref_map|` mismatch on `dist 1 ↔ 2` edges, where `front1_orig` uses `186` `7 → 7` schemas).
- Compare `0.178672` against the proved `d = 15` per-target drain cap (`0.1000 / 4 = 0.0250` -> still **`7.15×`** over cap!) and `d = 8` (`<= 0.015 / 14 = 0.0011` -> **`> 160×`** over cap!).
- **Exact Structural Takeaway:** Pure gate-off + 2-hop `tau2` draining from `{deg >= 8}` is mathematically insufficient to close the `dist == 2` boundary layer.

---

## 6. Clamped-`I` Exact-$\mathbb{Z}$ Breakthrough (`dist >= 3` `100.000%` Closed, `B_F7 == 0`, & $T_{5,6,8}$)

**New Certified Top-Level Artifacts:**
- [`clamped_I_147k_zeroB7_exact_int.npz`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/clamped_I_147k_zeroB7_exact_int.npz) (`SCALE = 10^9`, `om == 0`, `B_F7 == 0`, all `147,663` clamped `I`-tiles)
- [`clamped_I_147k_zeroB7_summary.json`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/clamped_I_147k_zeroB7_summary.json)
- [`verify_clamped_I_147k_exact_int.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_clamped_I_147k_exact_int.py) (standalone zero-float pure Python `int` verifier -> **`EXIT 0` in `10.14s`**)

### 6.1 Unconditional `100.000%` Exact-$\mathbb{Z}$ Closure of `dist >= 3` (`0` of `47` Residual Remaining!)
1. **Exact `8+ → 7` Clamping & Zero-Reopening Theorem (`experiments/audit_exact_reopen_d12_c15.py` + `100%` negative controls):**
   - On `I`-tiles (`deg ∈ {5, 6, 7}, lmax <= 7`), clamping `8+ → 7` in the 2-ring reopens only **`3,184 / 252,175` (`1.26%`)** dead `{5, 6, 7}` 2-balls (`U_reopened(7)`: `{5: 39, 6: 183, 7: 2,962}`), and **`3,184 / 3,184` (`100.000%`)** have at least one `(5, 5)` adjacent 1-ring pair whose shared 2-ring wing `q = s[i]` is forced `>= 8`.
   - Exact C++ ambient verification (`reopen_c15`, `reopen_d12`, with `539/539` & `2,458/2,458` negative controls) proves **`0 / 539` dead `crown15`**, **`0 / 2,458` dead `diamond12`**, and **`0 / 1,129` dead `crown12`** reopen when outer `(zp, zq, zr)` or `(fpu, fpv, fxu, fxv)` are relaxed `7 → 9+`.
   - At `dist(u, H) >= 3`, every vertex of `u`'s 1-ring, 2-ring, `crown12`, `dead_dag` (`23,883` edges), and `dead_wedge2` (`189` wedges) lies at distance `<= 2` from `u` (`deg <= 7` always, confirmed directly in `dag_edge_bank_sweeper.cpp`), so `u ∈ U_144k` and ZERO `dead_dag` / `dead_wedge2` constraints can break. Only `zq` (`crown15`) and `(fpv, fxv)` (`diamond12`) sit at distance `3` from `u`, while neighbors `b, c` at `dist == 2` may lie in `U_reopened(7)` (contributing `+485` extra `crown15` and `+224` extra `diamond12` touching `U_144k`).
2. **Exact-$\mathbb{Z}$ Verification (`verify_clamped_I_147k_exact_int.py`, `EXIT 0`, `10.14s`):**
   - `49,114 / 49,114` extended `crown15 >= 0` (`min = +149`), `39,348 / 39,348` extended `om == 0` `diamond12 >= 0` (`min = +100`), `43,631 / 43,631` `env5/6/7` (`al <= psi`, `max = -50`), `E_BC >= 0`.
   - **`144,479 / 144,479` (`100.000%`!) `dist >= 3` tiles** (`140,600` non-lifted + `3,879 / 3,879` lifted wheels with all `+4,103` extended `U_reopened(7)` transitions, `tau == 0`!) strictly negative: **`max_q_Z = -498,852 / 10^9 < 0`** (`0` of the old `47` lifted wildcard residual remains!).
   - **`3,184 / 3,184` (`100.000%`!) `U_reopened(7)` tiles** strictly negative: `max_q_Z = -499,098 / 10^9 < 0` with `tau_55q8_Z = [38,806,760, 0, 3,125,100]` (`tau(6) == 0`, `tau(7) ≈ 1/320`).
   - **Zero Face Leak onto `u = 7 ∈ B` (`B_F7 == 0`):** Solved through HiGHS crossover (`1.57e-11` primal residual) and verified in exact-`ℤ`: **`min = +50 / 10^9 >= 0`** across all `31,994` corners `(a ∈ {5, 6}; 7, *)`, with all other face corners bounded in `[-99,999,950, +200,000,100]` (`[-0.10, +0.20]`).

### 6.2 `dist = 0, 1` (`H ∪ B`) `5×` Barrier Drop (`step2n`) & Exact 7-Vertex Flat Torus $T_{5,6,8}$
- Adding `529` 5-grams on `d = 6, 7 → 8, 9` and `489` flanking-`H` `(B, B)` rules (`max(b1, b3) >= 8`, zero `I`-coupling!) in `experiments/step2n_close_dist01_5g.py` (`K = 2,205`) collapsed the restricted-basis `dist = 0, 1` dual barrier **`5×`** from `step2k/2m`'s `+0.00155` down to **`+0.000299`** across `13,009` shells (`10 / 12` tight shells now `d = 5 (lmax >= 8)` words lacking `.hat[2, 3]` / `nU = 8 → 5` 5-grams).
- Under a strict `< 0` target (`-0.0002`), `step2n` isolated an exact 4-shell `0`-sum dual cycle (`t_LP = 0.000000` across `8,916` shells) forming a **7-vertex flat torus crystal $T_{5, 6, 8}$** ($V = 7, E = 21, F = 14, \chi = 0$): `2× d=8 [5,5,5,5,6,8,8,6]`, `2× d=5 [5,5,8,6,8]`, `2× d=5 [5,5,8,5,8]`, `1× d=6 [5,8,8,5,8,8]`, proving that `Q <= 0` (not `Q < 0`) is the exact mathematical floor on `dist = 0, 1`.

### 6.3 Exact Remaining Two Gaps to Full Unconditional All-Degree (`d = 5..∞`) Closure
1. **`dist = 0, 1` (`+0.000299`):** Add `.hat[2, 3]` / `nU = 8 → 5` 5-grams to `step2n` (at `Q <= 0`, respecting $T_{5, 6, 8}$) to drive `dist = 0, 1` from `+0.000299` to `0.000000` (`0` open across all `7,448` `B`-words and `d >= 8`).
2. **`dist == 2` (`(B, I)` seam):** (a) Couple/align `phi_I` (`[-2, 2]` in `clamped_I_147k_zeroB7`) on `(B, I)` edges with `H ∪ B` (since pure `spoke10 + diamond12` without `crown15` has a strict positive floor `t* = +0.023200`, and flat `ref_map` fails `d = 5, 6` `B`-words), and (b) close the `619 / 3,879` lifted `I`-tiles that reopen when `7`-dependent `dead_dag` / `dead_wedge2` edges are relaxed on `(I, B, *)` faces at `dist == 2`.
