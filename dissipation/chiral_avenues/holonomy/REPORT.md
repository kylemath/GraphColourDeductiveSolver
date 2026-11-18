# Avenue 1: Discrete Differential Geometry & Turning-Angle Holonomy

**Coordinator**: `chiral-holonomy` (Avenue 1)  
**Directory**: `/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/holonomy/`  
**Reproducible Script**: `/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/holonomy/holonomy_analysis.py`  
**Saved Output Data**: `/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/holonomy/holonomy_results.json`  
**Generated Rule Files**: `/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/holonomy/rules/`

---

## Executive Summary

We formulated and tested discrete geodesic turning-angle curvature ($\kappa_{\text{turn}}$) and transverse degree-gradient holonomy ($\kappa_{\text{deg}} = d_{\text{right}} - d_{\text{left}}$) on planar triangulations across the reducible configuration pool (`pool_configs.json`), the W16 $5/6/7$-world obstruction certificates (`world_567_7_std.pkl`), the $2,477$ gap leaves (`gap_588_rsst71.jsonl`), the synthesized rule set (`synth_rules_588.txt`), and the Benders Pareto frontier (`rsst_k0..k35`).

1. **Reducible Configurations Are Strongly Biased Toward `LL/RR` Convex Pockets (`2.245x` in `RSST 633`, `2.500x` in `Active 588`)**:
   - Along interior non-triangle geodesic $5 \to 6 \to 7 \to 7$ paths ($1 < s_1 < 5$, $1 < s_2 < 6$), reducible configurations strongly favor **same-sign `LL/RR` (cis) turns** ($\kappa_1 \cdot \kappa_2 > 0$, $|\kappa_1 + \kappa_2| \in \{3, 5\}$, curling around a shared concave interior vertex) over **opposite-sign `LR/RL` (trans) inflection corridors** ($\kappa_1 \cdot \kappa_2 < 0$, $|\kappa_1 + \kappa_2| = 1$):
     - **`RSST 633`**: `119` `LL/RR` (`64.67%`) vs `53` `LR/RL` (`28.80%`) vs `12` `Zero` (`6.52%`) — **`LL/LR = 2.245x`**.
     - **`Active 588`**: `105` `LL/RR` (`66.46%`) vs `42` `LR/RL` (`26.58%`) vs `11` `Zero` (`6.96%`) — **`LL/LR = 2.500x`**.
     - **`RSST 45` (the 45 dropped RSST configs covering the 2,477 gap leaves)**: `LR/RL` jumps from `26.58%` to **`42.31%`** (`14` `LL/RR` vs `11` `LR/RL`, **`LL/LR = 1.273x`**).
     - **`External 3,462`**: `659` `LL/RR` (`61.19%`) vs `298` `LR/RL` (`27.67%`) vs `120` `Zero` (`11.14%`) — **`LL/LR = 2.211x`**.
   - **Algebraic Null Control**: When paths are allowed to terminate on the exterior ring ($I \cup R$ unweighted across all degrees), every interior edge has exact mirror-paired fan sectors, yielding `60,920 LL/RR == 60,920 LR/RL` (`ratio = 1.000x` in `RSST 633`), confirming zero algorithmic bias in the curvature measurement. Restricting to interior 4-paths ($I \to I \to I \to I$, all degrees) yields `10,334 LL/RR vs 7,246 LR/RL` (`ratio = 1.426x` in `RSST 633`; `9,446 / 6,488 = 1.456x` in `Active 588`; `888 / 758 = 1.172x` in `RSST 45`; `78,236 / 56,328 = 1.389x` in `External 3,462`) because `LL/RR` curling paths remain inside compact configuration interiors while `LR/RL` inflection corridors exit through the boundary ring $R$.

2. **W16 $5/6/7$-World Obstruction Receivers (`world_567_7_std.pkl`) Are Dominated by `LR/RL` Inflection Corridors (`80%` overall, `100%` of $|\kappa_1+\kappa_2|=1$ paths)**:
   - Across the 7 core W16 obstruction receiver hubs (`r6b`, `r4b` [heaviest at 8.7%], `r5`, `r3b`, `r7a` [5.0%], `r7b`, `r6d`), **`8/10` (`80.0%`)** of 1-ring $w[k](5) \to w[i](6) \to \text{center}(7) \to w[j](7)$ paths (`s2 not in (1,6)`) are **`LR/RL` trans inflection corridors** (`2/10` `LL/RR`), and **`100%` (`3/3`) of minimal-turning-sum ($|\kappa_1 + \kappa_2| = 1$) paths (`r4b`, `r5`, `r6d`) are `LR/RL`** (across all 18 1-ring + 2-ring explicit paths, `10/18 = 55.56%` are `LR/RL` and `8/18 = 44.44%` are `LL/RR`).
   - On `r5` (`5556677/6767657`) and `r7b` (`5567577/7675776`), the `LR` inflection paths `w[2](5)->w[3](6)->center(7)->w[5](7)` and `w[1](5)->w[2](6)->center(7)->w[5](7)` have **exact zero integrated transverse degree holonomy** ($\sum_{m=1}^3 \kappa_{\text{deg}}(e_m) = 0 + (-1) + 1 = 0$ and $0 + (-2) + 2 = 0$).

3. **Exact `LR` Trans-Inflection Law in `ST_` Tunnels & Hypergeometric Survival ($p = 1.68 \times 10^{-9}$) of Zero-Holonomy `SP_` Rules on the Pareto Frontier**:
   - **Chiral Curvature Jump (`synth_rules_588.txt`)**: In `RSST 71` (`drule`), `50/71 (70.42%)` have $\kappa_{\text{sp}} \neq 0$, `22/71 (30.99%)` have non-zero 2-ring hat curvature ($\kappa_{\text{hat}} \neq 0$), and only `2/71 (2.82%)` (`2/2 = 100.0%` of pinned-fan parts) have $\kappa_{\text{fan}} \neq 0$. In contrast, `ST_` rules have **`36/40 (90.00%)` $\kappa_{\text{hat}} \neq 0$** and **`10/40 (25.00%)` (`10/14 = 71.43%` of pinned-fan parts) $\kappa_{\text{fan}} \neq 0$**, and `SP_` rules have **`362/493 (73.43%)` $\kappa_{\text{hat}} \neq 0$** and **`290/493 (58.82%)` (`290/330 = 87.88%` of pinned-fan parts) $\kappa_{\text{fan}} \neq 0$**.
   - **100% `LR` Trans-Inflection Law on `hub=6,7` `ST_` Tunnels**: All `10/10` `ST_` tunnel pairs (`40` parts) redirect charge across a non-adjacent geodesic spoke step (`s=2, 3, 4`). In **5 out of 5 (`100%`)** of the `hub in {6,7}` tunnel pairs (`STm_6639/6640`, `STm_6661/6662`, `STm_9301/9302`, `STm_11505/11506`, `STm_11531/11532`), the hub redirect turn $\kappa_{\text{turn}}$ and the old-target fan gradient $\kappa_{\text{fan}}(v_{\text{old}})$ have **strictly opposite signs ($\kappa_{\text{turn}} \cdot \kappa_{\text{fan}}(v_{\text{old}}) < 0$)**, with **exact zero net holonomy $\kappa_{\text{turn}} + \kappa_{\text{hat}}(v_{\text{old}}) + \kappa_{\text{fan}}(v_{\text{old}}) = 0$** on `STm_9301/9302` and `STm_11505/11506`.
   - **Pareto Frontier Separation (`rsst_k0 -> rsst_k5`, $p = 1.68 \times 10^{-9}$)**: At `rsst_k0` (`483 SP_` parts, `243` mirror units), `41` `SP_` parts (`22` mirror units) have **exact zero transverse degree holonomy** ($\kappa_{\text{sp}} + \kappa_{\text{hat}} + \kappa_{\text{fan}} = 0$). Adding the first 5 Benders RSST configurations (`[77, 161, 214, 516, 534]` at `rsst_k5`, leaving `303` `SP_` parts / `153` mirror units) eliminates **`180/442 (40.72%)`** of the non-zero transverse-holonomy `SP_` parts (`90/221` mirror units), but eliminates **`0/41 (0.00%)` of the zero-transverse-holonomy `SP_` parts** (`0/22` mirror units; exact hypergeometric $p = 1.68 \times 10^{-9}$ by parts, $p = 2.07 \times 10^{-5}$ by mirror units). The zero-holonomy `SP_` share more than doubles from `8.49%` (`k=0`) to `13.53%` (`k=5`), `18.03%` (`k=25`), and `18.18%` (`k=35`).

4. **`fast_compress` Verification & Negative Controls**:
   - **Complete Redundancy of All 128 Fan Pins in `ST_` Tunnels (`rules_st_strip_all_fans.txt`)**: Stripping all `128` 2-ring fan pins across all `40` `ST_` tunnel parts while retaining their 1-ring spokes ($\kappa_{\text{sp}}$) and 2-ring hats ($\kappa_{\text{hat}}$) passes `fast_compress --mode sep` across `d=5..17` with **`rc=0, total_violated=0, tail_d0=15`**, whereas stripping the `156` hat pins ($\kappa_{\text{hat}}$) on `ST_` rules (`rules_nc_st_strip_hats.txt`) fails with **`rc=1, violated=334` at `d=7`**.
   - **Essentiality of Zero-Transverse-Holonomy `SP_` Rules**: Dropping the `43` (`synth_rules_588`) or `41` (`rsst_k5`) zero-transverse-holonomy `SP_` parts fails `fast_compress` with **`rc=1, violated=11` at `d=7`** on both `active_588.txt` and `rsst_k5_active.txt`. Even dropping the single non-trivial cancellation pair `SP_9690`/`SPm_9690` (`2` parts with $(\kappa_{\text{sp}}, \kappa_{\text{hat}}, \kappa_{\text{fan}}) = (+2, -3, +1) \implies \sum \kappa = 0$) fails `fast_compress` with **`rc=1, violated=1` at `d=8`**.
   - **Candid Negative Results (Anti-Goodharting)**:
     1. **Same-Word Leaf Control (`gap_588_rsst71.jsonl` vs `stage1_ext_profile.jsonl`)**: Within the exact same `120` `(d, link)` 1-ring words, comparing the `2,477` uncovered gap leaves against the `19,598` `active_588`-covered leaves yields nearly identical 2-ball path turning distributions (`all_5677`: `49.72%` vs `48.66%` `LR/(LL+LR)`; `geodesic_5677`: `28.64%` `LR/RL` [`46.78%` `LR/(LL+LR)`] in gap leaves vs `26.24%` `LR/RL` [`44.65%` `LR/(LL+LR)`] in covered leaves), and on strictly pinned `[5]->[6]->[7]->[7]` paths (`exact_pinned_5677`), the gap `LR/(LL+LR)` share is actually *lower* than in same-word covered leaves (`49.44%` [`2,961 / 5,989`] vs `53.93%` [`22,064 / 40,916`]). Why? Because `link` fixes the 1-ring topology of $B_2(0)$, and reducible configurations separate leaves within a fixed `link` via specific 2-ring degree pins (`vars`), not by altering the 1-ring path turning angles.
     2. **`ST_` Tunnel Ablation Control (`rules_drop_8_zerohol_st.txt` vs `rules_nc_drop_8_nonzerohol_st.txt`)**: Dropping the `2` exact zero-holonomy `ST_` tunnel pairs (`STm_9301/9302`, `STm_11505/11506` = `8` parts) fails with `rc=1, violated=1` at `d=7`, and dropping an equal-size control of `2` non-zero-holonomy `ST_` tunnel pairs (`STm_6639/6640`, `STm_6661/6662` = `8` parts) fails with `rc=1, violated=2` at `d=7` — confirming that all `10` `ST_` tunnels are active LP constraints at `588` configs, not uniquely the zero-holonomy tunnels.
     3. **174 SP Hub Ledger Target Tie-Breaking (`rules_policy_h1_holonomy_target.txt` vs `B1_78` and `rules_nc_policy_h2_antiholonomy.txt`)**: Holding primary target features `(int(deg>=9), n5_first, n5_vis)` fixed across the `169` multi-candidate SP ledgers, breaking ties via transverse holonomy cancellation (`H1`, $\min |\Sigma_{\text{trans}}|$) matches LP target selection on `108/169` (`63.91%`) ledgers — identical in total LP agreement count to Track 2's `B1_78` (`108/169`) — while shifting `11` tied ledgers to reduce `d=7` violated words from `74` (`B1_78`) to **`71` (`H1`)**, whereas the clean isolated anti-holonomy tie-breaker (`H2_nc`, shifting `8` tied ledgers) degrades LP agreement to `103/169` (`60.95%`) and increases `d=7` violated words to **`80`**. Thus holonomy tie-breaking provides a modest, genuine directional improvement (`71` vs `74` vs `80`), but single-hub heuristics cannot replace multi-hub LP/Benders coupling (`0` violated words).

---

## 1. Mathematical Formulation of Discrete Turning-Angle & Transverse Holonomy

In a planar triangulation with counterclockwise (CCW) rotation system $\text{rot}_u$, a directed path $P = (v_0 \to v_1 \to v_2 \to v_3)$ carries two complementary discrete curvature invariants:

### 1.1 Combinatorial Geodesic Sector Curvature ($\kappa_{\text{turn}}$)
At an interior vertex $v_m$ of degree $d_m = \deg(v_m)$ along $v_{m-1} \to v_m \to v_{m+1}$, let
$$s_m = \big(\text{idx}_{v_m}(v_{m+1}) - \text{idx}_{v_m}(v_{m-1})\big) \bmod d_m \in \{1, \dots, d_m - 1\}$$
be the CCW spoke step from the incoming edge $(v_m, v_{m-1})$ to the outgoing edge $(v_m, v_{m+1})$. Because CCW rotation sweeps from the right side of the directed edge $v_{m-1} \to v_m$ ($s_m = 1$) to the left side ($s_m = d_m - 1$), the number of fan sectors to the right and left of the path at $v_m$ are $d_{\text{right}}^{\text{sec}} = s_m$ and $d_{\text{left}}^{\text{sec}} = d_m - s_m$. The discrete turning curvature at $v_m$ is:
$$\kappa_{\text{turn}}(v_m) = d_{\text{right}}^{\text{sec}} - d_{\text{left}}^{\text{sec}} = 2 s_m - d_m.$$
- Under mirror reflection ($\text{rot}_u \mapsto \text{reversed}(\text{rot}_u)$), $s_m \mapsto d_m - s_m$ and $\kappa_{\text{turn}}(v_m) \mapsto -\kappa_{\text{turn}}(v_m)$.
- A step $s_m \in \{1, d_m - 1\}$ turns immediately along a shared triangle face; a **non-triangle geodesic step** satisfies $1 < s_m < d_m - 1$.
- Along a 4-vertex path $v_0(5) \to v_1(6) \to v_2(7) \to v_3(7)$ with non-triangle steps $s_1 \in \{2, 3, 4\}$ and $s_2 \in \{2, 3, 4, 5\}$:
  - $\kappa_1 = \kappa_{\text{turn}}(v_1) \in \{-2, 0, +2\}$,
  - $\kappa_2 = \kappa_{\text{turn}}(v_2) \in \{-3, -1, +1, +3\}$.
  - **`LL/RR` (cis convex pocket, $\kappa_1 \cdot \kappa_2 > 0$)**: Two consecutive turns of the same sign curl around a shared interior vertex, giving integrated turning number $|\kappa_1 + \kappa_2| \in \{3, 5\}$.
  - **`LR/RL` (trans inflection corridor, $\kappa_1 \cdot \kappa_2 < 0$)**: Opposite-sign turns cancel to the minimal odd residual $|\kappa_1 + \kappa_2| = 1$, forming an S-shaped inflection corridor.
  - **`Zero` (straight through $v_1(6)$, $\kappa_1 = 0$)**: $s_1 = 3$ bisects the degree-6 vertex with $|\kappa_1 + \kappa_2| \in \{1, 3\}$.

### 1.2 Transverse Degree-Gradient Curvature ($\kappa_{\text{deg}} = d_{\text{right}} - d_{\text{left}}$)
For a 2-ring discharging rule (`drule`, `ST_`, `SP_`) centered at hub $u$ sending charge along target spoke $e = (u \to s_2)$, the three concentric rings around $e$ have right-minus-left degree differences:
$$\kappa_{\text{sp}} = \deg(s_1) - \deg(s_3), \qquad \kappa_{\text{hat}} = \deg(s_2.\text{hat}) - \deg(s_3.\text{hat}), \qquad \kappa_{\text{fan}} = \deg(s_2.\text{fans}[0]) - \deg(s_2.\text{fans}[-1]),$$
and **total transverse degree holonomy**:
$$\Sigma_{\text{trans}} = \kappa_{\text{sp}} + \kappa_{\text{hat}} + \kappa_{\text{fan}}.$$
Under the exact mirror involution `mirror_slots(slots)` (`verify_compact_4ct.py`), $(\kappa_{\text{sp}}, \kappa_{\text{hat}}, \kappa_{\text{fan}}) \mapsto (-\kappa_{\text{sp}}, -\kappa_{\text{hat}}, -\kappa_{\text{fan}})$ and $\Sigma_{\text{trans}} \mapsto -\Sigma_{\text{trans}}$.

---

## 2. Quantitative Results Across Datasets

### 2.1 Reducible Configuration Pool (`pool_configs.json`: 4,095 Configurations)

| Configuration Subset | Configs | Geodesic $5\to 6\to 7\to 7$ Paths | `LL/RR` (cis pocket) | `LR/RL` (trans corridor) | `Zero` ($\kappa_1=0$) | `LL/RR` vs `LR/RL` Ratio | Interior All-Deg Geod `LL/LR` | Null Control ($I\cup R$) `LL/LR` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`RSST 633`** (`0..632`) | 633 | 184 | **119 (64.67%)** | 53 (28.80%) | 12 (6.52%) | **2.245x** | 1.426x (`10,334 / 7,246`) | **1.000x** (`60,920 / 60,920`) |
| **`Active 588`** (`active_588.txt`) | 588 | 158 | **105 (66.46%)** | 42 (26.58%) | 11 (6.96%) | **2.500x** | 1.456x (`9,446 / 6,488`) | **1.000x** (`55,956 / 55,956`) |
| **`RSST 45` (Dropped)** | 45 | 26 | **14 (53.85%)** | **11 (42.31%)** | 1 (3.85%) | **1.273x** | 1.172x (`888 / 758`) | **1.000x** (`4,964 / 4,964`) |
| **`External 3,462`** (`633..4094`) | 3,462 | 1,077 | **659 (61.19%)** | 298 (27.67%) | 120 (11.14%) | **2.211x** | 1.389x (`78,236 / 56,328`) | **1.000x** (`369,844 / 369,844`) |

- Breakdown of $|\kappa_1 + \kappa_2|$ on `RSST 633` geodesic $5 \to 6 \to 7 \to 7$ paths:
  - `LL/RR` with $|\kappa_1 + \kappa_2| = 5$: **`76`** (`41.30%`)
  - `LL/RR` with $|\kappa_1 + \kappa_2| = 3$: **`43`** (`23.37%`)
  - `LR/RL` with $|\kappa_1 + \kappa_2| = 1$: **`53`** (`28.80%`)
  - `Zero` with $|\kappa_1 + \kappa_2| \in \{1, 3\}$: **`12`** (`6.52%`)
- Notice that the `45` dropped RSST configurations (`RSST 45`, whose removal creates the `2,477` gap leaves) have a **`1.59x` higher fraction of `LR/RL` inflection paths** (`42.31%` vs `26.58%` in `Active 588`) and a lower all-degree interior `LL/LR` ratio (`1.172x` vs `1.456x`).

### 2.2 W16 $5/6/7$-World Obstruction Receivers (`world_567_7_std.pkl`)

Across the 7 core W16 obstruction receiver hubs (`r6b`, `r4b`, `r5`, `r3b`, `r7a`, `r7b`, `r6d`), there are `10` explicit 1-ring $w[k](5) \to w[i](6) \to \text{center}(7) \to w[j](7)$ paths with non-triangle center step $s_2 \notin \{1, 6\}$ (`8 LR/RL`, `2 LL/RR`), plus `8` 2-ring hat-initiated paths (`2 LR/RL`, `6 LL/RR`; total `18` explicit paths: `10 LR/RL`, `8 LL/RR`):

| Receiver | `(w, s)` Hub Specification | Path $v_0(5) \to v_1(6) \to \text{center}(7) \to v_3(7)$ | $(\kappa_1, \kappa_2)$ | $\kappa_1 + \kappa_2$ | Turning Class | $(\kappa_{\text{deg}}(e_1), \kappa_{\text{deg}}(e_2), \kappa_{\text{deg}}(e_3))$ | $\sum \kappa_{\text{deg}}$ |
|---|---|---|---:|---:|---|---:|---:|
| **`r6b`** | `5556667 / 7576677` | `w[2](5)->w[3](6)->center(7)->w[6](7)` | `(+4, -1)` | `+3` | **`LR` (trans)** | `(+1, -1, -1)` | `-1` |
| **`r4b`** (#1, 8.7%) | `5556677 / 7576757` | `w[2](5)->w[3](6)->center(7)->w[5](7)` | `(+4, -3)` | **`+1`** | **`LR` (trans)** | `(+1, -1, +1)` | `+1` |
| **`r4b`** (#1, 8.7%) | `5556677 / 7576757` | `w[2](5)->w[3](6)->center(7)->w[6](7)` | `(+4, -1)` | `+3` | **`LR` (trans)** | `(+1, -1, -2)` | `-2` |
| **`r5`** | `5556677 / 6767657` | `w[2](5)->w[3](6)->center(7)->w[5](7)` | `(+4, -3)` | **`+1`** | **`LR` (trans)** | **`(0, -1, +1)`** | **`0`** |
| **`r5`** | `5556677 / 6767657` | `w[2](5)->w[3](6)->center(7)->w[6](7)` | `(+4, -1)` | `+3` | **`LR` (trans)** | `(0, -1, -2)` | `-3` |
| **`r3b`** | `5556767 / 7577576` | `w[2](5)->w[3](6)->center(7)->w[6](7)` | `(+4, -1)` | `+3` | **`LR` (trans)** | `(0, -2, -1)` | `-3` |
| **`r7b`** | `5567577 / 7675776` | `w[1](5)->w[2](6)->center(7)->w[5](7)` | `(+4, -1)` | `+3` | **`LR` (trans)** | **`(0, -2, +2)`** | **`0`** |
| **`r7b`** | `5567577 / 7675776` | `w[1](5)->w[2](6)->center(7)->w[6](7)` | `(+4, +1)` | `+5` | `LL` (cis) | `(0, -2, -2)` | `-4` |
| **`r6d`** | `5566767 / 7577577` | `w[1](5)->w[2](6)->center(7)->w[4](7)` | `(+4, -3)` | **`+1`** | **`LR` (trans)** | `(0, -1, 0)` | `-1` |
| **`r6d`** | `5566767 / 7577577` | `w[1](5)->w[2](6)->center(7)->w[6](7)` | `(+4, +1)` | `+5` | `LL` (cis) | `(0, -1, -1)` | `-2` |

### 2.3 The 2,477 Gap Leaves (`gap_588_rsst71.jsonl`) vs Same-Word Covered Leaves (`stage1_ext_profile.jsonl`)

| Dataset | Leaves | Words | Path Filter | Total Paths | `LL/RR` (cis) | `LR/RL` (trans) | `Zero` ($\kappa_1=0$) | `LR / (LL + LR)` |
|---|---:|---:|---|---:|---:|---:|---:|---:|
| **`gap_588_rsst71.jsonl`** | 2,477 | 120 | All $5\to 6\to 7\to 7$ (`all_5677`) | 92,571 | 32,320 (34.91%) | 31,959 (34.52%) | 28,292 (30.56%) | **49.72%** |
| **`stage1_ext_profile` (Same 120 Words, Covered)** | 19,598 | 120 | All $5\to 6\to 7\to 7$ (`all_5677`) | 970,723 | 336,350 (34.65%) | 318,828 (32.84%) | 315,545 (32.51%) | **48.66%** |
| **`gap_588_rsst71.jsonl`** | 2,477 | 120 | Geodesic $5\to 6\to 7\to 7$ (`geodesic_5677`) | 47,725 | 15,551 (32.58%) | 13,668 (28.64%) | 18,506 (38.78%) | **46.78%** |
| **`stage1_ext_profile` (Same 120 Words, Covered)** | 19,598 | 120 | Geodesic $5\to 6\to 7\to 7$ (`geodesic_5677`) | 480,486 | 156,266 (32.52%) | 126,067 (26.24%) | 198,153 (41.24%) | **44.65%** |
| **`gap_588_rsst71.jsonl`** | 2,477 | 120 | Exact-Pinned `[5]->[6]->[7]->[7]` (`exact_pinned_5677`) | 5,989 | 3,028 (50.56%) | 2,961 (49.44%) | 0 (0.00%) | **49.44%** |
| **`stage1_ext_profile` (Same 120 Words, Covered)** | 19,598 | 120 | Exact-Pinned `[5]->[6]->[7]->[7]` (`exact_pinned_5677`) | 40,916 | 18,852 (46.07%) | 22,064 (53.93%) | 0 (0.00%) | **53.93%** |

- **Negative Control Finding**: Within the exact same 120 `(d, link)` words, 2-ball path turning ratios do not separate the `2,477` gap leaves from the `19,598` covered leaves (`46.78%` vs `44.65%` on geodesic paths, and `49.44%` vs `53.93%` — slightly *lower* in gap leaves — on exact-pinned `[5]->[6]->[7]->[7]` paths). This proves that 2-ball path turning angles are governed by the 1-ring word `(d, link)`, whereas `active_588` kills individual leaves within a word by matching specific 2-ring degree pins (`vars`).

---

## 3. Holonomy Structure of `synth_rules_588.txt` and the Benders Pareto Frontier

### 3.1 Transverse Curvature Across Rule Families (`synth_rules_588.txt`)

| Rule Family | Parts | $\kappa_{\text{sp}} \neq 0$ | $\kappa_{\text{hat}} \neq 0$ | Pinned Fan Endpoints | $\kappa_{\text{fan}} \neq 0$ (% of All / % of Pinned) |
|---|---:|---:|---:|---:|---:|
| **`drule` (RSST 71)** | 71 | 50 (70.42%) | **22 (30.99%)** | 2 | **2 (2.82% / 100.00%)** |
| **`ST_` (Tunnels)** | 40 | 28 (70.00%) | **36 (90.00%)** | 14 | **10 (25.00% / 71.43%)** |
| **`SP_` (Overflow)** | 493 | 354 (71.81%) | **362 (73.43%)** | 330 | **290 (58.82% / 87.88%)** |

### 3.2 Exact `LR` Trans-Inflection Law in `ST_` Tunnel Pairs (`10` Tunnel Pairs = `40` Parts)

Every `ST_` tunnel consists of a negative rule `STm_X` (`w = -6` at old target $v_{\text{old}}$, plus mirror `STm_Xm`) and a rotated positive rule `STp_Y` (`w = +6` at new target $v_{\text{new}}$, plus mirror `STp_Ym`) on the exact same hub picture:

| Tunnel Pair (`neg / pos`) | Hub $h$ | Step $s$ | $\kappa_{\text{turn}} = 2s - h$ | Old Target $(\kappa_{\text{sp}}, \kappa_{\text{hat}}, \kappa_{\text{fan}})$ | New Target $(\kappa_{\text{sp}}, \kappa_{\text{hat}}, \kappa_{\text{fan}})$ | $\kappa_{\text{turn}} \cdot \kappa_{\text{fan}}(v_{\text{old}})$ | Inflection Sign | Net Holonomy $\kappa_{\text{turn}} + \kappa_{\text{hat}}(v_{\text{old}}) + \kappa_{\text{fan}}(v_{\text{old}})$ |
|---|---:|---:|---:|---|---|---:|---|---:|
| **`STm_6639 / STp_6640`** | 6 | 4 | `+2` | `(0.0, +2.0, -1.0)` | `(-1.0, +2.0, 0.0)` | **`-2.0 < 0`** | **`LR` (opposite)** | `+3.0` |
| **`STm_6661 / STp_6662`** | 7 | 3 | `-1` | `(+1.0, -1.0, +1.0)` | `(0.0, 0.0, 0.0)` | **`-1.0 < 0`** | **`LR` (opposite)** | `-1.0` |
| **`STm_6701 / STp_6702`** | 5 | 3 | `+1` | `(-1.0, +1.0, 0.0)` | `(0.0, +2.0, 0.0)` | `0.0` | `fan=0` | `+2.0` |
| **`STm_7022 / STp_7023`** | 5 | 3 | `+1` | `(-3.0, +1.0, 0.0)` | `(0.0, +2.0, 0.0)` | `0.0` | `fan=0` | `+2.0` |
| **`STm_7571 / STp_7572`** | 5 | 3 | `+1` | `(-2.0, +2.0, 0.0)` | `(0.0, +2.0, 0.0)` | `0.0` | `fan=0` | `+3.0` |
| **`STm_9301 / STp_9302`** | 6 | 2 | `-2` | `(+1.0, +1.0, +1.0)` | `(-2.5, -2.0, 0.0)` | **`-2.0 < 0`** | **`LR` (opposite)** | **`0.0` (exact zero)** |
| **`STm_11487 / STp_11488`** | 5 | 3 | `+1` | `(-2.0, +1.0, 0.0)` | `(-1.0, +2.0, 0.0)` | `0.0` | `fan=0` | `+2.0` |
| **`STm_11505 / STp_11506`** | 6 | 2 | `-2` | `(+1.0, +1.0, +1.0)` | `(-2.0, -2.0, 0.0)` | **`-2.0 < 0`** | **`LR` (opposite)** | **`0.0` (exact zero)** |
| **`STm_11531 / STp_11532`** | 6 | 2 | `-2` | `(+1.0, 0.0, +1.0)` | `(0.0, -2.0, 0.0)` | **`-2.0 < 0`** | **`LR` (opposite)** | `-1.0` |
| **`STm_11559 / STp_11560`** | 5 | 3 | `+1` | `(-1.0, +1.0, 0.0)` | `(-1.0, +2.0, 0.0)` | `0.0` | `fan=0` | `+2.0` |

- Across all `10` tunnel pairs (`40` parts), **5 out of 5 (`100%`)** of the `hub in {6,7}` tunnels (which are precisely the 5 tunnels with $\kappa_{\text{fan}}(v_{\text{old}}) \neq 0$) have **strictly opposite signs between $\kappa_{\text{turn}}$ and $\kappa_{\text{fan}}(v_{\text{old}})$** ($\kappa_{\text{turn}} \cdot \kappa_{\text{fan}}(v_{\text{old}}) < 0$), and `2` tunnels (`STm_9301/9302` and `STm_11505/11506`) satisfy $\kappa_{\text{turn}} + \kappa_{\text{hat}}(v_{\text{old}}) + \kappa_{\text{fan}}(v_{\text{old}}) = 0.0$.

### 3.3 Pareto Frontier Survival of Zero-Transverse-Holonomy `SP_` Rules (`rsst_k0..k35`)

| Pareto Point | Active Configs | `ST_` Parts | `SP_` Parts | Zero-Holonomy `SP_` ($\Sigma_{\text{trans}} = 0$) | Non-Zero-Holonomy `SP_` ($\Sigma_{\text{trans}} \neq 0$) | Zero-Holonomy Share |
|---|---:|---:|---:|---:|---:|---:|
| **`rsst_k0`** | 588 | 40 | 483 | **41** (`22` mirror units) | 442 (`221` mirror units) | **8.49%** |
| **`rsst_k5`** | 593 | 36 | 303 | **41 (100% survived!)** | 262 (`-180` eliminated) | **13.53%** |
| **`rsst_k10`** | 598 | 36 | 196 | 28 | 168 | **14.29%** |
| **`rsst_k15`** | 603 | 28 | 140 | 16 | 124 | **11.43%** |
| **`rsst_k20`** | 608 | 24 | 97 | 11 | 86 | **11.34%** |
| **`rsst_k25`** | 613 | 20 | 61 | 11 | 50 | **18.03%** |
| **`rsst_k30`** | 618 | 20 | 30 | 4 | 26 | **13.33%** |
| **`rsst_k35`** | 623 | 8 | 22 | 4 | 18 | **18.18%** |

- Between `rsst_k0` and `rsst_k5` (adding the top 5 Benders RSST configurations `[77, 161, 214, 516, 534]`), **`180/442 (40.72%)`** of non-zero transverse-holonomy `SP_` parts (`90/221` mirror units) are eliminated, whereas **`0/41 (0.00%)`** of zero-transverse-holonomy `SP_` parts (`0/22` mirror units) are eliminated:
  - Exact hypergeometric $p$-value (by parts, `41/41` surviving out of `483 -> 303`): $p = \binom{442}{262} / \binom{483}{303} = \mathbf{1.6775 \times 10^{-9}}$.
  - Exact hypergeometric $p$-value (by mirror units, `22/22` surviving out of `243 -> 153`): $p = \binom{221}{131} / \binom{243}{153} = \mathbf{2.0735 \times 10^{-5}}$.

---

## 4. `fast_compress` Rule Experiments & Negative Controls

All 12 generated rule files in `/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/holonomy/rules/` are produced deterministically by `holonomy_analysis.py`, verified for exact mirror closure (`check_mirror_closed`), and tested on `/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress`:

| Experiment / Control | Rule File (`rules/`) | Active Set | Mode | Pins / Parts Changed | `rc` | `violated` Words | Breakdown by Degree `d` |
|---|---|---|---|---|---:|---:|---|
| **Baseline (`synth_rules_588`)** | `synth_rules_588.txt` | `active_588` | `sep` (`5..17`) | `604` parts (baseline) | **`0`** | **`0`** | `d=5..17: 0` (`tail_d0=15`) |
| **Positive: Strip All 128 `ST_` Fan Pins (Keep $\kappa_{\text{sp}}, \kappa_{\text{hat}}$)** | `rules_st_strip_all_fans.txt` | `active_588` | `sep` (`5..17`) | `-128` fan pins across `40` `ST_` parts | **`0`** | **`0`** | `d=5..17: 0` (`tail_d0=15`) |
| **NC1: Strip 156 `ST_` Hat Pins (Destroy $\kappa_{\text{hat}}$ on `ST_`)** | `rules_nc_st_strip_hats.txt` | `active_588` | `degs` (`5..11`) | `-156` hat pins across `40` `ST_` parts | `1` | **`334`** | `d=5:0, d=6:0, d=7:334` |
| **NC2: Relax `SP_` Target Fan Endpoints (Destroy $\kappa_{\text{fan}}$)** | `rules_nc_relax_holonomy_fan_endpoints.txt` | `active_588` | `degs` (`5..11`) | `-588` fan endpoint pins | `1` | **`4`** (`d=5`) | `d=5:4` (stops at `d=5`) |
| **NC3: Relax Flanking Hats `s2.hat, s3.hat` (Destroy $\kappa_{\text{hat}}$)** | `rules_nc_relax_holonomy_flanking_hats.txt` | `active_588` | `degs` (`5..11`) | `-828` flanking hat pins | `1` | **`10`** (`d=5`) | `d=5:10` (stops at `d=5`) |
| **NC4: Relax `SP_` Middle Fans (Unpaired Sender Broadening)** | `rules_keep_holonomy_endpoints_relax_midfans.txt` | `active_588` | `degs` (`5..11`) | `-76` mid-fan pins | `1` | **`4`** (`d=7`) | `d=5:0, d=6:0, d=7:4` |
| **Ablation 1: Drop 43 Zero-Holonomy `SP_` Parts (`active_588`)** | `rules_drop_43_zerohol_sp.txt` | `active_588` | `degs` (`5..11`) | `-43` parts ($\Sigma_{\text{trans}}=0$) | `1` | **`11`** | `d=5:0, d=6:0, d=7:11` |
| **Ablation 2: Drop 41 Zero-Holonomy `SP_` Parts (`rsst_k5`)** | `rsst_k5_drop_41_zerohol_sp.txt` | `rsst_k5_active` | `degs` (`5..11`) | `-41` parts ($\Sigma_{\text{trans}}=0$) | `1` | **`11`** | `d=5:0, d=6:0, d=7:11` |
| **Ablation 3: Drop Only `SP_9690/m` (`+2 - 3 + 1 = 0` Cancellation)** | `rules_drop_sp9690.txt` | `active_588` | `degs` (`5..11`) | `-2` parts (`SP_9690/m`) | `1` | **`1`** | `d=5:0, d=6:0, d=7:0, d=8:1` |
| **Ablation 4a: Drop 2 Zero-Holonomy `ST_` Tunnels (`9301, 11505`)** | `rules_drop_8_zerohol_st.txt` | `active_588` | `degs` (`5..11`) | `-8` parts (`2` tunnels, $\text{net}=0$) | `1` | **`1`** | `d=5:0, d=6:0, d=7:1` |
| **Ablation 4b (Control): Drop 2 Non-Zero `ST_` Tunnels (`6639, 6661`)** | `rules_nc_drop_8_nonzerohol_st.txt` | `active_588` | `degs` (`5..11`) | `-8` parts (`2` tunnels, $\text{net}\neq 0$) | `1` | **`2`** | `d=5:0, d=6:0, d=7:2` |
| **Target Policy H1: Holonomy-Cancellation Tie-Break on 174 Ledgers** | `rules_policy_h1_holonomy_target.txt` | `active_588` | `degs` (`5..11`) | `108/169` match LP (`11` shifted vs `B1_78`) | `1` | **`71`** | `d=5:0, d=6:0, d=7:71` |
| **NC5: Target Policy H2 (Clean Isolated Anti-Holonomy Tie-Break)** | `rules_nc_policy_h2_antiholonomy.txt` | `active_588` | `degs` (`5..11`) | `103/169` match LP (`8` shifted vs `B1_78`) | `1` | **`80`** | `d=5:0, d=6:0, d=7:80` |

---

## 5. Reproduction Commands

```bash
# Run full analysis, generate all 12 rule sets in rules/, and write holonomy_results.json
python3 /Users/fulkanjou/GraphColour/dissipation/chiral_avenues/holonomy/holonomy_analysis.py

# Direct fast_compress verification of ST_ fan-stripped rules (rc=0, violated=0 across d=5..17)
/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress \
  --pool /Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt \
  --active /Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt \
  --rules /Users/fulkanjou/GraphColour/dissipation/chiral_avenues/holonomy/rules/rules_st_strip_all_fans.txt \
  --mode sep --degs 5,6,7,8,9,10,11,12,13,14,15,16,17 --threads 4
```
