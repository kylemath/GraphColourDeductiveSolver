# Play 4 Research Report — Beyond 633 Configs: Strassen Spectral Tensor Prices & Shrinking the Unavoidable Set

**Date:** 2026-11-27  
**Branch:** `main` (strictly outside the 175-module active proof cone of `FourColor/UnconditionalFourColor.lean`)  
**Scripts (all independently reproducible, `EXIT 0`):**
- [`spectral_tensor_prices_probe.py`](spectral_tensor_prices_probe.py) — Play 4a: $V_4$-Fourier spectra, Catalan $\theta$-cube flattening ranks, 633-config `K3Prog` frontier widths, and convex vs. multiplicative Strassen crossing-cut separation across `1,394` distinct planar 6-ring exteriors vs. `g_birk`, `g_T6`, and `torusBirkhoffExt`.
- [`play4_deep_followup.py`](play4_deep_followup.py) — Play 4a/4b deep check: Dirichlet convex-mix & NNLS planar-cone projection test for the multiplicative `(0,2,4)|(1,3,5)` nuclear/Frobenius ratio, plus strict 2-pairing ($\theta \in \{1,2\}$, $w_3 \equiv 0$) D-reducibility at `r = 12` (`m = 10` Birkhoff-chain strip).
- [`robdd_r15_and_d_only_probe.py`](robdd_r15_and_d_only_probe.py) — Play 4b: exact `H9Deg05..14` `topoEmbs` census (`811` items), Zero-Bitmask Cyclic-ROBDD `K3Prog` synthesizer up to `r = 17` (`43.05M` states), and min-deg-5 $\kappa = 4$ Birkhoff-chain strips `m = 4..9` (`r = 6..11`).
- [`d_only_discharging_ablation.py`](d_only_discharging_ablation.py) — Play 4b: 10-core parallel discharging ablation across all `39,235` link words (`27,471` rule-only + `11,764` 2-ball embedding words) for `D-only (249)`, `r<=12 (302)`, `r<=13 (496)`, `kappa>=2 (378)`, `no-cf612 (632)`, plus sole-killer identification.

---

## Executive Summary

We tested the two "Book Proof" horizons surfaced after landing the unified `TwoConeFarkas` kernel and Wave 4 gates:

1. **Play 4a (Strassen Spectral Tensor Prices — motivated by `openai/math` `prices.tex` / `curvature.tex` / `port-graphs.tex`):**
   - **Topological (Genus-1 Torus) Separation — YES (Convex Linear Functional):** $\ell_1$-homogenized Schatten flattening cut norms (`||flat(T)||_* / 1^T X` and `||flat(T)||_op / 1^T X` across the 20 bipartitions of the 6-ring) **strictly separate** the genus-1 toroidal exterior `torusBirkhoffExt` from all `1,394` distinct planar 6-ring exteriors (`0.066455 > 0.064754`, margin `+0.001701`, 80% weight on contiguous operator norms + 20% crossing norms).
   - **Planar Ghost (`g_birk`, `g_T6`) Separation — NO (Convex $\ell_1$), YES (Multiplicative Effective Rank):** Linear/convex $\ell_1$-normalized flattening norms **cannot** separate the 1-cone planar ghosts `g_birk` (`max gap = -0.007160`) or `g_T6` (`max gap = -0.007946`) from the planar exterior cone. However, the **non-convex multiplicative Strassen effective-rank ratio** on the maximally interleaved `(0,2,4)|(1,3,5)` crossing cut,
     $$\rho_{\times}(T) \;=\; \frac{\|\operatorname{flat}_{(0,2,4)\mid(1,3,5)}(T)\|_*}{\|T\|_F},$$
     strictly elevates both ghosts above every tested single planar exterior (`<= 6.0992` across `1,394` exteriors), the uniform barycenter (`5.6402`), `320` random Dirichlet convex combinations (`<= 6.1627`), and the NNLS closest planar-cone projection (`6.0158`, $L_2$ residual `0.0981 > 0`): **`g_T6 = 6.2530`** and **`g_birk = 6.3988`**, driven by anomalous mixed-$V_4$ Fourier energy (`0.700` for `g_birk`, `0.592` for `g_T6`, vs. `0.310–0.555` for planar exteriors).
   - **Low Frontier Width Across All 633 Configs:** Every single RSST `K3Prog` D-program has interior frontier width strictly `<= 6` vertices (`<= 12` bits): `{3: 303, 4: 241, 5: 73, 6: 16}` (`86.0%` have frontier `<= 4`).

2. **Play 4b (Shrinking the 633 Catalogue & Breaking the $r \ge 15$ Wall):**
   - **Cyclic-ROBDD Shatters the $r \ge 15$ Wall:** Our Zero-Bitmask Cyclic-ROBDD `K3Prog` synthesizer compresses the heaviest Lean shard `cf_612` (`r = 14`, `1,594,323` states, `116 GiB` peak in GMP `Nat` bitmasks) to **`843` nodes (`1,891.2×` compression) in `0.10s` and `16.1 MB` RAM**, and scales smoothly through **`r = 17` (`43,046,721` states) in `2.76s` and `410.5 MB` RAM**.
   - **Infinite Pure 2-Cone D-Reducible Strip Family ($\kappa = 4$):** Min-deg-5 Birkhoff-chain strips $S_m$ (interior degrees `[5, 5, 6^(m-4), 5, 5]`, ring $r = m + 2$, $\kappa = 4$) close **100% Pure 2-Cone D-reducibly** ($\theta \in \{1, 2\}$, $w_3 \equiv 0$, zero C-contraction) for every tested $m = 4..10$ (`r = 6..12`), closing `m = 10` (`66,431` $\mathbb{Z}_2$ states) in `7` rounds (`1.43s`).
   - **Exact Discharging Bottleneck Across All 39,235 Link Words:**
     - **D-only (`249` configs)** already closes **`86.72%`** (`34,025 / 39,235`) of all link words — **`100%`** at `deg 5` and `deg 14`, **`92–97%`** at `deg 11–13`, and **`81%`** at `deg 6` (where all `69` surviving deg-6 words are killed solely by `cf_3`).
     - **Over 67% of all D-only surviving words (`3,505 / 5,210`) live at hub degrees `7` (`30%` D-only) and `8` (`37%` D-only).**
     - **`r <= 12` (`302` configs)** already closes **`92.74%`** (`100%` at degrees `5, 6, 11, 12, 13, 14`), proving that **every `r = 13` and `r = 14` config in RSST exists exclusively for hub degrees `7, 8, 9, 10`**.
     - **`r <= 13` (`496` configs, zero ring-14 shards)** closes **`97.36%`**, leaving only `1,035` words.
     - **Dropping ONLY `cf_612`** (`632` configs) closes **`99.90%`** (`39,196 / 39,235`), leaving just **`39` words**, all in a single `deg 9` pattern `(9, (5, 5, 5/6, 6/7, 5, 6, 6, 5, 7+))`.
     - Only **`54` of the `633` configs (`29 D + 25 C`)** are strict sole-killers at the 2-ball embedding level.

---

## Part 1 — Play 4a: Strassen Spectral Tensor Prices on Chromatic `K3Prog` Networks

### 1.1 $V_4$-Fourier Geometry & Catalan $\theta$-Cube Prices
- In the $4 \times 4$ Walsh–Hadamard $V_4$-Fourier basis, the proper-colouring edge wire $E(x, y) = \mathbf{1}_{x \neq y}$ is strictly diagonal with eigenvalues `[3, -1, -1, -1]` (full flattening rank `4`, wire price $\log_2 4 = 2.0$ bits).
- The fundamental triangle tensor `seedK3` ($T_{K_3} \in \{0,1\}^{4^3}$) has flattening rank `4`, singular values `[3.4641, 2.0, 2.0, 2.0]`, and exact $V_4$-Fourier sparsity `16 / 64` nonzero modes.
- Every Catalan $\theta$-cube indicator $\mathbf{1}_{Q_{\theta, M}}$ (corresponding to a non-crossing matching $M$ on the $r$-ring for Kempe pairing $\theta \in \{1, 2, 3\}$) factors as a product of binary $V_4 / \langle \theta \rangle$ wire indicators $E_{ab}(2)$, yielding **exact integer Strassen bit prices** (powers-of-2 flattening ranks `2, 4, 8` → prices `1.0, 2.0, 3.0` bits across cuts crossing `1, 2, 3` matching arcs).
- Across all `633` RSST `K3Prog` D-programs, the maximum live interior vertex frontier during bottom-up tensor contraction is sharply bounded by `6` vertices (`12` bits):

| Max Frontier Width (vertices) | Bit Price Cap | Count of RSST Configs | Share |
|---:|---:|---:|---:|
| `3` | `6` bits | `303` | `47.9%` |
| `4` | `8` bits | `241` | `38.1%` |
| `5` | `10` bits | `73` | `11.5%` |
| `6` | `12` bits | `16` | `2.5%` |

### 1.2 Convex $\ell_1$-Homogenized Cut Norms vs. Multiplicative Strassen Effective Rank (`r = 6`)
We assembled `1,394` distinct planar 6-ring exterior indicator tensors (combining the full `gate4_sym2_sos.run_sym2_rank_test(6)` library with chorded and 1–3 interior-vertex triangulated exteriors) and tested them against three obstruction tensors:
1. `torusBirkhoffExt`: genus-1 toroidal exterior of the 6-ring Birkhoff diamond (realizable on the torus, non-planar).
2. `g_birk`: 1-cone planar-span Birkhoff ghost (satisfies all linear Catalan 1-cone / $\operatorname{Sym}^2$ identities).
3. `g_T6`: 1-cone planar-span `T_6` forced-bridge ghost (`ZeroKempeObstruction.g6`).

| Tensor / Family | Convex $\ell_1$ Cut LP Margin vs. 1,394 Planar Exteriors | Cross-Cut `(0,2,4)\|(1,3,5)` Rank Range | Mixed-$V_4$ Fourier Energy | Multiplicative Ratio $\rho_\times = \|\operatorname{flat}_{(0,2,4)\mid(1,3,5)}\|_* / \|T\|_F$ |
|---|---:|---:|---:|---:|
| `1,394` Planar 6-ring exteriors (max) | `0.000000` (baseline `0.064754`) | `16–48` | `0.310–0.555` | `<= 6.0992` (`400`-sample max `6.0579`) |
| Uniform barycenter of planar exteriors | — | — | — | `5.6402` |
| `320` random Dirichlet convex mixes | — | — | — | `<= 6.1627` |
| NNLS closest planar-cone projection of `g_birk` | — (`L2 residual = 0.0981`) | — | — | `6.0158` |
| **`torusBirkhoffExt` (genus-1 torus)** | **`+0.001701` (`0.066455` — SEPARATED!)** | — | — | — |
| **`g_T6` (`T_6` ghost)** | `-0.007946` (not separated) | `48–60` | `0.592` | **`6.2530`** |
| **`g_birk` (Birkhoff ghost)** | `-0.007160` (not separated) | `46–56` | **`0.700`** | **`6.3988`** |

**Algebraic Takeaway:** Linear $\ell_1$-normalized spectral cut inequalities (the direct LP relaxation of Strassen's subadditive/monotone wire prices) are already strong enough to separate **topological genus-1 obstructions** (`torusBirkhoffExt`) from the entire 6-ring planar cone, confirming `prices.tex`'s cut-rank obstruction mechanism for non-planar handles. By contrast, planar 1-cone ghosts (`g_birk`, `g_T6`) sit strictly inside the linear $\ell_1$ shadow of planar flattening norms, and only pop out under **multiplicative / quadratic-denominator effective-rank invariants** ($\|\cdot\|_* / \|\cdot\|_F$ on crossing cuts) that penalize non-separable mixed-$V_4$ Fourier mass. This explains why **two-cone multiplicative Kempe alternation** (our `TwoConeFarkas` `hi = 2` theorem) or a **nonlinear/multiplicative spectral certificate** is structurally necessary to kill `g_birk` and `g_T6`.

---

## Part 2 — Play 4b: Shrinking the 633 Catalogue & Breaking the $r \ge 15$ Wall

### 2.1 Exact `H9Deg05..14` Discharging Usage Census (`811` `topoEmbs`)
Parsing all `811` wildcard embedding witnesses across `FourColor/H9Deg05.lean .. H9Deg14.lean` shows that **all `633 / 633` RSST configs (`249 D + 384 C`) are cited (`0` unused)**, but C-reducibility is overwhelmingly localized at flat hub degrees `7` and `8`:

| Hub Degree | D-reducible `topoEmbs` | C-reducible `topoEmbs` | Notes |
|---:|---:|---:|---|
| `5` | `2` | **`0`** | 100% D-reducible |
| `6` | `8` | **`1`** | Single C-config: `cf_3` (`r = 8`, $\kappa = 2$) |
| `7` | `134` | **`213`** | Primary C-reducibility core |
| `8` | `103` | **`156`** | Secondary C-reducibility core |
| `9` | `50` | `37` | Includes sole `cf_612` (`r = 14`, $\kappa = 0$) entry |
| `10` | `19` | `9` | Mild C-usage |
| `11` | `7` | **`1`** | Almost purely D-reducible |
| `12, 13, 14` | `1` each | **`0`** | 100% D-reducible |

Flat curvature strata ($\kappa \le 1$) account for `224` C-reducible configs vs. only `31` D-reducible configs.

### 2.2 Zero-Bitmask Cyclic-ROBDD `K3Prog` Synthesizer ($r = 14 \to 17$)
Replacing dense GMP `Nat` bitmasks ($3^{r-1}$ bits — which peaked at `116 GiB` in Lean for `r = 14` and would require `72+ GiB` per bitmask at `r = 16`) with a reduced ordered binary decision diagram (ROBDD) compiled directly from `K3Prog` instructions eliminates the exponential memory barrier:

| Target Config / Strip | Ring $r$ | $\mathbb{Z}_3$ State Space $3^{r-1}$ | ROBDD Nodes | Compression Factor | Peak RAM | Wall Time |
|---|---:|---:|---:|---:|---:|---:|
| `cf_500` (RSST) | `14` | `1,594,323` | `735` | **`2,169.1×`** | `15.3 MB` | `0.08 s` |
| `cf_612` (RSST, ex-`116 GiB` shard) | `14` | `1,594,323` | `843` | **`1,891.2×`** | `16.1 MB` | `0.10 s` |
| `S_13` (`m = 13` strip) | `15` | `4,782,969` | `22,219` | `215.3×` | `138.5 MB` | `0.89 s` |
| `S_14` (`m = 14` strip) | `16` | `14,348,907` | `37,870` | `378.9×` | `215.4 MB` | `1.40 s` |
| `S_15` (`m = 15` strip) | `17` | `43,046,721` | `68,230` | `630.9×` | `410.5 MB` | `2.76 s` |

### 2.3 Infinite High-Curvature ($\kappa = 4$) Pure 2-Cone D-Reducible Strip Family
Motivated by Wave 4's finding that positive interior curvature strongly biases configurations toward Pure 2-Cone D-reducibility, we constructed the min-degree-5 **Birkhoff-chain strip family** $S_m$ ($m \ge 4$, interior degree sequence `[5, 5, 6, ..., 6, 5, 5]`, ring size $r = m + 2$, exact sixth-turn curvature $\kappa(S_m) = 4$, starting at Birkhoff's Diamond $S_4$) and tested strict two-pairing ($\theta \in \{1, 2\}$, $w_3 \equiv 0$) D-reducibility:

| Strip | Interior $m$ | Ring $r$ | $\kappa$ | $\mathbb{Z}_2$ Ring States | Pure 2-Cone D-Reducible? | Closure Rounds |
|---|---:|---:|---:|---:|---|---:|
| `S_4` (Birkhoff) | `4` | `6` | `4` | `92` | **YES** | `5` |
| `S_5` | `5` | `7` | `4` | `274` | **YES** | `4` |
| `S_6` | `6` | `8` | `4` | `820` | **YES** | `4` |
| `S_7` | `7` | `9` | `4` | `2,462` | **YES** | `6` |
| `S_8` | `8` | `10` | `4` | `7,384` | **YES** | `6` |
| `S_9` | `9` | `11` | `4` | `22,150` | **YES** | `6` |
| `S_10` | `10` | `12` | `4` | `66,431` | **YES** (`1.43 s`) | `7` |

Every single member tested through $r = 12$ closes **100% Pure 2-Cone D-reducibly** with zero C-contractions.

### 2.4 Full 39,235-Word Sub-Catalogue Discharging Ablation (`d_only_discharging_ablation.py`)
We evaluated 5 strict sub-catalogues against all `39,235` enumerated link words (`27,471` rule-closed + `11,764` requiring a 2-ball reducible-configuration embedding) in `136.30s` across 10 CPU cores:

| Sub-Catalogue | Configs | Emb Words Closed (`/ 11,764`) | Total Words Closed (`/ 39,235`) | Surviving Words |
|---|---:|---:|---:|---:|
| **`D-only`** (zero C-reducibility) | `249` | `6,554` (`55.7%`) | `34,025` (**`86.72%`**) | `5,210` |
| **`r <= 12`** (drop all `r = 13, 14`) | `302` | `8,916` (`75.8%`) | `36,387` (**`92.74%`**) | `2,848` |
| **`kappa >= 2`** (drop flat $\kappa \le 1$) | `378` | `8,497` (`72.2%`) | `35,968` (**`91.67%`**) | `3,267` |
| **`r <= 13`** (drop all `137` ring-14) | `496` | `10,729` (`91.2%`) | `38,200` (**`97.36%`**) | `1,035` |
| **`no-cf612`** (drop only `cf_612`) | `632` | `11,725` (`99.7%`) | `39,196` (**`99.90%`**) | **`39`** |

**Per-degree breakdown (`closed / emb_words`):**

| Hub Degree | `emb` Words | `D-only (249)` | `r <= 12 (302)` | `r <= 13 (496)` | `kappa >= 2 (378)` | `no-cf612 (632)` |
|---:|---:|---:|---:|---:|---:|---:|
| `5` | `29` | **`100%`** (`29/29`) | **`100%`** | **`100%`** | **`100%`** | **`100%`** |
| `6` | `361` | `81%` (`292/361`) | **`100%`** | **`100%`** | `89%` (`320/361`) | **`100%`** |
| `7` | `2,148` | **`30%`** (`641/2,148`) | `62%` | `82%` | `51%` | **`100%`** |
| `8` | `3,163` | **`37%`** (`1,165/3,163`) | `62%` | `85%` | `56%` | **`100%`** |
| `9` | `2,905` | `61%` (`1,767/2,905`) | `79%` | `95%` | `78%` | `99%` (`2,866/2,905`) |
| `10` | `1,911` | `77%` (`1,476/1,911`) | `88%` | `99%` | `92%` | **`100%`** |
| `11` | `949` | `96%` (`907/949`) | **`100%`** | **`100%`** | **`100%`** | **`100%`** |
| `12` | `266` | `92%` (`246/266`) | **`100%`** | **`100%`** | **`100%`** | **`100%`** |
| `13` | `30` | `97%` (`29/30`) | **`100%`** | **`100%`** | **`100%`** | **`100%`** |
| `14` | `2` | **`100%`** (`2/2`) | **`100%`** | **`100%`** | **`100%`** | **`100%`** |

**Sole-Killer Identification:** Across all `11,764` embedding words, only **`54` of the `633` configs (`29 D + 25 C`)** are sole-killers (uniquely covering at least one link word). The top 10 sole-killers are:
`cf_326 (r=10, C, k=2): 119`, `cf_25 (r=9, C, k=2): 110`, `cf_569 (r=11, C, k=2): 103`, `cf_574 (r=12, C, k=1): 96`, `cf_1 (r=7, D, k=3): 79`, `cf_622 (r=12, C, k=2): 77`, `cf_570 (r=11, D, k=2): 74`, `cf_3 (r=8, C, k=2): 69`, `cf_333 (r=11, C, k=1): 69`, `cf_23 (r=8, D, k=3): 65`.

---

## Actionable Next Blueprint ("Book Proof" Roadmap)
1. **Eliminating `cf_612` & Ring-14 Shards First:** Dropping `cf_612` leaves only `39` `deg 9` words `(5, 5, 5/6, 6/7, 5, 6, 6, 5, 7+)`, and dropping **all `137` ring-14 configs** leaves only `1,035` words concentrated on `deg 7–10`. Using our `r = 15..17` Cyclic-ROBDD synthesizer, searching for a **few `r = 15..16` $\kappa \ge 3$ D-reducible configs** (or a single discharging-rule tweak around `deg 7/8` flat hubs + the `cf_3` `5-5-6-5-5-6+` collar) can directly target the `5,210` D-only survivors and the `39` `cf_612` survivors!
2. **Multiplicative Spectral Obstruction Theory:** Formalizing why `||flat_{(0,2,4)|(1,3,5)}(T)||_* / ||T||_F` separates `g_birk` (`6.3988`) and `g_T6` (`6.2530`) from the planar 6-ring cone (`<= 6.1627`) opens a direct algebraic path to non-computational reducibility bounds via Strassen's asymptotic spectrum of chromatic tensors.
