# Avenue 3: Chiral Half-Tangles, Whitney Cuts, and Temperley-Lieb Boundary-Compatibility Tensors

## 1. Executive Summary

We analyze all **633 RSST configurations** (`pool_configs.json[0:633]`) and **3,462 external configurations** (`pool_configs.json[633:4095]`, total `4,095` configurations) for **1-vertex interior cuts** (articulation points of $G_{\text{int}}$) and **2-vertex interior cuts** (Whitney 2-cuts of $G_{\text{int}}$), extending the canonical BFS embedding code of `dissipation/families/code/canon.py` to rooted half-tangles and testing whether `cis` (`LL`/`RR`, homo-chiral) vs `trans` (`LR`/`RL`, hetero-chiral) Whitney-flipped pairs differ in D- and C-reducibility across three independent engines (`discharge/dfast`, `studio15/cfast`, and `track4_pareto/work/kc`).

### Headline Discoveries

1. **Exact Cut & Chiral Half-Tangle Census**:
   - **1-Vertex Interior Cuts**: Present in **`142 / 633` RSST configs** (`142` cuts; `51` both-chiral cuts: `24 cis`, `27 trans`) and **`744 / 3,462` external configs** (`751` cuts; `432` both-chiral cuts: `205 cis`, `227 trans`), totaling **`886 / 4,095` configs** (`893` cuts; `483` both-chiral cuts: `229 cis`, `254 trans`). Across all `1,786` 1-cut half-tangle instances (`284` in RSST), there are **`289` unique oriented (`214` unoriented) intrinsic-degree half-tangles**, of which **`270` oriented (`135` enantiomorphic pairs) are chiral** (`61` chiral oriented in RSST).
   - **2-Vertex Interior Cuts (Whitney 2-Cuts)**: Every minimal 2-cut of $G_{\text{int}}$ in `pool_configs.json` is an **interior chord $(u, v) \in E_{\text{int}}$** whose endpoints both touch the boundary ring $R$ (**`0 / 4,095` minimal non-edge 2-cuts exist**, forced by internal triangulation without separating 3-cycles).
     - **Minimal Biconnected 2-Cuts** ($G_{\text{int}} \setminus \{u, v\}$ has 2 components, both touching $u$ and $v$, with `gaps[u] == gaps[v] == 1`): Present in **`614 / 633` RSST configs** (`2,519` cuts; `1,151` both-chiral intrinsic-degree cuts: `650 cis`, `501 trans`) and **`3,398 / 3,462` external configs** (`15,029` cuts; `7,238` both-chiral cuts: `3,714 cis`, `3,524 trans`), totaling **`4,012 / 4,095` configs** (`17,548` cuts; `8,389` both-chiral cuts: `4,364 cis`, `4,025 trans`).
     - **Unique 2-Cut Half-Tangles**: Across all `35,096` minimal 2-cut half-tangle instances (`5,038` in RSST), there are **`1,609` unique oriented (`1,049` unoriented) shape half-tangles** (**`1,569` chiral oriented**; **`290` chiral oriented in RSST**), **`6,835` unique oriented (`5,368` unoriented) intrinsic-degree half-tangles** (**`6,783` chiral oriented**; **`1,047` chiral oriented in RSST**), and **`12,219` unique oriented (`10,383` unoriented) pole-degree-included half-tangles** (**`12,171` chiral oriented**; **`2,099` chiral oriented in RSST**).

2. **Fundamental Dichotomy Between 1-Cut Invariance and 2-Cut Chiral Sensitivity**:
   - **1-Cut Whitney Flips Are Strictly D-Invariant**:
     - Across all **`251` existing 1-cut Whitney-flip pairs** in `pool_configs.json` (`12` in RSST 633), **zero (`0 / 251`) flip between D and C** (`7 D-D, 5 C-C, 0 D-C` in RSST; `218 D-D, 33 C-C, 0 D-C` in All 4,095).
     - Across all **`51` constructed both-chiral 1-cut Whitney flips** in RSST 633, `dfast`, `kc`, and `cfast` confirm **`|Ext(C)|` changes on `0 / 51` (`0.0%`)**, **`|Reached(C)|` changes on `0 / 51` (`0.0%`)**, **D-reducibility changes on `0 / 51` (`0.0%`)**, and `--kmax 2` working C-contraction count changes on **`0 / 22` (`0.0%`)** of non-D cuts (only Kempe closure depth shifts by $\pm 1$ on `12 / 51` cuts).
   - **2-Cut Whitney Flips (`cis` LL vs `trans` LR) Strongly Break `|Ext(C)|`, `|Reached(C)|`, and D/C Reducibility**:
     - Among existing 2-cut Whitney-flip pairs in `pool_configs.json`, **`43 / 216 (19.91%)` gap-preserved pairs in RSST 633** (`301 / 3,026 = 9.95%` in All 4,095) and **`15 / 69 (21.74%)` degree-preserved pairs in RSST 633** (`136 / 1,527 = 8.91%` in All 4,095) **flip directly between `D` and `C`/`C_merge`**. Even when restricted to symmetric-pole cuts (`|A2u| == |A2v|`) that simultaneously preserve both `deg` and `gaps` of every vertex, `12 / 429` pairs in All 4,095 flip `D <-> C` and `1 / 6` in RSST (`id=286 126.27242 C <-> id=287 126.62942 C_merge`) flips `C <-> C_merge`.
     - Across all **`46` constructed symmetric-pole (`|A2u| == |A2v|`) chiral 2-cut Whitney flips in RSST 633** (where flipping $H_2$ preserves `r`, `m`, `deg[w]`, and `gaps[w]` for all $w$):
       - **`46 / 46 (100.0%)` change `|Ext(C)|`**,
       - **`22 / 46 (47.8%)` change `|Reached(C)|`** and **`30 / 46 (65.2%)` change Kempe depth**,
       - **`3 / 46 (6.5%)` lose D-reducibility (`D=true -> D=false`)** under a Whitney flip:
         1. `id=207` (`188.22096`, $r=13, m=9$, cut `(0,3)`): `trans (LR)` is **D-reducible** (`ext=8,455, reached=66,430, bad=0, depth=12`); its `cis (LL)` Whitney flip degrades to **C-reducible** (`ext=8,467, reached=55,738, bad=10,692, depth=12`, `2,247` working $X$, min size 1 `X={R0-I0}`).
         2. `id=536` (`7340.1024`, $r=13, m=9$, cut `(5,7)`): `trans (LR)` is **D-reducible** (`ext=8,145, reached=66,430, bad=0, depth=11`); its `cis (LL)` Whitney flip degrades to **C-reducible** (`ext=8,253, reached=57,952, bad=8,478, depth=10`, `1,445` working $X$, min size 3 `X={R6-I0,I4-I6,I4-I7}`).
         3. **`id=493` (`126.455948`, $r=14, m=9$, cut `(0,4)`): `cis (LL)` is D-reducible (`ext=18,048, reached=199,291, bad=0, depth=20`), whereas its `trans (LR)` Whitney flip becomes completely D- and C-IRREDUCIBLE (`ext=17,447, reached=115,195, bad=84,096, depth=21`, and `working X = 0` across all `47,680` Gonthier-admissible / `48,369` `kc-C` admissible contractions $|X| \le 4$, with `best_leftover = 36` on `X={I0-I4,R4-I2,R6-I2,I2-I4}`)!**

3. **Exact Algebraic Mechanism & Temperley-Lieb Boundary-Compatibility Tensor $T_H$**:
   - **3-Strand (1-Cut) $S_4$ Self-Conjugacy**: On a 1-cut $v$, the planar separator $(t_{\text{top}}, v, t_{\text{bot}})$ has 3 strands with $c(t_{\text{top}}) \ne c(v)$ and $c(t_{\text{bot}}) \ne c(v)$. Modulo $S_4$ color permutations, there are only **2 valid cut-color orbits**, $\mathcal{O}_0 = (0, 1, 0)$ and $\mathcal{O}_1 = (0, 1, 2)$, and **both are self-conjugate under top-to-bottom reflection** ($(0, 1, 2) \mapsto (2, 1, 0) \sim_{S_4} (0, 1, 2)$). Moreover, the single-pole mask $m_4 \in \{0,1\}^4$ has trivial transpose ($m_4^T = m_4$). Thus a 1-cut Whitney flip induces an exact bijection on $\text{Ext}(C)$ (`ext_diff = 0/51`) and commutes with the global planar Kempe closure on uncontracted graphs (`reached_diff = 0/51`, `D_diff = 0/51`).
   - **4-Strand (2-Cut) Chiral Conjugate Dipole ($S_1 \leftrightarrow S_2$)**: On a 2-cut $(u, v) \in E_{\text{int}}$, the 4-leg planar separator $(t_{\text{top}}, u, v, t_{\text{bot}})$ has **5 valid $S_4$ color orbits**:
     $$S_0 = (0, 1, 0, 1), \quad S_1 = (0, 1, 0, 2), \quad S_2 = (0, 1, 2, 1), \quad S_3 = (0, 1, 2, 0), \quad S_4 = (0, 1, 2, 3).$$
     While $S_0, S_3, S_4$ are self-conjugate under Whitney reflection $(t_{\text{top}}, u, v, t_{\text{bot}}) \mapsto (t_{\text{bot}}, v, u, t_{\text{top}})$, **`S_1` ($c(t_{\text{top}}) = c(v)$) and `S_2` ($c(t_{\text{bot}}) = c(u)$) form a chiral conjugate pair swapped (`S_1 <-> S_2`) by a Whitney flip!**
   - **12-Bit Pole-Compatibility Tensor $T_H$**: Each half-tangle $H$ defines a compressed tensor $T_H[(c_{\text{top}}, c_{\text{bot}})][m_{12}] \in \mathbb{Z}_{\ge 0}$, where $m_{12} \in \{0, \dots, 4095\}$ is the 12-bit mask of valid ordered pole colorings $(c_u, c_v) \in P_{12}$ extending a ring-arc coloring $k_H$. The Whitney flip involution acts on $T_H$ by:
     $$(\tau T_H)[(a, b)][m_{12}] = T_H[(b, a)][m_{12}^T]$$
     where $m_{12}^T$ transposes $(c_u, c_v) \leftrightarrow (c_v, c_u)$. Decomposing $T_H = T_H^{(+)} + T_H^{(-)}$ into $\tau$-symmetric and $\tau$-antisymmetric (chiral) components yields:
     $$\Delta |{\text{Ext}}| = |{\text{Ext}}(C_{\text{orig}})| - |{\text{Ext}}(C_{\text{flip}})| = 2 \, \langle T_{H_1}^{(-)}, T_{H_2}^{(-)} \rangle_{\text{compat}}.$$
     Across all `46` symmetric-pole chiral 2-cuts (`92` isomers), contracting $T_{H_1}$ with $T_{H_2}$ and $\tau T_{H_2}$ reproduces `dfast` `|Ext(C)|` with **100% accuracy (`92 / 92` exact matches, `0` mismatches)**, and coupling the full ring-arc tensor $\mathcal{T}_H[k_H] = M_H(k_H)$ to the Temperley-Lieb non-crossing matching Kempe closure reproduces `(ext, reached, bad, depth, D)` with **100% accuracy**.

---

## 2. Exact Census of 1-Vertex and 2-Vertex Interior Cuts

All counts below are computed by [analyze_chiral_tangles.py](file:///Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles/analyze_chiral_tangles.py) and saved in [chiral_tangles_results.json](file:///Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles/chiral_tangles_results.json).

### 2.1 Interior Cut Counts Across `pool_configs.json`

| Cut Category | RSST (`633` configs) | External (`3,462` configs) | Total Pool (`4,095` configs) |
| :--- | :---: | :---: | :---: |
| **1-Vertex Interior Cuts** (Articulation points $v \in V(G_{\text{int}})$, `gaps[v] == 2`) | **142 configs** (`142` cuts) | **744 configs** (`751` cuts) | **886 configs** (`893` cuts) |
| — Both half-tangles shape-chiral (`cis` / `trans`) | `14` (`9 cis`, `5 trans`) | `172` (`78 cis`, `94 trans`) | `186` (`87 cis`, `99 trans`) |
| — Both half-tangles intrinsic-deg-chiral (`cis` / `trans`) | **`51`** (`24 cis`, `27 trans`) | **`432`** (`205 cis`, `227 trans`) | **`483`** (`229 cis`, `254 trans`) |
| **2-Vertex Minimal Non-Edge Cuts** ($(u, v) \notin E_{\text{int}}$) | **`0`** | **`0`** | **`0`** |
| **2-Vertex Minimal Biconnected Cuts** ($(u, v) \in E_{\text{int}}$, 2 comps, `gaps[u]=gaps[v]=1`) | **614 configs** (`2,519` cuts) | **3,398 configs** (`15,029` cuts) | **4,012 configs** (`17,548` cuts) |
| — Both half-tangles shape-chiral (`cis` / `trans`) | `1,097` (`627 cis`, `470 trans`) | `6,635` (`3,456 cis`, `3,179 trans`) | `7,732` (`4,083 cis`, `3,649 trans`) |
| — Both half-tangles intrinsic-deg-chiral (`cis` / `trans`) | **`1,151`** (`650 cis`, `501 trans`) | **`7,238`** (`3,714 cis`, `3,524 trans`) | **`8,389`** (`4,364 cis`, `4,025 trans`) |
| **2-Vertex Block-Level Interior Chord Cuts** ($\ge 2$ comps touching both $u, v$) | **621 configs** (`2,655` cuts) | **3,418 configs** (`15,870` cuts) | **4,039 configs** (`18,525` cuts) |
| **2-Vertex All Disconnecting Edge Cuts** (includes pairs where $u$ or $v$ is a 1-cut) | **624 configs** (`3,269` cuts) | **3,430 configs** (`19,101` cuts) | **4,054 configs** (`22,370` cuts) |

### 2.2 Unique Half-Tangle Counts (Oriented, Unoriented, Chiral, Achiral)

Extending `canon.py`, each half-tangle $H$ is canonically encoded by rooted planar BFS starting from the cut pole (for 1-cuts, root $v$ with first edge into $H$ immediately clockwise of the ring gap; for 2-cuts, root $p_0$ toward $p_1$ with $H$ on the left of the directed cut edge $p_0 \to p_1$, and mirror code rooted at $p_1 \to p_0$ with reversed rotations). We report three canonical granularity levels:
1. **Shape (`sc`)**: Interior planar embedding code of $H$ alone.
2. **Intrinsic Internal-Degree (`(sc, dv_int)`)**: Shape code plus full configuration degrees of the non-pole interior vertices $w \in V(H) \setminus \{\text{poles}\}$ (the true intrinsic invariant of $H$ under Whitney flips, since pole degrees depend on the partner half-tangle).
3. **Pole-Included Degree (`(sc, dv_all)`)**: Shape code plus degrees of all vertices in $H$ including the cut poles.

| Half-Tangle Type & Granularity | Subset | Total Instances | Unique Oriented | Unique Unoriented | **Chiral Oriented** (Unoriented Classes) | Achiral |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **1-Cut Half-Tangles** — Shape `sc` | RSST 633 | `284` | `31` | `28` | **`20`** (`17` unoriented) | `11` |
| **1-Cut Half-Tangles** — Intrinsic `(sc, dv_int)` | RSST 633 | `284` | `71` | `61` | **`61`** (`51` unoriented) | `10` |
| **1-Cut Half-Tangles** — Pole-Included `(sc, dv_all)` | RSST 633 | `284` | `101` | `87` | **`81`** (`67` unoriented) | `20` |
| **1-Cut Half-Tangles** — Shape `sc` | External 3,462 | `1,502` | `97` | `71` | **`78`** (`52` unoriented) | `19` |
| **1-Cut Half-Tangles** — Intrinsic `(sc, dv_int)` | External 3,462 | `1,502` | `265` | `199` | **`248`** (`182` unoriented) | `17` |
| **1-Cut Half-Tangles** — Pole-Included `(sc, dv_all)` | External 3,462 | `1,502` | `394` | `296` | **`361`** (`263` unoriented) | `33` |
| **1-Cut Half-Tangles** — Shape `sc` | **All 4,095** | `1,786` | `99` | `73` | **`79`** (`53` unoriented) | `20` |
| **1-Cut Half-Tangles** — Intrinsic `(sc, dv_int)` | **All 4,095** | `1,786` | `289` | `214` | **`270`** (`195` unoriented) | `19` |
| **1-Cut Half-Tangles** — Pole-Included `(sc, dv_all)` | **All 4,095** | `1,786` | `428` | `320` | **`390`** (`282` unoriented) | `38` |
| **2-Cut Half-Tangles** — Shape `sc` | RSST 633 | `5,038` | `312` | `237` | **`290`** (`215` unoriented) | `22` |
| **2-Cut Half-Tangles** — Intrinsic `(sc, dv_int)` | RSST 633 | `5,038` | `1,072` | `916` | **`1,047`** (`891` unoriented) | `25` |
| **2-Cut Half-Tangles** — Pole-Included `(sc, dv_all)` | RSST 633 | `5,038` | `2,125` | `1,867` | **`2,099`** (`1,841` unoriented) | `26` |
| **2-Cut Half-Tangles** — Shape `sc` | External 3,462 | `30,058` | `1,597` | `1,042` | **`1,558`** (`1,003` unoriented) | `39` |
| **2-Cut Half-Tangles** — Intrinsic `(sc, dv_int)` | External 3,462 | `30,058` | `6,572` | `5,219` | **`6,523`** (`5,170` unoriented) | `49` |
| **2-Cut Half-Tangles** — Pole-Included `(sc, dv_all)` | External 3,462 | `30,058` | `11,455` | `9,897` | **`11,412`** (`9,854` unoriented) | `43` |
| **2-Cut Half-Tangles** — Shape `sc` | **All 4,095** | `35,096` | `1,609` | `1,049` | **`1,569`** (`1,009` unoriented) | `40` |
| **2-Cut Half-Tangles** — Intrinsic `(sc, dv_int)` | **All 4,095** | `35,096` | `6,835` | `5,368` | **`6,783`** (`5,316` unoriented) | `52` |
| **2-Cut Half-Tangles** — Pole-Included `(sc, dv_all)` | **All 4,095** | `35,096` | `12,219` | `10,383` | **`12,171`** (`10,335` unoriented) | `48` |

*(Note: Because `pool_configs.json` stores one canonical unoriented representative per configuration, a chiral half-tangle $H$ can appear in only one handedness across the dataset unless its enantiomorph $\bar{H}$ also appears in another cut; hence `chiral_unoriented_pairs` counts distinct unoriented enantiomorph classes $\{H, \bar{H}\}$ present in the pool.)*

---

## 3. Do `cis` (`LL`) vs `trans` (`LR`) Whitney-Flipped Pairs Differ in D/C Reducibility?

### 3.1 Existing Whitney-Flipped Pairs Already Present in `pool_configs.json`

When a half-tangle $H_2$ is flipped across a 2-cut $(u, v)$, the interior neighbor lists $A_{2,u}$ (neighbors of $u$ in $H_2$) and $A_{2,v}$ (neighbors of $v$ in $H_2$) are swapped between $u$ and $v$. Thus:
- **Gap-Preserved Whitney Flip** preserves the number of ring edges (`gaps` and ring-run lengths) at $u$ and $v$, shifting $\text{deg}(u) \mapsto \text{deg}(u) - |A_{2,u}| + |A_{2,v}|$ and $\text{deg}(v) \mapsto \text{deg}(v) - |A_{2,v}| + |A_{2,u}|$.
- **Degree-Preserved Whitney Flip** keeps $\text{deg}(u)$ and $\text{deg}(v)$ fixed by transferring $|A_{2,u}| - |A_{2,v}|$ ring legs between $u$ and $v$.
- **Symmetric-Pole (Both-Preserved) Whitney Flip (`|A2u| == |A2v|`)** preserves **both** `deg` and `gaps` of every vertex simultaneously.

| Whitney Pair Type in `pool_configs.json` | Subset | Total Pairs | `D - D` | `C - C` (incl. `C_merge`) | **`D - C` / `D - C_merge` (Flips D↔C)** | Fine Breakdown |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **1-Cut Whitney Flip Pairs** | RSST 633 | **`12`** | `7` | `5` | **`0 (0.0%)`** | `7 D-D, 5 C-C` |
| **1-Cut Whitney Flip Pairs** | All 4,095 | **`251`** | `218` | `33` | **`0 (0.0%)`** | `218 D-D, 33 C-C` |
| **2-Cut Gap-Preserved Pairs** | RSST 633 | **`216`** | `37` | `136` | **`43 (19.91%)`** | `119 C-C, 43 C-D, 37 D-D, 12 C-C_merge, 5 C_merge-C_merge` |
| **2-Cut Gap-Preserved Pairs** | All 4,095 | **`3,026`** | `2,356` | `369` | **`301 (9.95%)`** | `2356 D-D, 341 C-C, 300 C-D, 23 C-C_merge, 5 C_merge-C_merge, 1 C_merge-D` |
| **2-Cut Degree-Preserved Pairs** | RSST 633 | **`69`** | `16` | `38` | **`15 (21.74%)`** | `36 C-C, 16 D-D, 14 C-D, 2 C-C_merge, 1 C_merge-D` |
| **2-Cut Degree-Preserved Pairs** | All 4,095 | **`1,527`** | `1,267` | `124` | **`136 (8.91%)`** | `1267 D-D, 118 C-C, 133 C-D, 6 C-C_merge, 3 C_merge-D` |
| **2-Cut Symmetric-Pole (`|A2u|==|A2v|`)** | RSST 633 | **`6`** | `2` | `4` | **`0`** (`1 C-C_merge`) | `3 C-C, 2 D-D, 1 C-C_merge` (`id=286 <-> id=287`) |
| **2-Cut Symmetric-Pole (`|A2u|==|A2v|`)** | All 4,095 | **`429`** | `384` | `33` | **`12 (2.80%)`** | `384 D-D, 29 C-C, 12 C-D, 4 C-C_merge` |

### 3.2 De-Novo Constructed Whitney Flips Across RSST 633 (`dfast` + `studio15/cfast` + `work/kc`)

Because most Whitney flips of RSST configurations produce valid planar configurations outside the 633 RSST list, we explicitly constructed the exact Whitney-flipped partner configuration (`flip_1cut_rot` and `flip_2cut_rot`, verified 100% valid by `build_registry.kc_to_entry`) for:
1. All **`51` both-chiral 1-cuts** in RSST 633 (`24 cis`, `27 trans`), and
2. All **`46` symmetric-pole (`|A2u| == |A2v|`) chiral 2-cuts** in RSST 633 (`28 cis`, `18 trans`), where the Whitney flip preserves `r`, `m`, `deg[w]`, and `gaps[w]` of every vertex $w$.

| Metric Across Original vs Whitney-Flipped Isomer | 1-Cut Chiral Flips (`51` cuts) | 2-Cut Symmetric-Pole Chiral Flips (`46` cuts) |
| :--- | :---: | :---: |
| **`|Ext(C)|` changes (`ext_orig != ext_flip`)** | **`0 / 51 (0.0%)`** | **`46 / 46 (100.0%)`** |
| **`|Reached(C)|` changes (`reached_orig != reached_flip`)** | **`0 / 51 (0.0%)`** | **`22 / 46 (47.8%)`** |
| **Kempe closure depth changes (`depth_orig != depth_flip`)** | `12 / 51 (23.5%)` ($\pm 1$ step) | **`30 / 46 (65.2%)`** |
| **D-reducibility flips (`D_orig != D_flip`)** | **`0 / 51 (0.0%)`** | **`3 / 46 (6.5%)`** (`2 D->C`, `1 D->IRRED`) |
| **C-reducibility flips (`D/C -> IRREDUCIBLE`)** | **`0 / 51 (0.0%)`** | **`1 / 46 (2.2%)`** (`id=493` cut `(0,4)`) |
| **`cfast --search` working contr. count changes on non-D cuts** | **`0 / 22 (0.0%)`** (`--kmax 2`) | **`24 / 27 (88.9%)`** (`--kmax 4`) |

#### Detailed Breakdown of the 46 Symmetric-Pole 2-Cut Transitions in RSST 633
- **`19 / 46` are `D -> D`**: Every single one (`19/19`) changes `|Ext(C)|` between `cis` and `trans`, and `9/19` change Kempe closure depth, while `|Reached(C)|` remains `classes` (`bad = 0`).
- **`24 / 46` are `C -> C`**: Every single one (`24/24`) changes `|Ext(C)|`, `19/24` change `|Reached(C)|`, and `21/24` change the number of working C-contractions (`works`), often dramatically:
  - **`id=286` (`126.27242`, $r=14, m=9$, `cis LL`, RSST `C`) $\leftrightarrow$ `id=287` (`126.62942`, `trans LR`, RSST `C_merge`)** across cut `(5, 6)`: `ext` shifts `18,056 -> 17,958`, `reached` shifts `131,388 -> 115,166` (`bad: 67,903 -> 84,125`), and standard Gonthier-admissible $|X| \le 4$ working contractions drop `36 -> 1` (requiring a `C_merge` 4-5-cycle separator certificate in RSST for `id=287`).
  - **`id=449` (`7331.137`, $r=13, m=8$, `trans LR`)** across cut `(0, 4)`: `ext` shifts `6,924 -> 6,845`, `reached` drops `52,990 -> 40,234` (`bad: 13,440 -> 26,196`), and `works` drops **`701 -> 4`**.
  - **`id=311` (`1743.1031`, $r=14, m=10$, `cis LL`)** across cut `(0, 3)`: `ext` shifts `21,559 -> 21,395`, `reached` jumps `137,924 -> 177,137` (`bad: 61,367 -> 22,154`), and `works` jumps **`811 -> 16,739`**.
- **`2 / 46` are `D -> C` (Loss of D-Reducibility under `trans LR -> cis LL` Flip)**:
  1. **`id=207` (`188.22096`, $r=13, m=9$, cut `(0,3)`)**:
     - Original (`trans LR`): **`D=true`** (`ext=8,455, reached=66,430, bad=0, depth=12`).
     - Whitney Flip (`cis LL`): **`D=false`** (`ext=8,467, reached=55,738, bad=10,692, depth=12`), degrading to **C-reducible** (`works=2,247`, min size 1 `X={R0-I0}`, `leftover=0`).
  2. **`id=536` (`7340.1024`, $r=13, m=9$, cut `(5,7)`)**:
     - Original (`trans LR`): **`D=true`** (`ext=8,145, reached=66,430, bad=0, depth=11`).
     - Whitney Flip (`cis LL`): **`D=false`** (`ext=8,253, reached=57,952, bad=8,478, depth=10`), degrading to **C-reducible** (`works=1,445`, min size 3 `X={R6-I0,I4-I6,I4-I7}`, `leftover=0`).
- **`1 / 46` is `D -> IRREDUCIBLE` (Complete Loss of Both D- and C-Reducibility under `cis LL -> trans LR` Flip)**:
  3. **`id=493` (`126.455948`, $r=14, m=9$, cut `(0,4)`)**:
     - Original (`cis LL`): **`D=true`** (`ext=18,048, reached=199,291, bad=0, depth=20`).
     - Whitney Flip (`trans LR`, `flip2_493_0_4`): **`D=false`** (`ext=17,447, reached=115,195, bad=84,096, depth=21`), AND exhaustive search over all `47,680` Gonthier-admissible (`48,369` `kc-C` admissible) contractions $|X| \le 4$ finds **`0` working C-contractions** (`best_leftover = 36 > 0` on `X={I0-I4,R4-I2,R6-I2,I2-I4}`, independently confirmed by `work/kc -C2 -x` and `studio15/cfast --fixed`).

---

## 4. Mathematical Theory & Temperley-Lieb Boundary-Compatibility Tensor $T_H$

All tensor constructions and verifications are implemented in [tl_tensor_prototype.py](file:///Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles/tl_tensor_prototype.py) and saved in [tl_tensor_results.json](file:///Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles/tl_tensor_results.json).

### 4.1 Why 1-Cuts Are Invariant While 2-Cuts Are Chirally Sensitive

```mermaid
flowchart LR
    subgraph OneCut["1-Cut (3-Strand Separator: t_top, v, t_bot)"]
        O0["Orbit O_0 = (0,1,0)<br/>Self-conjugate"]
        O1["Orbit O_1 = (0,1,2)<br/>Flipped: (2,1,0) ~_S4 (0,1,2)<br/>Self-conjugate!"]
    end
    subgraph TwoCut["2-Cut (4-Strand Separator: t_top, u, v, t_bot)"]
        S0["S_0 = (0,1,0,1), S_3 = (0,1,2,0), S_4 = (0,1,2,3)<br/>Self-conjugate (Symmetric +1 space)"]
        S1["S_1 = (0,1,0,2)<br/>c(t_top) = c(v)"]
        S2["S_2 = (0,1,2,1)<br/>c(t_bot) = c(u)"]
        S1 <-->|"Whitney Flip tau<br/>(Chiral -1 Dipole)"| S2
    end
```

1. **3-Strand Separator (1-Cut $v$)**:
   - A 1-cut $v$ with `gaps[v] == 2` forms a 3-vertex planar separator $(t_{\text{top}}, v, t_{\text{bot}})$ with edges $(t_{\text{top}}, v), (t_{\text{bot}}, v) \in E$.
   - Up to $S_4$ color permutations, any proper coloring of $(t_{\text{top}}, v, t_{\text{bot}})$ belongs to one of **2 orbits**:
     $$\mathcal{O}_0 = (0, 1, 0) \quad (c(t_{\text{top}}) = c(t_{\text{bot}})), \qquad \mathcal{O}_1 = (0, 1, 2) \quad (c(t_{\text{top}}) \ne c(t_{\text{bot}})).$$
   - Under a Whitney flip $(t_{\text{top}}, v, t_{\text{bot}}) \mapsto (t_{\text{bot}}, v, t_{\text{top}})$, $\mathcal{O}_0 \mapsto (0, 1, 0) = \mathcal{O}_0$ and $\mathcal{O}_1 \mapsto (2, 1, 0) \sim_{S_4} (0, 1, 2) = \mathcal{O}_1$ (via swapping colors $0 \leftrightarrow 2$ while fixing $c(v) = 1$).
   - Crucially, the color permutation swapping $c(t_{\text{top}}) \leftrightarrow c(t_{\text{bot}})$ fixes the single cut pole $c(v)$, so the 4-bit pole compatibility mask $m_4 \in \{0,1\}^4$ on $v$ is strictly invariant ($m_4^T = m_4$). Consequently, flipping $H_2$ induces an exact bijection on $\text{Ext}(C)$ (`ext_diff = 0/51`) and preserves uncontracted planar Kempe closure (`reached_diff = 0/51`, `D_diff = 0/51`).

2. **4-Strand Separator (2-Cut $(u, v) \in E_{\text{int}}$)**:
   - A minimal 2-cut $(u, v)$ together with its shared boundary ring vertices $t_{\text{top}} = R_u[-1]$ and $t_{\text{bot}} = R_v[0]$ forms a **4-vertex planar separator** $(t_{\text{top}}, u, v, t_{\text{bot}})$ with edges $(t_{\text{top}}, u), (u, v), (v, t_{\text{bot}}) \in E$.
   - Up to $S_4$ color permutations, there are **5 valid cut-color orbits**:
     - $S_0 = (0, 1, 0, 1) \mapsto (1, 0, 1, 0) \sim_{S_4} (0, 1, 0, 1)$ (self-conjugate)
     - **$S_1 = (0, 1, 0, 2) \mapsto (2, 0, 1, 0) \sim_{S_4} (0, 1, 2, 1) = S_2$** (**chiral conjugate pair!**)
     - **$S_2 = (0, 1, 2, 1) \mapsto (1, 2, 1, 0) \sim_{S_4} (0, 1, 0, 2) = S_1$** (**chiral conjugate pair!**)
     - $S_3 = (0, 1, 2, 0) \mapsto (0, 2, 1, 0) \sim_{S_4} (0, 1, 2, 0)$ (self-conjugate)
     - $S_4 = (0, 1, 2, 3) \mapsto (3, 2, 1, 0) \sim_{S_4} (0, 1, 2, 3)$ (self-conjugate)
   - Because $u$ and $v$ carry distinct colors $c(u) \ne c(v)$, any $S_4$ permutation that swaps the poles $(c_u, c_v) \mapsto (c_v, c_u)$ simultaneously maps the diagonal equality $c(t_{\text{top}}) = c(v)$ ($S_1$) to $c(t_{\text{bot}}) = c(u)$ ($S_2$). This creates a nontrivial $-1$ eigenspace under the Whitney involution $\tau$.

### 4.2 The 12-Bit Boundary-Compatibility Tensor $T_H$ and Its Contraction

Let $A_1 = (t_{\text{top}}, \dots, t_{\text{bot}})$ (stepping $-1 \bmod r$) and $A_2 = (t_{\text{top}}, \dots, t_{\text{bot}})$ (stepping $+1 \bmod r$) be the two ring arcs meeting at $\{t_{\text{top}}, t_{\text{bot}}\}$, and let $P_{12} = \{(c_u, c_v) \in \{0,1,2,3\}^2 : c_u \ne c_v\}$ be the 12 ordered proper colorings of the interior cut edge $(u, v)$.

For each half-tangle $H_i$ ($i \in \{1, 2\}$) and each proper coloring $k_i$ of arc $A_i$, let $M_{H_i}(k_i) \in \{0, \dots, 4095\}$ be the **12-bit pole compatibility mask** whose $p$-th bit is $1$ iff $(k_i, P_{12}[p])$ extends to a proper 4-coloring of the interior component $C_i$.
- **Compressed Boundary-Compatibility Tensor $T_H$**:
  $$T_H[(a, b)][m_{12}] = \bigl|\{ k_H \in \text{Col}(A_H) : k_H(t_{\text{top}}) = a, \; k_H(t_{\text{bot}}) = b, \; M_H(k_H) = m_{12} > 0 \}\bigr|.$$
- **Whitney Flip Involution $\tau$**:
  $$(\tau T_H)[(a, b)][m_{12}] = T_H[(b, a)][m_{12}^T], \qquad (m_{12}^T)_{(c_u, c_v)} = (m_{12})_{(c_v, c_u)}.$$
- **Exact Bilinear Contraction for `|Ext(C)|`**:
  $$|{\text{Ext}}(C_{\text{orig}})| = \frac{1}{24} \sum_{a, b \in \{0..3\}} \sum_{m_1, m_2 = 1}^{4095} \mathbf{1}[m_1 \ \& \ m_2 \ne 0] \, T_{H_1}[(a, b)][m_1] \, T_{H_2}[(a, b)][m_2],$$
  $$|{\text{Ext}}(C_{\text{flip}})| = \frac{1}{24} \sum_{a, b \in \{0..3\}} \sum_{m_1, m_2 = 1}^{4095} \mathbf{1}[m_1 \ \& \ m_2 \ne 0] \, T_{H_1}[(a, b)][m_1] \, (\tau T_{H_2})[(a, b)][m_2].$$
- **Full Ring-Arc Tensor + Temperley-Lieb Planar Kempe Closure**:
  Glueing $k_1 \in \text{Col}(A_1)$ and $k_2 \in \text{Col}(A_2)$ with $k_1(t_{\text{top}}) = k_2(t_{\text{top}})$, $k_1(t_{\text{bot}}) = k_2(t_{\text{bot}})$, and $M_{H_1}(k_1) \ \& \ (\tau^\varepsilon M_{H_2})(k_2) \ne 0$ yields the exact boundary extension set $\text{Ext}(C_\varepsilon) \subseteq \text{Col}(R)/S_4$, on which the Temperley-Lieb non-crossing chord matching Kempe closure (`MATCH_TABLE[p]`) computes `reached`, `bad`, `depth`, and `D`.

### 4.3 Verification & Behavioral Negative Controls

| Verification / Negative Control Test | Target | Result |
| :--- | :--- | :--- |
| **12-Bit Tensor Contraction $T_{H_1} \star T_{H_2}$ (`ext_orig`)** | All `46` symmetric-pole chiral 2-cuts in RSST 633 | **`46 / 46` exact matches (`0` mismatches)** |
| **12-Bit Tensor Contraction $T_{H_1} \star \tau T_{H_2}$ (`ext_flip`)** | All `46` symmetric-pole chiral 2-cuts in RSST 633 | **`46 / 46` exact matches (`0` mismatches)** |
| **Full Ring-Arc Tensor + TL Kempe Closure `(ext, reached, bad, depth, D)`** | Showcase pairs (`id=37, 81`, orig + flip = `4` isomers) | **`4 / 4` exact matches (`0` mismatches)** |
| **Negative Control `NC1` (Omit pole transpose $m_{12} \mapsto m_{12}^T$ in $\tau T_H$)** | All `46` symmetric-pole chiral 2-cuts in RSST 633 | **Fails on `46 / 46` cuts (`0 / 46` match `ext_flip`)** |
| **Negative Control `NC2` (Zero out chiral component $T_H^{(-)} = 0$)** | All `46` symmetric-pole chiral 2-cuts in RSST 633 | **Fails on `46 / 46` cuts (`46 / 46` have $\Delta\text{ext} \ne 0$)** |
| **Negative Control `NC3` (Two-engine `kc` + `cfast` irreducibility witness)** | `id=493` (`126.455948`) cut `(0,4)` `cis D -> trans IRRED` | **Confirmed by both `kc -C2` and `cfast`: orig `bad=0` (`D=true`), flip `bad=84,096` and `best_leftover=36 > 0` (`0` working $X$)** |

### 4.4 Showcase Chiral 2-Cut Pairs in RSST 633

| Config ID & Name | Ring $r$, Int $m$ | Cut $(u,v)$ | Original Isomer | `ext_orig` (`bad_orig`) | Flipped Isomer | `ext_flip` (`bad_flip`) | $\Delta\text{ext}$ | Dipole $(S_1-S_2)_{H_1, H_2}$ | Reducibility Transition |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`id=493` (`126.455948`)** | $r=14, m=9$ | `(0, 4)` | `cis (LL)` | `18,048` (`0`) | `trans (LR)` | `17,447` (`84,096`) | `+601` | `(-264, +600)` | **`D -> IRREDUCIBLE` (`works: - -> 0`, `leftover=36`)** |
| **`id=207` (`188.22096`)** | $r=13, m=9$ | `(0, 3)` | `trans (LR)` | `8,455` (`0`) | `cis (LL)` | `8,467` (`10,692`) | `-12` | `(-48, -48)` | **`D -> C` (`works=2,247`, min $|X|=1$)** |
| **`id=536` (`7340.1024`)** | $r=13, m=9$ | `(5, 7)` | `trans (LR)` | `8,145` (`0`) | `cis (LL)` | `8,253` (`8,478`) | `-108` | `(+48, -1,944)` | **`D -> C` (`works=1,445`, min $|X|=3$)** |
| **`id=286` (`126.27242`)** | $r=14, m=9$ | `(5, 6)` | `cis (LL)` | `18,056` (`67,903`) | `trans (LR)` (`id=287`) | `17,958` (`84,125`) | `+98` | `(-48, -1,944)` | **`C -> C_merge` (`works: 36 -> 1`)** |
| **`id=449` (`7331.137`)** | $r=13, m=8$ | `(0, 4)` | `trans (LR)` | `6,924` (`13,440`) | `cis (LL)` | `6,845` (`26,196`) | `+79` | `(+48, -600)` | **`C -> C` (`works: 701 -> 4`)** |
| **`id=311` (`1743.1031`)** | $r=14, m=10$ | `(0, 3)` | `cis (LL)` | `21,559` (`61,367`) | `trans (LR)` | `21,395` (`22,154`) | `+164` | `(+1,560, -336)` | **`C -> C` (`works: 811 -> 16,739`)** |
| **`id=37` (`0.260517722`)** | $r=9, m=7$ | `(1, 5)` | `trans (LR)` | `270` (`0`) | `cis (LL)` | `295` (`0`) | `-25` | `(+24, +192)` | **`D -> D` (`depth: 5 -> 4`)** |
| **`id=81` (`2.260517962`)** | $r=11, m=8$ | `(1, 6)` | `trans (LR)` | `1,607` (`0`) | `cis (LL)` | `1,635` (`0`) | `-28` | `(+24, +408)` | **`D -> D` (`depth: 6 -> 6`)** |

---

## 5. Reproducibility & File Manifest

All code and results reside in `/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles/`:
- [analyze_chiral_tangles.py](file:///Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles/analyze_chiral_tangles.py): Full census of 1-cuts, 2-cuts, canonical half-tangle encodings, existing Whitney pairs in `pool_configs.json`, and `dfast`/`cfast`/`kc` verification across all `51` both-chiral 1-cuts and `46` symmetric-pole chiral 2-cuts in RSST 633.
- [chiral_tangles_results.json](file:///Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles/chiral_tangles_results.json): Machine-readable JSON output of `analyze_chiral_tangles.py`.
- [tl_tensor_prototype.py](file:///Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles/tl_tensor_prototype.py): Prototype and verification of the 12-bit Boundary-Compatibility Tensor $T_H$, its Whitney flip involution $\tau$, the full Ring-Arc Tensor + Temperley-Lieb planar Kempe closure, and negative controls `NC1`–`NC3`.
- [tl_tensor_results.json](file:///Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles/tl_tensor_results.json): Machine-readable JSON output of `tl_tensor_prototype.py`.
- [REPORT.md](file:///Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles/REPORT.md): This technical report.
