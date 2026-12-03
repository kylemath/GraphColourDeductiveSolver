# Goal 2 Symbolic Families — Synthesis & Audit Report

This report documents the audit findings, disproved conjectures, extended `r = 6..12` chromatic-ghost collapse census (`171 / 249` RSST D-configurations), and kernel-verified 1-anchor 5-matching reducibility deliverables for `NewIdeas/active_spine/front2_symbolic_families/`.

---

## 2. Audit Corrections & Refuted Conjectures

### Problem 2 — Ghost-Space Dimension vs. Dual Chromatic Nullspace Certificate
- **Original Snippet (`checkGhostVectorOnS0`):**
  ```lean
  def checkGhostVectorOnS0 (r m : ℕ) (ra ia : List (List ℕ)) (y : List ℤ) : Bool :=
    let cols := genCanonRingCols4 r
    let reps := genProperNCReps r
    let g := evalPlanarComb r reps y cols
    Nat.beq y.length reps.length &&
    g.any (· != 0) &&
    ((cols.zip g).all fun (c, gi) => if extendsPatchList m ra ia c then gi == 0 else true)
  ```
  `checkGhostVectorOnS0` proves only $g \neq 0$ and $g|_{S_0} = 0$, i.e., **$\dim \mathcal{G}_0(\text{cf}_1) \ge 1$** (the lower-bound obstruction to Zero-Kempe Farkas), **not** $\dim \mathcal{G}_0(\text{cf}_1) \le 1$. Worse, on `cf_023` (`r = 8`, `[6; 5,5,5,5]`), exact rank computation shows $\mathrm{rk}(P_8) = 91$ while $\mathrm{rk}(P_8[S_0(\text{cf}_{23}), :]) = 87$, so **`cf_023` has a 4-dimensional linear ghost space** ($\dim \mathcal{G}_0(\text{cf}_{23}) = 4$, dropping only to $\dim \mathcal{G}_1 = 3$ after adding 1 anchor). A purely linear rank-drop argument ($\dim \mathcal{G} - 1$) cannot explain why `cf_023` dies from **1 single anchor**.
- **Corrected Finding:** The right certificate is the **dual 1-Anchor Chromatic Nullspace vector** $u \in \ker(P_r^\top) \cap \mathbb{Z}^{|\mathcal{C}_r^{\mathrm{can}}|}$ satisfying $u(\kappa) \ge 1$ for all $\kappa \notin S_0(K) \cup \{\mathrm{canon}(\kappa_*)\}$ (`one_anchor_chromatic_reducible` in [`Goal2SymbolicFamilies.lean`](Goal2SymbolicFamilies.lean)). Because $0 = u^\top X_{G_{\mathrm{ext}}} = u(\mathrm{canon}(\kappa_*)) X(\mathrm{canon}(\kappa_*)) + \sum_{\kappa \notin S_0 \cup \{\kappa_*\}} u(\kappa) X(\kappa)$ and **non-negativity** $X_{G_{\mathrm{ext}}} \ge 0$ holds on every entry, $X|_{S_0 \cup \{\mathrm{canon}(\kappa_*)\} \text{ orbit}} = 0$ forces $X \equiv 0$ even when the *unrestricted* linear ghost subspace has $\dim \mathcal{G}_0 = 4$ (`cf_23`, where $u(\kappa_*) = -35$ balances non-negative coordinates).

---

### Problem 3 — Disconnected Toy Lean 4 Module Replaced by Real `PlanarSpanFarkas` / `TwoConeFarkas` Proofs
- **Original Issue:** A prior draft of `Goal2SymbolicFamilies.lean` imported `PlanarSpanFarkas` and `TwoConeFarkas` without using any types, definitions, or theorems from them.
- **Corrected Finding:** Replaced with [`Goal2SymbolicFamilies.lean`](Goal2SymbolicFamilies.lean) (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only), which connects directly to `SphericalMap`, `RingFace`, `ExtendsPatch`, `exists_coloring_in_S0_of_farkas_cert`, `exteriorCountVec_eq_planarSpan_mul`, and `exteriorCountVec_eq_sum_kempeCubes` to prove `six_ring_six_term_catalan_syzygy`, `one_anchor_chromatic_reducible`, `cf0_reducible_one_anchor`, `cf1_reducible_one_anchor`, and `cf23_reducible_one_anchor`.

---

### Problem 4 — `2.5×` to `13.2×` Inflation of 2-Ball Word Coverage Corrected
- **Original Issue:** An earlier pass reported partial leaf-touch counts (`8,696`, `10,788`, `10,086` out of `11,764`) as full word closures, even though all `249` RSST D-configs combined only close `8,675 / 11,764` (`73.74%`) of embedding-dependent words (`3,089` words require C-configs).
- **Corrected Finding:** Evaluating exact `verify_word_bnb` closure across all `39,235` canonical positive-charge link words (`27,471` rule-only + `11,764` embedding-dependent) under both unmasked (`H9` trie) and masked (`topoEmbs` subset) semantics gives the true word-closure table:

| Reducer Subset $\mathcal{S}$ | Unmasked Full Word Closures (`/ 11,764`) | Masked `H9` `topoEmbs` Word Closures (`/ 11,764`) | Total Canonical Link Words Closed (`/ 39,235`) | Prior Inflated "Leaf-Touch" Number |
| :--- | :---: | :---: | :---: | :---: |
| **`{cf_0}` (`r = 6`)** | **`4,144` (`35.23%`)** | `3,312` (`28.15%`) | `31,615 / 39,235` (`80.58%`) | `8,696` (`73.92%`, `2.1×`–`2.6×` inflated) |
| **`{cf_1}` (`r = 7`)** | **`817` (`6.94%`)** | `109` (`0.93%`) | `28,288 / 39,235` (`72.10%`) | `10,788` (`91.70%`, `13.2×`–`99×` inflated) |
| **`{cf_23}` (`r = 8`)** | **`1,683` (`14.31%`)** | `1,004` (`8.53%`) | `29,154 / 39,235` (`74.31%`) | `10,086` (`85.74%`, `6.0×`–`10×` inflated) |
| **`{cf_0, cf_1}`** | **`4,619` (`39.26%`)** | `3,718` (`31.60%`) | `32,090 / 39,235` (`81.79%`) | — |
| **`{cf_0, cf_1, cf_23}`** | **`5,256` (`44.68%`)** | `4,228` (`35.94%`) | **`32,727 / 39,235` (`83.41%`)** | — |
| **All `171` `r ≤ 12` D-configs** | **`8,136` (`69.16%`)** | `7,540` (`64.09%`) | `35,607 / 39,235` (`90.75%`) | — |
| **All `249` RSST D-configs** | **`8,675` (`73.74%`)** | `8,373` (`71.17%`) | `36,146 / 39,235` (`92.13%`) | — |

---

### Problem 5 — Suboptimal `14`-Matching Anchor on `cf_023`, `1`-Anchor Collapse on `cf_000`, & `r = 9` Min-Orbit Counts
- Because $X_{G_{\mathrm{ext}}}$ is $S_4$-invariant across the 6 permutations fixing $\kappa(0) = 0$, $X(\kappa_*) = 0$ for **one single $V_4$-colouring** $\kappa_*$ forces $X \equiv 0$ on its entire 6-element $S_4$-orbit. Thus on `cf_000` (`r = 6`), **1 single $V_4$-anchor** $\kappa_* = (0,2,0,2,0,3)$ (`2p = 6`, $C_3 = 5$ matchings) suffices (`cf0_reducible_one_anchor`).
- On `cf_023` (`r = 8`), $\kappa_* = (0,2,0,2,0,3,0,2)$ has `8` `{0,1}`/`{2,3}` transitions ($p = 4 \implies C_4 = 14$ Catalan matchings). Switching to canonical $\kappa_* = (0,1,0,2,0,3,0,2)$ gives $T = [2,3,4,5,6,7]$ ($2p = 6 \implies C_3 = 5$ Catalan matchings — nearly $3\times$ fewer cases).
- Across all `r = 6..9` `k_chrom = 1` configs (`1 + 1 + 3 + 4 = 9` configs), exact MILP minimization of $S_4$-anchor orbits gives: **`1` orbit** on `cf_000, cf_001, cf_004, cf_008, cf_023`, **`2` orbits** on `cf_005, cf_006, cf_026`, and **`4` orbits** on `cf_024` (`r = 9`).

---

### Problem 6 — File-Path Attribution for `topoEmbs`
- Only `H9Deg05` (`0` items), `H9Deg06` (`13` items), `H9Deg12` (`1`), `H9Deg13` (`1`), and `H9Deg14` (`1`) define `topoEmbs` directly (`16` items total). The remaining **`795 / 811` items (`98.0%`)** are defined as `private def topoEmbs_0..k` inside `H9Deg07Base.lean` (`162`), `H9Deg08Base.lean` (`347`), `H9Deg09Base.lean` (`209`), `H9Deg10Base.lean` (`66`), and `H9Deg11Base.lean` (`11`).
- Any parser auditing `topoEmbs` must match `def topoEmbs(?:_\d+)?` across `FourColor/Discharging/H9Deg*.lean` (as implemented in [`verify_goal2_families.py`](verify_goal2_families.py)).

---

### Problem 7 — Disproof of the 4-Term Tutte Skein Spanning Conjecture
- At $r = 4$ (`dim = 1`) and $r = 5$ (`dim = 5`, `10` canonical colourings), 4-term skein identities span $100\%$ of $\ker(P_r^\top)$.
- **At $r = 6$ (`31` canonical colourings, $\mathrm{rk}(P_6) = 15$, $\dim \ker(P_6^\top) = 16$), the conjecture fails:** checking all $\binom{31}{4} + \binom{31}{5} = 201,376$ subsets proves there are `76` support-4 vectors (spanning **`15 / 16`** dimensions) and `165` support-5 vectors (all lying in the **exact same `15 / 16`-dimensional hyperplane**).
- **At $r = 7$ (`91` canonical colourings, $\mathrm{rk}(P_7) = 36$, $\dim \ker(P_7^\top) = 55$), support-4 relations (`379` vectors) span only `34 / 55` (`61.82%`) of $\ker(P_7^\top)$.**
- **Corrected Finding (Exact 6-Term Catalan Chromatic Syzygy on $C_6$):** Completing $\ker(P_6^\top)$ (`15 -> 16`) requires support $\ge 6$, realized by `sixRingCatalanSyzygyU` (`six_ring_six_term_catalan_syzygy` in [`Goal2SymbolicFamilies.lean`](Goal2SymbolicFamilies.lean)):
  $$X_E(0,1,0,1,0,1) - X_E(0,1,0,1,0,2) - X_E(0,1,0,1,2,1) + X_E(0,1,0,2,3,1) + X_E(0,1,2,1,2,3) - X_E(0,1,2,3,2,1) = 0.$$
  Every proper non-crossing partition $\pi \in \mathrm{NC}_{\mathrm{prop}}(6)$ (`15` partitions) evaluates to $0$, whereas the crossing partition $\{0,2,4\}|\{1,3,5\}$ (encoding $K_{3,3}$ non-planarity on $C_6$) evaluates to $+1 \neq 0$, explaining why this 6-term identity cannot decompose into local 4-term Temperley–Lieb skeins.

---

### Problem 8 — Refutation of the `deg ≥ 8` Inflow-Cap Conjecture via `I6C` Archimedean Kleetope Spheres
- **Counterexample 1 — Kleetoped Truncated Cube $T_{30}$ ($V = 30, E = 84, F = 56$, vertex degrees `{5^{24}, 8^6}`):** Take the Archimedean $(3, 8, 8)$ truncated cube ($24$ vertices, $8$ triangles, $6$ octagons) and Kleetope each octagon by inserting an 8-valent hub.
  1. Every truncated-cube vertex gains $2$ octagon spokes $\implies$ degree $5$ (`24` vertices, cyclic link `(5, 5, 8, 5, 8)`).
  2. Each octagon hub has degree $8$ (`6` vertices, cyclic link `(5, 5, 5, 5, 5, 5, 5, 5)`).
  3. Direct verification confirms $T_{30}$ is $\kappa = 5$ and internally 6-connected (`0` nontrivial 5-cuts).
  4. $T_{30}$ contains zero Birkhoff diamonds `cf_0`, zero degree-6 vertices, and zero degree-7 vertices, avoiding all `323` `max_deg ≤ 7` RSST configurations. Any conservative discharging rule of any radius keeping $c^*(u) \le 0$ on all $6$ degree-8 hubs absorbs at most $6 \times (8 - 6) = 12$ units of charge from the $24$ pentagons (total initial charge $+24$), leaving $+12 > 0$ unabsorbed charge. Hence `deg = 8` `[8; 5^k]` reducers (specifically `cf_323 = [8; 5^6]`) are unavoidable.
- **Counterexample 2 — Kleetoped Truncated Dodecahedron $T_{72}$ ($V = 72, E = 210, F = 140$, `{5^{60}, 10^{12}}`):** Similarly `I6C` and `cf_0`-free, avoiding all `621` `max_deg ≤ 9` RSST configurations and proving `max_deg ≥ 10` reducers (`cf_621 = [10; 5^7]`) are unavoidable under any rule capping $d \ge 10$ inflow at $\le 4/10$.
- **Exact $(3, d, d)$ Spherical Curvature Cutoff ($d < 12$):** Kleetoping a $(3, d, d)$ polyhedron yields a `{5^N, d^M}` triangulation iff $\frac{1}{3} + \frac{2}{d} > \frac{1}{2} \iff d < 12$ ($d = 6$: icosahedron; $d = 8$: $T_{30}$; $d = 10$: $T_{72}$; odd/chiral analogues at $d = 7, 9, 11$; Euclidean hexagonal tiling at $d = 12$), explaining RSST's exact degree cutoff (`max_deg = 11` for `cf_632`, only `cf_0` at $d \in \{12, 13, 14\}$, zero configs for $d \ge 15$).

---

## 3. Unified Technical Results & Extended `r = 6..12` (`171 / 249` D-Configs) Census

### 3.1 Complete `r = 6..12` Chromatic-Ghost Collapse Census (`171 / 249 = 68.67%` of All RSST D-Configs)

For a patch $K$ of ring size $r$, let $S_k(K) \subseteq \mathcal{C}_r^{V_4}$ be the exact level-$k$ static 2-Cone Kempe basin ($\theta \in \{1, 2\}$), and let $k_{\mathrm{chrom}}(K) \le k_{\mathrm{pure}}(K)$ be the minimum $k$ such that the **Chromatic Ghost Cone** $\mathrm{Col}_{\mathbb{R}}(P_r) \cap \{X \ge 0 : X|_{S_k(K)} = 0\} = \{0\}$. By $S_3$-permutability of $\theta \in \{1, 2, 3\}$ on $\mathrm{Col}(P_r)$, at $k = 1$ one single Catalan cone ($\theta = 1$, $w_2 = w_3 = 0$) already achieves the full 3-cone basin $S_1(K)$.

| Ring $r$ | RSST D-Configs | $\|\mathcal{C}_r^{\mathrm{can}}\|$ | $\mathrm{rk}(P_r)$ | Classical $k_{\mathrm{pure}}$ | **`k_chrom = 0` (Zero-Kempe)** | **`k_chrom = 1` (Single Swap)** | `k_chrom ≥ 2` | **`k_chrom ≤ 1` Share** | Pure Linear `dim G_k = 0` at `k ≤ 1` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`6`** | `1` (`cf_0`) | `31` | `15` | `5` | `0` | **`1`** (`cf_0`) | `0` | **`1 / 1` (`100%`)** | `1 / 1` |
| **`7`** | `1` (`cf_1`) | `91` | `36` | `7` | `0` | **`1`** (`cf_1`) | `0` | **`1 / 1` (`100%`)** | `1 / 1` |
| **`8`** | `4` | `274` | `91` | `4..7` | **`1`** (`cf_7`) | **`3`** (`cf_4, 5, 23`) | `0` | **`4 / 4` (`100%`)** | `3 / 4` (`cf_23` needs cone $X \ge 0$) |
| **`9`** | `7` | `820` | `232` | `5..9` | **`3`** (`cf_11, 37, 323`) | **`4`** (`cf_6, 8, 24, 26`) | `0` | **`7 / 7` (`100%`)** | `6 / 7` |
| **`10`** | `21` | `2,461` | `603` | `5..11` | **`5`** (`cf_18, 47, 76, 328, 343`) | **`15`** | `1` (`cf_32`: `3`) | **`20 / 21` (`95.2%`)** | `14 / 21` |
| **`11`** | `44` | `7,381` | `1,585` | `5..12` | **`9`** (`cf_20, 77, 81, 104, 129, 201, 362, 404, 582`) | **`30`** | `5` (`334:2, 56:3, 50:4, 58:5, 60:5`) | **`39 / 44` (`88.6%`)** | `25 / 44` |
| **`12`** | **`93`** | `22,144` | `4,213` | `5..18` | **`10`** (`cf_97, 98, 99, 108, 235, 382, 390, 391, 392, 490`) | **`64`** | `19` (`3` at `2`, `5` at `3`, `2` at `4`, `5` at `5`, `4` at `6`) | **`74 / 93` (`79.6%`)** | **`45 / 93`** |
| **Total `6..12`** | **`171` (`68.7%` of D)** | — | — | **`4..18`** (`0` at `≤ 3`) | **`28` (`16.37%`)** | **`118` (`69.01%`)** | **`25` (`14.62%`)** | **`146 / 171` (`85.38%`)** | **`95 / 171` (`55.56%`)** |

**Highlights from the `r = 12` Census:**
- **10 Zero-Kempe (`k_chrom = 0`) `r = 12` configurations** require zero Kempe chains under `PlanarSpanFarkas`, including the odd degree-7 wheel `cf_99` (`[7; 5^7]`, classical `k_pure = 9 -> 0`) and high-degree `[8; ...]` / `[9; ...]` stars `cf_382, cf_390, cf_391, cf_392, cf_490`.
- **`74 / 93` (`79.6%`)** of `r = 12` D-configs collapse from `5..18` classical Kempe rounds down to $\le 1$ swap.

---

### 3.2 Human-Checkable 1-Anchor 5-Matching Proofs of `cf_000`, `cf_001`, and `cf_023`

All three foundational small-ring RSST configurations (`cf_0`, `cf_1`, `cf_23`, closing `5,256 / 11,764` (`44.68%`) of embedding link words and `32,727 / 39,235` (`83.41%`) of all canonical positive-charge link words) share the same 2-step template (`one_anchor_chromatic_reducible` in [`Goal2SymbolicFamilies.lean`](Goal2SymbolicFamilies.lean)):
1. **Step A (Chromatic Nullspace Certificate $P_r^\top u = 0$):** Integer vector $u \in \mathbb{Z}^{|\mathcal{C}_r^{\mathrm{can}}|}$ orthogonal to all proper non-crossing partitions (`15`, `36`, `91` columns) with $u(\kappa) \ge 1$ for every non-extendable canonical colouring except a single anchor $\mathrm{canon}(\kappa_*)$.
2. **Step B ($C_3 = 5$-Matching Catalan Check at $\kappa_*$):** For all three configurations, the optimal anchor $\kappa_*$ has only $2p = 6$ transitions in $\theta = 1$ (`{0,1}` vs. `{2,3}`), leaving only $C_3 = 5$ planar Catalan matchings:
   - **`cf_000` (`r = 6`, `[5,5,5,5]`):** $\kappa_* = (0, 2, 0, 2, 0, 3)$ (`max |u| = 13`, `T = [0,1,2,3,4,5]`, `5` matchings) -> `cf0_reducible_one_anchor`.
   - **`cf_001` (`r = 7`, `[6,5,5,5]`):** $\kappa_* = (0, 2, 3, 1, 3, 0, 3)$ (`max |u| = 27`, `T = [0,2,3,4,5,6]`, `5` matchings) -> `cf1_reducible_one_anchor`.
   - **`cf_023` (`r = 8`, `[6; 5,5,5,5]`):** $\kappa_* = (0, 1, 0, 2, 0, 3, 0, 2)$ (`max |u| = 67`, `T = [2,3,4,5,6,7]`, `5` matchings) -> `cf23_reducible_one_anchor`.

---

## 4. Deliverables in `NewIdeas/active_spine/front2_symbolic_families/`

- **4.1 [`Goal2SymbolicFamilies.lean`](Goal2SymbolicFamilies.lean):** Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) proving `six_ring_six_term_catalan_syzygy`, `one_anchor_chromatic_reducible`, `cf0_reducible_one_anchor`, `cf1_reducible_one_anchor`, and `cf23_reducible_one_anchor`.
- **4.2 [`verify_goal2_families.py`](verify_goal2_families.py):** Fast deterministic Python verifier certifying RSST-633 & `811` `topoEmbs` anatomy, the `15 / 16` vs. `16 / 16` 6-term Catalan Chromatic Syzygy barrier, `r = 6..10` `k_chrom` counts (`33 / 34` at `≤ 1`), and the `I6C` Kleetoped Truncated Cube counterexample $T_{30}$ (`{5^{24}, 8^6}`).

---

## 5. Remaining Questions & Open Directions

1. **Exact `k_chrom` Census on `r = 13` (`52` D-configs) and `r = 14` (`26` D-configs):** Completing the remaining `78` largest-ring D-configs (`r = 13`: `66,430 × 11,298`; `r = 14`: `199,291 × 30,667`) via modular $\mathbb{F}_p$ sparse rank checks and sparse first-order conic solvers.
2. **Exact Minimal-Support Syzygy Degree $s_{\min}(r)$ for $\ker(P_r^\top)$ ($r \ge 7$):** Determining whether support $\le 6$ spans $100\%$ of $\ker(P_7^\top)$ (`55 / 55`) or how $s_{\min}(r)$ grows with $r$.
3. **Symbolic Recurrence for `[d; 5^k]` 1-Ball Fan Stars (`159 / 249` Zero-Buried D-Configs):** Deriving a closed-form inductive formula lifting $u \in \ker(P_r^\top)$ across degree-5 fan extensions $(r, d) \mapsto (r+1, d+1)$ for the geometrically mandatory Kleetope `[d; 5^k]` family (`d = 6..11`).
4. **Configuration-Count Reduction via Radius-3 (`B_3`) Discharging:** Exploring whether widening discharging by 1 hop (`B_3`) can replace multi-interior `1–2`-buried patches (`90 / 249` D-configs) with pure 1-ball `[d; 5^k]` stars while still discharging `[d; 5^6]` Kleetope hubs.
