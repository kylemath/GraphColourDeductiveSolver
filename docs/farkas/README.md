# Farkas Cones & Ghost Dimensions: History, Insight, Current State & Applications

> **Interactive Web Guide & 3D Explorer:** See [`docs/farkas/index.html`](index.html) (or `#farkas-guide` on the project site) and the live 3D visual studio [`docs/navigator/three_cone_farkas_3d.html`](../navigator/three_cone_farkas_3d.html).

In one sentence: **classical Four-Colour Theorem proofs treated configuration reducibility as a multi-round procedural search mutating one colouring at a time inside a boolean maze, whereas Farkas duality views *all* exterior colourings simultaneously as an integer count vector trapped inside two pointed Catalan cones and proves in one static dot product that those two cones cannot miss the extendable set $S_0$.**

---

## 1. Why Are They Called "Cones"?

In geometry and linear algebra, the difference between a **flat subspace** and a **cone** is one rule: **no negative multipliers allowed ($\ge 0$)**.

- **Linear Subspace (`+` and `−` allowed $\implies$ flat plane):** Taking combinations $c_1 v_1 + c_2 v_2$ with positive *or* negative scalars lets you travel both forward and backward through the origin $0$, sweeping out a flat plane extending infinitely in every direction.
- **Polyhedral Cone (`≥ 0` only $\implies$ pointed pyramid / spotlight beam):** Restricting to **non-negative** weights ($\alpha_1 v_1 + \alpha_2 v_2$ with $\alpha_i \ge 0$) forbids reversing past $0$. Starting from a sharp tip (**apex**) at the origin $0$, each generator shoots out a one-way **ray**, and their non-negative sums fill out a faceted pyramid flaring outward from $0$.

### Why Planar 4-Colourings Form Catalan Cones ([`TwoConeFarkas.lean`](../../FourColor/TwoConeFarkas.lean))
Let $X = N_{G_{\text{ext}}}$ be the vector listing **how many** proper 4-colourings of the unknown exterior map $G_{\text{ext}}$ produce each ring colouring $\kappa$ on the boundary $r$-ring $R$:

1. **Counts are never negative:** $X(\kappa) \in \{0, 1, 2, \dots\} \ge 0$.
2. **Kempe flips come in indivisible $2^K$-corner cubes:** Fix one Klein-four colour pairing, say $\theta_1 = (01 \mid 23)$ (Blue–Red vs. Amber–Green). In any exterior 4-colouring, its Kempe chains form a non-crossing Catalan matching $M$ with $K$ independent flippable regions. Toggling subsets of those $K$ regions yields $2^K$ valid exterior colourings **together as an indivisible block**—a `{0,1}` indicator vector $\mathbf{1}_Q$ called a **Catalan $\theta_1$-cube** (`kempeCubeInd`).
3. **Non-negative cube sums sweep out a Catalan Cone:** Summing over all $\theta_1$-cubes expresses $X = \sum_{Q \in \mathcal{K}_1} \alpha_Q \mathbf{1}_Q$ with integer counts $\alpha_Q \ge 0$, placing $X$ inside **Catalan Cone 1**, $\operatorname{Cone}_{\mathbb{N}}(\mathcal{K}_1)$.
4. **Two pairings = Intersection of Two Cones:** Grouping the *same* exterior colourings under the second pairing $\theta_2 = (02 \mid 13)$ simultaneously places $X$ inside a second tilted pyramid, **Catalan Cone 2**, $\operatorname{Cone}_{\mathbb{N}}(\mathcal{K}_2)$:
   $$X = N_{G_{\text{ext}}} \in \operatorname{Cone}_{\mathbb{N}}(\mathcal{K}_1) \cap \operatorname{Cone}_{\mathbb{N}}(\mathcal{K}_2).$$
   *(Why is [`PlanarSpanFarkas.lean`](../../FourColor/PlanarSpanFarkas.lean) called "1-Cone"? Because Whitney's inclusion-exclusion expansion $X = P_r y$ uses alternating signs $(-1)^{|A|}$, allowing negative $y_\pi \in \mathbb{Z}$, so it constrains $X$ only to a flat linear subspace $\operatorname{Col}_{\mathbb{Z}}(P_r)$ intersected with the single non-negative orthant cone $X \ge 0$—wide enough for a non-negative **planar ghost** ray $t \cdot g \ge 0$ to hide inside!)*

---

## 2. Farkas's 1902 Insight vs. Prior State of the Art

### A. Gyula Farkas's Original Insight (1902): The Separating Wall Certificate
Farkas studied **analytical mechanics with unilateral (one-way) constraints** (e.g., a table can push *up* with force $x_i \ge 0$, never pull *down* $x_i < 0$). Given generator rays $a_1, \dots, a_m$ and a target vector $b$, how do you prove **no** non-negative combination $\sum x_j a_j = b$ ($x_j \ge 0$) exists?

- **Prior 19th-Century State of the Art:** Gaussian nullspace vectors ($w^\top A = 0, w^\top b \ne 0$) only work for bilateral *equations*, while **Fourier–Motzkin elimination** (1826) eliminates inequality variables one by one with a doubly-exponential blowup of intermediate steps.
- **Farkas's Lemma (1902):** Because a cone is convex and pointed, $b$ lies outside $\operatorname{Cone}(a_1, \dots, a_m)$ **if and only if** a single flat hyperplane $w^\top z = 0$ through the apex $0$ puts every generator ray on the $\ge 0$ side ($w^\top a_j \ge 0$) and $b$ strictly on the $< 0$ side ($w^\top b < 0$). Any purported $b = \sum x_j a_j$ ($x_j \ge 0$) then fails in **one line**:
  $$0 > w^\top b = \sum_j \underbrace{x_j}_{\ge 0} \underbrace{(w^\top a_j)}_{\ge 0} \ge 0 \quad (\text{contradiction!}).$$
- **Two-Cone Separation:** To prove two cones $\mathcal{C}_1, \mathcal{C}_2$ cannot meet anywhere outside $S_0$, exhibit two weight vectors $(w_1, w_2)$ non-negative on every surviving cube of $\mathcal{C}_1$ and $\mathcal{C}_2$ with $w_1 + w_2 = -1$ on bad colourings:
  $$0 \le w_1 \cdot X + w_2 \cdot X = (w_1 + w_2) \cdot X = -\sum_{\kappa \notin S_0} X(\kappa) < 0.$$

### B. Comparison Against Prior 4CT Reducibility State of the Art

| Dimension | Prior State of the Art (Birkhoff–Lewis 1946 $\to$ Appel–Haken 1976 $\to$ RSST 1997 $\to$ Gonthier 2008) | Farkas + Ghost-Dimension Framework (This Repo) |
| :--- | :--- | :--- |
| **Exterior Model** | **Boolean (`True`/`False`) black box:** Tracks only *whether* a ring colouring $\kappa$ might occur, discarding exterior colouring multiplicities. | **Exact integer count vector $X = N_{G_{\text{ext}}} \in \mathbb{N}^{\mathcal{C}_r}$:** Tracks all exterior 4-colourings at once; Kempe swaps are exact count-preserving bijections. |
| **Proof Mechanism** | **Dynamic multi-round loop ($k \le 5..7$ rounds):** Inducts over stateful graph-recolouring mutations expanding $S_0 \subset S_1 \subset \dots \subset S_k$. | **Zero-round static separator:** `twoConeBasinFarkasWeight` compiles the basin into static weights $(w_1, w_2)$ with $w_1 + w_2 = -1$ outside $S_0$; soundness is one `Finset.sum_comm`. |
| **Colour Pairings Needed** | Uses **all 3** Klein-four pairings $\theta \in \{1, 2, 3\}$ (`(01\|23)`, `(02\|13)`, `(03\|12)`). | **Sharp 2-Cone threshold ($\theta \in \{1, 2\}$, $w_3 \equiv 0$):** 1 cone provably fails below $\deg 15$; **2 cones** close **100% (`633/633`)** of RSST configurations. |
| **"Phantom" Ring Colourings** | **Blind to boolean mirages:** Asymmetric switches ($c_{\text{phantom}} \to c_{\text{alive}}$) leave unphysical "parasitic halos" alive, forcing 4-edge ring-merging contractions (`C_merge`, $\|X\|=4$). | **Eliminates parasitic halos:** Conic conservation prunes 44%–55% of boolean bad classes via integer Farkas witnesses, upgrading `7/8` (`87.5%`) of $r \le 11$ RSST `C_merge` configs to $\|X\|=2$, `ring_merges = 0`. |
| **`D` vs. `C` Reducibility** | Separate soundness engines for D-reducibility, ring-injective C-reducibility, and ring-merging C-reducibility. | **Single unified theorem (`relative_two_cone_farkas_reducible`):** $w_1 + w_2 \le 0$ outside $S_0$ and $w_1 + w_2 = -1$ on $S_{\text{init}} \setminus S_0$ handles all `249 D` and `384 C` configs uniformly. |
| **Why Kempe Chains Are Needed** | Treats Kempe swaps as an ad-hoc trick; silent on whether Birkhoff–Tutte linear chromatic identities alone could prove 4CT. | **Solved via Ghost Dimensions:** Linear identities alone (`dim(Ghost) = 0`) reduce `W_4` + 28 RSST patches in 0 swaps, hit a hard wall at $\deg \le 14$ via `TileTree` ghosts, and force the 2-cone split. |

---

## 3. History of the Research (1879 $\to$ Nov 2026)

### Classical Lineage (1879–2010)
1. **Kempe (1879) & Heawood (1890):** Two-colour alternating chains and the degree-5 two-chain entanglement counterexample.
2. **Farkas (1902):** Conical duality and separating hyperplanes for unilateral linear inequalities.
3. **Birkhoff (1913), Whitney (1932), Birkhoff–Lewis (1946) & Fortuin–Kasteleyn (1972):** Ring-colouring transfer vectors and spanning-subgraph cluster expansions.
4. **Temperley–Lieb (1971), Tutte (1973–1995), Bernhart (1999) & Fendley–Krushkal (2008–2010):** At $q = 4$ ($d = \sqrt{q} = 2$), planar exterior count vectors span the **proper non-crossing partitions** $\Pi^*_{NC}(r)$, of exact **Riordan dimension** $R_r = (3, 6, 15, 36, 91, 232, \dots)$ for $r = 4..9$ (OEIS `A005043`).
5. **Appel–Haken (1976), RSST (1997) & Gonthier (2005/2008):** Multi-round boolean Kempe reducibility checkers (`dfast`/`cfast`).

### Four-Phase Evolution in This Project (Nov 2026)
- **Phase 1 — Phantom Kempe LP & Four-Way Subspace Equivalence (Nov 14–18):** Dual Farkas witnesses first killed the 8,894-config Pure-D ($r \le 14$) discharging LP ($t^* \approx +0.080$) and mapped the radius-2 locality wall below $C = 586$. On reducibility (`t8-deductive-phantom`), coupling integer exterior counts with Catalan Kempe-bag conservation (`LP_Kempe`) proved the **Four-Way Subspace Equivalence** ($r = 4..9$): $\operatorname{span}_{\mathbb{Q}}\{n_{G_{\text{ext}}}\} = \operatorname{rowspan}(M_{\text{Riordan}}^{(r)}) = \ker(T_{\text{null}}^{(r)}) = V_{\text{Kempe}}(r)$ (dimension $R_r$), isolating **Type I LP-phantoms** (`15/156` minimal closed sets at $r=6$) and **Type II parasitic boolean halos**.
- **Phase 2 — 1-Cone `PlanarSpanFarkas` & Ghost Dimensions (`dim(Ghost)`) (Nov 24, `baaeb3735`):** Formalized the integer Planar Span Theorem ($N_{G_{\text{ext}}} \in \operatorname{Col}_{\mathbb{Z}}(P_r)$) and Zero-Kempe Farkas Reducibility in [`FourColor/PlanarSpanFarkas.lean`](../../FourColor/PlanarSpanFarkas.lean). Defined the **Ghost Subspace** ($g = P_r y$ vanishing on $S_0$ yet non-zero outside $S_0$) and `dim(Ghost)`: certified `dim(Ghost) = 0` zero-Kempe proofs for `W_4`, `cf_7`, all `{5,6}²` Birkhoff waist collars (absorbing two waist vertices drops `dim(Ghost)` from `1` to `0`), and 28 RSST D-patches, alongside 1D ghost obstructions on `cf_0` and `cf_1`.
- **Phase 3 — Degree-14 Ghost Obstruction & 3-Cone Static Collapse (Nov 25, `bfcf849cb`):** [`FourColor/ZeroKempeObstruction.lean`](../../FourColor/ZeroKempeObstruction.lean) proved 1-cone zero-Kempe Farkas **provably fails below degree 15** via the 12-vertex `T_6` tile (`cf_2`) non-negative `{0,1}` ghost `g6`, inductive degree-5 `TileTree K` ghosts (`deg14Tree` at $K=5$), and the 132-vertex spherical triangulation `G132` (12 deg-15 hubs + 120 deg-5 tile vertices). Simultaneously proved 3-cone Catalan intersection kills every ghost and compiles any $k$-round Kempe basin into static 0-round Farkas weights.
- **Phase 4 — Sharp 2-Cone Collapse (`w₃ ≡ 0`) (Nov 26, `027125640`–`b06b637e8`):** Sharpened 3 cones to **2 cones only** ($\theta \in \{1, 2\}$, $w_3 \equiv 0$) in [`FourColor/TwoConeFarkas.lean`](../../FourColor/TwoConeFarkas.lean), closing **all `633/633` RSST configurations** (`249 D + 384 C`) statically in [`FourColor/UnconditionalFourColor.lean`](../../FourColor/UnconditionalFourColor.lean).

---

## 4. Current State & Open Frontiers

All three modules of the **Farkas Duality Trilogy** compile inside Lean 4's C++ kernel (`by decide +kernel`, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, audited in [`referee_kit/skeptical_audit_out.txt`](../../referee_kit/skeptical_audit_out.txt) and exported in [`FourColor/Main.lean`](../../FourColor/Main.lean#L377-L403)):

1. **[`FourColor/PlanarSpanFarkas.lean`](../../FourColor/PlanarSpanFarkas.lean) (`1,658` LOC):** `exteriorCountVec_mem_colP`, `exists_coloring_in_S0_of_farkas_cert`, Riordan basis dimensions `[3,6,15,36,91]`, zero-Kempe certificates (`W_4`, `cf_7`, Birkhoff `{5,6}²` collars), and 1D ghost certificates (`cf_0`, `cf_1`).
2. **[`FourColor/ZeroKempeObstruction.lean`](../../FourColor/ZeroKempeObstruction.lean) (`4,502` LOC):** `no_zero_kempe_farkas_cert_T6`, `TileTree.gTree_mem_planarSpan`, `TileTree.deg14_zero_kempe_obstruction`, and `G132` (`G132_triangle_count`, `G132_colorable_four`).
3. **[`FourColor/TwoConeFarkas.lean`](../../FourColor/TwoConeFarkas.lean) (`3,278` LOC):** `exteriorCountVec_mem_three_catalan_cones`, `relative_two_cone_farkas_of_basin`, and `colorable_of_two_cone_basin` ($w_3 \equiv 0$), backed by `PureCerts00..63.lean` (`70.5 KB`).

**Open Frontiers:**
- **Above Degree 14:** Whether unavoidable sets allowing hubs of degree $\ge 15$ can succeed with 1-cone zero-Kempe Farkas certificates or admit higher-degree ghost families.
- **Compact Direct 2-Cone Weights:** Replacing exponential radix weights $B^{k - \text{lev}}$ in `twoConeBasinFarkasWeight` with minimal-norm sparse integer weights (like `birkhoffW1`/`birkhoffW2`, `|w| ≤ 15`) across all $r \le 14$ patches.
- **Cone-to-Hull Gap:** Characterizing the remaining gap between $\bigcap_\theta \operatorname{Cone}_{\mathbb{N}}(\mathcal{K}_\theta)$ and the true convex hull of realizable planar exteriors.

---

## 5. Applications

1. **Zero-Round Static Formal Proof Verification:** Compiles dynamic reconfiguration loops into a single static dot-product contradiction, decoupling off-line solver search from tiny kernel verification and unifying `D`- and `C`-reducibility.
2. **Ghost Dimension as a Patch-Design Diagnostic:** `dim(Ghost)` quantifies the exact boundary slack blocking linear reducibility; tracking `dim(Ghost): 1 → 0` under collar absorption guides minimal reducible-patch design.
3. **Algebraic Planarity & Non-Planarity Detection:** Dual Farkas witnesses detect non-planar exteriors directly from boundary colouring counts (`0/582` false rejections on held-out 5-connected spheres; `16/16` detection of chordless interior-$K_{3,3}$ graphs).
4. **Impossibility Certificates in Automated Discharging:** Primal-dual Farkas rays certify hard lower bounds on unavoidable sets (killing Pure-D at $r \le 14$, characterizing the $C = 586$ radius-2 wall, and proving the $\deg \le 14$ zero-Kempe barrier).
5. **Statistical Mechanics & Planar Algebras:** Connects directly to $q = 4$ ($d = 2$) Potts / Fortuin–Kasteleyn boundary partition functions and Temperley–Lieb chromatic algebras.
6. **CSP, SAT & Proof-Producing Solvers:** Generalizes to combinatorial solvers with coupled involution symmetries—replacing boolean reachability with multi-cone counting conservation prunes unphysical "parasitic halos" while emitting auditable Farkas UNSAT certificates.
