# Deductive Idea 2 — Eliminating "Phantom" Exterior Kempe Pairings ($C \ll 588$)

**Directory:** `/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/phantom_kempe/`  
**Reproducible Script:** `analyze_phantom_kempe.py` (deterministic 440.67s run, exit code `0`, zero external dependencies beyond Python 3.9 + `numpy`/`scipy`)  
**Machine-Readable Output:** `phantom_kempe_results.json`

---

## Executive Summary

Standard Birkhoff–Lewis / Appel–Haken / Robertson–Sanders–Seymour–Thomas (RSST) reducibility checkers (`dfast`, `studio15/cfast`, `work/kc`) treat the exterior $G_{\text{ext}} = G \setminus K$ of an $r$-ring configuration $K$ as an **adversarial boolean black box**: any subset $B \subseteq \mathcal{C}_r \setminus \text{Ext}(K)$ of canonical ring 4-coloring classes that is closed under existential planar Catalan Kempe switches is permitted to survive. Yet any actual planar exterior $G_{\text{ext}}$ induces a **per-representative integer extension-count vector** $n_{G_{\text{ext}}} \in \mathbb{Z}_{\ge 0}^{|\mathcal{C}_r|}$ that must simultaneously satisfy:
1. **Quantitative Multi-Pairing Kempe Conservation (`LP_Kempe`):** Across all three color splits $(01|23), (02|13), (03|12)$, the labeled coloring counts decompose into a single nonnegative distribution $W \ge 0$ over symmetric $2^k$-element planar Catalan Kempe-switch bags ($D_n n = A_W W,\; n \ge 0,\; W \ge 0$).
2. **Universal Tutte Planar Chromatic / Temperley–Lieb ($d = \sqrt{4} = 2$) Linear Identities:** Every linear relation $T_{\text{null}}^{(r)} n = 0$ holding across all planar $r$-ring exteriors.

### Four Headline Results (Reported Candidly per `anti_goodharting.md`)

1. **Exact Four-Way Planar Subspace Equivalence Theorem ($r = 4..9$):**  
   Let $\Pi_{NC}^*(r)$ be the set of proper non-crossing partitions of the $r$-cycle $C_r$, enumerated by the **Riordan numbers** $R_r = |\Pi_{NC}^*(r)| = (3, 6, 15, 36, 91, 232)$ for $r = 4..9$ (OEIS A005043). Over $\mathbb{Q}$ (certified in exact arithmetic modulo $p = 2^{61}-1$ and verified in arbitrary-precision Python `int` arithmetic), four subspaces of $\mathbb{Q}^{|\mathcal{C}_r|}$ coincide identically:
   $$\operatorname{span}_{\mathbb{Q}}\!\big\{n_{G_{\text{ext}}} : G_{\text{ext}} \text{ strictly 5-connected planar}\big\} = \operatorname{rowspan}(M_{\text{Riordan}}^{(r)}) = \ker(T_{\text{null}}^{(r)}) = V_{\text{Kempe}}(r),$$
   each of exact dimension $R_r = (3, 6, 15, 36, 91, 232)$, imposing $|\mathcal{C}_r| - R_r = (1, 4, 16, 55, 183, 588)$ linearly independent primitive integer Tutte identities (with maximum integer coefficient $|\alpha_c| \le 1, 1, 1, 2, 3, 6$). Crucially, because $V_{\text{Kempe}}(r) = \ker(T_{\text{null}}^{(r)})$, **every universal linear Tutte planar chromatic identity is already algebraically implied by the linear Kempe-bag conservation equations $D_n n = A_W W$** — adding $T_{\text{null}}^{(r)} n = 0$ on top of `LP_Kempe` prunes zero additional classes.

2. **Two Distinct Species of Phantom Kempe Subsets (Type I Minimal Cores vs. Type II Parasitic Halos):**
   - **Theorem (LP-Support Is Boolean Kempe-Closed):** For any $B \subseteq \mathcal{C}_r$, the unique maximal `LP_Kempe`-feasible support $\operatorname{alive}(B) \subseteq B$ is itself boolean Kempe-closed. Hence for every minimal non-empty boolean Kempe-closed subset $M$, either $\operatorname{alive}(M) = M$ or $\operatorname{alive}(M) = \emptyset$.
   - **Type I (LP-Phantom Minimal Closed Subsets, $\operatorname{alive}(M) = \emptyset$):** Exhaustive branch-and-bound enumeration proves there are `12` minimal boolean Kempe-closed subsets at $r=5$ (`0` LP-phantom) and **`156` at $r=6$**, of which **`15 / 156` (`9.62%`)** (`2` of size 16, `4` of size 18, `6` of size 19, `3` of size 20) are **strictly LP-phantom** (infeasible even over $\mathbb{R}_{\ge 0}$ for *any* planar graph, with or without chords), while **`152 / 156` (`97.44%`)** never occur as exact supports among `1,927` strictly 5-connected $r=6$ exteriors (`|S(G_ext)| >= |S(W_r)| = (2^{r-1}+(-1)^r)/3 = 11, 21, 43, 85` for $r=6..9$). Pulling back the `15` $r=6$ phantoms across ear chords $(0,5), (0,6), \dots, (0,r-2)$ constructively yields `15` certified minimal LP-phantom subsets of exact sizes $2^{r-6}\cdot\{16, 18, 19, 20\}$ for every $r \ge 6$ (`[32,36,38,40]` at $r=7$, `[64,72,76,80]` at $r=8$, `[128,144,152,160]` at $r=9$).
   - **Type II (Parasitic Boolean Halos, $\emptyset \subsetneq \operatorname{alive}(B) \subsetneq B$):** In boolean `dfast`, asymmetric one-way switches $c_{\text{phantom}} \to c_{\text{alive}}$ allow a massive parasitic halo $B \setminus \operatorname{alive}(B)$ to survive without containing *any* minimal closed subset of its own (e.g., on `RSST #3` `2.126`, $|B|=154$, $|\operatorname{alive}(B)|=76$, and $B \setminus \operatorname{alive}(B)$ of size `78` has maximum boolean Kempe-closed subset `0`). Quantitative symmetric bag conservation $D_n n = A_W W$ forces $n_c \equiv 0$ across the entire halo, certified in pure arbitrary-precision integer arithmetic via Dual-Simplex Farkas vectors (`lcm_cleared = 8, 16, 24, 40, 232` on `id = 3, 10, 28, 990, 1004`).

3. **Candid Negative / Gap Result on Direct D-Reducibility (`0` Upgrades):**  
   Across all **`96` non-D configurations with $r \le 11$** in `pool_configs.json` (`25` with $r \le 10$ and `71` with $r = 11$), **`11` classic small irreducible clusters** (`W_6`, `5-5`, `5-5-5`, `5-6`, `5-5-6`, `path_555`, `5-7`, `6-6`, `path_565`, `path_655`, `tri_566`), and **`52` distinct 1-vertex-deleted boundary subconfigurations** ($r = 6..9$), **`0` configurations upgrade from `bad > 0` to `D-reducible` (`lp_alive == 0`)**, and **`0` boolean C-irreducible configurations upgrade to `C-reducible`**. Reason: every tested irreducible interior $K$ fails to extend some genuinely realizable planar exterior (e.g., an exterior near-triangulation dual to a small degree-$\ge 5$ completion on $R$), leaving a non-empty realizable core $\operatorname{alive}(B) \ne \emptyset$.

4. **Major Positive Reducibility Breakthrough — Elimination of `C_merge` Ring-Touching 4-Edge Contractions (`|X|=4 -> |X|=2, ring_merges: 2 -> 0`):**  
   Pruning Type II parasitic boolean halos collapses `bad` by `43.66%–54.60%` across multi-tree C-reducible configurations:
   - **`5 / 25` (`20.0%`)** of $r \le 10$ non-D pool configs, **`30 / 71` (`42.25%`)** of $r = 11$ non-D pool configs, and **`31 / 52` (`59.62%`)** of $r = 6..9$ boundary subconfigs exhibit strict phantom pruning (`phantom_pruned > 0`).
   - **100% (`3 / 3`) of $r \le 10$ `C_merge` configs** (`id=3` `2.126`: `154 -> 76`, `id=10` `3.1324802`: `1074 -> 540`, `id=28` `126.442802`: `1008 -> 548`) and **87.5% (`7 / 8`) of all $r \le 11$ `C_merge` configs in `RSST 633` AND `active_588.txt`** (adding `id=14` `3.1324806`: `3707 -> 1683`, `id=38` `122.1324802`: `3830 -> 1779`, `id=39` `126.1306802`: `3680 -> 1887`, `id=329` `7322.453720`: `3855 -> 2069`), plus **all `5` external $|X|=4$ triad `fw_*` configs** (`id=990, 997, 1004, 1012, 1054`), upgrade from $|X|=4$ contractions to **`work/kc -C2 -x` admissible (`adm=yes`) $|X|=2$, `ring_merges = 0` ordinary C-reducibility** (`12` verified upgrades total, including pure-interior `ring_touch = 0` contractions on `id=1004, 1012, 1054`)! Every single boolean "leftover" coloring reported by `kc -C2` on these $|X|=2$ contractions lies 100% inside the certified phantom halo $B \setminus \operatorname{alive}(B)$.

---

## 1. Realizable Planar Exteriors vs. Abstract Kempe-Closed Subsets (Task 1)

### 1.1 Per-Representative Extension Vector & Exact Four-Way Planar Subspace Theorem

Let $\mathcal{C}_r$ be the set of canonical $S_4$-representatives of proper 4-colorings of the labeled $r$-cycle $C_r$ ($|\mathcal{C}_r| = (3^{r-1} + 3(-1)^r + 2)/8$ for $r \ge 3$, giving $4, 10, 31, 91, 274, 820, 2461, 7381$ for $r = 4..11$). For any graph $G_{\text{ext}}$ with boundary $R = C_r$ and any specific labeled coloring $\ell$ in class $c \in \mathcal{C}_r$, the number of proper 4-colorings of $G_{\text{ext}}$ extending $\ell$ depends only on $c$, defining the **per-representative integer count vector** $n_{G_{\text{ext}}}(c) \in \mathbb{Z}_{\ge 0}^{|\mathcal{C}_r|}$ (where total $S_4$-orbit counts relate via $N^{\text{total}}(c) = |\operatorname{Orb}_{S_4}(c)| \cdot n_{G_{\text{ext}}}(c)$, with $|\operatorname{Orb}_{S_4}(c)| = 12$ for the unique 2-colored class when $r$ is even and $24$ for all 3- and 4-colored classes; see `fast_count_vec_u32` in `analyze_phantom_kempe.py`, lines 441–479).

By Tutte deletion-contraction (equivalently Temperley–Lieb $d = \sqrt{4} = 2$ planar tangle reduction), reducing all interior edges of any planar $G_{\text{ext}}$ expresses $n_{G_{\text{ext}}}$ as a $\mathbb{Z}$-linear combination of proper colorings of planar quotient graphs of $C_r$ with no interior vertices — indexed by **proper non-crossing partitions** $\pi \in \Pi_{NC}^*(r)$ (partitions of $\{0,\dots,r-1\}$ with no crossing blocks and no cyclically adjacent vertices $(i, i+1 \bmod r)$ in the same block). Each $\pi \in \Pi_{NC}^*(r)$ defines a binary indicator row $M_{\text{Riordan}}^{(r)}[\pi, c] \in \{0,1\}$.

**Theorem 1 (Four-Way Planar Subspace Equivalence, Verified $r = 4..9$).**  
*For $r \in \{4, 5, 6, 7, 8, 9\}$, the binary matrix $M_{\text{Riordan}}^{(r)} \in \{0,1\}^{R_r \times |\mathcal{C}_r|}$ has full row rank equal to the Riordan number $R_r = |\Pi_{NC}^*(r)| = (3, 6, 15, 36, 91, 232)$. Furthermore, let $T_{\text{null}}^{(r)} \in \mathbb{Z}^{(|\mathcal{C}_r| - R_r) \times |\mathcal{C}_r|}$ be a primitive integer RREF basis of $\ker(M_{\text{Riordan}}^{(r)})$, and let $V_{\text{Kempe}}(r) = \{n \in \mathbb{Q}^{|\mathcal{C}_r|} : \exists W \in \mathbb{Q}^{|\mathcal{B}_r|} \text{ (unconstrained in sign) s.t. } D_n n = A_W W\}$. Then:*
$$\dim \operatorname{span}(S_{\text{5conn}}(r)) = \operatorname{rank}(M_{\text{Riordan}}^{(r)}) = \dim \ker(T_{\text{null}}^{(r)}) = \dim V_{\text{Kempe}}(r) = R_r.$$

| Ring $r$ | $|\mathcal{C}_r|$ | Riordan $R_r = |\Pi_{NC}^*(r)|$ | Exact Rank of $M_{\text{Riordan}}^{(r)}$ | Riordan Rows in $V_{\text{Kempe}}(r)$ | Universal Tutte Identities ($|\mathcal{C}_r| - R_r$) | Max Integer $\|\alpha_c\|_\infty$ in $T_{\text{null}}^{(r)}$ | Full-Ring $H_1$-Orbits | Full-Ring Catalan Bags | Exact $\dim V_{\text{Kempe}}(r)$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **4** | 4 | 3 | **3** | `3 / 3` | **1** | 1 | 11 | 11 | **3** |
| **5** | 10 | 6 | **6** | `6 / 6` | **4** | 1 | 30 | 30 | **6** |
| **6** | 31 | 15 | **15** | `15 / 15` | **16** | 1 | 92 | 96 | **15** |
| **7** | 91 | 36 | **36** | `36 / 36` | **55** | 2 | 273 | 301 | **36** |
| **8** | 274 | 91 | **91** | `91 / 91` | **183** | 3 | 821 | 981 | **91** |
| **9** | 820 | 232 | **232** | `232 / 232` | **588** | 6 | 2,460 | 3,228 | **232** |

*Deduction:* Every single row of $M_{\text{Riordan}}^{(r)}$ is explicitly verified to lie inside $V_{\text{Kempe}}(r)$ (`riordan_rows_in_v_kempe = R_r` for all $r = 4..9$), while $\dim V_{\text{Kempe}}(r) = R_r = \operatorname{rank}(M_{\text{Riordan}}^{(r)}) = \dim \ker(T_{\text{null}}^{(r)})$. Hence $\operatorname{rowspan}(M_{\text{Riordan}}^{(r)}) = \ker(T_{\text{null}}^{(r)}) = V_{\text{Kempe}}(r)$ identically! Thus **every universal linear Tutte planar chromatic identity on $r$-rings is already forced by the linear multi-pairing Kempe-bag equations $D_n n = A_W W$**; the strictly stronger deductive power of `LP_Kempe` comes entirely from the **nonnegativity cone** $W \ge 0, n \ge 0$.

### 1.2 Strictly 5-Connected Planar Exterior Corpus ($r = 6, 7, 8, 9$)

We enumerated `6,604` strictly 5-connected planar near-triangulation exteriors $G_{\text{ext}}$ (`6,022` discovery + `582` held-out test exteriors from disjoint random 5-connected spherical triangulations generated via antiprisms, degree-preserving $P_1$ vertex splits, and $\deg \ge 6$ edge flips), enforcing via `is_strict_5conn_near_tri` (`analyze_phantom_kempe.py`, lines 401–438):
1. Zero chords on $R$,
2. Every interior vertex has $\deg_{G_{\text{ext}}}(v) \ge 5$,
3. Exact near-triangulation edge count $|E| = 2r - 3 + 3m$,
4. Zero separating 3-cycles (`#triangles == r - 2 + 2m`), and
5. Zero separating 4-cycles (`#induced C_4 == 0` for $r \ge 6$).

| Ring $r$ | Discovery Strict 5-Conn Exteriors | Held-Out `NC1` Exteriors | Distinct Realized Supports $|S(G_{\text{ext}})|$ | Min Support Size $\min |S(G_{\text{ext}})|$ | Wheel Formula $|S(W_r)| = \frac{2^{r-1}+(-1)^r}{3}$ | Max Observed Support Size | Exact Span Rank over $\mathbb{F}_{2^{61}-1}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **6** | 1,927 | 256 | 269 | **11** | **11** | 31 | **15** ($= R_6$) |
| **7** | 1,205 | 138 | 554 | **21** | **21** | 86 | **36** ($= R_7$) |
| **8** | 1,449 | 122 | 410 | **43** | **43** | 199 | **91** ($= R_8$) |
| **9** | 1,441 | 66 | 452 | **85** | **85** | 484 | **232** ($= R_9$) |

Across every ring size $r \in \{6, 7, 8, 9\}$, the minimum support size among strictly 5-connected chordless planar exteriors matches the exact wheel support $|S(W_r)| = (2^{r-1} + (-1)^r)/3 = (11, 21, 43, 85)$ (achieved when $G_{\text{ext}} = W_r$ forces a single hub color and proper 3-colorings on $C_r$), while chorded outerplanar exteriors have smaller supports of size $2^{r-3}$ (`8, 16, 32, 64`).

### 1.3 Minimal Boolean Kempe-Closed Subsets vs. Type I LP-Phantom Subsets ($r = 5..9$)

Using exact branch-and-bound (`enumerate_all_minimal_closed`, lines 652–699), we enumerated **all** minimal non-empty boolean Kempe-closed subsets for $r = 5$ and $r = 6$, and combined constructive ear-triangulation pullbacks with deletion-minimized certified minimal subsets (`shrink_to_certified_minimal`, lines 633–650) for $r = 7, 8, 9$:

| Ring $r$ | Enumeration Mode | Minimal Closed Subsets Tested | `LP_Kempe` Feasible | **Type I LP-Phantom** ($\operatorname{alive}(M)=\emptyset$) | LP-Phantom Fraction | Realized in Strict 5-Conn Corpus | Observed LP-Phantom Sizes |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **5** | **Exhaustive Exact** | **12** | 12 | **0** | **0.00%** | — | none |
| **6** | **Exhaustive Exact** | **156** | 141 | **15** | **9.62%** | **4 / 156** (`97.44%` un-realized) | `16` ($\times 2$), `18` ($\times 4$), `19` ($\times 6$), `20` ($\times 3$) |
| **7** | Constructive + Certified | **81** | 66 | **15** | 18.52% (of sample) | **0 / 81** | `32, 36, 38, 40` |
| **8** | Constructive + Certified | **48** | 33 | **15** | 31.25% (of sample) | **0 / 48** | `64, 72, 76, 80` |
| **9** | Constructive + Certified | **26** | 11 | **15** | 57.69% (of sample) | **0 / 26** | `128, 144, 152, 160` |

**Exact Size Breakdown on $r = 6$ (`156` total minimal closed subsets):**
- Sizes `5` ($\times 5$), `6` ($\times 15$), `8` ($\times 14$), `10` ($\times 12$): all $46$ have $|M| < 11 = |S(W_6)|$; `100%` are `LP_Kempe`-feasible (realized by chorded planar graphs), `0%` are realized by chordless $\deg_{\text{int}} \ge 5$ exteriors.
- Size `11` ($\times 1$): the unique wheel support $S(W_6)$ (`LP_Kempe`-feasible and realized in strict 5-conn corpus).
- Sizes `13` ($\times 15$), `14` ($\times 16$), `15` ($\times 18$), `17` ($\times 15$): all `LP_Kempe`-feasible (`0` LP-phantom).
- Size `16` ($\times 32$): `30` `LP_Kempe`-feasible (`3` realized in strict 5-conn corpus as rotations of `5-5-5`), **`2` strictly LP-phantom**.
- Sizes `18` ($\times 4$), `19` ($\times 6$), `20` ($\times 3$): **100% (`13 / 13`) are strictly LP-phantom!** Every minimal boolean Kempe-closed subset on $r=6$ of size $\ge 18$ is algebraically impossible for any planar exterior.

**Proposition 1 (Constructive Ear-Triangulation Pullback of Type I Phantoms for All $r \ge 6$).**  
*Fix ear chords $E_r = \{(0,5), (0,6), \dots, (0,r-2)\}$ triangulating $\{5, 6, \dots, r-1, 0\}$ outside the sub-6-cycle $(0,1,2,3,4,5)$, and let $\pi_6 : \mathcal{C}_r^{\perp E_r} \to \mathcal{C}_6$ be the restriction map on colorings proper on $E_r$. By induction from $r-1$ to $r$, for any $[\ell] \in M_r = \pi_{r-1}^{-1}(M_{r-1})$ we have $\ell(0) \ne \ell(r-2)$. On the color split $\theta = (ab \mid \ell(0)\ell(r-2))$ where $\{a,b\} = \{0,1,2,3\} \setminus \{\ell(0),\ell(r-2)\}$, vertex $r-1$ forms an isolated singleton $\{a,b\}$-arc on $C_r$ flanked by $\ell(r-2)$ and $\ell(0)$; any planar Catalan matching $\mu$ keeping switches inside $\mathcal{C}_r^{\perp E_r}$ must keep $r-2$ and $0$ in the same $\{\ell(0),\ell(r-2)\}$-region (else flipping $r-2$'s region sets $\ell'(r-2) = \ell'(0)$), which by disk planarity forces the two transitions flanking $r-1$ to pair with each other, isolating $\{r-1\}$ as a singleton Kempe component. Meanwhile, on the other two splits, $\ell(r-1)$ shares a color pair with either $\ell(0)$ or $\ell(r-2)$, putting $C_r$-transitions in 1-to-1 bijection with $C_{r-1}$-transitions. Consequently, every non-empty boolean Kempe-closed subset of $M_r$ is fiber-saturated and projects to a non-empty boolean Kempe-closed subset of $M_{r-1}$, and pushing forward any `LP_Kempe`-feasible vector $n^{(r)}$ via $n^{(r-1)}([\bar{\ell}]) = n^{(r)}([\bar{\ell}, a]) + n^{(r)}([\bar{\ell}, b])$ yields an `LP_Kempe`-feasible vector on $M_{r-1}$. Hence for each of the `15` minimal LP-phantom subsets $M_6 \subset \mathcal{C}_6$, $M_r = \pi_6^{-1}(M_6)$ is a **minimal** boolean Kempe-closed subset of $\mathcal{C}_r$ of exact size $2^{r-6}|M_6| \in 2^{r-6}\cdot\{16, 18, 19, 20\}$ that is `LP_Kempe`-infeasible for every $r \ge 6$ (computationally certified on $r = 6, 7, 8, 9$).*

---

## 2. Quantitative Multi-Pairing Kempe State LP & Exact Farkas Certificates (Task 2)

### 2.1 Exact $H_1$-Quotient LP Formulation & Zero-Quotient Full-$S_4$ Equivalence

Fix color split $\theta_1 = (01|23)$, stabilized by the dihedral subgroup $H_1 = \operatorname{Stab}_{S_4}(\{\{0,1\},\{2,3\}\})$ of order $|H_1| = 8$. Under $S_4$-invariance ($N(\sigma \cdot \ell) = n_{[\ell]}$ for all $\sigma \in S_4$), enforcing planar Catalan bag conservation on split $\theta_1$ across all $H_1$-orbits of labeled colorings simultaneously enforces conservation across **all three** color splits $(01|23), (02|13), (03|12)$ because $S_4$ permutes the three splits transitively (`3 x 8 = 24 = |S_4|`).

For a candidate bad set $B \subseteq \mathcal{C}_r$:
- Each $c \in B$ splits into $1, 2,$ or $3$ $H_1$-orbits $\omega$ of size $|\omega| \in \{4, 8\}$ ($\sum_{\omega \subset \operatorname{Orb}_{S_4}(c)} |\omega| = |\operatorname{Orb}_{S_4}(c)|$).
- A planar Catalan matching $\mu \in \operatorname{Cat}(p)$ on the $2p$ transition edges of $\ell$ partitions $C_r$ into $k = p + 1$ bi-colored boundary regions (or $k=1$ when $p=0$), generating a symmetric $2^k$-coloring **Kempe bag** $\beta(\ell, \mu)$ of $2^k$ labeled colorings achieved by independently flipping any subset of the $k$ regions.
- A bag $\beta$ is admissible in $B$ iff **all $2^k$** of its colorings belong to classes in $B$ (since $w(P, \mu) > 0$ in any real planar exterior forces every switched coloring in $\beta$ to exist with positive multiplicity $\ge w(P, \mu)$!).

Collecting admissible $H_1$-bag orbits $\mathcal{B}(B)$ gives the **1-shot maximal-support LP** (`solve_non_phantom_lp`, lines 701–812):
$$\max \sum_{c \in B} z_c \quad \text{s.t.} \quad |\omega|\, n_{c(\omega)} - \sum_{\beta \in \mathcal{B}(B)} m_{\omega,\beta}\, W_\beta = 0 \;\; (\forall \omega),\quad 0 \le z_c \le \min(1, n_c),\quad n \ge 0,\; W \ge 0.$$
Because convex combinations of feasible pairs $(n^{(i)}, W^{(i)})$ remain feasible, $\operatorname{alive}(B) = \{c \in B : z_c^* = 1\}$ is the **unique maximal non-phantom support** inside $B$.

**Zero-Quotient Full-$S_4$ Verification (`solve_full_labeled_s4_lp_crosscheck`, lines 898–969):** Building the un-quotiented LP explicitly over all $24|B|$ labeled colorings and all three splits $\theta \in \{1, 2, 3\}$ independently yields the **exact same** surviving set $\operatorname{alive}(B)$ on both `classic_tri_556` ($r=7$: `51 -> 46`) and `RSST #3` `2.126` ($r=8$: `154 -> 76`).

**Theorem 2 ($\operatorname{alive}(B)$ Is Boolean Kempe-Closed).**  
*Let $(n^*, W^*)$ be a strictly maximal-support feasible solution on $B$, with $S = \{c \in B : n_c^* > 0\} = \operatorname{alive}(B)$, and pass via $S_4$-averaging to the equivalent un-quotiented labeled LP weights $\tilde{W}_{\tilde{\beta}}^* \ge 0$. Because every region of a planar Catalan matching covers at least one ring vertex, $(\mathbb{Z}/2\mathbb{Z})^k$ acts freely on labeled colorings, so every labeled bag $\tilde{\beta}$ consists of $2^k$ distinct labeled colorings ($\tilde{m}_{\ell,\tilde{\beta}} \in \{0,1\}$). Take any $c \in S$, any color split $\theta \in \{1,2,3\}$, and any labeled coloring $\ell$ in class $c$: the $\theta$-conservation equation at $\ell$ reads $n_c^* = \sum_{\tilde{\beta} \ni \ell} \tilde{W}_{\tilde{\beta}}^* > 0$. Hence at least one planar Catalan bag $\tilde{\beta}(\ell, \mu^*)$ has $\tilde{W}_{\tilde{\beta}}^* > 0$. Every non-empty Kempe switch $\ell'$ of $\ell$ under $\mu^*$ belongs to $\tilde{\beta}(\ell, \mu^*)$, so its class $c' = [\ell']$ satisfies $n_{c'}^* \ge \tilde{W}_{\tilde{\beta}}^* > 0$, meaning $c' \in S$. Thus $S$ satisfies the existential planar Catalan matching witness on all 3 splits — i.e., $\operatorname{alive}(B)$ is boolean Kempe-closed.*

### 2.2 Anatomy of Type II Parasitic Boolean Halos (`2.126`) & Exact Integer Farkas Certificates

Why does `LP_Kempe` prune `45%–55%` of `bad` on configurations like `2.126` (`154 -> 76`) even though $\operatorname{alive}(B) \ne \emptyset$?
- On `RSST #3` (`2.126`, $r=8, m=4$): $|B| = 154$, $|\operatorname{alive}(B)| = 76$, and the pruned set $H = B \setminus \operatorname{alive}(B)$ has size **`78` (`50.65%`)**.
- Verified in `analyze_phantom_kempe.py` (lines 1748–1760): $\operatorname{alive}(B)$ is boolean Kempe-closed, whereas the `78`-class pruned set $H$ has **`max_kempe_closed_inside_phantom_only == 0`**!
- **Mechanism:** In boolean `dfast`, a phantom class $c_{\text{ph}} \in H$ survives whenever *some* Catalan matching $\mu$ sends its non-empty switches into $\operatorname{alive}(B)$, even if completing the full $2^k$-element symmetric bag $\beta(c_{\text{ph}}, \mu)$ simultaneously sends another switch outside $B$ (into $\text{Reached}(K)$), or creates an asymmetric flow imbalance across the three color splits. Boolean `dfast` allows one-way transitions $c_{\text{ph}} \to \operatorname{alive}(B)$ without requiring symmetric bag conservation; `LP_Kempe` forbids them!

Using Dual Simplex (`method="highs-ds"`) followed by exact rational reconstruction and **pure Python arbitrary-precision `int` verification** (`extract_and_verify_integer_farkas`, lines 815–895), we extracted exact integer Farkas dual vectors $y \in \mathbb{Z}^{n_{\text{orb}}}$ for all `5` phantom-pruned pool configs with $r \le 10$. Every vector satisfies in exact integer arithmetic:
$$(A_W^\top y)_\beta \ge 0 \;\; (\forall \beta),\qquad (D_n^\top y)_c \le 0 \;\; (\forall c \in \operatorname{alive}(B)),\qquad (D_n^\top y)_c \le -M < 0 \;\; (\forall c \in B \setminus \operatorname{alive}(B)).$$
Multiplying $D_n n = A_W W$ on the left by $y^\top$ yields $0 \le y^\top A_W W = y^\top D_n n \le -M \sum_{c \in B \setminus \operatorname{alive}(B)} n_c \le 0$, giving a **deductive, floating-point-free proof** that $n_c = 0$ for every phantom class:

| Pool ID | Config Name | Ring $r$ | $H_1$-Orbits $n_{\text{orb}}$ | Admissible Bags $|\mathcal{B}(B)|$ | Certified Phantom Classes | Simplex `lcm` Cleared | $\|y\|_{\infty}$ (`int`) | $\min_\beta (A_W^\top y)_\beta$ | $\max_{c \in \operatorname{alive}} (D_n^\top y)_c$ | $\max_{c \in \text{phantom}} (D_n^\top y)_c$ |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **3** | `2.126` | 8 | 461 | 255 | **78** | 8 | 91 | **0** | **0** | **-8** |
| **10** | `3.1324802` | 10 | 3,221 | 1,443 | **534** | 16 | 1,962 | **0** | **0** | **-16** |
| **28** | `126.442802` | 10 | 3,023 | 1,329 | **460** | 24 | 3,207 | **0** | **0** | **-24** |
| **990** | `fw_13f30da28e` | 10 | 4,113 | 2,116 | **651** | 40 | 2,503 | **0** | **0** | **-40** |
| **1004** | `fw_d80034e607` | 10 | 4,131 | 2,081 | **655** | 232 | 16,405 | **0** | **0** | **-232** |

---

## 3. Small-Ring Configuration Reducibility Census ($r = 6..11$, Task 3)

### 3.1 Summary Across All Four Benchmark Suites

| Benchmark Suite | Ring Range | Configs Tested | Direct `bad > 0 -> D` Upgrades | Irred `-> C` Upgrades | Configs with `phantom_pruned > 0` | Contraction Size / `C_merge -> C` Upgrades |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **Non-D Pool Configs ($r \le 10$)** | $8..10$ | **25** | **0** | — (all C/C_merge) | **5 / 25 (`20.0%`)** | **`5 / 5` (`100%`) upgrade $\|X\|: 4 \to 2$, `ring_merges = 0`** (`3/3` RSST `C_merge` + `2/2` `fw_*`) |
| **Non-D Pool Configs ($r = 11$)** | $11$ | **71** | **0** | — (all C/C_merge) | **30 / 71 (`42.25%`)** | **`7` upgrade $\|X\|: 4 \to 2$, `ring_merges = 0`** (`4/5` RSST `C_merge` + `3/3` large-pruned `fw_*`) |
| **Classic Small Irreducible Clusters** | $6..8$ | **11** | **0** | **0** | **2 / 11 (`18.18%`)** (`tri_556`: `51->46`, `path_655`: `196->194`) | `0` |
| **1-Vertex-Deleted Boundary Subconfigs** | $6..9$ | **52** | **0** | **0** | **31 / 52 (`59.62%`)** | **`4` improve contraction size** (e.g., `nl0004_r8` subconfig `154->76`, `nl0008_r9` `450->193`) |

*(Complexity & scope note on `id=493` `flip2`: in `pool_configs.json`, `id=493` (`flip2_563_b1`) has ring size $r = 14$ with $|\mathcal{C}_{14}| = 199,291$ and $|B| = 84,096$, which exceeds the $r \le 11$ Catalan-bag LP window $|\mathcal{B}_{11}| = 36,487$; on the smallest non-D `flip2` config `id=241` (`flip2_599_b1`, $r=11$), $|B| = 289$ is already C-reducible with $|X|=1$.)*

### 3.2 Why Direct D-Upgrades Equal Zero (`0 / 159`)

For every small irreducible cluster (`W_6`, `5-5`, `5-5-5`, `5-6`, `5-5-6`, `path_555`, `5-7`, `6-6`, `path_565`, `path_655`, `tri_566`) and every non-D pool config with $r \le 11$, there exists at least one **genuinely realizable** 5-connected planar triangulation $G = K \cup G_{\text{ext}}$ (for instance, completing `5-5` or `5-5-5` into the 12-vertex icosahedron, or completing a C-reducible cluster $K$ with a small valid planar exterior where 4-colorability requires changing the interior via contraction $X$ rather than Kempe-switching a fixed exterior). Because $G_{\text{ext}}$ is an actual planar graph whose extension vector $n_{G_{\text{ext}}} \ge 0$ satisfies `LP_Kempe` and $T_{\text{null}}^{(r)} n_{G_{\text{ext}}} = 0$, any ring coloring $c \in \operatorname{supp}(n_{G_{\text{ext}}}) \setminus \operatorname{Reached}(K)$ is guaranteed to survive in $\operatorname{alive}(B)$. Thus `LP_Kempe` + Tutte identities **cannot** turn a genuinely non-D-reducible configuration into D-reducible; instead, they strip away the unphysical parasitic halo $B \setminus \operatorname{alive}(B)$ surrounding $\operatorname{alive}(B)$.

### 3.3 Complete Table of All `12` `work/kc`-Verified $|X|=4 \to |X|=2$, `ring_merges = 0` Upgrades

In standard RSST / Gonthier / `active_588` reducibility, `C_merge` configurations are the hardest small-ring configurations: no 1-, 2-, or 3-edge contraction works against the boolean `dfast` bad set $B$, forcing a 4-edge contraction $X$ (`|X|=4`) touching 4 ring vertices (`ring_merges = 2`) that requires a special triad-dominator condition (`gonthier=True`) to avoid creating a separating cycle in $G / X$.

Once `LP_Kempe` removes the phantom halo $B \setminus \operatorname{alive}(B)$, **7 out of 8 (`87.5%`) of all $r \le 11$ `C_merge` configurations in `RSST 633` and `active_588.txt` (including `3 / 3 = 100%` for $r \le 10$)** — plus all `5` external $|X|=4$ triad `fw_*` configurations — immediately admit **4 distinct size-2 contractions (`|X| = 2`, `ring_merges = 0`)**! Every single upgraded contraction was passed directly to `work/kc -C2 -x` (`analyze_phantom_kempe.py`, lines 1716–1740), confirming `adm=yes` (`0` structural/separating-triangle violations) and confirming that **100% of the boolean `leftover` colorings reported by `kc -C2` lie in the Farkas-certified phantom halo $B \setminus \operatorname{alive}(B)$**:

| ID | Name | In `RSST` / `588` | $r$ | $m$ | Orig Kind | Original 4-Edge Contraction `orig_X` | `dfast` `bad` | `LP` `alive` | Phantom Pruned (`%`) | Upgraded 2-Edge `X` (`ring_merges = 0`) | `ring_touch` | `kc -C2` `adm=yes` | `kc` Boolean Leftover (100% Phantom) |
| :---: | :--- | :---: | :---: | :---: | :---: | :--- | :---: | :---: | :---: | :--- | :---: | :---: | :---: |
| **3** | `2.126` | **Yes / Yes** | 8 | 4 | `C_merge` | `R0-I0,R2-I0,R4-I2,R6-I2` | 154 | **76** | **78 (`50.65%`)** | **`R2-I1,R0-I3`** | 2 | **PASS** | 16 |
| **10** | `3.1324802` | **Yes / Yes** | 10 | 7 | `C_merge` | `R0-I4,R4-I3,R6-I3,R8-I4` | 1,074 | **540** | **534 (`49.72%`)** | **`R0-I0,R6-I6`** | 2 | **PASS** | 88 |
| **28** | `126.442802` | **Yes / Yes** | 10 | 7 | `C_merge` | `R0-I0,R6-I0,R2-I2,R4-I2` | 1,008 | **548** | **460 (`45.63%`)** | **`R0-I1,R4-I3`** | 2 | **PASS** | 60 |
| **14** | `3.1324806` | **Yes / Yes** | 11 | 7 | `C_merge` | `R0-I4,R5-I3,R7-I3,R9-I4` | 3,707 | **1,683** | **2,024 (`54.60%`)** | **`R0-I0,R7-I6`** | 2 | **PASS** | 212 |
| **38** | `122.1324802` | **Yes / Yes** | 11 | 7 | `C_merge` | `R0-I5,R5-I4,R7-I4,R9-I5` | 3,830 | **1,779** | **2,051 (`53.55%`)** | **`R0-I0,R7-I6`** | 2 | **PASS** | 204 |
| **39** | `126.1306802` | **Yes / Yes** | 11 | 7 | `C_merge` | `R0-I0,R6-I0,R2-I2,R4-I2` | 3,680 | **1,887** | **1,793 (`48.72%`)** | **`R0-I1,R4-I3`** | 2 | **PASS** | 181 |
| **329** | `7322.453720` | **Yes / Yes** | 11 | 7 | `C_merge` | `R0-I0,R5-I0,R7-I5,R9-I5` | 3,855 | **2,069** | **1,786 (`46.33%`)** | **`R5-I4,R0-I6`** | 2 | **PASS** | 164 |
| **990** | `fw_13f30da28e` | No / No | 10 | 6 | `C` ($\|X\|=4$) | `I0-I2,I4-I5,R8-I2,R6-I5` | 1,371 | **720** | **651 (`47.48%`)** | **`I0-I3,R6-I1`** | **1** | **PASS** | 88 |
| **997** | `fw_24d9aaa2af` | No / No | 11 | 7 | `C` ($\|X\|=4$) | `I0-I2,I4-I6,R9-I2,R7-I6` | 3,898 | **2,180** | **1,718 (`44.07%`)** | **`I0-I3,R7-I1`** | **1** | **PASS** | 176 |
| **1004** | `fw_d80034e607` | No / No | 10 | 6 | `C` ($\|X\|=4$) | `I0-I2,I4-I5,R3-I2,R8-I5` | 1,377 | **722** | **655 (`47.57%`)** | **`I0-I1,I3-I4`** | **0** | **PASS** | 88 |
| **1012** | `fw_7451c9538d` | No / No | 11 | 7 | `C` ($\|X\|=4$) | `I0-I2,I4-I6,R3-I2,R9-I6` | 3,919 | **2,208** | **1,711 (`43.66%`)** | **`I0-I1,I3-I4`** | **0** | **PASS** | 176 |
| **1054** | `fw_e2600ad790` | No / No | 11 | 7 | `C` ($\|X\|=4$) | `I0-I3,I1-I3,I5-I6,R9-I6` | 4,058 | **2,184** | **1,874 (`46.18%`)** | **`I0-I2,I1-I4`** | **0** | **PASS** | 148 |

*(Why the single remaining $r=11$ `C_merge` config `id=115` `128.136` does not prune: `128.136` uses a connected 4-edge tree `I0-I3,R0-I0,R2-I0,R9-I3` merging 3 ring vertices into one component, whereas all 7 upgraded `C_merge` configs use two disjoint 2-edge cherry contractions $\{R_a\text{-}I_u, R_b\text{-}I_u\} \cup \{R_c\text{-}I_v, R_d\text{-}I_v\}$; on `128.136`, all `2,020` bad classes remain `LP_Kempe`-alive.)*

Notice especially `id=1004, 1012, 1054`: under boolean `dfast`, they required 4-edge ring-touching triad contractions (`gonthier=True`), whereas after non-phantom pruning they reduce via **2 disjoint purely interior edges (`ring_touch = 0`, `ring_merges = 0`)**, never touching the ring $R$ at all!

---

## 4. Behavioral Negative Controls & Perturbation Audits (Task 4)

Every negative control was designed with an explicit **break/relaxation check** verifying that the test fails immediately when the underlying mathematical invariant is perturbed or relaxed (`analyze_phantom_kempe.py`, lines 1898–2191):

1. **`NC1` — Zero False Rejections on Held-Out Strictly 5-Connected Planar Exteriors (`PASS`):**
   - Tested **`582` held-out strictly 5-connected planar exteriors** (`256` on $r=6$, `138` on $r=7$, `122` on $r=8$, `66` on $r=9$, harvested from `80` held-out random 5-connected spheres disjoint from discovery).
   - **Exact Integer Tutte Identities:** **`0 / 582` false rejections** (`T_null^(r) @ n == 0` in exact Python `int` arithmetic across all `16, 55, 183, 588` equations).
   - **`LP_Kempe` Support Preservation:** Tested `80` held-out supports (`20` per ring $r = 6..9$); **`0` classes falsely pruned** (`alive(S(G_ext)) == S(G_ext)` in `80 / 80` cases).
   - **Behavioral Break Check:** Perturbing a single entry `n[-1] -> n[-1] + 1` on each held-out exterior is caught and rejected in **`582 / 582` (`100%`)** of cases.

2. **`NC2` — 100% Detection of Non-Planar 4-Colorable Exteriors, Including Chordless $\deg_{\text{int}} \ge 5$ Interior-$K_{3,3}$ (`PASS`):**
   - Constructed **`16` 4-colorable non-planar exteriors** across $r = 6, 7, 8, 9$ (`2` cyclic shifts $\times$ `2` families):
     - **Family A (`K33_ring_crossing`):** $K_{3,3}$ embedded with crossing chords on 6 ring vertices + ear triangulation along $R$.
     - **Family B (`chordless_deg5_int_K33`):** **Zero chords on $R$** and **every interior vertex of degree $6 \ge 5$**, formed by placing $K_{3,3}$ entirely on 6 interior vertices $u_0,\dots,u_5$ and joining each $u_j$ to 3 consecutive ring vertices! This guarantees rejection comes strictly from **non-planarity**, not from ring chords or low degree.
   - **Results:** **`16 / 16` (`100%`)** violate $T_{\text{null}}^{(r)} n = 0$ (`9–13/16` eqs at $r=6$, `16–40/55` at $r=7$, `95–158/183` at $r=8$, `253–496/588` at $r=9$) AND **`16 / 16` (`100%`)** are rejected as infeasible by the planar Catalan `LP_Kempe` (`D_n n = A_W W, W >= 0`).
   - **Behavioral Relaxation Control:** When the Catalan non-crossing restriction on $r=6$ is relaxed to allow arbitrary non-planar component partitions of same-parity boundary arcs (`lines 2039–2105`), LP feasibility flips from `False` to **`True` on both `K33_ring_crossing` and `chordless_deg5_int_K33`**, proving that `LP_Kempe` specifically detects Jordan-curve planarity of Kempe chains!

3. **`NC3` — Exact Cross-Check Against `dfast`, `studio15/cfast`, and `work/kc` (`PASS`):**
   - Tested **`40` diverse pool configurations** spanning $r = 6..11$ and all three reducibility types (`D`, `C`, `C_merge`) against all three compiled C/C++ reference binaries (`dfast`, `studio15/cfast`, `work/kc`).
   - **Results:** **`0 / 40` mismatches** on `classes`, `ext`, `reached`, `bad`, `D`, AND exact Jacobi level-synchronous `depth` (`dfast` & `cfast`), plus **`12 / 12` `adm=yes`** verifications in `work/kc -C2 -x` on all upgraded $|X|=2$ contractions.
   - **Behavioral Break Check:** Dropping the third color split (`allowed_splits=(1,2)` instead of `(1,2,3)`) immediately triggers **`36 / 40` mismatches** against `dfast`.
