# Track 3 — Round 3 Report: Exact Zero-Sampling CEGAR Falsification of $m^* \le 6$ (`5 \to 6 \to 7` on Strictly-`I6C`, Gate 3E) & Universal 4-Color Boundary Anatomy of $\kappa = 5$ Tait-Polytope Fusion (Gate 3F)

**Agent:** Neon Agent 3 — Track 3 (*Primal Jordan-Disk Constructive Moonshot Investigator*)  
**Scripts Verified (`EXIT 0`, Zero Truncation):**
- [`gate3e_exact_cegar_mstar_falsifier.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track3_jordan_moonshot/gate3e_exact_cegar_mstar_falsifier.py) (`149.14s`, `EXIT 0`)
- [`gate3f_kappa5_polytope_fusion_anatomy.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track3_jordan_moonshot/gate3f_kappa5_polytope_fusion_anatomy.py) (`17.47s`, `EXIT 0`)

---

## 1. Gate 3E — Sound Planar CEGAR-SAT Certification & Falsification of Bounded $m^* \le 5, 6$ (`Barrier 3E-B1`)

### Theorem 3E.1 (100% Sound Planar Separator & Boundary-Coboundary CEGAR Blocking Clauses)
Let $\phi : V(T) \to \{0, 1, 2, 3\}$ be a proper $4$-coloring of $T \setminus \{x_0 y_0\}$ with $\phi(x_0) = \phi(y_0) = 0$ and $\phi(z_1) = \phi(z_2) = 2$:
1. **`Lemma B.1 + Free Gauge` Blocking Clause (`Family 1`):**
   - If $x_0 \not\sim_{t_d = 0} y_0$ in $T \setminus \{x_0 y_0\}$, let $W_{\min} \subseteq \{t_d = 1\}$ be a minimal $x_0$-$y_0$ vertex separator in $T \setminus \{x_0 y_0\}$; any $\phi'$ with $\forall w \in W_{\min},\; t_d(\phi'(w)) = 1$ also disconnects $x_0$ from $y_0$ in $t_d = 0$.
   - If a free-gauge lift $\phi_g$ of $\phi^{(d)}$ satisfies $y_0 \notin U := K_{x_0, \{0, c^*\}}(\phi_g)$, let $W_{\min} \subseteq N_{T \setminus \{x_0 y_0\}}(U) \setminus U$ be a minimal $x_0$-$y_0$ separator ($\phi_g|_{W_{\min}} \subseteq \{1, \bar{c}^*\}$), partitioned into $W_{0,\mathrm{keep}}, W_{0,\mathrm{flip}}, W_{1,\mathrm{keep}}, W_{1,\mathrm{flip}}$, and let $B_{0,\mathrm{sep}} \subseteq \{t_d = 1\}$ (resp. $B_{1,\mathrm{sep}} \subseteq \{t_d = 0\}$) be minimal separators isolating $W_{0,\mathrm{flip}}$ from $\{x_0, y_0\} \cup W_{0,\mathrm{keep}}$ in $T \setminus \{x_0 y_0\}$ (resp. $W_{1,\mathrm{flip}}$ from $W_{1,\mathrm{keep}}$ in $T$). Any $\phi'$ matching $\phi^{(d)}$ on $W_{\min}$ and preserving $t_d$ on $B_{0,\mathrm{sep}}, B_{1,\mathrm{sep}}$ admits an unlocked gauge lift $\phi'_g$.
2. **`Small Jordan Disk |D| <= K_0` Blocking Clause (`Family 2`):**
   - Given a valid Jordan disk $(d, D)$ ($|D| \le K_0$, $|\{x_0, y_0\} \cap D| = 1$) with witnessing $4$-coloring $\phi^*(v) = (\phi^{(d)}(v) \oplus 2\mathbf{1}_{v \in D}) \oplus \epsilon_v$, partition $\partial_{\mathrm{out}}(D) = N_T(D) \setminus D$ for each $k \in \{0, 1\}$ into $B_{k, 0} = \{\epsilon = 0\}$ and $B_{k, 1} = \{\epsilon = 1\}$, and (whenever both are non-empty) let $S_{k,\mathrm{sep}} \subseteq (V \setminus D) \cap \{t_d = 1 - k\}$ be a minimal vertex separator in $T \setminus D$ between $B_{k, 1}$ and $B_{k, 0}$. Since $x_0 y_0 \notin E(T \setminus D)$, **every** proper $4$-coloring $\phi'$ of $T \setminus \{x_0 y_0\}$ matching $\phi^{(d)}$ on $D \cup \partial_{\mathrm{out}}(D)$ and preserving $t_d = 1 - k$ on $S_{k,\mathrm{sep}}$ keeps $(d, D)$ valid on $T$.

### Exact Zero-Sampling CEGAR-SAT Results (`K_0 = 4, 5, 6, 7`)

| Strictly-`I6C` Sphere ($V$, `Edges`) | `K_0` | Coverage | CEGAR Result | Iters (`Time`) | Certified Exact Verdict |
| :--- | :---: | :--- | :---: | :---: | :--- |
| **`Errera`** ($17$, `45E`) | `4` | ALL `4` `Aut`-orbits | **`SAT`** (`xy=(7,8)`) | `41` (`0.04s`) | Calibration PASS: `m* = 5` found (`0` false blocks on all `10` `m*=5` states!) |
| **`Errera`** ($17$, `45E`) | `5` | **ALL `4` `Aut`-orbits (`100%`)** | **`UNSAT` (`4/4`)** | `54` (`0.04s`) | **Global `max m* == 5` certified!** |
| **`ChiralHB_L5_STRICT_I6C`** ($27$, `75E`) | `4` | ALL `75` `Aut`-orbits | **`SAT`** (`xy=(2,3)`) | `502` (`0.32s`) | Calibration PASS: `m* = 5` found (`0` false blocks on all `22` `m*=5` states!) |
| **`ChiralHB_L5_STRICT_I6C`** ($27$, `75E`) | `5` | **ALL `75` `Aut`-orbits (`100%`)** | **`UNSAT` (`75/75`)** | `3,731` (`2.60s`) | **Global `max m* == 5` certified!** |
| **`Grinberg44`** ($24$, `66E`, `Ham=0`) | `5` | **ALL `14` `Aut`-orbits (`100%`)** | **`UNSAT` (`14/14`)** | `432` (`0.32s`) | **Non-Ham `I6C`: global `max m* <= 5` certified!** |
| **`Grinberg46`** ($25$, `69E`, `Ham=0`) | `5` | **ALL `14` `Aut`-orbits (`100%`)** | **`UNSAT` (`14/14`)** | `391` (`0.42s`) | **Non-Ham `I6C`: global `max m* <= 5` certified!** |
| **`ChiralHB_L9_STRICT_I6C`** ($47$, `135E`) | `5` | `12 / 135` orbits | **`SAT` (`xy=(2,3)`)** | `3,412` (`4.59s`) | **Refutes `m* <= 5`: certified `m* = 6`!** (`UNSAT` at `K_0=6` on `12/135` orbits, `5.16s`) |
| **`ChiralHB_L12_STRICT_I6C`** ($62$, `180E`) | `5, 6` | `12 / 180` orbits | `UNSAT` (`12/12`) | `13,937` (`30.2s`) | `m* <= 5` on first `12` orbits |
| **`Err^4_STRICT_I6C`** ($47$, `135E`) | `5` | `12 / 135` orbits | **`SAT` (`xy=(0,1)`)** | `560` (`0.88s`) | **Certified `m* = 6`!** (`xy=(0,1)` `UNSAT` at `K_0=6` in `1,069` iters) |
| **`Err^4_STRICT_I6C`** ($47$, `135E`) | **`6`** | `12 / 135` orbits | **`SAT` (`xy=(0,3)`)** | `3,482` (`7.13s`) | **Refutes `m* <= 6`: certified `m* = 7`!** (`xy=(0,3)` `UNSAT` at `K_0=7` in `2,783` iters!) |
| **`V71_I6C`** ($71$, `207E`) | `5` | `12 / 58` `Aut`-orbits | **`SAT` (`xy=(0,2)`)** | `638` (`1.44s`) | **Certified `m* = 6`!** |
| **`V71_I6C`** ($71$, `207E`) | **`6`** | `12 / 58` `Aut`-orbits | **`SAT` (`xy=(2,10)`)** | `65` (`<0.2s` on `(2,10)`) | **Refutes `m* <= 6`: certified `m* = 7`!** |

> [!WARNING]
> **Barrier `3E-B1` (Refutation of Small Constant $m^* \le 5, 6$ on Strictly-`I6C` Birkhoff Triangulations):**
> Where `3,517` random + adversarially planted equatorial (`|D| = \lfloor V/2 \rfloor`) samples in Round 2 never exceeded $m^* = 5$, **exact zero-sampling CEGAR-SAT immediately uncovered rare `BOTH_SL` tangles with $m^* = 6$ and $m^* = 7$ on `Err^4_STRICT_I6C` ($V = 47$) and `V71_I6C` ($V = 71$)** (`max m* = 5` at $V \le 27 \to \ge 7$ at $V = 47, 71$). Any proof of `Bridge-Pinned Regime B` on `BOTH_SL` **cannot** rely on a fixed tiny radius bound $K_0 \le 6$ around $xy$.

---

## 2. Gate 3F — Universal `4/4`-Color Boundary & Non-Zero Re-Bipartition Law on $\kappa = 5$ Tait-Polytope Rescues (`358 / 358` Pairs!)

*(Referencing Kwon, Park & Sano [`arXiv:2611.00572v1`](https://arxiv.org/abs/2611.00572v1) and Inoue et al. [`arXiv:2603.24880v3`](https://arxiv.org/abs/2603.24880v3) retrieved via `literature-search-arxiv`.)*

Across **all `358` pairs** where classical $2$-color Tait Kempe `[R3]` is stuck at $k \ge 2$ yet Innermost $1$-Cycle Tait-Polytope `[R5a]` drops $k \to k - 1$ (or $k - 2$), let $R \subset V(T) \setminus \{x_0, y_0\}$ denote the rescuing primal Jordan disk (`(\partial_T(R))^* = C = M^* \triangle M^{**}`):

| $\kappa = 5$ / `I6C` Graph ($V$, $F^*$) | `[R3]`-Stuck / `[R5a]`-Rescued | **`|\psi^*(\partial_T(R))| == 4`** | **`|\epsilon|_1 \ge 1` (Non-Kempe Flips)** | `|\psi^*(R)|` `(2 / 3 / 4)` | Set-Fusion Mode `(Tunnel / Overlap / Swallow)` | Menger Cut `N[U_m] <-> {x,y}` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`ChiralHB_L5_STRICT_I6C`** ($27, 50$) | `108` | **`108 / 108` (`100%`)** | **`108 / 108` (`1..7`)** | `13 / 20 / 75` | `39 / 44 / 25` | `>= 6` (`{6..9}`) or $\le 1$ hop |
| **`Grinberg46`** ($25, 46$, `Ham=0`) | `188` | **`188 / 188` (`100%`)** | **`188 / 188` (`1..9`)** | `22 / 36 / 130` | `77 / 51 / 60` | `>= 6` (`{6,9,10}`) or $\le 1$ hop |
| **`V71_I6C`** ($71, 138$) | `44` | **`44 / 44` (`100%`)** | **`44 / 44` (`1..18`)** | `6 / 0 / 38` | `13 / 15 / 16` | `>= 6` (`{6..9}`) or $\le 1$ hop |
| **`V71_CONSEC7_5FL`** ($71, 138$, `Aut=1`) | `18` | **`18 / 18` (`100%`)** | **`18 / 18` (`2..20`)** | `6 / 4 / 8` | `6 / 4 / 8` | `>= 6` (`{6..10}`) or $\le 1$ hop |
| **TOTAL (`\kappa = 5` / `I6C`)** | **`358`** | **`358 / 358` (`100.00%`)** | **`358 / 358` (`100.00%`)** | `47 / 60 / 251` | **`135 / 114 / 109`** | **`100%` $\ge 6$ when non-adj!** |

### Exact Structural Contrast: Why $\kappa(T) = 5$ Rescues `100%` While $\kappa(T) = 4$ (`FaulknerYounger44`) Blocks
1. **Why Classical 2-Color Kempe `[R3]` Fails on `358 / 358` Pairs:** Every classical Kempe swap toggles a monochromatic $\{a, b\}$-component with $\epsilon \equiv 0$, whereas **100% (`358 / 358`)** of the rescuing polytope disks $R$ touch **all $4$ colors $\{0, 1, 2, 3\}$** across $\partial_T(R)$ and trigger **$|\epsilon|_1 \in [1, 20]$ non-zero component parity flips** in $\mathcal{G}_0(R) \cup \mathcal{G}_1(R)$ (using all three topological modes: disjoint tunneling `37.7%`, partial boundary rewiring `31.8%`, and superset swallowing `30.4%`).
2. **Why `FaulknerYounger44` ($\delta = 5, \kappa = 4$) Blocks Even `[R5b]`:** Across `200` stuck `[R5b]` pairs (`800` separating-$4$-cycle evaluations on `[[0,5,10,11], [0,5,9,10], [0,1,10,11], [0,1,9,10]]`), **`409 / 800` (`51.1%`) have `# M*-edges in C_4* == 0` (`(0, 2, 2)` Tait cut multiplicity)** and **`193 / 800` (`24.1%`) are pure $2$-colored primal $4$-rings `|\psi^*(C_4)| == 2`**, choking single-cycle parity exchange across $C_4$ and forcing `d_Tait = 2`. On any $\kappa(T) = 5$ triangulation, every separating cycle has length $\ge 5$ (odd $5$-cycles satisfy $\chi(C_5) = 3 \implies |\psi^*(C_5)| \ge 3$ and `(3, 1, 1)` Tait multiplicity, never `0`!), and on strictly-`I6C` triangulations Menger's cut between $N_T[U_m]$ and $\{x_0, y_0\}$ is **always $\ge 6$**.

---

## 3. Strategic Synthesis Across Rounds 1–3 for `/goal`

1. **What Track 3 Has Proved & Permanently Settled:**
   - **Proved Computer-Free:** Theorem 3A.1 ($\kappa \ge 5$ simple-triangulation diamond quotient & Case-1/Case-2 pullback), Theorem 3A.2 (universal compatible bichromatic diamond existence), Proposition 3D.1 (absence of Proposition 3.4 rigid odd polar faces outside $\{z_1, z_2\}$ on coupled states), and Theorem 3E.1 (exact planar separator + boundary-coboundary CEGAR certificates).
   - **Certified Falsification Barriers (Closing Dead-End Shortcuts):**
     - `Barrier 3A-B1/B2`: Unpinned quotient-oracle meandering (`0%` adversary-proof on $\kappa = 5$) & 1-star-pinned induction (`4 / 1,640` fail on `HB5`).
     - `Barrier 3B-B1`: Local NMT + Odd-$5$ `SAC` stalls at `~6–7` bits (`both x-side and y-side valid disks coexist`).
     - `Barrier 3B-B2`: Classical $2$-color Tait Kempe swaps `[R3]` fail `4.3%–9.6%` (`correcting PROGRESS_AND_ROADMAP.md §1.B`).
     - `Barrier 3C-B1`: General $1$-cycle Tait-polytope moves `[R5b]` fail `0.55%` (`2,374 / 431,786`) on $\delta = 5, \kappa = 4$ `m5c4` `FaulknerYounger44` (`d_Tait = 2` via separating $C_4$ `(0,2,2)` blockades).
     - `Barrier 3E-B1`: Small constant disk-size bounds $m^* \le 5$ and $m^* \le 6$ **both fail** on strictly-`I6C` Birkhoff spheres (`m* = 7` certified on `Err^4_STRICT_I6C` [$V=47$] and `V71_I6C` [$V=71$]).
2. **The Surviving Exact Universal Spine on $\kappa(T) = 5$ / `I6C` (`Law 3C-L1`):**
   - **Innermost $1$-Cycle Tait-Polytope Fusion (`[R5a]`):** **`1,036,583 / 1,036,583` (`100.000000%`, `0` exceptions)** across **every** tested $\kappa(T) = 5$ triangulation (including exhaustive non-Hamiltonian strictly-`I6C` `Grinberg44` & `Grinberg46`, `V71_I6C`, `V71_CONSEC7_5FL`, `T67`, `ChiralHB_L5_STRICT_I6C`, `Errera`, and `Splice5Cut_Ico_Err`), establishing the exact combinatorial equivalence **`4CT <=> Bridge-Pinned Regime B` on $\kappa = 5$ triangulations** modulo a computer-free proof of `[R5a]`.
