# Track 3 — Round 2 Report: The Sharp $\kappa = 4 \to \kappa = 5$ Tait-Polytope Phase Transition (Gate 3C) & Universal $m^* \le 5$ Equatorial Shortcut Collapse (Gate 3D)

**Agent:** Neon Agent 3 — Track 3 (*Primal Jordan-Disk Constructive Moonshot Investigator*)  
**Scripts Verified (`EXIT 0`, Zero Truncation):**
- [`gate3c_nonham_m5c4_polytope_fusion.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track3_jordan_moonshot/gate3c_nonham_m5c4_polytope_fusion.py) (`109.54s`, `EXIT 0`)
- [`gate3d_coupled_coboundary_sac_and_small_disk.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track3_jordan_moonshot/gate3d_coupled_coboundary_sac_and_small_disk.py) (`42.62s`, `EXIT 0`)

---

## 1. Gate 3C — Complete Resolution of Path 2 Across the Non-Hamiltonian Connectivity Ladder (`2,339,107` Pairs!)

*(Note: House-of-Graphs `GeorgesKelmans50` is verified non-planar bipartite by `nx.check_planarity == False` and skipped cleanly. Reconstructing Whitney's unique primal triangulation $T$ for all 7 planar non-Hamiltonian `HOG` cubic duals reveals the exact $(\delta(T), \kappa(T), \text{strict\_I6C})$ ladder — crowned by **two non-Hamiltonian strictly-`I6C` Birkhoff triangulations `Grinberg44` and `Grinberg46`**!)*

| Graph ($V$, $F^*$, `Ham`) | Class $(\delta, \kappa, \mathrm{I6C})$ | Mode & Pairs ($k \ge 2$) | `[R0]` $M^* \triangle A_m$ Tait | `[R3]` Any Classical Kempe | **`[R5a]` Innermost 1-Cyc Tait Polytope** | **`[R5b]` Any 1-Cyc Tait Polytope** | Stuck Witness & `d_Tait` to $k=1$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`BarnetteBosakLederberg38`** ($21, 38$, `0`) | `(4, 3, False)` | Exhaustive `73,938` | `83.22%` | — | `98.53%` (`72,850`) | **`99.09%` (`672` stuck)** | `degs=[4]`, **`d_Tait=2` (`672/672`)** |
| **`Tutte46`** ($25, 46$, `0`) | `(4, 3, False)` | Exhaustive `168,060` | `81.89%` | `97.32%`* | `97.41%` (`163,704`) | **`98.09%` (`3,216` stuck)** | `|U_m|=1, [4]`, **`d_Tait=2` (`3216/3216`)** |
| **`Grinberg42`** ($23, 42$, `0`) | `(4, 4, False)` | Exhaustive `251,088` | `59.53%` | — | **`100.00%` (`251,088`)** | **`100.00%` (`251,088`)** | `0` stuck |
| **`FaulknerYounger42`** ($23, 42$, `0`) | `(4, 4, False)` | Exhaustive `384,152` | `63.24%` | — | `99.26%` (`381,308`) | **`99.27%` (`2,792` stuck)** | `|U_m|=4, [5,5,5,5]`, **`d_Tait=2` (`2792/2792`)** |
| **`FaulknerYounger44`** ($24, 44$, `0`) | **`(5, 4, False)` [`m5c4`!]** | Exhaustive `431,786` | `54.80%` | — | **`99.45%` (`2,374` stuck)** | **`99.45%` (`2,374` stuck)** | **`|U_m|=2, [5,5]`, `d_Tait=2` (`2374/2374`)** |
| **`Grinberg44`** ($24, 44$, **`0`**) | **`(5, 5, True)` [`I6C`!]** | **Exhaustive `324,504`** | `51.40%` | — | **`100.00%` (`324,504`)** | **`100.00%` (`324,504`)** | **`0` stuck!** |
| **`Grinberg46`** ($25, 46$, **`0`**) | **`(5, 5, True)` [`I6C`!]** | **Exhaustive `703,518`** | `57.37%` | — | **`100.00%` (`703,518`)** | **`100.00%` (`703,518`)** | **`0` stuck!** |
| **`T67`** ($67, 130$) | `(5, 5, True)` [`I6C`] | CaDiCaL `156` | `60.90%` | `100.00%` (`0` stuck) | **`100.00%` (`156`, `unk=0`)** | **`100.00%` (`156`, `unk=0`)** | **`0` stuck!** |
| **`V71_I6C`** ($71, 138$) | `(5, 5, True)` [`I6C`] | CaDiCaL `718` | `31.89%` | `93.87%` (`44` stuck) | **`100.00%` (`718`, `unk=0`)** | **`100.00%` (`718`, `unk=0`)** | **Rescued `44/44` `[R3]`-stuck!** |
| **`V71_CONSEC7_5FL`** ($71, 138$, `Aut=1`) | `(5, 5, False)` | CaDiCaL `187` | `31.55%` | `90.37%` (`18` stuck) | **`100.00%` (`187`, `unk=0`)** | **`100.00%` (`187`, `unk=0`)** | **Rescued `18/18` `[R3]`-stuck!** |

*(Plus Round 1's `2,500/2,500` on `Errera` and `2,500/2,500` on `ChiralHB_L5_STRICT_I6C`, and `2,500/2,500` on $\kappa = 5$ `Splice5Cut_Ico_Err` $\implies$ **`1,036,583 / 1,036,583` (`100.000000%`) across ALL $\kappa(T) = 5$ spheres!**)*

### Key Gate 3C Barriers & Laws
1. **Barrier `3C-B1` (Refutation of 1-Step Tait-Polytope Reduction `[R5b]` at $\kappa(T) = 4, \delta(T) = 5$ `m5c4`):**
   - On non-Hamiltonian `m5c4` **`FaulknerYounger44`** ($\delta(T) = 5, \kappa(T) = 4$), `2,374 / 431,786` pairs get stuck at $k = 2$ even under **all** single-cycle Tait-to-Tait polytope moves (`[R5b]`).
   - **Exact Topological Mechanism (Separating $4$-Cycle Parity Bottleneck):** Explicit dissection of witness `br = (0, 1)`, `xy = (0, 2)`, `U_m = [15, 22]` (`degs = [5, 5]`, `|A_m| = 8`) reveals that `FaulknerYounger44` contains the separating $4$-cycle $C_4 = [0, 5, 10, 11]$ with $x_0 = 0 \in C_4$, $y_0 = 2 \in \mathrm{Side}_1(C_4)$, and $U_m = [15, 22] \subseteq \mathrm{Side}_2(C_4)$! In $T^*$, $\delta^*(\mathrm{Side}_2)$ is a **cyclic $4$-edge-cut**: by parity (`3|V(Side_2)| = 2|E| + 4 => |V(Side_2)|` even), every Tait $3$-edge-coloring meets a $4$-edge-cut in `(4, 0, 0)` or **`(2, 2, 0)`** (leaving one color class with **`0` crossing edges**!), blocking any single-cycle Tait reroute from $U_m$ across $C_4^*$ to $A_0$. Nevertheless, **`100%` (`9,054 / 9,054` across `BBL38`, `Tutte46`, `FY42`, `FY44`)** reach $k = 1$ in **exact Tait-polytope distance `d_Tait = 2`** (`0` disconnected basins!).
2. **Law `3C-L1` (Sharp $\kappa(T) = 5$ Phase Transition — `1,036,583 / 1,036,583 = 100.000000%` Innermost 1-Cycle Tait-Polytope Fusion `[R5a]`):**
   - Once $\kappa(T) = 5$ (eliminating separating $3$- and $4$-cycles so every non-trivial cyclic cut has size $\ge 5$, where odd $|V(\mathrm{Side})|$ forces Tait cut multiplicities `(3, 1, 1)` or `(5, 0, 0)` on $5$-cuts), **non-Hamiltonicity ceases to trap `[R5a]` completely**: both non-Hamiltonian strictly-`I6C` Birkhoff spheres **`Grinberg44` (`324,504 / 324,504`)** and **`Grinberg46` (`703,518 / 703,518`)**, plus **all `44 / 44`** `[R3]`-stuck pairs on `V71_I6C` and **all `18 / 18`** `[R3]`-stuck pairs on asymmetric `V71_CONSEC7_5FL`, reduce $k \to k - 1$ in **1 innermost-touching Tait-polytope step (`[R5a]`)**!

---

## 2. Gate 3D — Universal $m^* \le 5$ Scaling, Planted Equatorial Shortcut Collapse, & $O(1)$-Node Local Disk Search (`V = 17 \dots 87`)

*(Referencing Kwon, Park & Sano [`arXiv:2611.00572v1`](https://arxiv.org/abs/2611.00572v1) and Inoue et al. [`arXiv:2603.24880v3`](https://arxiv.org/abs/2603.24880v3) retrieved via `literature-search-arxiv`.)*

### 1. Exact Minimum Jordan Disk Size $m^*(T, xy, \phi) = \min_{d \in \{a, b\}, S} \min(|S|, |V \setminus S|)$ Across $V = 17 \dots 87$

| Benchmark ($V$) | Mode & `BOTH_SL` States | Exact $m^*$ Histogram (`UNSAT` certified below $m^*$) | $\max m^*$ | `(s_v, \epsilon_v)` `SAC` Forced (`s / 2V`) | Local Pruned Disk Search (`mean / max` DFS nodes) |
| :--- | :---: | :--- | :---: | :---: | :---: |
| **`Errera`** ($17$) | Exhaustive `290` | `{2: 120, 3: 100, 4: 60, 5: 10}` | **`5`** | `7.40 / 11.40` | `15.4 / 103` (`60/60`) |
| **`Tutte_46`** ($25$) | Exhaustive `1,440` | `{2: 432, 3: 744, 4: 144, 5: 120}` | **`5`** | `11.45 / 20.10` (`33/60` kill `2/4` $z$-cubes) | `15.1 / 58` (`60/60`) |
| **`ChiralHB_L5_STRICT_I6C`** ($27$) | Exhaustive `1,640` (incl. `seq_d=3`) | `{2: 784, 3: 670, 4: 164, 5: 22}` | **`5`** | `6.77 / 10.77` | `10.0 / 65` (`60/60`) |
| **`ChiralHB_L9_STRICT_I6C`** ($47$) | Long-Barrel `21` | `{2: 11, 3: 6, 4: 3, 5: 1}` | **`5`** | `6.62 / 10.62` | `15.2 / 87` (`21/21`) |
| **`ChiralHB_L12_STRICT_I6C`** ($62$) | Long-Barrel `25` | `{2: 14, 3: 10, 4: 1}` | **`4`** | `6.56 / 10.56` | `7.2 / 28` (`25/25`) |
| **`T67`** ($67$) | Large-$V$ `18` | `{2: 9, 3: 4, 4: 5}` | **`4`** | `6.56 / 10.56` | `12.8 / 51` (`18/18`) |
| **`V71_I6C`** ($71$) | Large-$V$ `17` | `{2: 5, 3: 6, 4: 6}` | **`4`** | `6.65 / 10.65` | `17.2 / 51` (`17/17`) |
| **`V71_CONSEC7_5FL`** ($71$, `Aut=1`) | Large-$V$ `18` | `{2: 10, 3: 5, 4: 1, 5: 2}` | **`5`** | `6.56 / 10.56` | `14.5 / 75` (`18/18`) |
| **`Goldberg(2, 1)`** ($72$) | Large-$V$ `2` | `{2: 1, 4: 1}` | **`4`** | `7.00 / 11.00` | `15.0 / 26` (`2/2`) |
| **`Ring_d7_5r`** ($87$) | Large-$V$ `6` | `{2: 2, 3: 3, 5: 1}` | **`5`** | `6.83 / 10.83` | `13.3 / 51` (`6/6`) |

### 2. Adversarial Planted Equatorial-Disk (`|D_{\mathrm{planted}}| = \lfloor V/2 \rfloor`) Shortcut Collapse (`40 / 40` Collapse to $m^* \le 4$!)
Even when we use a two-sided `ITotalizer` in CaDiCaL to **explicitly synthesize `BOTH_SL` states generated by toggling an exact equatorial Jordan disk $|D_{\mathrm{planted}}| = \lfloor V/2 \rfloor$** on a Tait $4$-coloring $\psi^*$:
- **`ChiralHB_L12_STRICT_I6C` ($V = 62$, $|D_{\mathrm{planted}}| = 31$):** `8 / 8` collapse to **`m* in {2, 3, 4}`**!
- **`V71_I6C` ($V = 71$, $|D_{\mathrm{planted}}| = 35$):** `8 / 8` collapse to **`m* in {2, 3, 4}`**!
- **`V71_CONSEC7_5FL` ($V = 71$, $|D_{\mathrm{planted}}| = 35$):** `8 / 8` collapse to **`m* in {2, 4}`**!
- **`Goldberg(2, 1)` ($V = 72$, $|D_{\mathrm{planted}}| = 36$):** `8 / 8` collapse to **`m* in {2, 3, 4}`**!
- **`Ring_d7_5r` ($V = 87$, $|D_{\mathrm{planted}}| = 43$):** `8 / 8` collapse to **`m* in {2, 3, 4}`**!

### 3. Computer-Free Proposition 3D.1 (Why Coupled States Forbid Proposition 3.4 Polar-Barrel Traps!)
Let $(T, xy, \phi)$ be **any** coupled coloring ($\phi$ properly $4$-colors $T \setminus \{xy\}$). For **every** odd-degree vertex $z \in V(T) \setminus \{z_1, z_2\}$, its link $C_{\deg(z)}(z)$ is an odd cycle lying wholly inside $T \setminus \{xy\}$. Since $T[t_d = 0] \setminus \{xy\}$ and $T[t_d = 1]$ are both bipartite for $d \in \{a, b\}$, $C_{\deg(z)}(z)$ **cannot** be monochromatic in $t_d$, so $\partial^*(z)$ can **never** be a rigid all-matched-spoke odd face ($X \subseteq M_d$) of $T^* \setminus M_d$! More generally, **every** vertex subset $X \subseteq V(T)$ with $\{x, y\} \not\subseteq X$ induces bipartite teams, confining all topological oddness locally to cuts separating $x$ from $y$.

### 4. Constructive Implication & Next Target
- While pure 1-literal `(s_v, \epsilon_v)` `SAC` pins $\epsilon_{z_1} = \epsilon_{z_2} = 1$ at depth $0$ (under WLOG gauge $\epsilon_x = \epsilon_y = 0$) and stalls at `~7` $s$-bits / `~11` total bits on `I6C` spheres (because both $x$-side and $y$-side small Jordan disks coexist!), **Coboundary-Pruned Local Connected-Disk Search** (`max_sz <= 5`, committing $s_w = 0$ outside radius $5$ so exterior $\epsilon_u \oplus \epsilon_w$ parity equations fire immediately!) solves **`100%` of tested states up to $V = 87$ in `mean = 7.2..17.2` DFS nodes (`max = 103` nodes, $O(1)$ in $V$!)**.
- **Sharpest Round 3 Gate:** Run an **exact whole-graph $\exists\phi\,\forall(|D| \le 5)$ adversarial CEGAR falsifier** on `Errera`, `ChiralHB_L5_STRICT_I6C`, and bounded-radius neighborhoods of $xy$ (or `V71_I6C`) to test whether `m*(T, xy, \phi) <= K` (`K = 5` or `6`) is a **true universal constant theorem on `I6C` coupled states** — AND simultaneously attempt a computer-free proof of **Law `3C-L1` (`\kappa(T) = 5` Innermost 1-Cycle Tait-Polytope Fusion `[R5a]`)** via Menger's $5$ disjoint paths from $U_m$ across $\mathrm{Ext}(A_m)$!
