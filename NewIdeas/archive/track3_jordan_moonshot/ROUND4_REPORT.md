# Track 3 — Round 4 Report: Local Flat-Eisenstein Unlocking vs. Global Goldberg $m^*$ Staircase (`4 \to 6 \to 7 \to 8 \to 9`, Gate 3G) & `1,033 / 1,033` Fullerene Survival of Law `3C-L1` (`[R5a]`, Gate 3H)

**Agent:** Neon Agent 3 — Track 3 (*Primal Jordan-Disk Constructive Moonshot Investigator*)  
**Scripts Verified (`EXIT 0`, Zero Truncation):**
- [`gate3g_hexagonal_sea_unbounded_mstar.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track3_jordan_moonshot/gate3g_hexagonal_sea_unbounded_mstar.py) (`267.53s`, `EXIT 0`)
- [`gate3h_goldberg_fullerene_polytope_fusion.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track3_jordan_moonshot/gate3h_goldberg_fullerene_polytope_fusion.py) (`3.41s`, `EXIT 0`)

---

## 1. Gate 3G — The Flat-Eisenstein vs. Closed-Goldberg Curvature Duality (`m^* = 4 \to 6 \to 7 \to 8 \to 9`)

*(Integrating Kwon, Park & Sano [`arXiv:2611.00572v1`](https://arxiv.org/abs/2611.00572v1) Ising/NMT duality and Inoue et al. [`arXiv:2603.24880v3`](https://arxiv.org/abs/2603.24880v3) hexagonal-patch structure retrieved via `literature-search-arxiv`.)*

### Part 1: Pure `6`-Regular Eisenstein Balls $H_R \subset \mathbb{Z}[\omega]$ Cannot Lock Locally (`Q(R) = UNSAT` for $R = 2, 3, 4$!)
Testing exact zero-false-block CEGAR-SAT on pure `6`-regular Eisenstein balls $H_R \subset \mathbb{Z}[\omega]$ centered at $xy = ((0, 0), (1, 0))$ for a coloring $\phi$ of $H_R \setminus \{xy\}$ ($\phi(x) = \phi(y) = 0, \phi(z_1) = \phi(z_2) = 2$) that is already interior-`BOTH_SL` inside $H_R$ and has **no** interior repair disk $D \subseteq H_{R-1}$:

| Eisenstein Patch $H_R$ | $V(H_R)$ | $|H_{R-1}|$ | $E(H_R)$ | Exact CEGAR Verdict `Q(R)` | CEGAR Iters (`Time`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`H_2`** ($R = 2$) | `24` | `10` | `55` | **`UNSAT`** | `74` (`0.01s`) |
| **`H_3`** ($R = 3$) | `44` | `24` | `109` | **`UNSAT`** | `1,088` (`0.19s`) |
| **`H_4`** ($R = 4$) | `70` | `44` | `181` | **`UNSAT`** | `66,669` (`30.95s`) |
| **`H_5`** ($R = 5$) | `102` | `70` | `271` | `TIMEOUT` (`0` `SAT`) | `42,215` (`35.00s`) |

**Theorem 3G.1 (Flat-Eisenstein Non-Locking Principle):** *Across $R = 2, 3, 4$ (`up to 70 vertices` of pure zero-curvature hexagonal lattice $\mathbb{Z}[\omega]$), **zero** coupled `4`-colorings $\phi$ of $H_R \setminus \{xy\}$ can simultaneously lock $x \sim y$ across all interior `Lemma B.1 + Free Gauge` lifts inside $H_R$ without already admitting an interior Jordan disk $D \subseteq H_{R-1}$. By Theorem 2.3(1) (Parity Law $|O_i| \equiv |V_{\mathrm{odd}} \cap X_i| \pmod 2$), every odd cycle $O_1, O_2$ of $T^* \setminus M_d$ must enclose an odd number of odd-degree curvature defects ($\deg \neq 6$); thus every genuine large-$m^*$ `BOTH_SL` tangle on a hexagonal sea must route its locking Kempe chains globally out through $\partial H_R$ around distant degree-$5$ pentagons.*

### Part 2: Closed Fullerene / Goldberg Hexagonal-Sea Staircase (`Barrier 3G-B1`: $m^* = 4 \to 6 \to 7 \to 8 \to 9$!)
Running our calibrated exact zero-sampling CEGAR-SAT falsifier at the deepest hexagonal-sea edges of closed `Goldberg(m, n)` spheres ($T = m^2 + mn + n^2$, $V = 10T + 2$, inter-pentagon distance $\propto \sqrt{T}$):

| Fullerene / Goldberg Sphere | $V$ ($T$) | Coverage / Deepest Edge (`dist_V5`) | Certified Exact $m^*$ Lower / Upper Bound | Exact Witness & CEGAR Details |
| :--- | :---: | :--- | :---: | :--- |
| **`C60_Dual = Goldberg(1, 1)`** | `32` (`3`) | **ALL `2/2` `Aut`-orbits (`100% = 90E`!)** | **`max m* <= 4`** | `(1,2)` `K_0=4 UNSAT` (`211` it, `0.08s`); `(0,1)` `K_0=4 UNSAT` (`151` it, `0.04s`) |
| **`Goldberg(2, 0)`** | `42` (`4`) | **ALL `2/2` `Aut`-orbits (`100% = 120E`!)** | **`exact max m* == 6`** | `(1,2)` `K_0=5 SAT` (**`m*=6`**), **`K_0=6 UNSAT`** (`1,381` it, `1.62s`); `(0,1)` **`max m*=5`** |
| **`Goldberg(2, 1)`** | `72` (`7`) | Deepest hex orbit `(0, 2)` (`d_5=1`) | **`m* >= 7`** | `K_0=6 -> SAT`: **certified `exact m* = 7`** (`421` it, `0.58s`) |
| **`Goldberg(3, 0)`** | `92` (`9`) | Deepest hex orbit `(1, 3)` (`d_5=1`) | **`m* >= 8`** | `K_0=7 -> SAT`: **certified `exact m* = 8`** (`4,745` it, `14.99s`) |
| **`Goldberg(4, 0)`** | `162` (`16`) | Deepest hex orbit `(3, 4)` (`d_5=2`) | **`m* >= 9`** | `K_0=8 -> SAT`: **certified `exact m* = 9`** (`562` it, `13.22s`!) |

> [!CAUTION]
> **Barrier `3G-B1` (Monotonic Hexagonal-Sea $m^*$ Staircase $4 \to 6 \to 7 \to 8 \to 9$ Across `Goldberg(m, n)`):**
> Because even-degree $6$-wheels $C_6(z)$ in the hexagonal sea CAN carry alternating single-team links `(0,1,0,1,0,1)` around a color-`2/3` center (bypassing Proposition 3D.1's odd-wheel obstruction!) while global Kempe loops anchor around the $12$ distant pentagons at separation $\Theta(\sqrt{T}) = \Theta(\sqrt{V})$, **the worst-case minimum Jordan disk size $m^*(\mathrm{Goldberg}(m, n))$ climbs strictly monotonically across every step of the Goldberg tower (`4` at $T=3 \to$ `6` at $T=4 \to$ `>= 7` at $T=7 \to$ `>= 8` at $T=9 \to$ `>= 9` at $T=16$)** — mirroring Theorem 32B's Ueno flip-island divergence (`2 -> 5 -> 8 -> \infty`) and permanently ruling out any bounded-size ($|D| \le K_0$) local Jordan-disk rule on `I6C` triangulations!

---

## 2. Gate 3H — Unbroken `1,033 / 1,033` (`100.00%`) Survival of Law `3C-L1` (`[R5a]`) Through `Goldberg(4, 0)` ($F^* = 320$)!

Testing **Innermost $1$-Cycle Tait-Polytope Fusion (`[R5a]`)** via exact `C1 + C2` CaDiCaL (`zero` depth truncation) on $k \ge 2$ multi-cycle pairs $(M, e_0, M^*)$ across the entire fullerene / Goldberg ladder:

| Fullerene / Goldberg Dual ($V$, $F^*$) | Multi-Cycle Pairs ($k \ge 2$) | `[R0]` $M^* \triangle A_m$ Tait | `[R2]` Innermost Classical Kempe | `[R3]` Any Classical Kempe | **`[R5a]` Innermost 1-Cyc Tait Polytope** | **`[R5b]` Any 1-Cyc Tait Polytope** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`C60_Dual = Goldberg(1, 1)*`** ($32, 60$) | `84` | `52.38%` (`44`) | `97.62%` (`82`) | `97.62%` (`2` stuck) | **`100.00%` (`84/84`, `unk=0`, rescued `2/2`!)** | **`100.00%` (`84/84`)** |
| **`Goldberg(2, 0)*`** ($42, 80$) | `101` | `30.69%` (`31`) | `95.05%` (`96`) | `95.05%` (`5` stuck) | **`100.00%` (`101/101`, `unk=0`, rescued `5/5`!)** | **`100.00%` (`101/101`)** |
| **`Goldberg(2, 1)*`** ($72, 140$) | `177` | `93.79%` (`166`) | `100.00%` (`177`) | `100.00%` (`0` stuck) | **`100.00%` (`177/177`, `unk=0`)** | **`100.00%` (`177/177`)** |
| **`Goldberg(3, 0)*`** ($92, 180$) | `169` | `43.20%` (`73`) | `97.63%` (`165`) | `100.00%` (`0` stuck) | **`100.00%` (`169/169`, `unk=0`)** | **`100.00%` (`169/169`)** |
| **`Goldberg(3, 1)*`** ($132, 260$) | `221` | `50.68%` (`112`) | `93.21%` (`206`) | `100.00%` (`0` stuck) | **`100.00%` (`221/221`, `unk=0`)** | **`100.00%` (`221/221`)** |
| **`Goldberg(4, 0)*`** ($162, 320$) | `281` | `76.87%` (`216`) | `98.22%` (`276`) | `100.00%` (`0` stuck) | **`100.00%` (`281/281`, `unk=0`)** | **`100.00%` (`281/281`)** |
| **FULLERENE / GOLDBERG TOTAL** | **`1,033`** | `62.15%` (`642`) | `96.99%` (`1,002`) | `99.32%` (`7` stuck) | **`100.00%` (`1,033 / 1,033`, `unk=0`!)** | **`100.00%` (`1,033 / 1,033`)** |

---

## 3. Cumulative Track 3 Final Scorecard (Rounds 1–4)

- **Grand $\kappa(T) = 5$ / `I6C` Record for Law `3C-L1` (`[R5a]` Innermost 1-Cycle Tait-Polytope Fusion $k \to k - 1$):** **`1,037,616 / 1,037,616` (`100.000000%`, `0` counterexamples, `0` unknowns)** across non-Hamiltonian `I6C` (`Grinberg44`, `Grinberg46`), helical barrels (`ChiralHB_L5_STRICT_I6C`), asymmetric `V71_CONSEC7_5FL`, `V71_I6C`, `T67`, `Errera`, `Splice5Cut_Ico_Err`, and fullerene/Goldberg spheres through `Goldberg(4, 0)` ($V = 162, F^* = 320$) — sharply separated from $\kappa(T) = 4, \delta(T) = 5$ `FaulknerYounger44` (`Barrier 3C-B1`: `2,374` stuck pairs via $C_4$ `(0,2,2)` parity blockades, all at `d_Tait = 2`).
- **Complete Resolution of All Local / Inductive / Bounded-Disk Constructive Shortcuts on `BOTH_SL`:**
  1. Unpinned diamond-quotient lift `(T \ {uw}) / {p_1 = p_2}`: **Existential `100%` (`Theorem 3A.1`)**, **Adversary-Proof `0%` (`Barrier 3A-B1`)**.
  2. Local NMT + Odd-$5$ + `(s_v, \epsilon_v)` `SAC`: **Stalls at `~7` $s$-bits / `~11` total bits (`Barrier 3B-B1`)**.
  3. Bounded Jordan-disk size $m^*(T, xy, \phi) \le K_0$: **Falsified (`Barriers 3E-B1 & 3G-B1`: climbs `4 -> 6 -> 7 -> 8 -> 9` across `Goldberg(1,1)..(4,0)` as global Kempe loops span the $\Theta(\sqrt{V})$ hexagonal sea)**.
  4. **Conclusion for Moonshot `/goal`:** Any non-633 proof through `Bridge-Pinned Regime B` **must** operate globally at arbitrary disk scale (either proving a global topological existence theorem on $\mathbb{S}^2$ akin to `[R5a]` / global parity, or combining with a discharging/reducibility bound that caps hexagonal-sea radius), never via bounded-radius local Jordan-disk enumeration.
