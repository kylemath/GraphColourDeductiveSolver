# Exploratory Research Gates Report: Waves 2, 3 & 4

> [!NOTE]
> All experiments below live strictly outside the active proof cone (`FourColor/` and `SimpleGraph/` untouched). Every numerical claim is backed by a standalone reproducible Python script in this directory reading directly from `FourColor/Discharging/DischargingData633.lean` and `FourColor/Tangles/FastTangleData633.lean`.

---

## 1. Wave 2 Gate: Sub-Exponential Representations for Reducibility (`ROBDD` vs. $\ell_1$-Sparse 2-Cone LP vs. GMP `Nat`)

Reproduced by [`gate2_robdd_lp_shootout.py`](gate2_robdd_lp_shootout.py).

### 1.1 Cyclic Edge-Difference ROBDD Compression of $S_0(K)$

Ordering the $r-1$ proper edge-difference variables $d_i = (c_i \oplus c_{i+1}) - 1 \in \{0, 1, 2\}$ cyclically around the ring yields exponential compression of the extendable set $S_0(K)$ relative to the dense $3^{r-1}$ bitmask (outperforming caterpillar-zip ordering by $2\times$–$3\times$):

| Ring size $r$ | Config | $3^{r-1}$ | $|{\rm Col}_{V_4}(C_r)|$ | Cyclic ROBDD nodes | Compression vs. $3^{r-1}$ |
|---:|:---|---:|---:|---:|---:|
| 6 | `cf_0` | 243 | 183 | 48 | **5.1×** |
| 7 | `cf_1` | 729 | 546 | 96 | **7.6×** |
| 8 | `cf_2` | 2,187 | 1,641 | 100 | **21.9×** |
| 8 | `cf_4` | 2,187 | 1,641 | 156 | **14.0×** |
| 9 | `cf_5` | 6,561 | 4,920 | 175 | **37.5×** |
| 9 | `cf_6` | 6,561 | 4,920 | 243 | **27.0×** |
| 10 | `cf_8` | 19,683 | 14,763 | 220 | **89.5×** |
| 10 | `cf_9` | 19,683 | 14,763 | 246 | **80.0×** |
| 11 | `cf_15` | 59,049 | 44,286 | 290 | **203.6×** |
| 11 | `cf_16` | 59,049 | 44,286 | 427 | **138.3×** |

Moreover, across 2-cone Kempe closure rounds (measured on `cf_5`, $r=9$), the basin ROBDD remains compact throughout all intermediate rounds (peaking at `281` nodes at round 2 before collapsing to `2` terminals).

### 1.2 $\ell_1$-Minimum 2-Cone Farkas Weights Are Dense (~50% Support)

Minimizing $\|w_1\|_1 + \|w_2\|_1$ subject to $w_1^\top q \ge 0$ ($\forall q \in \mathcal{K}_1$), $w_2^\top q \ge 0$ ($\forall q \in \mathcal{K}_2$), and $w_1 + w_2 \le -1$ on $\mathrm{Col}_{V_4}(C_r) \setminus S_0(K)$ gives dense support (~44–52% of all $2|{\rm Col}_{V_4}|$ coordinates):

| $r$ | Config | Type | 2-Cone LP Feasible | Support `nnz` / $2|{\rm Col}|$ | $\|w\|_\infty$ |
|---:|:---|:---|:---:|---:|---:|
| 6 | `cf_0` | D-cfg | `True` | `160 / 366` (43.7%) | 52.00 |
| 7 | `cf_1` | D-cfg | `True` | `513 / 1,092` (47.0%) | 62.00 |
| 8 | `cf_2` | D-cfg | `True` | `1,696 / 3,282` (51.7%) | 325.86 |
| 8 | `cf_3` | C-cfg | **`False`** | — | — |
| 9 | `cf_25` | C-cfg | **`False`** | — | — |

### 1.3 Architectural Takeaway for Lean 4's Kernel
- For **$r \le 14$**, Lean's C++ GMP `Nat` bit-parallel engine (`PureTangleKempe.lean`) processes `25,000` 64-bit limbs in native C++ assembly, beating any inductive ROBDD interpreted in Lean's WHNF reducer; the winning compression at $r \le 14$ is **single-source-of-truth unification + per-config `decide +kernel` WHNF heap isolation** (implemented on `wave2-subexp-farkas`, cutting the proof cone to **175 modules / 66,196 LOC** and capping shard RAM).
- For **$r \ge 15..16$** (where GMP `Nat` bitmasks hit `1.8 MB+` and Lean WHNF peaks at `35.8–72.0 GB` RSS), a Cyclic ROBDD / decision-diagram representation is the clear algorithmic candidate.

### 1.4 Exact Algebraic Threshold Between 1, 2, and 3 Pairings (`hi = 1` vs. `hi = 2` vs. `hi = 3`)
Why do **two** pairings (`hi = 2`, $\theta \in \{1, 2\}$) close all `633 / 633` RSST configurations (within `+1` round of `hi = 3`), whereas **one** pairing (`hi = 1`, $\theta = 1$ only) collapses completely?

- **One-Round Stabilization Theorem (`hi = 1`):** For any configuration $K$ and any single pairing $\theta \in \{1, 2, 3\}$, the single-pairing Kempe basin **stabilizes at Round 1**:
  $$\operatorname{Basin}_t^{\{\theta\}}(S_0) = \operatorname{Basin}_1^{\{\theta\}}(S_0) \quad \forall t \ge 1.$$
  *Proof.* Suppose $c \notin \operatorname{Basin}_1^{\{\theta\}}(S_0)$. Then there exists a Catalan matching $M$ for $\theta$ whose entire cube $Q_{\theta, M}(c)$ is disjoint from $S_0$. Because $Q_{\theta, M}(c)$ is an equivalence class under flipping components of $M$, every $c' \in Q_{\theta, M}(c)$ has $Q_{\theta, M}(c') = Q_{\theta, M}(c)$ disjoint from $S_0$. Hence no $c' \in Q_{\theta, M}(c)$ enters at Round 1, and by induction $Q_{\theta, M}(c) \cap \operatorname{Basin}_t^{\{\theta\}}(S_0) = \emptyset$ for all $t \ge 1$. $\square$
- **Empirical Verification (`r = 6..10`, all `34` D-configs):** Every single one of the `34 / 34` D-reducible RSST configurations at $r \le 10$ (including `cf_7`, which is 0-round Zero-Kempe reducible under the full $S_3$-symmetric partition matrix $P_8$!) stalls at Round 1 under `hi = 1`, leaving `42%–59%` of ring colorings permanently trapped (`cf_0`: `77/183`, `cf_1`: `296/546`, `cf_2`: `889/1,641`, `cf_7`: `899/1,641` unclosed; **`0 / 34` closed**).
- **Geometric Interpretation:** One pairing locks every coloring inside a fixed 2-color fiber $\pi : C_r \to \{0,1\}$ and cannot cascade; **two** pairings (`hi = 2`) cut transversally across each other's fibers (generating $V_4 = \langle \theta_1, \theta_2 \rangle$), unlocking trap cubes and driving cascades up to 116 rounds (`cf_612`).

---

## 2. Wave 3 Gate: Type-I LP-Phantoms, Pure-D Ring Widening, & Zero-Catalogue `r ≤ 14`

### 2.1 Falsification of Type-I LP-Phantoms on RSST C-Configurations
- Direct HiGHS LP tests (`gate2_robdd_lp_shootout.py`) return **infeasible (`False`)** for both `cf_3` ($r=8$, C-reducible) and `cf_25` ($r=9$, C-reducible): non-zero primal rays $X \in \operatorname{Cone}_{\mathbb{N}}(\mathcal{K}_1|_U) \cap \operatorname{Cone}_{\mathbb{N}}(\mathcal{K}_2|_U)$ exist outside $S_0(K)$.
- This independently agrees with the exhaustive exact-integer audit across all `131 / 131` RSST C-configurations at $8 \le r \le 12$ (`0 / 131` LP-phantom upgrades).

### 2.2 Ring-Widening vs. Curvature Density & Algorithmic C-Reduction
- Absorbing a single degree-5 collar vertex onto `cf_3` ($r=8, m=4, \kappa=2 \to r=8, m=5, \kappa=3$, raising $\kappa/r$ from `0.250` to `0.375`) upgrades it immediately to **Pure 2-Cone D-reducible** (5 rounds).
- However, under unchanged `schemas35`, 2-ring collar sites retain open `deg >= 9` domains on ~3% of words (`d = 6`: 45 / 1,505 words), preventing pure collar absorption without rewriting the discharging rules.
- Conversely, **staying strictly at $r \le 14$** with online `synthDProg` + algorithmic `≤ 4`-edge forest `synthAutoCReducer` (tested below in Section 2.3) eliminates hardcoded configurations cleanly without crossing the $r = 15..16$ WHNF heap wall.

### 2.3 Online Zero-Catalogue `auto_c_4` Audit (`r ≤ 14`)
- Under unchanged `schemas35` (`66` oriented rules) and `0` hardcoded configurations:
  - The `249` Pure-D configurations alone close **`36,146 / 39,235` (`92.13%`)** of all canonical link words — including **`100%` of `d = 5, 11, 12, 13, 14`**, with all `3,089` remaining words confined to `d ∈ {6, 7, 8, 9, 10}`.
  - Adding online algorithmic `≤ 4`-edge forest contraction discovery (`auto_c_4`, `max_r = 14`) closes **`100.00%`** of `d = 5` (`377 / 377` in `0.00s`, `2` synthesized patches) and **`100.00%`** of `d = 6` (`1,505 / 1,505` in `0.42s`, `17` synthesized patches, `26` learned embeddings), while `d = 7..10` in pure Python becomes bottlenecked on 4-edge forest searches over `r = 14` near-triangulations (pointing to compiled/C or `≤ 2`-edge prioritized pruning for full `d = 7..10` sweep).

---

## 3. Wave 4 Gate 4.1: Quadratic `Sym²(col(P_r))` Rank & Degree-2 SoS / Moment-Matrix Test

Reproduced by [`gate4_sym2_sos.py`](gate4_sym2_sos.py).

### 3.1 Full-Rank Falsification of Quadratic Planar-Exterior Equalities at $r = 6$ and $r = 7$

| Ring size $r$ | $|{\rm Col}_{V_4}|$ | $|{\rm Orbits}_{S_3}|$ | $\operatorname{rank}(P_r)$ | $\dim(\operatorname{Sym}^2(\operatorname{col} P_r))$ | Distinct planar exteriors | Measured $\operatorname{Sym}^2$ rank | Min singular value |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 183 | 31 | 15 | 120 | 1,751 | **`120 / 120` (FULL)** | `0.125039` |
| 7 | 546 | 91 | 36 | 666 | 4,089 | **`666 / 666` (FULL)** | `0.021993` |

**Conclusion:** There exist **zero nontrivial quadratic equalities** ($X^\top Q X = 0$) satisfied by all planar exterior count vectors in $\operatorname{col}(P_r)$ at $r = 6$ or $r = 7$.

### 3.2 Degree-2 SoS / Moment-Matrix Test on Birkhoff's Diamond (`cf_0`, $r = 6$)
- Birkhoff's Diamond has a unique 1-dimensional nonnegative ghost $g_6 \in \operatorname{col}(P_6)$ supported on `14 / 31` $S_3$-orbits outside $S_0(\texttt{cf\_0})$.
- Both linear cone membership ($g_6 \in \operatorname{conv\_cone}(E_6)$) and degree-2 moment cone membership ($g_6 g_6^\top \in \operatorname{conv\_cone}(\{X X^\top : X \in E_6\})$) are **`False`**.
- However, any separating symmetric quadratic form $Q$ ($X^\top Q X \ge 0$ on $E_6$, $g_6^\top Q g_6 < 0$) is **strictly indefinite** (spectrum: 1 positive, 1 negative eigenvalue, $\pm 7.246$). No pure PSD quadratic form $Q \succeq 0$ can ever kill $g_6$ (since $g_6^\top Q g_6 \ge 0$ unconditionally); the indefinite separating form merely lifts linear / 2-cone Farkas separation via nonnegativity $X \ge 0$.

---

## 4. Wave 4 Gate 4.2: Euler Curvature $\kappa(K)$ & Goldberg Fullerene $\mathbb{Z}_3$-Holonomy

Reproduced by [`gate4_curvature_holonomy.py`](gate4_curvature_holonomy.py).

### 4.1 Discrete Gauss–Bonnet Curvature $\kappa(K) = \sum_{v \in \mathrm{int}(K)} (6 - \deg v)$ Governs 2-Cone D-Reducibility Across All 633 RSST Configurations

| Interior curvature $\kappa(K)$ | D-reducible | C-reducible | % Pure 2-Cone D | Mean ring size $r$ |
|---:|---:|---:|---:|---:|
| 0 | 0 | 6 | **0.0%** | 13.83 |
| 1 | 31 | 218 | **12.4%** | 13.19 |
| 2 | 127 | 96 | **57.0%** | 11.98 |
| 3 | 32 | 49 | **39.5%** | 12.21 |
| 4 | 44 | 15 | **74.6%** | 11.58 |
| 5 | 14 | 0 | **100.0%** | 10.50 |
| 6 | 1 | 0 | **100.0%** | 8.00 |

- **Mean curvature density $\kappa(K)/r$:**
  - Pure 2-Cone D-reducible (`249` configs): **`0.2225`** ($\sigma = 0.1159$)
  - C-reducible (`384` configs): **`0.1291`** ($\sigma = 0.0757$)
- Every single flat-curvature RSST configuration ($\kappa = 0$, `0/6`) requires a C-contraction, whereas every high-curvature configuration ($\kappa \ge 5$, `15/15`) closes via Pure 2-Cone D-reducibility without C-contraction.

### 4.2 Heawood $\mathbb{Z}_3$-Holonomy Defect Pairing on Goldberg Triangulations
Every 4-coloring of a spherical triangulation induces a Heawood face orientation $\sigma_f \in \{+1, -1\}$ satisfying $\sum_{f \ni v} \sigma_f \equiv 0 \pmod 3$ at every vertex $v$. Flat $\deg 6$ vertices naturally carry zero holonomy ($3+ / 3-$, sum $= 0$), whereas each of the 12 $\deg 5$ Euler curvature defects must carry a non-zero $\mathbb{Z}_3$ vortex charge $q_v = \frac{1}{3}\sum_{f \ni v} \sigma_f \in \{+1, -1\}$:

- **`G(1,0)` Icosahedron** ($V = 12$ all $\deg 5$, $F = 20$): Exhaustive enumeration over all $2^{20}$ orientations yields exactly **`20`** Heawood solutions ($= 480 / 24$), **100%** polarized at `(0, 12)` (`10` solutions) or `(12, 0)` (`10` solutions) — four vertex-disjoint monochromatic triangles covering all 12 vertices.
- **`G(2,0)` Loop-Subdivided Icosahedron** ($V = 42$: `12` $\deg 5$ + `30` $\deg 6$, $F = 80$): Across **`200`** randomized proper 4-colorings (100% Heawood mod-3 conservation verified):
  - **`82.9%`** (`4,976 / 6,000`) of flat $\deg 6$ vertices carry exact zero holonomy ($3+ / 3-$).
  - The 12 $\deg 5$ curvature vortices strongly pair toward global charge neutrality: mode at **`(6, 6)`** (`67 / 200`), flanked by `(7, 5)` (`41 / 200`) and `(5, 7)` (`35 / 200`), with extreme polarizations `(0, 12)`/`(12, 0)` dropping to `4 / 200` (`2%`).
