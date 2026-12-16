# Strategic Plan & Active Research Roadmap (`PLAN.md`)

> **Last Updated:** `16 Dec 2026` (`(N, R)` Pareto Tradeoff Frontier, `R_RSST = 30` Positive Interval-Rule Record, `N = 579 / 580` DEC 2-Hop Endpoints, `Main583.lean`, Continuous `u ∈ (0, 2)` VCA & Full-Span `80D` Conical 5-Cut Positivity, `14` Zero-Import Lean 4 Modules / `594` Pure-Kernel Theorems, and Upgraded Papers 1 & 6). Read [`GUIDE.md`](GUIDE.md) and [`STATUS.md`](STATUS.md) first, and always check [`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md) before proposing an attack.

---

## 1. Mission & Operating Principles

Our overarching goal is **AI-assisted, computer-verified, human-interpretable Four-Colour mathematics**: pairing zero-trust formal verification (Lean 4 pure kernel, `0 sorry`, `0 native_decide`, `0` custom axioms, and zero-float exact $\mathbb{Z}$ certificates) with genuine conceptual compression that mathematicians can read and build on.

**Operating Discipline:**
- **Fast iterations over multi-hour waits:** Design experiments that return decisive signal in seconds to ~15 minutes locally (or bounded SLURM arrays on `vulcan.alliancecan.ca`). Kill stalled probes early and pivot rather than waiting hours.
- **Compress-then-reabstract:** Follow [`INTERPRETABILITY_CONTRACT.md`](NewIdeas/active_spine/INTERPRETABILITY_CONTRACT.md) and verify `python3 NewIdeas/active_spine/audit_human_interpretability.py` (`EXIT 0`) before locking any new theorem or manuscript update.
- **Zero-trust verification:** Never trust floating-point LP/eigenvalue output or unverified prose — every claim must be backed by exact $\mathbb{Z}/\mathbb{Q}$ arithmetic or standalone pure-kernel Lean 4 `#print axioms`.

---

## 2. What Is Complete & Submission-Ready (`6` Papers + `14` Zero-Import Lean Modules / `594` Pure-Kernel Theorems)

All six companion manuscripts in [`NewIdeas/active_spine/manuscripts/`](NewIdeas/active_spine/manuscripts/README.md) are compiled, cross-cited, `0` `[pending]`, `0` body lists, and backed by reproducible zero-trust verifiers:

1. **Main Baseline (`FourColor/` + `SimpleGraph/`):** Unconditional `633`-config Lean 4 4CT (`175`-module core cone) + promoted `FourColor/ZeroKempe/` (`95` audited kernel footprints via `referee_kit/run_kernel_audit.sh`, `EXIT 0`).
2. **Paper 1 (`paper1_584_lean4/`, `16 pp.`):** Pure-kernel **`584`**-config pure-RSST and **`583`**-config bundled Lean 4 proofs (`Main584.lean` & `Main583.lean`, `6/6` gates `EXIT 0`), complete `(N, R)` reducer-vs-discharging Pareto frontier from DEC 2-hop **`N = 579`** (`R = 473`, pure-RSST **`N = 580`** at `R = 447`, 5-gate **`N = 582`** and pure-RSST **`N = 583`**) down to **`R_RSST = 30`** strictly positive degree-interval rules (`57` oriented interval rules < RSST's `32` / `60`; `33` fixed-degree schemas / `62` parts, `5/5` referee gates `EXIT 0`, sharp `L_0`-MILP optimum), `28.44×` vertical simplicial-ear factorization (`Course2HumanProofClosure.lean`, `36` zero-import theorems), and `288`-sphere `I6C` packing lower bounds ($N^* \ge 11$).
3. **Paper 2 (`paper2_g132_zero_kempe_wall/`):** Sharp degree-14 static Zero-Kempe (`PlanarSpanFarkas`) impossibility wall on `G132` (`51` promoted Lean theorems in `FourColor/ZeroKempe/`) + universal `24/24` IPR fullerene 2-ball theorem.
4. **Paper 3 (`paper3_steinberger_r14/`):** Exact `{5, 6, 7}` contraction-free (`0`-C) $r \le 14$ unavoidability (`1,821` MILP-optimal configs — `1,001` below Steinberger 2010), sharp $r = 13 \to 14$ phase transition, `464`-tile pure-edge Farkas barrier, `147,663`-tile clamped interior $I$ ($B_{F7} = \omega = 0$), unconditional $d \ge 10$ closure, `53` exact-$\mathbb{Z}$ free-`al` DW EPs (`z_pure = 0.0` across `169,509` shells), `23`-theorem `0`-C Lean 4 spine, and PAICE/Vulcan stress-testing of the intrinsic $3^{10}\text{--}3^{16}$ two-ring fan barrier.
5. **Paper 4 (`paper4_tait_moduli_and_quantum_snark/`):** Universal $C_p$ Euler localization, complete chiral classification of $\mathcal{M}_{\mathbb{C}}(\mathrm{Dodecahedron})$ refuting Zhuang's planar odd-cohomology conjecture, and girth-5 quantum-colorable snark $S_{70}$ (`18` zero-import Lean 4 theorems, `EXIT 0`).
6. **Paper 5 (`paper5_barnatan_sln_bernstein/`):** Bar-Natan $\mathfrak{sl}(N)$ $[0, 1/4]$-Bernstein excess (`b_1 > 0` unconditional), sharp `Tube4` BKW limit at $N = 2^-$, and Stiefel–Whitney $w_1$ separation of $\mathfrak{so}(N)$ ($J_{84}^*$ breakdown) vs. symplectic $\mathfrak{sp}(2 + u)$ (`10` zero-import Lean 4 theorems, `EXIT 0`).
7. **Paper 6 (`paper6_sp2u_hilbert_positivity/`, `27 pp.`):** Global $S_4/S_5$ symplectic reflection positivity ($k \le 5, \forall u > 0$), sharp $k^* = 6$ Deligne–Weyl Wallach threshold ($u_k^* = 2\lfloor k/2 \rfloor - 2$, full `6,202`-dim $k = 8$ on Vulcan), exact constant `130 = 115 + 15` $S_6$-Schur Pfaffian splitting, `185.9M`-tangle Vulcan L40S `0`-violation audit, unconditional all-vertex `I6C` $b_2(T^*) \ge 228 > 0$ + all-genus conservation law, all-depth $k = 6$ `Hex33_s` equator duality + Stinespring $\mathcal{W}_{80} \oplus_\perp \mathcal{K}_{50}$ split + **single-box continuous $u \in (0, 2)$ VCA pullback positivity (`108/108` pairs) & full-span `80/80`-dim conical 5-cut copositivity (`1,065,024 / 1,065,024` > 0)** + Kempe-core snark bridge + disjoint 3-tower positivity (`53/1565` limit) + **all-$u \in [0, \infty)$ non-commuting $C_6$ cross-pairings** + **unsymmetrized $\mathbb{R}^{130}$ all-36-operator asymmetric Tait cone (`#Tait > 0`)**, and universal 130D no-go theorems (`92` headline theorems across `8` zero-import Lean 4 modules including `K6Hex33GlobalPositivity.lean`, `EXIT 0`).
8. **Erdős Coloring Frontiers (`NewIdeas/active_spine/erdos_coloring_frontiers/`):** Isolated companion package resolving Steiner Open Problem 1.5 for all $k \ge 4$ (`SteinerProblem15AllK.lean`), shattering Property B lower bounds $m(6) \ge 65$ (`PropBLowerM6Ge65.lean`) through $m(12) \ge 4660+$, and sharpening the Rödl–Steiner $f_4(4)$ window `9×`.

---

## 3. Ranked Active Open Frontiers (Next High-Leverage Moves)

### Frontier 1 (Highest Combinatorial Impact — Paper 3 Upgrade / Sequel): Decide Steinberger $r = 14$ Outright
- **Target:** Close the remaining `1,957` low-degree ($d = 5\text{--}9$) boundary-collar words at $r \le 14$ with `0` C-configurations (`1,957 → 0`), **or** extract an exact all-degree $r = 14$ Farkas impossibility certificate proving $r \ge 15$ is forced by high-degree collars.
- **Why flat cutting planes stalled:** `z_pure = 0.0` across `169,509` shells (no dual barrier hit), but flat 2-ring shell branching splits each collar word across $3^{10}\text{--}3^{16}$ outer fan leaves (`95.7%` repeat 1-ring cuts).
- **Next concrete fast step:** Build a standalone C++ **cyclic 2-ring fan automaton DP separator** around the center spoke cycle (lifting Karp's 5-gram DP to the 2-ring fan) and test it on a single open $d = 7$ collar word in `< 60s` before embedding compact dual flow constraints into the LP.

### Frontier 2 (Highest Conceptual / Non-Discharging Impact — Paper 6 Conjecture 8.2): Beyond $C_6$ & $u = 0$ at $k \ge 6$
- **Target:** Extend unsymmetrized $\mathbb{R}^{130}$ asymmetric interleaved planar positivity from $u = 0$ (`K_96` Catalan Kempe cone, proved!) into $u \in (0, 2)$, and extend the symplectic forward-cone framework to $k \ge 7$ Wallach cuts ($u_k^* = 2\lfloor k/2 \rfloor - 2$).
- **Proved obstructions to respect (do NOT retry):** Single quadratic Lyapunov cones of any signature on $\mathbb{R}^{130}$, Multi-Lorentzian S-lemma families with $R < 22 = \dim \mathcal{B}_5$, isotropic $\|A_{PP}p\|_2 \ge c_{\min}\|p\|_2$ bounds, and any closed forward-invariant cone demanding *strict* cross-pairing positivity across the `11/33` `(4,5)`-cherry seeds (`BARRIERS_CATALOG.md` #8).
- **Next concrete fast step:** Test whether a polyhedral / non-strict-boundary Kuperberg $C_2$-spider cone lifting $K_{96}$ works on `I6C`-only (`18` operators: `Pent2`, `Hex33`, `Bipent33`) at $u = 1$ in `< 60s` locally before scaling.

### Frontier 3 (Erdős Coloring Frontiers): Exact $f(5) = 3$ and $m(5) \ge 33$
- **Target:** Certify $g_5(18) = 7$ (which settles $f(5) = 3$ unconditionally) and close the remaining vertex counts for $m(5) \ge 33$ in [`erdos_coloring_frontiers/`](NewIdeas/active_spine/erdos_coloring_frontiers/README.md).

### Frontier 4 (Optional Formalization Polish): Baseline Promotions
- Optionally promote the verified `N = 584` (or `583` via `PureKernelCReducer.lean`) proof into `FourColor/` as a parallel verified spine, and formalize the intrinsic `G132Deg14ConfigOccW → TileTreeFaceWalkAnnulus` extractor for Paper 2.
