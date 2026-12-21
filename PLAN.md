# Strategic Plan & Active Research Roadmap (`PLAN.md`)

> **Last Updated:** `21 Dec 2026` (**Phases II–VII Locked: `19` Zero-Import Lean 4 Modules / `790` Pure-Kernel Theorems / `18,455` LOC, 100% Pure-RSST `r_max ≤ 13` `{5,6,7}` Exact-`ℤ` Closure, Constructive Lean 4 Infinite-Family Quantum No-Go `χ'_q(J_{2m+1}) = 4`, Complete `dS³/ℍ²/ℝ²/𝕊²` Circle-Packing Curvature Diagram, Paper 6 `W22` Depth-22 Refutation, & Barriers `#14`–`#24`**). Read [`GUIDE.md`](GUIDE.md) and [`STATUS.md`](STATUS.md) first, and always check [`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md) before proposing an attack.

---

## 1. Mission & Operating Principles

Our overarching goal is **AI-assisted, computer-verified, human-interpretable Four-Colour mathematics**: pairing zero-trust formal verification (Lean 4 pure kernel, `0 sorry`, `0 native_decide`, `0` custom axioms, and zero-float exact $\mathbb{Z}$ certificates) with genuine conceptual compression that mathematicians can read and build on.

**Operating Discipline:**
- **Fast iterations over multi-hour waits:** Design experiments that return decisive signal in seconds to ~15 minutes locally (or bounded SLURM arrays on `vulcan.alliancecan.ca`). Kill stalled probes early and pivot rather than waiting hours.
- **Compress-then-reabstract:** Follow [`INTERPRETABILITY_CONTRACT.md`](NewIdeas/active_spine/INTERPRETABILITY_CONTRACT.md) and verify `python3 NewIdeas/active_spine/audit_human_interpretability.py` (`EXIT 0`) before locking any new theorem or manuscript update.
- **Zero-trust verification:** Never trust floating-point LP/eigenvalue output or unverified prose — every claim must be backed by exact $\mathbb{Z}/\mathbb{Q}$ arithmetic or standalone pure-kernel Lean 4 `#print axioms`.

---

## 2. What Is Complete & Submission-Ready (`6` Papers + `19` Zero-Import Lean Modules / `790` Pure-Kernel Theorems)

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

### Goal Target 1 — All-Degree `r_max ≤ 13` 4CT Closure (PAICE/Vulcan HPC)
- **Current state:** `0` open words on `d ≥ 9`; Wave 7B closed all `244/244` hot `d ∈ {7, 8}` words to `0` (`w7b_checkpoint_rules.txt`). Turnkey 16-core kit ready in `phase7_frontier_push/vulcan_alldeg_r13_kit/`.
- **Target:** Close all `39,629` canonical words (`d = 5..16`, `0` `r = 14` configs) to `0` violations, or pinpoint exact irreducible `d ∈ {5..8}` obstruction.

### Goal Target 2 — Erdős Coloring Frontiers (`g₅(18) = 7` & `m(5) ≥ 33`)
- **Current state:** `g₅(16) = 7` proved (`3 ≤ f(5) ≤ 4`); `m(5) ≥ 33` narrowed strictly to `v ∈ {21, 22, 23}` (`Permanent-Red Left-Locking` drops `v = 21` bound to `0.855`).
- **Target:** Push `g₅(17)/g₅(18) = 7` (settling `f(5) = 3`) and eliminate `v ∈ {21, 22, 23}` for `m(5) ≥ 33` (in exact `ℚ`/GMP + Lean 4 if closed!).

### Goal Target 3 — Intrinsic `α(G) ≥ n/4` Past `3/13` & Non-Zonal `Y3(a)` (`ϑ(Ḡ) ≤ μ(G) + 1`)
- **Target:** Test non-zonal Colin de Verdière matrix-to-Lovász maps and non-planar `ϑ(Ḡ) ≤ μ(G) + 1` counterexamples; push Cranston–Rabern `3/13` discharging / list-borrowing analysis concretely past `3/13` (or isolate the exact blocking reducible configuration).

### Goal Target 4 — Paper 6 Nonlinear Positive-Web-Cone Positivity at `u = 1`
- **Current state:** Linear-image `Im(W)` positivity is refuted even for strict-`I6C` at depth `22` (`W22`, exact `LDLᵀ` inertia `(+21, -1, 0)`).
- **Target:** Test exact `u = 1` positive-web-cone invariance / copositivity across real planar 6-tangles and formalize the exact `Pent2₀ᵀ H₆(u) Pent2₀ |_{W₈₀}` positive-pullback theorem in `ℤ[u]`.

### Goal Target 5 — Pure-RSST `r ≤ 13` `{5, 6, 7}` Lean 4 Promotion
- **Current state:** Standalone zero-float exact-`ℤ` proof verified (`verify_pure_rsst_r13_567_exact_int.py` `EXIT 0`, `72/120` Lean-verified RSST C-reducers cover `100%` of extra 2-ball kills over Pure-D, `0` wheel-lifting).
- **Target:** Promote the exact `E_CR3` + Pure-RSST `r ≤ 13` `{5, 6, 7}` closure theorem cleanly into Lean 4 linking to `RSST_582` / `RSST_2o126_LEAN` (zero edits to `FourColor/`!).
