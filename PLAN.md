# Strategic Plan & Active Research Roadmap (`PLAN.md`)

> **Last Updated:** `21 Dec 2026` (**Phases II–VIII Locked: `21` Zero-Import Lean 4 Modules / `851` Pure-Kernel Theorems / `19,427` LOC, Unconditional `m(5) ≥ 33` Exact-`ℚ` + `PropBLowerM5Ge33.lean`, Pure-RSST `r_max ≤ 13` `{5,6,7}` Lean 4 Promotion (`PureRSSTR13_567Theorems.lean`), Paper 6 `W₈₀`/`W₂₂` Exact-`ℚ` Resolution, `g₅(17)` `C̄₁₃(1,5)+4v` `11/11` Theorem, `D⁻¹/²(sI+L)⁻¹D⁻¹/²` Resolvent Characterization, Vulcan `r ≤ 13` Audit, & Barriers `#14`–`#25`**). Read [`GUIDE.md`](GUIDE.md), [`STATUS.md`](STATUS.md), and [`handoffs.md`](handoffs.md) first, and always check [`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md) before proposing an attack.

---

## 1. Mission & Operating Principles

Our overarching goal is **AI-assisted, computer-verified, human-interpretable Four-Colour mathematics**: pairing zero-trust formal verification (Lean 4 pure kernel, `0 sorry`, `0 native_decide`, `0` custom axioms, and zero-float exact $\mathbb{Z}$ certificates) with genuine conceptual compression that mathematicians can read and build on.

**Operating Discipline:**
- **Fast iterations over multi-hour waits:** Design experiments that return decisive signal in seconds to ~15 minutes locally (or bounded SLURM arrays on `vulcan.alliancecan.ca`). Kill stalled probes early and pivot rather than waiting hours.
- **Compress-then-reabstract:** Follow [`INTERPRETABILITY_CONTRACT.md`](NewIdeas/active_spine/INTERPRETABILITY_CONTRACT.md) and verify `python3 NewIdeas/active_spine/audit_human_interpretability.py` (`EXIT 0`) before locking any new theorem or manuscript update.
- **Zero-trust verification:** Never trust floating-point LP/eigenvalue output or unverified prose — every claim must be backed by exact $\mathbb{Z}/\mathbb{Q}$ arithmetic or standalone pure-kernel Lean 4 `#print axioms`.

---

## 2. What Is Complete & Submission-Ready (`6` Papers + `21` Zero-Import Lean Modules / `851` Pure-Kernel Theorems)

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

### Goal Target 1 — All-Degree `r_max ≤ 13` 4CT Closure (PAICE/Vulcan HPC — Next Iteration)
- **Phase VIII audit outcome:** `unlock_base=True` without `d=5,6` in `hot_words` lowered `BASE_7` (`84→56`, leaking `343/377` `d=5` words in W3 despite `d=6: 0/1,505`, `d=8: 0/25,395`, `d=7: 1/5,895`). `w7b` preserved `d=5: 0/377` but leaked `d=6: 922`, `d=7: 273`, `d=8: 12`. Strict locked-base `3152274` stalled `~13m` in `IT 01` and was cancelled cleanly.
- **Exact next move:** Keep `unlock_base=True` while **pinning `BASE_7 = 84` (`lb = ub = 84`), scanning `d = 5, 6` (`4.4s`) inside every hot iteration, and emitting `[5, 9]` wildcard `TH2B` rules**.

### Goal Target 2 — Erdős Coloring Frontiers (`m(5) ≥ 33` DONE; `g₅(17)/g₅(18)` Remaining)
- **`m(5) ≥ 33` (Target 2A): DONE & VERIFIED** across all `v ≥ 1` in exact `ℚ` (`verify_m5_ge_33_complete_exact_q.py`, `62.87s`) + `PropBLowerM5Ge33.lean` (`560` LOC, `30` thms, `[propext, Quot.sound]`). Optional polish: formalize `v=22`, `v=23(d_max=7)` `r=4` Farkas trees and `v=24 d_min ∈ {4,5}` in Lean 4.
- **`g₅(17) = 7` / `g₅(18) = 7` (Target 2B):** Proved `11/11` `C̄₁₃(1,5)+4v` are `7`-colorable and no `14v` `K₅`-free `7`-critical graph contains `C₅+C₅` (`0.88s UNSAT`). Next: exclude or find non-`C̄₁₃(1,5)`, non-`C₅+C₅` `14v` `7`-critical graphs.

### Goal Target 3 — Intrinsic `α(G) ≥ n/4` Past `3/13` & Non-Zonal `Y3(a)` (`ϑ(Ḡ) ≤ μ(G) + 1`)
- **Phase VIII outcome:** Both isotropic `(sI+L)⁻¹` and degree-anisotropic `D⁻¹/²(sI+L)⁻¹D⁻¹/²` resolvents cross `4.0` on irregular triangulations (`Kleetope_C24*=4.0967`, `Apol_16v=4.3360`, `K2_I12_72v=4.5184`), while `D⁻¹/²(sI+L)⁻¹D⁻¹/²` holds nanotubes below `4.0` through `Tube15_98v=3.9158`. `I₁₂` has `TF = 6 = 0.5n`. Next: genuinely non-spectral / CdV-matrix constructions for `Y3(a)` and non-local discharging past `3/13`.

### Goal Target 4 — Paper 6 Nonlinear Positive-Web-Cone Positivity at `u = 1` (**RESOLVED**)
- **DONE:** Exact `ℚ` `LDLᵀ` proves `Pent2₀` `(80,0,0)` across `u ∈ {1/10, 1/2, 1, 3/2, 2}`, `Hex33₀` `(22,0,58)`, and `Bipent33₀` `(68,1,11)` (Barrier `#25`). `W₂₂` negative eig `u₀` lies outside the tested `I6C` positive web cone (`0` neg across `8,627` rays, depth-25 beam, and `342` periodic Perron limits).

### Goal Target 5 — Pure-RSST `r ≤ 13` `{5, 6, 7}` Lean 4 Promotion (**DONE**)
- **DONE:** `PureRSSTR13_567Theorems.lean` (`412` LOC, `31` thms, `EXIT 0`, `[propext, Classical.choice, Quot.sound]`, `72` MVP Pure-RSST `r ≤ 13` C-reducers, `0` wheel-lifting, `0` edits to `FourColor/`).
