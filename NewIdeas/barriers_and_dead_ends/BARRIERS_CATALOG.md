# Barriers & Proven Dead Ends Catalog

> **Purpose:** Every entry below is a **mathematically proved dead end, falsified conjecture, or exact obstruction** backed by a constructive counterexample or dual Farkas certificate (updated `2 Dec 2026`). Future agents and contributors must **not** re-attempt refuted directions without breaking their stated hypotheses.

---

## 1. Pure `B₂`-Local Skew-Symmetric `0`-C Discharging Is Impossible *(Conditional on Fixed Catalogue & Rule Class)*
- **Conjecture Refuted (Conditional):** Within the fixed `219`-template skew-symmetric `B₂`-local (2-ball) Kirchhoff discharging rule class (`35` RSST schemas + `16` edge rules + `60` 2-hat diamond rules + `108` contextual outer-spoke/hat rules, unbounded real weights) paired with the tested `249` RSST D-configs + `45` non-RSST $r \le 13$ Pure-D catalogue (`TRACK1_FINAL_SYNTHESIS.md`), a purely `B₂`-local skew-symmetric ruleset cannot eliminate all `384` C-configurations (`0` C-configs).
- **Exact Witness:** 44-row dual Farkas certificate (`||Aᵀy||_∞ = 4.16e-16`, strict positive margin `s* = +0.379382` tenths `> 0`) over mixed `{5, 6, 7, 9+}` collars avoiding that fixed Pure-D catalogue.
- **Important Qualification (Scope Boundary):** This impossibility is **strictly conditional** on the fixed Pure-D catalogue (`r ≤ 13`) and the `219`-template `B₂` rule basis — it does **not** rule out D-only unavoidability in general:
  1. **Steinberger (2010)** (*Trans. AMS* `362`, `6633–6661`) proved a `2,822`-configuration Pure-D (`0`-C) unavoidable set exists at $r \le 16$.
  2. **Route 3 Phase 11** (`active_spine/route3_steinberger_r14/verify_steinberger_567_r14_exact_int.py`, `EXIT 0`) **unconditionally proved in exact `ℤ` arithmetic (`0` floats)** that **no** `{5, 6, 7}` `I6C` sphere or flat torus avoids `r ≤ 14` Pure-D configurations (`2,893` verified configs, `max_q = -3,037,546 ≤ -1 < 0` at `SCALE = 10^9`, refuting the archive's `t* = 0.08004` wall and both flat crystals `T_∞` and `T_{5,7}`).
  3. **Front 1 Phase 3** (`active_spine/front1_pured_zeroloop/r14_full_closure/`) closed **`45,189 / 45,227` (`99.916%`)** of all `d = 5..∞` canonical words at `r ≤ 14` Pure-D even under pure `B₂` (`11,648` configs, `385` schemas: `0` open on ALL `d ≠ 7`, ALL `d ≥ 15`, and ALL `deg ≥ 9`-touching words; only `30` `{5, 6, 7}` + `8` `lmax8` `d = 7` words remain under pure `B₂`).
- **Consequence:** Pure `B₂` stalls specifically on `{5, 6, 7}` (+ `8` `lmax8` interface words), whereas stepping to `crown15 + diamond12 + BF5/6/7 + E_BC` completely closes `{5, 6, 7}` at $r \le 14$.
- **Reference:** `TRACK1_FINAL_SYNTHESIS.md`, `active_spine/route3_steinberger_r14/STEINBERGER_R14_GLUING_REPORT.md`, `active_spine/front1_pured_zeroloop/r14_full_closure/R14_PURED_CLOSURE_REPORT.md`.

## 1B. Archived Sub-`586` (`584_s420_670` & `573_s420_756`) Discharging Candidates Leak on `d = 5..7`
- **Claim Refuted:** The historical archive files `584_s420_670` and `573_s420_756` (`~/GraphColouringAssorted/GraphColourScratchArchive/586_audit/`) had `0` (resp. `1` degree-9) violations across all degrees.
- **Exact Witness (`active_spine/route2_sub586_extremal/audit_archive_sub586.py`, `EXIT 0`):** Those legacy scripts checked only `d ≥ 9` while leaking positive charge onto **`102`–`121` canonical words (`841`–`1,449` boxes)** for `584_s420_670` and **`459` canonical words (`6,915` boxes)** for `573_s420_756` on `d = 5..7`. (Valid zero-gap replacements are now certified in `route2_sub586_extremal/`: **`N = 585`** in Lean 4's pure kernel via `lean585/Main585.lean` and **`N = 584`** via `2-for-1` super-swap in `verify_sub586.py`.)

## 2. 4-Term Tutte / Temperley–Lieb Skein Relations Do Not Span $\ker(P_r^\top)$
- **Conjecture Refuted:** Sparse 4-term planar skein relations span the full chromatic nullspace $\mathrm{Col}(P_r)^\perp$ for all ring sizes $r \ge 6$.
- **Exact Witness:** Exhaustive check over all $\binom{31}{4} + \binom{31}{5} = 201,376$ subsets at $r = 6$ proves all relations of support $\le 5$ span only **`15 / 16`** dimensions of $\ker(P_6^\top)$ (and support-4 spans only `34 / 55` at $r = 7$).
- **Consequence:** Completing $\ker(P_6^\top)$ requires an irreducible **6-term Catalan Chromatic Syzygy** encoding $K_{3,3}$ non-planarity (`verify_goal2_families.py` Test `[2]`; reconstructed and kernel-verified as `six_ring_six_term_catalan_syzygy` in `active_spine/front2_symbolic_families/Goal2SymbolicFamilies.lean`).

## 3. `deg ≥ 8` Inflow-Cap Discharging Cannot Eliminate `max_deg ≥ 8` Reducers
- **Conjecture Refuted:** Capping inflow to `deg ≥ 8` hubs at $\le \frac{d-6}{d}$ (routing pentagon excess through degree-6 corridors) eliminates `~250–310` `max_deg ≥ 8` reducer patches.
- **Exact Witness:** Constructive **internally 6-connected (`I6C`), `cf_0`-free Archimedean Kleetope spheres**:
  - **Kleetoped Truncated Cube $T_{30}$** ($V = 30$, `{5^{24}, 8^6}`): zero degree-6/7 vertices, avoids **all `323`** `max_deg ≤ 7` RSST configs (`D` and `C`), leaves $+12 > 0$ unabsorbed charge on $V_5$.
  - **Kleetoped Truncated Dodecahedron $T_{72}$** ($V = 72$, `{5^{60}, 10^{12}}`): avoids **all `621`** `max_deg ≤ 9` RSST configs.
- **Consequence:** By the $(3, d, d)$ spherical curvature cutoff ($\frac{1}{3} + \frac{2}{d} > \frac{1}{2} \iff d < 12$), `[d; 5^k]` reducers are provably unavoidable through `d = 11`, while `d ≥ 12` needs only `cf_0`.
- **Reference:** `active_spine/front2_symbolic_families/verify_goal2_families.py` (Test `[4]`).

## 4. Open-Patch `0/1` XOR Shift-Register Beyond `cf_0`
- **Conjecture Refuted:** Single-pole and coupled `5-5`-pole `0/1` XOR shift-register + `DEG6_FORCE` refutes multiple isolated RSST patches.
- **Exact Witness:** Refutes **uniquely `cf_0` (Birkhoff's Diamond)** (`1 / 249` D, `0 / 384` C); open-patch trajectories on `cf_1, cf_4, cf_7, cf_11, cf_20` escape by varying exterior matchings $E_t$ across phases $t$.

## 5. `Law 3C-L1` (`[R5a]` / `[R5b]`) Is FALSIFIED at $V = 19$ Strict `I6C` (and Tautologically Vacuous for 4CT) — Front 3 RETIRED
- **Conjecture Refuted:** Both `Law 3C-L1` (`[R5a]`: innermost 1-cycle Tait-polytope fusion on $\kappa(T) = 5$ / `I6C` planar triangulations) and its stronger weakening `[R5b]` (existence of *any* bridge-avoiding 1-cycle Tait-polytope neighbor $M^{**}$ of $M^*$ reducing $|\mathrm{comps}(M \triangle M^{**})|$ from $k$ to $k - 1$), as well as bounded-radius / local `m*` primal Jordan-disk bounds and $\kappa = 4$.
- **Exact Constructive Counterexample ($V = 19$ Strict `I6C`):**
  - **Graph:** 19-vertex simple spherical triangulation $T$ ($V = 19, E = 51, F = 34$, $V - E + F = 2$, degree sequence `5^14, 6^3, 7^2`, valid orientable spherical rotation system, exact $\kappa(T) = 5$, zero separating 3- or 4-cycles, and **zero nontrivial 5-cuts** across all $\binom{19}{5} = 11,628$ 5-subsets — strict `I6C`).
  - **Witness:** Deleted edge `(0, 3)`; start proper 4-coloring `0220210101303231312` of $T \setminus \{(0, 3)\}$ (teams `{0,3}|{1,2}`, Regime B dual matching $M$ containing bridge `(0,3)*`); target proper 4-coloring `0023210130132320312` of $T$ (teams `{0,1}|{2,3}`, Tait matching $M^*$ avoiding `(0,3)*`) with $|\mathrm{comps}(M \triangle M^*)| = 2$ (cycle lengths `18` and `8`).
  - **Exhaustive Refutation:** Out of `89` canonical proper 4-colorings (`137` distinct Tait matchings of $T^*$), $M^*$ has **`44`** 1-cycle Tait neighbors (`24` bridge-avoiding, `20` bridge-hitting) — confirmed identically by both complete 4-coloring enumeration and direct $M^*$-alternating cycle DFS. Across all **`24`** bridge-avoiding 1-cycle neighbors $M^{**}$, the cycle-count distribution of $M \triangle M^{**}$ is **`k = 1: 0`, `k = 2: 19`, `k = 3: 5`** (minimum bridge-avoiding Tait-polytope distance from $M^*$ to `{k = 1}` is `2`), even though `11` direct 1-cycle repairs $M_{\mathrm{exist}}$ from $M$ do exist (shortest cycle length `8`).
- **Logical/Structural Reason Front 3 Is Retired:** Even if `Law 3C-L1` had held, it is **tautologically vacuous for proving 4CT**, because its hypothesis *already assumes* a target proper 4-coloring (Tait matching $M^*$) of the full triangulation $T$ exists.
- **Earlier Track 3 Local Barriers (Also Confirmed):** `Goldberg(m, n)` staircase `m* = 4 → 6 → 7 → 8 → 9` (`3G-B1`), non-local rescue barrier (`3I-B1`), and $\kappa = 4$ failure (`FaulknerYounger44`, `3C-B1`).
- **Zero-Dependency Verifier (`0.08s`, `EXIT 0`, pure Python 3 stdlib):** [`active_spine/front3_kappa5_moonshot/verify_law3cl1_v19_counterexample.py`](../active_spine/front3_kappa5_moonshot/verify_law3cl1_v19_counterexample.py).

## 6. Moonshot 1 Earlier Single-Graph / Spectral / Pachner Barriers
- **Summary:** Single-graph spectral refutation, Catalan-ring-only refutation, and naive local Pachner/crossing-pocket attempts are cataloged with exact witnesses in `CORE_SPINE_AND_BARRIERS.md` (in this directory).

## 7. Sharp Degree-14 Static Zero-Kempe (`PlanarSpanFarkas`) Unavoidability Wall on `G132` *(Proved in Lean 4 Kernel)*
- **Conjecture Refuted:** A finite or infinite family of topological disk patches with maximum interior degree `≤ 14` certified solely by static Zero-Kempe (`PlanarSpanFarkas`) linear duality over `ℚ` or `ℝ` (without Kempe-chain alternation or C-reductions) can be unavoidable on internally 6-connected planar triangulations.
- **Exact Witness (`zero_kempe_deg14_unavoidability_wall` in `active_spine/route4_zero_kempe_obstruction/G132DiskImpossibility.lean`):** On the `132`-vertex `Internally6` spherical triangulation `G132Map` (`V = 132, E = 390, F = 260`, degrees `15^12 5^120`), **every** nonempty simple-ring topological disk patch `D : G132Deg14Disk r` of *any* ring size `r < ∞` avoiding the `12` degree-15 hubs admits a non-negative proper planar-span ghost vanishing on `S0_disk`, blocking all rational/real Farkas certificates (`verify_route4.py` `EXIT 0`, `39` theorems, `0 sorry`, `0 native_decide`).
