# Barriers & Proven Dead Ends Catalog

> **Purpose:** Every entry below is a **mathematically proved dead end or exact obstruction** backed by a constructive counterexample or dual Farkas certificate. Future agents and contributors must **not** re-attempt these directions.

---

## 1. Pure `B₂`-Local Skew-Symmetric `0`-C Discharging Is Impossible
- **Conjecture Refuted:** A purely `B₂`-local (2-ball) skew-symmetric Kirchhoff discharging ruleset can eliminate all `384` C-configurations (`0` C-configs).
- **Exact Witness:** 44-row dual Farkas certificate with `||Aᵀy||_∞ = 4.16e-16` and strict positive margin `s* = +0.379382 > 0`.
- **Consequence:** Reaching `0` C-configs **requires** 1-hop `B₃` branching (or non-`B₂` rules) on the surviving `deg ∈ {7, 8, 9, 10}` words.
- **Reference:** `TRACK1_FINAL_SYNTHESIS.md`, `verify_track1_compression_spine.py`.

## 2. 4-Term Tutte / Temperley–Lieb Skein Relations Do Not Span $\ker(P_r^\top)$
- **Conjecture Refuted:** Sparse 4-term planar skein relations span the full chromatic nullspace $\mathrm{Col}(P_r)^\perp$ for all ring sizes $r \ge 6$.
- **Exact Witness:** Exhaustive check over all $\binom{31}{4} + \binom{31}{5} = 201,376$ subsets at $r = 6$ proves all relations of support $\le 5$ span only **`15 / 16`** dimensions of $\ker(P_6^\top)$ (and support-4 spans only `34 / 55` at $r = 7$).
- **Consequence:** Completing $\ker(P_6^\top)$ requires an irreducible **6-term Catalan Chromatic Syzygy** encoding $K_{3,3}$ non-planarity (`six_ring_six_term_catalan_syzygy` in `active_spine/front2_symbolic_families/Goal2SymbolicFamilies.lean`).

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

## 5. Bounded-Radius / Local `m*` Primal Jordan-Disk Bounds & $\kappa = 4$
- **Conjecture Refuted:** Local bounded-radius Jordan-disk switching (`m*` bounded by a constant) or $\kappa(T) = 4$ suffices for `Law 3C-L1`.
- **Exact Witnesses:**
  - **Goldberg `{5,6}` Staircase (`3G-B1`):** Unbounded `m*` staircase `4 → 6 → 7 → 8 → 9` in hexagonal seas.
  - **Non-Local Barrier (`3I-B1`)** and **$\kappa = 4$ Sharp Failure:** `FaulknerYounger44` breaks `Law 3C-L1` at $\kappa = 4$.
- **Reference:** `active_spine/front3_kappa5_moonshot/TRACK3_FINAL_SYNTHESIS.md`.

## 6. Moonshot 1 Earlier Single-Graph / Spectral / Pachner Barriers
- **Summary:** Single-graph spectral refutation, Catalan-ring-only refutation, and naive local Pachner/crossing-pocket attempts are cataloged with exact witnesses in `CORE_SPINE_AND_BARRIERS.md` (in this directory).
