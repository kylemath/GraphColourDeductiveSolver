# Exploratory Lab Log: Eisenstein Cone Metrics & Why the Torus Always Fails in Farkas Cones

**Status:** Self-contained exploratory mission on branch `eisenstein-farkas`. Zero edits to `FourColor/` proof cone, `docs/`, `referee_kit/`, or manuscript files.  
**Literature references retrieved via `literature-search-arxiv`:** Richard Evan Schwartz, *"The Four Color Theorem meets Shapes of Polyhedra"* (https://arxiv.org/abs/2604.12059) and *"Continued Fractions and the 4-Color Theorem"* (https://arxiv.org/abs/2208.05254).

---

## 1. Standalone Exploratory Artifacts Built

| File | Purpose | Verification Status |
|---|---|---|
| `NewIdeas/eisenstein_farkas/EisensteinConeFarkas.lean` | Pure-kernel Lean 4 formalization of `ℤ[ω]/(2) ≅ 𝔽₄ ≅ V₄`, Schwartz's nice-polygon area quadratic form `Q(ℓ,ℓ) = 3·(#triangles)`, flat Eisenstein torus `T(3,1) ≅ K₇` Heawood monodromy obstruction, and exact 1-, 2-, and 3-cone Torus Farkas failure theorems (`r = 4` and `r = 6`) | **PASS** — `0` warnings, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]` |
| `NewIdeas/eisenstein_farkas/torus_farkas_demo.html` | Zero-dependency standalone interactive visual demo (all 183 exact Lean `birkhoffW1/W2/W3` weights embedded) with 3 synchronized labs: (1) 3D Sphere-vs-Torus Farkas Cone Separation & Wall-Piercing, (2) Interactive `r=4` & `r=6` Ring/Handle Kempe Playground, (3) Flat Eisenstein Torus `T(a,b)` & Schwartz Shape-Cone Sandbox | **PASS** — JS syntax & exact Sphere (`+1, +1, +1`) vs Torus (`-14, -4, -13`) cube sums verified via Node (`vm.Script`); works directly via `file://` (Chrome remote debugging was not active for automated browser capture) |

---

## 2. Verified Mathematical & Computational Findings

### Finding A — Exact Algebraic Unity: $\mathbb{Z}[\omega]/(2) \cong \mathbb{F}_4 \cong V_4$ and $A_4 = V_4 \rtimes \mathbb{Z}_3$
- Proved in `EisensteinConeFarkas.lean` (`mod2_add`, `mod2_units_eq_three_kempe_pairings`, `mod2_mul_omega`):
  - The 6 norm-1 Eisenstein units $\{\pm 1, \pm \omega, \pm(1+\omega)\}$ fold **2-to-1** onto the 3 non-zero Tait/Kempe colour pairings $\{1, 2, 3\} = V_4 \setminus \{0\}$.
  - Multiplication by $\omega$ acts as the exact $\mathbb{Z}_3 = A_4 / V_4$ 3-cycle permuting the 3 Kempe pairings.
- Proved (`schwartzAreaQ_eq_three_mul_triangles`): Every closed Eisenstein hexagon $\ell_0+\ell_1=\ell_3+\ell_4,\; \ell_1+\ell_2=\ell_4+\ell_5$ satisfies
  $$Q(\ell, \ell) = 3 \cdot \bigl(2(\ell_0 + \ell_1)(\ell_2 + \ell_3) - \ell_0^2 - \ell_3^2\bigr) \equiv 0 \pmod 3.$$

### Finding B — Primal Torus Failure: $T(3,1) = \mathbb{Z}[\omega]/(3+\omega)\mathbb{Z}[\omega] \cong K_7$
- Proved (`eisensteinTorusK7_eq_top`, `eisensteinTorusK7_all_deg_six`, `eisensteinTorusK7_heawood_solvable_not_four_colorable`):
  - Because $N(3+\omega) = 3^2 - 3 + 1 = 7$, the 7-vertex flat Eisenstein lattice torus (`V=7, E=21, F=14`, `V-E+F=0`, every vertex `deg = 6`, curvature $\sum(6-d_v)=0$) is **literally $K_7$**.
  - Assigning $+1$ to all 7 UP triangles and $-1$ to all 7 DOWN triangles satisfies Heawood's $\mathbb{F}_3$ vertex equation $3(+1)+3(-1)=0 \pmod 3$ at **every** vertex, yet $T(3,1)$ has $\chi = 7 > 4$!
  - Proved (`canonical_mod2_descends_iff_even`): the canonical Eisenstein 4-colouring $\mathbb{Z}[\omega] \to \mathbb{Z}[\omega]/(2)$ descends to $\mathbb{Z}[\omega]/(a+b\omega)\mathbb{Z}[\omega]$ **if and only if** $2 \mid a \land 2 \mid b$ (trivial $H^1(T^2; V_4)$ monodromy).

### Finding C — Dual Torus Failure: Exact 1-Cone, 2-Cone & 3-Cone Farkas Breakdown
- **`r = 4` (`W₄` vs. Punctured Toroidal `K₅` = `K₄`):**
  - Proved (`torus_K4_breaks_1cone_w4FarkasU`, `torus_K4_crossing_cube_theta2`, `torus_K4_defeats_all_farkas_cones`):
    - $K_4$ has 6 $V_4$-colourings (100% outside $S_0(W_4)$).
    - Violates `w4FarkasU` (`w4 · X = +1 ≠ 0`, breaking 1-cone `Col(P₄)`).
    - Under $\theta = 2$, the toroidal crossing cube `{[0,1,2,3], [0,3,2,1]}` stays strictly outside $S_0$, making **every** 2-cone (`w₃ ≡ 0`) or 3-cone Farkas separator `(w₁, w₂, w₃)` mathematically impossible on $T^2$.
- **`r = 6` (Birkhoff's Diamond `cf_0` vs. 4-Chord Genus-1 Exterior `torusBirkhoffExt`):**
  - Proved (`torus_6ring_pierces_certified_birkhoff_farkas`, `torusBirkhoffExt_defeats_all_farkas_cones`):
    - Subgraph of $K_6$ (genus 1!) with chords `[(0,2),(0,4),(1,3),(1,5)]` has **42** $V_4$-colourings and **0** extensions to Birkhoff's Diamond.
    - Against Lean's certified `birkhoffW1, birkhoffW2, w₃ = -(w₁+w₂)`: `w₁ · X = +3`, `w₂ · X = +3`, **`w₃ · X = -6 < 0`**.
    - Surviving 2-corner crossing toroidal cubes pierce **all three** separating walls: `w₁ · Q = -14`, `w₂ · Q = -4`, `w₃ · Q = -13`.
    - Proved universally that **no** `(w₁, w₂, w₃)` with `w₁ + w₂ + w₃ < 0` outside `S₀(cf_0)` can be non-negative on `torusBirkhoffExt`'s toroidal cubes.

### Finding D — Critical Falsification: Quadratic $X_G \otimes X_G$ Identities Vanish at $r = 6$
- Initial small-sample probe (`325` triangulations) showed apparent rank deficiency (`104/120` in $\mathrm{Sym}^2(\mathrm{Col}(P_6))$).
- **Controlled falsification (`quad_audit.py` + rich flip-walk over 2,093 distinct 6-ring triangulations):**
  - General planar 6-ring exteriors reach full rank **`120 / 120`**.
  - Even **chordless planar 6-ring triangulations** reach full rank **`120 / 120`**!
- **Takeaway:** Neither linear equalities (`Col(P_r)`) nor quadratic equalities ($X^\top M X = 0$) eliminate Birkhoff's ghost or the `T_6` ghost on planar triangulations—confirming why **conic non-negativity ($\ge 0$)** (2-cone Catalan intersection on the dual side; Eisenstein shape-cone positivity $\ell > 0$ on the primal side) is genuinely irreducible!

### Finding E — Eisenstein Curvature $6Q_{\text{int}}$ vs. Ghost Dimension Census (`r ≤ 9`)
- Across all $r \le 9$ RSST configs + `T_6`:
  - Signed vs. non-negative ghost split discovered: `cf_11` (`6Q=2`, `dim(Ghost)=3`) and `cf_323` (`6Q=3`, `dim(Ghost)=8`) have **purely signed** ghost spaces (`nonnegGhost = False`) and therefore **still admit 1-cone LP Farkas certificates** even with `dim(Ghost) > 0`!
  - At `6Q_int = 6` (full $2\pi$ Eisenstein turn, trivial exterior holonomy $\zeta_6^6 = 1$), both `T_6` (`r=6`) and `cf_2` (`r=8`) carry strict **non-negative** planar ghosts blocking 1-cone Farkas.

---

## 3. Clean Next Exploratory Directions (Non-Overlapping with Moonshot `633 → 0` Branch)

1. **Converse Heawood $\mathbb{F}_3$ Face-Sign Theorem (`NewIdeas/eisenstein_farkas/`):** Formalize the spherical converse (`∑_{f ∋ v} ε(f) = 0 ∈ ZMod 3` on a triangulated `SphericalMap` $\implies$ `M.graph.Colorable 4`) right alongside `eisensteinTorusK7_heawood_solvable_not_four_colorable`, completing the sharp Sphere-vs-Torus exact-sequence theorem.
2. **Chordless Min-Deg-5 Toroidal Birkhoff-Killer:** Upgrade `torusBirkhoffExt` (currently a 6-vertex chorded genus-1 subgraph of $K_6$) to a **chordless, all-interior-degree-$\ge 5$** toroidal triangulation exterior (matching 4CT's minimal-counterexample hypotheses) and certify its exact crossing-cube piercing of `birkhoffW1/W2/W3`.
3. **Schwartz Shape-Cone LP Probe on Fullerene Duals & `G132`:** Test Thurston–Schwartz's positive Eisenstein cone equations directly on `G132` (and higher $D = 5k + 10$ icosahedral `{5, D}` triangulations) to see how Heawood $\mathbb{F}_3$ cone metrics behave on the degree-14 1-cone barrier family.
