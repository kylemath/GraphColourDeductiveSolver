# Audit & Reading Guide (`GUIDE.md`)

## 1. The Theorem and What to Read to Trust It

To verify that this repository proves the Four-Color Theorem without reading its internal infrastructure, inspect only **[`FourColor/Statements.lean`](FourColor/Statements.lean)** (60 lines, importing **only upstream `Mathlib`** and **zero** local files). It defines a finite spherical graph via a vertex-cyclic dart permutation satisfying Euler's polyhedral formula $V + F = E + 2$ (`IsEulerSphereMap` and its disconnected extension `IsPlanarEuler`) and states six propositions:

1. `FourColorEulerStmt`: every finite connected graph with $V + F = E + 2$ satisfies `G.Colorable 4`;
2. `FourColorPlanarStmt`: every finite graph whose connected components satisfy $V + F = E + 2$ satisfies `G.Colorable 4`;
3. `FiveColorPlanarStmt`: every finite planar graph satisfies `G.Colorable 5` (proved directly without 4CT);
4. `NonvacuousK4Stmt`, `NonvacuousK5Stmt`, `NonvacuousK33Stmt`: $K_4$ embeds on the sphere ($4 + 4 = 6 + 2$); $K_5$ and $K_{3,3}$ do not.

All six statements are proved unconditionally in **[`FourColor/Main.lean`](FourColor/Main.lean)** (`0` `sorry`, `0` `native_decide`, `0` custom `axiom`s — depending strictly on `[propext, Classical.choice, Quot.sound]`). Root **[`Challenge.lean`](Challenge.lean)** and **[`comparator.json`](comparator.json)** configure [`leanprover/comparator`](https://github.com/leanprover/comparator) (`nanoda` external kernel), and **[`referee_kit/run_kernel_audit.sh`](referee_kit/run_kernel_audit.sh)** (using `Lean.Expr.equal` + `levelParams`) + **[`referee_kit/verify_standalone.py`](referee_kit/verify_standalone.py)** audit the entire `175`-module import cone from scratch.

---

## 2. The Spine of the Proof & Reading Order

Every step of planar 4-coloring flows from two algebraic consequences of $\ker \partial_1 = \operatorname{im} \partial_2 \pmod 2$ on the sphere (`RotationSystem.Fills`, proved equivalent to $V + F = E + 2$ in [`FourColor/Main.lean`](FourColor/Main.lean)) combined with the Klein four-group $V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2$ on the 4 colors:

```text
  Pass 1 — Primal Curvature Conservation (Unavoidability):
    3F = 2E ∧ V - E + F = 2  ⟹  ∑_v 10(6 - deg v) = +120 > 0
      ├─ 35 mirror-paired Kirchhoff schemas (scale = 10, Φ ≡ 0) ──► cpVal ≤ 6  (eliminates all deg v ≥ 15: 60 - 4d ≤ 0)
      └─ 10/10 witness-free Circular DP (H9CircularDP, 811 topoEmbs, 0 trees/gauges) + 2-ball rigidity ──► embeds 1 of 633 RSST patches

  Pass 2 — Dual Catalan Cone Separation (In-Kernel K₃ Ear-Peeler + Sharp 2-Cone Farkas Reducibility):
    In-kernel min-fill ear-peeler (synthDProg / synthCProg, 0 hardcoded ASTs) synthesizes exact ring/quotient extendability S₀, S_init
      ├─ 1-Cone (PlanarSpanFarkas):      N_{G_ext} ∈ Col_ℤ(P_r)         ──► wᵀ P_r = 0 reduces 28 D-patches with 0 Kempe chains
      ├─ 1-Cone Barrier (ZeroKempeObstruction): TileTree ghost g_U ≥ 0  ──► 1-cone linearity provably fails below degree 15
      └─ Sharp 2-Cone Collapse (TwoConeFarkas): N_{G_ext} ∈ Cone_ℕ(K₁) ∩ Cone_ℕ(K₂) ──► w₁ + w₂ = -1 (w₃ ≡ 0) on S_init \ S₀ closes all 633!
```

**Recommended Reading Order:**

1. **Zero-Trust Gate & Spine:** [`FourColor/Statements.lean`](FourColor/Statements.lean) $\to$ [`FourColor/Main.lean`](FourColor/Main.lean) $\to$ [`FourColor/UnconditionalFourColor.lean`](FourColor/UnconditionalFourColor.lean).
2. **Farkas Duality Trilogy (Why Kempe Chains Exist & How They Close statically — see [`docs/farkas/README.md`](docs/farkas/README.md)):**
   - [`FourColor/PlanarSpanFarkas.lean`](FourColor/PlanarSpanFarkas.lean): 1-cone $\mathbb{Z}$-linear chromatic span $\operatorname{Col}_{\mathbb{Z}}(P_r)$ and zero-Kempe Farkas certificates.
   - [`FourColor/ZeroKempeObstruction.lean`](FourColor/ZeroKempeObstruction.lean): inductive $T_6$ `TileTree` planar ghost $g_U \in \operatorname{Col}_{\mathbb{Z}}(P_r)$ and the 132-vertex triangulation `G132`, proving zero-Kempe Farkas certificates cannot eliminate degree $\le 14$.
   - [`FourColor/TwoConeFarkas.lean`](FourColor/TwoConeFarkas.lean): splitting by the allowed pairings $\theta \in \{1,\dots,\text{hi}\}$ of $V_4$ places $N_{G_{\text{ext}}}$ inside $\text{hi}$ Catalan cones (`relative_allowed_farkas_of_basin`); at $\text{hi} = 2$ ($B = 3 \cdot 4^r$, $w_3 \equiv 0$), `allowedBasinFarkasWeight 2` compiles every bit-parallel 2-cone Kempe basin (`InTwoConeBasin`) in closed form into a static zero-round 2-Cone Farkas certificate $w_1 + w_2 = -1$ on $\text{Basin} \setminus S_0$.
3. **In-Kernel Single-Rule $K_3$ Reducibility (`249 D + 384 C = 633`, `0` Hardcoded `K3Prog`s):**
   - [`FourColor/SingleRuleK3.lean`](FourColor/SingleRuleK3.lean): the 3-constructor triangle language `K3Prog` (`seedK3`, `glueK3`, `forgetVertex`).
   - [`FourColor/Tangles/TangleCore.lean`](FourColor/Tangles/TangleCore.lean) $\to$ [`FourColor/Tangles/PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean) $\to$ [`FourColor/Tangles/PureTangleSoundness.lean`](FourColor/Tangles/PureTangleSoundness.lean): in-kernel min-fill ear-peeler (`synthMinFillOps` / `synthDProg` / `synthCProg`) + 9-line bit-parallel frontier evaluator `evalK3ProgMask` + 2-cone Pascal/Catalan Kempe step `kempeStep` (requiring only per-cleared-bit soundness `kempeStep_sound`, not `perm213`-invariance or completeness) + 2-stratum registry (`TangleDEntry`, `TangleCEntry`), certified in [`FourColor/Tangles/FastTangleData633.lean`](FourColor/Tangles/FastTangleData633.lean) and `PureCerts00..31.lean`.
4. **35-Schema Kirchhoff Discharging & 10/10 Witness-Free Circular DP:**
   - [`FourColor/Discharging/SphericalKirchhoffKarp.lean`](FourColor/Discharging/SphericalKirchhoffKarp.lean) & [`FourColor/Discharging/DischargingData633.lean`](FourColor/Discharging/DischargingData633.lean): 35 rule schemas (`cpVal ≤ 6`) and 633 cyclic rotations.
   - [`FourColor/Discharging/DampedB2Core.lean`](FourColor/Discharging/DampedB2Core.lean) (`expandTopoEmbs`), [`FourColor/Discharging/H9CircularDP.lean`](FourColor/Discharging/H9CircularDP.lean) & [`FourColor/Discharging/H9CircularDPSoundness.lean`](FourColor/Discharging/H9CircularDPSoundness.lean): 10/10 witness-free Circular FST DP verifier (`0` `B2Node` trees, `0` gauges, `811` decoupled topological fan patterns across `H9Deg05..14`) for $d \in \{5..14\}$.
   - [`FourColor/Immersion/Window2BallRigidity.lean`](FourColor/Immersion/Window2BallRigidity.lean), [`Window2BallChords.lean`](FourColor/Immersion/Window2BallChords.lean), [`EmbWitnessToRotOcc.lean`](FourColor/Immersion/EmbWitnessToRotOcc.lean), [`FourColor/VerifiedRot633.lean`](FourColor/VerifiedRot633.lean): 2-ball immersion rigidity into internally 6-connected triangulations.
5. **Classical Planar-Graph Library (Behind the 1-Module Cut [`FourColor/ClassicalPlanarInterface.lean`](FourColor/ClassicalPlanarInterface.lean)):**
   - [`SimpleGraph/`](SimpleGraph/) (`32` modules): rotation systems, cellular $\mathbb{F}_2$ homology (`SphericalMap`), inductively generated `PlaneMap`s, sharp Euler bound (`EulerSharp`), Jordan walk intersection, minor closure (`SphericalEquiv`).
   - [`FourColor/Reducibility/`](FourColor/Reducibility/) (`30` modules): Kempe chains, Birkhoff 3/4/5-ring separation (`ClaimGlue`), Catalan non-crossing matchings (`DCheck`), triangulation-free safe C-contraction (`Contractibility`).

---

## 3. Symbol-to-Lean Dictionary

| Mathematical Object | Notation | Lean Identifier | File |
| :--- | :--- | :--- | :--- |
| Connected Euler spherical map | $V + F = E + 2$ | `FourColor.Statements.IsEulerSphereMap` | [`FourColor/Statements.lean`](FourColor/Statements.lean) |
| Component-wise Euler planar graph | $\forall C,\, V_C + F_C = E_C + 2$ | `FourColor.Statements.IsPlanarEuler` | [`FourColor/Statements.lean`](FourColor/Statements.lean) |
| Proper $k$-coloring existence | $\chi(G) \le k$ | `SimpleGraph.Colorable` | `Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex` |
| Vertex-cyclic dart rotation | $\sigma : \operatorname{Perm}(D(G))$ | `SimpleGraph.RotationSystem` | [`SimpleGraph/PlaneMap/RotationSystem.lean`](SimpleGraph/PlaneMap/RotationSystem.lean) |
| Vanishing cellular $H_1(\Sigma; \mathbb{F}_2) = 0$ | $\ker \partial_1 \le \operatorname{im} \partial_2$ | `SimpleGraph.RotationSystem.Fills` | [`SimpleGraph/PlaneMap/SphericalMap.lean`](SimpleGraph/PlaneMap/SphericalMap.lean) |
| Algebraic spherical map on `Fin n` | $M = (G, R, \text{fills})$ | `SimpleGraph.SphericalMap` | [`SimpleGraph/PlaneMap/SphericalMap.lean`](SimpleGraph/PlaneMap/SphericalMap.lean) |
| Inductively generated plane map | `vertex` / `grow` / `split` | `SimpleGraph.PlaneMap` | [`SimpleGraph/PlaneMap.lean`](SimpleGraph/PlaneMap.lean) |
| Unembedded homological planarity | $\exists R,\, R.\text{Fills}$ | `SimpleGraph.IsPlanar` | [`SimpleGraph/PlaneMap/SphericalEquiv.lean`](SimpleGraph/PlaneMap/SphericalEquiv.lean) |
| Euler $\iff$ homological bridge | `IsEulerSphereMap G ↔ IsPlanar ∧ Connected` | `FourColor.Main.isEulerSphereMap_iff` | [`FourColor/Main.lean`](FourColor/Main.lean) |
| Single-rule $K_3$ program AST | `seedK3` / `glueK3` / `forgetVertex` | `SingleRuleK3.K3Prog` | [`FourColor/SingleRuleK3.lean`](FourColor/SingleRuleK3.lean) |
| Bit-parallel $K_3$ frontier evaluator | $\llbracket p \rrbracket \in \{0,1\}^{3^{r-1}}$ | `PureTangleKempe.evalK3ProgMask` | [`FourColor/Tangles/PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean) |
| Exterior coloring count vector | $N_{G_{\text{ext}}}(\kappa) \in \mathbb{N}$ | `FourColor.PlanarSpanFarkas.exteriorCountVec` | [`FourColor/PlanarSpanFarkas.lean`](FourColor/PlanarSpanFarkas.lean) |
| 1-Cone non-crossing partition basis | $P_r(\kappa, \pi) \in \{0,1\}$ | `FourColor.PlanarSpanFarkas.ncBasisVec` | [`FourColor/PlanarSpanFarkas.lean`](FourColor/PlanarSpanFarkas.lean) |
| Inductive $T_6$ tile tree & ghost | $g_T \in \operatorname{Col}_{\mathbb{Z}}(P_{2K+4})$ | `FourColor.ZeroKempeObstruction.TileTree.gTree` | [`FourColor/ZeroKempeObstruction.lean`](FourColor/ZeroKempeObstruction.lean) |
| $V_4$ pairing Catalan cone multiplicity | $\mathbf{1}_{Q_{\theta, M, s}}(\kappa)$ | `FourColor.TwoConeFarkas.cubeMult` | [`FourColor/TwoConeFarkas.lean`](FourColor/TwoConeFarkas.lean) |
| Unified `hi`-pairing Kempe basin & Farkas compiler | $\text{Basin}_t^{\le \text{hi}}(S_0) \mapsto (w_1, \dots, w_{\text{hi}})$ | `InAllowedBasin`, `relative_allowed_farkas_of_basin`, `InTwoConeBasin` | [`FourColor/TwoConeFarkas.lean`](FourColor/TwoConeFarkas.lean) |
| Unified 2-stratum 633 registry | `249` `D` + `384` `C` | `TangleEngine.TangleRegistry` | [`FourColor/Tangles/TangleCore.lean`](FourColor/Tangles/TangleCore.lean) |
| 35 Kirchhoff discharging schemas | $w \in \{1,2\}$ at scale $10$ | `DischargingExec.schemas35` | [`FourColor/Discharging/DischargingData633.lean`](FourColor/Discharging/DischargingData633.lean) |
| 3-gram incoming charge ceiling | $\text{cpVal} \le 6 \implies 60 - 4d \le 0$ | `SimpleGraph.SphericalMap.cpVal_le_six` | [`FourColor/Discharging/SphericalKirchhoffKarp.lean`](FourColor/Discharging/SphericalKirchhoffKarp.lean) |

---

## 4. Active Research Portfolio, Strategic Plan, & Proven Barriers (`NewIdeas/`)

For all work beyond the locked `633`-config baseline (the `N = 584` Lean 4 proof, contraction-free `r ≤ 14` discharging, Tait moduli, Bar-Natan $\mathfrak{sl}(N)$ / symplectic $\mathfrak{sp}(2 + u)$ reflection positivity, and Erdős coloring frontiers), read in order:
- **[`STATUS.md`](STATUS.md)** — verified snapshot of all proved theorems and fast standalone verification commands.
- **[`PLAN.md`](PLAN.md)** — active strategic roadmap, ranked open frontiers, and fast-iteration workflow.
- **[`NewIdeas/active_spine/manuscripts/README.md`](NewIdeas/active_spine/manuscripts/README.md)** — index of all `6` submission-ready companion PDFs and `10` standalone zero-import Lean 4 modules (`107` headline / `426` total pure-kernel theorems).
- **[`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md)** — proven dead ends, falsified conjectures, and exact mathematical obstructions (read before proposing new methods).
- **[`NewIdeas/RESEARCH_MAP.md`](NewIdeas/RESEARCH_MAP.md)** — directory-by-directory map of `NewIdeas/active_spine/`.
- `NewIdeas/archive/` — historical explorations and superseded round logs (do not load unless retrieving a specific archived witness).
