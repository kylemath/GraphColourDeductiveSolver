# Integrated Branching Potential Proof Components & Provenance Map
*(What We Proved Ourselves vs. What Others Proved / Is Assumed vs. What Remains Open Across Every Four-Colour Proof Path)*

> [!NOTE]
> **Three-Tier Provenance Key (Mirrored in the Interactive 2D Three.js Proof Explorer):**
> - **`[PROVEN — OUR WORK]`**: Unconditionally verified in this repository's Lean 4 pure kernel (`0 sorry`, `0 native_decide`, `0` custom axioms) or zero-float exact-`ℤ` verifiers (`EXIT 0`).
> - **`[EXTERNAL / ASSUMED]`**: Proved in external mathematical literature, inherited as raw benchmark geometry, or assumed when bridging outside our combinatorial `Statements.lean` boundary.
> - **`[OPEN — TO DO]`**: Concrete remaining mathematical, algorithmic, or formalization pieces required to close that specific branching proof path.
> - *(Guardrail Annotation **`[PROVEN BARRIER — OUR WORK]`** marks dead-end shortcuts we formally refuted in [BARRIERS_CATALOG.md](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md).)*

---

## 1. High-Level Branching Proof Tree Overview

Every valid and proposed Four-Colour Theorem proof in our portfolio shares a common spherical/dual trunk (`T0 → T2`), then splits into **five distinct proof branches** (`Branch 0` complete baseline + `Branches A, B, C, D` active simplifying/conceptual architectures):

```mermaid
flowchart TD
  EXT_TOP["[EXTERNAL] Topological R² ↔ Combinatorial Sphere (Jordan / Kuratowski)"] --> T0
  T0["[OUR WORK] T0: Combinatorial Euler Sphere V+F=E+2 ↔ F2 Homology (Statements.lean / Main.lean)"] --> T1
  EXT_BIRK["[EXTERNAL] Birkhoff (1913) Minimal Counterexample Paradigm"] -.-> T1
  T1["[OUR WORK] T1: Birkhoff I6C Triangulation Reduction & δ ≥ 5 (ClaimGlue.lean / SimpleGraph/)"] --> T2
  EXT_TAIT["[EXTERNAL] Tait (1880) Cubic 3-Edge-Coloring & V4 Flow Duality"] -.-> T2
  T2["[OUR WORK] T2: V4 Catalan Cones & Static Two-Cone (w3 = 0) Sufficiency (TwoConeFarkas.lean)"]

  T2 --> B0["Branch 0: Locked & Extremal Finite-Catalog Lean 4 Spine (633 → 584 → 583 → 582)"]
  T2 --> BA["Branch A (Course 2A): Sparse MDL Rules + Canonical Ring Envelopes + 11 Transfer Families"]
  T2 --> BB["Branch B (Course 1): Contraction-Free (0-C) r ≤ 14/15 Pure-D Proof"]
  T2 --> BC["Branch C (Course 2B Hybrid): Bounded-Ring DEC Flow + Symplectic Kalman-Stinespring (u = 1)"]
  T2 --> BD["Branch D (Course 3): Pure Non-Discharging Symplectic sp(2+u) Positivity Proof"]

  T2 -.-x W1["[BARRIER #7 - OURS] G132 1-Cone Zero-Kempe Wall (deg ≤ 14)"]
  T1 -.-x W2["[BARRIER #5 - OURS] V=19 I6C Law 3C-L1 Tait-Fusion Wall"]
  T2 -.-x W3["[BARRIER #9/#10 - OURS] GF(2) Sys2 Rank-0 & Ribbon Twist Projection Walls"]
```

---

## 2. Shared Trunk Components (`T0 – T2`)

| ID | Component | Provenance | Verification / Source & Role in Every Branch |
| :--- | :--- | :---: | :--- |
| **`EXT-TOP`** | **Continuous $\mathbb{R}^2$ / Jordan–Schönflies / Kuratowski Planarity Bridge** | **`[EXTERNAL / ASSUMED]`** | *Jordan (1887), Kuratowski (1930), Wagner (1937), Mac Lane (1937).* Needed **only** if translating topological planar embeddings in $\mathbb{R}^2$ into finite dart rotation systems; [Statements.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/FourColor/Statements.lean) starts directly at combinatorial `IsEulerSphereMap` ($V + F = E + 2$). |
| **`OUR-T0`** | **Combinatorial Euler Sphere $\iff$ Cellular $\mathbb{F}_2$ Homology (`RotationSystem.Fills`)** | **`[PROVEN — OUR WORK]`** | [Statements.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/FourColor/Statements.lean), [Main.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/FourColor/Main.lean) (`isEulerSphereMap_iff`), & `32` modules in `SimpleGraph/`. Proves $V + F = E + 2 \iff \ker \partial_1 \le \operatorname{im} \partial_2 \pmod 2$ plus $K_4$ / $K_5$ / $K_{3,3}$ non-vacuity. |
| **`EXT-BIRK`** | **Classical Minimal Counterexample & Open Ring-Tangle Paradigm** | **`[EXTERNAL / ASSUMED]`** | *Kempe (1879), Birkhoff (1913), Bernhart (1947).* Conceptual origin of internally 6-connected (`I6C`) reduction across $\le 5$-cycles; cited directly by all five imagined proofs. |
| **`OUR-T1`** | **Kernel-Verified `I6C` Reduction, 2-Ball Immersion Rigidity, & Gauss–Bonnet $+12$** | **`[PROVEN — OUR WORK]`** | `30` modules in `FourColor/Reducibility/` (`ClaimGlue.lean`, `Contractibility.lean`) + `FourColor/Immersion/Window2BallRigidity.lean`. Eliminates $\deg \le 4$ and nontrivial separating $3/4/5$-cycles in Lean 4 without assuming external graph-minor axioms. |
| **`EXT-TAIT`** | **Tait 3-Edge-Coloring & Nowhere-Zero $\mathbb{Z}_2 \times \mathbb{Z}_2$ Flow Equivalence** | **`[EXTERNAL / ASSUMED]`** | *Tait (1880), Tutte (1954), Seymour (1981).* Historical origin of dual cubic 3-edge-coloring and nowhere-zero flow formulations. |
| **`OUR-T2`** | **Klein $V_4$ Two-Cone ($w_3 \equiv 0$) Farkas Duality & $\tau_{12}$ Symmetry Halving** | **`[PROVEN — OUR WORK]`** | [TwoConeFarkas.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/FourColor/TwoConeFarkas.lean) & [TwoConeParametricCompression.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_b_symbolic_kempe/TwoConeParametricCompression.lean) (`two_cone_c_farkas_reducible`, `tau12_symmetric_two_cone_c_farkas`). Proves the third $V_4$ pairing $\theta_3$ is universally redundant ($w_3 = 0$) and halves static Farkas verification to $\theta_1$-cubes. |

> [!CAUTION]
> **Trunk Guardrails (`[PROVEN BARRIER — OUR WORK]`):**
> - **Dropping from 2 Cones to 1 Cone (`Zero-Kempe`) fails at $d \le 14$:** [G132DiskImpossibility.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/FourColor/ZeroKempe/G132DiskImpossibility.lean) proves every finite simple-ring disk of max degree $\le 14$ on `G132Map` (`15^{12} 5^{120}`) admits a planar-span ghost blocking 1-cone linear Farkas certificates.
> - **Linear $\mathbb{F}_2$ `5-CyDC → 4-CyDC` (`Sys2`) & Half-Twisted Ribbon Surfaces fail to shortcut Kempe:** Formalized in [TwoConeParametricCompression.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_b_symbolic_kempe/TwoConeParametricCompression.lean) ([BARRIERS_CATALOG.md](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md) #9, #10).

---

## 3. Branch-by-Branch Breakdown: Proven (Ours vs. External) & Remaining Open Pieces

### Branch 0 — Locked & Extremal Finite-Catalog Lean 4 Spine (`633 → 584 → 583 → 582`)
*Status: **100% Complete Proof Already Achieved** (`Main.lean`, `Main584.lean`, `Main583.lean`); remaining items are purely optional record/interface extensions.*

- **`[EXTERNAL / ASSUMED]`**
  - **`EXT-RSST`**: *Robertson, Sanders, Seymour & Thomas (1997)* raw `633` configuration patch topologies and `32`-rule benchmark (and *Gonthier 2008* Coq formalization precedent).
- **`[PROVEN — OUR WORK]`**
  - **`OUR-0A`**: `35`-schema `{1, 2}`-weight Kirchhoff discharging (`cpVal ≤ 6` closing $d \ge 15$) + witness-free `10/10` Circular FST DP (`H9CircularDP.lean`) + in-kernel `SingleRuleK3` ear-peeler (`0` hardcoded ASTs) closing `633` in [Main.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/FourColor/Main.lean) (`95` audited footprints, `EXIT 0`), **plus newly 5/5-gate-certified `R = 33` `{1, 2}`-weight schemas (`62` oriented rules, `SCALE = 10`, `0 / 39,009` words)** on strict `RSST 633` ([certified_sparse_rsst633_s10_R33_rules.txt](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/course2_human_proof/certified_sparse_rsst633_s10_R33_rules.txt)).
  - **`OUR-0B`**: Pure-kernel Lean 4 proofs at **`N = 584 ⊂ 633`** ([Main584.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/Main584.lean), `0` custom configs) and **`N = 583`** ([Main583.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean583/Main583.lean), `50` below RSST, `6/6` zero-trust gates `EXIT 0`).
  - **`OUR-0C`**: DEC Zero-Splash 2-Hop Kirchhoff collar bridges yielding **100% Pure-RSST `N = 583 ⊂ 633`** and **Bundled `N = 582`** ([verify_sub584_record.py](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/verify_sub584_record.py) `5/5` referee gates `EXIT 0`), plus constructive `288`-sphere packing lower bound $N^* \ge 11$.
- **`[OPEN — TO DO]`** *(Optional Polish Only)*
  - **`OPEN-0A`**: Formalize Kuratowski / topological planar equivalence to `Statements.IsPlanarEuler` in upstream-`Mathlib` style.
  - **`OPEN-0B`**: Promote `SCALE = 420` DEC 2-hop `N = 582` (and active Vulcan `580/579` candidates) into Lean 4 (`lean582/`).

---

### Branch A — Course 2A: The "Consensus Human-Readable Proof" (Sparse MDL Rules + Ring Envelopes + 11 Finite-State Transfer Families)
*Synthesized from: **[Opus](conversation://6206b13d-29a7-48be-b80f-1be8b4e2dc3f)**, **[Sonnet](conversation://e203052b-c7c2-49b0-a9e4-15255b1c7abb)**, **[Hydrogen](conversation://9248458f-1c15-4604-bb90-ce311b9183cd)**, **[Neon](conversation://673d21a2-0a27-498d-9346-5ea42c05b422)**, and **[Carbon-Low](conversation://1c759657-d6cd-459e-afe2-0238cbd5030e)**.*  
*Goal: Replace hundreds of individual configuration audits and `447` fractional LP rules with **`R ≤ 25–35` transparent DEC rules**, **a compact canonical Two-Cone ring-envelope basis**, and **`11` finite-state transfer-automaton domination lemmas**.*

- **`[EXTERNAL / ASSUMED]`**
  - **`EXT-YZ`**: *Yingchareonthawornchai & Zuzic (`arXiv:2612.15100v1`)* one-sided monotone Kempe certificate validity paradigm (motivating envelope domination).
  - **`EXT-KARP`**: *Karp (1978)* minimum/maximum mean-weight cycle theorem & *Büchi / Courcelle* regular-language finite-state tree-automaton periodicity paradigm.
- **`[PROVEN — OUR WORK]`**
  - **`OUR-A1` (Envelope Monotonicity & `O(1)` Bitwise Domination):** `two_cone_d_farkas_subset_monotone` and `envelope_bitwise_and_not_certifies_d_farkas` in [TwoConeParametricCompression.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_b_symbolic_kempe/TwoConeParametricCompression.lean), plus `31/31` exact-`ℤ` static $\tau_{12}$ orbit certificates ($r = 6..11$, C-reducers `15–20×` sparser) and `5/5` Two-Cone = Three-Cone maximal envelope coincidence (`85.25%–94.31%` density across $r = 6..10$).
  - **`OUR-A2` (11-Family Structural Atlas & Universal 3-Spoke Law):** `100%` of `Main584` (`4,874 / 4,874` interior vertices) obeys $|N_R(v)| \le 3$; `455 / 584` (`77.9%`) are `tw ≤ 2` outerplanar dual trees (`240` `PathStrip`, `122` `Y-Tree`, `91` `Articulated`, `2` `H-Tree`) and `129 / 584` come from `9` wheel cores (`110` single-buried $W_5/W_6$) ([parametric_584_atlas_summary.json](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_b_symbolic_kempe/parametric_584_atlas_summary.json)).
  - **`OUR-A3` (8/12-State Transfer Automaton, `s = 3` Rank-1 State Erasure & Periodic Strips):** Exact 4-state cut-vertex & 12-state triangle-ear transfer algebra (`455/455` bit-exact), **in-kernel `12 × 12` Rank-1 state-forgetting factorization at `s = 3` bottlenecks (`earStepLeft_s3_forgets_dropped_endpoint`, `s3_shared_boundary_forces_eq`)**, derived alternating 4-arc non-crossing obstruction, `51/63` `(5,5)`-ear 8-state memory-reset law (`516/584` incidence), `DiamondTail_m` (`m = 2..8`), `Fan(d, max(3, d-3))` (`d = 5..12`), and infinite `ZigZag5_n` period-6 holonomy (`n ≥ 10` exact bit-stabilization at `|U_0| = 30`, all `n ≥ 4` Two-Cone reducible) ([Course2HumanProofClosure.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_b_symbolic_kempe/Course2HumanProofClosure.lean), [TwoConeParametricCompression.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_b_symbolic_kempe/TwoConeParametricCompression.lean)).
  - **`OUR-A4` (Arbitrary-$k$-Hop Zero-Splash DEC, Universal Karp Tail & `R = 33` on `633`):** Arbitrary-length $k$-hop degree-6 zero-splash relay conservation ([K6KalmanStinespringObservability.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_a_positivity/lean_sp2u_hilbert/K6KalmanStinespringObservability.lean)), universal arbitrary-scale Karp tail `universal_karp_tail_nonpositive` ([Course2HumanProofClosure.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_b_symbolic_kempe/Course2HumanProofClosure.lean)), and **5/5-gate-certified `R = 33` `{1, 2}`-weight schemas (`62` oriented)** on strict `RSST 633`.
  - **`OUR-A5` (`SETTLED OPEN-A1` — Exact `r ≤ 11` `Main584` D+C Pairwise Antichain Theorem):** Exhaustive $2r$-dihedral audit + `antichain_envelope_cover_lower_bound` ([Course2HumanProofClosure.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_b_symbolic_kempe/Course2HumanProofClosure.lean)) proving `0 / 1,098` compatible D-pairs (`r = 6..11`, `LB_D = 76*`) and `0 / 711` compatible C-pairs (`r = 8..11`, `LB_C = 49*`) on `Main584` (`125 / 125` distinct envelopes).
- **`[PROVEN BARRIERS TO ROUTE AROUND]`**
  - **Barrier #11 & Exact `125 / 125` `r ≤ 11` Antichain:** Refutes Opus's `≤ 4 envelopes/ring` and Sonnet's `≤ 60 total envelopes` on `Main584`'s `r ≤ 11` reducer core (`1.00×` exterior merge ratio).
  - **Klein-$V_4$ `8 / 24` Round-1 Blind 4-Arc Wall (`klein_v4_s4_eight_eight_eight_and_round1_blind`):** Refutes Carbon-Low's 1-round local `(1, 2, 3, 4)` Two-Cone fan shortcut (`(0, 1, 3, 2)` alternates only in dropped $\theta_3$, forcing $L_2 = 5..9$ cascade rounds on `Fan(d, d-3)`).
  - **Multi-Spoke C-Minimality (`100 / 358` C-Reducers Have $|X| \ge 3$):** Refutes Carbon-Low/Neon's claim that single-edge $|X| = 1$ contractions alone cover all `Main584` C-reducers without discharging adjustments.
- **`[OPEN — TO DO]` (2 Remaining Pieces Required to Close Catalog-Free Branch A)**
  1. **`OPEN-A2` — Sound Catalog-Free Generative Grammar Across All `11` Families (Especially `129` Wheel-Cores & `100` `$|X| \ge 3$` C-Targets):** Local `s = 3` Rank-1 state-forgetting and specific infinite strip/fan families are proved, but replacing all `584`/`633` per-patch ear-peeling scripts with sound symbolic automaton acceptance predicates across wheel-cores and multi-spoke C-targets remains open.
  2. **`OPEN-A3` — Close Sparse Discharging (`R ≤ 33`) Strictly into Symbolic Grammar `A2` + Lean 4 Circular DP Promotion:** Our `R = 33` `{1, 2}`-weight ruleset is 5-gate certified on the finite `RSST 633` catalog; closing discharging directly into a catalog-free symbolic Grammar `A2` (and compiling `R = 33` into Lean 4's `H9CircularDP`) remains the final unavoidability bridge to `QED-A`.

---

### Branch B — Course 1: Contraction-Free (`0`-C) Pure-D Proof ($r \le 14$ or $r \le 15$)
*Synthesized from: **Paper 3** ([SteinbergerAllDegSpine.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/lean_steinberger_r14/SteinbergerAllDegSpine.lean)) + **[Sonnet](conversation://e203052b-c7c2-49b0-a9e4-15255b1c7abb)**'s `Lemma 3` Junction-Tree Collar DP.*  
*Goal: Eliminate **all `384`/`358` C-configurations** and the entire safe-contraction graph-minor library (`Contractibility.lean`), proving 4CT via `100%` Two-Cone D-reducibility alone.*

- **`[EXTERNAL / ASSUMED]`**
  - **`EXT-STEIN`**: *Steinberger (2010, Trans. AMS)* existence of a `2,822`-configuration contraction-free (`0`-C) Pure-D unavoidable set at ring size $r \le 16$ (motivating existence benchmark; unformalized in Lean).
  - **`EXT-JT`**: Classical bounded-treewidth Junction-Tree / dynamic-programming separation on cyclic graphs (*Robertson–Seymour; Lauritzen–Spiegelhalter*).
- **`[PROVEN — OUR WORK]`**
  - **`OUR-B1` (Exact-`ℤ` `{5, 6, 7}` `r ≤ 14` Pure-D Theorem & Sharp $r = 13 \to 14$ Threshold):** Unconditionally settles `{5, 6, 7}` spheres & flat tori at $r \le 14$ with `1,821` MILP-compressed Pure-D configs ([verify_steinberger_567_r14_exact_int.py](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/verify_steinberger_567_r14_exact_int.py) `EXIT 0`, `1,001` fewer than Steinberger's $r \le 16$) and proves $r \le 13$ is impossible (`460`-tile Farkas witness).
  - **`OUR-B2` (`23`-Theorem `0`-C Pure-Kernel Lean 4 Spine):** [SteinbergerAllDegSpine.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/lean_steinberger_r14/SteinbergerAllDegSpine.lean) formalizes `0`-C Pure-D reducibility, 3-zone `(H, B, I)` Euler contradiction over `ℤ`, `d ≥ 15` tail, and Dantzig–Wolfe hull soundness (`0 sorry`, `0 native_decide`).
  - **`OUR-B3` (Clamped-`I`, High-Degree $d \ge 10$, & `z_pure = 0.0` Seam Elimination):** `147,663` `dist ≥ 2`-sound clamped `I`-tiles closed in exact `ℤ`, `0` open words on $d \ge 10$, and `M = 53` exact-`ℤ` free-`al` DW extreme points achieving crossover-verified `z_pure = 0.0` across `169,509` 2-ring shells.
  - **`OUR-B4` (64-Bit Euler-Pruned CEGAR Two-Cone Bank):** Expanded `100%` Two-Cone ($w_3 = 0$) `r ≤ 14` Pure-D bank to `12,940` configs (`1,468 → 1,276` open words on `d = 5..9`), plus active `r = 15` Two-Cone CEGAR (`13,059+` configs).
- **`[PROVEN BARRIERS TO ROUTE AROUND]`**
  - **Barrier #1 & Strict Zero-2-Ring Explosion (`11,678` Open Words):** 2-ring outer-fan shell rules are provably necessary, causing $3^{10}\text{--}3^{16}$ flat leaf branching.
  - **Barrier #12.3 (`FinB2` `9+`-Wall Saturation at Fixed Weights):** `117/120` surviving `nf ≤ 29` finite cores contain `0` remaining `r ≤ 14` Pure-D subdisks at `150k` depth.
- **`[OPEN — TO DO]` (3 Pieces Required to Close Branch B)**
  1. **`OPEN-B1` — Cyclic 2-Ring Fan Automaton / Junction-Tree DP LP Pricing (`d = 5..9`):** Complete compact `tw ≤ 3` Junction-Tree / cyclic fan DP constraints across all low-degree boundary words (`d = 5..9`), eliminating flat $3^{16}$ shell enumeration.
  2. **`OPEN-B2` — Close Final `1,276` Open Words (`r ≤ 14` JT Weight Re-Optimization vs. `r = 15` Two-Cone Bank):** Re-optimize master JT-LP transfer weights under strict `m5g < 0.600` on either the `12,940` `r ≤ 14` bank or the `r ≤ 15` Two-Cone bank (`1,276 → 0`), *or* extract an exact all-degree $r = 14$ Farkas impossibility witness proving $r = 15$ is sharp.
  3. **`OPEN-B3` — Exact-`ℤ` Rounding & Lean 4 Instantiation (+ Optional Branch A Envelope Compression):** Scale rational LP/JT dual weights to exact integers (`SCALE = 720,720,000`) and plug into `SteinbergerAllDegSpine.lean`.

---

### Branch C — Course 2B Hybrid: Bounded-Ring ($r \le 14$) DEC Flow + Symplectic $\mathfrak{sp}(2+u)$ Kalman–Stinespring Observability
*Synthesized from: **[Carbon-High](conversation://1c759657-d6cd-459e-afe2-0238cbd5030e)** + **Paper 6** (`pathway_a_positivity/`).*  
*Goal: Use fast zero-splash DEC discharging to localize positive curvature onto bounded rings ($6 \le r \le 14$), then prove `#Tait(G*) = Q_{G*}^{sp}(0) > 0` algebraically by pairing $u \in (0, 2)$ symplectic Stinespring observability with sub-unitary `[0, 1]` Bernstein excess / Kempe-core domination rather than discrete bitmask Kempe search.*

- **`[EXTERNAL / ASSUMED]`**
  - **`EXT-PENROSE`**: *Penrose (1971)* planar cubic $\mathrm{i}\,\varepsilon_{ijk}$ Levi-Civita tensor evaluation of `#Tait(G*)` at $u = 0$ ($\mathrm{USp}(2) \cong \mathrm{SU}(2)$) & *Cvitanović (2008) / Deligne (2007)* negative-dimensional continuation $\underline{\mathrm{Rep}}(O_{-2-u})$ across $u > 0$.
- **`[PROVEN — OUR WORK]`**
  - **`OUR-C1` ($k \le 5$ Global Symplectic Reflection Positivity & Equator Factorization):** Pure-kernel Lean 4 proofs ([SymplecticHilbertPositivity.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_a_positivity/lean_sp2u_hilbert/SymplecticHilbertPositivity.lean), [K6ForwardConePositivity.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_a_positivity/lean_k6_forward_cone/K6ForwardConePositivity.lean)) that $\mathcal{H}_k^{\mathfrak{sp}}(u) \succ 0$ for all $2 \le k \le 5, u > 0$, and $\mathrm{Hex33}_s(u) = F_s(u)E_s(u)$ pulls back through $k = 5$ as globally PSD on $\mathbb{R}^{130}$.
  - **`OUR-C2` ($u = 1$ Stinespring Split $\mathbb{R}^{130} = W_{80} \oplus_\perp K_{50}$ & 1-Step `Pent2` Kalman Gramian `(129, 0, 1)`):** Proved in [TwoConeParametricCompression.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_b_symbolic_kempe/TwoConeParametricCompression.lean) (`stinespring_h6_orthogonal_direct_sum_law`: `(80,0,0) + (35,14,1)`) and [K6KalmanStinespringObservability.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_a_positivity/lean_sp2u_hilbert/K6KalmanStinespringObservability.lean) ($\mathbb{Z}[D_6]$ 8-subblock dihedral partition lifting 1-step `Pent2` observability to `(129, 0, 1)`).
  - **`OUR-C3` (In-Kernel `22 × 22` Bareiss SPD, Continuous All-$u \in (0, 2)$ Exact VCA Positivity, Snark $u = 0 / u = 1$ Bridge & Full-Span `80D` Conical 5-Cut Positivity):** Proved in [K6Hex33GlobalPositivity.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_a_positivity/K6Hex33GlobalPositivity.lean) (`39` theorems, `895` LOC, `6.1%` table ratio) and [prove_u0_u1_bridge_and_conical_5cut.py](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_a_positivity/prove_u0_u1_bridge_and_conical_5cut.py): (i) in-kernel `22 × 22` strict positivity of unsymmetrized `Pent2_0 * Hex33_0` and `Bipent33_0 * Hex33_0` at $u = 1$; (ii) **100% exact zero-float Vincent–Collins–Akritas (Möbius–Bernstein) proof that all `18/18` (`108/108` by $C_6$) `(I6C * Hex33_0)` determinant polynomials have `0` real roots across the entire continuous interval $u \in (0, 2)$ in `1` Bernstein box**; (iii) **Full-Span `80 / 80`-Dimensional Conical 5-Cut Positivity** (`1,065,024 / 1,065,024` cross-Gramian entries of `Bipent33_0` strictly positive `≥ 4.13 × 10¹³ > 0` across all `1,032` primitive 1-step `I6C` 5-cut rays spanning `100%` of $\mathcal{W}_{80}$, formalized universally via `strict_conical_positivity_from_pos_rayGram` & `conical_positivity_coexists_with_linear_span_indefiniteness`); and (iv) exact snark separation (`snark_u1_positive_yet_u0_tait_zero` on `Blanuša_1` [`187,236 > 0`] and girth-5 `Dot26` [`19,947,900 > 0`], paired with `kempe_core_domination_forces_u0_tait_pos`).
- **`[PROVEN BARRIERS TO ROUTE AROUND]`**
  - **Barriers #8 & #12.1 + Snark $u = 1$ Boundary Cone:** Refutes Carbon-High's shortcuts "$q_{K_{50}}(|H\rangle_1) \ge 0$ separately" and "`#Tait = \langle K | H_r(1) | H \rangle > 0` directly at $u = 1$"; positivity must bound $K_{50}$ ghost leakage below $W_{80}$ observable norm AND bridge $u > 0$ down to $u = 0$ via sub-unitary `[0, 1]` Bernstein excess / Kempe-core domination.
- **`[OPEN — TO DO]` (2 Pieces Required to Close Branch C)**
  1. **`OPEN-C1` — Unsymmetrized $K_{50}$ Curved-Cone Leakage & Sub-Unitary `[0, 1]` Kempe-Core Domination at $k = 6$ (Paper 6 Conj. 8.2 at $k = 6$):** Prove multi-step Kalman observability domination $\|g\|_{K_{50},\mathcal{H}_6(u)} < \|p\|_{W_{80},\mathcal{H}_6(u)}$ across $u \in (0, 1]$ together with Kempe-core domination $u R(u) \le M Q(0)$ for all strict-`I6C` asymmetric 6-tangles $H$ without $C_6$ rotational averaging.
  2. **`OPEN-C2` — Bounded-Arity $k = 7..14$ Stinespring Equatorial Pullback Ladder (+ `OPEN-A3` DEC Localization):** Inductively lift the $(k \to k-1)$ Stinespring observability split across $k = 7..14$ (`dim B_7 = 822`, `dim B_8 = 6,202`, Wallach threshold $u_k^* = 2\lfloor k/2 \rfloor - 2$) on the unavoidable kernel grammar localized by DEC discharging.

---

### Branch D — Course 3: Pure Non-Discharging Algebraic $\mathfrak{sp}(2+u)$ Proof (`0` Discharging, `0` Configuration Catalog)
*Synthesized from: **Papers 4, 5, & 6** (`definition_hunt/` + `pathway_a_positivity/`).*  
*Goal: A purely representation-theoretic / sub-unitary Bernstein-excess proof that $\#\mathrm{Tait}(G^*) = Q_{G^*}^{\mathfrak{sp}}(0) > 0$ for every cyclically 6-edge-connected planar cubic graph $G^*$ with zero vertex discharging.*

- **`[EXTERNAL / ASSUMED]`**
  - **`EXT-DELIGNE`**: *Deligne (2007) / Weyl / Wallach* general all-$k$ representation theory of $\underline{\mathrm{Rep}}(O_{-2-u})$ and symplectic Schur–Weyl duality.
  - **`EXT-CHMUTOV`**: *Chmutov (2009)* generalized ribbon-graph duality / Petrie genus expansion & *Beraha–Kahane–Weiss (1978)* chromatic zero accumulation theorems.
- **`[PROVEN — OUR WORK]`**
  - **`OUR-D1` (Unconditional Low-Genus Symplectic Taylor Positivity on All `I6C` Duals):** $b_1(G) \ge 18 > 0$ ([BarNatanSlNBernstein.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/definition_hunt/BarNatanSlNBernstein.lean)), unconditional all-vertex `I6C` $b_2(T^*) \ge 228 > 0$ ([UnconditionalI6CB2AndFanoE6.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_a_positivity/lean_i6c_b2_and_fano/UnconditionalI6CB2AndFanoE6.lean)), genus-3 $b_3 \ge 3,160$ ($V_T \ge 14$), and `2,973 / 2,973` exact planar evaluations of $\widehat{W}_{\mathfrak{sp}(2+u)}$ Taylor positivity up to $V = 640$.
  - **`OUR-D2` (Uncompressed $k = 8$ `6,202 × 6,202` Wallach Staircase & `185.9M`-Tangle Vulcan Audit):** Exact GMP Bareiss inertia through $k = 8$ ($u_8^* = 4$) and `185,957,628` cyclic-planar 6-tangles + `268,435,456` closed pairings with `0` violations on 16 NVIDIA L40S GPUs.
- **`[PROVEN BARRIERS TO ROUTE AROUND]`**
  - **Paper 4 Snark $S_{70}$** (kills quantum coloring $\chi_q = 3 \implies 4\text{CT}$) & **Paper 5 $J_{84}^*$** (kills unoriented $\mathfrak{so}(N)$ positivity on `50.2%` of 4-connected duals).
- **`[OPEN — TO DO]` (Requires Closing Either Sub-Path D-Sweep `[D1 + D2]` or Sub-Path D-Genus `[D3]`)**
  1. **`OPEN-D1` — Universal Cyclic-Tangle Sweep Decomposition of `I6C` Planar Cubics:** Prove every `I6C` planar cubic graph $G^*$ admits an equatorial planar-tangle generation sweep without non-planar twists.
  2. **`OPEN-D2` — All-Arity $k \ge 6$ Symplectic Forward-Cone Positivity at $u = 1$ (Full Paper 6 Conj. 8.2):** Control the unbounded Wallach negative-inertia staircase ($u_k^* = 2\lfloor k/2 \rfloor - 2 \to \infty$ as $k \to \infty$) across arbitrary cut widths $k \ge 6$ at fixed $u = 1$.
  3. **`OPEN-D3` *(Alternative to D1+D2)* — All-Genus $g \le d$ Chmutov–Petrie Series Dominance at $u = 1$:** Extend unconditional $b_1, b_2, b_3 > 0$ (or Bernstein-basis excess positivity) across all polynomial degrees up to $u^d$ so evaluation at $u = 1$ forces $\widehat{W}_{\mathfrak{sp}(3)}(T^*) > 0$.

---

## 4. Summary Scorecard Across Branching Paths

| Branching Path | Proven by Us (`Lean 4 / ℤ`) | External / Assumed | Remaining Open Pieces | Realism & Horizon |
| :--- | :---: | :---: | :---: | :--- |
| **Branch 0: Finite-Catalog Lean 4 Spine (`633 / 584 / 583`)** | **6 core blocks (`100%` of 4CT)** | 1 (`EXT-TOP` if continuous $\mathbb{R}^2$; RSST raw geometry) | **0** required (`2` optional polish items) | **DONE & LOCKED** |
| **Branch A: Course 2A (Sparse MDL Rules + Envelopes + 11 Families)** | **8 blocks** (Trunk + `OUR-A1..A5`, `R=33` on `633`) | 2 (`EXT-YZ`, `EXT-KARP` paradigms) | **2** (`OPEN-A2` full wheel/`|X|≥3` grammar, `A3` catalog-free closure + Lean DP) | **Near-Term High-Probability Spearhead** |
| **Branch B: Course 1 (`0`-C Contraction-Free `r ≤ 14/15` Pure-D)** | **7 blocks** (Trunk + `OUR-B1..B4`, `96.8%` words closed) | 2 (`EXT-STEIN` motivation, `EXT-JT` paradigm) | **3** (`OPEN-B1` JT-DP LP, `B2` `1,276→0`, `B3` `ℤ`/Lean) | **Near-Term Compute + Algorithm Spearhead** |
| **Branch C: Course 2B Hybrid (DEC $r \le 14$ + Stinespring $u=1$)** | **6 blocks** (Trunk + `OUR-C1..C3` incl. `22×22` in-kernel SPD) | 1 (`EXT-PENROSE` / Deligne motivation) | **2–3** (`OPEN-C1` all-depth $K_{50}$ cone, `C2` $k \le 14$ ladder, + `A3`) | **Medium-Term Cross-Field Breakthrough** |
| **Branch D: Course 3 (Pure Non-Discharging $\mathfrak{sp}(2+u)$)** | **5 blocks** (Trunk + `OUR-D1..D2`) | 2 (`EXT-DELIGNE`, `EXT-CHMUTOV`) | **2–3** (`OPEN-D1 + D2` all-$k$ Wallach, or `OPEN-D3` all-genus) | **Long-Term Moonshot** |

---

## 5. Critical Referee Evaluation, Six Integrative Clues & Zero-Trust Verification Summary

Following our critical proof audit and six-clue integration (full details in [COURSE2_CLOSURE_REPORT.md](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/course2_human_proof/COURSE2_CLOSURE_REPORT.md)), the repository now comprises **`14` standalone zero-import pure-kernel Lean 4 modules (`594` pure-kernel theorems, `13,921` LOC, `audit_human_interpretability.py` `EXIT 0`)** with every provenance boundary enforced without overclaim:

1. **`OPEN-A1` & Clue 2 — Horizontal `125 / 125` `r ≤ 11` Antichain vs. `28.44×` Vertical Chord Factorization:** `0 / 1,098` compatible D-pairs (`LB_D = 76*`) and `0 / 711` compatible C-pairs (`LB_C = 49*`) across all $2r$ dihedral symmetries (`antichain_envelope_cover_lower_bound`), whereas **vertically** (`course2_vertical_1hub_factorization.py`), `455 / 455` (`100%`) outerplanar `Main584` reducers (`3,694` interior vertices) peel via `tw ≤ 2` simplicial ears onto **only `16` `I6C`-valid `(deg, s)` atoms (`3` dynamic `earStepLeft` operators `s ∈ {1, 2, 3}`)** with `≥ 2` internal `s = 3` Rank-1 splitters per reducer (`earCompose_s3_suffix_forgets_dropped_endpoint`).
2. **`OPEN-A2` & Clue 5 — `12 × 12` Rank-1 `s = 3` Suffix Erasure, `24 = 8 + 8 + 8` Law & `L_2 = L_3` Fan Cascade:** [Course2HumanProofClosure.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_b_symbolic_kempe/Course2HumanProofClosure.lean) (`36` theorems, `686` LOC, `0.0%` table ratio) proves `earCompose_s3_suffix_forgets_dropped_endpoint`, `fan_ear_unwinding_s2_to_s3_cascade`, and `klein_v4_s4_eight_eight_eight_and_round1_blind`. Full symbolic coverage of `129` wheel-cores and `100` `|X| ≥ 3` C-targets remains open.
3. **`OPEN-A3` & Clue 1 — `(N, R)` Pareto Tradeoff Frontier & Hub-Sender Localization:** `pareto_hub_sender_drop_localization` proves in zero-import Lean 4 that dropping any $d \in \{7, 8\} \to d \ge 7$ hub-sender rules preserves $d \in \{5, 6\}$ charges identically, monotonically lowers $d \ge 9$, and strictly localizes `100%` of new positive-charge witnesses to $d \in \{7, 8\}$ across the `(N, R)` Pareto frontier (`N = 579..633..`, [pareto_reducers_vs_discharging.png](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/course2_human_proof/pareto_reducers_vs_discharging.png)).
4. **`OPEN-C1` & Clues 3 & 4 — In-Kernel `22 × 22` Bareiss SPD, Continuous All-$u \in (0, 2)$ VCA, Snark $u = 0 / u = 1$ Bridge & `80D` Conical 5-Cut Copositivity:** [K6Hex33GlobalPositivity.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_a_positivity/K6Hex33GlobalPositivity.lean) (`39` theorems, `895` LOC, `6.1%` table ratio) and [prove_u0_u1_bridge_and_conical_5cut.py](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/pathway_a_positivity/prove_u0_u1_bridge_and_conical_5cut.py) prove in-kernel `22 × 22` SPD at $u = 1$, exact zero-float VCA positivity across **all continuous real $u \in (0, 2)$** (`18/18` → `108/108` pairs in `1` Bernstein box), exact snark separation (`Blanuša_1`, `Dot26`) + `kempe_core_domination_forces_u0_tait_pos`, and **`1,065,024 / 1,065,024` strict positivity of `Bipent33_0` on the full `80 / 80`-dimensional `1,032`-ray 5-cut cone** (`strict_conical_positivity_from_pos_rayGram`). Arbitrary-depth curved `K_50` leakage + `[0, 1]` excess remain open.
