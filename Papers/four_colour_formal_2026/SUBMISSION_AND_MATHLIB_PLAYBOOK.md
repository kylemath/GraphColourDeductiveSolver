# Submission, Release Choreography, and Mathlib4 Upstreaming Playbook

**Flagship Manuscript:** *A Formal Proof of the Four-Colour Theorem on Simple Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging* (`Papers/four_colour_formal_2026/four_colour_formal_2026.pdf`)  
**Author:** Kyle Elliott Mathewson (University of Alberta)  
**Primary Venue:** *Forum of Mathematics, Pi* (Cambridge University Press — Diamond Open Access), with pre-authorized cascade to *Forum of Mathematics, Sigma*  
**arXiv Categories:** Primary `math.CO` (Combinatorics); Cross-list `cs.LO` (Logic in Computer Science)

---

## 1. Ready-to-Send Cover Letter (*Forum of Mathematics, Pi*)

```text
Dear Managing Editor and Members of the Editorial Board,

Please find enclosed our manuscript, "A Formal Proof of the Four-Colour Theorem on Simple
Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging," which we
submit for consideration in Forum of Mathematics, Pi.

Every machine-verified proof of the Four-Colour Theorem over the past two decades—beginning
with Gonthier's landmark 2005 Coq formalization and continuing through its 2026 port into
Lean 4 (corun1024/4ct)—verifies the 1997 Robertson–Sanders–Seymour–Thomas (RSST) proof:
633 D-reducible configurations verified by independent subgraph backtracking over cubic
permutation hypermaps rather than simple graphs. While permutation triples streamlined
early proof-assistant algebra, they isolated formal four-colour theory from standard graph
libraries and left both the 633 interior colourability tables and the infinite high-degree
discharging tail structurally monolithic. (Complementarily, on the algorithmic side, Inoue,
Kawarabayashi, Miyashita, Mohar, Thomassen, and Thorup [arXiv:2610.39753] recently resolved
deterministic O(n) planar 4-colouring via pen-and-paper data structures; our contribution
addresses the foundational mathematical structure and deductive compression of the proof
itself rather than asymptotic colouring speed.)

In this manuscript, we present a new, compositional mathematical proof of the Four-Colour
Theorem formulated and machine-verified directly on unmodified finite simple graphs in
Lean 4 (Mathlib.Combinatorics.SimpleGraph, 141 active modules). Using the formal proof
kernel as a mathematical microscope—where every informal geometric shortcut or linear-
programming relaxation had to crystallize into a clean discrete invariant—revealed four
structural advances of broad interest across combinatorics, topology, and logic:

  1. Native SimpleGraph Carrier via F_2 Homology: Replacing permutation hypermaps and
     point-set curve axioms with Saunders Mac Lane's algebraic planarity criterion
     (H_1(Sigma; F_2) = 0 on vertex rotation systems) yields a 30-line coboundary parity
     proof of vertex-Kempe non-crossing (`alternating_walks_intersect`), spanning-subgraph
     deletion closure, and a zero-reflection proof of the Five-Colour Theorem across a
     reusable 47-module foundation.

  2. Single-Triangle Chromatic Tangle Algebra (`seedK3`): Exploiting bounded planar
     pathwidth across two-pole interior cuts, all configuration interiors across rings of
     length up to r = 14 factor over 74 prime four-strand boundary tangles (15,567 canonical
     entries). Rather than running 586 independent backtracking solvers, all 74 prime
     tangles—and bare non-facial quotient spokes via a two-triangle existential gadget
     (`spokeGadget_iff`)—are generated deductively inside the main theorem's proof term from
     a single proper triangle K_3 using a three-constructor relational language (`seedK3`,
     `glueK3` under Klein 4-group XOR, and `forgetVertex`).

  3. Zero-Axiom 5-Gram Karp Tail Elimination: Coupled to a skew-symmetric 281-rule two-hop
     Kirchhoff dart flow at integer scale M = 2,520, relaxing unconstrained two-ring fans
     reduces arbitrary cyclic spoke neighbourhoods of degree d >= 9 to closed walks on the
     5^5 = 3,125-edge de Bruijn digraph. Lean's pure kernel verifies with zero axioms
     (`karpPotentialCheck_ok`) that every 5-gram transfers at most 1,512 / 2,520 = 0.6 Euler
     units, eliminating all hubs of degree d >= 16 via 6 - 0.4d < 0 and replacing pages of
     bespoke hub-cap inequalities with three lines of integer arithmetic.

  4. Sub-633 Unavoidable Registry at the Locality Phase Transition (C = 586, R = 281):
     Mapping the 2D (C, R) Benders phase diagram identifies a sharp radius-two locality wall
     near C ~ 588. Freezing at (586, 281) compresses the unavoidable set 47 configurations
     below RSST's 633 via loop-free fold-safe (309 CF) and merged-ring (50 CM) spoke-tree
     contractions on SimpleGraph (`CGlueMerge`), paired with local-to-global two-ball
     immersion rigidity (`walkRightPure` resolution of degree-5 outer boundary pinches).

To make peer review frictionless for both structural graph theorists and formal-verification
specialists, the manuscript is written in self-contained classical mathematical prose (zero
tactic scripts in the text) and is accompanied by a Dual Referee Verification Kit archived
permanently at Zenodo (DOI: 10.5281/zenodo.XXXXXXX) and GitHub:
  - For combinatorial referees (no Lean installation required): a single-file, zero-
    dependency Python 3 standard-library verifier (`referee_kit/verify_standalone.py`) that
    independently re-executes all 74 `seedK3` tangle derivations, all 281 discharging rules,
    all 3,125 5-gram Karp bounds, and all 42,328 canonical link words in ~10 seconds,
    paired with an interactive visual atlas of all 74 prime tangles and 586 configurations.
  - For formal-verification referees: a clean 141-module cold-source build, adversarial
    in-kernel positive/negative probes (`SkepticalAudit.lean`, certifying K_4 and the
    5-regular icosahedron while provably rejecting K_5 and its genus-1 toroidal rotation
    system), and external kernel replay via `lean4checker --fresh`.

We submit to Forum of Mathematics, Pi—following the precedent of Hales et al. (2017)—because
resolving the twenty-year hypermap isolation of the Four-Colour Theorem on native simple
graphs while compressing interior reducibility to a single triangle and high-degree
discharging to a finite de Bruijn bound bridges structural combinatorics, algebraic topology,
and machine-checked mathematics. Should the Editors judge a new formal proof and algebraic
compression of an established theorem better suited to the specialist scope of Forum of
Mathematics, Sigma, we warmly welcome and pre-authorize direct transfer of our submission to
Sigma (Discrete Mathematics and Logic/Foundations clusters).

Suggested Handling Editors / Areas:
  - Discrete Mathematics / Structural Graph Theory & Formalized Mathematics
    (e.g., Prof. Daniel Kral, Prof. Henry Cohn, Prof. Kevin Buzzard, or Prof. Jeremy Avigad)

Thank you very much for your time and consideration.

Sincerely,

Kyle Elliott Mathewson, Ph.D.
Professor, Department of Psychology, Neuroscience and Mental Health Institute,
and Computing Science Programme
University of Alberta, Edmonton, AB, Canada
kyle.mathewson@ualberta.ca
```

---

## 2. Launch Choreography & Privacy-to-Public Checklist

> **CRITICAL PRE-LAUNCH INVARIANT:** Until Step 2 at `09:00` on Launch Morning, `kylemath/GraphColourDeductiveSolver` **must remain PRIVATE** and **GitHub Pages must remain DISABLED**.

### Step 1 — T-Minus 48 Hours (Private Dry-Run & Reserved DOI)
1. **Verify Clean Workspace & Freeze Tag:** Confirm zero precompiled scratch `.dylib` files exist in git status, non-cone experimental directories are archived cleanly away from the 141-module build cone, and local cold verification (`python3 referee_kit/verify_standalone.py` and `./referee_kit/run_kernel_audit.sh --cold`) exits `0`.
2. **Reserve Permanent Zenodo DOI:** Create a new draft upload on Zenodo (`https://zenodo.org/deposit/new`), click **"Reserve DOI"** to obtain `10.5281/zenodo.XXXXXXX` *without* publishing yet, and insert that exact DOI string into:
   - `Papers/four_colour_formal_2026/references.bib` (`mathewson2026zenodo`),
   - Section 1 (`Cover Letter` above), and
   - `README.md` at the repository root.
3. **Final Manuscript Rebuild:** Run `python3 build_paper_assets.py` followed by `pdflatex` + `bibtex` + `pdflatex` + `pdflatex` inside `Papers/four_colour_formal_2026/`, confirming `exit 0`, zero warnings, and zero overfull boxes. Build the clean arXiv tarball (`four_colour_formal_2026.tex`, `audit_macros.tex`, `four_colour_formal_2026.bbl`, `figures/fig1..fig4.pdf`).

### Step 2 — Launch Morning, 09:00 ET (Public Flip, Cold Cloud CI & Zenodo Publish)
1. **Flip Repository Public:** Change `kylemath/GraphColourDeductiveSolver` visibility from Private to Public on GitHub.
2. **Verify Cold Cloud CI:** Watch `.github/workflows/verify.yml` execute on a clean Linux runner (`verify_standalone.py` + cold Lean 4 build + `SkepticalAudit.lean` + `lean4checker --fresh`) to green checkmarks.
3. **Tag `v1.0.0` & Publish Zenodo Record:** Push immutable git tag `v1.0.0`, upload the `v1.0.0` release archive to the reserved Zenodo deposit, and click **Publish** so `https://doi.org/10.5281/zenodo.XXXXXXX` resolves immediately.
4. **Enable GitHub Pages & Update Catalogue Metadata:** Only *after* the repository is public:
   - Enable GitHub Pages serving `docs/` (`Interactive Proof Blueprint & 74-Tangle / 586-Config Atlas`),
   - Update `catalogue.json` `"demoUrl"` to `"https://kylemath.github.io/GraphColourDeductiveSolver/"`,
   - Add repository topics via `gh repo edit --add-topic project-science,lean4,formal-verification,graph-theory,four-colour-theorem,combinatorics`.

### Step 3 — Launch Morning, 11:00 ET (arXiv Submission Before 14:00 ET Cutoff)
1. Upload the arXiv source package to `https://arxiv.org/submit`.
2. Select **Primary Category:** `math.CO` (Combinatorics) — ensuring immediate visibility in the morning digest read by structural graph theorists alongside Robertson–Seymour and Inoue et al.
3. Select **Cross-List Category:** `cs.LO` (Logic in Computer Science) — reaching the interactive theorem proving community simultaneously.
4. Set **Comments:** `29 pages, 4 vector figures, 8 tables. Formalized in Lean 4 directly over Mathlib.Combinatorics.SimpleGraph (141 modules). Code and zero-dependency verification kit: https://doi.org/10.5281/zenodo.XXXXXXX`.

### Step 4 — Announcement Night, 20:30 ET (*Forum of Mathematics, Pi* Submission)
1. Immediately upon the permanent `arXiv:2611.XXXXX` identifier going live at 20:00 ET, log into Cambridge University Press's *Forum of Mathematics, Pi* editorial portal.
2. Upload `four_colour_formal_2026.pdf`, enter the live `arXiv:2611.XXXXX` ID and live Zenodo DOI `10.5281/zenodo.XXXXXXX`, and paste the Cover Letter from Section 1 (including the pre-authorized *Forum of Mathematics, Sigma* transfer clause).

### Step 5 — Day +1 Morning (Lean Zulip Technical Showcase)
1. Post a concise, strictly technical summary in the Lean Zulip (`#mathlib4` / `#announce`):
   - State the exact `SimpleGraph` signatures (`sphericalMap_four_color`, `planeMap_four_color`, `spherical_four_color_fintype`) and unmodified `SimpleGraph.Colorable 4` check.
   - Contrast architecturally with `corun1024/4ct` (native `SimpleGraph` + $\mathbb{F}_2$ coboundaries + `seedK3` 4-strand tangles + 0-axiom 5-gram Karp tail vs. RSST hypermap port).
   - Invite maintainer feedback on the 18-PR Wave 1–3 Mathlib4 upstreaming roadmap below.
2. **+6 Weeks Post-Launch (Expository Spin-Out):** Keep *Spin Glasses, Magic Gems, and the Four Colour Theorem* (`KempePaper`) in its own standalone repository and submit to *The Mathematical Intelligencer* or *American Mathematical Monthly* six weeks after the formal flagship establishes the deductive baseline.

---

## 3. Mathlib4 Upstreaming Plan: 18 Bite-Sized PRs Across Waves 1–3

> **FREEZE-AND-FORK FIREWALL:** Never modify `kylemath/GraphColourDeductiveSolver` (`v1.0.0`) to chase upstream Mathlib4 naming changes during peer review. On **Day +2**, create a separate clean fork (`kylemath/mathlib4`, branch `feat/planemap-*`) tracking `leanprover-community/mathlib4:master` and submit Layer 1 (`SimpleGraph/PlaneMap`, `0` `native_decide` axioms across all 37 active modules) in **18 self-contained PRs of ~200–350 LOC each**.

| PR # | Wave | Proposed `Mathlib.Combinatorics.SimpleGraph.*` Module | Source File(s) in Layer 1 | Est. LOC | Core Definitions & Theorems Landed |
| :--- | :--- | :--- | :--- | :---: | :--- |
| **PR 01** | Wave 1 | `RotationSystem.Basic` | `RotationSystem.lean` (Part 1) | ~260 | `SimpleGraph.RotationSystem`, vertex dart orbits, `neighborRotation`, `neighbor_period_eq_degree` |
| **PR 02** | Wave 1 | `RotationSystem.Face` | `RotationSystem.lean` (Part 2), `FaceCorner.lean` | ~290 | `faceNext`, `Face` orbits, `Corner`, `sum_face_lengths_eq_twice_card_edges` |
| **PR 03** | Wave 1 | `PlaneMap.EraseInsert` | `ErasePermutation.lean`, `InsertPermutation.lean`, `RotationInsert.lean` | ~310 | Cyclic permutation splicing for dart insertion and erasure |
| **PR 04** | Wave 1 | `PlaneMap.Construction` | `Construction.lean` (Part 1: `grow`) | ~320 | Corner leaf attachment `growGraph`, `grow`, `grow_face_count` ($\Delta V = \Delta E = 1, \Delta F = 0$) |
| **PR 05** | Wave 1 | `PlaneMap.Split` | `Construction.lean` (Part 2: `split`), `RotationSplit.lean` | ~340 | Same-face chord insertion `splitGraph`, `split`, `split_face_count` ($\Delta E = \Delta F = 1$) |
| **PR 06** | Wave 1 | `PlaneMap.Basic` | `PlaneMap.lean`, `Examples.lean` | ~330 | Inductive `PlaneMap`, `euler_sphere` ($V + F = E + 2$), `edge_bound` ($E \le 3n - 6$), `exists_degree_le_five`, cycles & `tetrahedron` |
| **PR 07** | Wave 1 | `PlaneMap.JordanEven` | `Jordan.lean`, `JordanFace.lean`, `JordanSplit.lean`, `JordanEven.lean` | ~350 | Mod-2 incidence `edgeIncidence`, coboundary lifting across `grow`/`split`, `PlaneMap.even_is_face_sum` |
| **PR 08** | Wave 2 | `SphericalMap.Basic` | `JordanCycle.lean`, `SphericalMap.lean` | ~240 | `RotationSystem.Fills` ($H_1(\Sigma; \mathbb{F}_2) = 0$), `SphericalMap`, zero-assumption coercion `SphericalMap.ofPlaneMap` |
| **PR 09** | Wave 2 | `SphericalMap.Delete` | `RotationDelete.lean`, `DeleteVertex.lean`, `SphericalDelete.lean` | ~310 | `eraseEdge`, `subgraph_closed`, `isolate_closed` (closure of $\mathbb{F}_2$ filling under arbitrary edge/vertex deletion) |
| **PR 10** | Wave 2 | `SphericalMap.JordanWalk` | `JordanWalkParity.lean`, `JordanSides.lean`, `JordanTwoSides.lean` | ~340 | Cycle two-sidedness via $\mathbb{F}_2$ face potentials and `alternating_walks_intersect` |
| **PR 11** | Wave 2 | `Coloring.Kempe` | `Coloring/Kempe.lean`, `FourColorExtension.lean` | ~300 | Bichromatic vertex Kempe component swaps on `SimpleGraph`, `four_colour_hopposite`, $\deg \le 4$ extension |
| **PR 12** | Wave 2 | `SphericalMap.Degree` | `SphericalDegree.lean`, `SupportTransport.lean` | ~290 | $\mathbb{F}_2$ rank-nullity sharp Euler inequality on `SphericalMap`, active support transport onto `Fin |S|` |
| **PR 13** | **Wave 2** | **`SphericalMap.FiveColor`** | `FiveColorSeparation.lean`, `SphericalFiveColor.lean`, `FiveColorTheorem.lean` | **~330** | **Milestone Theorem: Standalone Five-Colour Theorem (`SphericalMap.five_color` & `PlaneMap.five_color_theorem`, `0` reflection axioms)** |
| **PR 14** | Wave 3 | `SphericalMap.BridgeFills` | `RotationBridgeFills.lean` | ~240 | Preservation of `RotationSystem.Fills` under cut-edge bridge insertion between components |
| **PR 15** | Wave 3 | `SphericalMap.FaceChord` | `FaceChord.lean`, `RotationSplitFills.lean`, `SphericalChordInsert.lean` | ~320 | Existence of non-adjacent corners on faces of length $\ge 4$ ($\delta \ge 2$) and preservation of `Fills` under chord splits |
| **PR 16** | Wave 3 | `SphericalMap.Completion` | `SphericalCompletion.lean`, `SphericalFourContact.lean` | ~260 | `exists_triangulated_completion_min_five` and monotonic 4-colouring pullback to arbitrary spherical maps |
| **PR 17** | Wave 3 | `PlaneMap.Icosahedron` | `Icosahedron.lean` | ~310 | Explicit 12-vertex, 30-edge, 5-regular `Icosahedron.sphericalMap` witness |
| **PR 18** | Wave 3 | `SphericalMap.ToroidalCounterexample` | `SkepticalAudit.lean` (Section 4) | ~210 | Explicit genus-1 cyclic `RotationSystem` on $K_5$ ($V - E + F = 0$) with proof of `¬ k5TorusRotation.Fills` |
