# Submission, Release Choreography, and Mathlib4 Upstreaming Playbook (Accelerated Launch Edition)

**Flagship Manuscript:** *A Formal Proof of the Four-Colour Theorem on Simple Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging* (`Papers/four_colour_formal_2026/four_colour_formal_2026.pdf`)  
**Author:** Kyle Elliott Mathewson (University of Alberta)  
**Primary Venue:** *Forum of Mathematics, Pi* (Cambridge University Press — Diamond Open Access), with pre-authorized cascade to *Forum of Mathematics, Sigma*  
**arXiv Categories:** Primary `math.CO` (Combinatorics); Cross-list `cs.LO` (Logic in Computer Science)  
**Accelerated Launch Target:** **Tuesday, November 24, 2026** (09:00 MT / 11:00 ET arXiv upload → 18:00 MT / 20:00 ET announcement → Wednesday morning `math.CO` + `cs.LO` digests, clearing Monday's weekend backlog and beating Thanksgiving travel)

---

## 1. Ready-to-Send Cover Letter (*Forum of Mathematics, Pi*)

```text
Dear Managing Editor and Members of the Editorial Board,

Please find enclosed our manuscript, "A Formal Proof of the Four-Colour Theorem on Simple
Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging," which we
submit for consideration in Forum of Mathematics, Pi.

Half a century ago, Appel and Haken's 1976 proof of the Four-Colour Theorem inaugurated a
lasting tension in modern mathematics between machine certification and human mathematical
understanding. Even as machine-verified proofs matured—beginning with Gonthier's landmark
2005 Coq formalization and continuing through recent 2026 translations into Lean 4—formal
developments preserved the 1997 Robertson–Sanders–Seymour–Thomas (RSST) architecture: 633
configurations verified as independent colouring problems over cubic permutation hypermaps
rather than simple graphs, paired with multi-case high-degree hub-cap inequalities. Meanwhile,
as large-scale AI-assisted formalizations across frontline mathematics increasingly produce
hundreds of megabytes of machine-checked scripts beyond direct human inspection, a central
question for mathematics is whether formal proof kernels must inevitably trade human
comprehension for certificate volume—or whether they can instead serve as instruments of
structural compression. (Complementarily, on the algorithmic side, Inoue et al. [2026]
resolved deterministic O(n) planar 4-colouring via pen-and-paper data structures; our work
addresses the foundational mathematical structure and deductive compression of the proof.)

In this manuscript, we demonstrate the opposite trajectory on the very theorem where
computer-assisted opacity began: we present a forward strong-inductive proof of the
Four-Colour Theorem formulated and machine-checked directly over unmodified finite simple
graphs in Lean 4 (Mathlib.Combinatorics.SimpleGraph; 104 active modules, 52,209 lines of
code, 0 sorry, 0 custom axioms, 0 minimal-counterexample contradictions, and 0 reflection
axioms across all classical, specification, and soundness-bridge modules). Using the
dependent type kernel as a mathematical microscope—and isolating all 61 zero-reflection
classical planar-graph and Birkhoff reducibility modules (18,129 LOC) behind a strict
one-module import cut (`ClassicalPlanarInterface.lean`)—distills the novel Layer-4
mathematical core (`7,446` LOC top-level specs and algebra, including a `~516`-LOC novel
conceptual core, plus `14,988` LOC of zero-reflection soundness bridges) into four
transparent structural advances:

  1. Native SimpleGraph Carrier via Cellular F_2 Homology: Replacing permutation hypermaps
     with single-orbit vertex rotation systems whose cellular F_2 cycle space equals their
     facial coboundary space (H_1(Sigma(G, R); F_2) = 0, inspired by Mac Lane's 1937
     planarity criterion) yields a concise mod-two coboundary proof of vertex-Kempe
     non-crossing (`alternating_walks_intersect`), spanning-subgraph deletion closure,
     universe-polymorphic `[Fintype V]` transport, and a zero-reflection proof of the
     Five-Colour Theorem.

  2. Forward Simple-Graph Spoke-Tree Contractions (249 D + 333 CF + 51 CM = 633): Operating
     along a forward strong-induction spine on active vertex support without minimal-
     counterexample contradiction, we formalize loop-free simple-graph spoke-tree
     contractions across all 333 fold-safe (CF) and 51 merged-ring (CM) C-reducible
     configurations via iterative diagonal flips and internal 6-connectivity cycle guards.

  3. Single-Triangle Chromatic Tangle Synthesis (`seedK3` -> 79 Prime Tangles -> 633 Configs):
     Exploiting bounded two-pole planar pathwidth across configuration interiors, all 633
     RSST configurations across rings 6 <= r <= 14 factor over 79 prime four-strand boundary
     tangles (17,620 canonical entries) whose net interior curvature lies strictly in the
     quantized sixth-turn hemisphere band 0 <= sum(6 - d_v) <= 6. All 79 prime tangles—and
     hinged non-triangular spokes via a two-triangle existential gadget (`spokeGadget_iff`)—
     are synthesized and certified deductively inside the main theorem's proof term from a
     single proper triangle K_3 (`seedK3`, `glueK3`, `forgetVertex`).

  4. Human-Readable 35-Schema Discharging & Closed-Form 3-Gram Tail: Replacing hex-encoded
     rule tables and bespoke high-degree fan/hat casework, all 66 oriented positive two-ball
     Kirchhoff rules are generated on a single page from 35 one-line schemas at RSST's
     integer scale M = 10 with identically zero Karp potential. A ten-line closed-form
     three-gram bound (`cpVal <= 6`, proved with zero reflection axioms) eliminates all hubs
     of degree d >= 15 in three lines of integer arithmetic (60 - 4d <= 0), while degrees
     5 <= d <= 14 close across 39,235 canonical link words via verified local-to-global
     two-ball immersion rigidity across degree-five interior hat pinches (`walkRightPure`).

To make peer review effortless for both structural graph theorists and formal-verification
specialists, the 39-page manuscript is written in self-contained classical mathematical prose
(zero tactic scripts in the body text) and is accompanied by a Dual Referee Verification Kit
archived permanently at Zenodo (DOI: 10.5281/zenodo.XXXXXXX) and GitHub:
  - For combinatorial referees (no Lean installation required): a zero-dependency Python 3
    standard-library generator and cross-verifier (`referee_kit/verify_standalone.py`) that
    audits the 1-module `ClassicalPlanarInterface` DAG cut and independently re-verifies all
    79 `seedK3` prime tangles, all 633 D/CF/CM configurations, all 35 rule schemas (`cpVal <= 6`),
    and all 39,235 link-word certificates from first principles, paired with an interactive
    visual blueprint of every tangle and configuration.
  - For formal-verification referees: a clean cold-source Lean 4 build, pure-kernel `TriTrie`
    WHNF scaling benchmarks (`TriTrieBench.lean`), adversarial in-kernel positive/negative
    semantic probes (`SkepticalAudit.lean`, certifying K_4, K_4 + K_4, `Bool x Bool`, and the
    5-regular icosahedron while provably rejecting K_5, K_{3,3}, and genus-1 toroidal K_5),
    and external kernel replay via `lean4checker --fresh`.

We submit to Forum of Mathematics, Pi—following the precedent of Hales et al. (2017)—because
resolving the twenty-year hypermap isolation of the Four-Colour Theorem on native simple
graphs while distilling fifty years of computer-assisted casework into a single-triangle
tangle algebra and a closed-form 3-gram tail bridges structural combinatorics, topology, and
human-legible formal mathematics. Should the Editors judge a new formal proof and structural
compression of an established theorem better suited to Forum of Mathematics, Sigma, we warmly
welcome and pre-authorize direct transfer of our submission to Sigma (Discrete Mathematics
and Logic/Foundations clusters).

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

## 2. Accelerated 96-Hour Sprint & Launch Choreography (Nov 20 → Nov 24, 2026)

> **CRITICAL PRE-LAUNCH INVARIANT:** Until **07:00 MT (09:00 ET) on Launch Morning (Tuesday, Nov 24)**, `kylemath/GraphColourDeductiveSolver` **must remain PRIVATE** and **GitHub Pages must remain DISABLED**.

### Why Tuesday, Nov 24 (09:00 MT / 11:00 ET) Is the Optimal Launch Slot
1. **Clears the Nov 20 Millennium Backlog:** Submissions from Friday Nov 20 through Monday noon pile into Monday night's massive catch-up arXiv mailing (alongside intense weekend/Monday scrutiny on the Nov 20 Riemann Hypothesis & unforced Navier–Stokes Lean drops). Submitting **Tuesday morning before the 12:00 MT (14:00 ET) cutoff** lands cleanly at the top of **Tuesday night's announcement (Wednesday morning's `math.CO` + `cs.LO` digests)**.
2. **Beats the Thanksgiving Dead Zone:** arXiv suspends mailings on Thanksgiving Thursday (Nov 26). Hitting inboxes Wednesday morning (Nov 25) captures US faculty right before holiday reading time while UK/European handling editors and Mathlib maintainers are at full strength all week.

### Day-by-Day Execution Schedule (All Times in MT / ET)

#### **Day 1 — Friday, Nov 20 (Tonight): Feature Freeze & Pure-Kernel Weld**
1. Finish any active pure-kernel reflection eliminations (`VerifiedRotPure633`, `K3SynthPure79`, wildcard/pure discharging shards) in `wildcard-pure-kernel` and merge cleanly into `main`.
2. Quarantine or `.gitignore` untracked non-cone scratch directories (`SolvingFrameworkPlan/`, `backgroundMaterial/`, `tile_workshop/`, LaTeX `.aux`/`.out`) so `git status` is 100% clean.

#### **Day 2 — Saturday, Nov 21: Cold Audit & Zenodo DOI Reservation**
1. **Full Cold Verification:** Run `python3 referee_kit/verify_standalone.py`, `zsh referee_kit/run_kernel_audit.sh --cold`, `lean4checker --fresh`, and `cd docs/navigator && node check-paths.cjs && node planning.test.cjs` to `exit 0`.
2. **Reserve Permanent Zenodo DOI:** Create a draft upload at `https://zenodo.org/deposit/new` and click **"Reserve DOI"** (`10.5281/zenodo.XXXXXXX`) *without* publishing yet.
3. **Bake Reserved DOI Into Repo:** Insert the exact reserved DOI into:
   - `Papers/four_colour_formal_2026/references.bib` (`mathewson2026zenodo`),
   - Section 1 (`Cover Letter` above) & arXiv comment string below, and
   - `README.md` at the repository root.

#### **Day 3 — Sunday, Nov 22 & Monday, Nov 23: Final Manuscript Lock & Dry-Run**
1. **Rebuild Macro-Driven Assets & PDF:** Run `python3 build_paper_assets.py` followed by `pdflatex` + `bibtex` + `pdflatex` + `pdflatex` inside `Papers/four_colour_formal_2026/`, confirming `exit 0`, zero warnings, and zero overfull boxes, with all counts in `audit_macros.tex` synced to the final `.olean` build.
2. **Stage Standalone arXiv Tarball:** Package `four_colour_formal_2026.tex`, `audit_macros.tex`, `four_colour_formal_2026.bbl`, and `figures/fig1..fig4.pdf`, and test-compile in an isolated `/tmp` directory.
3. **Sync `catalogue.json` One-Liner:** Update `catalogue.json` description to match the final `633`-configuration / `35`-schema / `seedK3` architecture (keeping `demoUrl` pointed to GitHub until Step 4 on Launch Morning).
4. **Isolate `KempePaper/`:** Move `KempePaper/` out to its standalone folder/repo for its December expository submission.

#### **Day 4 — Tuesday, Nov 24 (LAUNCH DAY)**
- **07:00 MT / 09:00 ET — Public Flip, Cold Cloud CI & Zenodo Publish:**
  1. Change `kylemath/GraphColourDeductiveSolver` visibility from **Private → Public** on GitHub.
  2. Watch `.github/workflows/verify.yml` pass green on clean Ubuntu runners.
  3. Push immutable git tag `v1.0.0`, upload the `v1.0.0` release archive to the reserved Zenodo deposit, and click **Publish** so `https://doi.org/10.5281/zenodo.XXXXXXX` resolves live.
  4. **Only after public:** Enable **GitHub Pages** serving `docs/`, update `catalogue.json` `"demoUrl"` to `"https://kylemath.github.io/GraphColourDeductiveSolver/"`, and set topics via `gh repo edit --add-topic project-science,lean4,formal-verification,graph-theory,four-colour-theorem,combinatorics`.
- **09:00 MT / 11:00 ET (3h before the 12:00 MT / 14:00 ET arXiv Cutoff) — arXiv Upload:**
  1. Upload the arXiv source tarball at `https://arxiv.org/submit`.
  - Primary Category: `math.CO` (Combinatorics); Cross-List: `cs.LO` (Logic in Computer Science).
  3. **Comments:** `39 pages, 4 vector figures, 8 tables. Formalized in Lean 4 directly over Mathlib.Combinatorics.SimpleGraph (104 active modules; strict 1-module classical cut). Code, Interactive Blueprint, and zero-dependency verification kit: https://doi.org/10.5281/zenodo.XXXXXXX`.
- **18:30 MT / 20:30 ET (Announcement Night) — *Forum of Mathematics, Pi* Submission:**
  1. Immediately after `arXiv:2611.XXXXX` goes live at 18:00 MT (20:00 ET), log into Cambridge University Press's *Forum of Mathematics, Pi* portal.
  2. Upload `four_colour_formal_2026.pdf`, enter the live `arXiv:2611.XXXXX` ID and live Zenodo DOI `10.5281/zenodo.XXXXXXX`, and paste the Cover Letter from Section 1 (with the pre-authorized *Forum of Mathematics, Sigma* transfer clause).

#### **Post-Launch Accelerated Milestones**
- **Wednesday, Nov 25 Morning (Digest Day):** `arXiv:2611.XXXXX` hits `math.CO` + `cs.LO` morning digests. Post a sober, technical summary on **Lean Zulip** (`#announce` / `#mathlib4`) emphasizing human-legible compression (`seedK3`, `35` schemas, `ClassicalPlanarInterface`, `SkepticalAudit`) and inviting maintainer input on the 18-PR `SimpleGraph/PlaneMap` upstream plan.
- **Thursday, Nov 26 – Friday, Nov 27:** Fork `leanprover-community/mathlib4` (`kylemath/mathlib4`) under the Freeze-and-Fork Firewall (never touching `v1.0.0`) and open **PR 01 (`RotationSystem.Basic`, ~260 LOC)**.
- **Tuesday, Dec 8 (+2 Weeks Post-Launch, Accelerated Before Winter Break):** Submit standalone *Spin Glasses, Magic Gems, and the Four Colour Theorem* (`KempePaper`) to *The Mathematical Intelligencer* or *American Mathematical Monthly* citing the live formal flagship preprint.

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
