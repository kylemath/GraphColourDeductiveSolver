# DRAMATIC SCRIPT: THE AUDIT OF PACKET #4CT-2026

**CHARACTER**
**YUTA INOUE** (late 20s), PhD researcher in Algorithms and Structural Graph Theory (University of Tokyo / Kawarabayashi Lab, National Institute of Informatics, Tokyo). Lead co-author—with Ken-ichi Kawarabayashi, Bojan Mohar, Carsten Thomassen, Mikkel Thorup, and Yusuke Miyashita—of the FOCS 2026 $O(n \log n)$ planar 4-coloring algorithm (via 8,202 reducible configurations) and the October 2026 deterministic $O(n)$ linear-time planar 4-coloring algorithm. Quietly intense, allergic to hand-waving, intimately familiar with every ring fold, Kempe matching, and degree-5 pinch in Robertson–Sanders–Seymour–Thomas (RSST).

**SETTING**
**11:18 PM, late November. A high-floor research office at the National Institute of Informatics (Chiyoda-ku, Tokyo).**
Cold November rain streaks the dark glass overlooking Hitotsubashi. Most of the floor has gone dark; only the pale 5000K LED strip above Yuta’s desk and the twin 27-inch monitors cast crisp light over a scarred gray steel desk.

To his right sits a half-empty ceramic yunomi of roasted hojicha, a Kokuyo Campus B5 5mm-grid pad, and three Pilot Hi-Tec-C 0.4mm pens (black, red, blue). Behind him, a floor-to-ceiling magnetic whiteboard is still covered in green and red dry-erase diagrams from last month’s seminar: patches of flat degree-6 hexagonal grids ("Eulerian 0-curvature sheets"), Kempe-chain separator trees, and scrawled annotations like $\chi \le 4 \text{ in } O(n)$ and $\text{ring } \le 16 \implies \text{non-touching } \Omega(n)$.

---

## ACT I: THE UNSOLICITED ARCHIVE & THE FIRST FIVE PAGES

*[AT RISE: Yuta’s terminal shows an unpacked air-gapped referee directory: `blind_packet/`. No cover letter. No journal metadata. Just [four_colour_formal_2026.pdf](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/four_colour_formal_2026.pdf), a Lean 4 source tree (`SimpleGraph/`, `FourColor/`, `referee_kit/`), and three Python scripts. Yuta clicks open [four_colour_formal_2026.pdf](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/four_colour_formal_2026.pdf) in Zathura on his left monitor. Page 1 fills the screen.]*

**YUTA** *(reading aloud softly, brow furrowing)*:
"A Formal Proof of the Four-Colour Theorem on Combinatorially Embedded Planar Simple Graphs via Chromatic Tangles and Kirchhoff–Karp Discharging. Kyle Elliott Mathewson. Department of Psychology, Neuroscience and Mental Health Institute, and Department of Computing Science, University of Alberta. November 23, 2026."

*[He freezes with his hand on the mouse. Blinks once. Takes off his glasses, wipes a smudge with his sleeve, puts them back on, and leans six inches closer to the monitor.]*

**YUTA** *(inner monologue)*:
*Wait. Single-blind packet. Single author. Department of Psychology and Neuroscience—and Computing Science? Every three months Kawarabayashi-sensei’s inbox gets an unsolicited forty-page PDF claiming a "new elementary proof of the Four-Color Theorem" using Kempe chains or Tait’s 3-edge-coloring. Usually by page 4 they implicitly assume two Kempe swaps commute on overlapping $(0,2)$ and $(0,3)$ chains—the exact Heawood 1890 counterexample—or they forget that contracting a C-reducible configuration can fold opposite ring vertices onto an existing ambient edge.*

*Except... look at the abstract. "Lean 4... Mathlib.Combinatorics.SimpleGraph... zero custom axioms, zero sorry placeholders, and zero native-compiler reflection axioms (Lean.ofReduceBool / native_decide)... all 633 Robertson–Sanders–Seymour–Thomas configurations (249 D-reducible and 384 C-reducible)... 35 positive radius-2 flow schemas (66 oriented rules)."*

*Okay. Nobody faking a crank proof writes `Lean.ofReduceBool` in the abstract. Either there is a hidden axiom or a trivialized definition of `IsPlanar` buried in `SimpleGraph/`, or else someone actually built a second full machine-checked proof of the Four-Color Theorem twenty-one years after Gonthier.*

*[He scrolls down to Page 2 and Page 3—Table 1 ("Historical progression of Four-Colour Theorem proofs"). His eyes drop to the penultimate row of Table 1 on Page 3. He inhales sharply.]*

**YUTA** *(whispering)*:
"2026. Inoue, Kawarabayashi, Miyashita, Mohar, Thomassen & Thorup [24, 25]. Linear-time 4-colouring ($O(n \log n) \to O(n)$). 8,202 configs."

*[A small, involuntary grin tugs at the corner of his mouth. He flips fast to Page 39 in the bibliography to check [24] and [25].]*

**YUTA** *(inner monologue)*:
*He cited both the FOCS paper and our October `arXiv:2610.39753` deterministic $O(n)$ preprint—correctly distinguishing the 8,202 reducible configurations and the elimination of randomized recursion! Wait—how did he already read the October preprint thoroughly enough to contrast sequential $O(n^2)$ single-vertex discharging with linearly many reducible configurations on Page 3?!*

*Hold on. Don't get flattered just because he cited us accurately. That’s rule zero of refereeing: when an author flatters your paper on page 3, check their definitions twice as hard on page 8.*

*[He caps his red pen, uncaps the black Hi-Tec-C, and writes across the top of a fresh Kokuyo grid sheet:]*
> **AUDIT CHECKLIST — MATHEWSON 2026 (41 pp + Lean 4)**
> 1. **Trust / Build**: Does it actually build cleanly from source? Any hidden axioms, `sorry`, `unsafe`, `implemented_by`, `extern`, or broken imports?
> 2. **Definition of `IsPlanar`**: Is `IsPlanar G` faithful to finite planar simple graphs, or did he bake triangulations / 3-connectivity / Kempe-Jordan into the carrier?
> 3. **C-reducibility (`384` configs)**: RSST C-contractions (`1..4` edges) are a minefield on *simple* graphs—multi-edges, loops, ring folds, non-triangulated intermediates! How did he avoid Gonthier’s hypermap surgery?
> 4. **Kempe closures & Tangles (`633` configs)**: Ring 14 has $91{,}462$ colorings. Pure kernel `decide` without `native_decide`?! How does that not OOM Lean’s C++ kernel?
> 5. **Discharging & 2-Ball Immersion**: Positive rules only? What about degree-5 1-ring bridges and shared-apex $B_2 \to B_3$ pinches?!

---

## ACT II: THE BUILD SYSTEM & TRUST GATE — FIRST BLOOD

*[On his right monitor, Yuta opens Neovim in a split terminal inside `blind_packet/`. He opens [lean-toolchain](file:///Users/fulkanjou/GraphColour/lean-toolchain), [lakefile.toml](file:///Users/fulkanjou/GraphColour/lakefile.toml), and [lake-manifest.json](file:///Users/fulkanjou/GraphColour/lake-manifest.json).]*

**YUTA** *(scanning [lakefile.toml](file:///Users/fulkanjou/GraphColour/lakefile.toml#L1-L34), eyes narrowing immediately)*:
Wait a second. Look at [lakefile.toml](file:///Users/fulkanjou/GraphColour/lakefile.toml#L13-L34).
Lines 13 to 34:
- `[[lean_lib]] name = "FourColorReducibility" srcDir = "FourColor/Reducibility"`
- `[[lean_lib]] name = "FourColorTangles" srcDir = "FourColor/Tangles" precompileModules = true`
- `[[lean_lib]] name = "FourColorImmersion" srcDir = "FourColor/Immersion" precompileModules = true`
- `[[lean_lib]] name = "FourColorDischarging" srcDir = "FourColor/Discharging"`
- `[[lean_lib]] name = "FourColor" globs = ["FourColor.Basic", "FourColor.ClassicalPlanarInterface", "FourColor.RotSpecs633", "FourColor.VerifiedRot633", "FourColor.UnconditionalDischarging633", "FourColor.UnconditionalFourColor"]`

*[He stops dead. Flips Zathura to Page 31 (Section 7.2, "Fresh Kernel Compilation and `lean4checker` Replay") and Page 37 ("Declarations — Code and reproducibility").]*

**YUTA** *(tapping the screen sharply with the back of his pen)*:
Hold everything! Three things are wrong right here before we even read a theorem!

First: Page 6 (Section 1.4), Page 31 (Section 7.2), and Page 37 ("Declarations") all explicitly tell the referee to run `referee_kit/run_kernel_audit.sh`. Look inside `referee_kit/`! There is [SkepticalAudit.lean](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean), [TriTrieBench.lean](file:///Users/fulkanjou/GraphColour/referee_kit/TriTrieBench.lean), [verify_standalone.py](file:///Users/fulkanjou/GraphColour/referee_kit/verify_standalone.py), and [generate_from_first_principles.py](file:///Users/fulkanjou/GraphColour/referee_kit/generate_from_first_principles.py). **There is NO `run_kernel_audit.sh` anywhere in the archive!** Not even a `README.md`!

Second: Where is `SimpleGraph/` in [lakefile.toml](file:///Users/fulkanjou/GraphColour/lakefile.toml)?!

*[He opens [SimpleGraph/PlaneMap/SphericalMap.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L1-L20) and [FourColor/ClassicalPlanarInterface.lean](file:///Users/fulkanjou/GraphColour/FourColor/ClassicalPlanarInterface.lean#L1-L10).]*

**YUTA** *(groaning aloud)*:
*Mattaku...* Look at [ClassicalPlanarInterface.lean](file:///Users/fulkanjou/GraphColour/FourColor/ClassicalPlanarInterface.lean#L1-L4):
```lean
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.MinimalFrame
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalFiveColor
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalEquiv
```
And in [lake-manifest.json](file:///Users/fulkanjou/GraphColour/lake-manifest.json#L85-L93), `mathlib` is pinned to upstream `leanprover-community/mathlib4` revision `300d0e535721bc098547106fc297d8ba2a63f6bb`! Upstream Mathlib does NOT have `Mathlib.Combinatorics.SimpleGraph.PlaneMap.*`! He developed `SimpleGraph/PlaneMap/` inside a local Mathlib checkout or overlay directory using Lean 4's `module` / `public import` headers ([SphericalMap.lean:6-8](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L6-L8)), exported `SimpleGraph/` into the referee packet, and forgot to either rename the namespace away from `Mathlib.*` + register a `[[lean_lib]]` target in [lakefile.toml](file:///Users/fulkanjou/GraphColour/lakefile.toml), OR include the build script (`run_kernel_audit.sh`) that overlays `SimpleGraph/PlaneMap/` into `.lake/packages/mathlib/Mathlib/Combinatorics/SimpleGraph/PlaneMap/`! If an editor or referee types `lake build` out of the box on this archive, it fails on line 1 of `FourColor`!

And third—look at [lakefile.toml](file:///Users/fulkanjou/GraphColour/lakefile.toml#L20-L25) lines 20 and 25: `precompileModules = true` on `FourColorTangles` and `FourColorImmersion`! Yet Page 31, Section 7.2 explicitly boasts:
> *"we compiled all 217 active modules cleanly from raw `.lean` source text without C object files or dynamic libraries (`--load-dynlib`)"*

`precompileModules = true` in Lake *literally* compiles modules to C shared libraries and passes `--load-dynlib` to `lean`! Sure, the missing `run_kernel_audit.sh` probably invoked `lean` directly without `--load-dynlib`, and `precompileModules = true` doesn't add `Lean.ofReduceBool` to `#print axioms`, so it's probably an artifact from an earlier `native_decide` iteration—wait, let's check the Python scripts to see if there's archaeological residue!

*[He opens [Papers/four_colour_formal_2026/build_paper_assets.py](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/build_paper_assets.py#L250-L256) and [referee_kit/verify_standalone.py](file:///Users/fulkanjou/GraphColour/referee_kit/verify_standalone.py#L245-L295).]*

**YUTA** *(nodding slowly as he reads [verify_standalone.py:250-265](file:///Users/fulkanjou/GraphColour/referee_kit/verify_standalone.py#L250-L265) and [VerifiedRot633.lean:34-39](file:///Users/fulkanjou/GraphColour/FourColor/VerifiedRot633.lean#L34-L39))*:
Aha. Look at [verify_standalone.py:257](file:///Users/fulkanjou/GraphColour/referee_kit/verify_standalone.py#L257):
```python
"unsafe": re.compile(r"\bunsafe\b"),
```
And now look at [VerifiedRot633.lean:36](file:///Users/fulkanjou/GraphColour/FourColor/VerifiedRot633.lean#L36) (and lines 272, 364):
```lean
set_option allowUnsafeReducibility true in
attribute [local irreducible] TangleEngine.TangleDEntry.valid ...
```
Because `allowUnsafeReducibility` is camelCased, `\bunsafe\b` didn't match it! Now, to be completely fair to the author: `allowUnsafeReducibility` in Lean 4 only affects elaborator-side `[irreducible]` attributes (`Simp` / `whnf` unfolding), whereas the C++ kernel completely ignores `[irreducible]` attributes anyway—so it CANNOT compromise soundness. And he even mentions `[local irreducible]` on Page 31! He just shouldn't imply a `\bunsafe\b` regex scan proves no `Unsafe`-named options were touched without explaining *why* `allowUnsafeReducibility` is kernel-harmless. Also in [CContract.lean:327](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L327), there’s `set_option hygiene false in private macro "dne" ...`—harmless local tactic macro, also good to note.

*[He picks up the red pen and jots under Item 1 on his Kokuyo pad:]*
- **MAJOR REPRODUCIBILITY BUG**: `referee_kit/run_kernel_audit.sh` cited on pp. 6, 31, 37 is MISSING from packet!
- `lakefile.toml` lacks `SimpleGraph/` (`Mathlib.Combinatorics.SimpleGraph.PlaneMap.*` won't resolve against vanilla Mathlib `300d0e5357`!), omits the 4 companion showcase files (`SingleRuleK3`, `SimpleEquivalences`, `ConstructiveShowcase`, `TangleAlgebraShowcase`) from `FourColor` `globs`, and leaves `precompileModules = true` on lines 20 & 25 contradicting p. 31's `--load-dynlib`-free build claim!

---

## ACT III: LAYER 1 & 2 — THE HOMOLOGICAL CARRIER & SUPPORT INDUCTION

*[Yuta takes a slow sip of hojicha, switches to Zathura Pages 7–12 (Sections 2 & 3), and opens [RotationSystem.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/RotationSystem.lean), [SphericalMap.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean), [EulerSharp.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/EulerSharp.lean), [SphericalFiveColor.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalFiveColor.lean), and [SphericalEquiv.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean).]*

**YUTA** *(inner monologue, eyes widening slightly as he reads [SphericalMap.lean:45-65](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L45-L65) and [EulerSharp.lean:79-118](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/EulerSharp.lean#L79-L118))*:
*Wait... hold on. Look at how he defines a spherical map.*

*When Gonthier formalized 4CT in Coq, he worked entirely on abstract 3-tuple hypermaps $(e, n, f)$ with $e \circ n \circ f = \mathrm{id}$ and an arithmetic Euler-genus invariant, then bridged at the end to simple loopless maps. If you try to delete an edge on an inductive Tutte `PlaneMap` (`grow` / `split`), you get trapped doing induction over constructor history when the edge wasn't the last chord added.*

*Look at what Mathewson did instead in [RotationSystem.lean:38-46](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/RotationSystem.lean#L38-L46) and [SphericalMap.lean:49-53](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L49-L53):*
1. *Start directly on `G : SimpleGraph V`. No loops or multi-edges can even be represented.*
2. *Define `RotationSystem G` as an Edmonds–Tutte cyclic dart permutation `next` around each vertex (`next_fst`, `single_orbit`).*
3. *Define `R.Fills` directly as cellular $\mathbb{F}_2$ cycle-filling ($H_1(\Sigma(G,R); \mathbb{F}_2) = 0$): every even edge-indicator $\varphi \in \ker(\partial_1)$ is `faceSum R c` ($\mathrm{im}(\partial_2^*)$) for some face assignment $c : R.\text{Face} \to \mathbb{Z}_2$!*

*[He scrolls through [EulerSharp.lean:79-118](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/EulerSharp.lean#L79-L118) (`euler_sharp_connected` and `euler_upper`) and lets out a low whistle.]*

**YUTA**:
Forty lines. Literally forty lines of $\mathbb{F}_2$ rank-nullity (`Submodule.finrank_quotient_add_finrank`)!
Because $\mathrm{im}(\text{faceSum}) = \ker(\text{incidentSum})$ under `Fills`:
- $\dim_{\mathbb{F}_2} \ker(\text{faceSum}) \ge 1$ (constant $(1,\dots,1)$ sums every edge twice across the two sides of each dart), so $\mathrm{rank}(\text{faceSum}) \le F - 1$.
- $\dim_{\mathbb{F}_2} \ker(\text{incidentSum}^\top) \ge 1$ (the all-ones vertex vector annihilates every edge), so $\mathrm{rank}(\text{incidentSum}) \le n - 1$.
- Rank-nullity on $\mathbb{F}_2^E$ gives $E = \mathrm{rank}(\text{incidentSum}) + \dim \ker(\text{incidentSum}) = \mathrm{rank}(\text{incidentSum}) + \mathrm{rank}(\text{faceSum}) \le (n - 1) + (F - 1)$, i.e. $E + 2 \le n + F$!

*That is genuinely clean.* Bojan [Mohar] would love that proof—it’s pure Mohar–Thomassen *Graphs on Surfaces* [31] translated into thirty lines of Mathlib linear algebra, zero topological induction!

*[He checks [SphericalFiveColor.lean:213-254](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalFiveColor.lean#L213-L254) (`alternating_walks_intersect`).]*

**YUTA** *(smiling now)*:
And look at discrete Jordan separation for Kempe chains in [SphericalFiveColor.lean:213-254](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalFiveColor.lean#L213-L254)! Around a degree-4 vertex with cyclic neighbors $(v_0, v_1, v_2, v_3)$, if $W_{02}$ walks from $v_0$ to $v_2$, closing it through the hub $v$ gives a cycle whose $\mathbb{F}_2$ edge-indicator is filled by some $c : \text{Face} \to \mathbb{Z}_2$. Across the two hub darts $(v, v_0)$ and $(v, v_2)$, $c$ flips parity—so the two corners between $v_1$ and $v_3$ sit on opposite $\mathbb{Z}_2$ sides of $c$! Therefore ANY walk $W_{13}$ from $v_1$ to $v_3$ avoiding $v$ must cross an edge of $W_{02}$, hence share a vertex! That’s the cleanest formalization of the 5-color Kempe-chain crossing lemma I’ve ever seen.

*[Wait—Yuta’s skepticism snaps back into gear. He opens [SphericalEquiv.lean:1425-1576](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1425-L1576) and [SkepticalAudit.lean:560-660](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean#L560-L660).]*

**YUTA** *(inner monologue)*:
*Now check the trapdoor: could `R.Fills` accidentally admit non-orientable surfaces—like $\mathbb{RP}^2$? Wait: no, a `RotationSystem` only builds oriented 2-cell embeddings! Every edge has two opposite darts $d$ and $d.\text{symm}$, so the closed surface $\Sigma(G, R)$ is automatically orientable of some genus $g \ge 0$. On an orientable connected surface of genus $g$, $\dim_{\mathbb{F}_2} H_1(\Sigma_g; \mathbb{F}_2) = 2g$. So $H_1(\Sigma_g; \mathbb{F}_2) = 0 \iff 2g = 0 \iff g = 0$! Unlike $\mathbb{Z}$-homology on non-orientable surfaces where $\mathbb{F}_2$ can’t tell torsion from free rank, on orientable rotation systems $\mathbb{F}_2$-acyclic is strictly equivalent to genus zero!*

*And he didn't just assert that—in [SphericalEquiv.lean:1120-1210](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1120-L1210) (`fills_iff_nonempty_planeMap_iso`), he proved two-way map-isomorphism equivalence between `R.Fills` and inductive `PlaneMap` (`point` / `grow` / `split`) on connected graphs! Plus explicit non-circular exclusions `¬ IsPlanar (completeGraph (Fin 5))` and `¬ IsPlanar (completeBipartiteGraph (Fin 3) (Fin 3))` at [SphericalEquiv.lean:1525-1575](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1525-L1575), AND in [SkepticalAudit.lean:585-655](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean#L585-L655) he built the genus-1 torus rotation of $K_5$ ($V=5, E=10, F=5$) and proved `¬ torusK5Rot.Fills` via a non-separating meridian 3-cycle!*

*[Then Yuta pauses at [SphericalEquiv.lean:1429-1470](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1429-L1470) and frowns thoughtfully, tapping his blue pen on the grid pad.]*

**YUTA**:
Wait. Look closely at `SimpleGraph.IsPlanar` ([SphericalEquiv.lean:1429-1430](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1429-L1430)):
```lean
def SimpleGraph.IsPlanar {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ R : RotationSystem G, R.Fills
```
First, tiny presentation discrepancy: Box 2 on Page 9 writes:
`def IsPlanar {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := ∃ R : RotationSystem G, R.Fills`
—missing `[DecidableEq V]` on both `RotationSystem.Fills` and `IsPlanar`, and similarly Box 1 on Page 6 omits `[DecidableEq V]` from `four_color_theorem` ([UnconditionalFourColor.lean:133](file:///Users/fulkanjou/GraphColour/FourColor/UnconditionalFourColor.lean#L133))! Not a soundness issue since every finite type can be classically given `DecidableEq`, though wait—if someone instantiates `four_color_theorem` without a `[DecidableEq V]` instance in scope, Lean won't elaborate Box 1 as printed! In fact, in `UnconditionalFourColor.lean`, he could easily eliminate `[DecidableEq V]` from the top-level theorem using `classical`!

Second—and much deeper for a Mathlib-facing graph theory API—look at what closure properties he proved for `SimpleGraph.IsPlanar` in [SphericalEquiv.lean:1458-1524](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1458-L1524):
- Spanning subgraph closure `IsPlanar.mono` (`H ≤ G` on the *same* vertex type `V`).
- Equivalence invariance `IsPlanar.congr`.
- Disjoint union? Induced subgraphs (`G.induce s`)? Vertex deletion? **Edge contraction / graph minors?!** None of those are exposed on `SimpleGraph.IsPlanar`!
Think about how crazy that is: inside `SphericalMap.lean` (`dropLastIsolated`) and `CContract.lean` (`contract_edge'`), he ALREADY did all the hard work to delete isolated vertices and contract non-loop edges while preserving `Fills`! With maybe 80 extra lines, he could prove `SimpleGraph.IsPlanar` is **minor-closed**—which immediately gives Wagner's necessity direction ($\text{minor } K_5 \text{ or } K_{3,3} \implies \neg \text{IsPlanar } G$) for *arbitrary* graphs, not just the two concrete graphs on `Fin 5` and `Fin 3 ⊕ Fin 3`! Leaving `IsPlanar` without minor-closure or induced-subgraph closure when `contract_edge'` is sitting right there in Layer 3 is a huge missed opportunity for structural graph theory in Mathlib.

---

## ACT IV: LAYER 3 — AMBIENT-POLYMORPHIC SUPPORT INDUCTION & SIMPLE-GRAPH C-CONTRACTIONS

*[Yuta flips Zathura to Pages 11–14 (Section 3.2–3.4) and opens [MinimalFrame.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/MinimalFrame.lean), [ClaimGlue.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/ClaimGlue.lean), [CContract.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean), [CGlue.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlue.lean), and [CGlueMerge.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlueMerge.lean).]*

**YUTA** *(leaning forward, tracing lines on [MinimalFrame.lean:18-65](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/MinimalFrame.lean#L18-L65))*:
Let’s check the Birkhoff `Internally6` reduction (`Sep3`, `Sep4`, `Sep5Star`)!
Here’s the classic pain point when formalizing Birkhoff’s 5-ring reduction (`Sep5` -> `Internally6`): if a triangulation $T$ on `Fin m` has a separating 5-cycle $C$ with ≥ 2 vertices on each side, you delete one side $U$ ($|U| \ge 2$) and insert a *new* degree-5 star apex $v^*$ adjacent to the 5 vertices of $C$ so that $C$ remains triangulated on the smaller graph! If you delete $|U| \ge 2$ vertices and add 1 vertex, net vertex count drops by $|U| - 1 \ge 1$.
Look at how he encoded it in [MinimalFrame.lean:19-22](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/MinimalFrame.lean#L19-L22): instead of relabeling `Fin (m - |U| + 1)` on the fly every time, he keeps isolated deleted vertices inert on `Fin m`, allocates the star apex on `Fin (m + 1)`, and inducts on **active non-isolated support** `activeVerts T` (`|S(N)| = |S(T)| - |U| + 1 < |S(T)|`) with `SmallerColorable` quantified universally over *all* ambient widths `{m' : ℕ} (N : SphericalMap m')`!

*Wait—check if an isolated vertex on `T` can break `Triangulated T` or `Internally6 T`!*

*[He jumps immediately to [ClaimGlue.lean:20-45](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/ClaimGlue.lean#L20-L45) and [MinimalFrame.lean:115-164](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/MinimalFrame.lean#L115-L164).]*

**YUTA** *(exhaling in relief)*:
Good! `compact_sphericalMap` ([MinimalFrame.lean:115-164](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/MinimalFrame.lean#L115-L164)) strips every isolated vertex via `dropLastIsolated` *before* calling `Birkhoff` / `Triangulate` / `Internally6` (`no_isolated` holds at the compacted step `T' : SphericalMap s`), and then when `Sep5Star` produces a witness `N` with isolated vertices, induction applies to `N` which in turn compacts `N` on the next recursive step! No phantom isolated vertices inside faces of `T'`!

Now... let's check `CContract.lean` and `CGlueMerge.lean`. *This* is where informal Four-Color proofs go to die.

*[He scrolls slowly through [CContract.lean:540-650](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L540-L650) and [CGlueMerge.lean:80-229](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlueMerge.lean#L80-L229). After two minutes of silent reading, he sets his pen down and stares at the screen in genuine admiration.]*

**YUTA** *(inner monologue)*:
*Okay. Hats off. He actually thought this through from scratch.*

*When you have one of RSST’s 384 C-reducible configurations—up to 4 contracted spoke/interior edges $X$ (`1 ≤ |X| ≤ 4`)—if you delete the uncontracted interior edges first (`M0 := T.deleteEdges E_del`), the map `M0` has a big non-triangular cavity! If you relied on triangulation invariants during edge contraction, you’d be dead in the water. Look at `Sweep2` and `contract_edge'` in [CContract.lean:584-638](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L584-L638):*
- *It works on an arbitrary `SphericalMap (n + 1)` with zero triangulation hypothesis!*
- *When contracting $e = \{u, v_n\}$, if $w \neq u$ is adjacent to BOTH $u$ and $v_n$ (a common neighbor—forming a 2-face or parallel edge after contraction), `Sweep2` deletes the duplicate edge $\{w, v_n\}$ from the cellular embedding BEFORE splicing $v_n$'s cyclic dart list into $u$'s slot at `(u, v_n)`!*
- *And why does deleting $\{w, v_n\}$ never disconnect $w$ from $u$ or distort the cyclic order around $u$? Only if $\{u, v_n, w\}$ actually bounds a clean digon/triangle corner rather than trapping ambient vertices inside a separating 3-cycle $\{u, v_n, w\}$! Wait—how does he prevent a separating $\{u, v_n, w\}$?*
  *Let me check! Look at `Sweep2`: if $w$ is adjacent to BOTH $u$ and $v_n$ in `M0`, deleting the edge $\{w, v_n\}$ preserves `SphericalMap` (`deleteEdge` ALWAYS preserves `Fills` on ANY spherical map, separating cycle or not!) and preserves the underlying simple-graph quotient adjacencies (`u` is ALREADY adjacent to `w`!). Wait—that’s GENIUS!*
  *Think about why! He doesn't NEED the reduced quotient map $N$ to preserve face boundaries or triangulation! He ONLY needs $N$ to be a valid `SphericalMap` (`N.fills`) whose `SimpleGraph` adjacency `N.graph.Adj` contains every quotient edge needed to pull back a proper 4-coloring $\chi_N$ to the contracted configuration! Because `SmallerColorable T` ONLY asks for ANY `SphericalMap` $N$ with fewer active vertices (`|S(N)| < |S(T)|`) whose 4-colorability implies `T.graph.Colorable 4`!*

*[Yuta slaps his knee lightly and laughs aloud in the quiet office.]*

**YUTA**:
*Naruhodo!!* Because `SphericalMap` is closed under arbitrary `deleteEdge`, `Sweep2` can just delete ANY parallel-edge candidate $\{w, v_n\}$ whenever `M.graph.Adj u w` already holds—even if $\{u, v_n, w\}$ was a separating triangle in `M0`! Deleting $\{w, v_n\}$ keeps `Fills` intact, leaves `u` adjacent to `w` in the simple graph, and then once all parallel-edge candidates are gone, $u$ and $v_n$ have **zero** common neighbors left, so splicing $v_n$'s rotation list into the dart slot $(u, v_n)$ is a topological degree-$d$ tree-edge contraction that preserves $V - E + F = 2$ (`Fills`) unconditionally!

And then in [CGlueMerge.lean:84-225](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlueMerge.lean#L84-L225):
- For the **333 fold-safe (`CF`)** reducers, `RingD1` (ring classes have size $\le 2$ and ring-ring distance $\le 2$) + `Internally6` ($\ge 6$ separates) guarantees two ring vertices in the same contracted class can never be adjacent across an ambient chord (that would create a separating cycle of length $\le 4$ or non-facial 3-cycle!).
- For the **51 merged-ring (`CM`)** reducers (where contracting interior spokes identifies non-adjacent ring vertices at distance $\ge 3$ along the ring), if the host graph $T$ happens to have an ambient chord between two identified ring vertices $r_i, r_j$, that chord would become a self-loop in the quotient! How does `CGlueMerge` rule that out? By `NoClassChord`: any ambient chord between $r_i$ and $r_j$, combined with the interior spoke path of length $k$ (`d + 1 ≤ 5`) through $C$, would form a separating cycle in $T$ of length $\le 5$ isolating interior vertices on both sides—contradicting `Internally6 T`!

*That is completely rigorous.* Every single corner case of RSST Section 3’s C-reducibility—the exact stuff people wave their hands over in prose—is checked down to `Fin n` indices.

---

## ACT V: LAYER 4A — CHROMATIC TANGLES, `seedK3`, AND AN EXPOSITION CATCH

*[Yuta turns to Section 4 of the PDF (Pages 14–22) and opens [SingleRuleK3.lean](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean), [K3SynthDict79.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthDict79.lean), [K3SynthMarked200.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean), [PureTangleKempe.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleKempe.lean), [PureTangleSoundness.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleSoundness.lean), and [PureCerts00.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureCerts00.lean).]*

**YUTA** *(reading Section 4.1–4.3, nodding rapidly)*:
Okay, let's look at the chromatic tangle algebra from an algorithmic graph-theorist's perspective.
In our FOCS / linear-time papers [24, 25], when we verify reducibility of 8,202 configurations (up to ring size 16), the interior of every near-triangulated configuration has tiny pathwidth/treewidth—almost always pathwidth $\le 3$ sliced by 2-chords between opposite ring arcs!
Mathewson formalized that exact structural decomposition as a **4-strand chromatic tangle algebra**:
- **243 linear/bowtie D-configurations** + **384 C-configurations**: factored over just **79 prime tangle atoms** (`6 CapL + 42 Bimod + 31 CapR` in `dict79Exec`) plus **200 marked C-quotient atoms** (`mdict200`).
- **6 buried-wheel D-configurations** (`cf_11, 20, 99, 104, 108, 240`, where an interior vertex has zero ring neighbors—like Birkhoff’s diamond neighborhood or a pentagon/hexagon hub inside a second shell): cut open along a 2-pole radial seam and evaluated as a closed cyclic matrix trace $\mathrm{Tr}(W_{i_1} \cdots W_{i_k})$ over **4 single-triangle wheel-sector bimodules** (`wheelDict4Exec`)!

And how does he certify the Kempe chain closure (`cert_0 .. cert_632`) in pure kernel `decide` without `native_decide` and in only **89 KB** across `PureCerts00..63.lean`?
Look at [PureTangleKempe.lean:1-260](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleKempe.lean#L1-L260) and [TriTrieBench.lean:51-65](file:///Users/fulkanjou/GraphColour/referee_kit/TriTrieBench.lean#L51-L65):
1. Canonical $S_4$-quotient ring colorings live in a ternary Catalan matching trie (`CatTrie`), and instead of materializing $91{,}462$-bit sets at ring 14, he packs Kempe closure witnesses into **0-snapshot periodic `StrideOp` DAGs** (`PeriodicPack`: 14,226 operations total across all 633 configs!) plus RREF matching tries (`completeCatalaningsFor`), proved deductively sound in [PureTangleSoundness.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleSoundness.lean)!
2. Even more interesting: look at `SingleRuleK3` (`K3Prog.seedK3` / `glueK3` / `forgetVertex`). Over a 4-element color palette $\mathbb{Z}_2^2$, binary disequality $c(x) \neq c(y)$ is primitive-positively definable from ternary all-distinct triangles via the 2-triangle `spokeGadget` ([SingleRuleK3.lean:318-341](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L318-L341)):
$$\exists z \in \mathrm{Fin}\,4,\; \mathrm{Tri}(a,b,z) \land \mathrm{Tri}(a,z,w) \iff c(a) \neq c(b) \land c(a) \neq c(w)$$
because once $c(a) \neq c(b)$, there are TWO colors left in $\mathrm{Fin}\,4 \setminus \{c(a), c(b)\}$, so for any $c(w) \neq c(a)$ you can always pick $c(z) \in \mathrm{Fin}\,4 \setminus \{c(a), c(b), c(w)\}$! (Whereas for 3-coloring, $\exists z, \mathrm{Tri}_3(a,b,z) \land \mathrm{Tri}_3(a,z,w)$ would force $c(w) = c(b)$—that gadget literally characterizes $k \ge 4$!)

*[Suddenly Yuta stops at [K3SynthMarked200.lean:29-83](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean#L29-L83) and compares it side-by-side with Box 4 (Page 17) and Theorem 4.1 (Page 17) in Zathura.]*

**YUTA** *(pointing with his red pen at [K3SynthMarked200.lean:30-36](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean#L30-L36))*:
Aha! Caught a subtle gap between the prose in Section 4.3 / Box 4 and the actual code in [K3SynthMarked200.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean)!
Look at Box 4 on Page 17 and Theorem 4.1:
> *"For every triangle-gluing program $p$ starting at `seedK3(u,v,w)` and repeatedly adjoining triangles along existing edges... without any atomic binary edge relation."*

For the 79 prime D-tangles in [K3SynthDict79.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthDict79.lean), every atom has at least one real triangle, so it starts at `.seedK3 u v w` on three real atom vertices (`< 1000`) and uses `spokeGadget` for leftover chords.
**What happens in `mdict200` when contracting edges $X$ inside a marked C-quotient atom collapses ALL triangles in that atom, leaving only a single quotient edge $(u, v)$ or tree of edges?!**
Look at [K3SynthMarked200.lean:30-31](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean#L30-L31) and `traceMarkedProg` at lines 61–68:
```lean
def seedEdge (u v z : Nat) : K3Prog :=
  .forgetVertex (.seedK3 u v z) z
```
When `h ≥ 1000` (`Nat.ble 1000 h`), `traceMarkedProg` recognizes `.forgetVertex (.seedK3 u v z1) h` as synthesizing a **bare root edge `[(u, v)]`** by immediately existentially quantifying out a synthetic dummy vertex `z ≥ 1000` (`∃ cz : Color4, properTri ca cb cz ↔ ca ≠ cb`, `seedEdge_color4_iff` at line 192), and then attaches further edges via `spokeGadgetFlex` (`x ∈ {a, b}`, lines 34–35)!

Mathematically, that is *completely valid* inside `K3Prog`—it still uses ONLY the three constructors `.seedK3`, `.glueK3`, `.forgetVertex`, and it’s actually a cute observation that $\exists z, \mathrm{Tri}(u,v,z) \iff c(u) \neq c(v)$ handles triangle-free C-quotient atoms! **Why hide `seedEdge` and `spokeGadgetFlex` from Section 4.3 and Box 4?!** Telling the reader every atom starts from an actual triangle in $E_{\text{atom}}$ when triangle-collapsed C-quotients in `mdict200` start from `seedEdge(u, v, z_dummy)` (`z ≥ 1000`) makes Section 4.3 slightly misleading. He should state `seedEdge` explicitly right alongside `spokeGadget` in Section 4.3—it makes the CSP algebra *more* complete, not less!

---

## ACT VI: LAYER 4B & 4C — KIRCHHOFF–KARP DISCHARGING, THE LOCALITY WALL, AND 2-BALL IMMERSION RIGIDITY

*[It is now 1:05 AM. Rain taps harder against the window. Yuta stretches his shoulders, pours the last lukewarm splash of hojicha, and opens Section 5 & Section 6 of the PDF (Pages 22–30) alongside [SphericalKirchhoffKarp.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean), [DischargingData633.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DischargingData633.lean), [DampedB2Core.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedB2Core.lean), [Window2BallRigidity.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallRigidity.lean), [Window2BallChords.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallChords.lean), and [EmbWitnessToRotOcc.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean).]*

**YUTA** *(reading [SphericalKirchhoffKarp.lean:88-127](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean#L88-L127) and [DischargingData633.lean:21-76](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DischargingData633.lean#L21-L76), eyes lighting up)*:
Wait... look at `schemas35` and `cpVal` (`cp3Gram`).
In RSST [33] (and Gonthier [17]), the 32 discharging rules have signed adjustments (rules that *retract* charge in specialized neighborhoods), sender degrees up to $\ge 9$, and a tedious hub-cap lemma ("at a vertex of degree $d \ge 12$, average sector outflow is bounded using pairing arguments because single-spoke outflow can exceed $(d-6)/d$...").

Look at what Mathewson discovered here:
1. All **35 schemas (`66` oriented rules)** at integer scale $10$ have **strictly positive weights $w \in \{1, 2\}$**, and **every sender has exact degree $n_U \in \{5, 6, 7, 8\}$** (`senderDeg ≤ 8`)! Vertices of degree $\ge 9$ NEVER send a single unit of charge!
2. When you examine the maximum charge `cpVal b c dd` received by a hub $v$ of degree $d \ge 15$ along a single spoke $y_j$ given only the central 3-gram of 1-ring neighbor degrees $(y_{j-1}, y_j, y_{j+1})$ ([SphericalKirchhoffKarp.lean:91-106](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean#L91-L106)):
   - If $\deg(y_j) = 5$ ($c = 0$): $2 + \beta_5(b) + \beta_5(d') \le 2 + 2 + 2 = 6$.
   - If $\deg(y_j) = 6$ ($c = 1$): $\beta_6(b) + \beta_6(d') \le 3 + 3 = 6$.
   - If $\deg(y_j) = 7$ ($c = 2$): $\le 6$.
   - If $\deg(y_j) = 8$ ($c = 3$): $\le 4$.
   - If $\deg(y_j) \ge 9$ ($c = 4$): $0$.
   Every single sector satisfies **`cpVal ≤ 6` pointwise**, with **zero Karp shift potential ($\Phi \equiv 0$)**!
3. So for ANY vertex $v$ of degree $d \ge 15$, [SphericalKirchhoffKarp.lean:118-126](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean#L118-L126) (`karp_tail_eliminates_deg_ge_15`) is literally ONE `omega` call:
   $$10(6 - d) + \sum_{j=0}^{d-1} \mathrm{cpVal}_j \le 10(6 - d) + 6d = 60 - 4d \le 0 \quad (\forall d \ge 15)!$$

*[Yuta stands up from his chair, walks over to his whiteboard, and stares at his own dry-erase drawings of flat degree-6 hex patches next to Mathewson's formula.]*

**YUTA** *(inner monologue, mind racing)*:
*Wait a minute. Look at WHY `cpVal ≤ 6` works AND look at Section 5.1 ("The Radius-Two Locality Wall", Page 23) + Remark 4.3 ("Flat Euclidean Degree-6 Spacers", Page 16) + Section 8.3 (Page 34)!*

*He observed empirically on Page 23 that if you try to shrink RSST’s 633 configurations to $C < 586$ inside radius-2 positive discharging, the LP becomes dual-infeasible (Farkas obstruction!) because 47 configurations have identical radius-2 neighborhoods to unavoidable patches until you look at radius 3. And in Remark 4.3 he noticed that degree-6 vertices contribute $6 - 6 = 0$ Euler curvature ("flat Euclidean spacers").*

*He is SO close to seeing the algorithmic connection to our $O(n)$ paper [25], and yet in Section 8.3 (Page 34) and Section 1.1 (Page 3) he treats our linear-time algorithm as a totally separate world ("8,202 reducible configurations vs. 633 configurations for minimal trusted formal proof")!*
*Look at what his own theorem `karp_tail_eliminates_deg_ge_15` + bounded sender degree $n_U \le 8$ actually buys algorithmically:*
1. *First, even for a sequential $O(n^2)$ solver: on Page 3 he casually writes that "a sequential solver extracted from single-vertex discharging and global Kempe swaps remains in RSST’s $O(n^2)$ complexity class," and in Section 8.2 (Page 33) he advertises `ConstructiveShowcase.lean` (`computeFourColoringFromTree`) as "executable, choice-free 4-colouring." Let me check [ConstructiveShowcase.lean:35-85](file:///Users/fulkanjou/GraphColour/FourColor/ConstructiveShowcase.lean#L35-L85)!*

*[He walks back to the desk and checks [ConstructiveShowcase.lean:41-55](file:///Users/fulkanjou/GraphColour/FourColor/ConstructiveShowcase.lean#L41-L55) and lines 750–800.]*

**YUTA**:
Aha! Look at `computeFourColoringFromTree` in [ConstructiveShowcase.lean:41-45](file:///Users/fulkanjou/GraphColour/FourColor/ConstructiveShowcase.lean#L41-L45)! It ONLY lifts a 4-coloring up a **user-supplied `ReductionTree` certificate**, and the `#eval` demos in `ConstructiveShowcase` only run on 5 tiny hardcoded graphs up to the icosahedron ($n = 12$) using `ReductionTree.leaf` (`FiveColor` / small base cases) or pre-built trees—it does **NOT** implement constructive search for Birkhoff separators (`Sep3`/`Sep4`/`Sep5Star`), nor constructive positive-charge vertex selection + `DampedB2` immersion lookup, nor constructive `StrideOp` Kempe chain trace-back on `FastTangleRegistry633`! So you CANNOT actually `#eval` a 4-coloring of an arbitrary 30-vertex planar triangulation in Lean right now without an external Python oracle building the `ReductionTree`! He is mostly honest in Section 8.2 ("given an inductive `ReductionTree` certificate"), *except* calling it "Constructive Extraction" on Page 5 without clarifying that the *discharging/reducer-finding phase* and *633-config Kempe trace-back* are not wired into an end-to-end executable Lean `SphericalMap n → G.Coloring (Fin 4)` function is something I should push him to clarify (or complete—because with his bounded-degree `schemas35`, finding a positive-charge vertex and matching `DampedB2` in $O(n)$ time per step is completely constructive!).

2. *Second—back to the structural/algorithmic point in Section 5.1 and 8.3!* Why did our papers [24, 25] need 8,202 configurations instead of 633? Not because 633 fails to find ONE reducible configuration—Euler's $\sum (6 - d) = 12 > 0$ guarantees average positive charge $> 0$, which gives at least ONE positive vertex (hence $O(n^2)$ sequentially). To get $O(n \log n)$ or $O(n)$, when a huge fraction of the graph consists of flat degree-6 sheets ($\sum (6 - d) = 0$ locally!) or huge-degree hubs ($d \ge 15$ absorbing charge), single-vertex discharging can only guarantee $O(1)$ reducible configurations globally! That’s why in [24, 25] we discharge across regions bypassing flat degree-6 sheets and large hubs to find $\Omega(n)$ pairwise non-touching reducible configurations or short separating cycles! Yet look at Mathewson’s `K3Prog` / `CatTrie` / `PeriodicPack` verifier: verifying 633 configurations took only **89 KB** of `StrideOp` certificates! His compositional tangle engine (`dict79Exec` + `PeriodicPack`) is the *exact* architecture that could formally verify an 8,202-configuration linear-time parallelizable registry in Lean without blowing up kernel memory—because almost all 8,202 configurations are built from the *same* small dictionary of 4-strand prime tangles! He completely missed that punchline in Section 8.3!

*[Now Yuta checks his last major technical item—Item 5 on his checklist: **2-ball immersion rigidity and shared-apex pinches**—opening [DampedB2Core.lean:115-175](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedB2Core.lean#L115-L175), [Window2BallRigidity.lean:1-477](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallRigidity.lean#L1-L477), [Window2BallChords.lean:1-480](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallChords.lean#L1-L480), and [EmbWitnessToRotOcc.lean:390-510](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L390-L510).]*

**YUTA** *(reading closely, whispering under his breath)*:
Let's try to break `EmbWitnessToRotOcc.lean`.
Suppose `Internally6 T'` holds, hub $v = D_0.\mathrm{fst}$ has degree $5 \le d \le 14$, and we look at its 2-ball (`oneRing`, `hatV`, `fanV`).
**Attack #1: Can two non-consecutive 1-ring neighbors $y_i, y_j$ coincide?**
No—`oneRing_nodup` (`Internally6` forbids separating 2-cycles $\{v, y_i\}$).
**Attack #2: Can a 1-ring chord $\{y_i, y_j\}$ exist between non-consecutive 1-ring vertices?**
Then $\{v, y_i, y_j\}$ is a 3-cycle in `T'`. Since $y_i, y_j$ aren't consecutive around $v$, both sides of $\{v, y_i, y_j\}$ contain at least one 1-ring neighbor of $v$—so $\{v, y_i, y_j\}$ is a *separating* triangle, contradicting `Internally6 T'`! Checked in [Window2BallChords.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallChords.lean)!
**Attack #3: What if $\deg(y_j) = 5$? Then $y_j$ has only ONE outer 2-ball fan vertex (`fanV T' D0 j 0`), which equals BOTH `hatV T' D0 (j-1)` AND `hatV T' D0 j`!**
Look at [Window2BallRigidity.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallRigidity.lean) and `buildMutexCliques` in [DampedB2Core.lean:137-138](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedB2Core.lean#L137-L138)! When $\deg(y_j) = 5$, `hatV(j-1)` and `hatV(j)` alias! And if two adjacent spokes $y_j, y_{j+1}$ BOTH have degree 5, then `hatV(j-1) = hatV(j) = hatV(j+1)`—wait: if THREE consecutive spokes had degree 5, what happens? Wait: around `hatV(j)`, it's adjacent to $y_{j-1}, y_j, y_{j+1}, y_{j+2}$, which is fine, AND in `DampedB2Core.lean` `buildMutexCliques` uses single-root dominance (`c0` must conflict with every variable in the clique, without assuming mutual pairwise conflict among `cRest`) specifically because non-adjacent degree-5 bridges can alias a single 2-ball variable!
**Attack #4 (The Nasty One!): What about a radius-3 `walkRightPure` vertex `z = outerApex(u1, u2)` (`k ≥ 2000` in [EmbWitnessToRotOcc.lean:288-490](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L288-L490))?!**
Suppose a configuration `cfg` has an interior vertex at radius 3 from $v$ (outside $B_2(v)$), reached by walking a triangle out from an edge $(u_1, u_2)$ on the boundary of $B_2(v)$ (`walkRightPure`). Could THAT radius-3 vertex pinch back onto ANOTHER 2-ball vertex $w \in B_2(v)$ without creating a $\le 5$-separator?!
Think! Distance from $v$ to $u_1$ is $2$, distance from $u_1$ to $z$ is $1$, distance from $z$ to $w \in B_2(v)$ is $0$ (if $z = w$)! That gives a cycle through $(v, y_a, u_1 = w? \text{ no}, z = w, y_b, v)$ of length $2 + 1 + 2 = 5$!
And in an `Internally6` triangulation, a **5-cycle CAN exist** if one side has **at most ONE vertex**—namely a **single degree-5 vertex**!

*[Yuta’s heart skips a beat. He scrolls frantically to [EmbWitnessToRotOcc.lean:392-485](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L392-L485) (`outerApex_not_in_b2` / pinch lemmas) to see if Mathewson missed the degree-5 5-cycle exception!]*

**YUTA** *(reading lines 392–485, eyes wide, letting out a long breath)*:
He caught it! Look at [EmbWitnessToRotOcc.lean:395-475](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L395-L475) and [EmbWitnessPure.lean:80-150](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessPure.lean#L80-L150)!
If $z = \mathrm{outerApex}(u_1, u_2)$ coincided with a 2-ball vertex $w \in B_2(v)$, the 5-cycle through $v$ could ONLY fail to violate `Internally6` if it enclosed a single degree-5 vertex—forcing a specific boundary vertex to have degree 5 (`b2VarDeg = 5`) or creating a shared-apex degree-5 hat pinch, which `verifyEmbPure` explicitly forbids via the degree guards `reqs` (`b2VarDeg ≥ 6` on the stepped boundary vertices)!

*[He leans back in his chair, rubbing his eyes, genuinely impressed—while also spotting the messy magic numbers in [EmbWitnessToRotOcc.lean:1373-1425](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L1373-L1425).]*

**YUTA** *(chuckling softly)*:
Though look at the code hygiene inside [EmbWitnessPure.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessPure.lean) and [EmbWitnessToRotOcc.lean:1373-1425](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L1373-L1425):
- `0..999` for 1-ring vertices, `1000..1999` for hats/fans, `2000..2999` for radius-3 `walkRightPure` vertices, `999999` as out-of-bounds sentinel, `hd100 : degree ≤ 100` in `hasRotOcc_of_verifyEmbPure` (line 1536) calling an internal helper with `≤ 150`!
It’s 100% sound—Lean’s `omega` verifies every tag disjointness condition—but encoding `Sum` / inductive AST node types (`OneRing j | Hat j | Fan j s | Outer k`) as raw `Nat` ranges `1000`, `2000`, `999999` is classic C-programmer-writing-Lean style.

*[He also checks the Python scripts one final time—[build_paper_assets.py:250-255, 776, 789-809](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/build_paper_assets.py#L789-L809) and [generate_from_first_principles.py:2048-2084](file:///Users/fulkanjou/GraphColour/referee_kit/generate_from_first_principles.py#L2048-L2084).]*

**YUTA**:
And look at [generate_from_first_principles.py:2050-2080](file:///Users/fulkanjou/GraphColour/referee_kit/generate_from_first_principles.py#L2050-L2080) and [build_paper_assets.py:789-809](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/build_paper_assets.py#L789-L809):
- `generate_from_first_principles.py` still emits old `CertD05.lean .. CertD14.lean` (`certHexD` hex-string shards!) alongside `DampedB2Certs00..31.lean`, even though `FourColor/Discharging/` deleted `CertD*` when upgrading to human-readable `DampedB2Certs` (`Zero hex strings`, [DischargingData633.lean:6](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DischargingData633.lean#L6))!
- And `build_paper_assets.py` still has dead regex branches for `586` / `585`-config wild-shard experiments (`Wild*`). Totally benign archaeological residue from when he hit the 586-config locality wall in Section 5.1, but he should clean `generate_from_first_principles.py` so regenerating doesn't dump dead `CertD05..14.lean` hex files into `FourColor/Discharging/`.

---

## ACT VII: WRITING THE REPORT (2:14 AM)

*[Yuta pushes his Kokuyo grid pad aside—now filled with six dense pages of line-numbered notes—opens a fresh Markdown buffer `referee_report_inoue.md` in Neovim, cracks his knuckles, and begins typing steadily. Outside, the rain over Chiyoda-ku eases to a mist.]*

**YUTA** *(inner monologue as he types)*:
*Be crystal clear. First: this is NOT a crank paper, and it is NOT a Routine Port of Gonthier 2005. Formalizing the Four-Color Theorem directly on `SimpleGraph` in Lean 4 with zero `native_decide`, zero custom axioms, homological `Fills`, triangulation-free simple-graph `Sweep2` C-contractions, 79-atom chromatic tangles synthesized from `seedK3`, and a 35-schema positive flow with a 3-line $\Phi \equiv 0$ hub bound ($d \ge 15$) is a major, landmark contribution to both formalized mathematics and structural/combinatorial graph theory.*

*Second: do NOT let the broken out-of-the-box `lakefile.toml` / missing `run_kernel_audit.sh` slide! A paper whose central claim is zero-trust, fresh-from-source reproducibility MUST compile cleanly with a single command on a clean checkout without requiring the referee to reverse-engineer how `SimpleGraph/` overlays into `Mathlib.Combinatorics.SimpleGraph.PlaneMap.*` or why `precompileModules = true` is sitting in `lakefile.toml`.*

*Third: give him every exact line-by-line technical critique—`seedEdge` in `K3SynthMarked200.lean` vs. Box 4, `[DecidableEq V]` missing in Boxes 1–2, `allowUnsafeReducibility` vs. `\bunsafe\b`, minor-closure & vertex-deletion gaps on `SimpleGraph.IsPlanar`, what `ConstructiveShowcase.lean` actually computes vs. an end-to-end $O(n^2)$ or $O(n)$ algorithm, and how his tangle/flow architecture connects to flat degree-6 sheets—so the revised paper is airtight.*

---

# FORMAL REFEREE REPORT

**Manuscript Title:** *A Formal Proof of the Four-Colour Theorem on Combinatorially Embedded Planar Simple Graphs via Chromatic Tangles and Kirchhoff–Karp Discharging*
**Manuscript Length:** 41 pages (plus Lean 4 source archive and Python verification/generation scripts)
**Recommendation:** **Major Revision** *(Strong recommendation for acceptance once the build/packaging reproducibility defects and specification/exposition issues detailed below are resolved; the mathematical content and Lean 4 formalization are of landmark quality.)*

---

## 1. Overview and Assessment

This manuscript presents a complete, machine-checked proof of the Four-Colour Theorem in Lean 4 directly over `Mathlib.Combinatorics.SimpleGraph`, culminating in `FourColor.four_color_theorem` ([UnconditionalFourColor.lean:133-147](file:///Users/fulkanjou/GraphColour/FourColor/UnconditionalFourColor.lean#L133-L147)): every finite simple graph $G$ admitting a cycle-filling rotation system (`SimpleGraph.IsPlanar G`) satisfies `G.Colorable 4`, relying solely on Lean’s three foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero compiler-reflection axioms (`Lean.ofReduceBool` / `native_decide`).

Having audited both the 41-page manuscript and the underlying Lean 4 and Python source files in detail, I want to emphasize two points at the outset:

1. **Mathematical and Formal Originality:** This work is **not** a transliteration of Gonthier’s 2005/2008 Coq hypermap formalization [17, 18], nor is it a brute-force reflection wrapper around RSST [33]. At every layer of the proof—from the $\mathbb{F}_2$-homological planar carrier (`RotationSystem.Fills`), to simple-graph multi-edge C-contractions (`Sweep2` / `CGlueMerge`), to the 4-strand chromatic tangle & `seedK3` CSP algebra (`79` prime tangles + `4` wheel-sector bimodules + `200` marked C-quotient atoms + `89 KB` of `PeriodicPack` stride programs), to the strictly positive 35-schema 2-ball Kirchhoff flow (`cpVal ≤ 6`, eliminating all $d \ge 15$ hubs in three lines without a Karp shift potential)—the author introduces genuinely fresh combinatorial and proof-engineering ideas that will interest graph theorists and formalization researchers alike.
2. **Why Major Revision Is Required Before Acceptance:** Despite the strength of the Lean developments themselves, **the referee archive as packaged fails out-of-the-box reproducibility via `lake build`**, omits a shell script (`referee_kit/run_kernel_audit.sh`) explicitly cited three times in the manuscript, leaves `precompileModules = true` enabled in `lakefile.toml` in direct tension with Section 7.2’s `--load-dynlib`-free compilation claim, and contains several non-trivial discrepancies between the manuscript’s prose/boxes and the actual Lean definitions (most notably around `seedEdge` in C-quotient synthesis, typeclass signatures in Boxes 1–2, closure properties of `SimpleGraph.IsPlanar`, and the scope of constructive extraction in `ConstructiveShowcase.lean`). None of these issues cast doubt on the mathematical validity of the core proof, and all are straightforward to fix, but for a paper whose thesis is end-to-end formal auditability, they must be fixed cleanly prior to publication.

---

## 2. Major Strengths Verified in the Source Audit

1. **Homological Planar Simple-Graph Carrier (`SimpleGraph/PlaneMap/`):**
   Defining `RotationSystem.Fills` ([SphericalMap.lean:49-53](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L49-L53)) via cellular $\mathbb{F}_2$ cycle-filling ($\ker \partial_1 \subseteq \mathrm{im}\,\partial_2^*$ on oriented Edmonds–Tutte rotation systems directly over `SimpleGraph V`) avoids hypermap encoding overhead while providing effortless edge-deletion closure, a remarkably concise $\mathbb{F}_2$ rank-nullity proof of the sharp Euler inequality $E + 2 \le n + F$ ([EulerSharp.lean:79-118](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/EulerSharp.lean#L79-L118)), a 40-line discrete Jordan separation proof for alternating Kempe chains ([SphericalFiveColor.lean:213-254](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalFiveColor.lean#L213-L254)), and a full two-way map-isomorphism equivalence with inductive Tutte-style `PlaneMap`s on connected graphs ([SphericalEquiv.lean:1120-1210](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1120-L1210)).
2. **Triangulation-Free Simple-Graph C-Contractions (`CContract.lean`, `CGlue.lean`, `CGlueMerge.lean`):**
   Contracting $1 \le |X| \le 4$ spoke/interior edges of RSST’s 384 C-reducible configurations directly on simple graphs is notoriously delicate because deleting uncontracted interior edges creates non-triangular cavities and contracting edges creates parallel edges or potential ring folds. The `Sweep2` / `contract_edge'` construction ([CContract.lean:584-638](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L584-L638)) cleanly pre-deletes parallel-edge candidates using `SphericalMap.deleteEdge` before splicing dart cycles, requiring zero intermediate triangulation assumptions. Together with the `333 CF` (`RingD1`) vs. `51 CM` (`NoClassChord` under `Internally6`) split in [CGlueMerge.lean:84-225](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlueMerge.lean#L84-L225) and ambient-polymorphic active-support induction (`|S(N)| < |S(T)|`, [MinimalFrame.lean:19-65](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/MinimalFrame.lean#L19-L65)) for degree-5 star-apex insertion (`Sep5Star`), this is a textbook formalization of Birkhoff + RSST C-reducibility.
3. **4-Strand Chromatic Tangles, Cyclic Wheel Traces, and Pure-Kernel `PeriodicPack` Certificates:**
   Decomposing all 633 RSST configurations into 79 prime tangles (`dict79Exec`), 4 single-triangle wheel-sector bimodules (`wheelDict4Exec` for the 6 buried wheels `cf_11, 20, 99, 104, 108, 240`), and 200 marked C-quotient atoms (`mdict200`), all deductively synthesized from `K3Prog` (`SingleRuleK3`) and paired with 89 KB of 0-snapshot periodic `StrideOp` Kempe certificates (`PureCerts00..63.lean`, [PureTangleSoundness.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleSoundness.lean)), completely eliminates monolithic per-configuration DFS inside Lean’s kernel.
4. **Strictly Positive 35-Schema Discharging, Zero-Potential $d \ge 15$ Tail, and 2-Ball Immersion Rigidity:**
   Replacing RSST’s signed 32-rule system with 35 strictly positive schemas (`66` oriented rules, $w \in \{1,2\}$, sender cutoff $n_U \le 8$, [DischargingData633.lean:21-60](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DischargingData633.lean#L21-L60)) yields a pure 3-gram sector bound `cpVal ≤ 6` ($\Phi \equiv 0$) that discharges all hubs $d \ge 15$ via $10(6-d)+6d = 60-4d \le 0$ ([SphericalKirchhoffKarp.lean:118-126](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean#L118-L126)). Crucially, the bridge from damped 2-ball subtree certificates (`DampedB2Core.lean`) to genuine rotation-preserving embeddings (`HasRotOcc` in [EmbWitnessToRotOcc.lean:1532-1547](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L1532-L1547)) rigorously handles both degree-5 1-ring bridges (`buildMutexCliques` single-root dominance, [DampedB2Core.lean:137-138](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedB2Core.lean#L137-L138); [Window2BallRigidity.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallRigidity.lean)) and degree-5 shared-apex $B_2 \to B_3$ `walkRightPure` pinches ([EmbWitnessToRotOcc.lean:392-485](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L392-L485)).

---

## 3. Major Issues Requiring Revision

### Major Issue 1: Broken Out-of-the-Box Build Configuration (`lakefile.toml`) and Missing `referee_kit/run_kernel_audit.sh`
1. **Missing audit script:** The manuscript explicitly instructs readers/referees to execute `referee_kit/run_kernel_audit.sh` in three places: Section 1.4 (p. 6), Section 7.2 (p. 31), and Declarations (p. 37). **This file does not exist in `referee_kit/`** (nor is there a `README.md` documenting build steps).
2. **Unresolvable `SimpleGraph/` imports in `lakefile.toml`:** All Layer 1–2 files sit in `SimpleGraph/PlaneMap/*.lean` using Lean 4 `module` headers and are imported across `FourColor/` under the namespace `Mathlib.Combinatorics.SimpleGraph.PlaneMap.*` (e.g., [ClassicalPlanarInterface.lean:1-4](file:///Users/fulkanjou/GraphColour/FourColor/ClassicalPlanarInterface.lean#L1-L4)). However, [lake-manifest.json](file:///Users/fulkanjou/GraphColour/lake-manifest.json#L85-L93) pins upstream `mathlib4` commit `300d0e535721bc098547106fc297d8ba2a63f6bb` (which does not contain `PlaneMap`), and [lakefile.toml](file:///Users/fulkanjou/GraphColour/lakefile.toml#L13-L34) declares **no `[[lean_lib]]` target for `SimpleGraph/`**! Running `lake build` on a clean checkout of this archive will immediately fail to resolve `Mathlib.Combinatorics.SimpleGraph.PlaneMap.*` unless the user manually copies/symlinks `SimpleGraph/PlaneMap` into `.lake/packages/mathlib/Mathlib/Combinatorics/SimpleGraph/` or manually constructs `LEAN_PATH`.
   - *Fix:* Either move `SimpleGraph/PlaneMap/` under a self-contained library root declared in `lakefile.toml` (so `lake build` works cleanly against unmodified upstream Mathlib `300d0e5357` with zero manual file copying!), or provide a working `run_kernel_audit.sh` **and** fix `lakefile.toml` so standard `lake build` succeeds out of the box. Also add the 4 companion modules (`SingleRuleK3`, `SimpleEquivalences`, `ConstructiveShowcase`, `TangleAlgebraShowcase`) and `referee_kit/SkepticalAudit.lean` as explicit Lake targets (`globs` in [lakefile.toml:32](file:///Users/fulkanjou/GraphColour/lakefile.toml#L32) currently excludes them!).
3. **`precompileModules = true` vs. Section 7.2’s `--load-dynlib`-free claim:** Lines 20 and 25 of [lakefile.toml](file:///Users/fulkanjou/GraphColour/lakefile.toml#L20-L25) set `precompileModules = true` on `FourColorTangles` and `FourColorImmersion`. In Lake, `precompileModules = true` compiles modules into native shared libraries loaded via `--load-dynlib`, directly contradicting Section 7.2 (p. 31: *"we compiled all 217 active modules cleanly from raw `.lean` source text without C object files or dynamic libraries (`--load-dynlib`)"*). Since the proof uses zero `native_decide`, `precompileModules = true` appears to be a leftover setting—remove it from `lakefile.toml` so default `lake build` matches Section 7.2’s guarantee.

### Major Issue 2: Incomplete Account of `seedEdge` and `spokeGadgetFlex` for Triangle-Free Marked C-Quotients (Section 4.3 & Box 4, pp. 16–18)
Section 4.3, Box 4 (p. 17), and Theorem 4.1 state that every tangle atom across all 633 configurations is synthesized by starting from a triangle `seedK3(u, v, w)` in the atom graph and adjoining triangles along existing edges (`glueK3`), using the 2-triangle `spokeGadget` to eliminate leftover binary chords *without any atomic binary edge constructor*.

While this literally describes the 79 prime D-tangles in [K3SynthDict79.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthDict79.lean), inspecting [K3SynthMarked200.lean:29-83](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean#L29-L83) reveals that when spoke contractions $X$ in a marked C-quotient atom (`mdict200`) collapse all triangles into a single edge or forest, the synthesis program actually starts from:
```lean
def seedEdge (u v z : Nat) : K3Prog := .forgetVertex (.seedK3 u v z) z
```
using a synthetic helper vertex `z ≥ 1000` (`Nat.ble 1000 h` in `traceMarkedProg`, lines 61–68) together with `spokeGadgetFlex` (lines 34–35). Mathematically, `seedEdge` is *still* a valid derived term inside the 3-constructor `K3Prog` grammar ($\exists c_z \in \mathrm{Fin}\,4, \mathrm{Tri}(c_u, c_v, c_z) \iff c_u \neq c_v$, proved at `seedEdge_color4_iff`, line 192), which is quite neat! However, omitting `seedEdge` and `spokeGadgetFlex` from Box 4 and Theorem 4.1 misleads a careful reader who realizes that C-quotient atoms need not contain any surviving triangle. Please state `seedEdge` and `spokeGadgetFlex` explicitly in Section 4.3 and Box 4.

### Major Issue 3: API Completeness of `SimpleGraph.IsPlanar` (Section 2 & Section 7.4)
The specification boundary in Section 7.4 (pp. 31–32) candidly explains why topological Jordan–Schoenflies and Kuratowski/Whitney sufficiency are left to future work. However, even *purely within combinatorial graph theory*, `SimpleGraph.IsPlanar` ([SphericalEquiv.lean:1429-1430](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1429-L1430)) currently lacks basic structural closure lemmas beyond spanning subgraphs (`IsPlanar.mono`, `H ≤ G` on fixed `V`, line 1458) and graph isomorphism (`IsPlanar.congr`, line 1479):
- There is no theorem that `IsPlanar G` is closed under **induced subgraphs** (`G.induce s`) or **vertex deletion**!
- There is no theorem that `IsPlanar G` is closed under **edge contraction / graph minors**, even though `SphericalMap.dropLastIsolated` ([SphericalMap.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean)) and `CContract.contract_edge'` ([CContract.lean:618](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L618)) already implement all the underlying dart-splicing machinery!
Adding induced-subgraph closure and single-edge-contraction (minor) closure for `SimpleGraph.IsPlanar`—or, at minimum, explicitly noting their absence in Section 7.4—would substantially strengthen the claim that `SimpleGraph.IsPlanar` is ready as a general-purpose Mathlib specification (and would immediately lift `not_isPlanar_K5` and `not_isPlanar_K33` from the two fixed graphs `Fin 5` and `Fin 3 ⊕ Fin 3` to all graphs containing $K_5$ or $K_{3,3}$ as a minor!).

### Major Issue 4: Clarifying Constructive Extraction vs. Algorithmic Complexity & Flat-Sheet Locality (Sections 1.1, 5.1, 8.2, 8.3)
1. **Scope of `ConstructiveShowcase.lean`:** On p. 5 (Contribution 5) and Section 8.2 (pp. 33–34), `ConstructiveShowcase.computeFourColoringFromTree` ([ConstructiveShowcase.lean:41-45](file:///Users/fulkanjou/GraphColour/FourColor/ConstructiveShowcase.lean#L41-L45)) is presented as executable, choice-free 4-colouring. While `computeFourColoringFromTree` is indeed choice-free *given an external `ReductionTree`*, Lean does **not** currently contain an executable function `SphericalMap n → G.Coloring (Fin 4)` that *constructs* the `ReductionTree` on arbitrary planar graphs (find Birkhoff $\le 5$-separators $\to$ find positive-charge vertex under `schemas35` $\to$ match `DampedB2` immersion $\to$ run constructive `StrideOp` Kempe chain swaps for the 633 RSST configurations; the `#eval` examples in `ConstructiveShowcase.lean` only exercise graphs up to $n=12$). Please make explicit in Section 1.1, Contribution 5, and Section 8.2 that `ConstructiveShowcase` is a **certificate-driven coloring lifter** rather than a self-contained end-to-end executable $O(n^2)$ 4-coloring solver.
2. **Deeper connection between Section 5.1 ("Radius-Two Locality Wall"), Remark 4.3 ("Flat Degree-6 Spacers"), and Linear-Time 4-Coloring [24, 25]:** Section 8.3 (p. 34) contrasts the 633-configuration proof with recent $O(n \log n)$ and deterministic $O(n)$ algorithms [24, 25] (which use 8,202 reducible configurations) purely in terms of proof size vs. asymptotic runtime. Two structural points are worth highlighting in Section 5.1 / 8.3:
   - First, why single-vertex radius-2 positive discharging stalls on flat degree-6 regions (`6 - 6 = 0` in Remark 4.3) is intimately related to why sequential RSST discharging is $\Theta(n^2)$: Euler’s global $+12$ charge surplus can only guarantee $O(1)$ reducible configurations when buffered by large flat degree-6 sheets or high-degree hubs, whereas [24, 25] bypass flat sheets and large hubs to locate $\Omega(n)$ independent reducible configurations or short separating cycles per round.
   - Second, your compositional 4-strand prime-tangle & `PeriodicPack` architecture (`89 KB` for 633 configurations) scales sublinearly in configuration count because larger reducible configurations share the same bounded-pathwidth 4-strand prime tangles—making your tangle engine a natural formal verification backend if one ever wished to machine-check the 8,202-configuration linear-time reducer family!

---

## 4. Minor Technical & Editorial Corrections (Line-by-Line)

1. **Missing `[DecidableEq V]` in Boxes 1 & 2 (pp. 6, 9):**
   - Box 1 (p. 6) prints `theorem four_color_theorem {V : Type*} [Fintype V] (G : SimpleGraph V) ...`, whereas [UnconditionalFourColor.lean:133](file:///Users/fulkanjou/GraphColour/FourColor/UnconditionalFourColor.lean#L133) requires `[Fintype V] [DecidableEq V]`.
   - Box 2 (p. 9) omits `[DecidableEq V]` from both `RotationSystem.Fills` ([SphericalMap.lean:49](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L49)) and `SimpleGraph.IsPlanar` ([SphericalEquiv.lean:1429](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1429)). Either align Boxes 1–2 verbatim with the Lean signatures, or better yet, discharge `[DecidableEq V]` via `Classical.decEq V` in a top-level wrapper theorem so `four_color_theorem` genuinely needs only `[Fintype V]`!
2. **Static lexical scan vs. `allowUnsafeReducibility` and `hygiene false` (p. 31):**
   - Section 7.2 (p. 31) states that static scanning confirmed zero `unsafe` tokens while mentioning `[local irreducible]` in `VerifiedRot633.lean`. In [VerifiedRot633.lean:36, 272, 364](file:///Users/fulkanjou/GraphColour/FourColor/VerifiedRot633.lean#L36), setting `[local irreducible]` on structure projections requires `set_option allowUnsafeReducibility true`, which evades [verify_standalone.py:257](file:///Users/fulkanjou/GraphColour/referee_kit/verify_standalone.py#L257)’s word-boundary regex `\bunsafe\b`. Note explicitly in Section 7.2 that `allowUnsafeReducibility` only governs elaborator unfolding hints (ignored by the C++ kernel) and therefore cannot affect soundness. Similarly, note or remove `set_option hygiene false` on the local `dne` macro in [CContract.lean:327](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L327).
3. **Dead `CertD05..14.lean` hex-shard generator in `referee_kit/generate_from_first_principles.py`:**
   - Lines 2048–2084 of [generate_from_first_principles.py](file:///Users/fulkanjou/GraphColour/referee_kit/generate_from_first_principles.py#L2048-L2084) still write legacy hex-encoded certificate shards `CertD05.lean .. CertD14.lean` (`certHexD`), which are no longer part of `FourColor/Discharging/` (superseded by `DampedB2Certs00..31.lean`), and [build_paper_assets.py:776, 789-809](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/build_paper_assets.py#L789-L809) retains dead fallback branches for `586`/`585`-config `Wild*` shards. Please remove this dead code so running `generate_from_first_principles.py` leaves the source tree clean.
4. **Magic integer tag ranges in `EmbWitnessPure.lean` / `EmbWitnessToRotOcc.lean`:**
   - Encoding 1-ring (`< 1000`), 2-ball hat/fan (`1000..1999`), radius-3 `walkRightPure` (`2000..2999`), and sentinel (`999999`) indices as raw `Nat` constants alongside `hd100 : degree ≤ 100` ([EmbWitnessToRotOcc.lean:1373-1425, 1536](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L1373-L1425)) is sound because `omega` verifies disjointness at every step ($d \le 14 \ll 100$), but documenting this 3-tier `Nat` encoding briefly in Section 6.4 (around Box 6, p. 30) will save code auditors considerable surprise when reading `EmbWitnessToRotOcc.lean`.
5. **Dual Country-Colouring Bridgelessness Hypothesis (Section 8.1, p. 33):**
   - Good precision in [SimpleEquivalences.lean:199-241](file:///Users/fulkanjou/GraphColour/FourColor/SimpleEquivalences.lean#L199-L241) requiring `hBridgeless : ∀ d : M.Dart, M.faceOf d ≠ M.faceOf d.symm` on `faceColorable_four_iff_two_even_subgraphs` (since a bridge has the same face on both sides and forces $\varphi_1(e) = \varphi_2(e) = 0$ on any cycle-filled coloring). Make sure the prose sentence in Section 8.1 (p. 33, item 2) explicitly mentions "bridgeless" alongside `FaceColorable M 4`, matching the Lean theorem!

---

*[AT CLOSE: 3:02 AM. Yuta saves `referee_report_inoue.md`, scrolls from top to bottom one last time, nods quietly to himself, closes his laptop lid halfway, picks up his empty yunomi, and switches off the desk lamp. Outside, the lights of Tokyo glisten softly through the wet glass.]*

**[END OF SCENE]**