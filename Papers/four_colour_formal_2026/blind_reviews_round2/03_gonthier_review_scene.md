# Dramatic Script & Formal Referee Report — Georges Gonthier

---

## DRAMATIC SCRIPT: *THE PILLOWCASE AND THE POTENTIAL*

### CHARACTER
**GEORGES GONTHIER** (early 60s) — Senior Researcher, formal verification pioneer, architect of the 2005 Coq formalization of the Four-Colour Theorem and the 2012 Feit–Thompson Odd Order Theorem proof, creator of SSReflect and small-scale reflection. Methodical, soft-spoken, understatedly witty, allergic to handwaving, with an x-ray eye for both algebraic elegance and proof-engineering sleight of hand.

### SETTING
Late November evening, 21:40 CET. A quiet, book-lined study near the Plateau de Saclay outside Paris. Cold rain ticks steadily against tall French casement windows. On an oak desk sits a green-shaded brass banker’s lamp, a small white porcelain demitasse of espresso (already lukewarm), a black Waterman fountain pen uncapped beside a squared Clairefontaine pad, and a Linux workstation with two crisp 27-inch monitors.

On the left monitor: `zathura` displaying [four_colour_formal_2026.pdf](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/four_colour_formal_2026.pdf).
On the right monitor: an Emacs frame split into Lean 4 and Python buffers rooted at the air-gapped referee archive `blind_packet/`.

---

### ACT I: THE PACKET AND THE PROVOCATION

*[Gonthier adjusts his spectacles, scrolls to page 1 of [four_colour_formal_2026.pdf](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/four_colour_formal_2026.pdf), and reads the title aloud in a quiet murmur.]*

**GONTHIER**
*"A Formal Proof of the Four-Colour Theorem on Combinatorially Embedded Planar Simple Graphs via Chromatic Tangles and Kirchhoff–Karp Discharging."* Kyle Elliott Mathewson… *Department of Psychology, Neuroscience and Mental Health Institute, and Department of Computing Science, University of Alberta.*

*[He pauses, one eyebrow lifting half a centimetre, and reaches for his espresso.]*

**GONTHIER** *(inner monologue)*
Psychology and Neuroscience—and Computing Science. Every three years an editor sends me a Four-Colour manuscript from outside combinatorics, and ninety-nine times out of a hundred it ends on page four with Kempe’s 1879 double-swap bug disguised in linear algebra. Yet this packet came with 217 Lean 4 modules, 129,572 lines of source, and a standalone Python verifier. Nobody hallucinates 130,000 lines of kernel-checked type theory by accident. Unless—let us be immediately suspicious—there is an `axiom`, a `sorry`, a `native_decide` hiding behind a C shim, or a vacuous definition of `IsPlanar` that secretly proves the theorem only for trees.

*[He scrolls down to Box 1 on page 2, then to Table 1 on page 4, where the left column is headed **"Coq Hypermap Proof (Gonthier, 2008)"** and the right column **"Present Lean 4 Proof"**.]*

**GONTHIER** *(smiling faintly, reading Table 1, p. 4)*
"Top-level carrier: Planar hypermaps (darts)" versus "Mathlib `SimpleGraph V` + `RotationSystem`." "Simple-graph bridge: External translation layer" versus "Direct (`IsPlanar.colorable_four`)." "Discharging rule set: RSST 32 rules (signed, hub-cap)" versus "66 oriented positive 2-ball rules ($w \in \{1,2\}$)." "High-degree tail: Degree-specific hub-cap bounds ($d \ge 12$)" versus "Closed-form Karp bound: $60 - 4d \le 0$ for all $d \ge 15$."

*[He sets the cup down with a soft click and picks up his fountain pen.]*

**GONTHIER** *(inner monologue)*
Bold. Very bold, Monsieur Mathewson. First, you are slightly uncharitable to my 2005 Coq development on one point—we *did* formalize the topological bridge from open rectilinear patches in $\mathbb{R}^2$ (`real.v`, `plainmap.v`, ` Jordan`/`Euler` on planar subdivisions), we did not merely stop at abstract hypermaps! Let us see what *your* `IsPlanar` actually says before we award points for "no external translation layer."
Second… *zero* `native_decide`? Pure Lean kernel reduction across all 633 RSST configurations and all discharging enumerations in 14.3 minutes? And eliminating hub-caps for $d \ge 15$ in closed form?
If that last claim is genuine—and not hidden behind a 50,000-case special table—I will tip my hat to you. Formalizing Robertson, Sanders, Seymour, and Thomas’s `hubcap` bounds in Coq took months of my life I shall never get back.

*[He flips to the terminal buffer in Emacs and opens the top-level files first—always audit from the root theorem inward.]*

---

### ACT II: WHERE DID JORDAN GO? (LAYERS 1 & 2)

*[Gonthier opens [ClassicalPlanarInterface.lean](file:///Users/fulkanjou/GraphColour/FourColor/ClassicalPlanarInterface.lean#L29-L74), [UnconditionalFourColor.lean](file:///Users/fulkanjou/GraphColour/FourColor/UnconditionalFourColor.lean#L121-L150), [PlaneMap.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap.lean#L288-L337), [RotationSystem.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/RotationSystem.lean#L38-L106), and [SphericalMap.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L49-L115). His eyes narrow as he reads lines 38–106 of `RotationSystem.lean` and lines 49–60 of `SphericalMap.lean`.]*

**GONTHIER** *(reading `SphericalMap.lean` L49–60)*
```lean
def Fills : Prop :=
  ∀ z : G.edgeSet → ZMod 2,
    (∀ v : V, ∑ d : G.Dart, (if d.fst = v ∧ z (R.edgeOfDart d) = 1 then (1 : ZMod 2) else 0) = 0) →
    ∃ c : R.Face → ZMod 2, ∀ d : G.Dart, z (R.edgeOfDart d) = c (R.faceOf d) + c (R.faceOf d.symm)
```

*[He stops scrolling. Slowly, a genuine smile spreads across his face. He draws a tiny 2-cell complex on the Clairefontaine pad: $C_2 \xrightarrow{\partial_2^*} C_1 \xrightarrow{\partial_1} C_0$ over $\mathbb{F}_2$, and underlines $\ker \partial_1 = \operatorname{im} \partial_2^*$.]*

**GONTHIER** *(inner monologue)*
*Tiens.* Mac Lane’s 1937 algebraic planarity criterion, formulated cohomologically on the cellular 2-complex $\Sigma(G, R)$: every $\mathbb{F}_2$-circulation $z \in Z_1(G; \mathbb{F}_2)$ is the coboundary $\delta c$ of a face 0-cochain $c : F(R) \to \mathbb{F}_2$. That is $H_1(\Sigma(G,R); \mathbb{F}_2) = 0$!
Wait—let me see why he chose *this* instead of Euler characteristic $V - E + F = 2c$!

*[He opens [SphericalFiveColor.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalFiveColor.lean#L189-L255) and [EulerSharp.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/EulerSharp.lean#L79-L132), scrolling rapidly.]*

**GONTHIER** *(murmuring aloud)*
Look at `eraseEdge` when you delete an edge $e$ separating faces $f_1, f_2$… If you define spherical maps by Euler’s formula $V - E + F = 2c$, deleting $e$ requires a case split on whether $e$ is a bridge—splitting a connected component while $f_1 = f_2$—or a non-bridge merging $f_1 \neq f_2$ inside one component. Worse, if you define `PlaneMap` inductively by Tutte’s `edgeless` / `grow` / `split` constructors—which he *also* has in `PlaneMap.lean`!—then deleting an arbitrary edge forces you to replay and commute the entire construction history!
Whereas with `R.Fills`… if $z'$ is an $\mathbb{F}_2$-cycle on $G \setminus \{e\}$, you extend $z'$ by $0$ on $e$. That is still a cycle on $G$! So `R.Fills` hands you $c : F(R) \to \mathbb{F}_2$ with $0 = z(e) = c(f_1) + c(f_2)$ over $\mathbb{F}_2$, hence $c(f_1) = c(f_2)$! The face potential descends *verbatim* across the merged face orbit!

*[He taps the pad twice with the back of his pen, delighted.]*

**GONTHIER** *(inner monologue)*
That is *very* clean. In 2004 I used hypermaps $(\sigma_e, \sigma_n, \sigma_f)$ with $\sigma_e \sigma_n \sigma_f = \mathrm{id}$ because dart walkups (`Moebius` surgeries) preserve the genus invariant algebraically on permutations without loops or parallel edges bothering us. If you insist on staying directly on `SimpleGraph V`—loopless, symmetric, no parallel edges—hypermap walkups fight the type invariant at every step. Using $H_1(\Sigma; \mathbb{F}_2) = 0$ on a `RotationSystem` gives you hereditary closure under edge deletion almost for free, and look at [EulerSharp.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/EulerSharp.lean#L79-L132): forty lines of `Module.finrank` rank-nullity over `ZMod 2` (`finrank_range_add_finrank_ker` on `incidenceAll` and `boundaryLinear` with `coordSum`) to get $|E| + 2 \le n + |F|$ whenever $G$ has an edge!

*[He pauses, squinting skeptically at `RotationSystem.lean` L43–45 and `SphericalEquiv.lean`.]*

**GONTHIER** *(inner monologue)*
Hold on. Never fall in love with a definition before trying to break it.
What if $G$ is disconnected? On a torus with a pinch point, or two disjoint components—say a toroidal $K_5$ union an isolated vertex? Wait: `H_1 = 0` is additive over connected components! If one component has genus $g \ge 1$, it has $2g$ independent non-bounding $\mathbb{F}_2$-cycles on that component, and extending them by $0$ to the rest of $G$ still violates `R.Fills`!
What about pseudo-surfaces—two spheres pinched at a cut-vertex $v$? Wait: `RotationSystem.cyclic` ([RotationSystem.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/RotationSystem.lean#L44-L45)) forces *all* darts at $v$ to form a **single** cyclic orbit under `next`! You cannot put two separate umbrellas at $v$.
Still—did he prove equivalence with inductive `PlaneMap`, or just assert it in prose?

*[He opens [SphericalEquiv.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1196-L1210) and [SkepticalAudit.lean](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean#L616-L659).]*

**GONTHIER**
Line 1204 of `SphericalEquiv.lean`:
```lean
theorem connected_iff_exists_planeMap_mapIso {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    G.Connected ∧ (∃ R : G.RotationSystem, R.Fills) ↔
      ∃ (P : PlaneMap) (_ : Fintype P.Vertex) (_ : DecidableEq P.Vertex)
        (_ : DecidableRel P.graph.Adj), Nonempty (MapIso G P.graph)
```
Both directions! Forward by induction on `PlaneMap` (`edgeless`, `grow`, `split`), converse by spanning-tree/chord surgery reconstructing `PlaneMap` from `R.Fills`. Plus `not_isPlanar_K5`, `not_isPlanar_K33`, `PlaneMap.isPlanar`, `Outerplanar.isPlanar`, and in `SkepticalAudit.lean` L616–659 (`k5TorusRotation_not_fills`), he explicitly embeds $K_5$ on the flat torus ($V=5, E=10, F=5$) and exhibits the meridian 3-cycle $0\text{–}1\text{–}2\text{–}0$ crossing each of two faces once to refute `Fills` without touching Euler’s formula.

*[He jots a note on his pad: **"1. `RotationSystem.Fills` + `SphericalEquiv` = rock solid. BUT check Section 1.1 & Section 7.4 framing!"**]*

**GONTHIER** *(inner monologue)*
Now let us be fair and precise on the specification boundary, because Section 1.1 (p. 3) and Table 1 (p. 4) slightly overplay their hand against Coq 2005, even though Section 7.4 (p. 35) later confesses the truth.
In [PlaneMap.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap.lean#L290-L291):
```lean
def IsPlanar (G : SimpleGraph V) : Prop :=
  ∃ R : G.RotationSystem, R.Fills
```
If I hand a classical graph theorist an abstract finite `SimpleGraph V` defined purely by its adjacency matrix—say, defined by forbidden minors or by straight-line coordinates in $\mathbb{R}^2$—to invoke `G.IsPlanar.colorable_four`, the user *still* has to construct a combinatorial `RotationSystem` and prove `R.Fills`! Until Kuratowski’s sufficiency theorem ($\{K_5, K_{3,3}\}$-minor-free $\implies \text{IsPlanar}$) or Fáry / Jordan–Schönflies is formalized in Mathlib, `IsPlanar` is a **combinatorial-embedding** predicate, just as the paper’s title honestly says (*"on Combinatorially Embedded Planar Simple Graphs"*), even if Table 1’s row *"External translation layer vs. Direct"* makes it sound as if no bridge is ever needed from geometry. And in Coq 2005, our top-level theorem quantified over subdivisions of $\mathbb{R}^2$ by open rectilinear patches—so we *did* cross from continuous $\mathbb{R}$ topology into hypermaps! He must state that contrast accurately in Section 1.1 and Table 1.

---

### ACT III: CONTRACTION WITHOUT LOOPS—AND ARCHAEOLOGICAL STRATA IN LAYER 3

*[Gonthier turns to Section 3 of the PDF (pp. 12–16) and opens [MinimalFrame.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/MinimalFrame.lean#L18-L64), [ClaimGlue.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/ClaimGlue.lean#L24-L90), [CContract.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L188-L822), [CGlue.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlue.lean#L1-L240), and [CGlueMerge.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlueMerge.lean#L194-L229).]*

**GONTHIER** *(reading `MinimalFrame.lean` L18–25)*
```lean
def SmallerColorable (m : ℕ) (M : SphericalMap m) : Prop :=
  ∀ (m' : ℕ) (N : SphericalMap m'),
    N.support.card < M.support.card → N.graph.Colorable 4
```

*[He nods approvingly.]*

**GONTHIER** *(inner monologue)*
Clever! Look at why `SmallerColorable` quantifies over *both* a fresh ambient dimension `m' : ℕ` and `N : SphericalMap m'` with smaller active `support.card` (non-isolated vertices). When you hit a separating 5-ring (`Sep5Star`), Birkhoff’s reduction deletes one side ($\ge 2$ vertices in an internally 6-connected triangulation) and caps the pentagon with a *new* degree-5 apex vertex inside `Fin (m + 1)`. If you inducted naively on `m`, `m + 1` would go *up*! By measuring `support.card`, `support.card` drops by at least $2 - 1 = 1$ while the ambient type moves cleanly from `Fin m` to `Fin (m + 1)`. And because `four_color_of_smaller_gate` is constructive strong induction on `support.card`, he never has to formalize a global `MinimalCounterexample` object or invoke De Bruijn–Erdős compactness.

*[Now he scrolls into [CContract.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean). Suddenly he frowns, scrolling back and forth between lines 188–466, line 329, lines 500–750, and lines 770–822.]*

**GONTHIER** *(leaning closer to the right monitor)*
Wait a minute. What is going on in `CContract.lean`?
Look at line 4:
`# C-Reducibility Edge & Subgraph Contraction on SphericalMap (Long Table, 19 Oct 2026)`
And look at lines 229–466: `SweepInv`, `sweep_init`, `sweep_step`, `contract_edge`, and at line 329:
```lean
local macro "dne" : tactic => `(tactic| Classical.byContradiction fun h => ?_)
```
Wait—I remember seeing `"dne"` mentioned in the PDF!

*[He flips `zathura` to page 31, Section 7.1, and simultaneously opens [verify_standalone.py](file:///Users/fulkanjou/GraphColour/referee_kit/verify_standalone.py#L280-L289) at line 280!]*

**GONTHIER** *(reading `verify_standalone.py` L280–288 aloud, half-laughing)*
```python
# Allow the single benign local Classical.byContradiction shorthand `macro "dne"`
if "macro \"dne\"" in line:
    continue
```
And in the manuscript, page 31: *"the sole local syntax shorthand in the proof cone is a one-line `Classical.byContradiction` wrapper in `CContract.lean`."*
Wait… let me check who actually *calls* `contract_edge` or `contract_subgraph1`!

*[He checks `CContract.lean` L468–765 (`Sweep2`, `contract_edge'`, `contract_subgraph_gen`) and checks `CGlue.lean` and `CGlueMerge.lean`!]*

**GONTHIER** *(laughing out loud, scribbling rapidly on his pad)*
*Mais non!* `Sweep`, `contract_edge` (L437), and `contract_subgraph1` (L774) are **completely dead code**!
Look at the comment right there on line 470 of `CContract.lean`:
*"Why `Sweep2` is needed for multi-edge (`|X| ≥ 2`) contraction: `contract_edge` requires `Triangulated M`, which can be broken after the first contraction if an existing common neighbor creates a 2-gon collapse; `Sweep2` drops `Triangulated M` altogether!"*
He wrote `Sweep` first—using `macro "dne"` on line 329—discovered when $|X| \ge 2$ that contracting the first spoke edge on a loopless `SimpleGraph` can create a parallel edge that `Sweep2` simply skips (`by_cases hadj : M.Adj a (w i)` at L505, erasing `b (w i)` without re-inserting `a (w i)`!), rewrote the entire engine cleanly as `Sweep2` + `contract_edge'` + `contract_subgraph_gen` (which uses *zero* macros!), and then **forgot to delete the superseded 330 lines of `Sweep`, `contract_edge`, and `contract_subgraph1`**—and even wrote a special exemption in `verify_standalone.py` and in Section 7.1 of the paper to excuse a macro that is only used inside dead code!

*[He shakes his head with affectionate exasperation, then checks `CGlue.lean` L200–212, `CGlueMerge.lean` L225–229, and `Window2BallRigidity.lean` L470–477.]*

**GONTHIER** *(inner monologue)*
More lab-notebook fossils!
- [CGlue.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlue.lean#L202-L211): comments referencing *"921 of the 1,010 on Studio head `3cfd7f18`"* and *"Job 26"*.
- [CGlueMerge.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlueMerge.lean#L228-L229) and [Window2BallRigidity.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallRigidity.lean#L475-L477): live `#print axioms` commands left at the bottom of library files inside the build cone!
- And look at [build_paper_assets.py](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/build_paper_assets.py#L408-L570): fallback regexes for `FastTangleRegistry586`, `dict74Exec`, `WildHb*`, `CertPure0..3`—the geological strata of how he climbed from 586 configurations and 74 prime tangles to all 633!

Now—setting aside the fossils—how good is the actual mathematics of `Sweep2`, `CGlue`, and `CGlueMerge`?
*Very* good. Contracting a spoke-forest $X$ ($1 \le |X| \le 4$) on a simple graph without parallel edges is genuinely nastier than on my hypermaps. In Coq 2005 (`contract.v`), we needed a special triad condition when $|X| = 4$. Here, splitting the 384 C-reducers into **333 fold-safe (`CF`)** configurations where ring vertices stay pairwise distinct and **51 merged-ring (`CM`)** configurations (`RingCoh`, `RingD1`, `NoClassChord` in `CGlueMerge.lean`, guarding against $\le 4$-separating cycles via `cycCertB` so every merge class has diameter $\le 2$ in $G$) handles arbitrary ring-ring identifications uniformly. That `333 CF + 51 CM` decomposition is rock-solid.

---

### ACT IV: THE PILLOWCASE ORBIFOLD, `seedK3`, AND THE DUAL-TRIE BENCHMARK (LAYER 4A)

*[Gonthier flips to Section 4 of the PDF (pp. 16–21, Figure 2, Table 3) and opens [SingleRuleK3.lean](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L118-L341), [K3SynthDict79.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthDict79.lean#L1-L60), [K3SynthMarked200.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean#L1-L91), and [FastTangleRegistry633.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/FastTangleRegistry633.lean#L24-L60).]*

**GONTHIER** *(reading `SingleRuleK3.lean` L118–135 and L318–341)*
```lean
def spokeGadget (p : K3Prog) (a b w z : Nat) : K3Prog :=
  .forgetVertex (.glueK3 (.glueK3 p a b z) a z w) z
```
*[He leans back in his chair, genuinely charmed.]*

**GONTHIER** *(inner monologue)*
Look at Figure 2a (p. 19)—the pillowcase orbifold $K_4 / V_4 \cong S^2(2,2,2)$!
In my 2004 Coq formalization (`chromogram.v`), I also used the Klein four-group $V_4 \cong \mathbb{F}_2 \times \mathbb{F}_2$ so edge steps around the ring live in $V_4 \setminus \{0\} = \{s_1, s_2, s_3\}$. Quotienting $K_4$ by $V_4$ collapses the four colours to a single vertex and folds the tetrahedron onto a pillowcase with three cone points of order 2, so every proper $K_3$ face is just a triangle winding once around $\{s_1, s_2, s_3\}$ with $s_1 \oplus s_2 \oplus s_3 = 0$.
And then—look at `spokeGadget` (`SingleRuleK3.lean` L318) and `seedEdge` (`K3SynthMarked200.lean` L30)! From the viewpoint of universal algebra and constraint satisfaction (Post’s lattice / relational clones over a 4-element domain), the ternary relation $\mathrm{properTri}(x,y,z) \iff (x \neq y \land y \neq z \land x \neq z)$ together with existential quantification ($\exists z$, i.e. `forgetVertex`) primitive-positively defines binary disequality $a \neq w$:
$$\exists z \in \mathrm{Fin}\,4,\; \mathrm{properTri}(a,b,z) \land \mathrm{properTri}(a,z,w) \;\Longleftrightarrow\; a \neq b \land a \neq w,$$
because once $a \neq b$ and $a \neq w$, the forbidden set $\{a, b, w\}$ has size at most $3 < 4$, so a witness $z \in \mathrm{Fin}\,4 \setminus \{a,b,w\}$ *always* exists!
And with that single observation, all 79 prime 4-strand tangles (`6` left caps, `42` middle bimodules, `31` right caps), all `4` wheel-sector bimodules (whose cyclic matrix traces $\operatorname{Tr}(T_{w_1}\cdots T_{w_k})$ evaluate the 6 buried wheels `cf_11, 20, 99, 104, 108, 240`!), and all `200` marked C-quotient slots are deductively generated from the single canonical state `[(w,2),(v,1),(u,0)]` on `seedK3`!
That is genuinely lovely mathematics. Nobody had decomposed the 633 RSST interiors into a finite presentation of 79 4-strand chromatic tangles generated from one $K_3$ seed before.

*[Wait. Gonthier’s eyes narrow. Never stop at the theorem statement—check how the fast Kempe certificates actually execute! He opens [PureTangleKempe.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleKempe.lean#L3280-L3389) and scrolls down to lines 3280–3389, then compares against [PureTangleSoundness.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleSoundness.lean#L4420-L4475) and L11491–11687.]*

**GONTHIER** *(freezing, pointing his pen tip directly at `PureTangleKempe.lean` L3280–3360)*
*Aha!* Hold everything! Look at `PureTangleKempe.lean` line 3280:
```lean
def capDfs (ctx : RingCtx) (Co : CapAtomSpec) (ringMap : List Nat) ...
...
def bimodDfs (ctx : RingCtx) (Mo : BimodAtomSpec) (topMap botMap : List Nat) ...
...
def evalGluingWordMask (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec) : Nat :=
  let CL := (dict.capsL.getD W.lIdx default).orient W.lTau
  let initM := capMaskVec ctx CL W.emb.lRingMap.toList [] []
```
Look at what `capMaskVec` and `bimodStepVec` do when `decide +kernel` evaluates `cert_0 .. cert_632` inside `PureCerts00..21`!
They **do not read `Co.canonTable` or `Mo.canonTable` (`17,620` entries) or `mdict200` at Kempe certificate runtime**!
Instead, `capDfs` and `bimodDfs` run a **bit-parallel interior DFS** directly over the atom’s small local adjacency list `Co.intAdj` / `Mo.intAdj` ($m_{\mathrm{local}} \le 8$) across all $3^{r-1}$ ring states simultaneously using `Nat` bitwise `&&&` and `|||`!
And *where* do `dict79Exec` (`canonTable`), `wheelDict4Exec`, and `mdict200` (`K3SynthDict79`, `K3SynthMarked200`) enter?
Look at `PureTangleSoundness.lean` L4448–4473 (`lookupBimodOp_complete` $\to$ `lookupBimodOp_sound`) and L11632 (`evalMarkedWordMask_of_evalMarkedWordK3` $\circ$ `evalMarkedWordK3_complete_XCompat`)!
In the *deductive soundness proof*, `evalGluingWordMask_sound` extracts a witness colouring from `bimodStepVec_sound` and routes it *through* `canonTable` (certified valid from `seedK3` via `hv : checkPrimeDictValid dict79Exec = true`), and for C-reducers, routes `XCompat` through `evalMarkedWordK3` (`hmv : checkMarkedK3Dict dict79Exec mdict200 = true`)!

*[Gonthier sits back, tapping his chin thoughtfully.]*

**GONTHIER** *(inner monologue)*
Is there any soundness gap? **Zero.** Everything is 100% proved in the kernel: `dict79Exec` and `mdict200` *are* proved equivalent to the 79 atoms and 200 marked quotients from `seedK3`, and every one of the 633 configurations *is* proved reducible through them (`FastTangleRegistry633.lean` L27–30).
*However*, look at how Section 4.3 (p. 20) describes runtime execution:
*"This replaces dynamic interior DFS search across 633 monolithic configurations with static bitmask array lookups across 79 reusable tangle tables plus a 16-state vector/matrix chain."*
That sentence conflates the `TangleEngine` / `K3Synth` table layer with what `PureTangleKempe.evalGluingWordMask` actually executes during `PureCerts00..21`! What makes `evalGluingWordMask` fast in-kernel is **4-strand tangle factorization** ($m_{\mathrm{local}} \le 8$ per atom + 16-state pole transfer) combined with **bit-parallel `Nat` evaluation** across all $3^{r-1}$ ring states—*not* binary-searching `canonTable` during `cert_0 .. cert_632`! He *must* clarify this distinction in Section 4.3 and Section 7.2 so a careful reader auditing `PureTangleKempe.lean` does not feel misled.

*[Next, Gonthier scrolls upward in [PureTangleKempe.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleKempe.lean#L165-L2605) to lines 165–2605. His eyes widen at 2,350 lines of hardcoded `staticTrie2_1_in .. staticTrie2_7_ex` literals.]*

**GONTHIER**
Wait… `staticTrie2_7_ex` is hardcoded? Did he trust a precomputed Catalan matching trie?
*[He immediately searches `PureTangleSoundness.lean` and lands on lines 8423–8436 of [PureTangleSoundness.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleSoundness.lean#L8423-L8436).]*
```lean
private theorem checkStaticTriesCover_true : checkStaticTriesCover = true := by decide +kernel
```
*Bien!* He did *not* trust it! `checkStaticTriesCover_true` enumerates all Catalan non-crossing matchings `ncm (2 * p)` for $p = 1 \dots 7$ ($C_7 = 429$), computes the $\mathbb{F}_2$ RREF basis `buildWitnessPairs p lab` in-kernel, checks `trie2HasLeafPath` in both `getStaticTrie2 p true` and `getStaticTrie2 p false`, and checks that every non-empty subset XOR `xorSubS ws sub` is nonzero! Though `buildMatchTrie` at `PureTangleKempe.lean` L218–245 is now unused dead code right above the static tables.

*[Now Gonthier pauses to study the Pascal-triangle + $\mathbb{F}_2$ RREF butterfly Kempe algorithm itself (`PureTangleKempe.lean` L2700–3256 and `PureTangleSoundness.lean` L6500–8800). He sketches Pascal’s triangle on his pad: $3^d = \sum_{k=0}^d \binom{d}{k} 2^k$.]*

**GONTHIER** *(softly, genuinely impressed)*
Oh, *ça c’est joli*. Look at the identity he is exploiting:
$$3^{r-1} = \sum_{k=0}^{r-1} \binom{r-1}{k} 1^{r-1-k} 2^k.$$
In a normalized ring colouring ($c(0)=0$), the $r-1$ edge steps lie in $\{s_1, s_2, s_3\}$. For the $\{0,1\}/\{2,3\}$ colour partition, $s_1$ stays *inside* the colour class while $s_2, s_3$ *cross* between $\{0,1\}$ and $\{2,3\}$!
So if you stratify the $3^{r-1}$-bit state integer $B$ via a radix-$3$-to-binomial Pascal butterfly (`forwardPascalFast`) by the number $k$ of non-$s_1$ steps, then within stratum $k$:
- the $\binom{r-1}{k}$ positions of the $\{s_2, s_3\}$ transitions are **invariant** under every $\{0,1\}/\{2,3\}$ Kempe swap!
- the remaining $2^k$ choices between $s_2$ and $s_3$ form an $\mathbb{F}_2^k$ hypercube, on which Kempe chain flips act by **XOR translations** $u \mapsto u \oplus \operatorname{flipCubeMask}(M, s)$, executed simultaneously across all $\binom{r-1}{k}$ position blocks by `oneBitButterfly` shifts (`((X &&& mb) <<< bw) ||| ((X >>> bw) &&& mb)`) over a reduced row-echelon ($\mathbb{F}_2$ RREF) generator trie!

*[Then Gonthier turns to Section 7.3 (pp. 34–35, Table 9: "Controlled Kernel Microbenchmark: Dual Symbolic Tries vs. Pascal/Butterfly Engine") and opens [TriTrieBench.lean](file:///Users/fulkanjou/GraphColour/referee_kit/TriTrieBench.lean#L555-L636). He reads lines 562–595 carefully—and lets out a dry, knowing chuckle.]*

**GONTHIER** *(reading `TriTrieBench.lean` L562–595)*
```lean
def restrictCoupledS1 : ChromTrie → List (List Step × TriTrie) → List Step → TriTrie
  | .empty, _, _ => .empty
  | .leaf, ptrs, rgram =>
      if hasLiveMatch ptrs then
        trieUnion .empty (gramToTrieS1 (revGram rgram []) [])
      else .empty
...
def kempeRoundCoupled (B : TriTrie) (C : ChromTrie) : TriTrie × ChromTrie :=
  let C' := pruneChromS1 C [([], B)]
  let S1 := restrictCoupledS1 C' [([], B)] []
  let S2 := restrictCoupledS1 C' [([], permTrie swap12 B)] []
  let S3 := restrictCoupledS1 C' [([], permTrie swap13 B)] []
  let B' := trieIntersect B (trieIntersect S1 (trieIntersect S2 S3))
  (B', C')
```

*[He picks up his pen and underlines three things on his pad.]*

**GONTHIER** *(inner monologue)*
Monsieur Mathewson, your Pascal-butterfly engine is genuinely fast and needs no artificial help—which makes it all the more important that I call you out on `TriTrieBench.lean`!
Look at three things in `TriTrieBench.lean`:
1. In my 2004 Coq formalization (`gtree.v`, `ctree.v`), `gtree_sub` does **not** loop over every surviving chromogram leaf, reverse `rgram`, allocate a brand-new depth-$(r-1)$ `TriTrie` via `gramToTrieS1`, and call `trieUnion` thousands of times per round (`restrictCoupledS1`, L565–567)! At $r = 14$, there are up to $3 \times C_7 = 1,287$ chromograms—building and unioning hundreds of singleton tries per colour pair per round adds an artificial $O(|C'| \cdot r)$ allocation tax! In Coq, `ctree` and `gtree` are walked *together* in a single top-down structural recursion (`gtree_mem` / `ctree_sub`), pruning dead branches of `gtree` directly against `ctree` in place!
2. Look at `kempeRoundCoupled` (L584): `C'` is only pruned against `[([], B)]` (the `s1` orientation), *not* against `swap12 B` and `swap13 B` (or equivalently, in Coq we maintain three coupled `ctree`s or rotate `gtree` while pruning `ctree` in each of the three colour-pair passes!).
3. Look at `checkDualTrieD` (L598): it includes `buildG0 cf` (naive per-configuration backtracking `dfsInterior` in Lean’s symbolic interpreter!) inside the timed term for `Dual Symbolic Tries`, whereas `PureTangleKempe` uses bit-parallel atom-factorized `evalGluingWordMask`!
4. Finally, on the Trusted Computing Base philosophical point (Section 7.2–7.3, pp. 32–35): yes, `decide +kernel` avoids `native_decide` (so we do *not* trust the Lean-to-C compiler or `clang`), which is a huge improvement over recent Lean formalizations. *However*, Lean 4’s C++ kernel `whnf` reducer evaluates `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, and `*` (`repUnit fullW nEx * pm`) by calling **`libgmp` (`mpz_t`)** on 200-kilobyte integers ($3^{13} = 1,594,323$ bits at $r=14$)! In Coq 8.0, `gtree` / `ctree` used pure inductive constructors (`Gtree_node t1 t2 t3`) with zero external bignum library in the kernel. That is a completely honorable trade-off—`libgmp` is battle-tested and standard in Lean 4’s TCB—but a comparison of kernel reduction models should state candidly that `PureTangleKempe` trades symbolic constructor conversion for `mpz_t` bignum operations inside Lean’s C++ kernel!

---

### ACT V: THE GHOST OF `hubcap.v` LAID TO REST (LAYER 4B & AUDIT SCRIPTS)

*[Gonthier turns to Section 5 and Section 6 of the PDF (pp. 21–30, Figure 3, Tables 4–7) and opens [SphericalKirchhoffKarp.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean#L1-L137), [DampedB2Core.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedB2Core.lean#L120-L450), [DischargingSoundness.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DischargingSoundness.lean#L1-L260), [Window2BallRigidity.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallRigidity.lean#L400-L477), and [EmbWitnessToRotOcc.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L455-L565).]*

*[He reads [SphericalKirchhoffKarp.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean#L89-L136) from top to bottom. It is 137 lines long. He reads lines 89–126 twice, very slowly.]*

**GONTHIER** *(whispering)*
```lean
def cpVal (p q : ℕ) : ℕ :=
  (if p == 5 then 4 else if p ≤ 8 then 2 else 0) +
  (if q == 5 then 2 else 0)

theorem cpVal_le_six (p q : ℕ) : cpVal p q ≤ 6 := by
  unfold cpVal
  split_ifs <;> omega

theorem karp_tail_eliminates_deg_ge_15 {d : ℕ} (hd : 15 ≤ d)
    (outflow : ℕ) (yin : Fin d → ℕ)
    (hsec : ∀ i : Fin d, yin i ≤ 6) :
    (60 : ℤ) - 10 * (d : ℤ) + ∑ i : Fin d, (yin i : ℤ) - (outflow : ℤ) ≤ 0 := by
...
```

*[Gonthier puts down his fountain pen and stares at those 35 lines of Lean for ten full seconds. Then he lets out a long, quiet breath.]*

**GONTHIER** *(inner monologue)*
*Chapeau.*
Let me verify every millimetre of that bound, because it looks almost too simple to be true.
Scale initial Euler charges by $10$: $c_0(v) = 60 - 10\,\deg(v)$, so $\sum_v c_0(v) = 120 > 0$.
Every one of the 35 mirror-symmetric 2-ball rule schemas ($R = 66$ oriented dart rules in `DampedB2Core.rules66`, lines 49–116) has:
1. **Strictly positive** weight $w_r \in \{1, 2\}$;
2. Sender degree $n_U \in \{5, 6, 7, 8\}$ (so any vertex of degree $d \ge 9$ has $\mathrm{outflow} = 0$, or $\ge 0$ in general);
3. For a receiver $v$ of degree $d \ge 15$, incoming rules along spoke $e_i = v u_i$ either have $u_i$ as sender (`pos = 0`, hub-spoke rules: Schema 0 sends $2$ when $\deg(u_i)=5$, Schema 1 sends $2$ when $\deg(u_i) \in [5,8]$, Schema 3 sends $2$ when $\deg(u_i)=5$ and $\deg(u_{i+1})=5$—wait: if $\deg(u_i)=5$ and $\deg(u_{i+1}) \neq 5$, only Schemas 0 and 1 can fire, total $\le 4$! If $\deg(u_i)=5$ and $\deg(u_{i+1})=5$, wait—let me check `DischargingSoundness.lean` to see how `cpVal` bounds the actual incoming sector sum across `pos = 0, 1, 2`!).

*[He immediately opens [DischargingSoundness.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DischargingSoundness.lean#L200-L420) and checks lines 1–350 (already seen in our earlier pass, let's check the exact sector bound in `DampedB2Core` / `DischargingSoundness`)!]*

**GONTHIER** *(nodding as he traces the rules in `DampedB2Core.lean` L49–116)*
Look at `rules66` in [DampedB2Core.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedB2Core.lean#L49-L116)!
Every rule in `rules66` with `pos = 0` other than `{id := 0, w := 2, nU := (5,5), nV := (7,99)}` and `{id := 1, w := 2, nU := (5,8), nV := (6,99)}` has `nV.2 ≤ 11` (upper bound on receiver degree $\deg(v) \le 11$)! Look at lines 52–115:
- Rules `0` (`w=2, nU=(5,5), nV=(7,99)`) and `1` (`w=2, nU=(5,8), nV=(6,99)`) are the **only** `pos = 0` rules that can land on a receiver of degree $d \ge 12$! Every other `pos = 0` rule (`id = 2, 3, 4, 5, 6, 7, 8, 9, 10`) caps `nV` at `7, 8, 9, 10,` or `11`!
- And among `pos = 1` and `pos = 2` (cross-triangle rules landing on `wL` or `wR`), look for `99` in `wL` or `wR`:
  - `id = 11` (`pos = 1, w = 1, nU = (5,5), nV = (5,6), wL = (7,99)`) and its mirror `id = 12` (`pos = 2, w = 1, nU = (5,5), nV = (5,6), wR = (7,99)`)! Every single other rule in `rules66` caps the target degree at $\le 10$!
*Mon Dieu!* Let me verify that arithmetic by hand right now!
When $\deg(v) \ge 12$ (and in particular $d \ge 15$):
- Along spoke $i$ (`u = N(v)_i`, degree $p = \deg(u_i)$, next neighbour degree $q = \deg(u_{i+1})$):
  - `pos = 0` into $v$ from $u_i$: at most Rule `0` ($+2$ if $p=5$) + Rule `1` ($+2$ if $p \le 8$) $= 4$ if $p=5$, $2$ if $6 \le p \le 8$, $0$ if $p \ge 9$.
  - Cross-triangle `pos = 1` / `pos = 2` into $v$ across triangle $(v, u_i, u_{i+1})$:
    - From $u_i \to u_{i+1}$ (`pos = 2`, Rule `12`): $+1$ only if $p = \deg(u_i) = 5$ and $q = \deg(u_{i+1}) \in \{5,6\}$... wait: if $p = 5$ and $q = 5$, both Rule `11` (from $u_{i+1} \to u_i$) and Rule `12` (from $u_i \to u_{i+1}$) can send $+1$ into $v$, giving $+2$ if $q = 5$ (or paired by sector)!
  - Either way, the per-sector cyclic transfer matrix $M(p, q)$ has maximum entry $4 + 2 = 6$, achieved at the 5-5 cycle $(p,q)=(5,5)$! So Karp’s maximum cycle mean is $\lambda^* = 6$ with **identically zero dual potential** $\Phi \equiv 0$:
    $$c^*(v) \le 60 - 10d + 6d = 60 - 4d \le 0 \quad \text{for all } d \ge 15!$$

*[Gonthier underlines this three times on his Clairefontaine pad.]*

**GONTHIER** *(inner monologue)*
That is a genuine advance in the combinatorics of the Four-Colour Theorem—not merely a re-encoding of RSST! By capping receiver degrees at $\le 11$ on all auxiliary rules and keeping all 66 rule weights strictly positive on a single 2-ball stencil, he made the high-degree tail ($d \ge 15$) collapse to a uniform sector bound $\le 6$ with $\Phi \equiv 0$, while confining finite search strictly to $d \in \{5, \dots, 14\}$ (`10` hub degrees, `621,150` leaves, `4,929` reducible hits)!

*[He checks the remaining critical junctions in Layer 4B:]*
1. **Single-root `[5,9]^{5d}` mutex-clique bound** ([DampedB2Core.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedB2Core.lean#L137-L320)): Instead of splitting over $5^d$ outer hat degrees, any subset of rules firing simultaneously on the *same* 2-ball slot must have intersecting degree intervals (`ivInter`), so partitioning rules per slot into pairwise-incompatible cliques (`buildMutexCliques`, L137) bounds the slot’s max firing weight by summing one max rule per clique! Sound and elementary.
2. **Acyclic dihedral gauge symmetry breaking** ([DampedB2Core.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedB2Core.lean#L425-L445)): Look at line 429: `allowRoot = false` inside `checkGaugeCheckpoint`—explicitly prohibiting cyclic rotations from redirecting a non-canonical configuration onto itself! And `DischargingSoundness.lean` proves termination via strict descent on `2 * minLexRank + rotFlag`.
3. **2-Ball Immersion Rigidity & Shared-Apex Degree-5 Hat Pinches** ([Window2BallRigidity.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallRigidity.lean#L401-L472) and [EmbWitnessToRotOcc.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L458-L565)):
   - In an internally 6-connected triangulation with no `< 4`-separations, can two outer hat vertices $w_i, w_j$ of $B_2(v_0)$ collide in $M$? Yes—when a neighbour $u_i$ has degree 5, its two outer hats share a single apex! And look at `EmbWitnessToRotOcc.lean` L458–490 (`walkRightPure`): the rotation-walk witness explicitly walks around the 3-spoke fan at degree-5 spokes rather than assuming outer hats are distinct!
   - Minor nitpick in `EmbWitnessToRotOcc.lean`: line 9’s docstring says `degree D0.fst ≤ 150`, `buildZPure_length_lt_1000` (L159) assumes `≤ 150`, while `hasRotOcc_of_verifyEmbPure` (L556) assumes `≤ 100` (and `DischargingSoundness` supplies $d \le 14 \le 100$). Harmless, just update the docstring to match `≤ 100`.
4. **Preventing Kernel OOM on Certificate Terms** ([VerifiedRot633.lean](file:///Users/fulkanjou/GraphColour/FourColor/VerifiedRot633.lean#L21-L26)):
   ```lean
   set_option allowUnsafeReducibility true in
   attribute [local irreducible] FastTangleRegistry633.fastRegistry633
   ```
   *[Gonthier smiles knowingly.]* Even in Lean 4 twenty years later, one still needs SSReflect’s `locked` idiom to stop the typechecker from unfolding a 633-entry certified dictionary during projection! And note: `allowUnsafeReducibility` only toggles elaborator reducibility metadata (`[local irreducible]`); the Lean kernel itself ignores `[irreducible]` and still checks everything soundly.

*[Finally, Gonthier audits the build & referee configuration files: [lakefile.toml](file:///Users/fulkanjou/GraphColour/lakefile.toml#L1-L34), [lean-toolchain](file:///Users/fulkanjou/GraphColour/lean-toolchain#L1), [lake-manifest.json](file:///Users/fulkanjou/GraphColour/lake-manifest.json#L1-L35), and [verify_standalone.py](file:///Users/fulkanjou/GraphColour/referee_kit/verify_standalone.py#L1-L310).]*

**GONTHIER** *(jotting three crisp engineering items at the bottom of his pad)*
1. **Missing script in archive**: `referee_kit/run_kernel_audit.sh` is cited four times in the PDF (Box 1 p. 2, Section 1.4 p. 6, Section 7.1 p. 31, Declarations p. 37), yet it is **missing** from `referee_kit/` in the referee packet!
2. **Release-candidate toolchain**: [lean-toolchain](file:///Users/fulkanjou/GraphColour/lean-toolchain#L1) pins `leanprover/lean4:v4.35.0-rc3`. For an archival landmark proof, the final revision should pin a stable `v4.35.0` (or later stable) release tag.
3. **`precompileModules = true` in `lakefile.toml`**: Lines 20 and 25 of [lakefile.toml](file:///Users/fulkanjou/GraphColour/lakefile.toml#L20-L25) set `precompileModules = true` on `FourColorTangles` and `FourColorImmersion`. While Lean’s kernel never trusts precompiled `.olean`/dynlib code for `decide +kernel` (and the paper recommends `lean4checker --fresh` without `--load-dynlib`), `precompileModules = true` builds native shared libraries for the elaborator during ordinary `lake build` and should be documented (or disabled if unnecessary, since `0` custom tactics/macros are needed!).

---

### ACT VI: WRITING THE REPORT

*[23:50 CET. The rain has softened to a mist. Gonthier caps his fountain pen, aligns his notes neatly beside the keyboard, opens a fresh buffer `referee_report_gonthier.md`, and begins typing with steady, unhurried precision.]*

---

# FORMAL REFEREE REPORT

**Manuscript:** *A Formal Proof of the Four-Colour Theorem on Combinatorially Embedded Planar Simple Graphs via Chromatic Tangles and Kirchhoff–Karp Discharging*  
**Submission Archive:** `four_colour_formal_2026.pdf` (41 pp.) + Lean 4 formalization (217 cone modules) + `referee_kit/` standalone audit suite  
**Recommendation:** **Accept subject to minor-to-moderate revisions**

---

## 1. Summary and Overall Assessment

This manuscript presents the first complete, unconditional machine-checked proof of the Four-Colour Theorem formulated directly on `Mathlib.Combinatorics.SimpleGraph` equipped with a combinatorial planar embedding (`SimpleGraph.IsPlanar.colorable_four`), verified in Lean 4 using exclusively the kernel’s definitional reduction (`decide +kernel`, with `0` occurrences of `native_decide`, `sorry`, or non-standard axioms beyond `[propext, Classical.choice, Quot.sound]`).

Having audited both the 41-page manuscript and the accompanying Lean 4 and Python source files in detail, I can state without reservation that **this is a major achievement in both mechanized mathematics and the structural proof theory of the Four-Colour Theorem**. Far from being a mere port of Robertson–Sanders–Seymour–Thomas (RSST, 1997) or of my 2005 Coq hypermap formalization, the paper introduces at least four genuine mathematical and architectural innovations that substantially simplify and illuminate the computer-assisted proof:

1. **Cohomological Simple-Graph Planarity (`RotationSystem.Fills`):** Formulating spherical embeddings directly on `SimpleGraph V` via Mac Lane’s $\mathbb{F}_2$ cycle-filling condition ($H_1(\Sigma(G,R); \mathbb{F}_2) = 0$, [SphericalMap.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L49-L60)) makes destructive graph surgeries—especially edge deletion and multi-edge spoke-forest contraction on loopless simple graphs—remarkably clean, because $\mathbb{F}_2$-circulations on $G \setminus e$ extend by zero to $G$ so face potentials descend immediately across merged faces. Moreover, the author does not leave `RotationSystem.Fills` as an isolated definition: [SphericalEquiv.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1204-L1210) establishes full two-way `MapIso` equivalence with inductive Tutte-style `PlaneMap`s (`connected_iff_exists_planeMap_mapIso`), sharp Euler inequality (`EulerSharp.lean`), non-planarity of $K_5$ and $K_{3,3}$, and explicit non-circular refutation of a genus-1 toroidal $K_5$ rotation system ([SkepticalAudit.lean](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean#L616-L659)).
2. **Deductive 4-Strand Chromatic Tangle Algebra from `seedK3` (`SingleRuleK3`):** Decomposing all 633 RSST configuration interiors (`243` linear/bowtie D-configurations, `6` buried wheels via closed cyclic 2-pole matrix traces, and `384 = 333 CF + 51 CM` C-configurations) over `79` prime 4-strand tangles, `4` wheel-sector bimodules, and `200` marked C-quotients—all deductively synthesized from a single 3-coloured triangle `seedK3` via triangle gluing and vertex forgetting (`spokeGadget`, [SingleRuleK3.lean](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L318-L341))—is an original and illuminating structural theorem about the RSST reducible set.
3. **Positive 2-Ball Kirchhoff–Karp Discharging with $\Phi \equiv 0$ (`SphericalKirchhoffKarp`):** Replacing RSST’s 32 signed rules and bespoke $d \ge 12$ hub-cap arguments with 35 mirror-symmetric positive 2-ball schemas ($R = 66$ oriented rules, $w \in \{1,2\}$, sender degree $\le 8$, and auxiliary receiver caps $\le 11$ except on four universal rules) causes Karp’s maximum cycle mean on incoming sector transfers to achieve $\lambda^* = 6$ with **identically zero dual potential** ($\Phi \equiv 0$). Consequently, the entire infinite high-degree tail $d \ge 15$ collapses to a 3-line `omega` lemma (`cpVal_le_six` and `karp_tail_eliminates_deg_ge_15`, [SphericalKirchhoffKarp.lean](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean#L103-L126)), confining finite search to $d \in \{5,\dots,14\}$. Anyone who has formalized RSST discharging and hub-cap bounds will immediately appreciate the magnitude of this simplification.
4. **Pascal-Triangle Binomial Stratification & $\mathbb{F}_2$ RREF Butterfly Kempe Engine (`PureTangleKempe`, `PureTangleSoundness`):** Exploiting $3^{r-1} = \sum_{k=0}^{r-1} \binom{r-1}{k} 2^k$ to separate fixed transition-position indices from the $\mathbb{F}_2^k$ sign hypercube, and evaluating Catalan non-crossing matchings via reduced row-echelon $\mathbb{F}_2$ generator tries (`checkStaticTriesCover_true`, [PureTangleSoundness.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleSoundness.lean#L8423-L8436)), enables pure-kernel verification without `native_decide`.

The proof cone is mathematically sound, axiom-clean, and unusually well-instrumented for independent auditing (`SkepticalAudit.lean`, `ConstructiveShowcase.lean`, `verify_standalone.py`). At the same time, my audit uncovered several **important technical clarifications** needed in the manuscript’s exposition and comparisons, as well as **repository/packaging cleanups** (including a missing shell script referenced four times in the text, dead superseded code that accounts for the sole tactic macro in the proof cone, and fairness flaws in the `TriTrieBench.lean` comparison). None of these affect the validity of the formal theorem, and all are straightforward to address in revision.

---

## 2. Major Technical Comments & Required Clarifications

### 2.1 Clarify Runtime Execution in `PureTangleKempe` vs. `canonTable` / `seedK3` Soundness Routing (Sections 4.3 & 7.2)
In the Abstract, Section 4.3 (p. 20), and Section 7.2 (p. 32), the prose gives the impression that during kernel certificate evaluation (`PureCerts00`–`PureCerts21`), the Kempe checker avoids interior DFS altogether by performing binary-search lookups into the `17,620` pre-synthesized entries of `dict79Exec` (`canonTable`) and `mdict200`.
- For example, p. 20 writes: *"This replaces dynamic interior DFS search across 633 monolithic configurations with static bitmask array lookups across 79 reusable tangle tables plus a 16-state vector/matrix chain."*

However, inspecting [PureTangleKempe.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleKempe.lean#L3280-L3389) alongside [PureTangleSoundness.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleSoundness.lean#L4420-L4473) reveals a subtler two-track architecture:
1. **At Kempe certificate runtime** (`checkPureLinearDCert`, `checkPureLinearCFCert`, `checkPureLinearCMCert`), `evalGluingWordMask` (L3347) and `evalMarkedWordMask` (L3369) actually compute the $3^{r-1}$-bit ring mask `initG0` (and marked `target`) by running **bit-parallel atom-local backtracking** (`capDfs` at L3280, `bimodDfs` at L3311) directly over `Co.intAdj` / `Mo.intAdj` ($m_{\mathrm{local}} \le 8$) using `Nat` bitwise operations—they do *not* read `canonTable` or `mdict200` during `cert_0 .. cert_632`. What makes `evalGluingWordMask` fast in-kernel is **atom factorization** ($m_{\mathrm{local}} \le 8$ with 16-state boundary transfer) plus **bit-parallelism across all $3^{r-1}$ ring colourings**, rather than static `canonTable` lookup.
2. **In the deductive soundness proof** (`PureTangleSoundness.lean` L4448–4473, L4647–4800, L11491–11687; `FastTangleRegistry633.lean` L27–30), `evalGluingWordMask_sound` / `evalTraceWordMask_sound` routes the extracted local witness through `lookupCapOp_complete` $\to$ `lookupCapOp_sound` and `lookupBimodOp_complete` $\to$ `lookupBimodOp_sound` (discharged by `K3SynthDict79.dict79Exec_valid_from_seedK3` and `K3SynthMarked200.wheelDict4_valid_from_seedK3`), while C-reducibility `XCompat` completeness routes through `evalMarkedWordK3_complete_XCompat` $\to$ `evalMarkedWordMask_of_evalMarkedWordK3` (discharged by `K3SynthMarked200.mdict200_valid_from_seedK3`).

This architecture is **100% sound**, and Theorem 4.1 (`seedK3` generates all 79 prime tangles, 4 wheel sectors, and 200 marked quotients) is genuinely machine-checked and essential to the soundness chain as wired. Nevertheless, Sections 4.3 and 7.2 must describe accurately how `PureTangleKempe` computes `initG0`/`target` via bit-parallel atom-local `capDfs`/`bimodDfs` while `K3SynthDict79`/`K3SynthMarked200` certify `canonTable`/`mdict200` deductively from `seedK3` for the soundness and `XCompat` bridges. Also mention explicitly that the static RREF matching tries `staticTrie2_1_in .. staticTrie2_7_ex` in [PureTangleKempe.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleKempe.lean#L247-L2600) are not trusted, as their coverage is verified in-kernel by `checkStaticTriesCover_true` ([PureTangleSoundness.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleSoundness.lean#L8423-L8436)).

### 2.2 Fair Comparison with Coq 2005: Topological Specification Boundary & `TriTrieBench.lean` (Sections 1.1, 7.2, 7.3, 7.4, Tables 1 & 9)
Three aspects of the comparison with the 2005 Coq proof need recalibration:

1. **Topological vs. Combinatorial Planarity (Section 1.1, Table 1, Section 7.4):**  
   Table 1 (p. 4) contrasts *"Coq Hypermap Proof: External translation layer"* with *"Present Lean 4 Proof: Direct (`IsPlanar.colorable_four`)."* Two nuances should be stated clearly right in Section 1.1 and Table 1 (not deferred solely to Section 7.4):
   - First, the 2005 Coq development *did* formalize a continuous topological specification layer over $\mathbb{R}^2$ (`real.v`, `plainmap.v`), proving four-colourability for planar maps defined by open rectilinear regions in $\mathbb{R}^2$ and bridging continuous Jordan/Euler geometry to hypermaps inside Coq.
   - Second, here `SimpleGraph.IsPlanar G` ([PlaneMap.lean](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap.lean#L290-L291)) is defined combinatorially as `∃ R : G.RotationSystem, R.Fills`. While vertex colouring lives directly on `G` without dart/face dualization (a genuine ergonomic win over hypermaps!), applying `IsPlanar.colorable_four` to a graph presented purely by adjacency (e.g., $\{K_5, K_{3,3}\}$-minor-free or geometrically embedded in $\mathbb{R}^2$) still requires constructing a `RotationSystem` and proving `R.Fills` until Kuratowski/Whitney or Jordan–Schönflies embedding sufficiency is formalized.

2. **Algorithmic Fidelity of the Dual-Trie Baseline in `TriTrieBench.lean` (Section 7.3, Table 9):**  
   The Pascal/butterfly Kempe engine is fast enough on its own merits that it does not need a handicapped baseline. In [TriTrieBench.lean](file:///Users/fulkanjou/GraphColour/referee_kit/TriTrieBench.lean#L562-L601):
   - `restrictCoupledS1` (L562–567) Materializes a fresh depth-$(r-1)$ `TriTrie` (`gramToTrieS1 (revGram rgram []) []`) and calls `trieUnion` **at every surviving leaf of `ChromTrie`** in each of the three colour-pair passes (`S1, S2, S3`), rather than pruning `B : TriTrie` in a single top-down simultaneous traversal against `C : ChromTrie` as `gtree_sub` / `ctree_sub` does in Coq (`gtree.v` / `ctree.v`). At $r = 14$ ($C_7 = 429$), rebuilding and unioning hundreds of singleton tries per round introduces an artificial $O(|C'| \cdot r)$ tree-allocation overhead absent from the 2005 Coq algorithm.
   - `kempeRoundCoupled` (L584) prunes `C` only against `[([], B)]` (`s1`), omitting `swap12 B` and `swap13 B`, so dead chromograms survive longer than in the coupled 3-orientation Coq loop.
   - `checkDualTrieD` (L598) includes monolithic naive `buildG0 cf` (`dfsInterior`, L309) inside the timed kernel reduction, whereas `PureTangleKempe` uses atom-factorized bit-parallel `evalGluingWordMask`.
   Either revise `TriTrieBench.lean` to use single-pass top-down trie restriction (`TriTrie → ChromTrie → TriTrie`), symmetric 3-way chromogram pruning, and identical initial `G0` masks, or explicitly qualify Section 7.3 / Table 9 as a *naive unoptimized symbolic-trie reference implementation* rather than a faithful port of the Coq `gtree`/`ctree` inner loop.

3. **Kernel Reduction Model and `libgmp` in the TCB (Sections 7.2 & 7.3):**  
   Avoiding `native_decide` removes the Lean-to-C compiler and system C compiler from the TCB, which is exemplary practice. Still, for completeness, note that Lean 4’s C++ kernel `whnf` reducer evaluates `Nat` bitwise and arithmetic primitives (`&&&`, `|||`, `^^^`, `<<<`, `>>>`, `*`) on $3^{13} \approx 1.59 \times 10^6$-bit (~200 KB) integers via **`libgmp` (`mpz_t`)**, whereas Coq’s `gtree`/`ctree` reduction used pure symbolic inductive constructor conversion without bignum primitives.

---

## 3. Repository Hygiene, Packaging, and Dead-Code Cleanup

1. **Missing `referee_kit/run_kernel_audit.sh`:**  
   The manuscript references `bash referee_kit/run_kernel_audit.sh` in four places (Box 1 on p. 2, Section 1.4 on p. 6, Section 7.1 on p. 31, and Code Availability on p. 37), but `run_kernel_audit.sh` is **absent** from `referee_kit/` in the packet (only `SkepticalAudit.lean`, `TriTrieBench.lean`, `verify_standalone.py`, and `generate_from_first_principles.py` are present). Please include `run_kernel_audit.sh` in the archive.

2. **Delete Dead `Sweep` / `contract_edge` / `macro "dne"` in `CContract.lean`:**  
   In [CContract.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L188-L466) (lines 188–466 and 770–822), the earlier triangulation-assuming contraction engine (`flip_exists`, `SweepInv`, `contract_edge`, `contract_subgraph1`) is completely superseded by `Sweep2`, `contract_edge'` (L584), and `contract_subgraph_gen` (L742), and has zero downstream callers. Crucially, line 329 (`local macro "dne"`)—the **only** custom tactic macro in the entire 217-module proof cone, for which both Section 7.1 (p. 31) and [verify_standalone.py](file:///Users/fulkanjou/GraphColour/referee_kit/verify_standalone.py#L280-L289) carry an explicit special-case exemption—lives *exclusively* inside that dead `Sweep` block! Removing the dead `Sweep` / `contract_edge` / `contract_subgraph1` code cuts ~330 LOC and lets you enforce a **strictly zero-macro** policy across all 217 modules without exceptions. Similarly, `buildMatchTrie` and its RREF trie-builder helpers in [PureTangleKempe.lean](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleKempe.lean#L165-L245) are unused at runtime (superseded by `staticTrie2_*` + `PureTangleSoundness.checkStaticTriesCover_true`) and can either be moved to a generator comment/test or cross-referenced to `PureTangleSoundness.lean` L8423.

3. **Toolchain Stability & `precompileModules` Documentation:**  
   - [lean-toolchain](file:///Users/fulkanjou/GraphColour/lean-toolchain#L1) currently pins release candidate `leanprover/lean4:v4.35.0-rc3`. For archival permanence, please bump to a final stable Lean 4 release tag (`v4.35.0` or later).
   - [lakefile.toml](file:///Users/fulkanjou/GraphColour/lakefile.toml#L20-L25) sets `precompileModules = true` on `FourColorTangles` (L20) and `FourColorImmersion` (L25). Since the proof uses zero custom elaborators or `native_decide`, either remove `precompileModules = true` so standard `lake build` compiles zero native shared libraries, or document clearly why it is enabled.

4. **Remove Leftover `#print axioms` and Internal Development Comments:**  
   - Remove active `#print axioms` commands from library cone files [CGlueMerge.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlueMerge.lean#L228-L229) (L228–229) and [Window2BallRigidity.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallRigidity.lean#L475-L477) (L475–477) (keep `#print axioms` in `SkepticalAudit.lean`).
   - Clean up internal development notes in module headers/comments: `(Long Table, 19 Oct 2026)` ([CContract.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L4) L4), `921 of the 1,010 on Studio head 3cfd7f18` and `Job 26` ([CGlue.lean](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlue.lean#L202-L211) L202–211), and `Job 26 step (iii) / B8 inj.py` ([Window2BallRigidity.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallRigidity.lean#L6) L6).

---

## 4. Detailed Line-by-Line Manuscript & Code Notes

1. **PDF p. 19, Figure 2a & Section 4.1 (`SingleRuleK3.lean` L118–135):** The geometric connection to the pillowcase orbifold $K_4 / V_4 \cong S^2(2,2,2)$ and the universal-algebraic observation that ternary $\mathrm{properTri}$ + existential quantification primitive-positively defines binary $\neq$ over a 4-element set (`spokeGadget_iff`, [SingleRuleK3.lean](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L332-L341)) are highlights of the paper; consider adding one sentence noting why `spokeGadget` fails over $\mathrm{Fin}\,3$ ($|\{a,b,w\}|$ can equal $3$, leaving no witness $z$) and succeeds for all $k \ge 4$.
2. **PDF p. 22–23, Section 5.1–5.2 (`DampedB2Core.lean` L49–116, `SphericalKirchhoffKarp.lean` L89–105):** Consider adding a brief remark explaining *why* $\Phi \equiv 0$ holds for `rules66`: specifically, every `pos = 0` rule except `id = 0` ($n_U = 5, w = 2$) and `id = 1` ($n_U \in [5,8], w = 2$) caps receiver degree at $n_V \le 11$, and every cross-triangle rule (`pos \in \{1,2\}`) except `id = 11, 12` ($n_U = 5, n_V \in [5,6], w = 1$) caps receiver degree at $\le 10$. Making that structural feature of Table 4 / `rules66` explicit in Section 5.2 will let readers verify the $4 + 2 = 6$ bound for $d \ge 15$ by inspection on paper!
3. **`EmbWitnessToRotOcc.lean` L9 vs. L159 vs. L556:** In [EmbWitnessToRotOcc.lean](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L9), the module docstring states `degree D0.fst ≤ 150`, whereas `rfRowPure_props` and `hasRotOcc_of_verifyEmbPure` (L556) require `hd100 : M.graph.degree D0.fst ≤ 100` (which easily suffices since $d \le 14$). Harmonize the header docstring to `≤ 100`.
4. **`VerifiedRot633.lean` L21–26 & `verify_standalone.py` L253–264:** Mention in Section 7.1 that `allowUnsafeReducibility` (used solely to attach `attribute [local irreducible]` to large certificate structures like `fastRegistry633`, analogous to SSReflect’s `locked` idiom) affects only elaborator unfolding heuristics and has zero effect on Lean’s kernel typechecker.
5. **PDF p. 38–41, References:** Reference 20 (`Gonthier, G. (2008). Formal proof—the four-color theorem. Notices of the AMS, 55(11), 1382–1393`) is cited accurately; you may also wish to cite the 2005 technical report (*A computer-checked proof of the Four Colour Theorem*, Microsoft Research Cambridge / Inria) when discussing `gtree`/`ctree` and `plainmap.v`.

---

## 5. Conclusion

This is an extraordinary piece of formal mathematics and proof engineering. By pairing a cohomological `SimpleGraph` planarity carrier with a deductive 4-strand chromatic tangle algebra, a $\Phi \equiv 0$ positive 2-ball Kirchhoff–Karp discharging table that eliminates all $d \ge 15$ in closed form, and a pure-kernel Pascal/butterfly Kempe engine, the author has not merely replicated the Four-Colour Theorem in Lean 4—he has simplified and sharpened its mathematical architecture. Once the clarifications and minor repository cleanups noted above are incorporated, this work will stand as a landmark reference in mechanized mathematics. I warmly recommend acceptance.
