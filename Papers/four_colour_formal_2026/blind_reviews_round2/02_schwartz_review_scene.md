# Dramatic Script: *The Pillowcase and the Microscope*
### A Refereeing Scene in Five Acts — Featuring Richard Evan Schwartz

---

### CHARACTER
**RICHARD EVAN SCHWARTZ** (late 50s), Chancellor’s Professor of Mathematics at Brown University. Geometer of polyhedral shapes, flat cone metrics, outer billiards, and projective dynamics; veteran programmer of interactive Java geometry laboratories and computer-assisted proofs; illustrator of mathematical picture books. Skeptical ofpompous jargon, allergic to hand-waving around edge cases, fiercely appreciative of clean combinatorial geometry when it actually works.

### SETTING
Richard’s home study on the East Side of Providence, Rhode Island. Late November evening, around 8:40 PM. Cold New England sleet ticks steadily against a tall sash window. 

On a wide oak desk:
- Two large monitors. On the left monitor: a PDF viewer. On the right monitor: an Emacs frame split into three panes over a dark terminal, plus a minimized dock icon of his own Java polyhedral-cone explorer from earlier in the afternoon.
- An unlined, heavy-weight 11×14 Strathmore spiral sketchpad—already half-filled with bold black ink drawings of notched octahedra, Eisenstein lattice parallelograms, and small gap-toothed cartoon monsters—flanked by three thick black Staedtler pigment liners and a chipped ceramic mug of black coffee gone lukewarm.

---

## ACT I: THE UNBLINDED PACKET & THE GROUND RULES

*(AT RISE: The study is lit only by a brass articulating architect’s lamp and the glow of the dual monitors. RICHARD clicks open the downloaded referee archive directory [`blind_packet`](file:///Users/fulkanjou/GraphColour) in his terminal, then pops [`four_colour_formal_2026.pdf`](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/four_colour_formal_2026.pdf) onto the left monitor. Page 1 fills the screen.)*

**RICHARD** *(reading aloud under his breath)*:
*"A Formal Proof of the Four-Colour Theorem on Combinatorially Embedded Planar Simple Graphs via Chromatic Tangles and Kirchhoff–Karp Discharging. Kyle Elliott Mathewson. Department of Psychology, Neuroscience and Mental Health Institute, and Department of Computing Science, University of Alberta. November 23, 2026."*

*(He blinks, leans back until the wooden swivel chair groans, and lets out a short, delighted bark of laughter.)*

**RICHARD** *(inner monologue)*:
Okay. First of all, whoever put together this "blind" packet forgot to strip the title page, not that anybody could stay anonymous with a 203-file Lean repository anyway. Second of all—Psychology and Neuroscience *and* Computing Science? Either this guy is a lunatic with a chatbot who proved `False → FourColor` by defining planar graphs to be empty, or we are living in a genuinely wild new era of mathematics. Possibly some convex combination of the two.

*(He scrolls down Page 1 to the Abstract, eyes narrowing professionally, picking up a thick black felt-tip pen and rolling it between his fingers.)*

**RICHARD** *(inner monologue)*:
Let’s see what’s actually being claimed before I get seduced or annoyed. *"203 Lean 4 files (138,763 lines)..."* Zero `sorry`, zero custom axioms, zero `native_decide`? Hold on. Zero `native_decide`?! Wait—Gonthier’s Coq proof leans heavily on computational reflection inside the kernel’s VM/bytecode reducer, and half the Lean 4 combinatorics papers I hear about nowadays quietly shove a massive C-compiled boolean check behind `Lean.ofReduceBool` via `native_decide` and hope nobody runs `#print axioms`. If he really eliminated `native_decide` across all 633 RSST configurations, Lean’s slow symbolic kernel reducer had to step through the certificates directly. How fast could that possibly run without melting RAM?

*(He flips ahead to Section 1.4, Page 6, and then jumps briefly to the Acknowledgements on Page 38.)*

**RICHARD** *(reading Page 6 and Page 38, nodding slowly)*:
*"Human–AI collaborative formalization... developed by a single human researcher working iteratively with frontier large-language-model coding assistants (Anthropic Claude Opus 4.6 and Google Gemini 3.1 Pro)..."*
Good. Thank goodness. He puts it right on the front table—Section 1.4 and the acknowledgements—instead of pretending he typed 138,000 lines of Lean tactics with bare knuckles in six months. I respect that. Honestly, I love writing 15,000 lines of Java by hand so I know where every single semicolon lives, so 138,000 lines of AI-coauthored Lean makes my skin itch a little bit. Because here is the classic failure mode of formalization—human *or* AI: the kernel guarantees your proof proves *your theorem statement*, and it says *nothing whatsoever* about whether your theorem statement means what a mathematician thinks the English words mean!

*(He flips open a fresh sheet on the Strathmore sketchpad and writes in big, blocky black marker across the top:)*

> **THE THREE WAYS A "FORMAL 4CT" CAN CHEAT:**
> **1. `IsPlanar` is secretly rigged (e.g., excludes hard graphs, or assumes an unproved embedding theorem).**
> **2. Hidden axioms / `unsafe` / `implemented_by` / `sorry` outside the checked cone.**
> **3. The companion claims in the prose oversell what the Lean theorems actually say.**

**RICHARD** *(tapping the pen cap against his teeth)*:
All right, Dr. Mathewson. Let’s look under the hood before I read another paragraph of sales pitch.

---

## ACT II: HOMOLOGICAL SPHERES, $K_5$ ON A TORUS, AND THE MISSING SHELL SCRIPT

*(On the right monitor, Richard opens [`FourColor/UnconditionalFourColor.lean`](file:///Users/fulkanjou/GraphColour/FourColor/UnconditionalFourColor.lean#L80-L120) in Emacs. He reads lines 80–119 line by line.)*

**RICHARD** *(mutters, leaning closer to the glass)*:
```lean
theorem SimpleGraph.IsPlanar.colorable_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsPlanar) :
    G.Colorable 4
```
Okay, `G : SimpleGraph V`, standard Mathlib `SimpleGraph` and `G.Colorable 4`. No custom hypermap graph wrapper on the outside! That’s already a huge improvement over Gonthier’s Coq boundary, where you had to trust that Georges Gonthier’s `hypermap` Dart algebra faithfully encoded loopless simple planar graphs. Here `SimpleGraph` and `Colorable 4` are Mathlib’s own definitions. Now: *what is `G.IsPlanar`?*

*(He tries to jump to `SimpleGraph/IsPlanar.lean`—nothing there. He frowns, opens [`FourColor/ClassicalPlanarInterface.lean`](file:///Users/fulkanjou/GraphColour/FourColor/ClassicalPlanarInterface.lean#L1-L30), sees `import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalEquiv` on line 1, and opens [`SimpleGraph/PlaneMap/SphericalEquiv.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1-L35) and [`SimpleGraph/PlaneMap/SphericalMap.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L45-L65). Wait—something in the header of [`SimpleGraph/PlaneMap.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap.lean#L1-L16) catches his eye. He immediately splits a pane to [`lakefile.toml`](file:///Users/fulkanjou/GraphColour/lakefile.toml#L1-L34) and [`lake-manifest.json`](file:///Users/fulkanjou/GraphColour/lake-manifest.json#L1-L15).)*

**RICHARD** *(blinking, scrolling [`lakefile.toml`](file:///Users/fulkanjou/GraphColour/lakefile.toml#L1-L34) up and down twice—it’s only 34 lines)*:
Hold everything. Wait a minute! Look at [`lakefile.toml`](file:///Users/fulkanjou/GraphColour/lakefile.toml#L10-L34):
`FourColorReducibility`, `FourColorTangles`, `FourColorImmersion`, `FourColorDischarging`, `FourColor`.
Where is `SimpleGraph`?!
Let me check [`Papers/four_colour_formal_2026/build_paper_assets.py`](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/build_paper_assets.py#L187-L199)... Look at lines 193–194:
```python
rel = p.relative_to(sg_dir).with_suffix("")
mod_key = "Mathlib.Combinatorics.SimpleGraph." + ".".join(rel.parts)
```
Aha!! Look at [`lake-manifest.json`](file:///Users/fulkanjou/GraphColour/lake-manifest.json#L4-L12)—it pins upstream `leanprover-community/mathlib4` at commit `300d0e535721bc098547106fc297d8ba2a63f6bb`. Upstream Mathlib does *not* have `Mathlib.Combinatorics.SimpleGraph.PlaneMap` yet—[`ClassicalPlanarInterface.lean`](file:///Users/fulkanjou/GraphColour/FourColor/ClassicalPlanarInterface.lean#L9-L10) literally says *"formalizing classical 18th- to 20th-century theorems not yet present in `Mathlib.Combinatorics.SimpleGraph`"*. He wrote the 32 files in `SimpleGraph/` under the `Mathlib.Combinatorics.SimpleGraph.*` namespace as a staged Mathlib PR! So to compile this project, a build script has to copy or symlink `SimpleGraph/*` into `.lake/packages/mathlib/Mathlib/Combinatorics/SimpleGraph/` (or compile an overlay on `LEAN_PATH`). And on PDF Page 32, Section 7.2, Item 1, he writes:
*"1. Kernel compilation and axiom audit (`referee_kit/run_kernel_audit.sh` and `referee_kit/SkepticalAudit.lean`)."*
Let me check `referee_kit/`...

*(He looks at `referee_kit/`: `SkepticalAudit.lean`, `TriTrieBench.lean`, `verify_standalone.py`, `generate_from_first_principles.py`. No `run_kernel_audit.sh`!)*

**RICHARD** *(scribbling Note #1 on his pad with a wry grin)*:
`referee_kit/run_kernel_audit.sh` was left out of the packet! And because `SimpleGraph/` isn't declared in [`lakefile.toml`](file:///Users/fulkanjou/GraphColour/lakefile.toml#L1-L34) and uses `Mathlib.Combinatorics.SimpleGraph.PlaneMap.*` module headers, a referee who just types `lake build` in a fresh directory without `run_kernel_audit.sh` is going to hit `unknown module prefix` on line 1 of Layer 3! That’s an easy packaging fix—either include `run_kernel_audit.sh` *and* better yet, stop squatting on the `Mathlib.` prefix before it’s merged into Mathlib, or add a proper Lake target—but he definitely needs to fix that before publication.

*(Now he turns back to the mathematics of [`SimpleGraph/PlaneMap/RotationSystem.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/RotationSystem.lean#L1-L220), [`SphericalMap.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L45-L95), [`EulerSharp.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/EulerSharp.lean#L75-L125), and [`RingJordan.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/RingJordan.lean#L20-L120), comparing against PDF Section 2, Pages 8–11. As he reads, his posture changes. The skeptical slouch disappears. He sits upright.)*

**RICHARD** *(inner monologue)*:
Wait a second. Look at `RotationSystem.Fills` in [`SphericalMap.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L49-L59) and [`RotationSystem.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/RotationSystem.lean#L510-L570).
A `RotationSystem G` is just a cyclic permutation of outgoing darts at each vertex (`next_fst`, single orbit `cyclic`). Faces are orbits of `faceNext d = R.next d.symm`. Then a 2-cell surface embedding is a **sphere**—or rather a disjoint union of spheres if `G` is disconnected!—if and only if $H_1(\Sigma; \mathbb{F}_2) = 0$: every mod-2 Eulerian edge subset (`IsEvenSet`) is a $\mathbb{Z}/2$-sum of facial boundaries (`Fills`)!

*(He opens [`SimpleGraph/PlaneMap/EulerSharp.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/EulerSharp.lean#L79-L119).)*

**RICHARD** *(whistling softly)*:
Oh, that is *slick*. Look at [`EulerSharp.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/EulerSharp.lean#L79-L119)—the entire sharp Euler inequality $|E| + 2 \le n + |F|$ is forty lines of $\mathbb{F}_2$ rank-nullity! Cycle space has codimension $\le n-1$ in edge space; boundary map from face space surjects onto cycle space with $(1,1,\dots,1)$ in its kernel because every undirected edge has two opposite darts, so $\dim Z_1 \le |F|-1$. Add them up: $|E| - (n-1) \le |F| - 1$. Done! No planar straight-line drawings, no polygonal Jordan curve nightmare, no triangulation induction bootstrap!

And wait—what if `Fills` were subtly buggy on disconnected graphs or higher-genus maps? Let me check how he rules out a torus and how he bridges to constructive planar maps.

*(He opens [`SimpleGraph/PlaneMap/SphericalEquiv.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1120-L1570) and [`referee_kit/SkepticalAudit.lean`](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean#L616-L659).)*

**RICHARD** *(smiling broadly now)*:
He proved **both** directions of Tutte–Mac Lane! An inductively built `PlaneMap` (start with one vertex, `grow` leaves into corners, `split` faces by chords) satisfies `Fills`, *and* every connected `SphericalMap` can be dismantled back down to a `PlaneMap` via leaf/non-bridge deletion (`connected_iff_exists_planeMap_mapIso`, [`SphericalEquiv.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1175-L1208)). Plus Kuratowski non-planarity of $K_5$ and $K_{3,3}$ ([`SphericalEquiv.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1480-L1575)), explicit 20-face rotation certificate for the icosahedron ([`Icosahedron.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/Icosahedron.lean#L1-L140)), *and* in [`SkepticalAudit.lean`](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean#L616-L659) he embeds $K_5$ on the flat torus with 5 square faces ($V - E + F = 5 - 10 + 5 = 0$) and proves `k5TorusRotation_not_fills` because the non-contractible meridian cycle `0-1-2-0` doesn't bound a mod-2 sum of square faces!

*(He checks off Item 1 on his sketchpad: **"1. `IsPlanar` is 100% legit—actually cleaner than Gonthier."** Then he flips open [`SimpleGraph/PlaneMap/SphericalFiveColor.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalFiveColor.lean#L213-L256) and [`RingJordan.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/RingJordan.lean#L26-L105).)*

**RICHARD** *(inner monologue)*:
And look how Kempe chain cross-blocking works (`alternating_walks_intersect` in [`SphericalFiveColor.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalFiveColor.lean#L213-L254) and `face_alternating_walks_meet` in [`RingJordan.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/RingJordan.lean#L410-L458)): if a red-blue chain connects $u_1$ to $u_3$ across a ring, close it up around the outside of the ring to get a simple cycle, use `Fills` to get a $\mathbb{Z}/2$ indicator function $c : \mathrm{Face} \to \mathbb{Z}_2$ (0 outside, 1 inside!), and watch the dual green-yellow chain try to get from $u_2$ (potential 0) to $u_4$ (potential 1) without crossing an edge of the red-blue cycle! That’s homology doing Jordan’s job in twenty lines. Really, really nice.

---

## ACT III: SIMPLEGRAPH SURGERY, CHROMATIC TANGLES, AND DEFLATING THE `seedK3` HYPE

*(Richard takes a sip of cold coffee, winces slightly, and moves into Layer 3: [`FourColor/Reducibility/ClaimGlue.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/ClaimGlue.lean#L40-L89), [`FourColor/Reducibility/CContract.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L475-L580), and [`FourColor/Reducibility/CGlueMerge.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlueMerge.lean#L84-L229), cross-referencing PDF Section 3, Pages 11–14.)*

**RICHARD** *(inner monologue)*:
Here’s where working directly on `SimpleGraph` instead of multigraphs/hypermaps *ought* to hurt like crazy: **C-reducibility**. In RSST, 384 out of the 633 configurations aren't D-reducible—you have to contract 1 to 4 edges before lifting the 4-coloring back. If you contract an edge $ab$ on a simple triangulation, two bad things happen immediately:
1. Common neighbors of $a$ and $b$ create parallel edges, which `SimpleGraph` forbids;
2. Worse, if the contractible set touches two non-adjacent ring vertices $u_p, u_q$ that happen to share an *exterior* chord in the host graph $T$, contracting creates a self-loop—or identifies two ring vertices so the quotient isn't guarded by the Birkhoff $\le 5$-cut condition (`Internally6`)!

Let’s see if he swept anything under the rug here.

*(He reads `Sweep2` in [`CContract.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L477-L579) and `colorable_of_cRed_merge` in [`CGlueMerge.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlueMerge.lean#L175-L228).)*

**RICHARD** *(nodding with genuine respect)*:
Look at line 487 of [`CContract.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L485-L505): instead of taking a topological quotient and Quotient-hell-ing the whole graph, he unhooks `b`’s darts one by one around its cyclic fan (`Sweep2`), calling `splitMap` to add `(a, w_i)` **only if `¬ M.Adj a (w i)`**, and deleting `(b, w_i)`, until `b` is left as an isolated vertex! Because `SimpleGraph` has fixed vertex type `Fin n`, he measures induction size by `Nat.card T.graph.support` (number of non-isolated vertices, [`ClaimGlue.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/ClaimGlue.lean#L30-L33)), so isolating `b` strictly drops `support` while keeping `Fin n` fixed! That avoids `Fin` reindexing nightmares *and* keeps `Fills` invariant step-by-step. And in [`CGlueMerge.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlueMerge.lean#L84-L170), he splits the 384 C-reducible configs into 333 fold-safe ones (`CF`, ring vertices never identified) and 51 merged-ring ones (`CM`, where identified ring pairs sit at ring distance $\le 4$, so `Internally6` forbids any host edge between them!). Not a single shortcut.

*(He turns to PDF Section 4, Pages 14–19: "Layer 4A: Chromatic Tangles and Deductive Synthesis from `seedK3`." He opens [`FourColor/SingleRuleK3.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L55-L355), [`FourColor/Tangles/K3SynthDict79.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthDict79.lean#L1-L60), [`FourColor/Tangles/K3SynthMarked200.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean#L1-L70), [`FourColor/Tangles/PureTangleKempe.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleKempe.lean#L1-L160), and [`FourColor/Tangles/PureCerts00.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureCerts00.lean#L1-L65).)*

**RICHARD** *(reading PDF Page 2 & Page 16, then squinting at [`SingleRuleK3.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L215-L345) and [`K3SynthMarked200.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean#L25-L45))*:
Okay—hold on, Kyle. Let’s separate the genuinely great engineering here from the slightly breathless poetry.

First, the genuinely great part: decomposing the 633 interiors into **79 prime boundary-indexed chromatic tangles** (plus 4 wheel sectors for hub configurations and 200 marked C-quotient atoms) composed along 4-pole interfaces via $16 \times 16$ boolean transfer matrices! That *is* a real conceptual and computational win. Why? Because on a ring of length $r=14$, there are $199,291$ canonical ring colorings (`|C_14|`), and if you have an interior of 15 vertices, naive DFS per boundary coloring inside Lean’s pure symbolic kernel would die a horrible death. Factoring the interior along 4-vertex cuts turns exponential interior search into bounded-width transfer-matrix multiplication, and storing explicit deletion-order witnesses `certs633` (`PureCerts00.lean`–`PureCerts11.lean`) lets `PureTangleKempe.lean` check Birkhoff’s Kempe-closure fixed point in **one single forward pass** instead of iterating rounds until stabilization! That’s *how* he killed `native_decide`. Brilliant.

*However*—*(he points his felt-tip marker directly at Box 1 on PDF Page 2 and Section 4.2 on Page 16)*—look at how he markets `SingleRuleK3`:
*"deductively synthesizes and certifies every configuration interior... from a single proper triangle (`seedK3`) via verified `glueK3`, `forgetVertex`, and `spokeGadget` operations..."*

Come on! Let’s call a spade a spade! Look at [`K3SynthMarked200.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean#L30-L35):
```lean
def seedEdge (u v z : Nat) : K3Prog :=
  .forgetVertex (.seedK3 u v z) z
```
If you have a ternary relation $R(u,v,z) = (c_u \neq c_v \wedge c_v \neq c_z \wedge c_z \neq c_u)$ over a 4-element set $\mathrm{Fin}\,4$, and you have conjunction (`glueK3`) and existential projection (`forgetVertex`), then $\exists z, R(u,v,z)$ is **literally just the binary inequality edge relation $c_u \neq c_v$**! In universal algebra / CSP language, the ternary triangle relation pp-defines $\neq$ over $\mathrm{Fin}\,4$, so *every* graph’s 4-coloring relation on earth is generated by `seedK3`, `glueK3`, and `forgetVertex`! And [`K3SynthExec.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthDict79.lean#L1-L19) + [`K3SynthMarked200.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean#L1-L60) still contain $79 + 4 + 200 = 283$ explicit straight-line `K3Prog` programs—nearly 5,000 lines in `K3SynthMarked200.lean` alone! So this isn't "generating all 633 configurations from one single geometric triangle axiom without casework"; what `K3Prog` actually is—and what `spokeGadget_iff` ([`SingleRuleK3.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L318-L341)) actually buys you—is a **verified bounded-treewidth / pathwidth variable-elimination DP compiler** for $\mathrm{CSP}(\mathrm{Fin}\,4, \neq)$! Calling it that is *more* informative to combinatorialists and computer scientists, not less!

*(He flips to PDF Page 19, Proposition 4.2 and Remark 4.3: "Quantized Sixth-Turn Patch Folding", and checks [`referee_kit/SkepticalAudit.lean`](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean#L698-L717). Suddenly he bursts out laughing and grabs his marker.)*

**RICHARD** *(writing on his sketchpad)*:
Oh, look at Proposition 4.2 on Page 19! Now you’re walking straight into my backyard—equilateral flat cone metrics!
He computes the interior discrete curvature sum across all 633 RSST configurations:
$$6\,Q_{\mathrm{int}}(K) = \sum_{v \in \mathrm{Int}(K)} (6 - d_v) \in \{0, 1, 2, 3, 4, 5, 6\},$$
with histogram `(6, 249, 223, 81, 59, 14, 1)` verified in [`SkepticalAudit.lean`](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean#L698-L717).
And then in the prose on Page 19 he says:
*"Every RSST interior patch carries non-negative net discrete curvature bounded by at most one hemisphere turn ($0 \le Q_{\mathrm{int}}(K) \le 1$)."*

Wait a second! *"One hemisphere turn"*?! What is a "hemisphere turn"?!
Let’s do the third-grade Gauss–Bonnet arithmetic! Give every triangle the unit equilateral flat metric, angles $\pi/3$. At an interior vertex of degree $d_v$, the cone angle is $d_v \frac{\pi}{3}$, so the concentrated Gaussian curvature (angle defect) is
$$\kappa_v = 2\pi - d_v \frac{\pi}{3} = \frac{\pi}{3}(6 - d_v).$$
Therefore $6\,Q_{\mathrm{int}}(K) = 6$ means total interior curvature $\sum \kappa_v = 6 \cdot \frac{\pi}{3} = 2\pi$!
In **angle / holonomy** units, $2\pi$ is **one full turn** ($Q_{\mathrm{int}} = 1$ full turn, six sixth-turns!), whereas on the unit sphere $S^2$ of total Gauss–Bonnet curvature $4\pi$ (twelve sixth-turns), curvature $2\pi$ is the **integral curvature of one hemisphere**! He smashed *"one full turn ($2\pi$)"* and *"one hemisphere of spherical curvature ($2\pi$ out of $4\pi$)"* together into the portmanteau *"one hemisphere turn"*!
*And* look closer at Remark 4.3: for the 67 high-degree hub configurations (`cf_566..632`, where a central hub has $d_v \in \{9,10,11\}$), that hub has **strictly negative** cone curvature $\kappa_v \in \{-\pi, -4\pi/3, -5\pi/3\}$—it’s a hyperbolic saddle! The patch is *not* locally positively folded; it only has $6\,Q_{\mathrm{int}}(K) \ge 0$ because the RSST construction surrounds that degree-$9..11$ saddle with enough degree-$5$ positive-curvature cones to overcompensate! He should say that explicitly—geometers reading Page 19 will love the exact saddle-vs-cone cancellation once the "hemisphere turn" phrasing is untangled.

---

## ACT IV: THREE LINES FOR ALL HUBS $d \ge 15$, AND THE DEGREE-5 HAT PINCH

*(Richard stretches his shoulders, gets up to pour half a glass of tap water from the hallway sink, and returns, settling in to read PDF Sections 5 and 6, Pages 20–30. He opens [`FourColor/Discharging/SphericalKirchhoffKarp.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean#L85-L137), [`FourColor/Discharging/KarpPure66.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/KarpPure66.lean#L1-L102), [`FourColor/Discharging/DampedB2Core.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedB2Core.lean#L120-L180), and [`FourColor/Discharging/DampedDeg14.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedDeg14.lean#L1-L23).)*

**RICHARD** *(staring at lines 91–127 of [`SphericalKirchhoffKarp.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean#L91-L127))*:
Wait. Wait a second. Is *that* the entire high-degree discharging bound?!

*(He reads lines 118–126 of [`SphericalKirchhoffKarp.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean#L118-L126) out loud:)*
```lean
theorem high_deg_finalCharge_nonpos (d : ℕ) (hd : 15 ≤ d)
    (inflow outflow : ℕ) (hin : inflow ≤ 6 * d) :
    10 * (6 - (d : ℤ)) + (inflow : ℤ) - (outflow : ℤ) ≤ 0 := by
  omega
```

**RICHARD** *(slapping the desk with his open palm)*:
Ha! *Ha!!* Hold on—let me verify `cpVal_le_six` right above it in [`DischargingSoundness.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DischargingSoundness.lean#L60-L130) and [`DischargingData633.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DischargingData633.lean#L1-L150)!
In RSST’s original 1997 paper, the 32 discharging rules have *signed* weights—some rules push charge forward and correction rules claw charge back—so bounding vertices of degree $d \ge 12$ requires delicate dart-sector pairing arguments to make sure negative rules don't fire without their positive partners.
Here, he re-optimized the rule table on the RSST configuration set: **35 chiral schemas (`schemas35`, 66 mirror-expanded rules `rules66`) with strictly positive integer weights in $\{1,2,3,4,5,6\}$, zero negative weights**, and scoped every rule’s sender condition to degree $\le 8$ so that on any directed dart $(u \to v)$, the rules firing on $(u \to v)$ have **mutually exclusive hypotheses** and therefore at most **one** rule fires per dart, sending at most $6$ units (i.e. $0.6$ in RSST’s $1/10$ scale)!
Wait: if every incoming dart brings at most $6$ and outgoing darts take away $\ge 0$ (because all weights are $\ge 0$!), then for any vertex of degree $d \ge 15$:
$$10(6 - d) + \mathrm{inflow} - \mathrm{outflow} \le 60 - 10d + 6d - 0 = 60 - 4d \le 0!$$
And at $d = 15$ surrounded by fifteen degree-5 vertices (`[5^{15}]`), $60 - 4(15) = 0$ is **razor-sharp**! And the cyclic Karp minimum-mean-cycle potential $\Phi$ on the 66-rule system is **identically zero** (`KarpPure66.lean`)!

*(He shakes his head in genuine admiration, jotting on the pad.)*

**RICHARD** *(inner monologue)*:
Okay, credit where credit is overwhelmingly due: *that* is a real mathematical improvement over RSST’s discharging presentation, not just a translation into Lean. Anyone who has ever tried to teach or referee the RSST discharging section knows how annoying the signed rule interactions and high-degree hub caps are. Making all weights positive, per-dart mutually exclusive with cap $6$, $\Phi \equiv 0$, and closing $5 \le d \le 14$ from a **single** box `[5,9]^{5d}` per degree using greedy pairwise-incompatible rule cliques (`evalMutexGroups` in [`DampedB2Core.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedB2Core.lean#L127-L145), just $5,571$ recursive subtrees across all 10 degrees!) makes the discharging half of the 4CT almost shockingly transparent.

Now—what about the **local-to-global immersion bridge** (Section 6, Pages 26–30)? That’s the exact place where Kempe/Heawood/Appel–Haken/Schmid historically tripped over self-touching rings and short chords! Let’s read [`Window2BallRigidity.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallRigidity.lean#L280-L477), [`Window2BallChords.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/Window2BallChords.lean#L1-L160), [`EmbWitnessPure.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessPure.lean#L1-L166), and [`EmbWitnessToRotOcc.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L390-L565).

*(He scrolls carefully through [`EmbWitnessToRotOcc.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L392-L490) and laughs quietly when he hits `walkRightPure` and `outerApex`.)*

**RICHARD** *(inner monologue)*:
Oh, *look* at that in Section 6.3 (PDF Page 29) and [`EmbWitnessToRotOcc.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L392-L490)! When you wrap an outer boundary ring around an interior sub-patch $S = \mathrm{im}\,\phi$ inside an `Internally6` triangulation, two consecutive interior boundary vertices $a_i, a_{i+1}$ can have an outer facial triangle $(a_i, a_{i+1}, w)$ whose apex $w$ merges with the neighboring outer apex $w'$ if $a_i$ has host degree $5$—a shared-apex "hat pinch" (`outerApex(Z, u+1) = outerApex(Z, u)`)! If you naively walk around the outer faces assuming distinct outer apices per boundary edge, you duplicate a ring vertex and break injectivity! You can practically *see* the scars in the code where Lean’s typechecker refused to let that pass until he implemented `walkRightPure` and proved `Internally6` forces $w = w'$ to be the *only* possible collision. That’s the proof assistant acting as a genuine mathematical microscope.

*(Wait—his eye catches two tiny code details in [`EmbWitnessToRotOcc.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L9-L20) and [`VerifiedRot633.lean`](file:///Users/fulkanjou/GraphColour/FourColor/VerifiedRot633.lean#L36-L40). He leans in.)*

**RICHARD** *(jotting two quick code-audit notes)*:
1. Funny fossil in [`EmbWitnessToRotOcc.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L9): line 9’s module docstring says `T'.graph.degree D0.fst ≤ 150` (and `buildZPure_length_lt_1000` on line 159 uses `hd150 : ... ≤ 150`), whereas `rfRowPure_props` (line 556) and `hasRotOcc_of_verifyEmbPure` (line 1536, Box 6 on PDF p. 30) tighten the hypothesis to `hd100 : ... ≤ 100` so the integer slot encodings `1000 + 2*i`, `2000 + rep`, `3000 + 10*a + s` in [`EmbWitnessPure.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessPure.lean#L19-L65) can never collide! Totally sound—since `UnconditionalDischarging633.lean` feeds it `d ≤ 14`—just update the stale `≤ 150` docstring on line 9.
2. Look at [`FourColor/VerifiedRot633.lean`](file:///Users/fulkanjou/GraphColour/FourColor/VerifiedRot633.lean#L36-L40) (and lines 272 and 364):
```lean
set_option allowUnsafeReducibility true in
attribute [local irreducible]
  VerifiedRotPure633.pureHdrs_0 ...
```
Aha! Let me check [`referee_kit/verify_standalone.py`](file:///Users/fulkanjou/GraphColour/referee_kit/verify_standalone.py#L255-L265)! Line 257 scans for standalone `\bunsafe\b`, so `allowUnsafeReducibility` passes. Now, as a matter of Lean 4 kernel semantics, `allowUnsafeReducibility` is **completely sound**—Lean’s kernel ignores `[irreducible]` attributes anyway; it’s purely an elaborator `simp`/unfolding lock so `simp` doesn't blow its stack unfolding 633 giant header lists! In PDF Section 7.1 (Page 31), he mentions *"a standard `[local irreducible]` unfolding lock in `VerifiedRot633.lean`"*, without mentioning `set_option allowUnsafeReducibility true`. Any paranoid referee who runs `grep -ri unsafe FourColor/` is going to jump out of their chair at those three lines until they check what the option actually does! He should explicitly spend two sentences in Section 7.1 explaining why `allowUnsafeReducibility` is elaborator-only and zero-trust kernel-safe.

---

## ACT V: THE PILLOWCASE ORBIFOLD, THE PHANTOM `bij_fin4_xor`, AND *SHAPES OF POLYHEDRA*

*(It is now past 11:15 PM. The sleet outside has quieted to a soft mist. Richard turns to the final pages of [`four_colour_formal_2026.pdf`](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/four_colour_formal_2026.pdf): Section 8, "Companion Results, Geometric Interpretation, and Discussion" (Pages 34–38), while opening [`FourColor/SimpleEquivalences.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SimpleEquivalences.lean#L50-L120) and [`FourColor/ConstructiveShowcase.lean`](file:///Users/fulkanjou/GraphColour/FourColor/ConstructiveShowcase.lean#L1-L120) on the right monitor.)*

*(Suddenly, reading PDF Page 37, Section 8.2, Richard freezes. He looks at [`FourColor/SingleRuleK3.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L68-L105), runs an incremental search in Emacs across `SingleRuleK3.lean`, then across `SimpleEquivalences.lean`.)*

**RICHARD** *(aha!)*:
Gotcha! Caught a real live phantom identifier!
Look at PDF Page 37, top paragraph of Section 8.2:
*"Identifying the 4 colours with the Klein four-group $V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2$ (`bij_fin4_xor` in `SingleRuleK3.lean`)..."*
There is **no `bij_fin4_xor` anywhere in [`SingleRuleK3.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L68-L105)**—nor anywhere else in the packet! In [`SingleRuleK3.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L71-L90), lines 71–80 define `colorXor` and `fourthColor`, and in [`SimpleEquivalences.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SimpleEquivalences.lean#L53-L65), line 53 defines `fin4EquivZMod2Prod : Fin 4 ≃ ZMod 2 × ZMod 2`! Classic stale identifier name left over from an earlier refactor or LLM draft of the manuscript prose.

*(Then his eyes drop twenty lines further down Page 37, into Section 8.3: "Open Directions". He reads the bulleted paragraph on **Polyhedral and curvature bounds on configuration libraries**.)*

**RICHARD** *(reading aloud, very slowly)*:
*"Proposition 4.2 shows that every RSST configuration interior has quantized sixth-turn curvature $6\,Q_{\mathrm{int}}(K) \in \{0,1,2,3,4,5,6\}$... Understanding the exact geometric trade-off between maximum ring length, discharging neighborhood radius, and interior curvature deficit—compare Schwartz’s recent polyhedral cone analysis of non-negatively curved $d_v \le 6$ sphere triangulations [42, 35]—could guide the design of substantially smaller reducible sets..."*

*(Richard stares at the screen for five full seconds. Then a slow, crooked, thoroughly amused smile spreads across his face. He pulls the 11×14 Strathmore sketchpad squarely in front of him, uncaps his thickest black marker, and draws two bold geometric figures side by side: on the left, a regular tetrahedron $K_4$ folding two-to-one / four-to-one down onto a flat triangular pillowcase $S^2(2,2,2)$; on the right, a notched equilateral triangulation with six cone points of degree $4$ and black/white $\pm 1$ signs inside every triangle.)*

**RICHARD** *(speaking half to the room, half to the sketchpad as his marker flies)*:
Oh, Kyle. You cited my paper `[35]` (*The Four Color Theorem meets Shapes of Polyhedra*), and you put it **one inch below** your Section 8.2 pillowcase orbifold $K_4 / V_4 \cong S^2(2,2,2)$, and you missed the *entire algebraic-geometric bridge* connecting your Section 8.1, your Section 8.2, and `[35]`!

First of all—let’s get the Thurston stratum right! Calling `[35]` an analysis of *"non-negatively curved $d_v \le 6$ sphere triangulations"* flattens out the whole point! Generic $d_v \le 6$ sphere triangulations have twelve degree-$5$ vertices—that’s the **icosahedral $(6,\dots,6,5^{12})$ stratum** of Bill Thurston’s 1998 Eisenstein moduli space `[42]`, complex dimension $9$. What I studied in `[35]` is specifically the **octahedral $(6,\dots,6,4,4,4,4,4,4)$ stratum**—six degree-$4$ vertices of curvature $+\frac{2\pi}{3}$ each ($6 \times \frac{2\pi}{3} = 4\pi$), real dimension $8$, complex dimension $4$—because on $(6,\dots,6,4^6)$ triangulations, 4-colorings organize into combinatorial types $\tau$ whose realizations are **Eisenstein lattice points inside rational polyhedral cones $\mathcal{C}_\tau$ of real dimension $\ge 4$**, with an integral quadratic form $Q_\tau$ measuring $3 \times \#\text{triangles}$!

And **why** did that happen in `[35]`, and how does it connect to **your** Section 8.1 and Section 8.2?!
Look at the orientation-preserving symmetry group $A_4$ of the target tetrahedron $K_4$!

*(He writes in bold black ink right across the middle of the sketchpad:)*

$$1 \longrightarrow V_4 \longrightarrow A_4 \longrightarrow \mathbb{Z}_3 \longrightarrow 1$$

**RICHARD** *(inner monologue, eyes bright with geometric excitement)*:
Every proper 4-coloring of a sphere triangulation $T$ is a non-degenerate simplicial map $c : T \to K_4$!
Now look at the two halves of the semidirect product $A_4 = V_4 \rtimes \mathbb{Z}_3$:
1. **Your Section 8.1 & 8.2 ($V_4 \cong \mathbb{F}_2 \times \mathbb{F}_2$, the normal subgroup):** Quotienting $K_4$ by the free vertex-transitive action of $V_4$ kills all 4 vertices down to 1 vertex and all 4 triangles down to 1 fundamental pillowcase face (`seedK3` on the rhombic disphenoid orbifold $S^2(2,2,2)$!), while preserving the **3 non-zero difference classes $V_4 \setminus \{0\}$ on edges**—which gives Tait’s 3-edge-coloring / your bipartite-team and two-even-subgraph equivalences in [`SimpleEquivalences.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SimpleEquivalences.lean#L95-L644)!
2. **Heawood’s 1898 $\mathbb{F}_3$ Theorem & `[35]` ($\mathbb{Z}_3 = A_4 / V_4$, the quotient):** Instead of forgetting triangle orientations, pull back the **orientation** of $K_4$ along $c : T \to K_4$! Every triangle $f$ of $T$ maps onto a face of $K_4$ either preserving orientation ($\epsilon_f = +1 \in \mathbb{F}_3^\times$, black) or reversing orientation ($\epsilon_f = -1 \in \mathbb{F}_3^\times$, white), and around every vertex $v$ of $T$ the holonomy in $\mathbb{Z}_3 = A_4 / V_4$ vanishes:
$$\sum_{f \ni v} \epsilon_f \equiv 0 \pmod 3!$$
And when $T$ is simply connected ($H_1(T; \mathbb{F}_2) = 0$—literally **your** `RotationSystem.Fills`!), that mod-3 face-sign congruence lifts all the way from $\mathbb{Z}_3$ back up across $V_4$ to a full 4-coloring $c : T \to K_4$! That $\mathbb{Z}_3$ / cube-root-of-unity $\omega = e^{2\pi i / 3}$ structure is **why** Thurston’s Eisenstein integers $\mathbb{Z}[\omega]$ and Heawood’s $\pm 1 \pmod 3$ black/white triangles talk to each other in `[35]`! And right now, [`SimpleEquivalences.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SimpleEquivalences.lean#L1-L644) has *only* the $\mathbb{F}_2 \times \mathbb{F}_2$ equivalences—it doesn't even mention Heawood’s $\mathbb{F}_3$ face-sign equivalence!

*(Richard caps his marker with a decisive CLICK. He looks back over the six sheets of notes he has filled: the build-packaging catch (`SimpleGraph` Mathlib namespace + missing `run_kernel_audit.sh`), the phantom `bij_fin4_xor`, the `allowUnsafeReducibility` transparency note, the `hd150`/`hd100` docstring nit, the `seedK3` CSP-pathwidth framing calibration, the "hemisphere turn" Gauss–Bonnet correction, the $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$ geometric synthesis, and—above all—his deep, ungrudging admiration for a genuinely complete, zero-`native_decide`, Mathlib-native formalization of the Four-Color Theorem whose discharging and homological Jordan layers are cleaner than anything previously put in a proof assistant.)*

**RICHARD** *(cracking his knuckles over the keyboard, opening a fresh buffer `referee_report.md`)*:
All right. This is a genuinely important paper, and it deserves a referee report that doesn't pull a single punch *or* withhold an ounce of earned praise. Let’s write it properly.

*(LIGHTS FADE SLOWLY TO DESK LAMP SPOTLIGHT AS HE TYPES.)*

---
---

# Formal Referee Report

**Manuscript:** *A Formal Proof of the Four-Colour Theorem on Combinatorially Embedded Planar Simple Graphs via Chromatic Tangles and Kirchhoff–Karp Discharging* ([`four_colour_formal_2026.pdf`](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/four_colour_formal_2026.pdf), 41 pp., plus Lean 4 and Python referee archive)  
**Recommendation:** **Accept subject to minor-to-moderate revisions (and a mandatory build-script packaging fix)**

---

### 1. Executive Summary and Overall Evaluation

This paper and its accompanying ~139,000-line Lean 4 formalization accomplish something major: the first complete, unconditional formal proof of the Four-Color Theorem in Lean 4 stated directly on Mathlib’s standard `SimpleGraph` and `SimpleGraph.Colorable 4` types ([`UnconditionalFourColor.lean`](file:///Users/fulkanjou/GraphColour/FourColor/UnconditionalFourColor.lean#L82-L92)), verified inside the pure symbolic Lean 4 kernel using **only** the three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) and **zero** compiler-trust reflection axioms (`Lean.ofReduceBool` / `Lean.trustCompiler` via `native_decide`).

Having spent considerable time auditing both the 41-page manuscript and the underlying Lean 4 and Python source files across all four architectural layers, I want to emphasize two conclusions up front:

1. **The formal specification is completely honest and mathematically airtight.** When auditing any formalization of a famous theorem—especially one developed with extensive LLM assistance, which the author discloses forthrightly and commendably in Section 1.4 and the Acknowledgements—the referee’s primary job is to check whether the top-level definitions mean what mathematicians intend. Here they manifestly do, and in fact the specification layer is *cleaner* than Gonthier’s landmark 2005 Coq proof. Rather than stating the theorem on a bespoke algebraic hypermap algebra, the author defines spherical embeddings directly on `Mathlib.Combinatorics.SimpleGraph` via single-orbit rotation systems satisfying Mac Lane’s mod-2 cycle-filling condition $H_1(\Sigma; \mathbb{F}_2) = 0$ (`RotationSystem.Fills`, [`SphericalMap.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalMap.lean#L49-L59)), proves the full two-way connected map isomorphism with inductively generated Tutte plane maps (`SphericalMap ↔ PlaneMap`, [`SphericalEquiv.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalEquiv.lean#L1175-L1208)), proves Kuratowski non-planarity of $K_5$ and $K_{3,3}$ ([`UnconditionalFourColor.lean`](file:///Users/fulkanjou/GraphColour/FourColor/UnconditionalFourColor.lean#L112-L118)), and even includes an adversarial flat-torus embedding of $K_5$ proving that non-contractible meridians violate `Fills` (`k5TorusRotation_not_fills`, [`SkepticalAudit.lean`](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean#L616-L659)).
2. **Several proof components represent genuine mathematical and algorithmic advances in how the RSST proof is organized, not merely a translation of Coq into Lean.** At the same time, a few rhetorical claims in the paper slightly oversell what `seedK3` synthesis is doing conceptually, a couple of geometric remarks (including Proposition 4.2’s terminology and Section 8’s discussion of the pillowcase orbifold and polyhedral cone geometry) miss deeper structural connections, one Lean identifier cited in the text does not exist in the codebase, and **the referee archive as packaged omits `referee_kit/run_kernel_audit.sh` and leaves `SimpleGraph/` unmapped in `lakefile.toml`**, breaking a naive out-of-the-box `lake build`.

All of the flaws I found are straightforward to fix, and none threaten the soundness of the proof. Once they are addressed, this will be a landmark publication in formalized mathematics and structural graph theory.

---

### 2. Major Mathematical and Formal Highlights

Four technical achievements in the codebase deserve particular recognition:

1. **Homological Planar Topology (`SimpleGraph/PlaneMap/`, Layers 1–2):**  
   Proving the sharp Euler inequality $|E| + 2 \le n + |F|$ in ~40 lines of $\mathbb{F}_2$ rank-nullity ([`EulerSharp.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/EulerSharp.lean#L79-L119)) and deriving discrete Jordan separation / Kempe-chain cross-blocking via $\mathbb{Z}/2$ face potentials (`alternating_walks_intersect` in [`SphericalFiveColor.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalFiveColor.lean#L213-L254) and `face_alternating_walks_meet` in [`RingJordan.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/RingJordan.lean#L410-L458)) completely bypasses polygonal plane topology without sacrificing `SimpleGraph` fidelity.
2. **Loop-Free Spoke-Forest Contraction Directly on `SimpleGraph` (Layer 3):**  
   Implementing C-reducibility directly on loopless, multiedge-free `SimpleGraph` (`Fin n`) by iteratively detaching cyclic fan darts (`Sweep2` in [`CContract.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CContract.lean#L477-L579), conditionally invoking `splitMap` only when `¬ M.Adj a (w i)` and leaving contracted endpoints isolated so `Nat.card T.graph.support` strictly decreases) while separating 333 fold-safe (`CF`) from 51 merged-ring (`CM`) configurations via `Internally6` short-chord exclusion ([`CGlueMerge.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Reducibility/CGlueMerge.lean#L84-L228)) is first-rate combinatorial surgery.
3. **Strictly Positive 66-Rule Kirchhoff–Karp Discharging & 3-Line High-Degree Closure (Layer 4B):**  
   Re-optimizing RSST’s signed 32-rule discharging table into 35 chiral schemas (`schemas35` / `rules66` in [`DischargingData633.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DischargingData633.lean#L1-L165)) with **strictly positive weights in $\{1,\dots,6\}$**, per-dart mutual exclusivity (`cpVal_le_six`), identically zero Karp potential $\Phi \equiv 0$ ([`KarpPure66.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/KarpPure66.lean#L1-L102)), and single-root mutex-clique branch-and-bound certificates for $5 \le d \le 14$ ([`DampedB2Core.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/DampedB2Core.lean#L127-L165)) is a genuine mathematical simplification of RSST. Closing *every* vertex of degree $d \ge 15$ in three lines of `omega` via $10(6-d) + 6d = 60 - 4d \le 0$ ([`SphericalKirchhoffKarp.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Discharging/SphericalKirchhoffKarp.lean#L118-L126))—tight at `[5^{15}]`—is a gem.
4. **2-Ball Immersion Rigidity and Pure-Kernel Witness Verification (Layers 4A & 4B):**  
   Factoring interiors into 79 prime 4-pole chromatic tangles plus explicit deletion-order Kempe closure schedules (`PureCerts00..11`, [`PureTangleKempe.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/PureTangleKempe.lean#L1-L180)) makes zero-`native_decide` symbolic kernel verification tractable, while the 2-ball immersion proof (`walkRightPure` handling the subtle degree-5 shared-apex "hat pinch" `outerApex(Z, u+1) = outerApex(Z, u)` in [`EmbWitnessToRotOcc.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L392-L490)) illustrates how formalization catches real geometric degeneracies.

---

### 3. Substantive Mathematical, Geometric, and Framing Critiques

#### 3.1. Calibrating the Rhetoric Around "Synthesis from a Single Triangle (`seedK3`)" (Abstract, Section 1.2, Section 4.2)
Throughout the Abstract, Introduction (pp. 1–3), and Section 4.2 (pp. 16–17), the manuscript frames `SingleRuleK3` as *"deductively synthesizing and certifying every configuration interior... from a single proper triangle (`seedK3`)"*. While the Lean theorems (`synth_dict79_valid_from_seedK3`, `synth_wheel4_valid_from_seedK3`, `synth_marked200_valid_from_seedK3` in [`UnconditionalFourColor.lean`](file:///Users/fulkanjou/GraphColour/FourColor/UnconditionalFourColor.lean#L122-L151)) are completely sound, the prose risks sounding slightly mystical where something very concrete and classical is happening:
- Over $\mathrm{Fin}\,4$, the ternary proper-triangle relation $R(u,v,z) = (c_u \neq c_v \wedge c_v \neq c_z \wedge c_z \neq c_u)$ **primitive-positively defines** the binary inequality relation $c_u \neq c_v$ via existential projection $\exists z\, R(u,v,z)$—indeed, [`K3SynthMarked200.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean#L30-L31) explicitly defines `def seedEdge (u v z : Nat) : K3Prog := .forgetVertex (.seedK3 u v z) z`! Consequently, *every* finite graph’s 4-coloring relation is expressible from `seedK3` via conjunction (`glueK3`) and existential projection (`forgetVertex`).
- Furthermore, the formalization still carries $79 + 4 + 200 = 283$ explicit per-atom straight-line `K3Prog` scripts (nearly 5,000 lines in [`K3SynthMarked200.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthMarked200.lean#L1-L200) alone).
- **What `K3Prog` + `spokeGadget` ([`SingleRuleK3.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L318-L341)) actually achieves**—and why it works so well—is a **verified bounded-pathwidth / treewidth variable-elimination dynamic-programming compiler** for $\mathrm{CSP}(\mathrm{Fin}\,4, \neq)$, replacing naive per-ring-coloring backtracking over up to 15 interior vertices with compositional 4-pole transfer matrices. Explaining this explicitly in terms of primitive-positive definability and bounded-width CSP variable elimination will make Section 4.2 much clearer and more convincing to combinatorics and CS readers.

#### 3.2. Flat Cone Metrics, "Hemisphere Turns," and Interior Saddles in Proposition 4.2 & Remark 4.3 (PDF p. 19)
In Proposition 4.2 (p. 19; verified in [`SkepticalAudit.lean`](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean#L698-L717)), the author shows that across all 633 RSST configurations,
$$6\,Q_{\mathrm{int}}(K) = \sum_{v \in \mathrm{Int}(K)} (6 - d_v) \in \{0,1,2,3,4,5,6\},$$
with band histogram `(6, 249, 223, 81, 59, 14, 1)`, and writes: *"Every RSST interior patch carries non-negative net discrete curvature bounded by at most one hemisphere turn ($0 \le Q_{\mathrm{int}}(K) \le 1$)."*
Two geometric clarifications are needed here:
1. **"Full turn" vs. "hemisphere curvature":** Equipping every triangle with the unit equilateral flat metric (angles $\pi/3$) gives each interior vertex $v$ cone angle $d_v \pi / 3$ and concentrated Gaussian curvature $\kappa_v = \frac{\pi}{3}(6 - d_v)$. Thus $6\,Q_{\mathrm{int}}(K) \le 6$ means $\sum_{v \in \mathrm{Int}(K)} \kappa_v \le 6 \cdot \frac{\pi}{3} = 2\pi$. In angular units, $2\pi$ is **one full turn** ($Q_{\mathrm{int}} \le 1$ turn = six sixth-turns), which equals the **integrated Gaussian curvature of one hemisphere** of $S^2$ (half of the sphere’s total Gauss–Bonnet curvature $4\pi = 12$ sixth-turns). The phrase *"one hemisphere turn"* conflates angular turns ($2\pi$) with spherical area ($2\pi$ out of $4\pi$); please write *"at most one full turn ($2\pi$) of angle defect—i.e., half the total $4\pi$ curvature of the sphere (one hemisphere’s worth of curvature)."*
2. **Local negative curvature (saddles) in the 67 hub configurations:** Remark 4.3 notes that $6\,Q_{\mathrm{int}} \le 6$ holds even for high-degree hubs (`cf_566..632`, $d_v \in \{9,10,11\}$), but the text around Proposition 4.2 speaks of *"sixth-turn patch folding"*, which suggests positive local curvature everywhere. In fact, a hub with $d_v \in \{9,10,11\}$ is a **hyperbolic cone saddle** of negative curvature $\kappa_v \in \{-\pi, -4\pi/3, -5\pi/3\}$; $Q_{\mathrm{int}}(K)$ remains in $[0,1]$ only because RSST surrounds each high-degree hub with enough positive-curvature degree-5 neighbors to cancel the saddle’s angle excess! Pointing out this exact cone-vs-saddle cancellation makes Remark 4.3 much sharper geometrically.

#### 3.3. Unifying Section 8.1, Section 8.2 (Pillowcase Orbifold $K_4 / V_4$), and Citation `[35]` (*Shapes of Polyhedra*) via $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$ (PDF pp. 35–37)
In Section 8.3 (p. 37), the manuscript parenthetically cites Thurston `[42]` and Schwartz `[35]` as *"Schwartz’s recent polyhedral cone analysis of non-negatively curved $d_v \le 6$ sphere triangulations [42, 35]"*. Two points are worth correcting and deepening here:
1. **Accurate description of the Thurston stratum in `[35]`:** Generic non-negatively curved $d_v \le 6$ sphere triangulations have 12 degree-5 vertices and live in the 9-complex-dimensional icosahedral $(6,\dots,6,5^{12})$ stratum of Thurston’s Eisenstein moduli space `[42]`. By contrast, `[35]` specifically investigates the **octahedral $(6,\dots,6,4,4,4,4,4,4)$ stratum** (6 cone vertices of degree 4, curvature $+2\pi/3$ each; complex dimension 4, real dimension 8), showing that 4-colorings on this stratum partition into combinatorial types $\tau$ parametrized by Eisenstein lattice points in rational polyhedral cones $\mathcal{C}_\tau$ ($\dim_{\mathbb{R}} \ge 4$) equipped with an integral quadratic area form $Q_\tau$.
2. **The missed $A_4 = V_4 \rtimes \mathbb{Z}_3$ bridge right next door in Sections 8.1–8.2:** Just twenty lines earlier, Section 8.2 introduces the rhombic disphenoid pillowcase quotient $K_4 / V_4 \cong S^2(2,2,2)$ connecting `seedK3` to Section 8.1’s $\mathbb{F}_2 \times \mathbb{F}_2$ equivalences ([`SimpleEquivalences.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SimpleEquivalences.lean#L95-L644)). Notice how Section 8.1–8.2 and `[35]` fit together via the short exact sequence of the orientation-preserving tetrahedral group $A_4 = \mathrm{Aut}^+(K_4)$:
   $$1 \longrightarrow V_4 \longrightarrow A_4 \longrightarrow \mathbb{Z}_3 \longrightarrow 1.$$
   Every proper 4-coloring of a triangulation $T$ is a non-degenerate simplicial map $c : T \to K_4$.
   - Quotienting $K_4$ by the normal subgroup $V_4 \cong \mathbb{F}_2 \times \mathbb{F}_2$ collapses the 4 vertices and 4 faces to the 1-vertex, 1-face pillowcase orbifold $S^2(2,2,2)$ while retaining the 3 non-zero edge-difference classes $V_4 \setminus \{0\}$ (Tait’s 3-edge-coloring and the bipartite/even-subgraph equivalences formalized in [`SimpleEquivalences.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SimpleEquivalences.lean#L95-L644)).
   - Complementarily, projecting onto the quotient $\mathbb{Z}_3 = A_4 / V_4$ (equivalently, pulling back the orientation of $K_4$ along $c : T \to K_4$) assigns each triangle $f$ of $T$ a folding sign $\epsilon_f \in \{\pm 1\} \subset \mathbb{F}_3^\times$ satisfying **Heawood’s 1898 congruence** $\sum_{f \ni v} \epsilon_f \equiv 0 \pmod 3$ at every vertex $v$—which lifts back across $V_4$ to a full 4-coloring precisely when $H_1(T; \mathbb{F}_2) = 0$ (literally the author’s `RotationSystem.Fills`!). That $\mathbb{Z}_3$ / cube-root-of-unity $\omega = e^{2\pi i/3}$ structure is what links Heawood’s triangle signs to Thurston’s Eisenstein lattice $\mathbb{Z}[\omega]$ in `[35]`.  
   Adding a brief remark on this $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$ duality in Section 8.2–8.3 (and optionally adding Heawood’s $\mathbb{F}_3$ face-sign theorem to [`SimpleEquivalences.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SimpleEquivalences.lean)) would tie Section 8 together beautifully.

---

### 4. Build Reproducibility and Verification-Engineering Audit

1. **Missing `referee_kit/run_kernel_audit.sh` and Unmapped `SimpleGraph/` Library in `lakefile.toml` (Mandatory Packaging Fix):**  
   - PDF Section 7.2 (p. 32, Item 1) states that the referee kit includes `referee_kit/run_kernel_audit.sh` to compile the proof from source and run `SkepticalAudit.lean`. However, `referee_kit/run_kernel_audit.sh` is **absent** from `referee_kit/` in the archive.
   - More importantly, [`lakefile.toml`](file:///Users/fulkanjou/GraphColour/lakefile.toml#L1-L34) defines `[[lean_lib]]` targets only for `FourColorReducibility`, `FourColorTangles`, `FourColorImmersion`, `FourColorDischarging`, and `FourColor`, while [`lake-manifest.json`](file:///Users/fulkanjou/GraphColour/lake-manifest.json#L4-L13) points `mathlib` to upstream `leanprover-community/mathlib4` at rev `300d0e535721bc098547106fc297d8ba2a63f6bb`. Meanwhile, the 32 files in `SimpleGraph/` (Layers 1–2, e.g. [`SimpleGraph/PlaneMap.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap.lean#L1-L16)) are imported across Layer 3 and Layer 4 as `Mathlib.Combinatorics.SimpleGraph.PlaneMap.*` (confirming [`build_paper_assets.py`](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/build_paper_assets.py#L187-L199) and [`verify_standalone.py`](file:///Users/fulkanjou/GraphColour/referee_kit/verify_standalone.py#L186-L198)). Without `run_kernel_audit.sh` staging/overlaying `SimpleGraph/` into `.lake/packages/mathlib/Mathlib/Combinatorics/SimpleGraph/` (or setting `LEAN_PATH`), running a bare `lake build` from [`lakefile.toml`](file:///Users/fulkanjou/GraphColour/lakefile.toml) alone cannot resolve `Mathlib.Combinatorics.SimpleGraph.PlaneMap.*`!
   - **Action required:** Include `referee_kit/run_kernel_audit.sh` in the archive, *and* ideally either configure a standalone `[[lean_lib]]` target in `lakefile.toml` (e.g. under a non-colliding `SimpleGraphPlaneMap` prefix or documented Lake overlay) so `lake build` works cleanly without mutating `.lake/packages/mathlib`.
2. **Candid Disclosure of `set_option allowUnsafeReducibility true` in Section 7.1:**  
   - In [`FourColor/VerifiedRot633.lean`](file:///Users/fulkanjou/GraphColour/FourColor/VerifiedRot633.lean#L36-L40) (lines 36, 272, and 364), `set_option allowUnsafeReducibility true` is used to attach `attribute [local irreducible]` to chunked configuration header lists (`pureHdrs_0..3` and `cRedSpecs_0..3`).
   - As Lean 4 experts know, `allowUnsafeReducibility` does **not** weaken kernel soundness (the Lean 4 kernel ignores `[irreducible]` attributes during typechecking; only elaborator tactics like `simp` consult them, whereas `unsafe def` or `@[implemented_by]` compromise soundness and are rightly banned by [`verify_standalone.py`](file:///Users/fulkanjou/GraphColour/referee_kit/verify_standalone.py#L257)). Still, because Section 7.1 (p. 31) explicitly discusses `[local irreducible]` in `VerifiedRot633.lean`, please add a parenthetical sentence explaining why `allowUnsafeReducibility` appears on lines 36/272/364 and why it has zero effect on the Lean kernel’s trusted computing base.

---

### 5. Line-by-Line Manuscript and Code Errata

1. **PDF p. 37, Section 8.2 (Non-existent Lean identifier `bij_fin4_xor`):**  
   The text states: *"Identifying the 4 colours with the Klein four-group $V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2$ (`bij_fin4_xor` in `SingleRuleK3.lean`)..."*  
   There is no declaration named `bij_fin4_xor` anywhere in [`FourColor/SingleRuleK3.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SingleRuleK3.lean#L68-L105) (which defines `colorXor` at line 71 and `fourthColor` at line 80) or elsewhere in the repository; the explicit equivalence `Fin 4 ≃ ZMod 2 × ZMod 2` is `fin4EquivZMod2Prod` in [`FourColor/SimpleEquivalences.lean`](file:///Users/fulkanjou/GraphColour/FourColor/SimpleEquivalences.lean#L53-L65) (line 53). Please replace `bij_fin4_xor` with the actual declaration names.
2. **PDF p. 2 (Box 1), p. 17 (Box 4), and p. 32 (Table 8) — Minor Identifier Abbreviations vs. Exported Names:**  
   - In [`UnconditionalFourColor.lean`](file:///Users/fulkanjou/GraphColour/FourColor/UnconditionalFourColor.lean#L128-L130) (line 128), the top-level exported theorem is `all_79_k3progs_cover_atom_graphs`, delegating to `K3SynthDict79.all79_progs_cover_atom_graphs` ([`K3SynthDict79.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Tangles/K3SynthDict79.lean#L46), Box 4).
   - In Table 8 (p. 32), `SkepticalAudit.lean` check #1 is listed as `planeMap_four_color, IsPlanar.colorable_four`, whereas [`referee_kit/SkepticalAudit.lean`](file:///Users/fulkanjou/GraphColour/referee_kit/SkepticalAudit.lean#L47-L75) names its wrapper theorems `audit_planeMap_four_color`, `audit_planar_four_color`, and `audit_connected_sphericalMap_iff_planeMap`. Note in the Table 8 caption that names are abbreviated modulo the `audit_` wrapper prefix (or give exact identifiers).
3. **[`FourColor/Immersion/EmbWitnessToRotOcc.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessToRotOcc.lean#L9) (line 9 vs. lines 556 & 1536) — Stale Degree Bound in Module Docstring:**  
   Line 9’s docstring states *"provided `T'.graph.degree D0.fst ≤ 150` (satisfied with margin since discharging only invokes configurations at degree `≤ 14`)"*, whereas `rfRowPure_props` (line 556) and the main theorem `hasRotOcc_of_verifyEmbPure` (line 1536; reproduced accurately in PDF Box 6, p. 30) require `hd100 : T'.graph.degree D0.fst ≤ 100` to keep the slot encodings `1000 + 2*i`, `2000 + rep`, `3000 + 10*a + s` in [`EmbWitnessPure.lean`](file:///Users/fulkanjou/GraphColour/FourColor/Immersion/EmbWitnessPure.lean#L19-L65) disjoint. Update `≤ 150` to `≤ 100` in line 9’s docstring.
4. **[`lean-toolchain`](file:///Users/fulkanjou/GraphColour/lean-toolchain#L1) (`leanprover/lean4:v4.35.0-rc3`):**  
   If a stable `v4.35.0` release tag is available by camera-ready time, pinning a final release rather than a release candidate (`rc3`) will slightly improve long-term archival durability.
5. **PDF p. 11, Section 2.5 ("Constructive five-colour theorem..."):**  
   Section 2.5 notes that [`SphericalFiveColor.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalFiveColor.lean) proves the 5-color theorem constructively as a self-contained warm-up, though [`SphericalFiveColor.lean`](file:///Users/fulkanjou/GraphColour/SimpleGraph/PlaneMap/SphericalFiveColor.lean#L215) itself uses `classical` on `SphericalMap` (`Colorable 5` in `Prop`); the genuinely computable `Coloring (Fin 4)` extractor lives in [`ConstructiveShowcase.lean`](file:///Users/fulkanjou/GraphColour/FourColor/ConstructiveShowcase.lean). Replace *"Constructive five-colour theorem"* in the Section 2.5 subheading with *"Self-contained five-colour theorem and Jordan cross-blocking warm-up"* to avoid conflating `Prop`-valued existence with computable witness extraction (Section 8.1).

---

### 6. Summary for the Editor

This is a remarkable piece of work. It gives the mathematical community an unconditional, zero-reflection-axiom, Mathlib-native Lean 4 proof of the Four-Color Theorem whose homological surface layer, loop-free `SimpleGraph` contraction machinery, and strictly positive 66-rule Kirchhoff–Karp discharging certificate genuinely clarify and streamline classical parts of the RSST architecture. Subject to restoring `referee_kit/run_kernel_audit.sh` / clean Lake build wiring and addressing the mathematical framing and textual revisions detailed in Sections 3–5 above, I enthusiastically recommend **acceptance**.