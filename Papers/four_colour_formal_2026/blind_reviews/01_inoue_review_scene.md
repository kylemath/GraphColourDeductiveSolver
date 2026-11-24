# Late Night in Hongo: Reviewing *A Formal Proof of the Four-Colour Theorem on Simple Graphs*

**Reviewer Persona:** Yuta Inoue (University of Tokyo / National Institute of Informatics)  
**Date & Setting:** Late November 2026, 23:42–03:18 JST — Room 7xx, Engineering Building No. 2, Hongo Campus, University of Tokyo  
**Packet Audited:** `four_colour_formal_2026.pdf` (40 pp.), Lean 4 repository snapshot (`SimpleGraph/`, `FourColor/`, `referee_kit/`), and standalone Python verifiers (`verify_standalone.py`, `generate_from_first_principles.py`, `build_paper_assets.py`)

---

## Act I: First Contact and the Table 1 Double-Take (23:42 JST)

*Rain taps sideways against the narrow seventh-floor window overlooking Sanshiro Pond. Down on the wet asphalt toward Kasuga-dori, the last yellow ginkgo leaves are plastered flat under the streetlamps. Inside, the fluorescent ceiling strip is off; only an asymmetric desk bar illuminates a cluttered wooden desk: a Mashiko-ware mug of sencha gone lukewarm, a B5 Kokuyo Campus dot-grid pad bristling with sticky flags, a Pentel GraphGear 1000 0.5mm pencil, and a laptop driving a 27-inch external monitor.*

*YUTA INOUE (late twenties, sleeves of a dark knit cardigan pushed past his elbows, hair slightly flattened from headphones) drags `four_colour_formal_2026.pdf` onto the left half of the monitor and opens a fresh scratch buffer, `referee_report.md`, on the right.*

*He reads the title twice, thumb clicking the knock of his mechanical pencil without realizing it.*

> **Title (p. 1):** *A Formal Proof of the Four-Colour Theorem on Simple Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging*

> *Yuta, inside:* "On Simple Graphs." Hold on. Did someone actually formalize Kuratowski's theorem or Whitney's 2-isomorphism / Mac Lane's planarity criterion in Lean 4 on top of Mathlib's `SimpleGraph`, and glue a whole 4CT proof onto it? Or does "on Simple Graphs" just mean "combinatorial maps whose underlying vertex-adjacency relation has no loops or parallel edges"? Those are two *very* different theorems. And what on earth is a "Single-Triangle Chromatic Tangle"? Every planar triangulation is made of triangles. If you tell a graph theorist your configurator starts from a single $K_3$, their first question is whether you've rediscovered treewidth-3 dynamic programming and given it a categorical name.

*He scrolls down through the Abstract (p. 1) and Section 1.1–1.2 (pp. 1–3), eyes narrowing with professional focus as the architectural numbers appear: 215 modules, 95,085 LOC, 633 RSST configurations, 35 discharging rule schemas (66 oriented rules), zero `native_decide`, zero custom axioms.*

*He turns to **page 4**—and stops dead at **Table 1** ("Comparison of major Four-Colour proofs, algorithms, and machine-checked formalizations").*

*His eyes drop to the penultimate row before "This work":*

> `Inoue et al. (2026) [25, 26] | O(1) set | — | Parallel Kempe DS | Amortized O(n) driver | Pen-and-paper O(n)`

*Yuta freezes mid-reach for his tea mug. Slowly, he pulls his hand back, leans six inches closer to the glass, and stares at the words **`Pen-and-paper O(n)`**.*

*A short, incredulous laugh escapes his nose. He sets the pencil down flat on the pad and rubs the bridge of his nose under his glasses.*

> *Yuta, inside:* *Pen-and-paper?!* Are you kidding me?! Did the author even open `2603.24880` beyond the abstract?! Ken-ichi's machines ran for months! We have **8,202** reducible configurations! Eight thousand two hundred and two! The whole pain of getting $\Omega(n)$ reducible configurations simultaneously—and killing off flat degree-6 sheets where Euler curvature is identically zero—was that our unavoidable set blew up to thirteen times the size of RSST's 633! Even Appel–Haken only had 1,936 and Steinberger had 2,822!
>
> Yes, the *algorithmic* layers—the parallel Kempe-chain data structure in FOCS [25] and the recursive Frederickson $r$-division / $O(n/\log n)$ portal Kempe simulation in the October linear-time paper [26]—are pen-and-paper proofs. Because they treat the computer-verified 8,202-configuration unavoidable set as an oracle at the base! Putting `Pen-and-paper O(n)` in the **Verification** column right underneath RSST's `Unverified C code` makes it look like we proved the Four-Colour Theorem by hand! If Bojan or Mikkel sees that table in print, they'll have an aneurysm. And what are `Parallel Kempe DS` and `Amortized O(n) driver` doing in columns titled *Interior Reducibility* and *High-Degree Tail*? Those are external coloring-maintenance data structures, not how we prove configurations reducible or bound high-degree hubs!

*He exhales slowly through his teeth, picks up the pencil again, and taps the edge of the notebook.*

> *Yuta, inside:* Calm down. Don't review angry. Everybody botches related-work tables when they write up at 3 a.m. Let's see if the sloppiness is only in the citations—or if it's in the math too.

*Right below Table 1 on page 4 (Section 1.3), he spots another concrete claim:*

> *"The entire classical planar-map and Kempe-reducibility infrastructure... meets the novel homological, tangle, and Kirchhoff–Karp proof across a strict one-module vertex cut (`FourColor/ClassicalPlanarInterface.lean`, 24 lines, 0 `native_decide`, 14 exported declarations)."*

*In his right-hand terminal, Yuta opens `lean/FourColor/ClassicalPlanarInterface.lean` and checks the line numbers.*

```
1: import EulerSharp
...
9: ... (`61` modules, `18,035` LOC) ...
...
73: def cEntryM_good := @SimpleGraph.SphericalMap.TangleEngine.cEntryM_good
```

*He squints at line 73, then glances at **Table 2** on page 5, which says `18,129` LOC for the 61 classical modules and advertises a `"~516-LOC novel conceptual core"` inside `"Top-Level Proof Specs & Algebra (9 modules, 7,446 LOC)"`. Quickly he checks line counts on the five "novel conceptual core" files named in Section 1.2 (p. 2):*
- `SphericalMap.lean`: 233 lines (and actually counted inside the 31 Layer-1/2 classical modules!)
- `SingleRuleK3.lean`: 1,291 lines
- `SphericalKirchhoffKarp.lean`: 137 lines
- `UnconditionalDischarging633.lean`: 28 lines
- `UnconditionalFourColor.lean`: 85 lines

> *Yuta, inside:* `ClassicalPlanarInterface.lean` is 73 lines (64 non-blank), not 24, and its own header comment still says `18,035` LOC from an older build. And how do five files with `233 + 1291 + 137 + 28 + 85 = 1,774` lines become a "~516-LOC novel conceptual core"? Only if you mentally count 40 lines of `SingleRuleK3.lean` and ignore the other 1,250 lines in the same file. That's salesman accounting.
>
> Alright. Enough throat-clearing. Kick off the standalone Python audit in the background and open `SphericalMap.lean`. Show me what you actually proved.

*He launches `verify_standalone.py` in a split tmux pane. Text begins scrolling (`[1/4] Tracing transitive import cone & running hardened zero-trust static scan...`). While Python chews through the 633 configurations, Yuta opens `SimpleGraph/PlaneMap/SphericalMap.lean`, `RotationSystem.lean`, `EulerSharp.lean`, `MinimalFrame.lean`, and `FourColor/UnconditionalFourColor.lean`.*

---

## Act II: The $\mathbb{F}_2$ Homological Spine & Specification Audit (00:18 JST)

*For twenty minutes the office is completely silent except for the soft clack of `j` and `k` keys. Yuta reads `SphericalMap.lean` from line 1 to line 233, then `EulerSharp.lean` (lines 1–132), then `MinimalFrame.lean` (lines 1–164).*

*Gradually, the tension in his shoulders changes. He stops tapping his pencil. He leans forward, chin resting on his left knuckles.*

```lean
def Fills (R : RotationSystem G) : Prop :=
  ∀ φ : G.edgeSet → ZMod 2, R.IsEven φ →
    ∃ c : R.Face → ZMod 2, ∀ d : G.Dart, φ (edgeOfDart d) = c (R.faceOf d) + c (R.faceOf d.symm)
```

*On his Kokuyo pad, he sketches a hub $x$ with four cyclically ordered neighbors $v_0, v_1, v_2, v_3$, draws a $\{1,3\}$-Kempe walk $P$ from $v_0$ to $v_2$, closes it through $x$ into a cycle $C$, shades the faces where $c(f) = 1$, and traces a $\{2,4\}$-walk $Q$ from $v_1$ to $v_3$ crossing $\partial c$.*

> *Yuta, inside:* Wait a second. That's... actually really clean.
>
> Everyone who has ever thought about formalizing planar graph coloring dreads the foundation layer. Either you go topological—Jordan Curve Theorem in $\mathbb{R}^2$, piecewise-linear embeddings, nightmare—or you go Gonthier's route with hypermaps $(D, e, n, f)$ where $e \circ n \circ f = \mathrm{id}$ and your main theorem isn't even stated on graphs until you build anequivalence layer.
>
> Defining a spherical rotation system directly on `G : SimpleGraph V` by cellular $H_1(\Sigma; \mathbb{F}_2) = 0$—every even $\mathbb{F}_2$ 1-chain is a $\mathbb{F}_2$ facial coboundary—sidesteps *both* traps! Look at `EulerSharp.lean`: `E + 2 ≤ V + F` proved in 132 lines just from `Submodule.finrank` rank-nullity on $\partial_1$ and $\partial_2$ over `ZMod 2`, without even assuming connectedness! And edge deletion (`SphericalDelete`) is fifteen lines because merging two faces across a deleted edge just restricts the dual space!

*He flips to `MinimalFrame.lean` and `ClaimGlue.lean`, checking how the author avoids `MinimalCounterexample` and handles the classic $r=5$ trap where replacing a 5-ring interior by a degree-5 wheel hub `starMap` increases the ambient `Fin m` index type to `Fin (m + 1)`.*

> *Yuta, inside:* Look at `ClaimGlue.lean` line 40: the strong induction hypothesis quantifies over *all* ambient `m' : ℕ` and *all* `M' : SphericalMap m'` with strictly smaller active vertex support `Nat.card M'.graph.support < Nat.card M.graph.support`! Because an $r=5$ reducible configuration has $m_{\mathrm{int}} \ge 2$ interior vertices (internally 6-connected means no single interior vertex inside a 5-ring—wait, a single vertex inside a 5-ring *is* just a degree-5 vertex, not a configuration with $\ge 2$ vertices on both sides!), replacing $\ge 2$ interior vertices by 1 hub vertex strictly decreases `support` cardinality even though the ambient `Fin` index bumps from `m` to `m + 1`! No vertex re-indexing bijection needed, no De Bruijn–Erdős compactness, completely constructive forward descent if you unroll it. That is genuinely slick formal proof engineering.

*Then he opens `UnconditionalFourColor.lean` alongside `referee_kit/SkepticalAudit.lean` and `FourColor/BookShowcase.lean` to check for vacuity or specification sleight-of-hand.*

```lean
theorem colorable_of_spherical_rotation
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : RotationSystem G) (hFills : R.Fills) :
    G.Colorable 4
```

*He checks `SkepticalAudit.lean`: positive non-vacuity on the 12-vertex, 5-regular icosahedron (`icosahedron : SphericalMap 12`, minimum degree 5 so 5-degeneracy cannot cheat it), negative non-vacuity proving $K_{3,3}$ admits no `SphericalMap` (`no_sphericalMap_K33` via bipartite Euler $E \le 2V - 4$, without circularly invoking 4CT!), and negative non-vacuity proving the genus-1 rotation of $K_5$ violates `Fills` (`k5TorusRotation_not_fills`).*

*He nods approvingly, then types a careful, pointed note into `referee_report.md`.*

> *Yuta, inside:* The theorem is completely non-vacuous and mathematically sound. *However*, let's be honest about the title. If a graph theorist reads *"A Formal Proof of the Four-Colour Theorem on Simple Graphs"*, they expect the hypothesis to be `IsPlanar G` (say, no $K_5$ or $K_{3,3}$ minor, or existence of a topological/PL embedding, or Mac Lane's 2-basis criterion). Here the user must supply a concrete `RotationSystem G` *and* a proof of `R.Fills`. Section 7.4 (p. 31) admits this candidly—calling Whitney/Kuratowski/Mac Lane "orthogonal to 4-colouring"—which is fair! Even Gonthier proved 4CT on combinatorially planar hypermaps. Also, on page 31 line 10, the parenthetical says "(with disconnected graphs liftable to connected spherical maps before colouring removal)"—watch out: a disconnected `SphericalMap` only satisfies `R.Fills` if different components don't share face orbits unless properly linked, or each component already has genus-0 `Fills`. The title and abstract should say **"on Embedded Simple Graphs"** or **"on Spherical Simple Graphs"** so nobody thinks Kuratowski's theorem is inside this cone.

---

## Act III: C-Reducibility, `seedK3`, and the Table 3 / `spokeGadget` Forensics (01:05 JST)

*In the tmux pane at the bottom of the screen, `verify_standalone.py` finishes Steps `[1/4]` and `[2/4]`:*

```
[1/4] PASS: 215 active cone modules (95,085 LOC) ... 0 native_decide, 0 forbidden axioms/sorries ...
[2/4] PASS: All 79/79 prime tangles (17,620 canonical entries, 54 spoke gadgets, 0 forgotten-vertex reuses, 79/79 exact edge bijections) synthesized from `seedK3`!
```

*Yuta's eyes flick to **`54 spoke gadgets`**, then back to **Section 4.1 (page 16)** of the PDF, which he just read two minutes ago:*

> **PDF Section 4.1 (p. 16):** *"Empirically across the 79 prime tangles in `K3SynthExec.lean`, `spokeGadget` ($z \ge 1000$) is invoked **52 times across 35 programs**: 17 times for single-triangle/terminal boundary attachment in right caps and 35 times across narrow bimodule chords..."*

*Yuta blinks. Wait. Python just counted **54** spoke gadgets, not **52**.*

*He opens a quick python one-liner in a scratch shell to inspect `K3SynthExec.lean` (`k3prog_L_*`, `k3prog_M_*`, `k3prog_R_*`) and `FastTangleData633.lean`.*

*Two seconds later, the terminal prints:*
- `Spoke gadgets (forgetVertex >= 1000) by kind [progs, gadgets]: {'L': [0, 0], 'M': [35, 37], 'R': [17, 17]}`
- `Total progs: 52, Total gadgets: 54`

*Yuta stares at the numbers, then bursts out laughing—quietly this time—shaking his head.*

> *Yuta, inside:* Look at those numbers: `35` bimodule programs + `17` right-cap programs = **52 programs**! And inside those 35 bimodule programs, two of them (`k3prog_M_18` and `k3prog_M_19`) invoke a helper gadget *twice* (`1100` and `1200`), giving `37 + 17 =` **54 invocations**! Whoever wrote Section 4.1 read `(35, 17)` for the *program counts*, added them to get `52`, called `52` the *invocation count*, and called `35` the *total program count*!

*Now curious what else in Section 4 was typed by hand instead of pulled from `audit_macros.tex`, Yuta runs a ten-line check on `FastTangleData633.lean` (`capL_*`, `bimod_*`, `capR_*`) and compares it against **Section 4.2 & Table 3 (page 17)**.*

*The terminal prints:*
- `capL: 6 tables (capL_00..capL_05), sum entries = 1,206`
- `bimod: 42 tables (bimod_00..bimod_41), sum entries = 7,990` (`M_00..M_36`: 6,956; `M_37, M_38`: `7 + 3 = 10`; `M_39, M_40, M_41`: `277 + 728 + 19 = 1,024`)
- `capR: 31 tables (capR_00..capR_30), sum entries = 8,424`
- `Total: 6 + 42 + 31 = 79 tables, 1,206 + 7,990 + 8,424 = 17,620 entries.`

*Yuta freezes. Slowly, he scrolls the PDF back from **Table 3 (page 17)** to **Figure 2, Panel A (page 15)**.*

*In **Figure 2A (p. 15)**—generated automatically by `build_paper_assets.py`—the legend in the plot literally reads:*
`Cap_L (6)`, `Bimod (42)`, `Cap_R (31)`!

*Two pages later, in **Section 4.2 prose and Table 3 (p. 17)**, the LaTeX text reads:*
- `Left caps (L_0..L_7)`: `8` tables, `231` canonical entries
- `Prime bimodules (M_0..M_36)`: `37` tables, `8,885` canonical entries
- `Bowtie bimodules (M_37, M_38)`: `2` tables, `10` canonical entries (`Ear-witness bowtie contraction`)
- `Fused macro bimodules (M_39, M_40)`: `2` tables, `114` canonical entries
- `Right caps (R_0..R_29)`: `30` tables, `8,380` canonical entries
- `Total Prime Alphabet`: `79` tables, `17,620` canonical entries!

*And when he checks `bword_7, bword_18, bword_76, bword_390, bword_391, bword_392` in `FastTangleData633.lean`:*

```lean
def bword_7 : BowtieWordSpec := { rIdx1 := 0, tau1 := false, rIdx2 := 3, tau2 := false, ... }
```

*Yuta drops his pencil onto the pad with a sharp click.*

> *Yuta, inside:* Oh, man. What happened here?!
>
> Look at Table 3: only the bottom totals (`79` and `17,620`) and the `M_37, M_38` row (`2` and `10`) match the repository! Every other row in Table 3—and the prose in Section 4.2—is completely out of sync with `FastTangleData633.lean`, `K3SynthDict79.lean` (whose own docstring on line 9 says `6 L + 42 M + 31 R`!), *and* Figure 2A two pages earlier! Even better: `M_37` and `M_38` aren't "Bowtie bimodules" at all—all six bowtie configurations (`BowtieWordSpec`, Section 4.3, p. 19) glue **two right caps** (`R_0, R_3, R_9, R_17, R_24`) across a shared pinch vertex, whereas `bimod_37` and `bimod_38` are ordinary linear bimodules used 5 and 2 times in `GluingWordSpec`! And there are *three* macro bimodules (`M_39, M_40, M_41` with 1,024 entries), not two with 114! Somebody hardcoded Table 3 in LaTeX from a half-remembered or hallucinated decomposition that happened to sum to 79 and 17,620, instead of wiring it to `build_paper_assets.py`!
>
> Good thing I actually opened `FastTangleData633.lean`. This is *exactly* why you never review a formalization paper from the PDF alone.

*Having caught the discrepancy, he spends the next forty minutes reading `CContract.lean`, `CGlue.lean`, `CGlueMerge.lean`, `SingleRuleK3.lean`, `TangleCore.lean`, `PureTangleKempe.lean`, and `PureTangleSoundness.lean` to see how the actual Lean machinery underneath holds up.*

*Here, again, the code turns out to be **much** better than the prose discrepancies made him fear:*

1. **In `CContract.lean` (`Sweep2`, lines 600–822):** Multi-edge C-contraction (`2` to `4` edges) on simple spherical maps does *not* assume intermediate contracted maps stay triangulated. Before calling `splitMap` + `eraseEdge` to contract $(a, b)$ when identifying $(a, w_i)$, `Sweep2` checks `by_cases hadj : M.Adj a (w i)`—only erasing $(b, w_i)$ if $(a, w_i)$ is already present, and otherwise re-routing $(b, w_i)$ cleanly to $(a, w_i)$ without creating parallel edges or self-loops. And splitting the 384 C-reducers into **333 `CF` (`foldSafeX` in `CGlue.lean`)**—where existing interior faces already exclude every dangerous collapsed chord—and **51 `CM` (`admissibleXM` in `CGlueMerge.lean`)**—which build an explicit reduced quotient ring via `RingCoh`, `RingD1`, and `NoClassChord`—is crystal clear.
2. **In `PureTangleKempe.lean` and `PureTangleSoundness.lean`:** Representing $\mathrm{Good}_T$ subsets as arbitrary-precision GMP `Nat` bitmasks so Lean's C++ kernel runs `Nat.land` / `Nat.lor` in `decide +kernel`, paired with `bij_fin4_xor` (`PureTangleSoundness.lean`, lines 185–200)—proving that *every* bijection $\pi : \mathrm{Fin}\,4 \to \mathrm{Fin}\,4$ is automatically $\mathbb{F}_2^2$-affine with respect to bitwise XOR `^^^`, so canonicalization and color-pair Kempe transitions commute cleanly with $S_4$!—makes Yuta smile in genuine appreciation.
3. **On the "Single-Triangle `seedK3`" framing (`SingleRuleK3.lean` vs `TangleCore.lean`):** Reading `TangleCore.lean` and `PureTangleKempe.lean` confirms his initial graph-theoretic hunch. First, `K3Prog` (`seedK3`, `glueK3`, `forgetVertex`) is mathematically bounded-width dynamic programming (variable elimination over $K_3$ cliques along a linear tree/path decomposition)—a very clean algebraic presentation for formalizing prime-tangle synthesis (`K3SynthPure79.lean` + `K3SynthDict79.lean`), though calling `seedK3` "a single root generator from which all configuration interiors arise" leans a bit heavily into grandiosity. Second—and much more importantly—for all **384 C-reducible configurations** (`CF` + `CM`, over 60% of the 633 catalogue!) and the **6 wheel configurations**, any prime-tangle boundary slot touched by contraction identifications `(eqR, eqI)` ("marked slots") **cannot** use the pre-synthesized canonical table lookup or functorial `K3Prog.mapVerts`; it falls back to explicit interior backtracking (`capHasExt`, `bimodHasExt`, `evalWheel`)! The paper acknowledges this only in a passing parenthetical on page 16 (lines 3–5), whereas the Abstract and Section 1.2 imply that all 633 configuration interiors are evaluated purely from the `seedK3`-synthesized prime tables without interior backtracking.

---

## Act IV: Kirchhoff–Karp $\Phi \equiv 0$, Mutex Cliques, and the 2-Ball Chord Subtlety (02:05 JST)

*At 02:05 AM, Yuta walks down the silent, dim corridor to the vending machine by the stairwell, buys a cold can of Boss Rainbow Mountain / Black coffee, cracks the tab back at his desk, and opens the discharging and immersion directories: `SphericalKirchhoffKarp.lean`, `KarpPure66.lean`, `DischargingData633.lean`, `DampedB2Core.lean`, `Window2BallRigidity.lean`, `Window2BallChords.lean`, `EmbWitnessB2Geometry.lean`, `EmbWitnessToRotOcc.lean`, and `referee_kit/TriTrieBench.lean`.*

*Meanwhile, `verify_standalone.py` finishes Steps `[3/4]` and `[4/4]` with exit code `0`:*
```
[3/4] PASS: All 633/633 configurations (249 D + 333 CF + 51 CM; 621 linear + 6 bowtie + 6 wheel; Gauss-Bonnet turn bands [6, 249, 223, 81, 59, 14, 1]) verified in 128.01s!
[4/4] PASS: 35 schemas -> 66 mirror-paired positive rules (`rules66`, `scaleM10 = 10`), exact 3,125 5-gram max-SAT <= cp3Gram <= 6 (d>=15 -> <= 0), 39,235 link words (27,471 zero-witness = 23,855 depth-0 UB<=0 + 3,616 rule-only DFS; 11,764 2-ball B&B).
```

*Yuta reads `SphericalKirchhoffKarp.lean` (137 lines) and `KarpPure66.lean` (102 lines). He copies the 5-line piecewise definition of `cpVal` onto his dot-grid pad:*

$$\mathrm{cpVal}(b, c, d) = \begin{cases} 5 - \mathbf{1}_{b \ge 2} - \mathbf{1}_{d \ge 2} & c = 0, \\ 5 & c = 1, \\ 6 & c = 2, \\ 4 & c = 3, \\ 0 & c \ge 4. \end{cases}$$

*He checks the theorem `all3125_exact_le_cp3Gram` (`decide +kernel` over all $5^5 = 3,125$ local 5-grams) and the 3-line `omega` proof of `karp_tail_eliminates_deg_ge_15`:*

$$10(6 - d) + \sum_{i=0}^{d-1} \mathrm{cpVal}(\dots) \le 10(6 - d) + 6d = 60 - 4d \le 0 \quad \forall\, d \ge 15.$$

*Yuta whistles softly under his breath.*

> *Yuta, inside:* Okay, *that* is genuinely beautiful.
>
> Anyone who has suffered through Section 7 of RSST—or read Gonthier's Coq formalization of the $d \ge 12$ hub-cap bound—knows how ugly the infinite-degree tail usually is: you partition the ring into intervals between degree-5/6 senders, track leftover fractional capacities across caps, and wrestle with boundary wrap-around cases.
>
> By optimizing a 35-schema rule set (`w ∈ {1, 2}`, strictly positive transfers, sender cutoff $n_U \le 8$) where the Karp cycle-mean gauge potential $\Phi$ vanishes identically ($\Phi \equiv 0$) at ceiling $\lambda^* = 6$, the entire $d \ge 15$ infinite family collapses to a *pointwise* sector bound `cpVal ≤ 6` verified over $5^5 = 3,125$ tuples and `60 - 4*d ≤ 0` by `omega`! Paying three extra finite degrees ($d = 12, 13, 14$, only $6,089$ cyclic words total!) to eliminate the entire hub-cap apparatus from the formal proof is an outstanding trade.
>
> (Note to self: tell the author to update line 13 of `SphericalKirchhoffKarp.lean`—its docstring still says `karp_tail_eliminates_deg_ge_16` from an older rule set!)

*Next he reads `DampedB2Core.lean` and `referee_kit/TriTrieBench.lean`. He grins when he sees `buildMutexCliques` (lines 721–780 of `DampedB2Core.lean`):*

> *Yuta, inside:* Ha! Look at `DampedB2Core.lean`: if you narrow the positive incoming rules to a fixed 1-ring degree word *before* grouping them into mutually exclusive cliques, two rules that required incompatible 2-ring hat/fan degrees lose their conflicting literals and look simultaneously satisfiable—creating phantom $+67$ charge sums on a single sector! Computing the greedy pairwise-mutex clique partition *before* degree narrowing preserves all spoke-degree and hat/fan disjointness for free. And benchmarking Lean 4's C++ kernel WHNF reducer in `TriTrieBench.lean` to show why binary dispatch tries are $4.46\times$ *slower* than flat structural recursion (`match` case-splits forcing stuck projections on symbolic variables) is A+ engineering.

*Now he turns to **Section 6 (pp. 27–30)**—the geometric immersion bridge (`Window2BallRigidity.lean`, `Window2BallChords.lean`, `EmbWitnessB2Geometry.lean`, `EmbWitnessToRotOcc.lean`), where combinatorial 2-ball certificates must be lifted to injective `HasRotOcc` embeddings in an `Internally6` spherical triangulation $T'$.*

*First he checks `outerApex_pinch` and `walkRightPure` in `EmbWitnessToRotOcc.lean`. On his pad, he draws a central hub $v_0$, three consecutive degree-5 neighbors $w_i, w_{i+1}, w_{i+2}$ on the 1-ring, and their shared 2-ring hat apices $s_{i-1}, s_i, s_{i+1}, s_{i+2}$. Counting darts around $w_{i+1}$: dart 0 goes to $v_0$, dart 1 to $w_i$, dart 2 to $s_i$, dart 3 to $s_{i+1}$, dart 4 to $w_{i+2}$—wait: that's all **five** darts of $w_{i+1}$! None of $w_{i+1}$'s darts even leave $B_2(v_0)$! And around $s_i$, if $s_i$ also has degree 5, four of its five darts (`w_i, w_{i+1}, s_{i-1}, s_{i+1}`) sit inside $B_2(v_0)$, leaving only **one** outer dart to $B_3(v_0)$—forcing the outer boundary triangles on the left and right of $s_i$ to pinch onto the exact same $B_3(v_0)$ vertex!*

> *Yuta, inside:* Every informal discharging paper waves its hands at outer ring boundary identifications around degree-5 vertices—"by 6-connectivity of the minimal counterexample, no vertices collide." Seeing `walkRightPure` and `outerApex_pinch` actually track contiguous runs of degree-5 shared apices and prove `host_inj` across $B_2(v_0) \cup B_3(v_0)$ in `EmbWitnessToRotOcc.lean` is deeply satisfying.

*Then Yuta reads **Section 6.1 on page 28** of the PDF—and his pencil stops dead in the middle of the sketch.*

*He reads lines 14–19 of page 28 very carefully:*

> **PDF Section 6.1 (p. 28):** *"3. Two-ring chord characterization (`fan_chord_characterization`): Two 2-ring fan vertices $x = \operatorname{rotW}(i, k)$ and $y = \operatorname{rotW}(j, \ell)$ are adjacent in $T'$ **if and only if** they are consecutive fan vertices in the same sector ($i = j$ and $|k - \ell| = 1$) or share a hat apex across adjacent sectors. **Any non-consecutive chord between two-ring vertices would combine with two spokes to $w_i, w_j$ and two spokes to $v_0$ to form a separating cycle of length $\le 5$ with at least two vertices on both sides ($v_0$'s remaining wheel on one side and $w_i$'s remaining fan on the other), contradicting `Internally6 T'`.**"*

*Yuta stares at his own pencil drawing of $\deg(w_{i+1}) = 5$ on the Kokuyo pad!*

*He circles the 5-cycle $(v_0 - w_i - s_i - s_{i+1} - w_{i+2} - v_0)$ in heavy graphite.*

> *Yuta, inside:* WAIT A MINUTE!
>
> Look at my drawing! Take $j = (i + 2) \bmod d$, take $x = s_i = \operatorname{rotW}(i, \deg(w_i)-2) = \operatorname{rotW}(i+1, 2)$, and take $y = s_{i+1} = \operatorname{rotW}(i+2, 2) = \operatorname{rotW}(i+1, 3)$, when the middle spoke $w_{i+1}$ has **degree 5**!
>
> In *every* triangulation where $\deg(w_{i+1}) = 5$, $(s_i, s_{i+1})$ **IS AN EDGE** of $T'$! And what does the 5-cycle $(v_0, w_i, s_i, s_{i+1}, w_{i+2})$ enclose on one side?! **ONLY the single degree-5 vertex $w_{i+1}$!**
>
> `Internally6 T'` (`BothSides2`) ONLY forbids separating $\le 5$-cycles that have **at least two** vertices on *both* sides! A 5-cycle with *one* vertex ($w_{i+1}$) on one side does **NOT** contradict `Internally6 T'`! If the prose argument on page 28 were true, $(s_i, s_{i+1})$ could never be an edge across sectors $i$ and $i+2$, which is false whenever $\deg(w_{i+1}) = 5$!
>
> Wait—how did Lean prove `fan_chord_characterization` if that prose argument is false?!

*Immediately he opens `lean/FourColor/Immersion/Window2BallChords.lean` and jumps to lines 160–180 (`side_partner_or_deg5_bridge` and `fan_chord_characterization`).*

```lean
/-- Core geometric dichotomy across a 5-cycle `(v0, w_0, x, y, w_j)` (`j ≠ 0`):
If `x` and `y` are adjacent 2-ring fan vertices...
either `(x, y)` collapses onto a shared side-apex... OR `j = 2` (or `j = d - 2`),
the intermediate 1-ring vertex has degree `5`, and `x, y` are its two consecutive 2-ring
neighbors (`k = 2, 3`)! -/
```

*Yuta slaps his palm lightly on the desk, grinning ear to ear.*

> *Yuta, inside:* Ha!! **Lean caught it when the author wrote the proof, and the author forgot to fix the English story in Section 6.1!**
>
> Look at `side_partner_or_deg5_bridge` in `Window2BallChords.lean`: when $j = i + 2$ and $\deg(w_{i+1}) = 5$, the 5-cycle does *not* contradict `Internally6 T'`—because one side has size 1 (`{w_{i+1}}`)! Instead, `Window2BallChords.lean` proves that in that case $x = s_i = \operatorname{rotW}(i+1, 2)$ and $y = s_{i+1} = \operatorname{rotW}(i+1, 3)$, so $(x, y)$ **is** a consecutive fan step inside the intermediate sector $c = i + 1$! Also, `fan_chord_characterization` in Lean is a one-way implication (`→`), not an `↔` ("if and only if"), with `fan_step_adj` providing the reverse direction separately. That is a textbook example of why formal proof assistants keep us honest even when our English proof sketches lie.

---

## Act V: Section 8 Numerology and Finalizing the Report (02:48–03:18 JST)

*Yuta takes a long sip of cold black coffee and reads through **Section 7 (pp. 30–32)** and **Section 8 (pp. 32–36)**, plus the standalone companion modules `SimpleEquivalences.lean` and `BookShowcase.lean`.*

*When he reads `SimpleEquivalences.lean` (`colorable_four_iff_two_faceEven_or_cover`—proving via `SphericalMap.fills` that a spherical map is vertex 4-colorable iff its edge set is covered by two $\mathbb{F}_2$ face-even edge vectors—and `BookShowcase.lean`'s self-contained 5CT proof and $K_5/K_6$ non-planarity corollaries), he nods warmly. That part of Section 8.1 is crisp, algebraic, and formalized.*

*Then he hits the middle of page 33 in Section 8.1:*

> **PDF Section 8.1 (p. 33):** *"Together with the arithmetic curvature identity $\operatorname{lcm}(6, 10) = 30$ matching the 30 edges of the 5-regular icosahedron $X(5)$ (`Icosahedron.lean`: $V=12, E=30, F=20$, Euler deficit $6V - 2E = 12$) from our $M = 10$ Kirchhoff–Karp scaling and $6 - d$ Euler curvature..."*

*And Sections 8.2–8.4: Belyi maps and Grothendieck's *dessins d'enfants*, Thurston's 9-dimensional complex hyperbolic ball quotient $\mathbb{B}^9 / \operatorname{PU}(1, 9; \mathbb{Z}[\zeta_6])$, Hadwiger–Nelson unit-distance graphs, and Beraha constants $B_n = 2 + 2\cos(2\pi/n)$.*

*Yuta winces slightly, leaning back in his chair as a distant Yamanote or Marunouchi maintenance truck rumbles faintly past Hongo-sanchome.*

> *Yuta, inside:* Come on. $M = 10$ is literally just clearing one decimal place because RSST's rule weights are $0.1$ and $0.2$! If you scaled the weights by $M = 20$ or $M = 5$, $\operatorname{lcm}(6, M)$ wouldn't be 30, and the icosahedron would still have 30 edges! Dressing up an arbitrary integer clearing-denominator $M = 10$ as an "arithmetic curvature identity $\operatorname{lcm}(6,10) = 30$ matching the modular curve $X(5)$" is pure numerology. And four pages connecting 4CT to *dessins d'enfants*, $\operatorname{PU}(1,9;\mathbb{Z}[\zeta_6])$, Hadwiger–Nelson, and Beraha constants reads like late-night Wikipedia free-association tacked onto the end of a genuinely serious formalization paper. In a top venue—*JACM*, *Forum of Mathematics, Pi/Sigma*, *CPP*, *ITP*—referees will tear Section 8 apart if it isn't trimmed back to what is actually proved in `SimpleEquivalences.lean`.

*He checks the clock in the corner of his screen: **03:02 JST**. He stretches his arms overhead until his shoulders pop, pulls `referee_report.md` to the center of the screen, and spends sixteen focused minutes polishing every paragraph—making sure every genuine achievement of the Lean 4 architecture gets full, ungrudging credit, and every factual error, stale table, overclaim, and prose-vs-code mismatch is pinned down to exact page, table, file, and line numbers.*

*At **03:18 JST**, he reads the finished report from top to bottom, saves the file, and closes the PDF.*

---

# Referee Report

**Manuscript:** *A Formal Proof of the Four-Colour Theorem on Simple Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging*  
**Materials Inspected:** Manuscript PDF (40 pp.), complete Lean 4 proof repository (`SimpleGraph/`, `FourColor/`, `referee_kit/`), and standalone Python verification/asset scripts (`verify_standalone.py`, `generate_from_first_principles.py`, `build_paper_assets.py`).

---

## 1. Summary and Overall Assessment

This manuscript and its accompanying Lean 4 codebase present a machine-checked formalization of the Four-Colour Theorem for finite spherical combinatorial maps whose underlying graphs are Mathlib `SimpleGraph`s (`UnconditionalFourColor.colorable_of_spherical_rotation` and `planeMap_four_color`). Starting from Robertson–Sanders–Seymour–Thomas (RSST) reducibility on a 633-configuration catalogue and a redesigned 35-schema (66-rule) discharging system, the active proof cone spans 215 Lean 4 modules (95,085 LOC) resting strictly on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `native_decide`, **zero** custom axioms, and **zero** `sorry`. I independently executed the standalone Python audit (`verify_standalone.py`) against the Lean source tree, confirming the 215-module import cone, the 1-module vertex cut at `ClassicalPlanarInterface.lean`, the `seedK3` synthesis of all 79 prime tangles, the D/CF/CM reducibility and Kempe closure of all 633 configurations, and the discharging bounds across all 39,235 link words ($5 \le d \le 14$) plus the $d \ge 15$ tail.

Beneath several layers of over-exuberant framing and some troubling manuscript-vs-code discrepancies that must be fixed, **there is a genuinely impressive, original, and substantial piece of formal mathematics and proof engineering here.** Four technical contributions stand out:

1. **Cellular $\mathbb{F}_2$ Homological Planarity on `SimpleGraph` (`SphericalMap.lean`, `EulerSharp.lean`, `MinimalFrame.lean`):** Defining spherical rotation systems via $\ker \partial_1 \subseteq \operatorname{im} \partial_2$ over `ZMod 2` (`RotationSystem.Fills`) avoids permutation-hypermap indirection while yielding remarkably compact, conceptual proofs of edge-deletion closure, discrete Kempe-walk Jordan separation (`alternating_walks_intersect`), and sharp Euler inequality $E + 2 \le V + F$ via $\mathbb{F}_2$ rank-nullity (`EulerSharp.lean`, 132 LOC), together with a constructive-style forward strong induction on active vertex support (`MinimalFrame.lean`, `ClaimGlue.lean`) that cleanly handles the $r = 5$ `starMap` ambient-index shift without `MinimalCounterexample` or De Bruijn–Erdős compactness.
2. **Zero-Potential ($\Phi \equiv 0$) Kirchhoff–Karp Discharging Tail & Pre-Narrowing Mutex Cliques (`SphericalKirchhoffKarp.lean`, `KarpPure66.lean`, `DampedB2Core.lean`):** Replacing RSST's signed rules and $d \ge 12$ hub-cap redistribution machinery with 35 strictly positive schemas ($w \in \{1, 2\}$, $n_U \le 8$, scale $M = 10$) whose 5-gram incoming transfer admits a closed-form 3-gram ceiling $\mathrm{cpVal} \le 6$ with identically zero gauge potential ($\Phi \equiv 0$) collapses the entire $d \ge 15$ infinite family to $60 - 4d \le 0$ (`karp_tail_eliminates_deg_ge_15`). Equally noteworthy on the engineering side are the pre-narrowing pairwise mutex-clique upper bound (`buildMutexCliques`, preventing phantom overlapping rule sums) and the empirical Lean 4 kernel WHNF scaling study (`referee_kit/TriTrieBench.lean`).
3. **Triangulation-Free Multi-Edge Contraction & `CF`/`CM` Stratification (`CContract.lean`, `CGlue.lean`, `CGlueMerge.lean`, `PureTangleKempe.lean`, `PureTangleSoundness.lean`):** Formalizing 2-to-4-edge C-contractions on simple spherical maps without assuming intermediate maps remain triangulated (`Sweep2`), splitting the 384 C-reducers into 333 fold-safe (`CF`) and 51 quotient-ring (`CM`) configurations, and verifying pure-kernel GMP `Nat` bit-parallel Kempe closure via $\mathbb{F}_2^2$-affine XOR invariance of $S_4$ bijections (`bij_fin4_xor`) are all executed with high rigor.
4. **2-Ball Immersion Rigidity & Contiguous Degree-5 Pinch Geometry (`Window2BallRigidity.lean`, `Window2BallChords.lean`, `EmbWitnessB2Geometry.lean`, `EmbWitnessToRotOcc.lean`):** Proving full `B_2` code injectivity (`hostB2_inj`) and tracking contiguous runs of degree-5 shared hat apices where four of five darts lie inside $B_2(v_0)$ (`outerApex_pinch`, `walkRightPure`) resolves delicate geometric degeneracies that informal discharging proofs routinely gloss over.

At the same time, **the manuscript currently suffers from serious factual inaccuracies in its related-work comparison, multiple numerical contradictions between its hardcoded LaTeX prose/tables and its own Lean code (and even its own auto-generated figures!), a mathematically false prose explanation of a correct Lean theorem in Section 6.1, overclaims regarding the scope of `SimpleGraph` planarity and `seedK3` synthesis, and speculative numerology in Section 8.** None of these invalidate the Lean theorem—the code is consistently more accurate than the prose—but all of them must be corrected before publication.

**Recommendation:** **Major Revision** (specifically: manuscript revision, table regeneration directly from Lean artifacts, title/abstract scoping, and prose corrections; the core Lean 4 formalization itself requires only docstring cleanups).

---

## 2. Major Criticisms and Required Revisions

### 2.1 Serious Misrepresentation of Inoue et al. (2026) [25, 26] in Table 1 (p. 4)
In **Table 1** (p. 4), the single combined row `Inoue et al. (2026) [25, 26]` lists:
- $|\mathcal{C}|$: `O(1) set`
- $|\mathcal{R}|$: `—`
- *Interior Reducibility*: `Parallel Kempe DS`
- *High-Degree Tail*: `Amortized O(n) driver`
- *Verification*: **`Pen-and-paper O(n)`**

This row is factually wrong in almost every column and will seriously mislead readers:
1. **Not a "Pen-and-paper" proof of 4CT:** Inoue, Kawarabayashi, Miyashita, Mohar, Thomassen, and Thorup (`arXiv:2603.24880`, FOCS 2026 [25]) is **heavily computer-assisted** in its unavoidable set and reducibility verification. Specifically, to find $\Omega(n)$ reducible configurations simultaneously—which requires finding reducible configurations inside large *flat* degree-6 regions where Euler curvature vanishes—[25] constructs and computer-verifies an unavoidable set of **8,202 reducible configurations** (more than $12\times$ RSST's 633, and larger than both Appel–Haken's 1,936 and Steinberger's 2,822). The follow-up linear-time algorithm (`arXiv:2610.39753` [26]) achieves $O(n)$ runtime by combining recursive planar $r$-divisions with amortized $O(n/\log n)$ Kempe-chain simulation across portal boundaries, *still invoking the computer-verified 8,202-configuration unavoidable set*. Labeling its verification `Pen-and-paper O(n)` directly beneath RSST's `Unverified C code` conflates the pen-and-paper *algorithmic complexity analysis* with the computer-verified *combinatorial proof of 4CT*.
2. **Category errors across columns:** `Parallel Kempe DS` and `Amortized O(n) driver` are external dynamic coloring data structures for maintaining/recoloring $G \setminus K$ in subquadratic/linear time; they are **not** mechanisms for *Interior Reducibility* (which in [25, 26] uses standard D/C-reducibility checked by computer across 8,202 configurations) or for the *High-Degree Tail* in discharging. Moreover, [25] gives an $O(n \log n)$ algorithm and [26] gives an $O(n)$ algorithm; squashing them into one row with `O(1) set` ($8,202$ is a constant, just as $1,936$, $633$, and $2,822$ are constants, yet the other rows give exact integers!) obscures the exact trade-off your table is supposed to illustrate.
3. **Required fix:** Put `8,202` in $|\mathcal{C}|$, accurately state that [25, 26] rely on unformalized computer verification for unavoidability/reducibility paired with pen-and-paper $O(n \log n)$ [25] / $O(n)$ [26] recoloring algorithms, and fix the *Interior Reducibility* and *High-Degree Tail* entries.

---

### 2.2 Severe Discrepancies Between Table 3 / Section 4 Prose (pp. 16–17) and the Actual Lean Formalization (`FastTangleData633.lean`, `K3SynthExec.lean`, and Figure 2A)

There are two glaring factual mismatches in Section 4 where the manuscript text and Table 3 contradict `FastTangleData633.lean`, `K3SynthDict79.lean`, `K3SynthExec.lean`, and even **Figure 2, Panel A (p. 15)** of the manuscript itself:

1. **Table 3 and Section 4.2 (p. 17) give the wrong prime-tangle alphabet breakdown and misidentify `M_37, M_38`:**
   - **What Section 4.2 & Table 3 claim (p. 17):** `8` left caps $L_0..L_7$ (`231` entries), `37` prime bimodules $M_0..M_{36}$ (`8,885` entries), `2` "Bowtie bimodules ($M_{37}, M_{38}$)" (`10` entries, described as *"Ear-witness bowtie contraction"*), `2` "Fused macro bimodules ($M_{39}, M_{40}$)" (`114` entries), and `30` right caps $R_0..R_{29}$ (`8,380` entries).
   - **What is actually in `FastTangleData633.lean` (and documented in `K3SynthDict79.lean` line 9, `K3SynthPure79.lean` line 8, and Figure 2A's legend on p. 15!):**
     - **`6` left caps** (`capL_00..capL_05`), totaling **`1,206`** canonical entries (`29 + 12 + 12 + 66 + 5 + 1,082 = 1,206`, *not* 8 tables / 231 entries).
     - **`42` bimodules** (`bimod_00..bimod_41`), totaling **`7,990`** canonical entries (`6,956` across `bimod_00..bimod_36`; `10` across `bimod_37..bimod_38`; and **`1,024` across three macro bimodules `bimod_39` [277], `bimod_40` [728], and `bimod_41` [19]**, *not* 2 tables / 114 entries).
     - **`31` right caps** (`capR_00..capR_30`), totaling **`8,424`** canonical entries (*not* 30 tables / 8,380 entries).
     - Notice that $6 + 42 + 31 = 79$ and $1{,}206 + 7{,}990 + 8{,}424 = 17{,}620$: only the bottom "Total" row of Table 3 matches the code!
   - **Misdescription of `M_37, M_38`:** All 6 bowtie configurations in `FastTangleData633.lean` (`bword_7, bword_18, bword_76, bword_390, bword_391, bword_392`) are `BowtieWordSpec` records that glue **two right caps** (`rIdx1, rIdx2` $\in \{0, 3, 9, 17, 24\}$) across a shared pinch vertex (matching Section 4.3 on p. 19); they never reference `bimod_37` or `bimod_38`. Instead, `bimod_37` and `bimod_38` are ordinary linear bimodules used 5 times and 2 times inside linear `GluingWordSpec`s! Table 3 should be generated automatically by `build_paper_assets.py` so this cannot happen.

2. **Swapped program vs. invocation counts for `spokeGadget` in Section 4.1 (p. 16):**
   - **What Section 4.1 claims (p. 16):** *"Empirically across the 79 prime tangles in `K3SynthExec.lean`, `spokeGadget` ($z \ge 1000$) is invoked **52 times across 35 programs**: 17 times for single-triangle/terminal boundary attachment in right caps and 35 times across narrow bimodule chords..."*
   - **What is actually in `K3SynthExec.lean` (and reported by `verify_standalone.py` Step `[2/4]`):** Helper vertices $z \ge 1000$ (`1100`, `1200`) are forgotten **54 times across 52 programs**: **37** invocations across **35** bimodule programs (`k3prog_M_18` and `k3prog_M_19`, lines 563–620, each invoke two gadgets at `1100` and `1200`) and **17** invocations across **17** right-cap programs (`0` in left caps). The prose confused the `(35, 17)` *program* counts (summing to 52 programs) with the `(37, 17)` *invocation* counts (summing to 54 invocations).

---

### 2.3 Mathematically Flawed Prose Explanation of `fan_chord_characterization` in Section 6.1 (p. 28)

On **page 28 (Section 6.1, item 3)**, the manuscript states:
> *"Two 2-ring fan vertices $x = \operatorname{rotW}(i, k)$ and $y = \operatorname{rotW}(j, \ell)$ are adjacent in $T'$ **if and only if** they are consecutive fan vertices in the same sector ($i = j$ and $|k - \ell| = 1$) or share a hat apex across adjacent sectors. **Any non-consecutive chord between two-ring vertices would combine with two spokes to $w_i, w_j$ and two spokes to $v_0$ to form a separating cycle of length $\le 5$ with at least two vertices on both sides ($v_0$'s remaining wheel on one side and $w_i$'s remaining fan on the other), contradicting `Internally6 T'`.**"*

The bolded geometric argument is **false** in a critical case, and it misstates what `Window2BallChords.lean` actually proves:
- Suppose $j = (i + 2) \bmod d$ and the intermediate 1-ring vertex $w_{i+1}$ has **degree 5**. Let $x = s_i = \operatorname{rotW}(i, \deg(w_i)-2) = \operatorname{rotW}(i+1, 2)$ and $y = s_{i+1} = \operatorname{rotW}(i+2, 2) = \operatorname{rotW}(i+1, 3)$.
- Then $(x, y)$ **is an edge of $T'$** (the third face incident to $w_{i+1}$), and the 5-cycle $(v_0, w_i, x, y, w_{i+2})$ encloses **only the single degree-5 vertex $w_{i+1}$** on one side!
- `Internally6 T'` (`BothSides2`) only forbids separating cycles of length $\le 5$ with **at least two** vertices on *both* sides; a 5-cycle isolating a single degree-5 vertex is completely legal in an `Internally6` triangulation!
- Inspecting `FourColor/Immersion/Window2BallChords.lean` (`side_partner_or_deg5_bridge`, lines 165–175, and `fan_chord_characterization`, lines 465–500) confirms that **the Lean proof handles this case properly**: instead of deriving `False` from `Internally6`, it proves that when one side of the 5-cycle is a singleton, that singleton must be the degree-5 spoke $w_{i+1}$, which makes $x = \operatorname{rotW}(i+1, 2)$ and $y = \operatorname{rotW}(i+1, 3)$ **consecutive fan entries inside sector $c = i + 1$**! (Also note that `fan_chord_characterization` is formalized as an implication `→`, with `fan_step_adj` supplying the converse.) Please rewrite item 3 on p. 28 to match `side_partner_or_deg5_bridge`.

---

### 2.4 Framing and Scope: "On Simple Graphs", "`seedK3`", and LOC Accounting

Three aspects of the high-level framing should be calibrated so the paper's real achievements are not undermined by overclaiming:

1. **Title & Abstract Scope ("on Simple Graphs" vs. Combinatorially Embedded Spherical Maps):**
   The top-level theorems (`colorable_of_spherical_rotation`, `sphericalMap_four_color`, `planeMap_four_color` in `UnconditionalFourColor.lean`) take `(G : SimpleGraph V) (R : RotationSystem G) (hFills : R.Fills)` (or a constructively built `PlaneMap`). That is, planarity is given as a **genus-0 combinatorial cellular embedding** (`RotationSystem` + $\mathbb{F}_2$ cycle-filling), *not* as an unembedded graph property `IsPlanar G` (e.g., Kuratowski/Wagner forbidden minors, topological $\mathbb{R}^2$ embeddings, or Mac Lane's 2-basis theorem without a given rotation system). Section 7.4 (p. 31) explains this boundary honestly and accurately, just as Gonthier's Coq proof works on planar hypermaps. However, the **Title** (*"...on Simple Graphs..."*) and **Abstract** currently invite readers to assume unembedded planar simple graphs are covered. Adding *"Spherical"* or *"Combinatorially Embedded"* in the Title or first sentence of the Abstract (and clarifying on p. 31 line 10 that `SphericalCompletion` lifts disconnected maps *already equipped with* `R.Fills`) will prevent immediate pushback from graph theorists and formalizers alike.

2. **Calibrating the "Single-Triangle `seedK3`" Claim (Abstract, Section 1.2, Section 4.1):**
   - Mathematically, `K3Prog` (`seedK3`, `glueK3`, `forgetVertex` in `SingleRuleK3.lean`) is variable elimination / dynamic programming over $K_3$ bags along a width-bounded construction tree. Synthesizing and verifying all 79 prime-tangle canonical boundary tables inside Lean's pure kernel (`K3SynthPure79.lean` + `K3SynthDict79.lean`) without external SAT/backtracking certificates is very neat!
   - However, for **all 384 C-reducible configurations** (`333 CF + 51 CM`, i.e., **60.7%** of the 633 catalogue) and the **6 wheel configurations**, marked slots touched by contraction identifications `(eqR, eqI)` **cannot** be evaluated solely by functorial quotienting (`K3Prog.mapVerts`) of pre-synthesized prime tables; `PureTangleKempe.lean` / `TangleCore.lean` fall back to explicit interior backtracking (`capHasExt`, `bimodHasExt`, `evalWheel`) on those factors. Currently this crucial fact appears only in a brief parenthetical on p. 16 (lines 3–5), while the Abstract and Section 1.2 suggest all 633 configuration interiors are resolved purely from `seedK3` synthesis without interior search. State clearly in Section 1.2 and Section 4.1 that `seedK3` synthesizes the 79 prime tables (covering all 243 non-wheel D-reducers and all unmarked factors of C-reducers), while marked C-reducer factors use pure-kernel local backtracking (`capHasExt`/`bimodHasExt`).

3. **Selective "~516-LOC Novel Conceptual Core" Metric (p. 2, p. 4, Table 2, Figure 1B):**
   - Section 1.2 (p. 2) and Figure 1B / Table 2 advertise a *"~516-LOC novel conceptual core"* spanning five named files (`SphericalMap.lean` [233 LOC], `SingleRuleK3.lean` [1,291 LOC], `SphericalKirchhoffKarp.lean` [137 LOC], `UnconditionalDischarging633.lean` [28 LOC], `UnconditionalFourColor.lean` [85 LOC]). Those five files actually total **1,774 lines** (1,564 non-blank lines), and Table 2's own *"Top-Level Proof Specs & Algebra"* row is **9 modules / 7,446 LOC** alongside **15 soundness/verifier modules / 35,202 LOC**.
   - Likewise, Section 1.3 (p. 4) states that `ClassicalPlanarInterface.lean` is **"24 lines"**, when the file is actually **73 lines** (64 non-blank lines). The architecture's 1-module vertex cut and 95,085-LOC pure-kernel cone are impressive enough on their real numbers; drop the cherry-picked `~516-LOC` figure and fix `24 lines` $\to$ `73 lines`.

---

### 2.5 Speculative Numerology and Excursions in Section 8 (pp. 32–36)

While the formalized equivalences in `FourColor/SimpleEquivalences.lean` (`colorable_four_iff_bipartite_teams`, `faceColorable_four_iff_two_even_subgraphs`, `colorable_four_iff_two_faceEven_or_cover`) and `FourColor/BookShowcase.lean` are clean and worth a short subsection, **Sections 8.1–8.4 go far overboard into unsubstantiated mathematical numerology and tangential surveys**:
- Most glaringly, Section 8.1 (p. 33) speaks of *"the arithmetic curvature identity $\operatorname{lcm}(6, 10) = 30$ matching the 30 edges of the 5-regular icosahedron $X(5)$ ... from our $M = 10$ Kirchhoff–Karp scaling and $6 - d$ Euler curvature."* Here $M = 10$ is simply an integer scaling factor chosen to clear decimals $\{0.1, 0.2\}$ in the discharging weights! Had an equivalent integer scale $M = 20$ been chosen, $\operatorname{lcm}(6, 20) = 60$ would have nothing to do with the icosahedron's 30 edges.
- Similarly, the multi-page excursions into Grothendieck's *dessins d'enfants* and Belyi maps (Section 8.2), Thurston's Eisenstein ball quotient $\mathbb{B}^9 / \operatorname{PU}(1, 9; \mathbb{Z}[\zeta_6])$ (Section 8.3), Hadwiger–Nelson unit-distance graphs (Section 8.4), and Beraha constants / Tutte–Potts roots (Section 8.4) have no formal or deductive connection to the proof in Sections 2–7. I strongly recommend condensing Section 8 to 1–1.5 pages focused strictly on the formalized $\mathbb{F}_2$ subspace / bipartite equivalences (`SimpleEquivalences.lean`) and genuine open formalization targets (e.g., Kuratowski/Whitney/Mac Lane planarity, algorithmic extraction of $O(n^2)$ or $O(n)$ coloring procedures).

---

## 3. Minor Comments, Stale Docstrings, and Line-by-Line Errata

1. **Stale Lean docstrings from earlier `native_decide` / degree-16 / 18,035-LOC iterations:**
   - `FourColor/ClassicalPlanarInterface.lean` (line 9): Docstring says ``(`61` modules, `18,035` LOC)`` whereas the current 61 classical modules total `18,129` LOC.
   - `FourColor/Discharging/SphericalKirchhoffKarp.lean` (lines 11–14): Module header docstring still advertises `karp_tail_eliminates_deg_ge_16` (`d ≥ 16`), whereas line 127 proves `karp_tail_eliminates_deg_ge_15` (`15 ≤ d`).
   - `FourColor/Immersion/EmbWitnessPure.lean` (lines 7–8): Docstring claims the checker *"also compiles to native C (`libEmbWitnessPure.dylib`) for sub-second `native_decide` reflection!"*—a leftover comment that could confuse a referee auditing the zero-`native_decide` claim.
   - `FourColor/Tangles/FastTangleBridge.lean` (line 7): Docstring mentions *"the `Std.Data.HashMap` native-compiled functions in `FastTangleExec`"*, whereas the active pure-kernel proof cone routes all 633 certificates through `PureTangleKempe` / `PureTangleSoundness` (`PureCerts00..63`) using `decide +kernel` without `native_decide`.
2. **Arbitrary degree-cap guards `hd150` vs. `hd100` in Immersion modules (Box 6, p. 30 vs. `EmbWitnessB2Geometry.lean` / `EmbWitnessToRotOcc.lean`):**
   - `ValidB2Code` (`EmbWitnessB2Geometry.lean`, line 146) guards formal code non-overlap ($1 + 5d < 1000$) via `T'.graph.degree D0.fst ≤ 150`, whereas `hasRotOcc_of_verifyEmbPure` (`EmbWitnessToRotOcc.lean` / Box 6, p. 30) takes `hd100 : T'.graph.degree D0.fst ≤ 100`. Since both are trivially discharged at $5 \le d \le 14$, there is no soundness issue, but unifying the constant (`≤ 150` or `≤ 100`) across both files would make the interface tidier.
3. **`generate_from_first_principles.py` / `verify_standalone.py` directory assumption:**
   - Both Python scripts set `REPO_ROOT = Path(__file__).resolve().parent.parent`, assuming they reside inside `referee_kit/` directly beneath the Lean root. Accepting an optional `--repo-root` CLI flag (defaulting to `parent.parent`) would make standalone archival packets with separated `lean/` and `python/` directories verifiable out-of-the-box without path overrides.
4. **Notation clarity in Section 5.2 (p. 23, Box 4):**
   - In Box 4 (p. 23), clarify in a one-line caption note that `a, b, c, d, e : Nat` in `cpVal` denote truncated excess degrees $t(w_k) = \min(\deg(w_k), 9) - 5 \in \{0, 1, 2, 3, 4\}$ (so $c = 0 \leftrightarrow \deg = 5$, $c = 2 \leftrightarrow \deg = 7$, $c \ge 4 \leftrightarrow \deg \ge 9$), matching `DischargingData633.lean`.

---

## 4. Concluding Remarks

Formalizing the Four-Colour Theorem in a modern proof assistant without `native_decide` or external trust oracles—while working directly on `SimpleGraph` via cellular $\mathbb{F}_2$ homology, eliminating the $d \ge 15$ hub-cap tail via a $\Phi \equiv 0$ Kirchhoff–Karp bound, and proving full 2-ball immersion rigidity across contiguous degree-5 pinches—is a major achievement. Fixing the inaccurate characterization of [25, 26] in Table 1, regenerating Table 3 and Section 4's counts directly from `FastTangleData633.lean` and `K3SynthExec.lean`, correcting the geometric prose in Section 6.1 to match `Window2BallChords.lean`, calibrating the title/abstract and `seedK3` rhetoric, and trimming the speculative numerology in Section 8 will bring the exposition up to the high standard already set by the Lean 4 code.
