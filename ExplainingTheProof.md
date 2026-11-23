# Explaining the Pure-Kernel Lean 4 Proof of the Four-Colour (and Five-Colour) Theorem

This document records the conceptual, architectural, and line-by-line Q&A explanations (including all side-question deep dives) of our zero-reflection (`0` `native_decide`, `0` `sorry`, `0` custom axioms) Lean 4 formalization of the Four-Colour Theorem (and Five-Colour Theorem) over `Mathlib.Combinatorics.SimpleGraph`.

---

## 1. The Big Picture: Separating the Physical Coloring Process from the Static Lean Proof

One of the easiest things to confuse in the Four-Colour Theorem is **what happens physically when you 4-color a single map** versus **what the ordered modules of the Lean proof are checking at compile time**—especially because the word *"Kempe"* appears in both!

### Part A: The Physical Process of Coloring a Concrete Map (4 Slides: "Shrink Down, Paint Back Up")

Suppose someone hands you a planar map $M$ with $1,000$ vertices. How does our proof actually 4-color $M$?
*(This two-pass physical process is explicitly formalized as a 3-rule terminating graph rewrite system in [`FourColor/K3RewriteSystem.lean`](FourColor/K3RewriteSystem.lean), broken down across the four 4-panel slides below — plus the overview [`how_we_color_any_graph.svg`](docs/navigator/how_we_color_any_graph.svg).)*

#### Slide 1 (Pass 1A — Shrink): Triangulation & Easy Topological Splits

<p align="center">
  <img src="docs/navigator/color_slide1_easy_reductions.svg" alt="Coloring Slide 1 (Pass 1A): Triangulation and Easy Topological Splits" width="840" />
</p>

While your map has more than 4 active vertices:
1. **Triangulate faces ([`SphericalCompletion.lean`](SimpleGraph/PlaneMap/SphericalCompletion.lean)):** Connect any separate islands with bridge edges and draw missing chords across any face with $\ge 4$ sides so that every face is a triangle ($K_3$). (Adding edges only makes coloring harder, so any 4-coloring of the triangulation restricts back to the original graph.)
2. **Look for an easy topological split ([`ClaimGlue.lean`](FourColor/ClaimGlue.lean)):**
   - **Rule 1A (`deg ≤ 3`):** Pluck any vertex of degree 1, 2, or 3 (`|V|` drops by 1; needs `0` Kempe swaps on the way back up).
   - **Rule 1B (`degLeFourWheel`, `deg = 4`):** Pluck any degree-4 vertex $x$ and draw one diagonal chord across the resulting 4-sided hole (`|V|` drops by 1; needs at most `1` Kempe swap on the way back up).
   - **Rule 2 (`shortSepCycle`):** If there is a separating cycle of length 3, 4, or 5 with vertices both strictly inside and strictly outside, slice the sphere along that cycle into two strictly smaller spherical triangulations $M_{\text{in}}$ and $M_{\text{out}}$.

#### Slide 2 (Pass 1B — Shrink): Discharging & Splicing a 633 Patch Down to $K_3$

<p align="center">
  <img src="docs/navigator/color_slide2_discharging_and_633_splice.svg" alt="Coloring Slide 2 (Pass 1B): Discharging and Splicing a 633 Patch Down to K3" width="840" />
</p>

3. **If no easy split exists (`Internally6`), find and splice one of the 633 configurations ([`GenericRotOccGlue.lean`](FourColor/GenericRotOccGlue.lean)):**
   - **Initial Euler Charge (`+120`):** Every vertex starts with curvature charge $c_0(v) = 10(6 - \deg v)$ (only degree-5 vertices start positive at $+10$; total across the sphere is $+120$).
   - **Fire the 35 Discharging Rules ([`DischargingData633.lean`](FourColor/Discharging/DischargingData633.lean)):** Degree $\le 8$ vertices send charge $w \in \{1, 2\}$ across darts; because total charge is conserved ($\sum c_{\text{final}}(v) = +120$), at least one vertex $v$ (necessarily of degree $5 \le d \le 14$) must retain `Final Charge > 0`.
   - **Rule 3 (`tightK3Patch`):** Inside the 2-ball neighborhood around $v$, you are guaranteed to find an embedded copy of at least one of the **633 RSST reducible configurations** surrounded by an $r$-vertex boundary ring ($6 \le r \le 14$).
   - Cut out (or contract a few interior edges of) that configuration to produce a **strictly smaller spherical map** $M'$, and repeat Pass 1 until only $\le 4$ active vertices remain ($K_3$ or $K_4$).

#### Slide 3 (Pass 2A — Paint Back Up): Base $K_4$, Cycle Welding & Degree-4 Kempe Swaps

<p align="center">
  <img src="docs/navigator/color_slide3_paint_base_and_easy_lifts.svg" alt="Coloring Slide 3 (Pass 2A): Painting the Base K4 and Restoring Easy Splits" width="840" />
</p>

1. **Base case ($\le 4$ vertices):** Assign the $\le 4$ active vertices distinct colors from $\{0, 1, 2, 3\}$ (`colorable_of_support_le_four`).
2. **Undo Rule 2 (Weld Separating 3-, 4-, and 5-Cycles, [`ClaimGlue.lean`](FourColor/ClaimGlue.lean)):** Permute the 4 color names $\{0, 1, 2, 3\}$ on $M_{\text{in}}$ so its colors on the shared cycle match $M_{\text{out}}$, then weld the two halves back together.
3. **Undo Rule 1 (Put Back a Degree-$\le 4$ Vertex $x$, [`FourColorExtension.lean`](SimpleGraph/PlaneMap/FourColorExtension.lean)):**
   - **Case A ($\le 3$ colors used on $N(x)$):** Paint $x$ the missing color (`0` Kempe swaps).
   - **Case B (All 4 colors `(0, 1, 2, 3)` used around $x$):** By $\mathbb{F}_2$ Jordan separation (`alternating_walks_intersect`), the `(0, 2)`-chain and `(1, 3)`-chain cannot both connect opposite neighbors; perform **1 physical Kempe swap** ([`SimpleGraph/Coloring/Kempe.lean`](SimpleGraph/Coloring/Kempe.lean)) on the separated pair to free a color for $x$.

#### Slide 4 (Pass 2B — Paint Back Up): Putting Back a 633 Patch via Exterior Kempe Swaps

<p align="center">
  <img src="docs/navigator/color_slide4_put_back_633_kempe.svg" alt="Coloring Slide 4 (Pass 2B): Putting Back a 633 Patch via Exterior Kempe Swaps" width="840" />
</p>

4. **Undo Rule 3 (Put Back One of the 633 Configurations, [`CReducible.lean`](FourColor/Reducibility/CReducible.lean) & [`DCheckSound.lean`](FourColor/Reducibility/DCheckSound.lean)):**
   - **Open the $r$-Ring Hole $R$:** The smaller outer graph $M'$ is now 4-colored, inducing a 4-coloring $c$ on the $r$-vertex boundary ring $R$ ($6 \le r \le 14$) around the excised configuration $K$.
   - **Check the 0-Swap Target Set $S_0$:** If $c \in S_0$ (`extendsQ cf c = true`), $c$ already extends to the interior triangles of $K$ (`0` swaps needed).
   - **Walk Down $S_m \to S_{m-1} \to \dots \to S_0$:** If $c \notin S_0$, $c$ sits at some finite swap depth $m$ in the safe-set bullseye $S_m$ (`GoodT`). Each step flips an exterior bichromatic Kempe component in $G_{\text{ext}}$ (`good_soundT`), stepping 1 ring closer ($S_m \to S_{m-1}$) until the ring coloring lands in $S_0$.
   - **Paint the 633 Interior:** Once $c^* \in S_0$, the `seedK3` tangle witness assigns valid colors to all interior vertices of $K$, completing the 4-coloring!

---

### Part B: Why the Static Steps of the Lean Proof Look Different

<p align="center">
  <img src="docs/navigator/how_lean_proves_every_graph.svg" alt="How Does Lean Prove Every Planar Graph Can Be 4-Coloured? (4 Static Proof Blocks)" width="840" />
</p>

In [`UnconditionalFourColor.lean`](FourColor/UnconditionalFourColor.lean), Lean is not coloring *one* graph at runtime—it is proving once and for all at compile time that **Pass 1 can never fail to find one of the 633 configurations** and **Pass 2 can never get stuck when performing exterior Kempe swaps**, across *all infinitely many* planar graphs.

That is why the 215-module codebase (`95,085` LOC) is organized into four static compile-time verification blocks:

| Static Proof Block | Core Modules | What It Proves at Compile Time |
|---|---|---|
| **1. Planar & Homological Foundation** | [`SimpleGraph/PlaneMap/`](SimpleGraph/PlaneMap/) (`31` modules, `8,900` LOC) | Proves Euler's formula $\sum (6 - \deg v) = 12$ ([`EulerSharp.lean`](SimpleGraph/PlaneMap/EulerSharp.lean)) and proves via $\mathbb{F}_2$ facial potentials ([`RingJordan.lean`](SimpleGraph/PlaneMap/RingJordan.lean), [`RingChains.lean`](SimpleGraph/PlaneMap/RingChains.lean)) that no matter how large or complex the unknown exterior of an $r$-ring is, its bichromatic Kempe components **must pair ring vertices in a non-crossing Catalan chord matching**. |
| **2. Discharging & 2-Ball Unavoidability** | [`FourColor/Discharging/`](FourColor/Discharging/) & [`FourColor/Immersion/`](FourColor/Immersion/) | Proves that after firing the 35 local discharging schemas, no vertex of degree $d \ge 15$ can ever have positive charge ([`KarpPure66.lean`](FourColor/Discharging/KarpPure66.lean)), and across all $5 \le d \le 14$ (`57` `Damped*` shards, `439,558` leaves), **every 2-ball neighborhood with positive remaining charge contains a rigid copy of one of the 633 configurations** ([`DischargingSoundness.lean`](FourColor/Discharging/DischargingSoundness.lean)). |
| **3. Single-Triangle (`seedK3`) Tangle Synthesis** | [`SingleRuleK3.lean`](FourColor/Tangles/SingleRuleK3.lean), [`K3SynthPure79.lean`](FourColor/Tangles/K3SynthPure79.lean), [`K3SynthDict79.lean`](FourColor/Tangles/K3SynthDict79.lean) | Synthesizes all 79 prime 4-strand tangles (`17,620` canonical entries) and the initial "0-swap" valid ring-coloring bitmask $S_0$ of all 633 configuration interiors deductively from **a single triangle $K_3$ (`seedK3`)** without running a graph-coloring search solver on 633 separate graphs. |
| **4. Bit-Parallel Catalan Kempe Closure** | [`PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean), [`PureTangleSoundness.lean`](FourColor/Tangles/PureTangleSoundness.lean), `PureCerts00..63.lean` | Starting from $S_0$, plays an adversarial game against **all possible Catalan non-crossing exterior matchings** ($S_0 \subset S_1 \subset S_2 \subset \dots \subset S_k$) using bit-parallel GMP `Nat` Pascal/Butterfly sweeps (`by decide +kernel`, `0` `native_decide`) to certify that Pass 2's physical Kempe swaps can never get trapped on any of the 633 configurations. |

#### Proof Slide 1 (Block 1): $\mathbb{F}_2$ `SphericalMap` Homological Foundation

<p align="center">
  <img src="docs/navigator/proof_slide1_f2_spherical_foundation.svg" alt="Proof Slide 1 (Block 1): F2 SphericalMap Foundation" width="840" />
</p>

#### Proof Slide 2 (Block 2): 35 Discharging Rules & $[5..9]^{5d}$ 2-Ball Interval Trees

<p align="center">
  <img src="docs/navigator/proof_slide2_discharging_and_2ball_trees.svg" alt="Proof Slide 2 (Block 2): 35 Discharging Rules and 2-Ball Trees" width="840" />
</p>

#### Proof Slide 3 (Block 3): Single-Triangle (`seedK3`) Tangle Synthesis

<p align="center">
  <img src="docs/navigator/proof_slide3_seedk3_tangle_synthesis.svg" alt="Proof Slide 3 (Block 3): Single-Triangle seedK3 Tangle Synthesis" width="840" />
</p>

#### Proof Slide 4 (Block 4): Bit-Parallel Kempe Closure & 7-Line Induction

<p align="center">
  <img src="docs/navigator/proof_slide4_bitparallel_kempe_closure.svg" alt="Proof Slide 4 (Block 4): Bit-Parallel Kempe Closure and 7-Line Induction" width="840" />
</p>

---

## 2. Trust & Kernel Purity: `decide +kernel` vs. `native_decide`

### Which is more trusted: `decide +kernel` or `native_decide`?
**`decide +kernel` is far more trusted** (it is the gold standard for computer-checked proofs in Lean 4):

| Feature | `decide +kernel` (Used everywhere in our proof) | `native_decide` (Eliminated completely: **`0`** in our proof) |
|---|---|---|
| **How it verifies** | Evaluates the computation step-by-step **inside Lean 4's minimal C++ logical kernel** (~8,000 LOC) via definitional reduction. | Compiles Lean code to C, runs an external C compiler (`clang`/`gcc`), executes the native binary outside the kernel, and **trusts** the result (`Lean.ofReduceBool` / `Lean.trustCompiler`). |
| **Extra axioms added to `#print axioms`** | **None (`0`)** — uses only standard logic (`propext`). | Adds **`Lean.ofReduceBool`** and **`Lean.trustCompiler`** (plus a generated `._native._cert_*` axiom for every call). |
| **Trusted Computing Base (TCB)** | **Only Lean's small logical kernel** (and external checkers like `lean4checker --fresh` can replay it from scratch). | Must trust Lean's compiler pipeline, C code generator, the host C compiler, and runtime FFI/memory safety. |

### Did we use any `native_decide` in our corollary files, tools, or configs?
**No — there are literally `0` calls to `native_decide` anywhere in the entire repository**, across every category:
- **Core 215-module proof cone ([`UnconditionalFourColor.lean`](FourColor/UnconditionalFourColor.lean)):** `0` `native_decide` (`#print axioms` is strictly `[propext, Classical.choice, Quot.sound]`).
- **All 633 configuration & tangle certificates (`PureCerts00..63.lean`, [`FastTangleCerts633.lean`](FourColor/Tangles/FastTangleCerts633.lean), [`K3SynthPure79.lean`](FourColor/Tangles/K3SynthPure79.lean), [`VerifiedRotPure633.lean`](FourColor/VerifiedRotPure633.lean)):** `0` `native_decide` (all use `by decide +kernel`).
- **All 57 discharging shards & 3-gram checks (`Damped*`, [`KarpPure66.lean`](FourColor/Discharging/KarpPure66.lean)):** `0` `native_decide` (all use `by decide +kernel`).
- **Companion showcase & corollary modules ([`BookShowcase.lean`](FourColor/BookShowcase.lean), [`K3RewriteSystem.lean`](FourColor/K3RewriteSystem.lean)):** `0` `native_decide`.
- **Referee audit & benchmark tools ([`SkepticalAudit.lean`](referee_kit/SkepticalAudit.lean), [`TriTrieBench.lean`](referee_kit/TriTrieBench.lean)):** `0` `native_decide`.

We also removed all C shared-library compilation (`--load-dynlib`) from [`referee_kit/build_incremental.py`](referee_kit/build_incremental.py) and placed a hard regex gate in [`referee_kit/verify_standalone.py`](referee_kit/verify_standalone.py#L242-L245) that fails immediately if `native_decide`, `ofReduceBool`, or `trustCompiler` ever appears in any active or companion `.lean` file.

---

## 3. Why We Built Both Constructive `PlaneMap` and Homological `SphericalMap`

### Constructive `PlaneMap` vs. Algebraic `SphericalMap`
1. **`PlaneMap` ([`Construction.lean`](SimpleGraph/PlaneMap/Construction.lean)) — Bottom-Up Constructive Drawing:**
   - Builds connected planar drawings inductively from a single vertex (`vertex`) using two geometric moves: attaching a degree-1 leaf into a face corner (`grow`) and drawing a chord across a face between two corners of that same face (`split`).
   - **Why we need it:** It makes it easy to construct concrete planar graphs (paths, cycles, the tetrahedron $K_4$ in [`Examples.lean`](SimpleGraph/PlaneMap/Examples.lean)) and prove by constructor induction ([`JordanEven.lean`](SimpleGraph/PlaneMap/JordanEven.lean)) that every constructively drawn plane map satisfies Mac Lane's $\mathbb{F}_2$ cycle-filling law `R.Fills` (`SphericalMap.ofPlaneMap`).
2. **The Wall Hit in `docs/navigator/` (Top-Down Destructive Surgery):**
   - Going *up* by adding leaves and chords is natural for an inductive `PlaneMap`.
   - Going *down* during an inductive coloring proof—deleting an arbitrary interior edge, isolating a vertex, or slicing a sphere in two along a separating cycle—destroys the creation history and can disconnect the graph. Reconstructing a bottom-up `grow`/`split` tree after arbitrary edge deletion is combinatorially unnatural.
3. **`SphericalMap` ([`SphericalMap.lean`](SimpleGraph/PlaneMap/SphericalMap.lean)) — Deletion-Closed Homological Planarity ($H_1(\Sigma; \mathbb{F}_2) = 0$):**
   - A `SphericalMap` is a finite `SimpleGraph (Fin n)` equipped with a vertex rotation system `R : RotationSystem graph` satisfying `R.Fills`: every even $\mathbb{F}_2$ edge 1-chain ($\partial_1 \varphi = 0$) is a mod-2 sum of face boundaries ($\varphi = \partial_2 c$).
   - By cellular surface homology ($H_1(\Sigma_g; \mathbb{F}_2) \cong \mathbb{F}_2^{2g}$), `R.Fills` holds if and only if every connected component of the cellular surface has **genus 0** ($g = 0$, i.e., a 2-sphere).
   - Crucially, `SphericalMap` carries **no creation history** and requires **no connectedness assumption**, so deleting an edge simply merges the two incident faces and preserves `R.Fills` in a few lines ([`SphericalDelete.lean`](SimpleGraph/PlaneMap/SphericalDelete.lean)).

### Why 5-Colour Uses 8 Files of `SimpleGraph/PlaneMap/` While 4-Colour Uses All 31
- **For the Five-Colour Theorem:** The inductive step only ever **isolates a single vertex of degree $\le 5$** by deleting its incident edges ([`SphericalDelete.lean`](SimpleGraph/PlaneMap/SphericalDelete.lean)), uses the $\mathbb{F}_2$ Euler bound to find that vertex ([`SphericalDegree.lean`](SimpleGraph/PlaneMap/SphericalDegree.lean)), and runs a single 5-spoke Kempe swap ([`SphericalFiveColor.lean`](SimpleGraph/PlaneMap/SphericalFiveColor.lean)). That requires only 8 small files!
- **For the Four-Colour Theorem:** You cannot just delete a vertex. To reduce an arbitrary map to an internally 6-connected triangulation and splice out any of the 633 configurations, the 4-Colour proof uses the entire remaining 23 files of `SimpleGraph/PlaneMap/`:
  - **Triangulating faces by inserting chords and bridges:** [`RotationInsert.lean`](SimpleGraph/PlaneMap/RotationInsert.lean), [`RotationBridgeFills.lean`](SimpleGraph/PlaneMap/RotationBridgeFills.lean), [`FaceChord.lean`](SimpleGraph/PlaneMap/FaceChord.lean), [`RotationSplitFills.lean`](SimpleGraph/PlaneMap/RotationSplitFills.lean), [`SphericalChordInsert.lean`](SimpleGraph/PlaneMap/SphericalChordInsert.lean), [`SphericalCompletion.lean`](SimpleGraph/PlaneMap/SphericalCompletion.lean)
  - **Splitting a sphere into two smaller spherical maps along separating 3-, 4-, and 5-cycles:** [`Jordan.lean`](SimpleGraph/PlaneMap/Jordan.lean), [`JordanFace.lean`](SimpleGraph/PlaneMap/JordanFace.lean), [`JordanSplit.lean`](SimpleGraph/PlaneMap/JordanSplit.lean), [`RotationSplit.lean`](SimpleGraph/PlaneMap/RotationSplit.lean), [`MinimalFrame.lean`](SimpleGraph/PlaneMap/MinimalFrame.lean), [`SideTriangle.lean`](SimpleGraph/PlaneMap/SideTriangle.lean)
  - **Extracting the $r$-vertex boundary ring around a configuration and proving Catalan non-crossing Kempe separation on the ring:** [`OccToRing.lean`](SimpleGraph/PlaneMap/OccToRing.lean), [`RingJordan.lean`](SimpleGraph/PlaneMap/RingJordan.lean), [`RingChains.lean`](SimpleGraph/PlaneMap/RingChains.lean), [`FourColorExtension.lean`](SimpleGraph/PlaneMap/FourColorExtension.lean)

---

## 4. Comparison with *"Proofs from THE BOOK"* (`ProofsInTheBook.Chapter35`) and Our Companion Showcase Modules

### What is `ProofsInTheBook.Chapter35`?
- Paul Erdős famously spoke of **"The Book"** in which God keeps the single most elegant human proof of each mathematical theorem. Martin Aigner and Günter M. Ziegler published the textbook ***Proofs from THE BOOK*** collecting those short, self-contained proofs; **Chapter 35** of that book is the classical 2-page proof of the **Five-Colour Theorem**. *(The Four-Colour Theorem is not in Aigner & Ziegler's book because no short human proof without configuration/discharging tables is known.)*
- In the community Lean 4 repository `xiangyazi24/proof_in_the_book`, `ProofsInTheBook.Chapter35` attempted to formalize Chapter 35 in Lean 4, but explicitly stopped at a conditional deletion certificate (`FiveColorReducible G → G.Colorable 5`) because Mathlib4 lacked three things (quoted from its header docstring):
  1. A **planar graph / planar map predicate**,
  2. **Euler's formula** ($E \le 3V - 6 \implies \exists v, \deg(v) \le 5$), and
  3. **Planar Jordan–Kempe chain separation** around a degree-5 vertex.

### How [`FourColor/BookShowcase.lean`](FourColor/BookShowcase.lean) and [`FourColor/K3RewriteSystem.lean`](FourColor/K3RewriteSystem.lean) Package Our Proofs in That Format
To keep our core Four-Colour proof cone as lean as possible (**`215` active modules, `95,085` LOC** traced from [`UnconditionalFourColor.lean`](FourColor/UnconditionalFourColor.lean)), we placed two zero-reflection companion modules right alongside `UnconditionalFourColor.lean` (outside the 215-module core cone, but automatically compiled and audited by `referee_kit/build_incremental.py` and `referee_kit/verify_standalone.py`):

1. **[`FourColor/BookShowcase.lean`](FourColor/BookShowcase.lean) (~570 LOC, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):**
   - **Section 1:** Standard Mathlib `SimpleGraph.Colorable` equivalences (`colorable_four_iff_exists_proper_coloring`, `colorable_five_iff_exists_proper_coloring`) and subgraph monotonicity.
   - **Section 2 — Direct, Independent Proof of the Five-Colour Theorem (`sphericalMap_five_color_direct` and `planeMap_five_color_direct`):**
     Proves the unconditional Five-Colour Theorem in ~300 lines of human-readable Lean **without invoking the Four-Colour Theorem**, using the exact same `SphericalMap`, $\mathbb{F}_2$ Euler bound (`exists_pos_degree_le_five`), vertex isolation (`isolate_closed`), discrete Jordan separation (`alternating_walks_intersect`), and `Kempe` primitives that underlie our Four-Colour proof. A referee can read and verify this entire 5-Colour proof in 5 minutes to gain complete confidence in the shared definitions.
   - **Section 3 — Two-Step Reduction-Tree Factorization (`K3RewriteSystem`) & The Four-Colour Theorem:**
     Presents `sphericalMap_four_color` and `planeMap_four_color` on the exact same `SphericalMap` and `PlaneMap` types, plus the two-step `Chapter35`-style reduction-tree factorization from [`K3RewriteSystem.lean`](FourColor/K3RewriteSystem.lean).
   - **Section 4 — Positive Non-Vacuity Witnesses:**
     Instantiates the theorems on `pathMap n`, `cycleMap n`, `tetrahedron` ($K_4 = \top$ on `Fin 4`), and the explicit 12-vertex, 30-edge, 20-face, 5-regular triangular `Icosahedron.sphericalMap` (`icosahedron_four_and_five_colorable`).
   - **Section 5 — Negative Non-Vacuity / Kuratowski Planarity Exclusion Witnesses:**
     Proves that $K_6$ (`⊤ : SimpleGraph (Fin 6)`) is not 5-colorable and therefore admits no `SphericalMap` (`completeGraph_fin_six_not_spherical_of_five_color`, proved purely from the direct 5-Colour Theorem), and proves that $K_5$ (`⊤ : SimpleGraph (Fin 5)`) is not 4-colorable and therefore admits no `SphericalMap` or `PlaneMap` (`completeGraph_fin_five_not_spherical`, `completeGraph_fin_five_not_planeMap`).

2. **[`FourColor/K3RewriteSystem.lean`](FourColor/K3RewriteSystem.lean) (`203` LOC, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):**
   - Acts as the **exact Four-Colour analog of `Chapter35`'s `FiveColorReducible` deletion certificate**—except that we prove *both* halves unconditionally:
     - **The Inductive Reduction Tree (`ReducesToTrivialK3 M`):** A finite reduction tree built from the 3-rule `K3RingSplice` relation (`degLeFourWheel`, `shortSepCycle`, and `tightK3Patch` on one of the 633 configurations) terminating at a base map with $\le 4$ active vertices.
     - **Step 1 (Unavoidability / Termination):** `every_sphericalMap_reducesToTrivialK3` proves that every `SphericalMap` has a finite `ReducesToTrivialK3` reduction tree (forced by our 35-schema Kirchhoff discharging bound).
     - **Step 2 (Coloring Lift):** `four_color_of_reducesToTrivialK3` proves that any `SphericalMap` equipped with a `ReducesToTrivialK3` tree is 4-colorable (`M.graph.Colorable 4`).
   - *(Note: Inside the 215-module core cone, [`ClaimGlue.lean`](FourColor/ClaimGlue.lean), [`GenericRotOccGlue.lean`](FourColor/GenericRotOccGlue.lean), and [`VerifiedRot633.lean`](FourColor/Tangles/VerifiedRot633.lean) perform this exact induction directly in one fused pass; `K3RewriteSystem.lean` packages it into an explicit data structure `ReducesToTrivialK3 M` so human readers can see the termination proof and the coloring-lift proof factored cleanly apart.)*

---

## 5. What Is Classical vs. What Is Novel in Our Kempe Chain and Tangle Mechanisms

| Layer / Mechanism | Where It Lives | Classical vs. Novel |
|---|---|---|
| **1. Abstract Bichromatic Kempe Swap** | [`SimpleGraph/Coloring/Kempe.lean`](SimpleGraph/Coloring/Kempe.lean) | **Classical math (Kempe 1879 / Heawood 1890), new to Mathlib4:** Defines bichromatic subgraphs, connected Kempe components (`kempeChain`), and proves that swapping colors $a \leftrightarrow b$ on a component preserves proper vertex coloring (`kempeSwap_chain_proper`), ported from our Kempe reconfiguration work into Mathlib4's `SimpleGraph` API. |
| **2. $\mathbb{F}_2$ Homological Jordan–Kempe Separation** | [`SphericalFiveColor.lean`](SimpleGraph/PlaneMap/SphericalFiveColor.lean), [`RingJordan.lean`](SimpleGraph/PlaneMap/RingJordan.lean), [`RingChains.lean`](SimpleGraph/PlaneMap/RingChains.lean) | **Novel formal mechanism:** Instead of continuous Jordan curves in $\mathbb{R}^2$ or Gonthier's cubic permutation hypermaps, closing a $(c_1, c_3)$-Kempe walk $P$ through two spokes of $x$ (or across an $r$-ring) gives an even $\mathbb{F}_2$ edge 1-chain $\varphi_C$. By `R.Fills` ($H_1(\Sigma; \mathbb{F}_2) = 0$), $\varphi_C = \partial_2 c$ for a **0/1 face potential** $c : \text{Face} \to \mathbb{Z}_2$ ("inside/outside" on face corners). Any competing $(c_2, c_4)$-walk $Q$ starts at $c = 1$ and ends at $c = 0$, forcing $Q$ to cross an edge of $P$ and share a vertex (`alternating_walks_intersect`), and forcing exterior ring Kempe chains to form **Catalan non-crossing matchings**. |
| **3. Single-Triangle (`seedK3`) Tangle Synthesis** | [`SingleRuleK3.lean`](FourColor/Tangles/SingleRuleK3.lean), [`K3SynthPure79.lean`](FourColor/Tangles/K3SynthPure79.lean), [`K3SynthDict79.lean`](FourColor/Tangles/K3SynthDict79.lean) | **Novel mathematical & architectural insight:** In RSST (1997) and Gonthier (2005), the initial valid ring colorings $S_0$ for each of the 633 configurations are computed by bespoke backtracking search over 633 separate interior graphs. Here, every interior is generated deductively from **a single triangle $K_3$ (`seedK3`)** via Klein four-group ($\mathbb{Z}_2 \times \mathbb{Z}_2$) relational gluing and 1-vertex existential elimination across 79 prime 4-strand tangles (`17,620` canonical entries). |
| **4. Bit-Parallel GMP `Nat` Pascal/Butterfly Kempe Sweeps** | [`PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean), [`PureTangleSoundness.lean`](FourColor/Tangles/PureTangleSoundness.lean), [`TriTrieBench.lean`](referee_kit/TriTrieBench.lean) | **Novel theorem-proving algorithm:** The outer mathematical criterion (iterated Catalan Kempe closure) is due to Birkhoff/RSST/Gonthier. However, Gonthier's pointer-based ternary tries (`TriTrie`) rely on Coq's in-kernel bytecode VM (`vm_compute`). Our benchmark ([`TriTrieBench.lean`](referee_kit/TriTrieBench.lean)) proved that in Lean 4's non-VM C++ kernel, `TriTrie` scales at $4.46\times$ per ring vertex ($>1,000$ CPU-hours at $r = 14$). `PureTangleKempe.lean` packs the entire canonical ring set ($|\mathcal{C}_{14}| = 199,291$) into a single GMP `Nat` bitvector and executes Catalan Kempe closure via bit-parallel Pascal/Butterfly chromogram transpositions (`by decide +kernel`, `0` `native_decide`) in minutes. |

---

## 6. Side-Question Deep Dive A: Why a $(0,1)$-Kempe Chain and a $(2,3)$-Kempe Chain Can Never Cross ($\mathbb{F}_2$ Face Checkerboarding)

<p align="center">
  <img src="docs/navigator/f2_jordan_kempe_separation.svg" alt="Why a (0,1)-Kempe Chain and a (2,3)-Kempe Chain Can Never Cross (F2 Jordan Separation)" width="840" />
</p>

Why can a $(0,1)$-chain and a $(2,3)$-chain never cross each other in the planar exterior $G_{\text{ext}}$, and how do we explain "left side vs. right side of a wall" to Lean without continuous $\mathbb{R}^2$ geometry?

### 1. The Physical Clock-Face Picture: Why Opposite-Color Chains Act Like Solid Walls
Imagine your configuration has been cut out, leaving a circular hole bounded by a ring $R$ of vertices (like a clock face), and the rest of the map $G_{\text{ext}}$ sits **outside** that ring:

```text
          v0 (color 0)
         /            \
  (color 2) v3      v1 (color 2)
         \            /
          v2 (color 1)
```

Suppose:
- $v_0$ (**12 o'clock**) and $v_2$ (**6 o'clock**) are connected through the exterior graph $G_{\text{ext}}$ by a **$(0,1)$-Kempe chain** $P$ (a path of vertices whose colors alternate $0 - 1 - 0 - 1 \dots$).
- $v_1$ (**3 o'clock**) and $v_3$ (**9 o'clock**) have colors in $\{2, 3\}$.

Can $v_1$ (3 o'clock) and $v_3$ (9 o'clock) simultaneously be connected through the exterior graph $G_{\text{ext}}$ by a **$(2,3)$-Kempe chain** $Q$?
- For a path $Q$ in the exterior to get from 3 o'clock to 9 o'clock on a sphere/plane, it has to **cross** the 12-to-6 o'clock path $P$.
- Because $G_{\text{ext}}$ is a **planar graph** (edges only meet at actual vertices—no overpasses or bridges!), the only way path $Q$ can cross path $P$ is by **stepping on at least one shared vertex $z$** that belongs to both $P$ and $Q$.
- **Contradiction:**
  - Because $z$ is on the $(0,1)$-chain $P$, $z$'s color must be **$0$ or $1$**.
  - Because $z$ is on the $(2,3)$-chain $Q$, $z$'s color must be **$2$ or $3$**.
  - A single vertex $z$ cannot simultaneously have a color in $\{0,1\}$ and a color in $\{2,3\}$ ($\{0,1\} \cap \{2,3\} = \emptyset$)!

So the $(0,1)$-chain from 12 o'clock to 6 o'clock acts like an **impenetrable wall** dividing the exterior into a "left half" (9 o'clock) and a "right half" (3 o'clock). That is why the Kempe components on the ring must form **non-crossing chords** (Catalan matchings).

### 2. The $\mathbb{F}_2$ Trick: Turning "Left Side vs. Right Side" into $0/1$ Face Arithmetic
A human looks at a drawing and sees "left/right" or "inside/outside" of the 12-to-6 path $P$. A theorem prover doesn't have eyes or continuous $\mathbb{R}^2$ curves. Here is how **$\mathbb{F}_2$ (mod-2) Jordan separation** ([`SphericalFiveColor.lean`](SimpleGraph/PlaneMap/SphericalFiveColor.lean#L189-L253) and [`RingJordan.lean`](SimpleGraph/PlaneMap/RingJordan.lean)) turns "left vs. right" into $0/1$ arithmetic on the **faces** of the map:

1. **Close the wall into a loop $C$:** Take the $(0,1)$-path $P$ from $v_0$ (12 o'clock) to $v_2$ (6 o'clock) in the exterior, and close it into a loop $C$ through the center of the hole.
2. **Every loop is "even" mod 2 (`walkEdgeCoeff_even`):** As a closed walk $C$ enters and leaves each vertex, every vertex has an **even** number of loop edges incident to it ($0 \pmod 2$).
3. **Checkerboard the faces with $0$s and $1$s (`M.fills`):** Our spherical map condition (`RotationSystem.Fills`, $H_1(\Sigma; \mathbb{F}_2) = 0$) guarantees that whenever a set of edges is even at every vertex, you can assign every **face** $f$ of the map a bit $c(f) \in \{0, 1\}$ such that:
   - Across any edge **on the loop $C$**, the two faces on either side have **opposite bits** ($0$ on one side, $1$ on the other: $c(f_{\text{left}}) + c(f_{\text{right}}) = 1 \pmod 2$).
   - Across any edge **NOT on the loop $C$**, the two faces on either side have the **exact same bit** ($c(f_1) = c(f_2)$).
4. **Why the $(2,3)$-path $Q$ is trapped:**
   - Stepping across the 12 o'clock spoke $v_0$ flips the face bit $c(f)$ from **$0$** (on the 9 o'clock / $v_3$ side) to **$1$** (on the 3 o'clock / $v_1$ side).
   - So every face touching $v_1$ (3 o'clock) has bit **$c = 1$**, and every face touching $v_3$ (9 o'clock) has bit **$c = 0$**.
   - Now walk along the $(2,3)$-path $Q$ starting at $v_1$ ($c = 1$). As long as $Q$ only visits vertices that **don't touch the loop $C$**, every edge incident to $Q$ has $0$ loop edges, so all the faces around $Q$ must stay at bit **$c = 1$** forever ([`face_coeff_eq_along_disjoint_walk`](SimpleGraph/PlaneMap/SphericalFiveColor.lean#L165-L185)).
   - The face bit can never reach $c = 0$ at $v_3$ unless $Q$ steps onto a vertex of the loop $C$!

### 3. The Exact Lean 4 $\mathbb{F}_2$ Proof Code ([`SphericalFiveColor.lean`](SimpleGraph/PlaneMap/SphericalFiveColor.lean#L90-L253))

```lean
/-- Every closed walk determines an even edge combination (0 mod 2 at every vertex). -/
theorem walkEdgeCoeff_even {u : Fin n} (p : M.graph.Walk u u) :
    IsEven M (walkEdgeCoeff p) := by
  intro x
  rw [incidentSum_walkEdgeCoeff, double_eq_zero]

/-- By `M.fills` (H₁(Σ; 𝔽₂) = 0), a closed walk is a mod-2 sum of face bits `c : M.Face → ZMod 2`. -/
theorem walkEdgeCoeff_is_face_sum {u : Fin n} (p : M.graph.Walk u u) :
    ∃ c : M.Face → ZMod 2, ∀ e, walkEdgeCoeff p e = faceSum M c e :=
  even_is_face_sum M _ (walkEdgeCoeff_even p)

/-- The two face bits adjacent to a walk-unused edge agree (`c(f_left) = c(f_right)`). -/
theorem face_coeff_eq_of_walkEdgeCoeff_zero {u : Fin n}
    (p : M.graph.Walk u u) (c : M.Face → ZMod 2)
    (hc : ∀ e, walkEdgeCoeff p e = faceSum M c e) (d : M.Dart)
    (hd : walkEdgeCoeff p (RotationSystem.edgeOfDart d) = 0) :
    c (M.faceOf d) = c (M.faceOf d.symm) := by
  apply eq_of_sum_zero
  rw [← cycle_faceSum_edgeOfDart, ← hc, hd]

/-- A walk `q` disjoint from the closed walk `p` stays trapped in the same face-bit zone (`c = const`). -/
theorem face_coeff_eq_along_disjoint_walk {u x y : Fin n}
    (p : M.graph.Walk u u) (c : M.Face → ZMod 2)
    (hc : ∀ e, walkEdgeCoeff p e = faceSum M c e)
    (q : M.graph.Walk x y) (hq : ∀ z ∈ q.support, z ∉ p.support)
    (d e : M.Dart) (hd : d.fst = x) (he : e.fst = y) :
    c (M.faceOf d) = c (M.faceOf e)

/-- Crossing an odd spoke `d2` of `p` flips the face bit (`c(d2) + c(d2.symm) = 1`),
so no walk `q` avoiding `p` can connect the two sides `d1.snd` (c = 1) and `d3.snd` (c = 0). -/
theorem closed_walk_separates {u : Fin n} (p : M.graph.Walk u u)
    (d1 d2 d3 : M.Dart)
    (h12 : M.rotation.next d1 = d2) (h23 : M.rotation.next d2 = d3)
    (h2 : walkEdgeCoeff p (RotationSystem.edgeOfDart d2) = 1)
    (q : M.graph.Walk d1.snd d3.snd)
    (hq : ∀ z ∈ q.support, z ∉ p.support) : False

/-- Walks `p : Walk v0 v2` and `q : Walk v1 v3` through alternating neighbors around `x`
must share a vertex `z ∈ p.support ∧ z ∈ q.support`. -/
theorem alternating_walks_intersect
    {x v0 v1 v2 v3 : Fin n}
    (h0 : M.Adj x v0) (h1 : M.Adj x v1)
    (h2 : M.Adj x v2) (h3 : M.Adj x v3)
    (h02 : v0 ≠ v2)
    (h12 : M.rotation.next ⟨(x, v1), h1⟩ = ⟨(x, v2), h2⟩)
    (h23 : M.rotation.next ⟨(x, v2), h2⟩ = ⟨(x, v3), h3⟩)
    (p : M.graph.Walk v0 v2) (hp : x ∉ p.support)
    (q : M.graph.Walk v1 v3) (hq : x ∉ q.support) :
    ∃ z, z ∈ p.support ∧ z ∈ q.support
```

### 4. Python Code to Generate the 4-Panel $\mathbb{F}_2$ Jordan–Kempe Separation SVG ([`docs/navigator/f2_jordan_kempe_separation.svg`](docs/navigator/f2_jordan_kempe_separation.svg))

```python
from pathlib import Path

OUT_DIR = Path("docs/navigator")
SVG_PATH = OUT_DIR / "f2_jordan_kempe_separation.svg"

# Clean, high-contrast academic palette on light background for effortless reading
C0 = "#1d4ed8"       # Color 0: Blue
C1 = "#dc2626"       # Color 1: Red
C2 = "#d97706"       # Color 2: Amber
C3 = "#059669"       # Color 3: Green

ZONE_0 = "#fef3c7"   # F2 face bit c = 0 (Warm Cream)
ZONE_0_STROKE = "#d97706"
ZONE_1 = "#dbeafe"   # F2 face bit c = 1 (Soft Sky Blue)
ZONE_1_STROKE = "#2563eb"

BG = "#f8fafc"
CARD_BG = "#ffffff"
CARD_BORDER = "#cbd5e1"
TEXT_MAIN = "#0f172a"
TEXT_MUTED = "#475569"
FONT = "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"


def svg_header(w=1320, h=1320):
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{FONT}">
  <defs>
    <radialGradient id="northGrad" cx="40%" cy="35%" r="65%">
      <stop offset="0%" stop-color="#eff6ff"/>
      <stop offset="65%" stop-color="#bfdbfe"/>
      <stop offset="100%" stop-color="#60a5fa"/>
    </radialGradient>
    <radialGradient id="southGrad" cx="40%" cy="35%" r="65%">
      <stop offset="0%" stop-color="#fffbeb"/>
      <stop offset="65%" stop-color="#fde68a"/>
      <stop offset="100%" stop-color="#f59e0b"/>
    </radialGradient>
    <filter id="cardShadow" x="-5%" y="-5%" width="110%" height="110%">
      <feDropShadow dx="0" dy="3" stdDeviation="5" flood-color="#0f172a" flood-opacity="0.07"/>
    </filter>
    <clipPath id="sphereClip">
      <circle cx="995" cy="915" r="145"/>
    </clipPath>
  </defs>
  <rect width="{w}" height="{h}" fill="{BG}"/>
'''


def draw_node(x, y, col, label, r=17, sublabel=None, sub_dy=32, sub_pill=False):
    s = [
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="3" filter="url(#cardShadow)"/>',
        f'  <text x="{x:.1f}" y="{y+5:.1f}" text-anchor="middle" fill="#ffffff" font-size="14" font-weight="700">{label}</text>',
    ]
    if sublabel:
        if sub_pill:
            pw = max(56, len(sublabel) * 7.8)
            s.append(
                f'  <rect x="{x-pw/2:.1f}" y="{y+sub_dy-14:.1f}" width="{pw:.1f}" height="19" rx="5" fill="#ffffff" fill-opacity="0.92"/>'
            )
        s.append(
            f'  <text x="{x:.1f}" y="{y+sub_dy:.1f}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="12.5" font-weight="700">{sublabel}</text>'
        )
    return "\n".join(s) + "\n"


def draw_chain_edge(x1, y1, x2, y2, c_a, c_b, sw=7):
    return (
        f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{c_a}" stroke-width="{sw}" stroke-linecap="round"/>\n'
        f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{c_b}" stroke-width="{sw}" stroke-dasharray="10,10" stroke-linecap="round"/>\n'
    )


def draw_x_badge(x, y, r=14):
    d = r * 0.52
    return (
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="#dc2626" stroke="#ffffff" stroke-width="2.5" filter="url(#cardShadow)"/>\n'
        f'  <line x1="{x-d:.1f}" y1="{y-d:.1f}" x2="{x+d:.1f}" y2="{y+d:.1f}" stroke="#ffffff" stroke-width="3.2" stroke-linecap="round"/>\n'
        f'  <line x1="{x-d:.1f}" y1="{y+d:.1f}" x2="{x+d:.1f}" y2="{y-d:.1f}" stroke="#ffffff" stroke-width="3.2" stroke-linecap="round"/>\n'
    )


def draw_check_badge(x, y, r=13):
    return (
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="#059669" stroke="#ffffff" stroke-width="2.5" filter="url(#cardShadow)"/>\n'
        f'  <polyline points="{x-6:.1f},{y:.1f} {x-1.5:.1f},{y+5:.1f} {x+6.5:.1f},{y-5:.1f}" fill="none" stroke="#ffffff" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/>\n'
    )


def build_header_and_legend():
    s = ['  <!-- HEADER & LEGEND -->\n']
    s.append(f'  <text x="660" y="42" text-anchor="middle" fill="{TEXT_MAIN}" font-size="25" font-weight="800">Why a (0,1)-Kempe Chain and a (2,3)-Kempe Chain Can Never Cross (𝔽₂ Jordan Separation)</text>\n')
    s.append(f'  <text x="660" y="68" text-anchor="middle" fill="{TEXT_MUTED}" font-size="15">Four views of the same law: vertex collision in a plane graph, mod-2 face bits (c = 0 vs. c = 1), exterior ring chords, and the sphere S²</text>\n')
    s.append(f'  <rect x="40" y="84" width="1240" height="52" rx="12" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.5" filter="url(#cardShadow)"/>\n')
    s.append(draw_chain_edge(75, 110, 135, 110, C0, C1, sw=6))
    s.append(draw_node(75, 110, C0, "0", r=13))
    s.append(draw_node(135, 110, C1, "1", r=13))
    s.append(f'  <text x="158" y="115" fill="{TEXT_MAIN}" font-size="14" font-weight="700">(0,1)-Kempe Chain (The "Wall")</text>\n')
    s.append(draw_chain_edge(410, 110, 470, 110, C2, C3, sw=6))
    s.append(draw_node(410, 110, C2, "2", r=13))
    s.append(draw_node(470, 110, C3, "3", r=13))
    s.append(f'  <text x="493" y="115" fill="{TEXT_MAIN}" font-size="14" font-weight="700">(2,3)-Kempe Chain (Trying to Cross)</text>\n')
    s.append(f'  <rect x="775" y="95" width="76" height="30" rx="6" fill="{ZONE_0}" stroke="{ZONE_0_STROKE}" stroke-width="1.8"/>\n')
    s.append(f'  <text x="813" y="115" text-anchor="middle" fill="#92400e" font-size="13" font-weight="800">Face c = 0</text>\n')
    s.append(f'  <rect x="862" y="95" width="76" height="30" rx="6" fill="{ZONE_1}" stroke="{ZONE_1_STROKE}" stroke-width="1.8"/>\n')
    s.append(f'  <text x="900" y="115" text-anchor="middle" fill="#1e40af" font-size="13" font-weight="800">Face c = 1</text>\n')
    s.append(f'  <text x="950" y="115" fill="{TEXT_MAIN}" font-size="14" font-weight="700">= Mod-2 Zones</text>\n')
    s.append(draw_x_badge(1090, 110, r=12))
    s.append(f'  <text x="1110" y="115" fill="#b91c1c" font-size="14" font-weight="700">= Blocked Crossing</text>\n')
    return "".join(s)


def build_panel_1():
    s = ['  <!-- PANEL 1: Graph Vertex Collision -->\n']
    px, py, pw, ph = 40, 155, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">1. The Graph Picture: No "Overpasses" in a Planar Graph</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13.5">To get from Left to Right, a path must step on a vertex of the vertical wall.</text>\n')
    cx = px + 235
    s.append(f'  <rect x="{px+30}" y="{py+86}" width="205" height="310" rx="12" fill="{ZONE_0}" fill-opacity="0.55" stroke="{ZONE_0_STROKE}" stroke-dasharray="5,4"/>\n')
    s.append(f'  <text x="{px+115}" y="{py+110}" text-anchor="middle" fill="#92400e" font-size="13.5" font-weight="800">LEFT SIDE</text>\n')
    s.append(f'  <rect x="{px+235}" y="{py+86}" width="205" height="310" rx="12" fill="{ZONE_1}" fill-opacity="0.55" stroke="{ZONE_1_STROKE}" stroke-dasharray="5,4"/>\n')
    s.append(f'  <text x="{px+355}" y="{py+110}" text-anchor="middle" fill="#1e40af" font-size="13.5" font-weight="800">RIGHT SIDE</text>\n')
    v0, u1, z, u2, v2 = (cx, py + 115), (cx, py + 178), (cx, py + 241), (cx, py + 304), (cx, py + 367)
    for a, b in [(v0, u1), (u1, z), (z, u2), (u2, v2)]:
        s.append(draw_chain_edge(a[0], a[1], b[0], b[1], C0, C1, sw=8))
    v3, q1, v1 = (px + 72, py + 241), (px + 150, py + 241), (px + 392, py + 241)
    s.append(draw_chain_edge(v3[0], v3[1], q1[0], q1[1], C2, C3, sw=7))
    s.append(draw_chain_edge(q1[0], q1[1], z[0], z[1], C2, C3, sw=7))
    s.append(f'  <line x1="{z[0]}" y1="{z[1]}" x2="{v1[0]}" y2="{v1[1]}" stroke="#dc2626" stroke-width="4" stroke-dasharray="7,6"/>\n')
    s.append(draw_node(v0[0], v0[1], C0, "0", sublabel="v₀ (top)", sub_dy=-23, sub_pill=True))
    s.append(draw_node(u1[0], u1[1], C1, "1"))
    s.append(draw_node(u2[0], u2[1], C1, "1"))
    s.append(draw_node(v2[0], v2[1], C0, "0", sublabel="v₂ (bottom)", sub_dy=33, sub_pill=True))
    s.append(draw_node(v3[0], v3[1], C2, "2", sublabel="v₃ (start)", sub_dy=32))
    s.append(draw_node(q1[0], q1[1], C3, "3"))
    s.append(draw_node(v1[0], v1[1], C2, "2", sublabel="v₁ (target)", sub_dy=32))
    zx, zy, r = z[0], z[1], 22
    s.append(f'  <circle cx="{zx}" cy="{zy}" r="{r+7}" fill="none" stroke="#dc2626" stroke-width="3" stroke-dasharray="5,3"/>\n')
    s.append(f'  <path d="M {zx-r},{zy} A {r},{r} 0 0,1 {zx+r},{zy} Z" fill="{C0}" stroke="#ffffff" stroke-width="2.5"/>\n')
    s.append(f'  <path d="M {zx-r},{zy} A {r},{r} 0 0,0 {zx+r},{zy} Z" fill="{C2}" stroke="#ffffff" stroke-width="2.5"/>\n')
    s.append(f'  <text x="{zx}" y="{zy+6}" text-anchor="middle" fill="#ffffff" font-size="16" font-weight="900">z?</text>\n')
    bx, by, bw, bh = px + 452, py + 135, 138, 195
    s.append(f'  <path d="M {zx+22},{zy-18} Q {zx+105},{zy-65} {bx},{by+45}" fill="none" stroke="#dc2626" stroke-width="2.2" stroke-dasharray="4,3"/>\n')
    s.append(f'  <rect x="{bx}" y="{by}" width="{bw}" height="{bh}" rx="10" fill="#fef2f2" stroke="#dc2626" stroke-width="2"/>\n')
    s.append(f'  <text x="{bx+69}" y="{by+26}" text-anchor="middle" fill="#991b1b" font-size="14" font-weight="800">Shared Vertex z</text>\n')
    s.append(f'  <text x="{bx+69}" y="{by+52}" text-anchor="middle" fill="{C0}" font-size="12.5" font-weight="700">On (0,1)-Wall:</text>\n')
    s.append(f'  <text x="{bx+69}" y="{by+70}" text-anchor="middle" fill="{C0}" font-size="13" font-weight="800">color(z) ∈ {{0, 1}}</text>\n')
    s.append(f'  <text x="{bx+69}" y="{by+102}" text-anchor="middle" fill="{C2}" font-size="12.5" font-weight="700">On (2,3)-Walk:</text>\n')
    s.append(f'  <text x="{bx+69}" y="{by+120}" text-anchor="middle" fill="{C3}" font-size="13" font-weight="800">color(z) ∈ {{2, 3}}</text>\n')
    s.append(f'  <line x1="{bx+14}" y1="{by+136}" x2="{bx+bw-14}" y2="{by+136}" stroke="#fca5a5" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{bx+69}" y="{by+158}" text-anchor="middle" fill="#dc2626" font-size="13.5" font-weight="900">IMPOSSIBLE!</text>\n')
    s.append(f'  <text x="{bx+69}" y="{by+178}" text-anchor="middle" fill="#991b1b" font-size="12" font-weight="700">{{0,1}} ∩ {{2,3}} = ∅</text>\n')
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="12.5" font-weight="700">Takeaway: A (0,1)-chain is a solid wall that no (2,3)-chain can ever step across.</text>\n')
    return "".join(s)


def build_panel_2():
    s = ['  <!-- PANEL 2: F2 Face Potential Trick -->\n']
    px, py, pw, ph = 675, 155, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">2. The 𝔽₂ Face-Bit Proof: How Lean Tells "Inside" from "Outside"</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13.5">Closing the (0,1)-wall into a loop assigns every triangular face a bit c = 0 or c = 1 (mod 2).</text>\n')
    cx, cy = px + 260, py + 252
    v0, v2, v3, v1 = (cx, cy - 125), (cx, cy + 125), (cx - 175, cy), (cx + 125, cy)
    w_top, w_bot = (cx + 215, cy - 95), (cx + 215, cy + 95)

    def draw_tri(pts, fill, stroke):
        pstr = " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)
        return f'  <polygon points="{pstr}" fill="{fill}" stroke="{stroke}" stroke-width="2" stroke-linejoin="round"/>\n'

    for t in [[v0, (cx, cy), v3], [(cx, cy), v2, v3]]:
        s.append(draw_tri(t, ZONE_0, "#d97706"))
    for t in [[v0, (cx, cy), v1], [(cx, cy), v2, v1], [v0, w_top, v1], [v1, w_top, w_bot], [v1, w_bot, v2]]:
        s.append(draw_tri(t, ZONE_1, "#3b82f6"))
    for tx, ty in [(cx - 68, cy - 45), (cx - 68, cy + 52)]:
        s.append(f'  <rect x="{tx-26}" y="{ty-13}" width="52" height="24" rx="6" fill="#ffffff" fill-opacity="0.92" stroke="#d97706" stroke-width="1.5"/>\n')
        s.append(f'  <text x="{tx}" y="{ty+4}" text-anchor="middle" fill="#92400e" font-size="13" font-weight="800">c = 0</text>\n')
    for tx, ty in [(cx + 46, cy - 45), (cx + 46, cy + 52), (cx + 125, cy - 68), (cx + 178, cy + 4), (cx + 125, cy + 75)]:
        s.append(f'  <rect x="{tx-26}" y="{ty-13}" width="52" height="24" rx="6" fill="#ffffff" fill-opacity="0.92" stroke="#2563eb" stroke-width="1.5"/>\n')
        s.append(f'  <text x="{tx}" y="{ty+4}" text-anchor="middle" fill="#1e40af" font-size="13" font-weight="800">c = 1</text>\n')
    s.append(f'  <line x1="{cx}" y1="{cy}" x2="{v0[0]}" y2="{v0[1]}" stroke="#1e293b" stroke-width="5.5" stroke-dasharray="8,5"/>\n')
    s.append(f'  <line x1="{cx}" y1="{cy}" x2="{v2[0]}" y2="{v2[1]}" stroke="#1e293b" stroke-width="5.5" stroke-dasharray="8,5"/>\n')
    for a, b in [(v0, w_top), (w_top, w_bot), (w_bot, v2)]:
        s.append(draw_chain_edge(a[0], a[1], b[0], b[1], C0, C1, sw=8))
    for fy in [cy - 62, cy + 62]:
        s.append(f'  <path d="M {cx-22},{fy} L {cx+22},{fy}" stroke="#dc2626" stroke-width="3"/>\n')
        s.append(f'  <rect x="{cx-32}" y="{fy-11}" width="64" height="22" rx="11" fill="#dc2626" stroke="#ffffff" stroke-width="1.5"/>\n')
        s.append(f'  <text x="{cx}" y="{fy+4}" text-anchor="middle" fill="#ffffff" font-size="11.5" font-weight="800">0 ↔ 1 flip</text>\n')
    s.append(f'  <circle cx="{cx}" cy="{cy}" r="18" fill="#0f172a" stroke="#ffffff" stroke-width="3"/>\n')
    s.append(f'  <text x="{cx}" y="{cy+5}" text-anchor="middle" fill="#ffffff" font-size="14" font-weight="800">x</text>\n')
    s.append(draw_node(v0[0], v0[1], C0, "0", sublabel="v₀", sub_dy=-22))
    s.append(draw_node(w_top[0], w_top[1], C1, "1", sublabel="w₁", sub_dy=-22))
    s.append(draw_node(w_bot[0], w_bot[1], C0, "0", sublabel="w₂", sub_dy=32))
    s.append(draw_node(v2[0], v2[1], C1, "1", sublabel="v₂", sub_dy=32))
    s.append(draw_node(v3[0], v3[1], C2, "2", sublabel="v₃ (in c=0)", sub_dy=32, sub_pill=True))
    s.append(draw_node(v1[0], v1[1], C2, "2", sublabel="v₁ (in c=1)", sub_dy=33, sub_pill=True))
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="12.2" font-weight="700">Takeaway: Faces around v₁ have bit c = 1; faces around v₃ have c = 0. Bit only flips across the wall!</text>\n')
    return "".join(s)


def build_panel_3():
    s = ['  <!-- PANEL 3: Separating Ring & Catalan Chords -->\n']
    px, py, pw, ph = 40, 680, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">3. Around a Configuration Ring: Non-Crossing Catalan Matchings</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13.5">In the exterior graph G_ext outside a ring R, Kempe chains form non-crossing chords.</text>\n')
    cx, cy, R_out, R_in = px + 302, py + 245, 152, 64
    s.append(f'  <path d="M {cx},{cy-R_out} A {R_out},{R_out} 0 0,0 {cx},{cy+R_out} L {cx},{cy+R_in} A {R_in},{R_in} 0 0,1 {cx},{cy-R_in} Z" fill="{ZONE_0}" stroke="{ZONE_0_STROKE}" stroke-width="2"/>\n')
    s.append(f'  <path d="M {cx},{cy-R_out} A {R_out},{R_out} 0 0,1 {cx},{cy+R_out} L {cx},{cy+R_in} A {R_in},{R_in} 0 0,0 {cx},{cy-R_in} Z" fill="{ZONE_1}" stroke="{ZONE_1_STROKE}" stroke-width="2"/>\n')
    s.append(f'  <rect x="{px+24}" y="{py+82}" width="132" height="44" rx="8" fill="{ZONE_0}" stroke="{ZONE_0_STROKE}" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+90}" y="{py+101}" text-anchor="middle" fill="#92400e" font-size="12.5" font-weight="800">Left Exterior</text>\n')
    s.append(f'  <text x="{px+90}" y="{py+118}" text-anchor="middle" fill="#92400e" font-size="12" font-weight="700">Face bit c = 0</text>\n')
    s.append(f'  <rect x="{px+pw-156}" y="{py+82}" width="132" height="44" rx="8" fill="{ZONE_1}" stroke="{ZONE_1_STROKE}" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw-90}" y="{py+101}" text-anchor="middle" fill="#1e40af" font-size="12.5" font-weight="800">Right Exterior</text>\n')
    s.append(f'  <text x="{px+pw-90}" y="{py+118}" text-anchor="middle" fill="#1e40af" font-size="12" font-weight="700">Face bit c = 1</text>\n')
    s.append(f'  <circle cx="{cx}" cy="{cy}" r="{R_in}" fill="#1e293b" stroke="#475569" stroke-width="3" stroke-dasharray="6,4"/>\n')
    s.append(f'  <text x="{cx}" y="{cy-5}" text-anchor="middle" fill="#f8fafc" font-size="12.5" font-weight="800">Cut-Out</text>\n')
    s.append(f'  <text x="{cx}" y="{cy+12}" text-anchor="middle" fill="#94a3b8" font-size="11.5" font-weight="700">633 Config</text>\n')
    s.append(draw_chain_edge(cx, cy - R_in, cx, cy - R_out, C0, C1, sw=8))
    s.append(draw_chain_edge(cx, cy + R_in, cx, cy + R_out, C0, C1, sw=8))
    r_top, r_bot = (cx + R_in * 0.82, cy - R_in * 0.57), (cx + R_in * 0.82, cy + R_in * 0.57)
    s.append(f'  <path d="M {r_top[0]:.1f},{r_top[1]:.1f} Q {cx+136:.1f},{cy:.1f} {r_bot[0]:.1f},{r_bot[1]:.1f}" fill="none" stroke="{C2}" stroke-width="6.5" stroke-linecap="round"/>\n')
    s.append(f'  <path d="M {r_top[0]:.1f},{r_top[1]:.1f} Q {cx+136:.1f},{cy:.1f} {r_bot[0]:.1f},{r_bot[1]:.1f}" fill="none" stroke="{C3}" stroke-width="6.5" stroke-dasharray="8,8" stroke-linecap="round"/>\n')
    s.append(draw_check_badge(cx + 114, cy, r=12))
    l_top, l_bot = (cx - R_in * 0.82, cy - R_in * 0.57), (cx - R_in * 0.82, cy + R_in * 0.57)
    s.append(f'  <path d="M {l_top[0]:.1f},{l_top[1]:.1f} Q {cx-136:.1f},{cy:.1f} {l_bot[0]:.1f},{l_bot[1]:.1f}" fill="none" stroke="{C2}" stroke-width="6.5" stroke-linecap="round"/>\n')
    s.append(f'  <path d="M {l_top[0]:.1f},{l_top[1]:.1f} Q {cx-136:.1f},{cy:.1f} {l_bot[0]:.1f},{l_bot[1]:.1f}" fill="none" stroke="{C3}" stroke-width="6.5" stroke-dasharray="8,8" stroke-linecap="round"/>\n')
    s.append(draw_check_badge(cx - 114, cy, r=12))
    s.append(f'  <path d="M {l_top[0]:.1f},{l_top[1]:.1f} Q {cx:.1f},{cy-145:.1f} {r_top[0]:.1f},{r_top[1]:.1f}" fill="none" stroke="#dc2626" stroke-width="4" stroke-dasharray="7,5"/>\n')
    s.append(draw_x_badge(cx, cy - 108, r=13))
    for pt, col, lbl in [( (cx, cy - R_in), C0, "0"), ((cx, cy - R_out), C1, "1"), ((cx, cy + R_in), C1, "1"), ((cx, cy + R_out), C0, "0"),
                         (r_top, C2, "2"), (r_bot, C3, "3"), (l_top, C2, "2"), (l_bot, C3, "3")]:
        s.append(draw_node(pt[0], pt[1], col, lbl, r=15))
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="12.2" font-weight="700">Takeaway: Exterior (2,3)-chains can connect same-side ring vertices (✓), never opposite sides (✕).</text>\n')
    return "".join(s)


def build_panel_4():
    s = ['  <!-- PANEL 4: 2-Sphere S^2 Hemisphere Split -->\n']
    px, py, pw, ph = 675, 680, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">4. On the 2-Sphere S² (SphericalMap): Two Hemispheres</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13.5">Every closed (0,1)-cycle on a sphere divides the faces into North (c = 1) and South (c = 0).</text>\n')
    cx, cy, R = 995, 915, 145
    s.append('  <g clip-path="url(#sphereClip)">\n')
    s.append(f'    <rect x="{cx-R-10}" y="{cy-10}" width="{2*R+20}" height="{R+20}" fill="url(#southGrad)"/>\n')
    s.append(f'    <path d="M {cx-R},{cy} A {R},38 0 0,0 {cx+R},{cy} L {cx+R},{cy-R-10} L {cx-R},{cy-R-10} Z" fill="url(#northGrad)"/>\n')
    s.append('  </g>\n')
    s.append(f'  <circle cx="{cx}" cy="{cy}" r="{R}" fill="none" stroke="#475569" stroke-width="2.5"/>\n')
    s.append(f'  <path d="M {cx-R},{cy} A {R},38 0 0,1 {cx+R},{cy}" fill="none" stroke="{C0}" stroke-width="3.5" stroke-dasharray="6,6" opacity="0.5"/>\n')
    s.append(f'  <path d="M {cx-R},{cy} A {R},38 0 0,0 {cx+R},{cy}" fill="none" stroke="#ffffff" stroke-width="10" stroke-linecap="round"/>\n')
    s.append(f'  <path d="M {cx-R},{cy} A {R},38 0 0,0 {cx+R},{cy}" fill="none" stroke="{C0}" stroke-width="7" stroke-linecap="round"/>\n')
    s.append(f'  <path d="M {cx-R},{cy} A {R},38 0 0,0 {cx+R},{cy}" fill="none" stroke="{C1}" stroke-width="7" stroke-dasharray="11,11" stroke-linecap="round"/>\n')
    s.append(f'  <rect x="{cx-108}" y="{cy-116}" width="136" height="24" rx="6" fill="#ffffff" fill-opacity="0.92" stroke="#2563eb" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{cx-40}" y="{cy-99}" text-anchor="middle" fill="#1e40af" font-size="12.5" font-weight="800">North Zone: c = 1</text>\n')
    s.append(f'  <rect x="{cx-108}" y="{cy+92}" width="136" height="24" rx="6" fill="#ffffff" fill-opacity="0.92" stroke="#d97706" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{cx-40}" y="{cy+109}" text-anchor="middle" fill="#92400e" font-size="12.5" font-weight="800">South Zone: c = 0</text>\n')
    n_pt, s_pt = (cx + 55, cy - 74), (cx + 55, cy + 86)
    s.append(f'  <line x1="{n_pt[0]}" y1="{n_pt[1]}" x2="{s_pt[0]}" y2="{s_pt[1]}" stroke="#dc2626" stroke-width="4.5" stroke-dasharray="7,5"/>\n')
    s.append(draw_x_badge(cx + 55, cy + 32, r=13))
    for pt, col, lbl in [((cx - R, cy), C0, "0"), ((cx - 85, cy + 31), C1, "1"), ((cx, cy + 38), C0, "0"),
                         ((cx + 95, cy + 29), C1, "1"), ((cx + R, cy), C0, "0")]:
        s.append(draw_node(pt[0], pt[1], col, lbl, r=14))
    s.append(draw_node(n_pt[0], n_pt[1], C2, "2", r=15, sublabel="v₁", sub_dy=-21))
    s.append(draw_node(s_pt[0], s_pt[1], C3, "3", r=15, sublabel="v₃", sub_dy=30))
    s.append(f'  <rect x="{px+22}" y="{cy-26}" width="126" height="44" rx="8" fill="#eff6ff" stroke="#2563eb" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+85}" y="{cy-7}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="12" font-weight="800">Closed (0,1) Cycle</text>\n')
    s.append(f'  <text x="{px+85}" y="{cy+10}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.5" font-weight="700">(Equator Wall)</text>\n')
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="12.2" font-weight="700">Takeaway: On a sphere (H₁ = 0 over 𝔽₂), every closed (0,1)-loop separates c = 1 from c = 0.</text>\n')
    return "".join(s)


if __name__ == "__main__":
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    SVG_PATH.write_text(
        svg_header() + build_header_and_legend() + build_panel_1() + build_panel_2() + build_panel_3() + build_panel_4() + "</svg>\n",
        encoding="utf-8",
    )
```

---

## 7. Side-Question Deep Dive B: How Lean Proves $S_k = \text{All Valid Ring Colorings}$ (`(B &&& ctx.prop) == 0`) and Walks Any Coloring Back to $S_0$ in 7 Lines (`good_soundT`)

How does Lean prove that the safe set $S_k$ reaches **every** valid ring coloring (for all 249 D-reducible configurations), and how does that turn into a finite sequence of physical Kempe swaps on the real graph?

### 1. In Plain English
1. **Peeling off the "bad" colorings until zero are left (`runKempeLoop`):**
   Instead of tracking the safe colorings $S_k$ growing up, Lean starts with the bitmask `B` of all **"bad" ring colorings** (the ones that don't directly extend to the interior yet) and runs `runKempeLoop` to peel off every coloring that can be fixed in one more Kempe swap. For all 249 D-reducible configurations, Lean's kernel verifies `(B &&& ctx.prop) == 0`—meaning **zero bad colorings are left**, so every valid ring coloring is in the safe set `GoodT`.
2. **Walking back down to 0 swaps (`good_soundT`):**
   `good_soundT` is a 7-line proof by induction on how many swaps away a coloring is:
   - **Base case ($0$ swaps away):** If the current ring coloring is already in $S_0$ (`extendsQ = true`), we're done—paint the interior right now.
   - **Step case ($k$ swaps away):** If the current ring coloring is $k$ swaps away, there is a color pairing where, no matter how the exterior Kempe chains are wired up, **one physical Kempe swap** moves us to a coloring that is $k - 1$ swaps away. Repeat that $k$ times until you hit the base case ($0$ swaps) and paint the interior.

### 2. The Exact 3 Lean Theorems in the Codebase

#### Step 1: The Bitmask Loop (`runKempeLoop` in [`PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean#L3032-L3039))
- `ctx.prop` is the bitmask of **all** valid canonical ring colorings $\mathcal{C}_r$.
- `initG0` is the bitmask $S_0$ of ring colorings synthesized from `seedK3` that immediately extend to the configuration's interior with 0 swaps.
- `initB := ctx.prop &&& (ctx.prop ^^^ initG0)` is the initial "Bad" bitmask $B_0 = \mathcal{C}_r \setminus S_0$ ([`PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean#L3678-L3681)).
- Each round `Bnext := kempeStep ctx B` clears every bit in `B` that can be flipped out of `B` across every Catalan matching in one of the 3 color pairings:
  ```lean
  def runKempeLoop (ctx : RingCtx) (target : Nat) : Nat → Nat → Bool
    | 0, B => (B &&& target) == 0
    | fuel + 1, B =>
        if (B &&& target) == 0 then true
        else
          let Bnext := kempeStep ctx B
          if Bnext == B then false
          else runKempeLoop ctx target fuel Bnext
  ```
- When `(B &&& ctx.prop) == 0` evaluates to `true` (certified by `decide +kernel` in `PureCerts00..63.lean`), $B_k = \emptyset$, which means $S_k = \mathcal{C}_r$.
- *(For the 384 C-reducible configurations, `target` is the contractive image bitmask `evalMarkedWordMask`, certifying that every coloring of the contracted graph lies in $S_k$.)*

#### Step 2: Bridging `(B &&& ctx.prop) == 0` to `DCheck.GoodT` ([`PureTangleSoundness.lean`](FourColor/Tangles/PureTangleSoundness.lean#L9006-L9071))
`pure_linearD_good`, `pure_bowtieD_good`, and `pure_wheelD_good` apply `runKempeLoop_sound` to prove:
```lean
∀ k, k ∈ DCheck.ringColourings cf.to18.r →
  DCheck.GoodT (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) k
```

#### Step 3: The 7-Line Induction Walking `GoodT` Down to $S_0$ ([`DCheckSound.lean`](FourColor/Reducibility/DCheckSound.lean#L26-L50))
```lean
inductive GoodT (mt : Array (Array (Array Nat))) (cf : Conf) : Nat → Prop
  | base (k : Nat) : extendsQ cf k = true → GoodT mt cf k
  | step (k th : Nat) : 1 ≤ th → th ≤ 3 → (transitions cf.r k th).size ≠ 0 →
      (w : Array Nat → Nat) → (∀ lab ∈ mt[(transitions cf.r k th).size / 2]!, 0 < w lab) →
      (∀ lab ∈ mt[(transitions cf.r k th).size / 2]!,
        GoodT mt cf (canon cf.r (k ^^^ flipMask cf.r k th lab (w lab)))) →
      GoodT mt cf k

theorem good_soundT (mt : Array (Array (Array Nat))) (cf : Conf) (P : Nat → Prop)
    (hcanon : ∀ k, P k → P (canon cf.r k)) (hK : KempeMatchingT mt cf P) :
    ∀ k, GoodT mt cf k → P k → ∃ k', P k' ∧ extendsQ cf k' = true := by
  intro k hk
  induction hk with
  | base k h => exact fun hP => ⟨k, hP, h⟩
  | step k th h1 h3 hT w _ _ ih =>
    intro hP
    obtain ⟨lab, hlab, hflip⟩ := hK k th hP h1 h3 hT
    exact ih lab hlab (hcanon _ (hflip (w lab)))
```
Here `P k` is the predicate *"ring coloring `k` is induced by a valid 4-coloring of the actual exterior graph $G_{\text{ext}}$"*. Each recursive step `ih lab hlab (hcanon _ (hflip (w lab)))` performs **one physical Kempe swap** on $G_{\text{ext}}$ until it reaches `| base`, returning a valid exterior 4-coloring `k'` (`P k'`) with `extendsQ cf k' = true`.

---

## 8. Side-Question Deep Dive C: Why the $d \ge 15$ Discharging Cutoff (`KarpPure66.lean`) Is 100% Rock Solid

How can a finite check on $5^5 = 3,125$ patterns in [`KarpPure66.lean`](FourColor/Discharging/KarpPure66.lean) rigorously eliminate **infinitely many** high vertex degrees ($d = 15, 16, 17, \dots, \infty$)?

### Link 1: Skew-Symmetric Kirchhoff Conservation Forces a Vertex with $c_{\text{final}}(v) > 0$
- In [`SphericalKirchhoffKarp.lean`](FourColor/Discharging/SphericalKirchhoffKarp.lean#L59-L75) (`spherical_kirchhoff_exists_pos_discharged_vertex`), every vertex $v$ starts with Euler curvature charge $c_0(v) = 10(6 - \deg v)$. By Euler's formula ([`EulerSharp.lean`](SimpleGraph/PlaneMap/EulerSharp.lean)), $\sum_v c_0(v) = +120$.
- Because the transfer on opposite darts sums to zero ($\varphi(d^{\text{sym}}) + \varphi(d) = 0$), total net transfer vanishes ($\sum_v \text{dartNet}(v) = 0$).
- Therefore, $\sum_v c_{\text{final}}(v) = +120 > 0$, forcing **at least one vertex $v_0$** in the triangulation to satisfy:
  $$0 \;<\; 10(6 - \deg v_0) + \text{dartNet } T'\;(\varphi_{66}\;T')\;v_0.$$

### Link 2: Why a Vertex of Degree $d \ge 9$ Never Sends Charge Out, and Each Spoke Only Sees a Finite Window
- Every rule in our 66-rule table (`rules66` in [`DischargingData633.lean`](FourColor/Discharging/DischargingData633.lean), generated from 35 mirror-paired schemas) only sends positive charge *from* a sender of degree $\le 8$.
- In [`DischargingSoundness.lean`](FourColor/Discharging/DischargingSoundness.lean#L313-L319), Lean proves `outTransfer_eq_zero_of_deg_gt_8`: if $v$ has degree $d \ge 9$, $v$ sends $0$ charge out along its outgoing darts, so its net transfer is purely the sum of what flows **in** along its $d$ incoming spoke darts `dartW T' D0 i` ($i = 0, \dots, d - 1$):
  $$\text{dartNet } T'\;(\varphi_{66}\;T')\;v \;=\; \sum_{i=0}^{d-1} \text{outTransfer } T'\;(\text{dartW } T'\;D_0\;i).$$
- Whether $v$ has degree $15$ or degree $1,000,000$, the rules in `rules66` that can fire along **one single spoke $i$** only inspect:
  1. The **5 consecutive 1-ring neighbor degrees** $(l_0, l_1, l_2, l_3, l_4)$ around spoke $i$, and
  2. The **outer 2-ball vertices** (`vc`) attached to that spoke wedge, where all rule conditions clamp degrees into $\{5, 6, 7, 8, \ge 9\}$.

### Link 3: `KarpPure66.lean` Exhaustively Branches Over Both the $5^5 = 3,125$ 1-Ring Windows AND All Outer 2-Ball Variables
- In [`KarpPure66.lean`](FourColor/Discharging/KarpPure66.lean#L38-L100), `checkKarpPure` loops over all $5^5 = 3,125$ 5-tuples of clamped 1-ring degrees $(a, b, c, dd, e)$ around a spoke entering a $d \ge 9$ hub.
- For each 5-tuple, `buildPosSectorFast` collects all rules in `rules66` compatible with those 5 rim degrees, `collectVarsFast` gathers **every outer 2-ball variable `vc`** referenced by those surviving rules, and `exceedsCapFast` ([`KarpPure66.lean`](FourColor/Discharging/KarpPure66.lean#L38-L47)) **exhaustively branches over all 5 values $\{5, 6, 7, 8, 9\}$ for every outer 2-ball variable `vc`**.
- Lean's pure kernel certifies (`karp_pure_kernel_ok : checkKarpPure rules66.toList = true := by decide +kernel`) that under **every possible 2-ball degree assignment**, the total weight of simultaneously firing rules on spoke $i$ never exceeds the closed-form 3-gram ceiling `cpVal a b c dd e` ([`SphericalKirchhoffKarp.lean`](FourColor/Discharging/SphericalKirchhoffKarp.lean#L91-L105)), which satisfies:
  $$\text{cpVal}(a, b, c, dd, e) \;\le\; 6 \qquad (\text{theorem \texttt{cpVal\_le\_six}}).$$

### Link 4: The Formal Bridge in `DischargingSoundness.lean` Eliminating All $d \ge 15$
- In [`DischargingSoundness.lean`](FourColor/Discharging/DischargingSoundness.lean#L137-L260), `exceedsCapFast_false_le` and `sector_bound_gen` prove by structural induction on the variable list `vars` that `karp_pure_kernel_ok` implies the per-spoke bound for **any real 2-ball vertex degree assignment** (`T'.assignOf`) on an actual `SphericalMap`:
  $$\text{outTransfer } T'\;(\text{dartW } T'\;D_0\;i) \;\le\; \text{cpVal}(L_{i-2}, L_{i-1}, L_i, L_{i+1}, L_{i+2}) \;\le\; 6.$$
- Then [`dartNet_le_cycSum_and_deg_le_14`](FourColor/Discharging/DischargingSoundness.lean#L303-L428) sums that inequality over all $d$ spokes around $v = D_0.\text{fst}$:
  $$\text{dartNet } T'\;(\varphi_{66}\;T')\;v \;\le\; \sum_{j=0}^{d-1} \text{cpVal}(L_j, L_{j+1}, L_{j+2}, L_{j+3}, L_{j+4}) \;\le\; 6d.$$
- Adding the initial Euler charge $10(6 - d)$ yields:
  $$c_{\text{final}}(v) \;=\; 10(6 - d) + \text{dartNet } T'\;(\varphi_{66}\;T')\;v \;\le\; 10(6 - d) + 6d \;=\; 60 - 4d.$$
- For **every $d \ge 15$**, $60 - 4d \le 0$ (`karp_tail_eliminates_deg_ge_15`), contradicting $c_{\text{final}}(v) > 0$. Thus Lean proves deductively (`have hd14 : d ≤ 14` at line 422) that **any vertex with positive final charge satisfies $5 \le d \le 14$**.

---

## 9. Side-Question Deep Dive D: Inside the `[5..9]^{5d}` Single-Root 2-Ball Trees and Why Fixing 2-Ball Vertex Degrees Automatically Determines the Local Triangles (`5 ≤ d ≤ 14`)

Once $d \ge 15$ is eliminated, how do the 1-root branch-and-bound trees (`57` `Damped*` shards, `439,558` leaves) cover all possible 2-ball neighborhoods for $5 \le d \le 14$, and **why does pinning down vertex degrees in a 2-ball automatically determine the local triangles and match one of the 633 configurations**?

### 1. The Rigid `1 + 5d` Coordinate Grid of a 2-Ball in Any Triangulation
Because our map $T$ is a **triangulation** (every face is a 3-cycle, and every vertex's neighbors form a closed wheel of triangles), the 2-ball around a central hub vertex $v$ of degree $d$ has a rigid coordinate grid of $1 + 5d$ slots (`hv ∈ {0 .. 5d}` in [`EmbWitnessPure.lean`](FourColor/Immersion/EmbWitnessPure.lean#L40-L76)):

1. **Slot `0` (The Hub $v$):** Has degree $d$, surrounded by a wheel of $d$ triangles and $d$ spoke neighbors $u_0, u_1, \dots, u_{d-1}$ in cyclic order.
2. **Slots `1 .. d` (The 1-Ring Spokes $u_0, \dots, u_{d-1}$):** Consecutive neighbors $u_i$ and $u_{i+1}$ are joined by a rim edge $(u_i, u_{i+1})$.
3. **Slots `d+1 .. 2d` (The $d$ Outer "Hats" $h_0, \dots, h_{d-1}$):** Because every face is a triangle, each rim edge $(u_i, u_{i+1})$—which has triangle $(v, u_i, u_{i+1})$ on its inside—**must** have a unique third vertex $h_i$ on its outside forming the outer "hat" triangle $(u_i, u_{i+1}, h_i)$.
4. **Slots `2d+1 .. 5d` (The Outer "Fan" Vertices $f_{i,1}, f_{i,2}, f_{i,3}$ around each $u_i$):**
   Look at the cyclic neighbor wheel around a single 1-ring vertex $u_i$. Four of its neighbors are already fixed by the triangles around $v$:
   $$(u_{i+1} \;\to\; v \;\to\; u_{i-1} \;\to\; h_{i-1} \;\to\; \underbrace{\quad ?? \quad}_{\text{outer fan of } u_i} \;\to\; h_i \;\to\; u_{i+1}).$$
   How many outer fan vertices sit in that `??` gap between hat $h_{i-1}$ and hat $h_i$? **That depends ONLY on the degree of $u_i$!**
   - If $\deg(u_i) = 5$: there are **$0$** fan vertices in the gap ($h_{i-1}$ is connected directly to $h_i$ by an edge!).
   - If $\deg(u_i) = 6$: there is **exactly $1$** fan vertex $f_{i,1}$ in the gap, forming triangles with $h_{i-1}$, $u_i$, and $h_i$.
   - If $\deg(u_i) = 7$: there are **exactly $2$** fan vertices $f_{i,1}, f_{i,2}$ in the gap.
   - If $\deg(u_i) = 8$: there are **exactly $3$** fan vertices $f_{i,1}, f_{i,2}, f_{i,3}$ in the gap.

**The Key Geometric Fact:** In a triangulation, **once you know the degrees of the 1-ring neighbors $u_i$, the exact cyclic neighbor list (`rfRowPure` in [`EmbWitnessPure.lean`](FourColor/Immersion/EmbWitnessPure.lean#L40-L76)) of every vertex in the 2-ball around $v$ is completely determined!**

### 2. Why We Use a Single-Root Interval-Splitting Tree Instead of Listing $5^{5d}$ Tuples
- None of our 35 discharging schemas or 633 configurations ever distinguish between degree $9, 10, 11,$ or $100$ on a neighbor—every slot's degree is clamped into the 5 buckets `[5..9]` (`5, 6, 7, 8,` or `≥ 9`).
- At the start of the proof for degree $d$, we know nothing about the `5d` neighbor slots around $v$ except that each slot lies in the interval `[5, 9]`. That single unconstrained box **`[5..9]^{5d}`** (`[(5, 9), (5, 9), ..., (5, 9)]` of length `5d`) is the **single root** of the tree for degree $d$: every possible degree-$d$ vertex in every triangulation in the universe sits inside that root box.
- Because $5^{5d}$ is astronomical (for $d = 10$, $5^{50} \approx 8.8 \times 10^{34}$), we use a binary interval-splitting decision tree (`inductive B2Node` in [`DampedB2Core.lean`](FourColor/Discharging/DampedB2Core.lean#L36-L41)):
  - **`B2Node.S x mid loTree hiTree`:** Picks one 2-ball coordinate `x ∈ {0 .. 5d - 1}` whose allowed degree interval `[blo, bhi]` is still wide, and splits it into two child boxes: `[blo, mid]` (`loTree`) and `[mid + 1, bhi]` (`hiTree`).

### 3. How Every Branch Closes at One of the 4 Leaf Types (`.Z`, `.E`, `.C`, `.G`)
Across all 10 degrees $d \in \{5, \dots, 14\}$ (`DampedDeg05.lean` .. `DampedDeg14.lean`, `439,558` total leaves), every branch terminates at one of four leaf constructors verified by `by decide +kernel`:

1. **`.Z` — Charge Damped to $\le 0$ ([`DampedB2Core.lean`](FourColor/Discharging/DampedB2Core.lean#L338-L348)):**
   - Even when most outer 2-ball slots in `box` are still wide open (`[5, 9]`), Lean computes a rigorous upper bound on $v$'s final charge:
     $$\text{UpperBound}(v, \text{box}) \;=\; 10(6 - d) \;+\; \text{MaxPossibleIncoming}(\text{box}) \;-\; \text{ForcedOutgoing}(\text{box}).$$
   - Here `MaxPossibleIncoming(box)` groups conflicting incoming rules into **mutually exclusive cliques** (`buildMutexCliques`: e.g., a spoke cannot simultaneously have degree 5 and degree 6), taking only the heaviest rule from each clique still compatible with `box`, while `ForcedOutgoing(box)` sums outgoing rules whose conditions are already guaranteed by `box`.
   - The moment $\text{UpperBound}(v, \text{box}) \le 0$, **no graph in that entire sub-box can ever have positive final charge**—pruning all $5^{\text{remaining slots}}$ combinations in a single `.Z` leaf!
2. **`.E eid` — Reducible Configuration Match (`eid` among `4,941` embeddings, [`DampedB2Core.lean`](FourColor/Discharging/DampedB2Core.lean#L403-L404)):**
   - Whenever the charge upper bound remains $> 0$, the leaf points to an explicit embedding record `ec : EmbCert` (specifying a configuration `ec.cfgId ∈ {0..632}` and the list `ec.phi` of $m$ 2-ball slot IDs forming its interior), and Lean's pure kernel checks **two** facts:
     1. **Dart-for-Dart Subgraph & Ring Isomorphism (`verifyEmbPure` in [`EmbWitnessPure.lean`](FourColor/Immersion/EmbWitnessPure.lean#L105-L164)):** Walks around the 2-ball neighbor wheel `rfRowPure` of each interior slot `ec.phi[a]` (`a = 0 .. m-1`) and verifies that every interior dart lands on `ec.phi[b]` and every boundary spoke lands on the outer ring slot `rhoLookup t`, returning the list `reqs` of exact degree requirements `(vc, degReq)` for all $m$ interior vertices.
     2. **Every Required Interior Degree Is Forced by the Branch (`condForced` in [`DampedB2Core.lean`](FourColor/Discharging/DampedB2Core.lean#L101-L105)):**
        ```lean
        | .E eid => Nat.blt eid embCount && condForced box (lookupTrie [] embTree embHalves eid)
        ```
        `condForced` verifies that for every `(vc, degReq) ∈ reqs`, the current branch's interval `[blo, bhi]` in `box` is already narrowed inside `[degReq, degReq]` (`blo = bhi = degReq`)!
3. **`.C s isRev` / `.G gid rot isRev` — Dihedral Rotation & Mirror Symmetry Jumps (`6,245` shared gauge checkpoints):**
   - Rotating or reflecting the $d$ spokes around $v$ preserves the geometry of the 2-ball, so branches that are dihedral images of an already-certified canonical link word or shared gauge checkpoint `gid` jump directly to that verified checkpoint without duplicating the subtree.
4. **Local-to-Global 2-Ball Immersion Rigidity ([`Window2BallRigidity.lean`](FourColor/Immersion/Window2BallRigidity.lean) & [`EmbWitnessToRotOcc.lean`](FourColor/Immersion/EmbWitnessToRotOcc.lean)):**
   - Finally, `hasRotOcc_of_verifyEmbPure` proves that in any internally 6-connected triangulation (no separating 3-, 4-, or 5-cycles), the local 2-ball walk coordinates verified by `verifyEmbPure` cannot wrap around or collide in the global sphere—guaranteeing a true embedded occurrence (`HasRotOcc`) of configuration `ec.cfgId` in the global map.

---

## 10. Appendix: Python Generator Scripts for the 4 Coloring Slides & Part B Proof Blocks SVG

### A. Slide 1 Generator ([`docs/navigator/color_slide1_easy_reductions.svg`](docs/navigator/color_slide1_easy_reductions.svg))

```python
import math
from pathlib import Path

OUT_DIR = Path("/Users/fulkanjou/GraphColour/docs/navigator")
SVG_PATH = OUT_DIR / "color_slide1_easy_reductions.svg"

C0 = "#1d4ed8"       # Blue
C1 = "#dc2626"       # Red
C2 = "#d97706"       # Amber
C3 = "#059669"       # Green
DARK = "#1e293b"     # Uncolored vertex
PURPLE = "#7c3aed"   # Separating cycle

ZONE_0 = "#fef3c7"
ZONE_0_STROKE = "#d97706"
ZONE_1 = "#dbeafe"
ZONE_1_STROKE = "#2563eb"
ZONE_G = "#dcfce7"
ZONE_G_STROKE = "#059669"
ZONE_P = "#f3e8ff"
ZONE_P_STROKE = "#7c3aed"
ZONE_R = "#fef2f2"
ZONE_R_STROKE = "#dc2626"

BG = "#f8fafc"
CARD_BG = "#ffffff"
CARD_BORDER = "#cbd5e1"
TEXT_MAIN = "#0f172a"
TEXT_MUTED = "#475569"
FONT = "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"


def svg_header(w=1320, h=1320):
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{FONT}">
  <defs>
    <filter id="cardShadow" x="-5%" y="-5%" width="110%" height="110%">
      <feDropShadow dx="0" dy="3" stdDeviation="5" flood-color="#0f172a" flood-opacity="0.07"/>
    </filter>
    <marker id="arrowBlue" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2563eb"/>
    </marker>
    <marker id="arrowRed" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#dc2626"/>
    </marker>
    <marker id="arrowGreen" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#059669"/>
    </marker>
    <marker id="arrowPurple" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7c3aed"/>
    </marker>
  </defs>
  <rect width="{w}" height="{h}" fill="{BG}"/>
'''


def draw_node(x, y, col, label, r=18, font_size=14):
    return (
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="3" filter="url(#cardShadow)"/>\n'
        f'  <text x="{x:.1f}" y="{y+5:.1f}" text-anchor="middle" fill="#ffffff" font-size="{font_size}" font-weight="800">{label}</text>\n'
    )


def math_pill(x, y, w, h, text, bg="#f1f5f9", stroke="#cbd5e1", tc="#0f172a", fs=14):
    return (
        f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="10" fill="{bg}" stroke="{stroke}" stroke-width="1.6"/>\n'
        f'  <text x="{x+w/2:.1f}" y="{y+h/2+5:.1f}" text-anchor="middle" fill="{tc}" font-size="{fs}" font-weight="800">{text}</text>\n'
    )


def build_header_and_legend():
    s = ['  <!-- HEADER & LEGEND -->\n']
    s.append(f'  <text x="660" y="48" text-anchor="middle" fill="{TEXT_MAIN}" font-size="26" font-weight="800">Slide 1 (Pass 1A — Shrink): Triangulation &amp; Easy Reductions</text>\n')

    s.append(f'  <rect x="40" y="74" width="1240" height="52" rx="12" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.5" filter="url(#cardShadow)"/>\n')

    s.append(draw_node(85, 100, DARK, "v", r=14, font_size=13))
    s.append(f'  <text x="110" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">Graph Vertex</text>\n')

    s.append(f'  <line x1="270" y1="100" x2="335" y2="100" stroke="#059669" stroke-width="4.5" stroke-dasharray="7,4"/>\n')
    s.append(f'  <text x="350" y="105" fill="#065f46" font-size="14" font-weight="700">Added Chord (G ≤ T)</text>\n')

    s.append(draw_node(565, 100, C1, "x", r=14, font_size=13))
    s.append(f'  <text x="590" y="105" fill="#991b1b" font-size="14" font-weight="700">Pluck deg(x) ≤ 4</text>\n')

    s.append(f'  <rect x="780" y="86" width="110" height="28" rx="7" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="2" stroke-dasharray="5,3"/>\n')
    s.append(f'  <text x="835" y="105" text-anchor="middle" fill="#5b21b6" font-size="13" font-weight="800">Cycle C (3..5)</text>\n')
    s.append(f'  <text x="905" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">Slice Separating Cycle</text>\n')

    s.append(f'  <rect x="1110" y="86" width="145" height="28" rx="7" fill="{ZONE_G}" stroke="#059669" stroke-width="1.8"/>\n')
    s.append(f'  <text x="1182.5" y="105" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">Goal: Internally6</text>\n')

    return "".join(s)


def build_panel_1():
    """Panel 1: Triangulate Faces (G <= T)."""
    s = ['  <!-- PANEL 1: Triangulate Faces -->\n']
    px, py, pw, ph = 40, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">1. Triangulate Faces</text>\n')
    s.append(math_pill(px + 355, py + 16, 222, 34, "G ≤ T   (All Faces = K₃)", ZONE_G, "#059669", "#065f46", 13.5))

    # Left: Pentagon face (len 5)
    cx1, cy1 = px + 148, py + 265
    R_p = 104
    p1 = []
    for k in range(5):
        ang = -math.pi / 2 + k * 2 * math.pi / 5
        p1.append((cx1 + R_p * math.cos(ang), cy1 + R_p * math.sin(ang)))
    s.append(f'  <polygon points="{" ".join(f"{x:.1f},{y:.1f}" for x,y in p1)}" fill="{ZONE_0}" stroke="#d97706" stroke-width="3"/>\n')
    s.append(f'  <text x="{cx1}" y="{cy1+6}" text-anchor="middle" fill="#92400e" font-size="16" font-weight="800">Face len ≥ 4</text>\n')
    for k, pt in enumerate(p1):
        s.append(draw_node(pt[0], pt[1], DARK, f"v{k}", r=17))
    s.append(f'  <text x="{cx1}" y="{cy1+145}" text-anchor="middle" fill="#92400e" font-size="15" font-weight="800">G  (5-Cycle Face)</text>\n')

    # Center Arrow
    s.append(f'  <line x1="{px+268}" y1="{cy1}" x2="{px+332}" y2="{cy1}" stroke="#059669" stroke-width="4.5" marker-end="url(#arrowGreen)"/>\n')
    s.append(f'  <text x="{px+300}" y="{cy1-14}" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">+chords</text>\n')

    # Right: Triangulated Pentagon (3 K3 faces)
    cx2, cy2 = px + 455, py + 265
    p2 = []
    for k in range(5):
        ang = -math.pi / 2 + k * 2 * math.pi / 5
        p2.append((cx2 + R_p * math.cos(ang), cy2 + R_p * math.sin(ang)))
    s.append(f'  <polygon points="{" ".join(f"{x:.1f},{y:.1f}" for x,y in p2)}" fill="{ZONE_G}" stroke="#059669" stroke-width="3"/>\n')
    s.append(f'  <line x1="{p2[0][0]:.1f}" y1="{p2[0][1]:.1f}" x2="{p2[2][0]:.1f}" y2="{p2[2][1]:.1f}" stroke="#059669" stroke-width="4.5" stroke-dasharray="8,5"/>\n')
    s.append(f'  <line x1="{p2[0][0]:.1f}" y1="{p2[0][1]:.1f}" x2="{p2[3][0]:.1f}" y2="{p2[3][1]:.1f}" stroke="#059669" stroke-width="4.5" stroke-dasharray="8,5"/>\n')
    # K3 labels in the 3 triangles
    s.append(f'  <text x="{cx2-48}" y="{cy2-5}" text-anchor="middle" fill="#065f46" font-size="14" font-weight="900">K₃</text>\n')
    s.append(f'  <text x="{cx2}" y="{cy2+35}" text-anchor="middle" fill="#065f46" font-size="14" font-weight="900">K₃</text>\n')
    s.append(f'  <text x="{cx2+48}" y="{cy2-5}" text-anchor="middle" fill="#065f46" font-size="14" font-weight="900">K₃</text>\n')
    for k, pt in enumerate(p2):
        s.append(draw_node(pt[0], pt[1], DARK, f"v{k}", r=17))
    s.append(f'  <text x="{cx2}" y="{cy2+145}" text-anchor="middle" fill="#065f46" font-size="15" font-weight="800">T  (3F = 2E)</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "T.Colorable 4   ⇒   G.Colorable 4", "#f8fafc", "#cbd5e1", TEXT_MAIN, 15))
    return "".join(s)


def build_panel_2():
    """Panel 2: Rule 1A — Pluck deg(x) <= 3."""
    s = ['  <!-- PANEL 2: Pluck deg <= 3 -->\n']
    px, py, pw, ph = 675, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">2. Rule 1A: Pluck deg(x) ≤ 3</text>\n')
    s.append(math_pill(px + 375, py + 16, 202, 34, "|V′| = |V| − 1   (0 Swaps)", ZONE_R, "#dc2626", "#991b1b", 13.5))

    # Left: 3-wheel around x
    cx1, cy1 = px + 148, py + 280
    u0, u1, u2 = (cx1, cy1 - 108), (cx1 + 100, cy1 + 68), (cx1 - 100, cy1 + 68)
    s.append(f'  <polygon points="{u0[0]},{u0[1]} {u1[0]},{u1[1]} {u2[0]},{u2[1]}" fill="{ZONE_R}" stroke="#64748b" stroke-width="3"/>\n')
    for pt in [u0, u1, u2]:
        s.append(f'  <line x1="{cx1}" y1="{cy1}" x2="{pt[0]}" y2="{pt[1]}" stroke="#dc2626" stroke-width="3" stroke-dasharray="6,4"/>\n')
    for pt, lbl in [(u0, "u₀"), (u1, "u₁"), (u2, "u₂")]:
        s.append(draw_node(pt[0], pt[1], DARK, lbl, r=18))
    s.append(f'  <circle cx="{cx1}" cy="{cy1}" r="28" fill="none" stroke="#dc2626" stroke-width="3" stroke-dasharray="5,3"/>\n')
    s.append(draw_node(cx1, cy1, C1, "x", r=20, font_size=15))
    s.append(f'  <text x="{cx1}" y="{cy1+130}" text-anchor="middle" fill="#991b1b" font-size="15" font-weight="800">deg(x) = 3</text>\n')

    # Center Arrow
    s.append(f'  <line x1="{px+268}" y1="{cy1}" x2="{px+332}" y2="{cy1}" stroke="#dc2626" stroke-width="4.5" marker-end="url(#arrowRed)"/>\n')
    s.append(f'  <text x="{px+300}" y="{cy1-14}" text-anchor="middle" fill="#991b1b" font-size="13" font-weight="800">−x</text>\n')

    # Right: Single K3 face (u0, u1, u2)
    cx2, cy2 = px + 455, py + 280
    v0, v1, v2 = (cx2, cy2 - 108), (cx2 + 100, cy2 + 68), (cx2 - 100, cy2 + 68)
    s.append(f'  <polygon points="{v0[0]},{v0[1]} {v1[0]},{v1[1]} {v2[0]},{v2[1]}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="3"/>\n')
    s.append(f'  <text x="{cx2}" y="{cy2+12}" text-anchor="middle" fill="#1e40af" font-size="18" font-weight="900">K₃ Face</text>\n')
    for pt, lbl in [(v0, "u₀"), (v1, "u₁"), (v2, "u₂")]:
        s.append(draw_node(pt[0], pt[1], DARK, lbl, r=18))
    s.append(f'  <text x="{cx2}" y="{cy2+130}" text-anchor="middle" fill="#1e40af" font-size="15" font-weight="800">|V′| = |V| − 1</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "|N(x)| ≤ 3   ⇒   ∃ Free Color c ∈ Fin 4 \\ c(N(x))", "#f8fafc", "#cbd5e1", TEXT_MAIN, 15))
    return "".join(s)


def build_panel_3():
    """Panel 3: Rule 1B — Pluck deg(x) = 4 & Re-Triangulate."""
    s = ['  <!-- PANEL 3: Pluck deg = 4 -->\n']
    px, py, pw, ph = 40, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">3. Rule 1B: Pluck deg(x) = 4</text>\n')
    s.append(math_pill(px + 365, py + 16, 212, 34, "|V′| = |V| − 1   (≤ 1 Swap)", ZONE_0, "#d97706", "#92400e", 13.5))

    # Left: 4-wheel around x
    cx1, cy1 = px + 148, py + 265
    R_w = 98
    u0, u1, u2, u3 = (cx1, cy1 - R_w), (cx1 + R_w, cy1), (cx1, cy1 + R_w), (cx1 - R_w, cy1)
    s.append(f'  <polygon points="{u0[0]},{u0[1]} {u1[0]},{u1[1]} {u2[0]},{u2[1]} {u3[0]},{u3[1]}" fill="{ZONE_R}" stroke="#64748b" stroke-width="3"/>\n')
    for pt in [u0, u1, u2, u3]:
        s.append(f'  <line x1="{cx1}" y1="{cy1}" x2="{pt[0]}" y2="{pt[1]}" stroke="#dc2626" stroke-width="3" stroke-dasharray="6,4"/>\n')
    for pt, lbl in [(u0, "u₀"), (u1, "u₁"), (u2, "u₂"), (u3, "u₃")]:
        s.append(draw_node(pt[0], pt[1], DARK, lbl, r=18))
    s.append(f'  <circle cx="{cx1}" cy="{cy1}" r="28" fill="none" stroke="#dc2626" stroke-width="3" stroke-dasharray="5,3"/>\n')
    s.append(draw_node(cx1, cy1, C1, "x", r=20, font_size=15))
    s.append(f'  <text x="{cx1}" y="{cy1+145}" text-anchor="middle" fill="#991b1b" font-size="15" font-weight="800">4-Wheel Around x</text>\n')

    # Center Arrow
    s.append(f'  <line x1="{px+268}" y1="{cy1}" x2="{px+332}" y2="{cy1}" stroke="#2563eb" stroke-width="4.5" marker-end="url(#arrowBlue)"/>\n')
    s.append(f'  <text x="{px+300}" y="{cy1-14}" text-anchor="middle" fill="#1e40af" font-size="13" font-weight="800">−x, +chord</text>\n')

    # Right: 4-hole split by diagonal (u0, u2) into two K3 triangles
    cx2, cy2 = px + 455, py + 265
    v0, v1, v2, v3 = (cx2, cy2 - R_w), (cx2 + R_w, cy2), (cx2, cy2 + R_w), (cx2 - R_w, cy2)
    s.append(f'  <polygon points="{v0[0]},{v0[1]} {v1[0]},{v1[1]} {v2[0]},{v2[1]} {v3[0]},{v3[1]}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="3"/>\n')
    s.append(f'  <line x1="{v0[0]}" y1="{v0[1]}" x2="{v2[0]}" y2="{v2[1]}" stroke="#059669" stroke-width="4.5" stroke-dasharray="8,5"/>\n')
    s.append(f'  <text x="{cx2-38}" y="{cy2+5}" text-anchor="middle" fill="#1e40af" font-size="16" font-weight="900">K₃</text>\n')
    s.append(f'  <text x="{cx2+38}" y="{cy2+5}" text-anchor="middle" fill="#1e40af" font-size="16" font-weight="900">K₃</text>\n')
    for pt, lbl in [(v0, "u₀"), (v1, "u₁"), (v2, "u₂"), (v3, "u₃")]:
        s.append(draw_node(pt[0], pt[1], DARK, lbl, r=18))
    s.append(f'  <text x="{cx2}" y="{cy2+145}" text-anchor="middle" fill="#1e40af" font-size="15" font-weight="800">|V′| = |V| − 1</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "No deg ≤ 4 Left   ⇒   ∀ v,  deg(v) ≥ 5", "#f8fafc", "#cbd5e1", TEXT_MAIN, 15))
    return "".join(s)


def build_panel_4():
    """Panel 4: Rule 2 — Slice Separating 3-, 4-, 5-Cycles."""
    s = ['  <!-- PANEL 4: Slice Separating Cycles -->\n']
    px, py, pw, ph = 675, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">4. Rule 2: Slice 3/4/5-Cycles</text>\n')
    s.append(math_pill(px + 355, py + 16, 222, 34, "M  →  M_out , M_in  (&lt; |V|)", ZONE_P, "#7c3aed", "#5b21b6", 13.5))

    # Left: Sphere with separating 4-cycle C
    cx1, cy1 = px + 148, py + 265
    s.append(f'  <circle cx="{cx1}" cy="{cy1}" r="106" fill="{ZONE_0}" fill-opacity="0.55" stroke="#d97706" stroke-width="3"/>\n')
    s.append(f'  <circle cx="{cx1}" cy="{cy1}" r="58" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="3.5" stroke-dasharray="7,4"/>\n')
    for ang_deg in [45, 135, 225, 315]:
        ar = math.radians(ang_deg)
        s.append(draw_node(cx1 + 84 * math.cos(ar), cy1 + 84 * math.sin(ar), DARK, "•", r=11, font_size=11))
    for k, ang_deg in enumerate([0, 90, 180, 270]):
        ar = math.radians(ang_deg)
        s.append(draw_node(cx1 + 58 * math.cos(ar), cy1 + 58 * math.sin(ar), PURPLE, f"c{k+1}", r=14, font_size=11.5))
    s.append(draw_node(cx1, cy1, DARK, "in", r=15, font_size=12))
    s.append(f'  <text x="{cx1}" y="{cy1+145}" text-anchor="middle" fill="#5b21b6" font-size="15" font-weight="800">|C| ∈ {{3, 4, 5}}</text>\n')

    # Center Arrow
    s.append(f'  <line x1="{px+268}" y1="{cy1}" x2="{px+324}" y2="{cy1}" stroke="#7c3aed" stroke-width="4.5" marker-end="url(#arrowPurple)"/>\n')
    s.append(f'  <text x="{px+296}" y="{cy1-14}" text-anchor="middle" fill="#5b21b6" font-size="13" font-weight="800">slice C</text>\n')

    # Right: Two separate smaller spheres M_out (top) and M_in (bottom), BOTH retaining c1..c4!
    rx_c = px + 448
    m1y, m2y = py + 184, py + 362
    # M_out (keeps outer vertices • + cycle vertices c1..c4)
    s.append(f'  <circle cx="{rx_c}" cy="{m1y}" r="72" fill="{ZONE_0}" fill-opacity="0.6" stroke="#d97706" stroke-width="2.5"/>\n')
    s.append(f'  <circle cx="{rx_c}" cy="{m1y}" r="36" fill="#ffffff" stroke="{PURPLE}" stroke-width="2.8" stroke-dasharray="5,3"/>\n')
    for ang_deg in [45, 135, 225, 315]:
        ar = math.radians(ang_deg)
        s.append(draw_node(rx_c + 56 * math.cos(ar), m1y + 56 * math.sin(ar), DARK, "•", r=9.5, font_size=10))
    for k, ang_deg in enumerate([0, 90, 180, 270]):
        ar = math.radians(ang_deg)
        s.append(draw_node(rx_c + 36 * math.cos(ar), m1y + 36 * math.sin(ar), PURPLE, f"c{k+1}", r=11.5, font_size=9.5))
    s.append(f'  <text x="{rx_c+86}" y="{m1y+5}" text-anchor="start" fill="#92400e" font-size="14" font-weight="800">M_out</text>\n')

    # M_in (keeps cycle vertices c1..c4 + inner vertex in)
    s.append(f'  <circle cx="{rx_c}" cy="{m2y}" r="54" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="3" stroke-dasharray="6,4"/>\n')
    for k, ang_deg in enumerate([0, 90, 180, 270]):
        ar = math.radians(ang_deg)
        s.append(draw_node(rx_c + 54 * math.cos(ar), m2y + 54 * math.sin(ar), PURPLE, f"c{k+1}", r=12.5, font_size=10.5))
    s.append(draw_node(rx_c, m2y, DARK, "in", r=14, font_size=11.5))
    s.append(f'  <text x="{rx_c+86}" y="{m2y+5}" text-anchor="start" fill="#5b21b6" font-size="14" font-weight="800">M_in</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "No 3/4/5-Sep Left   ⇒   Internally 6-Connected  ✓", ZONE_G, "#059669", "#065f46", 15))
    return "".join(s)


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    svg = (
        svg_header()
        + build_header_and_legend()
        + build_panel_1()
        + build_panel_2()
        + build_panel_3()
        + build_panel_4()
        + "</svg>\n"
    )
    SVG_PATH.write_text(svg, encoding="utf-8")
    print("Wrote", SVG_PATH)


if __name__ == "__main__":
    main()
```

### B. Slide 2 Generator ([`docs/navigator/color_slide2_discharging_and_633_splice.svg`](docs/navigator/color_slide2_discharging_and_633_splice.svg))

```python
import math
from pathlib import Path

OUT_DIR = Path("/Users/fulkanjou/GraphColour/docs/navigator")
SVG_PATH = OUT_DIR / "color_slide2_discharging_and_633_splice.svg"

C0 = "#1d4ed8"       # Blue
C1 = "#dc2626"       # Red
C2 = "#d97706"       # Amber
C3 = "#059669"       # Green
DARK = "#1e293b"     # Uncolored vertex
PURPLE = "#7c3aed"   # Ring R

ZONE_0 = "#fef3c7"
ZONE_0_STROKE = "#d97706"
ZONE_1 = "#dbeafe"
ZONE_1_STROKE = "#2563eb"
ZONE_G = "#dcfce7"
ZONE_G_STROKE = "#059669"
ZONE_P = "#f3e8ff"
ZONE_P_STROKE = "#7c3aed"
ZONE_R = "#fef2f2"
ZONE_R_STROKE = "#dc2626"

BG = "#f8fafc"
CARD_BG = "#ffffff"
CARD_BORDER = "#cbd5e1"
TEXT_MAIN = "#0f172a"
TEXT_MUTED = "#475569"
FONT = "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"


def svg_header(w=1320, h=1320):
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{FONT}">
  <defs>
    <filter id="cardShadow" x="-5%" y="-5%" width="110%" height="110%">
      <feDropShadow dx="0" dy="3" stdDeviation="5" flood-color="#0f172a" flood-opacity="0.07"/>
    </filter>
    <marker id="arrowBlue" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2563eb"/>
    </marker>
    <marker id="arrowGreen" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#059669"/>
    </marker>
    <marker id="arrowPurple" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7c3aed"/>
    </marker>
  </defs>
  <rect width="{w}" height="{h}" fill="{BG}"/>
'''


def draw_node(x, y, col, label, r=18, font_size=13.5):
    return (
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="3" filter="url(#cardShadow)"/>\n'
        f'  <text x="{x:.1f}" y="{y+4.8:.1f}" text-anchor="middle" fill="#ffffff" font-size="{font_size}" font-weight="800">{label}</text>\n'
    )


def math_pill(x, y, w, h, text, bg="#f1f5f9", stroke="#cbd5e1", tc="#0f172a", fs=14):
    return (
        f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="10" fill="{bg}" stroke="{stroke}" stroke-width="1.6"/>\n'
        f'  <text x="{x+w/2:.1f}" y="{y+h/2+5:.1f}" text-anchor="middle" fill="{tc}" font-size="{fs}" font-weight="800">{text}</text>\n'
    )


def build_header_and_legend():
    s = ['  <!-- HEADER & LEGEND -->\n']
    s.append(f'  <text x="660" y="48" text-anchor="middle" fill="{TEXT_MAIN}" font-size="26" font-weight="800">Slide 2 (Pass 1B — Shrink): Discharging &amp; Splicing a 633 Patch</text>\n')

    s.append(f'  <rect x="40" y="74" width="1240" height="52" rx="12" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.5" filter="url(#cardShadow)"/>\n')

    s.append(draw_node(80, 100, C2, "+10", r=15, font_size=11.5))
    s.append(f'  <text x="106" y="105" fill="#92400e" font-size="14" font-weight="700">d = 5 (+10)</text>\n')

    s.append(draw_node(245, 100, "#64748b", "0", r=15, font_size=13))
    s.append(f'  <text x="271" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">d = 6 (0)</text>\n')

    s.append(draw_node(395, 100, C0, "−10", r=15, font_size=11))
    s.append(f'  <text x="421" y="105" fill="#1e40af" font-size="14" font-weight="700">d ≥ 7 (10(6−d))</text>\n')

    s.append(f'  <line x1="595" y1="100" x2="650" y2="100" stroke="#2563eb" stroke-width="4" marker-end="url(#arrowBlue)"/>\n')
    s.append(f'  <text x="665" y="105" fill="#1e40af" font-size="14" font-weight="700">35 Rules (w ∈ {{1, 2}})</text>\n')

    s.append(f'  <rect x="865" y="86" width="135" height="28" rx="7" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="2" stroke-dasharray="5,3"/>\n')
    s.append(f'  <text x="932.5" y="105" text-anchor="middle" fill="#5b21b6" font-size="13" font-weight="800">633 Patch in R</text>\n')

    s.append(f'  <rect x="1040" y="86" width="215" height="28" rx="7" fill="{ZONE_G}" stroke="#059669" stroke-width="1.8"/>\n')
    s.append(f'  <text x="1147.5" y="105" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">Shrink → Base K₃ (≤ 4)</text>\n')

    return "".join(s)


def build_panel_1():
    """Panel 1: Initial Euler Curvature Charge c0(v) = 10(6 - d)."""
    s = ['  <!-- PANEL 1: Initial Euler Charge -->\n']
    px, py, pw, ph = 40, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">1. Initial Curvature Charge</text>\n')
    s.append(math_pill(px + 355, py + 16, 222, 34, "c₀(v) = 10 · (6 − deg v)", ZONE_0, "#d97706", "#92400e", 13.5))

    # 3 big wheels side-by-side: d=5 (+10), d=6 (0), d=7 (-10)
    wheels = [
        (px + 108, py + 255, 5, ZONE_0, "#d97706", C2, "+10", "deg = 5", "+10 (Source)"),
        (px + 302, py + 255, 6, "#f8fafc", "#64748b", "#64748b", "0", "deg = 6", "0 (Flat)"),
        (px + 496, py + 255, 7, ZONE_1, "#2563eb", C0, "−10", "deg = 7", "−10 (Sink)"),
    ]
    R_w = 72
    for wx, wy, deg, bg, st, ncol, nlbl, top_lbl, bot_lbl in wheels:
        s.append(f'  <text x="{wx}" y="{wy-102}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="15" font-weight="800">{top_lbl}</text>\n')
        pts = []
        for k in range(deg):
            ang = -math.pi / 2 + k * 2 * math.pi / deg
            pts.append((wx + R_w * math.cos(ang), wy + R_w * math.sin(ang)))
        for k in range(deg):
            p1, p2 = pts[k], pts[(k + 1) % deg]
            s.append(f'  <polygon points="{wx:.1f},{wy:.1f} {p1[0]:.1f},{p1[1]:.1f} {p2[0]:.1f},{p2[1]:.1f}" fill="{bg}" stroke="{st}" stroke-width="2.2"/>\n')
        for pt in pts:
            s.append(f'  <circle cx="{pt[0]:.1f}" cy="{pt[1]:.1f}" r="8" fill="{DARK}" stroke="#ffffff" stroke-width="2"/>\n')
        s.append(draw_node(wx, wy, ncol, nlbl, r=23, font_size=14))
        s.append(f'  <text x="{wx}" y="{wy+112}" text-anchor="middle" fill="{st}" font-size="15" font-weight="800">{bot_lbl}</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "Euler (3F = 2E, V − E + F = 2)   ⇒   ∑ c₀(v) = +120", ZONE_0, "#d97706", "#92400e", 15))
    return "".join(s)


def build_panel_2():
    """Panel 2: Fire 35 Discharging Rules (φ66 Flow)."""
    s = ['  <!-- PANEL 2: Fire 35 Rules -->\n']
    px, py, pw, ph = 675, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">2. Fire 35 Discharging Rules</text>\n')
    s.append(math_pill(px + 355, py + 16, 222, 34, "φ(d.symm) + φ(d) = 0", ZONE_1, "#2563eb", "#1e40af", 13.5))

    # Big 2-Ball transfer diagram filling the panel
    vx, vy = px + 205, py + 265
    n_top = (vx + 20, vy - 118)
    n_left = (vx - 115, vy - 35)
    n_bot = (vx - 70, vy + 108)
    n_right = (vx + 195, vy)
    n_far = (vx + 295, vy - 95)

    s.append(f'  <polygon points="{vx},{vy} {n_top[0]},{n_top[1]} {n_right[0]},{n_right[1]}" fill="{ZONE_0}" stroke="#d97706" stroke-width="2.5"/>\n')
    s.append(f'  <polygon points="{vx},{vy} {n_bot[0]},{n_bot[1]} {n_right[0]},{n_right[1]}" fill="{ZONE_0}" stroke="#d97706" stroke-width="2.5"/>\n')
    s.append(f'  <polygon points="{vx},{vy} {n_top[0]},{n_top[1]} {n_left[0]},{n_left[1]}" fill="#f8fafc" stroke="#94a3b8" stroke-width="2"/>\n')
    s.append(f'  <polygon points="{vx},{vy} {n_left[0]},{n_left[1]} {n_bot[0]},{n_bot[1]}" fill="#f8fafc" stroke="#94a3b8" stroke-width="2"/>\n')
    s.append(f'  <polygon points="{n_top[0]},{n_top[1]} {n_far[0]},{n_far[1]} {n_right[0]},{n_right[1]}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="2"/>\n')

    # Transfer arrows
    s.append(f'  <line x1="{vx+32}" y1="{vy}" x2="{n_right[0]-36}" y2="{n_right[1]}" stroke="#2563eb" stroke-width="6" marker-end="url(#arrowBlue)"/>\n')
    s.append(math_pill((vx + n_right[0]) / 2 - 44, vy - 38, 88, 28, "R03: +2", "#2563eb", "#1e40af", "#ffffff", 13))

    s.append(f'  <line x1="{n_top[0]+24}" y1="{n_top[1]+16}" x2="{n_right[0]-26}" y2="{n_right[1]-24}" stroke="#2563eb" stroke-width="4.5" stroke-dasharray="6,4" marker-end="url(#arrowBlue)"/>\n')
    s.append(math_pill((n_top[0] + n_right[0]) / 2 + 12, (n_top[1] + n_right[1]) / 2 - 28, 92, 26, "Hat: +1..2", ZONE_1, "#2563eb", "#1e40af", 12.5))

    s.append(draw_node(vx, vy, C2, "d=5", r=26, font_size=14))
    s.append(draw_node(n_top[0], n_top[1], C2, "d=5", r=22, font_size=13))
    s.append(draw_node(n_bot[0], n_bot[1], "#64748b", "d=6", r=22, font_size=13))
    s.append(draw_node(n_left[0], n_left[1], C2, "d=5", r=22, font_size=13))
    s.append(draw_node(n_right[0], n_right[1], C0, "d=7", r=28, font_size=14))
    s.append(draw_node(n_far[0], n_far[1], C0, "d=8", r=22, font_size=13))

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "∑ c_final(v) = +120   ⇒   ∃ v (5 ≤ d ≤ 14),  c_final(v) &gt; 0", ZONE_R, "#dc2626", "#991b1b", 15))
    return "".join(s)


def build_panel_3():
    """Panel 3: Spot 633 Configuration in 2-Ball Around v (c_final(v) > 0)."""
    s = ['  <!-- PANEL 3: Spot 633 Config in 2-Ball -->\n']
    px, py, pw, ph = 40, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">3. Spot 633 Patch at c_final(v) &gt; 0</text>\n')
    s.append(math_pill(px + 375, py + 16, 202, 34, "6 ≤ r ≤ 14   (633 Configs)", ZONE_P, "#7c3aed", "#5b21b6", 13.5))

    # Large diagram of 6-ring R surrounding the 4-vertex Birkhoff diamond interior K
    cx, cy = px + 302, py + 265
    R_ring = 140
    s.append(f'  <circle cx="{cx}" cy="{cy}" r="{R_ring}" fill="{ZONE_P}" fill-opacity="0.5" stroke="{PURPLE}" stroke-width="4" stroke-dasharray="9,5"/>\n')

    r_pts = []
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        r_pts.append((cx + R_ring * math.cos(ang), cy + R_ring * math.sin(ang)))
    i_pts = [(cx, cy - 60), (cx + 64, cy), (cx, cy + 60), (cx - 64, cy)]

    for rk, ik in [(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2), (4, 3), (5, 3), (5, 0)]:
        s.append(f'  <line x1="{r_pts[rk][0]:.1f}" y1="{r_pts[rk][1]:.1f}" x2="{i_pts[ik][0]:.1f}" y2="{i_pts[ik][1]:.1f}" stroke="#94a3b8" stroke-width="2.5"/>\n')

    s.append(f'  <polygon points="{i_pts[0][0]},{i_pts[0][1]} {i_pts[1][0]},{i_pts[1][1]} {i_pts[2][0]},{i_pts[2][1]} {i_pts[3][0]},{i_pts[3][1]}" fill="{ZONE_0}" stroke="#d97706" stroke-width="4"/>\n')
    s.append(f'  <line x1="{i_pts[1][0]}" y1="{i_pts[1][1]}" x2="{i_pts[3][0]}" y2="{i_pts[3][1]}" stroke="#d97706" stroke-width="4"/>\n')

    for k, pt in enumerate(r_pts):
        s.append(draw_node(pt[0], pt[1], PURPLE, f"r{k}", r=19, font_size=14))
    for pt in i_pts:
        s.append(draw_node(pt[0], pt[1], C2, "d=5", r=22, font_size=13))

    # Side callout pills
    s.append(math_pill(px + 28, py + 115, 130, 34, "Ring R (r = 6)", ZONE_P, PURPLE, "#5b21b6", 13))
    s.append(math_pill(px + 435, py + 115, 142, 34, "Interior K (cf_0)", ZONE_0, "#d97706", "#92400e", 13))

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "c_final(v) &gt; 0   ⇒   ∃ K ∈ {cf_0 .. cf_632}  in  2-Ball(v)", ZONE_P, "#7c3aed", "#5b21b6", 15))
    return "".join(s)


def build_panel_4():
    """Panel 4: Rule 3 — Splice 633 Patch & Shrink to Base K3."""
    s = ['  <!-- PANEL 4: Splice 633 Patch -> Base K3 -->\n']
    px, py, pw, ph = 675, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">4. Rule 3: Splice Patch → Base K₃</text>\n')
    s.append(math_pill(px + 355, py + 16, 222, 34, "|V(M′)| &lt; |V(M)|   (Repeat)", ZONE_G, "#059669", "#065f46", 13.5))

    y_c = py + 255
    x1, x2, x3 = px + 112, px + 310, px + 495

    # Stage 1: Spliced Ring R
    R_s = 74
    s.append(f'  <circle cx="{x1}" cy="{y_c}" r="{R_s}" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="3" stroke-dasharray="7,4"/>\n')
    r1_pts = []
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        r1_pts.append((x1 + R_s * math.cos(ang), y_c + R_s * math.sin(ang)))
    for k in [2, 3, 4]:
        s.append(f'  <line x1="{r1_pts[0][0]:.1f}" y1="{r1_pts[0][1]:.1f}" x2="{r1_pts[k][0]:.1f}" y2="{r1_pts[k][1]:.1f}" stroke="#059669" stroke-width="3" stroke-dasharray="6,4"/>\n')
    for k, pt in enumerate(r1_pts):
        s.append(draw_node(pt[0], pt[1], PURPLE, f"r{k}", r=14, font_size=11))
    s.append(f'  <text x="{x1}" y="{y_c+115}" text-anchor="middle" fill="#5b21b6" font-size="14" font-weight="800">Splice K</text>\n')

    # Arrow 1 -> 2
    s.append(f'  <line x1="{x1+88}" y1="{y_c}" x2="{x2-78}" y2="{y_c}" stroke="#2563eb" stroke-width="4" marker-end="url(#arrowBlue)"/>\n')

    # Stage 2: Smaller Map M'
    s.append(f'  <circle cx="{x2}" cy="{y_c}" r="64" fill="{ZONE_1}" stroke="#2563eb" stroke-width="3"/>\n')
    s.append(f'  <text x="{x2}" y="{y_c-4}" text-anchor="middle" fill="#1e40af" font-size="17" font-weight="900">M′</text>\n')
    s.append(f'  <text x="{x2}" y="{y_c+18}" text-anchor="middle" fill="#2563eb" font-size="13.5" font-weight="800">|V′| &lt; |V|</text>\n')
    s.append(f'  <text x="{x2}" y="{y_c+115}" text-anchor="middle" fill="#1e40af" font-size="14" font-weight="800">Smaller Map</text>\n')

    # Arrow 2 -> 3
    s.append(f'  <line x1="{x2+74}" y1="{y_c}" x2="{x3-68}" y2="{y_c}" stroke="#059669" stroke-width="4" marker-end="url(#arrowGreen)"/>\n')
    s.append(f'  <text x="{(x2+x3)/2}" y="{y_c-14}" text-anchor="middle" fill="#065f46" font-size="12.5" font-weight="800">repeat</text>\n')

    # Stage 3: Base K3
    k_pts = [(x3, y_c - 64), (x3 + 60, y_c + 44), (x3 - 60, y_c + 44)]
    s.append(f'  <polygon points="{k_pts[0][0]},{k_pts[0][1]} {k_pts[1][0]},{k_pts[1][1]} {k_pts[2][0]},{k_pts[2][1]}" fill="{ZONE_G}" stroke="#059669" stroke-width="3.5"/>\n')
    s.append(f'  <text x="{x3}" y="{y_c+14}" text-anchor="middle" fill="#065f46" font-size="16" font-weight="900">K₃</text>\n')
    for k, pt in enumerate(k_pts):
        s.append(draw_node(pt[0], pt[1], DARK, f"b{k}", r=16, font_size=13))
    s.append(f'  <text x="{x3}" y="{y_c+115}" text-anchor="middle" fill="#065f46" font-size="14" font-weight="800">Base (|V| ≤ 4)</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "M  ⟶*  Base K₃ / K₄  (|V| ≤ 4)   (Pass 1 Terminates  ✓)", ZONE_G, "#059669", "#065f46", 15))
    return "".join(s)


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    svg = (
        svg_header()
        + build_header_and_legend()
        + build_panel_1()
        + build_panel_2()
        + build_panel_3()
        + build_panel_4()
        + "</svg>\n"
    )
    SVG_PATH.write_text(svg, encoding="utf-8")
    print("Wrote", SVG_PATH)


if __name__ == "__main__":
    main()
```

### C. Slide 3 Generator ([`docs/navigator/color_slide3_paint_base_and_easy_lifts.svg`](docs/navigator/color_slide3_paint_base_and_easy_lifts.svg))

```python
import math
from pathlib import Path

OUT_DIR = Path("/Users/fulkanjou/GraphColour/docs/navigator")
SVG_PATH = OUT_DIR / "color_slide3_paint_base_and_easy_lifts.svg"

C0 = "#1d4ed8"       # Color 0: Blue
C1 = "#dc2626"       # Color 1: Red
C2 = "#d97706"       # Color 2: Amber
C3 = "#059669"       # Color 3: Green
DARK = "#1e293b"     # Uncolored vertex
PURPLE = "#7c3aed"   # Cycle C

ZONE_0 = "#fef3c7"
ZONE_0_STROKE = "#d97706"
ZONE_1 = "#dbeafe"
ZONE_1_STROKE = "#2563eb"
ZONE_G = "#dcfce7"
ZONE_G_STROKE = "#059669"
ZONE_P = "#f3e8ff"
ZONE_P_STROKE = "#7c3aed"
ZONE_R = "#fef2f2"
ZONE_R_STROKE = "#dc2626"

BG = "#f8fafc"
CARD_BG = "#ffffff"
CARD_BORDER = "#cbd5e1"
TEXT_MAIN = "#0f172a"
TEXT_MUTED = "#475569"
FONT = "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"


def svg_header(w=1320, h=1320):
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{FONT}">
  <defs>
    <filter id="cardShadow" x="-5%" y="-5%" width="110%" height="110%">
      <feDropShadow dx="0" dy="3" stdDeviation="5" flood-color="#0f172a" flood-opacity="0.07"/>
    </filter>
    <marker id="arrowBlue" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2563eb"/>
    </marker>
    <marker id="arrowGreen" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#059669"/>
    </marker>
    <marker id="arrowPurple" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7c3aed"/>
    </marker>
  </defs>
  <rect width="{w}" height="{h}" fill="{BG}"/>
'''


def draw_node(x, y, col, label, r=18, font_size=14):
    return (
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="3" filter="url(#cardShadow)"/>\n'
        f'  <text x="{x:.1f}" y="{y+5:.1f}" text-anchor="middle" fill="#ffffff" font-size="{font_size}" font-weight="800">{label}</text>\n'
    )


def draw_chain_edge(x1, y1, x2, y2, c_a, c_b, sw=7):
    return (
        f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{c_a}" stroke-width="{sw}" stroke-linecap="round"/>\n'
        f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{c_b}" stroke-width="{sw}" stroke-dasharray="10,10" stroke-linecap="round"/>\n'
    )


def math_pill(x, y, w, h, text, bg="#f1f5f9", stroke="#cbd5e1", tc="#0f172a", fs=14):
    return (
        f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="10" fill="{bg}" stroke="{stroke}" stroke-width="1.6"/>\n'
        f'  <text x="{x+w/2:.1f}" y="{y+h/2+5:.1f}" text-anchor="middle" fill="{tc}" font-size="{fs}" font-weight="800">{text}</text>\n'
    )


def build_header_and_legend():
    s = ['  <!-- HEADER & LEGEND -->\n']
    s.append(f'  <text x="660" y="48" text-anchor="middle" fill="{TEXT_MAIN}" font-size="26" font-weight="800">Slide 3 (Pass 2A — Paint Up): Base K₄ &amp; Easy Lifts</text>\n')

    s.append(f'  <rect x="40" y="74" width="1240" height="52" rx="12" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.5" filter="url(#cardShadow)"/>\n')

    for idx, (col, lbl) in enumerate([(C0, "0"), (C1, "1"), (C2, "2"), (C3, "3")]):
        s.append(draw_node(78 + idx * 36, 100, col, lbl, r=13.5, font_size=12.5))
    s.append(f'  <text x="230" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">4 Colors ∈ Fin 4</text>\n')

    s.append(f'  <rect x="425" y="86" width="135" height="28" rx="7" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="2"/>\n')
    s.append(f'  <text x="492.5" y="105" text-anchor="middle" fill="#5b21b6" font-size="13" font-weight="800">π : Fin 4 ≃ Fin 4</text>\n')
    s.append(f'  <text x="575" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">Cycle Color Weld</text>\n')

    s.append(draw_chain_edge(775, 100, 845, 100, C0, C2, sw=6.5))
    s.append(draw_node(775, 100, C0, "0", r=13, font_size=12))
    s.append(draw_node(845, 100, C2, "2", r=13, font_size=12))
    s.append(f'  <text x="870" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">1 Kempe Swap (0 ↔ 2 or 1 ↔ 3) for deg = 4</text>\n')

    return "".join(s)


def build_panel_1():
    """Panel 1: Paint Base K3/K4 (|V| <= 4)."""
    s = ['  <!-- PANEL 1: Paint Base K4 -->\n']
    px, py, pw, ph = 40, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">1. Paint Base K₃ / K₄</text>\n')
    s.append(math_pill(px + 365, py + 16, 212, 34, "|V| ≤ 4   (0 Swaps)", ZONE_G, "#059669", "#065f46", 13.5))

    # Left: Uncolored Base K4
    cx1, cy1 = px + 148, py + 280
    p0, p1, p2, p3 = (cx1, cy1 - 104), (cx1 + 98, cy1 + 66), (cx1 - 98, cy1 + 66), (cx1, cy1 + 8)
    s.append(f'  <polygon points="{p0[0]},{p0[1]} {p1[0]},{p1[1]} {p2[0]},{p2[1]}" fill="#f1f5f9" stroke="#64748b" stroke-width="3"/>\n')
    for pt in [p0, p1, p2]:
        s.append(f'  <line x1="{p3[0]}" y1="{p3[1]}" x2="{pt[0]}" y2="{pt[1]}" stroke="#64748b" stroke-width="2.5"/>\n')
    for k, pt in enumerate([p0, p1, p2, p3]):
        s.append(draw_node(pt[0], pt[1], DARK, f"b{k}", r=18))
    s.append(f'  <text x="{cx1}" y="{cy1+125}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="15" font-weight="800">Base (≤ 4 Verts)</text>\n')

    # Center Arrow
    s.append(f'  <line x1="{px+268}" y1="{cy1}" x2="{px+332}" y2="{cy1}" stroke="#059669" stroke-width="4.5" marker-end="url(#arrowGreen)"/>\n')
    s.append(f'  <text x="{px+300}" y="{cy1-14}" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">c(bᵢ) = i</text>\n')

    # Right: Colored Base K4
    cx2, cy2 = px + 455, py + 280
    q0, q1, q2, q3 = (cx2, cy2 - 104), (cx2 + 98, cy2 + 66), (cx2 - 98, cy2 + 66), (cx2, cy2 + 8)
    s.append(f'  <polygon points="{q0[0]},{q0[1]} {q1[0]},{q1[1]} {q2[0]},{q2[1]}" fill="{ZONE_G}" stroke="#059669" stroke-width="3"/>\n')
    for pt in [q0, q1, q2]:
        s.append(f'  <line x1="{q3[0]}" y1="{q3[1]}" x2="{pt[0]}" y2="{pt[1]}" stroke="#059669" stroke-width="2.5"/>\n')
    for pt, col, lbl in [(q0, C0, "0"), (q1, C1, "1"), (q2, C2, "2"), (q3, C3, "3")]:
        s.append(draw_node(pt[0], pt[1], col, lbl, r=19))
    s.append(f'  <text x="{cx2}" y="{cy2+125}" text-anchor="middle" fill="#065f46" font-size="15" font-weight="800">K₄ Colored  ✓</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "|support(M)| ≤ 4   ⇒   M.graph.Colorable 4", ZONE_G, "#059669", "#065f46", 15))
    return "".join(s)


def build_panel_2():
    """Panel 2: Undo Rule 2 — Weld Separating Cycles via Color Permutation."""
    s = ['  <!-- PANEL 2: Weld Separating Cycles -->\n']
    px, py, pw, ph = 675, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">2. Undo Rule 2: Weld Cycle C</text>\n')
    s.append(math_pill(px + 345, py + 16, 232, 34, "π : (2, 3, 0) ↦ (0, 1, 2)", ZONE_P, "#7c3aed", "#5b21b6", 13.5))

    # Left: M_out (top, with outer ring + cycle) and M_in (bottom, with cycle + inner node) before relabeling
    lx_c = px + 148
    t1y, t2y = py + 178, py + 362
    # M_out on top
    s.append(f'  <circle cx="{lx_c}" cy="{t1y+6}" r="74" fill="{ZONE_0}" fill-opacity="0.45" stroke="#d97706" stroke-width="2.2"/>\n')
    pts1 = [(lx_c, t1y - 40), (lx_c + 42, t1y + 26), (lx_c - 42, t1y + 26)]
    s.append(f'  <polygon points="{pts1[0][0]},{pts1[0][1]} {pts1[1][0]},{pts1[1][1]} {pts1[2][0]},{pts1[2][1]}" fill="#ffffff" stroke="{PURPLE}" stroke-width="2.8" stroke-dasharray="5,3"/>\n')
    for ang_deg, ocol, olbl in [(330, C3, "3"), (90, C3, "3"), (210, C1, "1")]:
        ar = math.radians(ang_deg)
        s.append(draw_node(lx_c + 54 * math.cos(ar), (t1y + 6) + 54 * math.sin(ar), ocol, olbl, r=10.5, font_size=9.5))
    for pt, col, lbl in [(pts1[0], C0, "0"), (pts1[1], C1, "1"), (pts1[2], C2, "2")]:
        s.append(draw_node(pt[0], pt[1], col, lbl, r=13.5, font_size=11.5))
    s.append(f'  <text x="{lx_c-84}" y="{t1y+10}" text-anchor="end" fill="#92400e" font-size="14" font-weight="800">M_out</text>\n')

    # M_in on bottom
    pts2 = [(lx_c, t2y - 52), (lx_c + 54, t2y + 34), (lx_c - 54, t2y + 34)]
    s.append(f'  <polygon points="{pts2[0][0]},{pts2[0][1]} {pts2[1][0]},{pts2[1][1]} {pts2[2][0]},{pts2[2][1]}" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="3" stroke-dasharray="6,4"/>\n')
    for pt in pts2:
        s.append(f'  <line x1="{lx_c}" y1="{t2y+6}" x2="{pt[0]}" y2="{pt[1]}" stroke="#7c3aed" stroke-width="2"/>\n')
    for pt, col, lbl in [(pts2[0], C2, "2"), (pts2[1], C3, "3"), (pts2[2], C0, "0")]:
        s.append(draw_node(pt[0], pt[1], col, lbl, r=14, font_size=12))
    s.append(draw_node(lx_c, t2y + 6, C1, "1", r=13, font_size=11))
    s.append(f'  <text x="{lx_c-84}" y="{t2y+10}" text-anchor="end" fill="#5b21b6" font-size="14" font-weight="800">M_in</text>\n')

    # Center Arrow
    s.append(f'  <line x1="{px+238}" y1="{py+265}" x2="{px+304}" y2="{py+265}" stroke="#7c3aed" stroke-width="4.5" marker-end="url(#arrowPurple)"/>\n')
    s.append(f'  <text x="{px+271}" y="{py+250}" text-anchor="middle" fill="#5b21b6" font-size="13" font-weight="800">π ∘ c_in</text>\n')

    # Right: Welded Sphere along C = (0, 1, 2) with both outer and inner vertices
    wx, wy = px + 455, py + 265
    s.append(f'  <circle cx="{wx}" cy="{wy}" r="112" fill="{ZONE_0}" fill-opacity="0.4" stroke="#059669" stroke-width="3"/>\n')
    w_pts = [(wx, wy - 60), (wx + 58, wy + 38), (wx - 58, wy + 38)]
    s.append(f'  <polygon points="{w_pts[0][0]},{w_pts[0][1]} {w_pts[1][0]},{w_pts[1][1]} {w_pts[2][0]},{w_pts[2][1]}" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="3.5"/>\n')
    for ang_deg, ocol, olbl in [(330, C3, "3"), (90, C3, "3"), (210, C1, "1")]:
        ar = math.radians(ang_deg)
        s.append(draw_node(wx + 82 * math.cos(ar), wy + 82 * math.sin(ar), ocol, olbl, r=13, font_size=11))
    for pt in w_pts:
        s.append(f'  <line x1="{wx}" y1="{wy+6}" x2="{pt[0]}" y2="{pt[1]}" stroke="#059669" stroke-width="2.5"/>\n')
    for pt, col, lbl in [(w_pts[0], C0, "0"), (w_pts[1], C1, "1"), (w_pts[2], C2, "2")]:
        s.append(draw_node(pt[0], pt[1], col, lbl, r=16.5))
    s.append(draw_node(wx, wy + 6, C3, "3", r=15.5))
    s.append(f'  <text x="{wx}" y="{wy+145}" text-anchor="middle" fill="#065f46" font-size="15" font-weight="800">Welded on C = (0, 1, 2)  ✓</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "(π ∘ c_in)|_C = c_out|_C   ⇒   M_out ∪_C M_in  Colored  ✓", ZONE_P, "#7c3aed", "#5b21b6", 15))
    return "".join(s)


def build_panel_3():
    """Panel 3: Undo Rule 1 (Case A): Deg <= 4 with a Free Color (0 Swaps)."""
    s = ['  <!-- PANEL 3: Deg-4 Case A (0 Swaps) -->\n']
    px, py, pw, ph = 40, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">3. Deg-4 Lift A: Repeated Color</text>\n')
    s.append(math_pill(px + 375, py + 16, 202, 34, "|c(N(x))| ≤ 3   (0 Swaps)", ZONE_G, "#059669", "#065f46", 13.5))

    # Left: 4-wheel with colors (0, 1, 0, 2)
    cx1, cy1 = px + 148, py + 265
    R_w = 96
    u0, u1, u2, u3 = (cx1, cy1 - R_w), (cx1 + R_w, cy1), (cx1, cy1 + R_w), (cx1 - R_w, cy1)
    s.append(f'  <polygon points="{u0[0]},{u0[1]} {u1[0]},{u1[1]} {u2[0]},{u2[1]} {u3[0]},{u3[1]}" fill="#f8fafc" stroke="#94a3b8" stroke-width="3"/>\n')
    for pt in [u0, u1, u2, u3]:
        s.append(f'  <line x1="{cx1}" y1="{cy1}" x2="{pt[0]}" y2="{pt[1]}" stroke="#94a3b8" stroke-width="2.5" stroke-dasharray="5,4"/>\n')
    for pt, col, lbl in [(u0, C0, "0"), (u1, C1, "1"), (u2, C0, "0"), (u3, C2, "2")]:
        s.append(draw_node(pt[0], pt[1], col, lbl, r=18))
    s.append(draw_node(cx1, cy1, DARK, "x?", r=20, font_size=15))
    s.append(f'  <text x="{cx1}" y="{cy1+142}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="15" font-weight="800">c(N(x)) = {{0, 1, 2}}</text>\n')

    # Center Arrow
    s.append(f'  <line x1="{px+268}" y1="{cy1}" x2="{px+332}" y2="{cy1}" stroke="#059669" stroke-width="4.5" marker-end="url(#arrowGreen)"/>\n')
    s.append(f'  <text x="{px+300}" y="{cy1-14}" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">c(x) := 3</text>\n')

    # Right: x colored 3 (Green)
    cx2, cy2 = px + 455, py + 265
    v0, v1, v2, v3 = (cx2, cy2 - R_w), (cx2 + R_w, cy2), (cx2, cy2 + R_w), (cx2 - R_w, cy2)
    s.append(f'  <polygon points="{v0[0]},{v0[1]} {v1[0]},{v1[1]} {v2[0]},{v2[1]} {v3[0]},{v3[1]}" fill="{ZONE_G}" stroke="#059669" stroke-width="3"/>\n')
    for pt in [v0, v1, v2, v3]:
        s.append(f'  <line x1="{cx2}" y1="{cy2}" x2="{pt[0]}" y2="{pt[1]}" stroke="#059669" stroke-width="3"/>\n')
    for pt, col, lbl in [(v0, C0, "0"), (v1, C1, "1"), (v2, C0, "0"), (v3, C2, "2")]:
        s.append(draw_node(pt[0], pt[1], col, lbl, r=18))
    s.append(draw_node(cx2, cy2, C3, "3", r=22, font_size=16))
    s.append(f'  <text x="{cx2}" y="{cy2+142}" text-anchor="middle" fill="#065f46" font-size="15" font-weight="800">3 ∉ {{0, 1, 2}}  ✓</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "c(u₀) = c(u₂) = 0   ⇒   3 ∈ Fin 4 \\ c(N(x))   (0 Swaps)", ZONE_G, "#059669", "#065f46", 15))
    return "".join(s)


def build_panel_4():
    """Panel 4: Undo Rule 1 (Case B): All 4 Colors Present (1 Kempe Swap)."""
    s = ['  <!-- PANEL 4: Deg-4 Case B (1 Kempe Swap) -->\n']
    px, py, pw, ph = 675, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">4. Deg-4 Lift B: All 4 Colors</text>\n')
    s.append(math_pill(px + 375, py + 16, 202, 34, "|c(N(x))| = 4   (1 Swap!)", ZONE_1, "#2563eb", "#1e40af", 13.5))

    # Left: 4-wheel with all 4 colors (0, 1, 2, 3) and (1,3)-arch blocking (0,2)
    cx1, cy1 = px + 148, py + 265
    R_w = 90
    u0, u1, u2, u3 = (cx1, cy1 - R_w), (cx1 + R_w, cy1), (cx1, cy1 + R_w), (cx1 - R_w, cy1)
    s.append(f'  <path d="M {u3[0]:.1f},{u3[1]:.1f} Q {cx1-118:.1f},{cy1-130:.1f} {u1[0]:.1f},{u1[1]:.1f}" fill="none" stroke="{C1}" stroke-width="8" stroke-linecap="round"/>\n')
    s.append(f'  <path d="M {u3[0]:.1f},{u3[1]:.1f} Q {cx1-118:.1f},{cy1-130:.1f} {u1[0]:.1f},{u1[1]:.1f}" fill="none" stroke="{C3}" stroke-width="8" stroke-dasharray="10,10" stroke-linecap="round"/>\n')
    for pt in [u0, u1, u2, u3]:
        s.append(f'  <line x1="{cx1}" y1="{cy1}" x2="{pt[0]}" y2="{pt[1]}" stroke="#94a3b8" stroke-width="2.5" stroke-dasharray="5,4"/>\n')
    for pt, col, lbl in [(u0, C0, "0"), (u1, C1, "1"), (u2, C2, "2"), (u3, C3, "3")]:
        s.append(draw_node(pt[0], pt[1], col, lbl, r=18))
    s.append(draw_node(cx1, cy1, DARK, "x?", r=20, font_size=15))
    s.append(f'  <text x="{cx1}" y="{cy1+142}" text-anchor="middle" fill="#991b1b" font-size="15" font-weight="800">(1,3)-Wall Blocks (0,2)</text>\n')

    # Center Arrow
    s.append(f'  <line x1="{px+268}" y1="{cy1}" x2="{px+332}" y2="{cy1}" stroke="#2563eb" stroke-width="4.5" marker-end="url(#arrowBlue)"/>\n')
    s.append(f'  <text x="{px+300}" y="{cy1-14}" text-anchor="middle" fill="#1e40af" font-size="13" font-weight="800">swap 0↔2</text>\n')

    # Right: u0 flipped 0 -> 2, freeing 0 for x!
    cx2, cy2 = px + 455, py + 265
    v0, v1, v2, v3 = (cx2, cy2 - R_w), (cx2 + R_w, cy2), (cx2, cy2 + R_w), (cx2 - R_w, cy2)
    s.append(f'  <polygon points="{v0[0]},{v0[1]} {v1[0]},{v1[1]} {v2[0]},{v2[1]} {v3[0]},{v3[1]}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="3"/>\n')
    for pt in [v0, v1, v2, v3]:
        s.append(f'  <line x1="{cx2}" y1="{cy2}" x2="{pt[0]}" y2="{pt[1]}" stroke="#2563eb" stroke-width="3"/>\n')
    for pt, col, lbl in [(v0, C2, "2"), (v1, C1, "1"), (v2, C2, "2"), (v3, C3, "3")]:
        s.append(draw_node(pt[0], pt[1], col, lbl, r=18))
    s.append(draw_node(cx2, cy2, C0, "0", r=22, font_size=16))
    s.append(f'  <text x="{cx2}" y="{cy2+142}" text-anchor="middle" fill="#1e40af" font-size="15" font-weight="800">u₀: 0 → 2   ⇒   c(x) := 0  ✓</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "𝔽₂ Jordan:  ¬Reach₀₂(u₀, u₂)  ∨  ¬Reach₁₃(u₁, u₃)   (1 Swap Suffices)", ZONE_1, "#2563eb", "#1e40af", 14.5))
    return "".join(s)


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    svg = (
        svg_header()
        + build_header_and_legend()
        + build_panel_1()
        + build_panel_2()
        + build_panel_3()
        + build_panel_4()
        + "</svg>\n"
    )
    SVG_PATH.write_text(svg, encoding="utf-8")
    print("Wrote", SVG_PATH)


if __name__ == "__main__":
    main()
```

### D. Slide 4 Generator ([`docs/navigator/color_slide4_put_back_633_kempe.svg`](docs/navigator/color_slide4_put_back_633_kempe.svg))

```python
import math
from pathlib import Path

OUT_DIR = Path("/Users/fulkanjou/GraphColour/docs/navigator")
SVG_PATH = OUT_DIR / "color_slide4_put_back_633_kempe.svg"

C0 = "#1d4ed8"       # Color 0: Blue
C1 = "#dc2626"       # Color 1: Red
C2 = "#d97706"       # Color 2: Amber
C3 = "#059669"       # Color 3: Green
DARK = "#1e293b"     # Uncolored vertex / cut hole
PURPLE = "#7c3aed"   # Ring R

ZONE_0 = "#fef3c7"
ZONE_0_STROKE = "#d97706"
ZONE_1 = "#dbeafe"
ZONE_1_STROKE = "#2563eb"
ZONE_G = "#dcfce7"
ZONE_G_STROKE = "#059669"
ZONE_P = "#f3e8ff"
ZONE_P_STROKE = "#7c3aed"
ZONE_R = "#fef2f2"
ZONE_R_STROKE = "#dc2626"

BG = "#f8fafc"
CARD_BG = "#ffffff"
CARD_BORDER = "#cbd5e1"
TEXT_MAIN = "#0f172a"
TEXT_MUTED = "#475569"
FONT = "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"


def svg_header(w=1320, h=1320):
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{FONT}">
  <defs>
    <filter id="cardShadow" x="-5%" y="-5%" width="110%" height="110%">
      <feDropShadow dx="0" dy="3" stdDeviation="5" flood-color="#0f172a" flood-opacity="0.07"/>
    </filter>
    <marker id="arrowBlue" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2563eb"/>
    </marker>
    <marker id="arrowRed" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#dc2626"/>
    </marker>
    <marker id="arrowGreen" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#059669"/>
    </marker>
    <marker id="arrowPurple" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7c3aed"/>
    </marker>
  </defs>
  <rect width="{w}" height="{h}" fill="{BG}"/>
'''


def draw_node(x, y, col, label, r=17, font_size=13.5):
    return (
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="2.8" filter="url(#cardShadow)"/>\n'
        f'  <text x="{x:.1f}" y="{y+4.8:.1f}" text-anchor="middle" fill="#ffffff" font-size="{font_size}" font-weight="800">{label}</text>\n'
    )


def draw_chain_edge(x1, y1, x2, y2, c_a, c_b, sw=7):
    return (
        f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{c_a}" stroke-width="{sw}" stroke-linecap="round"/>\n'
        f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{c_b}" stroke-width="{sw}" stroke-dasharray="10,10" stroke-linecap="round"/>\n'
    )


def math_pill(x, y, w, h, text, bg="#f1f5f9", stroke="#cbd5e1", tc="#0f172a", fs=14):
    return (
        f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="10" fill="{bg}" stroke="{stroke}" stroke-width="1.6"/>\n'
        f'  <text x="{x+w/2:.1f}" y="{y+h/2+5:.1f}" text-anchor="middle" fill="{tc}" font-size="{fs}" font-weight="800">{text}</text>\n'
    )


def build_header_and_legend():
    s = ['  <!-- HEADER & LEGEND -->\n']
    s.append(f'  <text x="660" y="48" text-anchor="middle" fill="{TEXT_MAIN}" font-size="26" font-weight="800">Slide 4 (Pass 2B — Paint Up): Putting Back a 633 Patch via Kempe Swaps</text>\n')

    s.append(f'  <rect x="40" y="74" width="1240" height="52" rx="12" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.5" filter="url(#cardShadow)"/>\n')

    s.append(f'  <rect x="68" y="86" width="122" height="28" rx="7" fill="{ZONE_R}" stroke="#dc2626" stroke-width="1.8"/>\n')
    s.append(f'  <text x="129" y="105" text-anchor="middle" fill="#991b1b" font-size="13" font-weight="800">c ∈ Sₘ (m &gt; 0)</text>\n')
    s.append(f'  <text x="204" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">m Swaps Away</text>\n')

    s.append(f'  <rect x="365" y="86" width="122" height="28" rx="7" fill="{ZONE_G}" stroke="#059669" stroke-width="1.8"/>\n')
    s.append(f'  <text x="426" y="105" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">c* ∈ S₀ (m = 0)</text>\n')
    s.append(f'  <text x="502" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">0-Swap Target (extendsQ)</text>\n')

    s.append(draw_chain_edge(745, 100, 815, 100, C0, C2, sw=6.5))
    s.append(draw_node(745, 100, C0, "0", r=13, font_size=12))
    s.append(draw_node(815, 100, C2, "2", r=13, font_size=12))
    s.append(f'  <text x="840" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">Exterior Kempe Chain in G_ext (Catalan Chord)</text>\n')

    return "".join(s)


def build_panel_1():
    """Panel 1: Open the r-Ring Hole R in Colored M'."""
    s = ['  <!-- PANEL 1: Open r-Ring Hole R -->\n']
    px, py, pw, ph = 40, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">1. Open r-Ring Hole R</text>\n')
    s.append(math_pill(px + 355, py + 16, 222, 34, "M′ Colored   ⇒   c = c_ext|_R", ZONE_P, "#7c3aed", "#5b21b6", 13.5))

    # Left: Colored M' with temporary fan chords
    cx1, cy1 = px + 148, py + 265
    R_r = 96
    r1_pts = []
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        r1_pts.append((cx1 + R_r * math.cos(ang), cy1 + R_r * math.sin(ang)))
    s.append(f'  <circle cx="{cx1}" cy="{cy1}" r="{R_r}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="3"/>\n')
    for k in [2, 3, 4]:
        s.append(f'  <line x1="{r1_pts[0][0]:.1f}" y1="{r1_pts[0][1]:.1f}" x2="{r1_pts[k][0]:.1f}" y2="{r1_pts[k][1]:.1f}" stroke="#2563eb" stroke-width="2.5" stroke-dasharray="6,4"/>\n')
    cols_init = [C0, C1, C2, C3, C1, C2]
    lbls_init = ["0", "1", "2", "3", "1", "2"]
    for pt, col, lbl in zip(r1_pts, cols_init, lbls_init):
        s.append(draw_node(pt[0], pt[1], col, lbl, r=17))
    s.append(f'  <text x="{cx1}" y="{cy1+142}" text-anchor="middle" fill="#1e40af" font-size="15" font-weight="800">Reduced Map M′</text>\n')

    # Center Arrow
    s.append(f'  <line x1="{px+268}" y1="{cy1}" x2="{px+332}" y2="{cy1}" stroke="#7c3aed" stroke-width="4.5" marker-end="url(#arrowPurple)"/>\n')
    s.append(f'  <text x="{px+300}" y="{cy1-14}" text-anchor="middle" fill="#5b21b6" font-size="13" font-weight="800">open R</text>\n')

    # Right: Open Hole R with Uncolored K inside
    cx2, cy2 = px + 455, py + 265
    s.append(f'  <circle cx="{cx2}" cy="{cy2}" r="{R_r}" fill="#1e293b" stroke="{PURPLE}" stroke-width="3.5" stroke-dasharray="7,4"/>\n')
    s.append(f'  <text x="{cx2}" y="{cy2-4}" text-anchor="middle" fill="#ffffff" font-size="16" font-weight="800">Hole K</text>\n')
    s.append(f'  <text x="{cx2}" y="{cy2+18}" text-anchor="middle" fill="#cbd5e1" font-size="13.5" font-weight="700">(6 ≤ r ≤ 14)</text>\n')
    r2_pts = []
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        r2_pts.append((cx2 + R_r * math.cos(ang), cy2 + R_r * math.sin(ang)))
    for pt, col, lbl in zip(r2_pts, cols_init, lbls_init):
        s.append(draw_node(pt[0], pt[1], col, lbl, r=17))
    s.append(f'  <text x="{cx2}" y="{cy2+142}" text-anchor="middle" fill="#5b21b6" font-size="15" font-weight="800">Ring Coloring c on R</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "G_ext Colored   ⇒   Induced Ring Coloring  c : R → Fin 4", ZONE_P, "#7c3aed", "#5b21b6", 15))
    return "".join(s)


def build_panel_2():
    """Panel 2: Safe-Set Bullseye S_m -> ... -> S_1 -> S_0."""
    s = ['  <!-- PANEL 2: Safe-Set Bullseye -->\n']
    px, py, pw, ph = 675, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">2. Safe-Set Bullseye Sₘ → S₀</text>\n')
    s.append(math_pill(px + 345, py + 16, 232, 34, "S₀ ⊂ S₁ ⊂ … ⊂ S_k = 𝒞_r", ZONE_0, "#d97706", "#92400e", 13.5))

    # Left: c not in S_0
    cx1, cy1 = px + 145, py + 265
    R_r = 86
    s.append(f'  <circle cx="{cx1}" cy="{cy1}" r="{R_r}" fill="{ZONE_R}" stroke="#dc2626" stroke-width="3" stroke-dasharray="6,4"/>\n')
    r1_pts = []
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        r1_pts.append((cx1 + R_r * math.cos(ang), cy1 + R_r * math.sin(ang)))
    cols_init = [C0, C1, C2, C3, C1, C2]
    lbls_init = ["0", "1", "2", "3", "1", "2"]
    for pt, col, lbl in zip(r1_pts, cols_init, lbls_init):
        s.append(draw_node(pt[0], pt[1], col, lbl, r=16))
    s.append(f'  <text x="{cx1}" y="{cy1-4}" text-anchor="middle" fill="#991b1b" font-size="16" font-weight="900">c ∉ S₀</text>\n')
    s.append(f'  <text x="{cx1}" y="{cy1+18}" text-anchor="middle" fill="#dc2626" font-size="13" font-weight="800">(Clash in K)</text>\n')
    s.append(f'  <text x="{cx1}" y="{cy1+142}" text-anchor="middle" fill="#991b1b" font-size="15" font-weight="800">extendsQ cf c = false</text>\n')

    # Right: Large Concentric Bullseye S_m -> S_1 -> S_0
    bx_c, by_c = px + 445, py + 265
    s.append(f'  <circle cx="{bx_c}" cy="{by_c}" r="118" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="2.5"/>\n')
    s.append(f'  <text x="{bx_c}" y="{by_c-92}" text-anchor="middle" fill="#5b21b6" font-size="13.5" font-weight="800">Sₘ (m swaps)</text>\n')
    s.append(f'  <circle cx="{bx_c}" cy="{by_c}" r="82" fill="{ZONE_1}" stroke="#2563eb" stroke-width="2.5"/>\n')
    s.append(f'  <text x="{bx_c}" y="{by_c-56}" text-anchor="middle" fill="#1e40af" font-size="13.5" font-weight="800">S₁ (1 swap)</text>\n')
    s.append(f'  <circle cx="{bx_c}" cy="{by_c}" r="46" fill="{ZONE_G}" stroke="#059669" stroke-width="3"/>\n')
    s.append(f'  <text x="{bx_c}" y="{by_c-2}" text-anchor="middle" fill="#065f46" font-size="16" font-weight="900">S₀</text>\n')
    s.append(f'  <text x="{bx_c}" y="{by_c+16}" text-anchor="middle" fill="#065f46" font-size="12" font-weight="800">(0 swaps)</text>\n')

    # Red trajectory arrow stepping inward from S_m -> S_1 -> S_0
    s.append(f'  <line x1="{bx_c+100}" y1="{by_c+40}" x2="{bx_c+42}" y2="{by_c+16}" stroke="#dc2626" stroke-width="4" marker-end="url(#arrowRed)"/>\n')
    s.append(draw_node(bx_c + 100, by_c + 40, C1, "c", r=14, font_size=12.5))
    s.append(f'  <text x="{bx_c}" y="{by_c+142}" text-anchor="middle" fill="#065f46" font-size="15" font-weight="800">GoodT Bullseye</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "(B_k &amp;&amp;&amp; target) == 0   ⇒   ∀ c,  ∃ m ≤ k,  c ∈ Sₘ", ZONE_0, "#d97706", "#92400e", 15))
    return "".join(s)


def build_panel_3():
    """Panel 3: Flip Exterior Kempe Chains in G_ext (S_m -> S_{m-1} -> ... -> S_0)."""
    s = ['  <!-- PANEL 3: Exterior Kempe Flips -->\n']
    px, py, pw, ph = 40, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">3. Flip Exterior Kempe Chains</text>\n')
    s.append(math_pill(px + 355, py + 16, 222, 34, "Sₘ  ──flip──►  Sₘ₋₁  ──►  S₀", ZONE_1, "#2563eb", "#1e40af", 13.5))

    # Left: Before Flip (c in S_1 with exterior (0,2)-arch connecting r0 and r5)
    cx1, cy1 = px + 148, py + 275
    R_r = 86
    r1_pts = []
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        r1_pts.append((cx1 + R_r * math.cos(ang), cy1 + R_r * math.sin(ang)))
    s.append(f'  <path d="M {r1_pts[5][0]:.1f},{r1_pts[5][1]:.1f} Q {cx1-96:.1f},{cy1-155:.1f} {r1_pts[0][0]:.1f},{r1_pts[0][1]:.1f}" fill="none" stroke="{C0}" stroke-width="8.5" stroke-linecap="round"/>\n')
    s.append(f'  <path d="M {r1_pts[5][0]:.1f},{r1_pts[5][1]:.1f} Q {cx1-96:.1f},{cy1-155:.1f} {r1_pts[0][0]:.1f},{r1_pts[0][1]:.1f}" fill="none" stroke="{C2}" stroke-width="8.5" stroke-dasharray="10,10" stroke-linecap="round"/>\n')
    s.append(f'  <circle cx="{cx1}" cy="{cy1}" r="{R_r}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="3" stroke-dasharray="6,4"/>\n')
    cols_b = [C0, C1, C2, C3, C1, C2]
    lbls_b = ["0", "1", "2", "3", "1", "2"]
    for pt, col, lbl in zip(r1_pts, cols_b, lbls_b):
        s.append(draw_node(pt[0], pt[1], col, lbl, r=16.5))
    s.append(f'  <text x="{cx1}" y="{cy1+6}" text-anchor="middle" fill="#1e40af" font-size="16" font-weight="900">c ∈ S₁</text>\n')
    s.append(f'  <text x="{cx1}" y="{cy1+132}" text-anchor="middle" fill="#1e40af" font-size="15" font-weight="800">(0,2)-Arch in G_ext</text>\n')

    # Center Arrow
    s.append(f'  <line x1="{px+268}" y1="{cy1}" x2="{px+332}" y2="{cy1}" stroke="#059669" stroke-width="4.5" marker-end="url(#arrowGreen)"/>\n')
    s.append(f'  <text x="{px+300}" y="{cy1-14}" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">swap 0↔2</text>\n')

    # Right: After Flip (c* in S_0!)
    cx2, cy2 = px + 455, py + 275
    r2_pts = []
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        r2_pts.append((cx2 + R_r * math.cos(ang), cy2 + R_r * math.sin(ang)))
    s.append(f'  <circle cx="{cx2}" cy="{cy2}" r="{R_r}" fill="{ZONE_G}" stroke="#059669" stroke-width="3.5"/>\n')
    cols_a = [C2, C1, C2, C3, C1, C0]
    lbls_a = ["2", "1", "2", "3", "1", "0"]
    for pt, col, lbl in zip(r2_pts, cols_a, lbls_a):
        s.append(draw_node(pt[0], pt[1], col, lbl, r=16.5))
    s.append(f'  <text x="{cx2}" y="{cy2-2}" text-anchor="middle" fill="#065f46" font-size="16" font-weight="900">c* ∈ S₀  ✓</text>\n')
    s.append(f'  <text x="{cx2}" y="{cy2+18}" text-anchor="middle" fill="#059669" font-size="13" font-weight="800">extendsQ = true</text>\n')
    s.append(f'  <text x="{cx2}" y="{cy2+132}" text-anchor="middle" fill="#065f46" font-size="15" font-weight="800">r₀: 0→2 ,  r₅: 2→0</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "good_soundT :  GoodT mt cf c   ⇒   ∃ c* ∈ S₀  (m Exterior Swaps)", ZONE_1, "#2563eb", "#1e40af", 15))
    return "".join(s)


def build_panel_4():
    """Panel 4: Paint the 633 Configuration Interior (M.graph.Colorable 4)."""
    s = ['  <!-- PANEL 4: Paint 633 Interior -->\n']
    px, py, pw, ph = 675, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+28}" y="{py+40}" fill="{TEXT_MAIN}" font-size="20" font-weight="800">4. Paint 633 Interior K</text>\n')
    s.append(math_pill(px + 345, py + 16, 232, 34, "c* ∈ S₀   ⇒   seedK3 Witness", ZONE_G, "#059669", "#065f46", 13.5))

    # Giant, centered diagram of the restored 633 configuration properly 4-colored on every edge!
    cx, cy = px + 302, py + 265
    R_ring = 142
    s.append(f'  <circle cx="{cx}" cy="{cy}" r="{R_ring}" fill="{ZONE_G}" stroke="#059669" stroke-width="4"/>\n')

    r_pts = []
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        r_pts.append((cx + R_ring * math.cos(ang), cy + R_ring * math.sin(ang)))
    i_pts = [(cx, cy - 60), (cx + 64, cy), (cx, cy + 60), (cx - 64, cy)]

    for rk, ik in [(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2), (4, 3), (5, 3), (5, 0)]:
        s.append(f'  <line x1="{r_pts[rk][0]:.1f}" y1="{r_pts[rk][1]:.1f}" x2="{i_pts[ik][0]:.1f}" y2="{i_pts[ik][1]:.1f}" stroke="#059669" stroke-width="2.8"/>\n')

    s.append(f'  <polygon points="{i_pts[0][0]},{i_pts[0][1]} {i_pts[1][0]},{i_pts[1][1]} {i_pts[2][0]},{i_pts[2][1]} {i_pts[3][0]},{i_pts[3][1]}" fill="#bbf7d0" stroke="#059669" stroke-width="3.5"/>\n')
    s.append(f'  <line x1="{i_pts[1][0]}" y1="{i_pts[1][1]}" x2="{i_pts[3][0]}" y2="{i_pts[3][1]}" stroke="#059669" stroke-width="3.5"/>\n')

    r_cols = [C2, C1, C2, C3, C1, C0]
    r_lbls = ["2", "1", "2", "3", "1", "0"]
    for pt, col, lbl in zip(r_pts, r_cols, r_lbls):
        s.append(draw_node(pt[0], pt[1], col, lbl, r=20, font_size=15))

    i_cols = [C1, C0, C2, C3]
    i_lbls = ["1", "0", "2", "3"]
    for pt, col, lbl in zip(i_pts, i_cols, i_lbls):
        s.append(draw_node(pt[0], pt[1], col, lbl, r=20, font_size=15))

    # Side badges
    s.append(math_pill(px + 28, py + 115, 126, 34, "Ring R ∈ S₀", ZONE_G, "#059669", "#065f46", 13))
    s.append(math_pill(px + 435, py + 115, 142, 34, "Interior K Filled", "#059669", "#047857", "#ffffff", 13))

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "∀ (u, v) ∈ E(M),  c(u) ≠ c(v)   ⇒   M.graph.Colorable 4  ✓", "#059669", "#047857", "#ffffff", 15.5))
    return "".join(s)


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    svg = (
        svg_header()
        + build_header_and_legend()
        + build_panel_1()
        + build_panel_2()
        + build_panel_3()
        + build_panel_4()
        + "</svg>\n"
    )
    SVG_PATH.write_text(svg, encoding="utf-8")
    print("Wrote", SVG_PATH)


if __name__ == "__main__":
    main()
```

### E. Part B Proof Blocks Generator ([`docs/navigator/how_lean_proves_every_graph.svg`](docs/navigator/how_lean_proves_every_graph.svg))

```python
from pathlib import Path

OUT_DIR = Path("/Users/fulkanjou/GraphColour/docs/navigator")
SVG_PATH = OUT_DIR / "how_lean_proves_every_graph.svg"

C0 = "#1d4ed8"       # Blue
C1 = "#dc2626"       # Red
C2 = "#d97706"       # Amber
C3 = "#059669"       # Green
DARK = "#1e293b"     # Dark slate
PURPLE = "#7c3aed"   # Purple

ZONE_0 = "#fef3c7"
ZONE_0_STROKE = "#d97706"
ZONE_1 = "#dbeafe"
ZONE_1_STROKE = "#2563eb"
ZONE_G = "#dcfce7"
ZONE_G_STROKE = "#059669"
ZONE_P = "#f3e8ff"
ZONE_P_STROKE = "#7c3aed"
ZONE_R = "#fef2f2"
ZONE_R_STROKE = "#dc2626"

BG = "#f8fafc"
CARD_BG = "#ffffff"
CARD_BORDER = "#cbd5e1"
TEXT_MAIN = "#0f172a"
TEXT_MUTED = "#475569"
FONT = "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"


def svg_header(w=1320, h=1320):
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{FONT}">
  <defs>
    <filter id="cardShadow" x="-5%" y="-5%" width="110%" height="110%">
      <feDropShadow dx="0" dy="3" stdDeviation="5" flood-color="#0f172a" flood-opacity="0.07"/>
    </filter>
    <marker id="arrowBlue" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2563eb"/>
    </marker>
    <marker id="arrowAmber" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#d97706"/>
    </marker>
    <marker id="arrowGreen" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#059669"/>
    </marker>
    <marker id="arrowPurple" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7c3aed"/>
    </marker>
    <marker id="arrowDark" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#334155"/>
    </marker>
  </defs>
  <rect width="{w}" height="{h}" fill="{BG}"/>
'''


def draw_node(x, y, col, label, r=15, font_size=13):
    return (
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="2.5" filter="url(#cardShadow)"/>\n'
        f'  <text x="{x:.1f}" y="{y+4.5:.1f}" text-anchor="middle" fill="#ffffff" font-size="{font_size}" font-weight="800">{label}</text>\n'
    )


def build_header_and_legend():
    s = ['  <!-- HEADER & LEGEND -->\n']
    s.append(f'  <text x="660" y="42" text-anchor="middle" fill="{TEXT_MAIN}" font-size="23.5" font-weight="800">How Does Lean Prove Every Planar Graph Can Be 4-Coloured? (4 Static Proof Blocks)</text>\n')
    s.append(f'  <text x="660" y="68" text-anchor="middle" fill="{TEXT_MUTED}" font-size="14.2">Checked once at compile time in Lean 4\'s pure C++ kernel (by decide +kernel, 0 native_decide, 215 modules, 95,085 LOC)</text>\n')

    s.append(f'  <rect x="40" y="84" width="1240" height="52" rx="12" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.5" filter="url(#cardShadow)"/>\n')

    badges = [
        (60, 275, ZONE_1, ZONE_1_STROKE, "#1e40af", "Block 1: 𝔽₂ Homology &amp; Euler"),
        (360, 290, ZONE_0, ZONE_0_STROKE, "#92400e", "Block 2: 35 Rules &amp; [5..9]⁵ᵈ Trees"),
        (675, 280, ZONE_G, ZONE_G_STROKE, "#065f46", "Block 3: seedK3 → 79 Prime Tangles"),
        (980, 280, ZONE_P, ZONE_P_STROKE, "#5b21b6", "Block 4: Bit-Parallel Kempe Closure"),
    ]
    for bx, bw, bg, st, tc, lbl in badges:
        s.append(f'  <rect x="{bx}" y="95" width="{bw}" height="30" rx="8" fill="{bg}" stroke="{st}" stroke-width="1.6"/>\n')
        s.append(f'  <text x="{bx+bw/2}" y="115" text-anchor="middle" fill="{tc}" font-size="13" font-weight="800">{lbl}</text>\n')

    return "".join(s)


def build_panel_1():
    """Panel 1 (Top-Left): Block 1 — F2 SphericalMap Foundation: Euler (+120) & Catalan Ring Law."""
    s = ['  <!-- PANEL 1: Block 1 F2 Homological Foundation -->\n']
    px, py, pw, ph = 40, 155, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')

    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">Block 1: 𝔽₂ SphericalMap Foundation (SimpleGraph/PlaneMap/)</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13">Replaces continuous ℝ² curves with one algebraic law: H₁(Σ; 𝔽₂) = 0 (every even cycle fills faces).</text>\n')

    # Top Banner: The F2 Chain Complex
    bx, by, bw, bh = px + 22, py + 74, 561, 64
    s.append(f'  <rect x="{bx}" y="{by}" width="{bw}" height="{bh}" rx="10" fill="{ZONE_1}" stroke="{ZONE_1_STROKE}" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{bx+bw/2}" y="{by+25}" text-anchor="middle" fill="#1e40af" font-size="13.5" font-weight="800">Homological Spherical Carrier:  𝔽₂^Face  ──∂₂──►  𝔽₂^Edge  ──∂₁──►  𝔽₂^Vertex</text>\n')
    s.append(f'  <text x="{bx+bw/2}" y="{by+47}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="12" font-weight="700">RotationSystem.Fills:  ker(∂₁) = im(∂₂)   (Every closed walk is a mod-2 sum of face bits c : Face → ℤ₂)</text>\n')

    # Left Subbox: Law 1A (F2 Euler Formula -> Total Curvature +120)
    lx, ly, lw, lh = px + 22, py + 154, 270, 262
    s.append(f'  <rect x="{lx}" y="{ly}" width="{lw}" height="{lh}" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <rect x="{lx+12}" y="{ly+12}" width="246" height="26" rx="6" fill="{ZONE_0}" stroke="{ZONE_0_STROKE}" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{lx+135}" y="{ly+29}" text-anchor="middle" fill="#92400e" font-size="12.2" font-weight="800">Law 1A: 𝔽₂ Euler Bound (EulerSharp)</text>\n')

    # Formula steps inside Law 1A
    s.append(f'  <rect x="{lx+16}" y="{ly+50}" width="238" height="44" rx="8" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{lx+135}" y="{ly+69}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="12" font-weight="800">Rank-Nullity on ∂₁, ∂₂ over 𝔽₂:</text>\n')
    s.append(f'  <text x="{lx+135}" y="{ly+86}" text-anchor="middle" fill="#1e40af" font-size="12.5" font-weight="800">|E| + 2 ≤ |V| + |Face|   (3|Face| = 2|E|)</text>\n')

    s.append(f'  <line x1="{lx+135}" y1="{ly+98}" x2="{lx+135}" y2="{ly+120}" stroke="#d97706" stroke-width="2.5" marker-end="url(#arrowAmber)"/>\n')

    s.append(f'  <rect x="{lx+16}" y="{ly+124}" width="238" height="58" rx="8" fill="{ZONE_0}" stroke="{ZONE_0_STROKE}" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{lx+135}" y="{ly+146}" text-anchor="middle" fill="#92400e" font-size="12.5" font-weight="800">Global Gauss–Bonnet Curvature:</text>\n')
    s.append(f'  <text x="{lx+135}" y="{ly+168}" text-anchor="middle" fill="#b45309" font-size="14" font-weight="900">∑ 10 · (6 − deg(v)) ≥ +120</text>\n')

    s.append(f'  <text x="{lx+135}" y="{ly+208}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.5" font-weight="700">Feeds Block 2: Guarantees some</text>\n')
    s.append(f'  <text x="{lx+135}" y="{ly+225}" text-anchor="middle" fill="#dc2626" font-size="11.5" font-weight="800">vertex v retains Charge &gt; 0</text>\n')
    s.append(f'  <text x="{lx+135}" y="{ly+242}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.5" font-weight="700">after any skew-symmetric flow!</text>\n')

    # Right Subbox: Law 1B (F2 Ring Jordan -> Catalan Non-Crossing Matchings)
    rx, ry, rw, rh = px + 313, py + 154, 270, 262
    s.append(f'  <rect x="{rx}" y="{ry}" width="{rw}" height="{rh}" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <rect x="{rx+12}" y="{ry+12}" width="246" height="26" rx="6" fill="{ZONE_P}" stroke="{ZONE_P_STROKE}" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{rx+135}" y="{ry+29}" text-anchor="middle" fill="#5b21b6" font-size="12.2" font-weight="800">Law 1B: Catalan Ring Law (RingChains)</text>\n')

    # Draw mini ring with non-crossing chords
    cx, cy, R = rx + 135, ry + 114, 54
    s.append(f'  <circle cx="{cx}" cy="{cy}" r="{R}" fill="#ffffff" stroke="#475569" stroke-width="2.5" stroke-dasharray="5,3"/>\n')
    import math
    pts = []
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        pts.append((cx + R * math.cos(ang), cy + R * math.sin(ang)))
    # Non-crossing chords: (0, 3) blue-red wall, (1, 2) right chord, (4, 5) left chord
    s.append(f'  <line x1="{pts[0][0]:.1f}" y1="{pts[0][1]:.1f}" x2="{pts[3][0]:.1f}" y2="{pts[3][1]:.1f}" stroke="{C0}" stroke-width="5"/>\n')
    s.append(f'  <path d="M {pts[1][0]:.1f},{pts[1][1]:.1f} Q {cx+20:.1f},{cy:.1f} {pts[2][0]:.1f},{pts[2][1]:.1f}" fill="none" stroke="{C2}" stroke-width="4.5"/>\n')
    s.append(f'  <path d="M {pts[5][0]:.1f},{pts[5][1]:.1f} Q {cx-20:.1f},{cy:.1f} {pts[4][0]:.1f},{pts[4][1]:.1f}" fill="none" stroke="{C3}" stroke-width="4.5"/>\n')
    cols = [C0, C2, C3, C1, C2, C3]
    for pt, col in zip(pts, cols):
        s.append(f'  <circle cx="{pt[0]:.1f}" cy="{pt[1]:.1f}" r="8" fill="{col}" stroke="#ffffff" stroke-width="2"/>\n')

    s.append(f'  <text x="{rx+135}" y="{ry+192}" text-anchor="middle" fill="#5b21b6" font-size="12" font-weight="800">Exterior G_ext Is Unknown, BUT:</text>\n')
    s.append(f'  <text x="{rx+135}" y="{ry+210}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.3">By 𝔽₂ Jordan separation, its Kempe chains</text>\n')
    s.append(f'  <text x="{rx+135}" y="{ry+227}" text-anchor="middle" fill="#5b21b6" font-size="11.5" font-weight="800">must form one of the Cᵣ₋₁ non-crossing</text>\n')
    s.append(f'  <text x="{rx+135}" y="{ry+244}" text-anchor="middle" fill="#5b21b6" font-size="11.5" font-weight="800">Catalan matchings! (Feeds Block 4)</text>\n')

    # Bottom takeaway pill
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11.2" font-weight="700">Takeaway: Block 1 supplies our two topological laws: +120 Euler charge &amp; Catalan ring matchings.</text>\n')

    return "".join(s)


def build_panel_2():
    """Panel 2 (Top-Right): Block 2 — Discharging & 1-Root [5..9]^5d Trees (Pass 1 Never Gets Stuck)."""
    s = ['  <!-- PANEL 2: Block 2 Discharging & 2-Ball Trees -->\n']
    px, py, pw, ph = 675, 155, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')

    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">Block 2: Discharging &amp; [5..9]⁵ᵈ Trees (Pass 1 Never Fails)</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13">Proves that every vertex v with Final Charge &gt; 0 holds one of the 633 configurations in its 2-ball.</text>\n')

    # Top Strip: d >= 15 Cutoff (KarpPure66.lean)
    tx, ty, tw, th = px + 22, py + 74, 561, 82
    s.append(f'  <rect x="{tx}" y="{ty}" width="{tw}" height="{th}" rx="10" fill="{ZONE_R}" stroke="{ZONE_R_STROKE}" stroke-width="1.6"/>\n')
    s.append(f'  <text x="{tx+16}" y="{ty+23}" fill="#991b1b" font-size="12.2" font-weight="800">1. Eliminate All Degrees d ≥ 15 in One Shot (KarpPure66.lean + SphericalKirchhoffKarp.lean):</text>\n')
    s.append(f'  <text x="{tx+16}" y="{ty+44}" fill="{TEXT_MAIN}" font-size="11.3">• Checks all 5⁵ = 3,125 1-ring degree windows + outer 2-ball variables: max incoming per spoke is cpVal ≤ +6.</text>\n')
    s.append(f'  <text x="{tx+16}" y="{ty+66}" fill="#dc2626" font-size="11.5" font-weight="800">• Final Charge(v) ≤ 10(6 − d) + 6d = 60 − 4d ≤ 0 for d ≥ 15  ⇒  Any v with Charge &gt; 0 has 5 ≤ d ≤ 14!</text>\n')

    # Bottom Box: 5 <= d <= 14 Single-Root B2Node Decision Tree (57 Damped* Shards, 439,558 Leaves)
    bx, by, bw, bh = px + 22, py + 170, 561, 246
    s.append(f'  <rect x="{bx}" y="{by}" width="{bw}" height="{bh}" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{bx+bw/2}" y="{by+24}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11.8" font-weight="800">2. Degrees 5 ≤ d ≤ 14: 1-Root 2-Ball Interval Tree (57 Damped* Shards, 439,558 Leaves)</text>\n')

    # Root node [5..9]^5d
    rx_mid = bx + bw / 2
    ry_top = by + 40
    s.append(f'  <rect x="{rx_mid-140}" y="{ry_top}" width="280" height="32" rx="8" fill="{DARK}" stroke="#475569" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{rx_mid}" y="{ry_top+21}" text-anchor="middle" fill="#ffffff" font-size="12.2" font-weight="800">Unconstrained Root Box: [5..9]⁵ᵈ (All 2-Balls)</text>\n')

    # Internal split node B2Node.S
    sy_mid = ry_top + 56
    s.append(f'  <line x1="{rx_mid}" y1="{ry_top+32}" x2="{rx_mid}" y2="{sy_mid}" stroke="#334155" stroke-width="2.2" marker-end="url(#arrowDark)"/>\n')
    s.append(f'  <rect x="{rx_mid-168}" y="{sy_mid}" width="336" height="30" rx="8" fill="#ffffff" stroke="#475569" stroke-width="1.6"/>\n')
    s.append(f'  <text x="{rx_mid}" y="{sy_mid+20}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11.5" font-weight="800">B2Node.S x mid: Split 2-Ball Slot x ∈ [5..mid] | [mid+1..9]</text>\n')

    # 3 Leaf Outcomes at bottom of tree
    ly_bot = sy_mid + 62
    l1x, l2x, l3x = bx + 98, bx + 280, bx + 462
    for tx_pt, col_arr in [(l1x, "#2563eb"), (l2x, "#7c3aed"), (l3x, "#059669")]:
        s.append(f'  <line x1="{rx_mid}" y1="{sy_mid+30}" x2="{tx_pt}" y2="{ly_bot}" stroke="{col_arr}" stroke-width="2.2"/>\n')

    # Leaf 1: .Z (Charge <= 0)
    s.append(f'  <rect x="{bx+14}" y="{ly_bot}" width="168" height="72" rx="8" fill="{ZONE_1}" stroke="{ZONE_1_STROKE}" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{l1x}" y="{ly_bot+20}" text-anchor="middle" fill="#1e40af" font-size="12" font-weight="800">Leaf .Z (Charge ≤ 0)</text>\n')
    s.append(f'  <text x="{l1x}" y="{ly_bot+38}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11">Mutex-clique incoming</text>\n')
    s.append(f'  <text x="{l1x}" y="{ly_bot+54}" text-anchor="middle" fill="#1e40af" font-size="11" font-weight="700">− forced out ≤ 0 (Pruned!)</text>\n')

    # Leaf 2: .C / .G (Dihedral Symmetry Jump)
    s.append(f'  <rect x="{bx+196}" y="{ly_bot}" width="168" height="72" rx="8" fill="{ZONE_P}" stroke="{ZONE_P_STROKE}" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{l2x}" y="{ly_bot+20}" text-anchor="middle" fill="#5b21b6" font-size="12" font-weight="800">Leaf .C / .G (Symmetry)</text>\n')
    s.append(f'  <text x="{l2x}" y="{ly_bot+38}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11">Rotated/mirrored copy</text>\n')
    s.append(f'  <text x="{l2x}" y="{ly_bot+54}" text-anchor="middle" fill="#5b21b6" font-size="11" font-weight="700">of 6,245 gauge checkpoints</text>\n')

    # Leaf 3: .E eid (Forced 633 Config Match!)
    s.append(f'  <rect x="{bx+378}" y="{ly_bot}" width="168" height="72" rx="8" fill="{ZONE_G}" stroke="{ZONE_G_STROKE}" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{l3x}" y="{ly_bot+20}" text-anchor="middle" fill="#065f46" font-size="12" font-weight="800">Leaf .E eid (633 Match!)</text>\n')
    s.append(f'  <text x="{l3x}" y="{ly_bot+38}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11">verifyEmbPure + condForced</text>\n')
    s.append(f'  <text x="{l3x}" y="{ly_bot+54}" text-anchor="middle" fill="#065f46" font-size="11" font-weight="800">Forces 1 of 633 Configs ✓</text>\n')

    # Bottom takeaway pill
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11.2" font-weight="700">Takeaway: Every surviving positive-charge leaf (.E) is kernel-certified to embed one of the 633 patches.</text>\n')

    return "".join(s)


def build_panel_3():
    """Panel 3 (Bottom-Left): Block 3 — Single-Triangle (seedK3) Tangle Synthesis of All 633 Interiors."""
    s = ['  <!-- PANEL 3: Block 3 seedK3 Tangle Synthesis -->\n']
    px, py, pw, ph = 40, 680, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')

    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">Block 3: Single-Triangle (seedK3) Tangle Synthesis</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13">Derives the valid 0-swap ring colorings S₀ of all 633 patches deductively from a single triangle K₃.</text>\n')

    # 3-Column pipeline: [1. Single Triangle seedK3] ---> [2. 79 Prime 4-Strand Tangles] ---> [3. All 633 Config Masks S₀]
    y_box = py + 82
    h_box = 235

    # Col 1: seedK3
    c1x = px + 22
    s.append(f'  <rect x="{c1x}" y="{y_box}" width="166" height="{h_box}" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <rect x="{c1x+10}" y="{y_box+10}" width="146" height="24" rx="6" fill="{ZONE_G}" stroke="{ZONE_G_STROKE}" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{c1x+83}" y="{y_box+26}" text-anchor="middle" fill="#065f46" font-size="12" font-weight="800">1. Single Seed K₃</text>\n')

    tx, ty = c1x + 83, y_box + 105
    t_pts = [(tx, ty - 42), (tx + 44, ty + 30), (tx - 44, ty + 30)]
    s.append(f'  <polygon points="{t_pts[0][0]},{t_pts[0][1]} {t_pts[1][0]},{t_pts[1][1]} {t_pts[2][0]},{t_pts[2][1]}" fill="#bbf7d0" stroke="#059669" stroke-width="3"/>\n')
    s.append(draw_node(t_pts[0][0], t_pts[0][1], C0, "0", r=14))
    s.append(draw_node(t_pts[1][0], t_pts[1][1], C1, "1", r=14))
    s.append(draw_node(t_pts[2][0], t_pts[2][1], C2, "2", r=14))

    s.append(f'  <text x="{c1x+83}" y="{y_box+175}" text-anchor="middle" fill="#065f46" font-size="12" font-weight="800">K3Prog.seedK3</text>\n')
    s.append(f'  <text x="{c1x+83}" y="{y_box+194}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11">3 distinct colors on K₃</text>\n')
    s.append(f'  <text x="{c1x+83}" y="{y_box+211}" text-anchor="middle" fill="#059669" font-size="11" font-weight="700">(Klein ℤ₂×ℤ₂ gauge)</text>\n')

    # Arrow 1 -> 2
    s.append(f'  <line x1="{c1x+170}" y1="{y_box+118}" x2="{c1x+198}" y2="{y_box+118}" stroke="#059669" stroke-width="3" marker-end="url(#arrowGreen)"/>\n')

    # Col 2: 79 Prime Tangles
    c2x = px + 222
    s.append(f'  <rect x="{c2x}" y="{y_box}" width="166" height="{h_box}" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <rect x="{c2x+10}" y="{y_box+10}" width="146" height="24" rx="6" fill="{ZONE_1}" stroke="{ZONE_1_STROKE}" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{c2x+83}" y="{y_box+26}" text-anchor="middle" fill="#1e40af" font-size="12" font-weight="800">2. 79 Prime Tangles</text>\n')

    # Draw two glued triangles inside a 4-strand box
    gx, gy = c2x + 83, y_box + 105
    p_top, p_bot, p_left, p_right = (gx, gy - 44), (gx, gy + 44), (gx - 48, gy), (gx + 48, gy)
    s.append(f'  <polygon points="{p_top[0]},{p_top[1]} {p_right[0]},{p_right[1]} {p_bot[0]},{p_bot[1]} {p_left[0]},{p_left[1]}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="2.5"/>\n')
    s.append(f'  <line x1="{p_top[0]}" y1="{p_top[1]}" x2="{p_bot[0]}" y2="{p_bot[1]}" stroke="#2563eb" stroke-width="2.5" stroke-dasharray="4,3"/>\n')
    for pt, lbl in [(p_top, "a"), (p_right, "b"), (p_bot, "c"), (p_left, "d")]:
        s.append(draw_node(pt[0], pt[1], C0, lbl, r=12, font_size=11.5))

    s.append(f'  <text x="{c2x+83}" y="{y_box+175}" text-anchor="middle" fill="#1e40af" font-size="12" font-weight="800">mul (Glue) + elim (∃v)</text>\n')
    s.append(f'  <text x="{c2x+83}" y="{y_box+194}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11">Synthesizes all 79 tables</text>\n')
    s.append(f'  <text x="{c2x+83}" y="{y_box+211}" text-anchor="middle" fill="#1e40af" font-size="11" font-weight="700">(17,620 canonical entries)</text>\n')

    # Arrow 2 -> 3
    s.append(f'  <line x1="{c2x+170}" y1="{y_box+118}" x2="{c2x+198}" y2="{y_box+118}" stroke="#2563eb" stroke-width="3" marker-end="url(#arrowBlue)"/>\n')

    # Col 3: All 633 Configs Initial Safe Set S_0
    c3x = px + 422
    s.append(f'  <rect x="{c3x}" y="{y_box}" width="161" height="{h_box}" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <rect x="{c3x+10}" y="{y_box+10}" width="141" height="24" rx="6" fill="{ZONE_P}" stroke="{ZONE_P_STROKE}" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{c3x+80}" y="{y_box+26}" text-anchor="middle" fill="#5b21b6" font-size="12" font-weight="800">3. 633 Initial Sets S₀</text>\n')

    rx_c, ry_c = c3x + 80, y_box + 105
    s.append(f'  <circle cx="{rx_c}" cy="{ry_c}" r="44" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="2.5"/>\n')
    s.append(f'  <text x="{rx_c}" y="{ry_c-4}" text-anchor="middle" fill="#5b21b6" font-size="13" font-weight="900">S₀ = initG0</text>\n')
    s.append(f'  <text x="{rx_c}" y="{ry_c+14}" text-anchor="middle" fill="#6d28d9" font-size="11" font-weight="700">(6 ≤ r ≤ 14)</text>\n')

    s.append(f'  <text x="{c3x+80}" y="{y_box+175}" text-anchor="middle" fill="#5b21b6" font-size="12" font-weight="800">Gluing Words W</text>\n')
    s.append(f'  <text x="{c3x+80}" y="{y_box+194}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11">249 D + 333 CF + 51 CM</text>\n')
    s.append(f'  <text x="{c3x+80}" y="{y_box+211}" text-anchor="middle" fill="#5b21b6" font-size="11" font-weight="700">0-swap ring bitmask S₀</text>\n')

    # Bottom Explanation Strip inside Panel 3
    s.append(f'  <rect x="{px+22}" y="{py+332}" width="561" height="86" rx="10" fill="#ecfdf5" stroke="#059669" stroke-width="1.4"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+355}" text-anchor="middle" fill="#065f46" font-size="12.2" font-weight="800">Why This Replaces 633 Separate Backtracking Solvers (K3SynthPure79 &amp; K3SynthDict79):</text>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+375}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11.2">Instead of trusting an external C solver to enumerate interior colorings of 633 graphs, Lean verifies</text>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+393}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11.2">that all 79 prime tangle programs start at seedK3 and cover every atom edge (all79_progs_cover_atom_graphs),</text>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+410}" text-anchor="middle" fill="#065f46" font-size="11.2" font-weight="800">deductively proving valid ring-coloring extension for every configuration from a single triangle!</text>\n')

    # Bottom takeaway pill
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11.2" font-weight="700">Takeaway: Block 3 synthesizes the initial 0-swap ring colorings S₀ of all 633 configurations from seedK3.</text>\n')

    return "".join(s)


def build_panel_4():
    """Panel 4 (Bottom-Right): Block 4 — Bit-Parallel Catalan Kempe Closure (Pass 2 Never Gets Trapped)."""
    s = ['  <!-- PANEL 4: Block 4 Bit-Parallel Catalan Kempe Closure -->\n']
    px, py, pw, ph = 675, 680, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')

    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">Block 4: Bit-Parallel Kempe Closure (Pass 2 Never Traps)</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13">Packs all |𝒞₁₄| = 199,291 ring colorings into a GMP Nat bitmask and peels off bad colorings B_m → 0.</text>\n')

    # Top Diagram: Shrinking Bad Bitmask B_0 -> B_1 -> ... -> B_k = 0 (Expanding Safe Set S_0 subset S_1 subset ... = C_r)
    bx, by, bw, bh = px + 22, py + 76, 561, 162
    s.append(f'  <rect x="{bx}" y="{by}" width="{bw}" height="{bh}" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{bx+bw/2}" y="{by+23}" text-anchor="middle" fill="#5b21b6" font-size="12.2" font-weight="800">Adversarial Fixed-Point Loop (runKempeLoop in PureTangleKempe.lean &amp; PureCerts00..63):</text>\n')

    # 4 Boxes showing S_0 (0 swaps) -> S_1 (1 swap) -> ... -> S_k = All Colorings (Bad B_k = 0!)
    steps = [
        (bx + 16, "Round 0 (S₀)", "0 Swaps Needed", "B₀ = 𝒞_r \\ S₀", ZONE_G, "#059669", "#065f46"),
        (bx + 154, "Round 1 (S₁)", "≤ 1 Swap Needed", "B₁ = kempeStep B₀", ZONE_1, "#2563eb", "#1e40af"),
        (bx + 292, "Round m (S_m)", "≤ m Swaps Needed", "Pascal/Butterfly Nat", ZONE_1, "#2563eb", "#1e40af"),
        (bx + 430, "Final Round k", "(B_k &amp;&amp;&amp; target) == 0", "0 Bad Left! (S_k = 𝒞_r)", ZONE_P, "#7c3aed", "#5b21b6"),
    ]
    for idx, (sx, t1, t2, t3, bg, st, tc) in enumerate(steps):
        s.append(f'  <rect x="{sx}" y="{by+38}" width="116" height="76" rx="8" fill="{bg}" stroke="{st}" stroke-width="1.6"/>\n')
        s.append(f'  <text x="{sx+58}" y="{by+59}" text-anchor="middle" fill="{tc}" font-size="11.5" font-weight="800">{t1}</text>\n')
        s.append(f'  <text x="{sx+58}" y="{by+78}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="10.5" font-weight="700">{t2}</text>\n')
        s.append(f'  <text x="{sx+58}" y="{by+96}" text-anchor="middle" fill="{tc}" font-size="10" font-weight="800">{t3}</text>\n')
        if idx < 3:
            s.append(f'  <line x1="{sx+118}" y1="{by+76}" x2="{sx+134}" y2="{by+76}" stroke="#475569" stroke-width="2.2" marker-end="url(#arrowDark)"/>\n')

    s.append(f'  <text x="{bx+bw/2}" y="{by+135}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11" font-weight="700">Rule for entering Sₘ₊₁: A coloring c enters Sₘ₊₁ only if in some color pairing, FOR EVERY Catalan</text>\n')
    s.append(f'  <text x="{bx+bw/2}" y="{by+151}" text-anchor="middle" fill="#5b21b6" font-size="11" font-weight="800">non-crossing exterior matching M, flipping a Kempe chain of M lands inside Sₘ!</text>\n')

    # Bottom Box: The 7-Line Induction good_soundT & Pure-Kernel Theorem UnconditionalFourColor
    gx, gy, gw, gh = px + 22, py + 252, 561, 166
    s.append(f'  <rect x="{gx}" y="{gy}" width="{gw}" height="{gh}" rx="12" fill="{ZONE_P}" fill-opacity="0.45" stroke="{PURPLE}" stroke-width="1.6"/>\n')
    s.append(f'  <text x="{gx+gw/2}" y="{gy+23}" text-anchor="middle" fill="#5b21b6" font-size="12.5" font-weight="800">The 7-Line Induction Walking S_k Down to S₀ (good_soundT in DCheckSound.lean):</text>\n')

    # Code-style visual box inside Panel 4
    s.append(f'  <rect x="{gx+16}" y="{gy+34}" width="{gw-32}" height="74" rx="8" fill="#1e293b" stroke="#475569" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{gx+28}" y="{gy+54}" fill="#93c5fd" font-family="monospace" font-size="10.2" font-weight="700">theorem good_soundT : GoodT mt cf k → P k → ∃ k\', P k\' ∧ extendsQ cf k\' = true</text>\n')
    s.append(f'  <text x="{gx+28}" y="{gy+74}" fill="#86efac" font-family="monospace" font-size="10.2">| base k h       =&gt; ⟨k, hP, h⟩              -- 0 swaps away (in S₀): paint interior!</text>\n')
    s.append(f'  <text x="{gx+28}" y="{gy+94}" fill="#fde047" font-family="monospace" font-size="10.2">| step k th .. ih =&gt; ih lab (hflip (w lab))  -- m swaps away: 1 swap → m−1 away!</text>\n')

    # Final QED Banner
    s.append(f'  <rect x="{gx+16}" y="{gy+118}" width="{gw-32}" height="38" rx="8" fill="#059669" stroke="#047857" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{gx+gw/2}" y="{gy+142}" text-anchor="middle" fill="#ffffff" font-size="12.2" font-weight="900">Q.E.D.  theorem sphericalMap_four_color (M : SphericalMap n) : M.graph.Colorable 4</text>\n')

    # Bottom takeaway pill
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11.2" font-weight="700">Takeaway: Block 4 certifies by decide +kernel (0 native_decide) that all 633 patches reduce to S₀.</text>\n')

    return "".join(s)


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    svg = (
        svg_header()
        + build_header_and_legend()
        + build_panel_1()
        + build_panel_2()
        + build_panel_3()
        + build_panel_4()
        + "</svg>\n"
    )
    SVG_PATH.write_text(svg, encoding="utf-8")
    print("Wrote", SVG_PATH)


if __name__ == "__main__":
    main()
```


### F. Proof Slide 1 Generator ([`docs/navigator/proof_slide1_f2_spherical_foundation.svg`](docs/navigator/proof_slide1_f2_spherical_foundation.svg))

```python
import math
from pathlib import Path

OUT_DIR = Path("/Users/fulkanjou/GraphColour/docs/navigator")
SVG_PATH = OUT_DIR / "proof_slide1_f2_spherical_foundation.svg"

C0 = "#1d4ed8"       # Blue
C1 = "#dc2626"       # Red
C2 = "#d97706"       # Amber
C3 = "#059669"       # Green
DARK = "#1e293b"     # Uncolored vertex
PURPLE = "#7c3aed"   # Separating cycle

ZONE_0 = "#fef3c7"
ZONE_0_STROKE = "#d97706"
ZONE_1 = "#dbeafe"
ZONE_1_STROKE = "#2563eb"
ZONE_G = "#dcfce7"
ZONE_G_STROKE = "#059669"
ZONE_P = "#f3e8ff"
ZONE_P_STROKE = "#7c3aed"
ZONE_R = "#fef2f2"
ZONE_R_STROKE = "#dc2626"

BG = "#f8fafc"
CARD_BG = "#ffffff"
CARD_BORDER = "#cbd5e1"
TEXT_MAIN = "#0f172a"
TEXT_MUTED = "#475569"
FONT = "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"


def svg_header(w=1320, h=1320):
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{FONT}">
  <defs>
    <filter id="cardShadow" x="-5%" y="-5%" width="110%" height="110%">
      <feDropShadow dx="0" dy="3" stdDeviation="5" flood-color="#0f172a" flood-opacity="0.07"/>
    </filter>
    <marker id="arrowBlue" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2563eb"/>
    </marker>
    <marker id="arrowRed" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#dc2626"/>
    </marker>
    <marker id="arrowGreen" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#059669"/>
    </marker>
    <marker id="arrowPurple" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7c3aed"/>
    </marker>
  </defs>
  <rect width="{w}" height="{h}" fill="{BG}"/>
'''


def draw_node(x, y, col, label, r=18, font_size=14):
    return (
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="3" filter="url(#cardShadow)"/>\n'
        f'  <text x="{x:.1f}" y="{y+5:.1f}" text-anchor="middle" fill="#ffffff" font-size="{font_size}" font-weight="800">{label}</text>\n'
    )


def math_pill(x, y, w, h, text, bg="#f1f5f9", stroke="#cbd5e1", tc="#0f172a", fs=14):
    return (
        f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="10" fill="{bg}" stroke="{stroke}" stroke-width="1.6"/>\n'
        f'  <text x="{x+w/2:.1f}" y="{y+h/2+5:.1f}" text-anchor="middle" fill="{tc}" font-size="{fs}" font-weight="800">{text}</text>\n'
    )


def build_header_and_legend():
    s = ['  <!-- HEADER & LEGEND -->\n']
    s.append(f'  <text x="660" y="48" text-anchor="middle" fill="{TEXT_MAIN}" font-size="26" font-weight="800">Proof Slide 1 (Block 1): 𝔽₂ SphericalMap Foundation (SimpleGraph/PlaneMap/)</text>\n')

    s.append(f'  <rect x="40" y="74" width="1240" height="52" rx="12" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.5" filter="url(#cardShadow)"/>\n')

    s.append(f'  <rect x="65" y="86" width="84" height="28" rx="7" fill="{ZONE_0}" stroke="{ZONE_0_STROKE}" stroke-width="2"/>\n')
    s.append(f'  <text x="107" y="105" text-anchor="middle" fill="#92400e" font-size="13" font-weight="800">c(f) = 0</text>\n')
    s.append(f'  <text x="160" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">Outer 𝔽₂ Zone</text>\n')

    s.append(f'  <rect x="295" y="86" width="84" height="28" rx="7" fill="{ZONE_1}" stroke="{ZONE_1_STROKE}" stroke-width="2"/>\n')
    s.append(f'  <text x="337" y="105" text-anchor="middle" fill="#1e40af" font-size="13" font-weight="800">c(f) = 1</text>\n')
    s.append(f'  <text x="390" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">Inner 𝔽₂ Zone</text>\n')

    s.append(f'  <line x1="525" y1="100" x2="585" y2="100" stroke="{C1}" stroke-width="5"/>\n')
    s.append(f'  <text x="600" y="105" fill="#991b1b" font-size="14" font-weight="700">∂₂c = C (Cycle Wall)</text>\n')

    s.append(draw_node(785, 100, C0, "0", r=13, font_size=12))
    s.append(draw_node(815, 100, C1, "1", r=13, font_size=12))
    s.append(draw_node(845, 100, C2, "2", r=13, font_size=12))
    s.append(draw_node(875, 100, C3, "3", r=13, font_size=12))
    s.append(f'  <text x="900" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">Fin 4 Colors</text>\n')

    s.append(f'  <rect x="1030" y="86" width="225" height="28" rx="7" fill="{ZONE_G}" stroke="#059669" stroke-width="1.8"/>\n')
    s.append(f'  <text x="1142.5" y="105" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">H₁(Σ; 𝔽₂) = 0  ⇒  Jordan + Euler</text>\n')

    return "".join(s)


def build_panel_1():
    """Panel 1: F2 Chain Complex: ker d1 = im d2."""
    s = ['  <!-- PANEL 1: F2 Chain Complex -->\n']
    px, py, pw, ph = 40, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+24}" y="{py+40}" fill="{TEXT_MAIN}" font-size="19.5" font-weight="800">1. 𝔽₂ Chain Complex: ker ∂₁ = im ∂₂</text>\n')
    s.append(math_pill(px + 338, py + 16, 245, 34, "H₁(Σ; 𝔽₂) = 0   (RotationSystem.Fills)", ZONE_1, "#2563eb", "#1e40af", 12.5))

    # Left: 4-wheel triangulation with outer boundary cycle C (d1 C = 0)
    cx1, cy1 = px + 148, py + 265
    R_w = 96
    u0, u1, u2, u3 = (cx1, cy1 - R_w), (cx1 + R_w, cy1), (cx1, cy1 + R_w), (cx1 - R_w, cy1)
    s.append(f'  <circle cx="{cx1}" cy="{cy1}" r="118" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.8" stroke-dasharray="5,4"/>\n')
    # 4 triangles unshaded
    for a, b in [(u0, u1), (u1, u2), (u2, u3), (u3, u0)]:
        s.append(f'  <polygon points="{cx1},{cy1} {a[0]},{a[1]} {b[0]},{b[1]}" fill="#f1f5f9" stroke="#94a3b8" stroke-width="2" stroke-dasharray="5,3"/>\n')
    # Heavy red cycle C around outside
    s.append(f'  <polygon points="{u0[0]},{u0[1]} {u1[0]},{u1[1]} {u2[0]},{u2[1]} {u3[0]},{u3[1]}" fill="none" stroke="{C1}" stroke-width="5.5"/>\n')
    for fx, fy, fl in [(cx1+36, cy1-36, "f₁"), (cx1+36, cy1+42, "f₂"), (cx1-36, cy1+42, "f₃"), (cx1-36, cy1-36, "f₄")]:
        s.append(f'  <text x="{fx}" y="{fy}" text-anchor="middle" fill="#475569" font-size="14" font-weight="800">{fl}</text>\n')
    for pt, lbl in [(u0, "v₀"), (u1, "v₁"), (u2, "v₂"), (u3, "v₃")]:
        s.append(draw_node(pt[0], pt[1], C1, lbl, r=16, font_size=13))
    s.append(draw_node(cx1, cy1, DARK, "v₄", r=16, font_size=13))
    s.append(f'  <text x="{cx1}" y="{cy1+148}" text-anchor="middle" fill="#991b1b" font-size="15" font-weight="800">Cycle C   (∂₁ C = 0)</text>\n')

    # Center Arrow d2
    s.append(f'  <line x1="{px+274}" y1="{cy1}" x2="{px+330}" y2="{cy1}" stroke="#2563eb" stroke-width="4.5" marker-end="url(#arrowBlue)"/>\n')
    s.append(f'  <text x="{px+302}" y="{cy1-14}" text-anchor="middle" fill="#1e40af" font-size="15" font-weight="900">∂₂ c = C</text>\n')

    # Right: Inner faces filled with c=1 (blue), outer zone c=0 (amber), interior spokes cancel mod 2
    cx2, cy2 = px + 455, py + 265
    v0, v1, v2, v3 = (cx2, cy2 - R_w), (cx2 + R_w, cy2), (cx2, cy2 + R_w), (cx2 - R_w, cy2)
    s.append(f'  <circle cx="{cx2}" cy="{cy2}" r="118" fill="{ZONE_0}" stroke="{ZONE_0_STROKE}" stroke-width="2.2"/>\n')
    s.append(f'  <text x="{cx2-70}" y="{cy2-66}" text-anchor="middle" fill="#92400e" font-size="12.5" font-weight="900">c=0</text>\n')
    s.append(f'  <text x="{cx2+70}" y="{cy2-66}" text-anchor="middle" fill="#92400e" font-size="12.5" font-weight="900">c=0</text>\n')
    s.append(f'  <text x="{cx2-70}" y="{cy2+76}" text-anchor="middle" fill="#92400e" font-size="12.5" font-weight="900">c=0</text>\n')
    s.append(f'  <text x="{cx2+70}" y="{cy2+76}" text-anchor="middle" fill="#92400e" font-size="12.5" font-weight="900">c=0</text>\n')
    for a, b in [(v0, v1), (v1, v2), (v2, v3), (v3, v0)]:
        s.append(f'  <polygon points="{cx2},{cy2} {a[0]},{a[1]} {b[0]},{b[1]}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="2" stroke-dasharray="5,3"/>\n')
    s.append(f'  <polygon points="{v0[0]},{v0[1]} {v1[0]},{v1[1]} {v2[0]},{v2[1]} {v3[0]},{v3[1]}" fill="none" stroke="{C1}" stroke-width="5.5"/>\n')
    for fx, fy in [(cx2+35, cy2-30), (cx2+35, cy2+40), (cx2-35, cy2+40), (cx2-35, cy2-30)]:
        s.append(f'  <text x="{fx}" y="{fy}" text-anchor="middle" fill="#1e40af" font-size="13.5" font-weight="900">c=1</text>\n')
    for pt, lbl in [(v0, "v₀"), (v1, "v₁"), (v2, "v₂"), (v3, "v₃")]:
        s.append(draw_node(pt[0], pt[1], C1, lbl, r=16, font_size=13))
    s.append(draw_node(cx2, cy2, DARK, "1⊕1", r=17, font_size=11))
    s.append(f'  <text x="{cx2}" y="{cy2+148}" text-anchor="middle" fill="#1e40af" font-size="15" font-weight="800">1⊕1 = 0 Inside,  1⊕0 = 1 on C</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 24, py + 480, pw - 48, 46, "𝔽₂^Face  ──∂₂──►  𝔽₂^Edge  ──∂₁──►  𝔽₂^Vertex     (∂₁ C = 0  ⇒  ∃ c, ∂₂ c = C)", "#f8fafc", "#cbd5e1", TEXT_MAIN, 14))
    return "".join(s)


def build_panel_2():
    """Panel 2: F2 Euler Bound & +120 Total Charge."""
    s = ['  <!-- PANEL 2: F2 Euler Bound & +120 Total Charge -->\n']
    px, py, pw, ph = 675, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+24}" y="{py+40}" fill="{TEXT_MAIN}" font-size="18.5" font-weight="800">2. 𝔽₂ Euler Bound &amp; +120 Total Charge</text>\n')
    s.append(math_pill(px + 375, py + 16, 206, 34, "|E| + 2 ≤ |V| + |F|   (EulerSharp)", ZONE_G, "#059669", "#065f46", 12.2))

    # Left: Rank-Nullity Dimension Stack
    lx = px + 32
    s.append(math_pill(lx, py + 115, 226, 56, "dim 𝔽₂^Face = |F|   (ker ∂₂ ≥ 1)", ZONE_1, "#2563eb", "#1e40af", 13.5))
    s.append(f'  <line x1="{lx+113}" y1="{py+171}" x2="{lx+113}" y2="{py+197}" stroke="#2563eb" stroke-width="3.5" marker-end="url(#arrowBlue)"/>\n')
    s.append(f'  <text x="{lx+148}" y="{py+189}" fill="#1e40af" font-size="12.5" font-weight="800">im ∂₂ = ker ∂₁</text>\n')

    s.append(math_pill(lx, py + 202, 226, 56, "dim 𝔽₂^Edge = |E|   (3|F| = 2|E|)", ZONE_0, "#d97706", "#92400e", 13.5))
    s.append(f'  <line x1="{lx+113}" y1="{py+258}" x2="{lx+113}" y2="{py+284}" stroke="#d97706" stroke-width="3.5" marker-end="url(#arrowRed)"/>\n')
    s.append(f'  <text x="{lx+148}" y="{py+276}" fill="#92400e" font-size="12.5" font-weight="800">im ∂₁ ≤ |V| − 1</text>\n')

    s.append(math_pill(lx, py + 289, 226, 56, "dim 𝔽₂^Vertex = |V|", ZONE_P, "#7c3aed", "#5b21b6", 13.5))
    s.append(math_pill(lx, py + 365, 226, 40, "⇒  3|V| − |E| ≥ 6", ZONE_G, "#059669", "#065f46", 14.5))

    # Center Arrow x 10
    cy_mid = py + 265
    s.append(f'  <line x1="{px+272}" y1="{cy_mid}" x2="{px+326}" y2="{cy_mid}" stroke="#059669" stroke-width="4.5" marker-end="url(#arrowGreen)"/>\n')
    s.append(f'  <text x="{px+299}" y="{cy_mid-14}" text-anchor="middle" fill="#065f46" font-size="14.5" font-weight="900">× 10</text>\n')

    # Right: Sphere of vertices with curvature badges +10 (deg 5), 0 (deg 6), -10 (deg 7) summing to +120
    cx2, cy2 = px + 458, py + 255
    s.append(f'  <circle cx="{cx2}" cy="{cy2}" r="112" fill="{ZONE_G}" fill-opacity="0.45" stroke="#059669" stroke-width="2.8"/>\n')
    pts = [
        (cx2, cy2 - 64, C3, "+10", "deg 5", 0, -28),
        (cx2 - 68, cy2 - 18, C3, "+10", "deg 5", -36, -6),
        (cx2 + 68, cy2 - 18, C3, "+10", "deg 5", 36, -6),
        (cx2, cy2 + 8, DARK, "0", "deg 6", 0, 32),
        (cx2 - 50, cy2 + 56, C1, "−10", "deg 7", 0, 32),
        (cx2 + 50, cy2 + 56, C3, "+10", "deg 5", 0, 32),
    ]
    edges = [(0,1),(0,2),(0,3),(1,3),(2,3),(1,4),(3,4),(3,5),(2,5),(4,5)]
    for i, j in edges:
        s.append(f'  <line x1="{pts[i][0]}" y1="{pts[i][1]}" x2="{pts[j][0]}" y2="{pts[j][1]}" stroke="#64748b" stroke-width="2.2"/>\n')
    for x, y, col, chg, dstr, dx, dy in pts:
        s.append(draw_node(x, y, col, chg, r=19, font_size=12.5))
        s.append(f'  <rect x="{x+dx-21}" y="{y+dy-11}" width="42" height="15" rx="4" fill="#ffffff" fill-opacity="0.88"/>\n')
        s.append(f'  <text x="{x+dx}" y="{y+dy}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11" font-weight="800">{dstr}</text>\n')
    s.append(f'  <text x="{cx2}" y="{cy2+158}" text-anchor="middle" fill="#065f46" font-size="15.5" font-weight="900">Total Charge  ∑ q₀(v) = +120</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 24, py + 480, pw - 48, 46, "3|F| = 2|E|  ∧  |E| + 2 ≤ |V| + |F|   ⇒   ∑ 10(6 − deg v) ≥ +120", "#f8fafc", "#cbd5e1", TEXT_MAIN, 14.5))
    return "".join(s)


def build_panel_3():
    """Panel 3: F2 Face-Bit Wall (No Crossing Chains)."""
    s = ['  <!-- PANEL 3: F2 Face-Bit Wall -->\n']
    px, py, pw, ph = 40, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+20}" y="{py+39}" fill="{TEXT_MAIN}" font-size="17.8" font-weight="800">3. 𝔽₂ Face-Bit Wall (No Crossing Chains)</text>\n')
    s.append(math_pill(px + 382, py + 16, 200, 34, "c = 0  vs.  c = 1   (Mod-2 Zones)", ZONE_0, "#d97706", "#92400e", 12.2))

    # Left zone c = 0 (Amber) and Right inner loop zone c = 1 (Blue) bounded by closed (0,1)-Kempe cycle wall
    s.append(f'  <rect x="{px+32}" y="{py+76}" width="{pw-64}" height="378" rx="14" fill="{ZONE_0}" stroke="{ZONE_0_STROKE}" stroke-width="2.5"/>\n')
    s.append(f'  <text x="{px+142}" y="{py+114}" text-anchor="middle" fill="#92400e" font-size="17.5" font-weight="900">Outer Zone:  c(f) = 0</text>\n')

    # Closed (0,1)-Kempe cycle wall surrounding right zone c = 1
    wx, wy, wrx, wry = px + 398, py + 265, 145, 138
    wall_pts = []
    for k in range(8):
        ang = -math.pi / 2 + k * 2 * math.pi / 8
        wall_pts.append((wx + wrx * math.cos(ang), wy + wry * math.sin(ang)))
    s.append(f'  <polygon points="{" ".join(f"{x:.1f},{y:.1f}" for x,y in wall_pts)}" fill="{ZONE_1}" stroke="{C1}" stroke-width="6"/>\n')
    s.append(f'  <polygon points="{" ".join(f"{x:.1f},{y:.1f}" for x,y in wall_pts)}" fill="none" stroke="{C0}" stroke-width="6" stroke-dasharray="12,12"/>\n')
    s.append(f'  <text x="{wx+15}" y="{wy-55}" text-anchor="middle" fill="#1e40af" font-size="17.5" font-weight="900">Inner Zone:  c(f) = 1</text>\n')
    s.append(f'  <text x="{wx+15}" y="{wy-30}" text-anchor="middle" fill="#1e40af" font-size="13.5" font-weight="800">(0,1)-Cycle Wall C = ∂₂c</text>\n')

    # Nodes of the (0,1) wall alternating 0 (blue) and 1 (red)
    for k, (x, y) in enumerate(wall_pts):
        col = C0 if k % 2 == 0 else C1
        lbl = "0" if k % 2 == 0 else "1"
        s.append(draw_node(x, y, col, lbl, r=16, font_size=13))

    # Left (2,3)-walk starting in c=0 trying to cross the wall into c=1
    u2_a = (px + 84, py + 215)
    u3_a = (px + 145, py + 265)
    u2_b = (px + 202, py + 265)
    target_in = (wx + 35, py + 265)
    cross_x = wx - wrx

    s.append(f'  <line x1="{u2_a[0]}" y1="{u2_a[1]}" x2="{u3_a[0]}" y2="{u3_a[1]}" stroke="{C3}" stroke-width="5"/>\n')
    s.append(f'  <line x1="{u3_a[0]}" y1="{u3_a[1]}" x2="{u2_b[0]}" y2="{u2_b[1]}" stroke="{C3}" stroke-width="5"/>\n')
    s.append(f'  <line x1="{u2_b[0]}" y1="{u2_b[1]}" x2="{target_in[0]}" y2="{target_in[1]}" stroke="{C1}" stroke-width="4.5" stroke-dasharray="7,5"/>\n')

    s.append(draw_node(u2_a[0], u2_a[1], C2, "2", r=17, font_size=13.5))
    s.append(draw_node(u3_a[0], u3_a[1], C3, "3", r=17, font_size=13.5))
    s.append(draw_node(u2_b[0], u2_b[1], C2, "2", r=17, font_size=13.5))
    s.append(draw_node(target_in[0], target_in[1], C3, "3", r=17, font_size=13.5))

    # Big red X on the wall crossing
    s.append(f'  <circle cx="{cross_x}" cy="{py+265}" r="21" fill="#fef2f2" stroke="#dc2626" stroke-width="3.5" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{cross_x}" y="{py+273}" text-anchor="middle" fill="#dc2626" font-size="21" font-weight="900">✕</text>\n')

    # Disjoint color set badge inside panel
    s.append(math_pill(px + 54, py + 372, 210, 38, "{0, 1} ∩ {2, 3} = ∅   (Blocked!)", ZONE_R, "#dc2626", "#991b1b", 13))

    # Bottom math formula badge
    s.append(math_pill(px + 24, py + 480, pw - 48, 46, "Δc = 1 Across (0,1)-Wall   ⇒   (2,3)-Chain Cannot Cross From c = 0 to c = 1", "#f8fafc", "#cbd5e1", TEXT_MAIN, 14))
    return "".join(s)


def build_panel_4():
    """Panel 4: Catalan Exterior Ring Matchings."""
    s = ['  <!-- PANEL 4: Catalan Exterior Ring Matchings -->\n']
    px, py, pw, ph = 675, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+24}" y="{py+40}" fill="{TEXT_MAIN}" font-size="19.5" font-weight="800">4. Catalan Exterior Ring Matchings</text>\n')
    s.append(math_pill(px + 372, py + 16, 208, 34, "| Matchings | = Cᵣ₋₁   (RingChains)", ZONE_G, "#059669", "#065f46", 12.5))

    cx, cy = px + 302, py + 265
    # 8-vertex ring R around a dark cut-out interior patch
    R_ring = 84
    rpts = []
    for k in range(8):
        ang = -math.pi / 2 + k * 2 * math.pi / 8
        rpts.append((cx + R_ring * math.cos(ang), cy + R_ring * math.sin(ang)))

    s.append(f'  <path d="M {cx} {cy-172} A 172 172 0 0 0 {cx} {cy+172} L {cx} {cy-172} Z" fill="{ZONE_0}" fill-opacity="0.65"/>\n')
    s.append(f'  <path d="M {cx} {cy-172} A 172 172 0 0 1 {cx} {cy+172} L {cx} {cy-172} Z" fill="{ZONE_1}" fill-opacity="0.65"/>\n')
    s.append(f'  <circle cx="{cx}" cy="{cy}" r="172" fill="none" stroke="#64748b" stroke-width="2.5" stroke-dasharray="8,5"/>\n')
    s.append(f'  <text x="{cx-215}" y="{cy-148}" text-anchor="middle" fill="#475569" font-size="15" font-weight="900">Exterior  G_ext</text>\n')

    # Vertical (0,1)-Kempe chain wall through G_ext (from r1 top to outer pole, and r5 bottom to outer pole)
    s.append(f'  <line x1="{cx}" y1="{cy-172}" x2="{cx}" y2="{cy-R_ring}" stroke="{C1}" stroke-width="6"/>\n')
    s.append(f'  <line x1="{cx}" y1="{cy-172}" x2="{cx}" y2="{cy-R_ring}" stroke="{C0}" stroke-width="6" stroke-dasharray="10,10"/>\n')
    s.append(f'  <line x1="{cx}" y1="{cy+R_ring}" x2="{cx}" y2="{cy+172}" stroke="{C1}" stroke-width="6"/>\n')
    s.append(f'  <line x1="{cx}" y1="{cy+R_ring}" x2="{cx}" y2="{cy+172}" stroke="{C0}" stroke-width="6" stroke-dasharray="10,10"/>\n')

    # Left (2,3)-Kempe chain in c=0 zone between r8 (idx 7) and r6 (idx 5)
    p7 = rpts[7]
    p5 = rpts[5]
    s.append(f'  <path d="M {p7[0]:.1f} {p7[1]:.1f} C {cx-162:.1f} {cy-72:.1f}, {cx-162:.1f} {cy+72:.1f}, {p5[0]:.1f} {p5[1]:.1f}" fill="none" stroke="{C3}" stroke-width="5.5"/>\n')
    s.append(f'  <path d="M {p7[0]:.1f} {p7[1]:.1f} C {cx-162:.1f} {cy-72:.1f}, {cx-162:.1f} {cy+72:.1f}, {p5[0]:.1f} {p5[1]:.1f}" fill="none" stroke="{C2}" stroke-width="5.5" stroke-dasharray="10,10"/>\n')

    # Right (2,3)-Kempe chain in c=1 zone between r2 (idx 1) and r4 (idx 3)
    p1 = rpts[1]
    p3 = rpts[3]
    s.append(f'  <path d="M {p1[0]:.1f} {p1[1]:.1f} C {cx+162:.1f} {cy-72:.1f}, {cx+162:.1f} {cy+72:.1f}, {p3[0]:.1f} {p3[1]:.1f}" fill="none" stroke="{C3}" stroke-width="5.5"/>\n')
    s.append(f'  <path d="M {p1[0]:.1f} {p1[1]:.1f} C {cx+162:.1f} {cy-72:.1f}, {cx+162:.1f} {cy+72:.1f}, {p3[0]:.1f} {p3[1]:.1f}" fill="none" stroke="{C2}" stroke-width="5.5" stroke-dasharray="10,10"/>\n')

    # Green checkmark badges on the two non-crossing (2,3) chords
    for bx, by in [(cx - 134, cy), (cx + 134, cy)]:
        s.append(f'  <circle cx="{bx}" cy="{by}" r="16" fill="{ZONE_G}" stroke="#059669" stroke-width="2.5" filter="url(#cardShadow)"/>\n')
        s.append(f'  <text x="{bx}" y="{by+6}" text-anchor="middle" fill="#065f46" font-size="16" font-weight="900">✓</text>\n')

    # Clean pill-backed labels for left, right, and center exterior chords outside the dashed circle
    s.append(math_pill(cx - 266, cy - 88, 100, 28, "(2,3)-Chord", ZONE_0, "#d97706", "#92400e", 12.5))
    s.append(math_pill(cx + 166, cy - 88, 100, 28, "(2,3)-Chord", ZONE_1, "#2563eb", "#1e40af", 12.5))
    s.append(math_pill(cx + 14, cy - 160, 96, 26, "(0,1)-Chord", ZONE_R, "#dc2626", "#991b1b", 12))

    # Dark cut-out interior patch inside Ring R
    s.append(f'  <circle cx="{cx}" cy="{cy}" r="{R_ring}" fill="#1e293b" stroke="#475569" stroke-width="3.5"/>\n')
    s.append(f'  <text x="{cx}" y="{cy-5}" text-anchor="middle" fill="#f8fafc" font-size="13.5" font-weight="800">Cut-Out Patch</text>\n')
    s.append(f'  <text x="{cx}" y="{cy+15}" text-anchor="middle" fill="#94a3b8" font-size="12" font-weight="700">Ring R (r₁..r₈)</text>\n')

    # 8 ring vertices r1..r8
    ring_cols = [C0, C2, C1, C3, C1, C2, C0, C3]
    for k, (x, y) in enumerate(rpts):
        s.append(draw_node(x, y, ring_cols[k], f"r{k+1}", r=16, font_size=12.5))

    # Bottom math formula badge
    s.append(math_pill(px + 24, py + 480, pw - 48, 46, "∀ Exterior G_ext,   Kempe Chains on Ring R Form a Non-Crossing Catalan Matching", "#f8fafc", "#cbd5e1", TEXT_MAIN, 13.8))
    return "".join(s)


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    svg = (
        svg_header()
        + build_header_and_legend()
        + build_panel_1()
        + build_panel_2()
        + build_panel_3()
        + build_panel_4()
        + "</svg>\n"
    )
    SVG_PATH.write_text(svg, encoding="utf-8")
    print("Wrote", SVG_PATH)


if __name__ == "__main__":
    main()
```

### G. Proof Slide 2 Generator ([`docs/navigator/proof_slide2_discharging_and_2ball_trees.svg`](docs/navigator/proof_slide2_discharging_and_2ball_trees.svg))

```python
import math
from pathlib import Path

OUT_DIR = Path("/Users/fulkanjou/GraphColour/docs/navigator")
SVG_PATH = OUT_DIR / "proof_slide2_discharging_and_2ball_trees.svg"

C0 = "#1d4ed8"       # Blue
C1 = "#dc2626"       # Red
C2 = "#d97706"       # Amber
C3 = "#059669"       # Green
DARK = "#1e293b"     # Uncolored / standard vertex
PURPLE = "#7c3aed"   # Symmetry / tree

ZONE_0 = "#fef3c7"
ZONE_0_STROKE = "#d97706"
ZONE_1 = "#dbeafe"
ZONE_1_STROKE = "#2563eb"
ZONE_G = "#dcfce7"
ZONE_G_STROKE = "#059669"
ZONE_P = "#f3e8ff"
ZONE_P_STROKE = "#7c3aed"
ZONE_R = "#fef2f2"
ZONE_R_STROKE = "#dc2626"

BG = "#f8fafc"
CARD_BG = "#ffffff"
CARD_BORDER = "#cbd5e1"
TEXT_MAIN = "#0f172a"
TEXT_MUTED = "#475569"
FONT = "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"


def svg_header(w=1320, h=1320):
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{FONT}">
  <defs>
    <filter id="cardShadow" x="-5%" y="-5%" width="110%" height="110%">
      <feDropShadow dx="0" dy="3" stdDeviation="5" flood-color="#0f172a" flood-opacity="0.07"/>
    </filter>
    <filter id="amberGlow" x="-25%" y="-25%" width="150%" height="150%">
      <feDropShadow dx="0" dy="0" stdDeviation="7" flood-color="#d97706" flood-opacity="0.55"/>
    </filter>
    <marker id="arrowBlue" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2563eb"/>
    </marker>
    <marker id="arrowRed" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#dc2626"/>
    </marker>
    <marker id="arrowAmber" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#d97706"/>
    </marker>
    <marker id="arrowGreen" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#059669"/>
    </marker>
    <marker id="arrowPurple" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7c3aed"/>
    </marker>
    <marker id="arrowDark" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="5.5" markerHeight="5.5" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#475569"/>
    </marker>
  </defs>
  <rect width="{w}" height="{h}" fill="{BG}"/>
'''


def draw_node(x, y, col, label, r=18, font_size=14):
    return (
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="3" filter="url(#cardShadow)"/>\n'
        f'  <text x="{x:.1f}" y="{y+5:.1f}" text-anchor="middle" fill="#ffffff" font-size="{font_size}" font-weight="800">{label}</text>\n'
    )


def math_pill(x, y, w, h, text, bg="#f1f5f9", stroke="#cbd5e1", tc="#0f172a", fs=14):
    return (
        f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="10" fill="{bg}" stroke="{stroke}" stroke-width="1.6"/>\n'
        f'  <text x="{x+w/2:.1f}" y="{y+h/2+5:.1f}" text-anchor="middle" fill="{tc}" font-size="{fs}" font-weight="800">{text}</text>\n'
    )


def build_header_and_legend():
    s = ['  <!-- HEADER & LEGEND -->\n']
    s.append(f'  <text x="660" y="48" text-anchor="middle" fill="{TEXT_MAIN}" font-size="26" font-weight="800">Proof Slide 2 (Block 2): 35 Discharging Rules &amp; [5..9]⁵ᵈ 2-Ball Trees</text>\n')

    s.append(f'  <rect x="40" y="74" width="1240" height="52" rx="12" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.5" filter="url(#cardShadow)"/>\n')

    s.append(draw_node(80, 100, C0, "5", r=14, font_size=13))
    s.append(f'  <text x="103" y="105" fill="#1e40af" font-size="14" font-weight="700">Donor (c₀ = +10)</text>\n')

    s.append(f'  <line x1="255" y1="100" x2="310" y2="100" stroke="#d97706" stroke-width="4" marker-end="url(#arrowAmber)"/>\n')
    s.append(f'  <text x="323" y="105" fill="#92400e" font-size="14" font-weight="700">T(u, v) ∈ {{+1..+5}}</text>\n')

    s.append(draw_node(500, 100, C1, "v", r=14, font_size=13))
    s.append(f'  <text x="523" y="105" fill="#991b1b" font-size="14" font-weight="700">c_final(v) &gt; 0</text>\n')

    s.append(f'  <rect x="655" y="86" width="115" height="28" rx="7" fill="{ZONE_1}" stroke="#2563eb" stroke-width="1.8"/>\n')
    s.append(f'  <text x="712.5" y="105" text-anchor="middle" fill="#1e40af" font-size="13" font-weight="800">.Z (c_final ≤ 0)</text>\n')

    s.append(f'  <rect x="790" y="86" width="135" height="28" rx="7" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="1.8"/>\n')
    s.append(f'  <text x="857.5" y="105" text-anchor="middle" fill="#5b21b6" font-size="13" font-weight="800">.C / .G (D₂ᵈ Sym)</text>\n')

    s.append(f'  <rect x="945" y="86" width="310" height="28" rx="7" fill="{ZONE_G}" stroke="#059669" stroke-width="1.8"/>\n')
    s.append(f'  <text x="1100" y="105" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">.E eid (Embeds 1 of 633 Configs ✓)</text>\n')

    return "".join(s)


def build_panel_1():
    """Panel 1: Skew-Symmetric Kirchhoff Flow (35 Rules)."""
    s = ['  <!-- PANEL 1: Skew-Symmetric Kirchhoff Flow -->\n']
    px, py, pw, ph = 40, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+22}" y="{py+38}" fill="{TEXT_MAIN}" font-size="16.5" font-weight="800">1. Skew-Symmetric Kirchhoff Flow (35 Rules)</text>\n')
    s.append(math_pill(px + 382, py + 16, 202, 34, "T(u, v) = −T(v, u)   (∑ T = 0)", ZONE_0, "#d97706", "#92400e", 12.2))

    # Central 7-Wheel around v (deg 7, c0 = -10)
    cx, cy = px + 302, py + 244
    R_wheel = 126

    # Compute 7 spoke positions
    spokes = []
    # Top 5 are deg 5 donors (+2, +3, +2, +3, +2 -> total +12)
    # Bottom 2 are deg 6 neutral (0, 0)
    spoke_info = [
        (-145, "u₁", "d=5 (+10)", "+2", C0, True, "end", -26, -4),
        (-90,  "u₂", "d=5 (+10)", "+3", C0, True, "middle", 0, -28),
        (-35,  "u₃", "d=5 (+10)", "+2", C0, True, "start", 26, -4),
        (18,   "u₄", "d=5 (+10)", "+3", C0, True, "start", 28, 5),
        (65,   "u₅", "d=5 (+10)", "+2", C0, True, "start", 24, 18),
        (120,  "u₆", "d=6 (0)",   "0",  DARK, False, "end", -24, 16),
        (165,  "u₇", "d=6 (0)",   "0",  DARK, False, "end", -28, 5),
    ]
    for ang_deg, lbl, c_tag, flow_str, col, is_donor, anchor, dx_lbl, dy_lbl in spoke_info:
        ar = math.radians(ang_deg)
        sx = cx + R_wheel * math.cos(ar)
        sy = cy + R_wheel * math.sin(ar)
        spokes.append((sx, sy, ang_deg, lbl, c_tag, flow_str, col, is_donor, anchor, dx_lbl, dy_lbl))

    # Draw outer 7-wheel cycle triangles
    for i in range(7):
        x1, y1 = spokes[i][0], spokes[i][1]
        x2, y2 = spokes[(i + 1) % 7][0], spokes[(i + 1) % 7][1]
        fill_col = ZONE_0 if (spokes[i][7] and spokes[(i + 1) % 7][7]) else "#f8fafc"
        s.append(f'  <polygon points="{cx:.1f},{cy:.1f} {x1:.1f},{y1:.1f} {x2:.1f},{y2:.1f}" fill="{fill_col}" fill-opacity="0.45" stroke="#cbd5e1" stroke-width="2"/>\n')

    # Draw spoke edges & flow arrows from deg 5 donors into central v
    for sx, sy, ang_deg, lbl, c_tag, flow_str, col, is_donor, anchor, dx_lbl, dy_lbl in spokes:
        ar = math.radians(ang_deg)
        if is_donor:
            x_start = cx + (R_wheel - 22) * math.cos(ar)
            y_start = cy + (R_wheel - 22) * math.sin(ar)
            x_end = cx + 42 * math.cos(ar)
            y_end = cy + 42 * math.sin(ar)
            s.append(f'  <line x1="{x_start:.1f}" y1="{y_start:.1f}" x2="{x_end:.1f}" y2="{y_end:.1f}" stroke="#d97706" stroke-width="4" marker-end="url(#arrowAmber)"/>\n')
            mx = cx + 82 * math.cos(ar)
            my = cy + 82 * math.sin(ar)
            s.append(f'  <rect x="{mx-17:.1f}" y="{my-11:.1f}" width="34" height="22" rx="6" fill="#ffffff" stroke="#d97706" stroke-width="1.8"/>\n')
            s.append(f'  <text x="{mx:.1f}" y="{my+4.5:.1f}" text-anchor="middle" fill="#b45309" font-size="12.5" font-weight="900">{flow_str}</text>\n')
        else:
            s.append(f'  <line x1="{sx:.1f}" y1="{sy:.1f}" x2="{cx:.1f}" y2="{cy:.1f}" stroke="#94a3b8" stroke-width="2.5" stroke-dasharray="5,4"/>\n')
            mx = cx + 82 * math.cos(ar)
            my = cy + 82 * math.sin(ar)
            s.append(f'  <rect x="{mx-13:.1f}" y="{my-10:.1f}" width="26" height="20" rx="5" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.4"/>\n')
            s.append(f'  <text x="{mx:.1f}" y="{my+4:.1f}" text-anchor="middle" fill="#64748b" font-size="12" font-weight="800">0</text>\n')

    # Draw spoke vertices and outer degree/charge tags
    for sx, sy, ang_deg, lbl, c_tag, flow_str, col, is_donor, anchor, dx_lbl, dy_lbl in spokes:
        s.append(draw_node(sx, sy, col, lbl, r=19, font_size=13.5))
        tag_col = "#1e40af" if is_donor else "#475569"
        s.append(f'  <text x="{sx+dx_lbl:.1f}" y="{sy+dy_lbl:.1f}" text-anchor="{anchor}" fill="{tag_col}" font-size="12.5" font-weight="800">{c_tag}</text>\n')

    # Central vertex v with red/amber glow
    s.append(f'  <circle cx="{cx}" cy="{cy}" r="37" fill="{ZONE_R}" stroke="#dc2626" stroke-width="3" filter="url(#amberGlow)"/>\n')
    s.append(draw_node(cx, cy, C1, "v (d=7)", r=28, font_size=13))

    # Left & Right summary callout badges
    s.append(math_pill(px + 24, py + 422, 265, 40, "c₀(v) = 10(6 − 7) = −10", ZONE_1, "#2563eb", "#1e40af", 14))
    s.append(math_pill(px + 312, py + 422, 269, 40, "c_final(v) = −10 + 12 = +2 &gt; 0", ZONE_R, "#dc2626", "#991b1b", 14))

    # Bottom math formula badge
    s.append(math_pill(px + 24, py + 480, pw - 48, 46, "∑ c_final(v) = ∑ c₀(v) ≥ +120   ⇒   ∃ v ∈ V,  c_final(v) &gt; 0", "#f8fafc", "#cbd5e1", TEXT_MAIN, 15))
    return "".join(s)


def build_panel_2():
    """Panel 2: Degree d >= 15 Cutoff (KarpPure66.lean)."""
    s = ['  <!-- PANEL 2: Degree d >= 15 Cutoff -->\n']
    px, py, pw, ph = 675, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+22}" y="{py+38}" fill="{TEXT_MAIN}" font-size="16.5" font-weight="800">2. Degree d ≥ 15 Cutoff (KarpPure66.lean)</text>\n')
    s.append(math_pill(px + 372, py + 16, 212, 34, "5⁵ = 3,125 Windows   (cpVal ≤ +6)", ZONE_G, "#059669", "#065f46", 12))

    # LEFT SIDE: 5-Vertex Local Spoke Window [a, b, u, c, d] around v
    lx, ly = px + 148, py + 295
    vx, vy = lx, ly + 82
    ux, uy = lx, ly - 20
    bx, by = lx - 86, ly - 4
    cx_n, cy_n = lx + 86, ly - 4
    ax, ay = lx - 58, ly - 105
    dx, dy = lx + 58, ly - 105

    # Triangles in the 5-vertex window
    s.append(f'  <polygon points="{vx},{vy} {bx},{by} {ux},{uy}" fill="{ZONE_0}" fill-opacity="0.6" stroke="#d97706" stroke-width="2.2"/>\n')
    s.append(f'  <polygon points="{vx},{vy} {ux},{uy} {cx_n},{cy_n}" fill="{ZONE_0}" fill-opacity="0.6" stroke="#d97706" stroke-width="2.2"/>\n')
    s.append(f'  <polygon points="{bx},{by} {ax},{ay} {ux},{uy}" fill="{ZONE_1}" fill-opacity="0.55" stroke="#2563eb" stroke-width="2.2"/>\n')
    s.append(f'  <polygon points="{ux},{uy} {dx},{dy} {cx_n},{cy_n}" fill="{ZONE_1}" fill-opacity="0.55" stroke="#2563eb" stroke-width="2.2"/>\n')
    s.append(f'  <polygon points="{ax},{ay} {dx},{dy} {ux},{uy}" fill="{ZONE_1}" fill-opacity="0.35" stroke="#2563eb" stroke-width="2" stroke-dasharray="5,3"/>\n')

    # Flow arrow from u to v capped at <= +6
    s.append(f'  <line x1="{ux}" y1="{uy+22}" x2="{vx}" y2="{vy-28}" stroke="#d97706" stroke-width="4.5" marker-end="url(#arrowAmber)"/>\n')
    s.append(f'  <rect x="{lx-42}" y="{ly+18}" width="84" height="24" rx="7" fill="#ffffff" stroke="#d97706" stroke-width="2"/>\n')
    s.append(f'  <text x="{lx}" y="{ly+35}" text-anchor="middle" fill="#b45309" font-size="13" font-weight="900">cpVal ≤ +6</text>\n')

    # Draw window vertices
    s.append(draw_node(ax, ay, C0, "a", r=17))
    s.append(draw_node(dx, dy, C0, "d", r=17))
    s.append(draw_node(bx, by, C0, "b", r=18))
    s.append(draw_node(cx_n, cy_n, C0, "c", r=18))
    s.append(draw_node(ux, uy, C2, "u", r=20, font_size=15))
    s.append(draw_node(vx, vy, DARK, "v (d≥15)", r=26, font_size=12))

    s.append(f'  <text x="{lx}" y="{py+135}" text-anchor="middle" fill="#1e40af" font-size="14.5" font-weight="800">5-Tuple [a,b,u,c,d] ∈ [5..9]⁵</text>\n')
    s.append(f'  <text x="{lx}" y="{py+438}" text-anchor="middle" fill="#92400e" font-size="14" font-weight="800">Max Spoke Inflow = +6</text>\n')

    # Vertical divider
    s.append(f'  <line x1="{px+284}" y1="{py+82}" x2="{px+284}" y2="{py+455}" stroke="#e2e8f0" stroke-width="2"/>\n')

    # RIGHT SIDE: Bar chart of 60 - 4d for d = 5..17
    rx0 = px + 305
    ry_zero = py + 345
    s.append(f'  <text x="{px+445}" y="{py+102}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="15" font-weight="800">Upper Bound  60 − 4d</text>\n')

    # Zero axis line
    s.append(f'  <line x1="{rx0}" y1="{ry_zero}" x2="{px+582}" y2="{ry_zero}" stroke="#334155" stroke-width="2"/>\n')
    s.append(f'  <text x="{rx0-4}" y="{ry_zero+4}" text-anchor="end" fill="#334155" font-size="11.5" font-weight="800">0</text>\n')

    degrees = [5, 7, 9, 11, 13, 14, 15, 16, 17]
    bar_w = 22
    gap = 8
    for idx, d in enumerate(degrees):
        val = 60 - 4 * d
        bx_bar = rx0 + 10 + idx * (bar_w + gap)
        scale = 4.5
        if val > 0:
            bh = val * scale
            by_bar = ry_zero - bh
            s.append(f'  <rect x="{bx_bar}" y="{by_bar:.1f}" width="{bar_w}" height="{bh:.1f}" rx="4" fill="{ZONE_0}" stroke="#d97706" stroke-width="1.8"/>\n')
            s.append(f'  <text x="{bx_bar+bar_w/2:.1f}" y="{by_bar-6:.1f}" text-anchor="middle" fill="#b45309" font-size="11" font-weight="800">+{val}</text>\n')
            s.append(f'  <text x="{bx_bar+bar_w/2:.1f}" y="{ry_zero+16:.1f}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11" font-weight="800">{d}</text>\n')
        elif val == 0:
            s.append(f'  <circle cx="{bx_bar+bar_w/2:.1f}" cy="{ry_zero}" r="6" fill="{ZONE_G}" stroke="#059669" stroke-width="2.2"/>\n')
            s.append(f'  <text x="{bx_bar+bar_w/2:.1f}" y="{ry_zero-12:.1f}" text-anchor="middle" fill="#065f46" font-size="11.5" font-weight="900">0</text>\n')
            s.append(f'  <text x="{bx_bar+bar_w/2:.1f}" y="{ry_zero+20:.1f}" text-anchor="middle" fill="#065f46" font-size="11.5" font-weight="900">15</text>\n')
        else:
            bh = abs(val) * scale
            by_bar = ry_zero
            s.append(f'  <rect x="{bx_bar}" y="{by_bar:.1f}" width="{bar_w}" height="{bh:.1f}" rx="4" fill="{ZONE_G}" stroke="#059669" stroke-width="1.8"/>\n')
            s.append(f'  <text x="{bx_bar+bar_w/2:.1f}" y="{by_bar+bh+14:.1f}" text-anchor="middle" fill="#065f46" font-size="11" font-weight="800">−{abs(val)}</text>\n')
            s.append(f'  <text x="{bx_bar+bar_w/2:.1f}" y="{ry_zero-8:.1f}" text-anchor="middle" fill="#065f46" font-size="11" font-weight="800">{d}</text>\n')

    # Cutoff bracket for d >= 15
    cut_x = rx0 + 10 + 6 * (bar_w + gap) - 4
    s.append(f'  <rect x="{cut_x}" y="{ry_zero-32}" width="92" height="105" rx="8" fill="none" stroke="#059669" stroke-width="2.2" stroke-dasharray="5,3"/>\n')
    s.append(f'  <text x="{cut_x+46}" y="{ry_zero+92}" text-anchor="middle" fill="#065f46" font-size="13" font-weight="900">d ≥ 15: ≤ 0 ✓</text>\n')
    s.append(f'  <text x="{rx0+95}" y="{ry_zero+52}" text-anchor="middle" fill="#b45309" font-size="13.5" font-weight="800">d ∈ {{5..14}} Active</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 24, py + 480, pw - 48, 46, "c_final(v) ≤ 10(6 − d) + 6d = 60 − 4d ≤ 0  (∀ d ≥ 15)   ⇒   d ∈ {5..14}", "#f8fafc", "#cbd5e1", TEXT_MAIN, 14.5))
    return "".join(s)


def build_panel_3():
    """Panel 3: Rigid 1 + 5d Coordinate Grid of a 2-Ball."""
    s = ['  <!-- PANEL 3: Rigid 1 + 5d Coordinate Grid -->\n']
    px, py, pw, ph = 40, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+22}" y="{py+38}" fill="{TEXT_MAIN}" font-size="16.5" font-weight="800">3. Rigid 1 + 5d Coordinate Grid of a 2-Ball</text>\n')
    s.append(math_pill(px + 380, py + 16, 204, 34, "3 Triangles / Spoke   (5d Slots)", ZONE_1, "#2563eb", "#1e40af", 12))

    # Geometric diagram of a single spoke sector (v, s_i, s_{i+1}) and outer 2-ring petals p1, p2, p3
    vx, vy = px + 302, py + 395
    s_prev = (px + 105, py + 355)
    si = (px + 215, py + 250)
    si1 = (px + 390, py + 250)
    s_next = (px + 500, py + 355)

    # Outer 2-ring petals around s_i and s_{i+1}
    p1 = (px + 115, py + 145)
    p2 = (px + 235, py + 115)
    p3 = (px + 370, py + 115)
    p4 = (px + 490, py + 145)

    # 1-Ring faces (around v)
    s.append(f'  <polygon points="{vx},{vy} {s_prev[0]},{s_prev[1]} {si[0]},{si[1]}" fill="{ZONE_0}" fill-opacity="0.45" stroke="#d97706" stroke-width="2.2"/>\n')
    s.append(f'  <polygon points="{vx},{vy} {si[0]},{si[1]} {si1[0]},{si1[1]}" fill="{ZONE_0}" fill-opacity="0.75" stroke="#d97706" stroke-width="2.8"/>\n')
    s.append(f'  <polygon points="{vx},{vy} {si1[0]},{si1[1]} {s_next[0]},{s_next[1]}" fill="{ZONE_0}" fill-opacity="0.45" stroke="#d97706" stroke-width="2.2"/>\n')

    # 2-Ring petal triangles around s_i and (s_i, s_{i+1})
    s.append(f'  <polygon points="{s_prev[0]},{s_prev[1]} {p1[0]},{p1[1]} {si[0]},{si[1]}" fill="{ZONE_1}" fill-opacity="0.5" stroke="#2563eb" stroke-width="2.2"/>\n')
    s.append(f'  <polygon points="{si[0]},{si[1]} {p1[0]},{p1[1]} {p2[0]},{p2[1]}" fill="{ZONE_1}" fill-opacity="0.7" stroke="#2563eb" stroke-width="2.5"/>\n')
    s.append(f'  <polygon points="{si[0]},{si[1]} {p2[0]},{p2[1]} {p3[0]},{p3[1]}" fill="{ZONE_1}" fill-opacity="0.7" stroke="#2563eb" stroke-width="2.5"/>\n')
    s.append(f'  <polygon points="{si[0]},{si[1]} {p3[0]},{p3[1]} {si1[0]},{si1[1]}" fill="{ZONE_G}" fill-opacity="0.65" stroke="#059669" stroke-width="2.5"/>\n')
    s.append(f'  <polygon points="{si1[0]},{si1[1]} {p3[0]},{p3[1]} {p4[0]},{p4[1]}" fill="{ZONE_1}" fill-opacity="0.5" stroke="#2563eb" stroke-width="2.2"/>\n')
    s.append(f'  <polygon points="{si1[0]},{si1[1]} {p4[0]},{p4[1]} {s_next[0]},{s_next[1]}" fill="{ZONE_1}" fill-opacity="0.5" stroke="#2563eb" stroke-width="2.2"/>\n')

    # Triangle labels (K3 faces)
    s.append(f'  <text x="{px+302}" y="{py+312}" text-anchor="middle" fill="#92400e" font-size="14" font-weight="900">1-Ring K₃</text>\n')
    s.append(f'  <text x="{px+192}" y="{py+172}" text-anchor="middle" fill="#1e40af" font-size="13" font-weight="900">K₃</text>\n')
    s.append(f'  <text x="{px+266}" y="{py+168}" text-anchor="middle" fill="#1e40af" font-size="13" font-weight="900">K₃</text>\n')
    s.append(f'  <text x="{px+336}" y="{py+200}" text-anchor="middle" fill="#065f46" font-size="13" font-weight="900">Shared K₃</text>\n')

    # Draw vertices
    s.append(draw_node(vx, vy, C1, "v (d)", r=24, font_size=13.5))
    s.append(draw_node(s_prev[0], s_prev[1], DARK, "sᵢ₋₁", r=18, font_size=13))
    s.append(draw_node(si[0], si[1], C2, "sᵢ", r=21, font_size=15))
    s.append(draw_node(si1[0], si1[1], C2, "sᵢ₊₁", r=21, font_size=14))
    s.append(draw_node(s_next[0], s_next[1], DARK, "sᵢ₊₂", r=18, font_size=13))

    s.append(draw_node(p1[0], p1[1], C0, "p₁", r=18, font_size=13.5))
    s.append(draw_node(p2[0], p2[1], C0, "p₂", r=18, font_size=13.5))
    s.append(draw_node(p3[0], p3[1], C3, "p₃", r=18, font_size=13.5))
    s.append(draw_node(p4[0], p4[1], C0, "p₄", r=18, font_size=13.5))

    # Callout badge showing deg(s_i) in {5..9} fixes fan count
    s.append(math_pill(px + 34, py + 432, 537, 36, "deg(sᵢ) ∈ {5..9}  ⇒  Uniquely Fixes (# Petals = deg(sᵢ) − 3) in 2-Ball", ZONE_1, "#2563eb", "#1e40af", 13.5))

    # Bottom math formula badge
    s.append(math_pill(px + 24, py + 480, pw - 48, 46, "Triangulation + Internally 6-Connected   ⇒   Degrees in [5..9]⁵ᵈ Fix All Local K₃ Faces", "#f8fafc", "#cbd5e1", TEXT_MAIN, 13.8))
    return "".join(s)


def build_panel_4():
    """Panel 4: Single-Root Interval Tree (439,558 Leaves)."""
    s = ['  <!-- PANEL 4: Single-Root Interval Tree -->\n']
    px, py, pw, ph = 675, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+22}" y="{py+38}" fill="{TEXT_MAIN}" font-size="15.5" font-weight="800">4. Single-Root Interval Tree (439,558 Leaves)</text>\n')
    s.append(math_pill(px + 380, py + 16, 206, 34, "57 Damped* Shards (decide +kernel)", ZONE_P, "#7c3aed", "#5b21b6", 11))

    # Root Box at top: [5..9]^{5d}
    rx, ry = px + 302, py + 102
    s.append(math_pill(rx - 135, ry - 22, 270, 44, "Root Box:  B₀ = [5..9]⁵ᵈ   (d ∈ {5..14})", "#f8fafc", "#334155", TEXT_MAIN, 14))

    # Level 1 Split Node: B2Node.S x₁ mid
    s1x, s1y = px + 302, py + 195
    s.append(f'  <line x1="{rx}" y1="{ry+22}" x2="{s1x}" y2="{s1y-22}" stroke="#475569" stroke-width="3" marker-end="url(#arrowDark)"/>\n')
    s.append(math_pill(s1x - 115, s1y - 22, 230, 44, "B2Node.S  x₁  mid", ZONE_0, "#d97706", "#92400e", 14.5))

    # Left & Right Level 2 Nodes
    l2x, l2y = px + 165, py + 292
    r2x, r2y = px + 440, py + 292

    # Branches from Level 1 to Level 2
    s.append(f'  <line x1="{s1x-45}" y1="{s1y+22}" x2="{l2x+20}" y2="{l2y-22}" stroke="#2563eb" stroke-width="3" marker-end="url(#arrowBlue)"/>\n')
    s.append(f'  <text x="{px+172}" y="{py+245}" text-anchor="middle" fill="#1e40af" font-size="12.5" font-weight="800">x₁ ∈ [5..mid]</text>\n')

    s.append(f'  <line x1="{s1x+45}" y1="{s1y+22}" x2="{r2x-20}" y2="{r2y-22}" stroke="#d97706" stroke-width="3" marker-end="url(#arrowAmber)"/>\n')
    s.append(f'  <text x="{px+435}" y="{py+245}" text-anchor="middle" fill="#b45309" font-size="12.5" font-weight="800">x₁ ∈ [mid+1..9]</text>\n')

    s.append(math_pill(l2x - 95, l2y - 20, 190, 40, "B2Node.S  x₂  mid′", ZONE_0, "#d97706", "#92400e", 13.5))
    s.append(math_pill(r2x - 95, r2y - 20, 190, 40, "B2Node.S  x₃  mid″", ZONE_0, "#d97706", "#92400e", 13.5))

    # 3 Leaf Badges at Level 3
    leaf_y = py + 402
    lf1_x = px + 108
    lf2_x = px + 302
    lf3_x = px + 496

    # Arrows from Level 2 to the 3 Leaf types
    s.append(f'  <line x1="{l2x-35}" y1="{l2y+20}" x2="{lf1_x}" y2="{leaf_y-34}" stroke="#2563eb" stroke-width="3" marker-end="url(#arrowBlue)"/>\n')
    s.append(f'  <line x1="{l2x+35}" y1="{l2y+20}" x2="{lf2_x-25}" y2="{leaf_y-34}" stroke="#7c3aed" stroke-width="3" marker-end="url(#arrowPurple)"/>\n')
    s.append(f'  <line x1="{r2x-35}" y1="{r2y+20}" x2="{lf2_x+25}" y2="{leaf_y-34}" stroke="#7c3aed" stroke-width="3" marker-end="url(#arrowPurple)"/>\n')
    s.append(f'  <line x1="{r2x+35}" y1="{r2y+20}" x2="{lf3_x}" y2="{leaf_y-34}" stroke="#059669" stroke-width="3.5" marker-end="url(#arrowGreen)"/>\n')

    # Leaf 1: .Z (Blue - Discharged <= 0)
    s.append(f'  <rect x="{lf1_x-84}" y="{leaf_y-32}" width="168" height="76" rx="12" fill="{ZONE_1}" stroke="#2563eb" stroke-width="2.2" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{lf1_x}" y="{leaf_y-6}" text-anchor="middle" fill="#1e40af" font-size="16" font-weight="900">Leaf  .Z</text>\n')
    s.append(f'  <text x="{lf1_x}" y="{leaf_y+16}" text-anchor="middle" fill="#1e40af" font-size="12.5" font-weight="800">c_final(v) ≤ 0</text>\n')
    s.append(f'  <text x="{lf1_x}" y="{leaf_y+34}" text-anchor="middle" fill="#2563eb" font-size="11.5" font-weight="800">(Pruned Box ✓)</text>\n')

    # Leaf 2: .C / .G (Purple - Dihedral D_2d Symmetry)
    s.append(f'  <rect x="{lf2_x-84}" y="{leaf_y-32}" width="168" height="76" rx="12" fill="{ZONE_P}" stroke="#7c3aed" stroke-width="2.2" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{lf2_x}" y="{leaf_y-6}" text-anchor="middle" fill="#5b21b6" font-size="16" font-weight="900">Leaf  .C / .G</text>\n')
    s.append(f'  <text x="{lf2_x}" y="{leaf_y+16}" text-anchor="middle" fill="#5b21b6" font-size="12.5" font-weight="800">Dihedral D₂ᵈ Orbit</text>\n')
    s.append(f'  <text x="{lf2_x}" y="{leaf_y+34}" text-anchor="middle" fill="#7c3aed" font-size="11.5" font-weight="800">(Canonical Jump ✓)</text>\n')

    # Leaf 3: .E eid (Green - 633 Config Match)
    s.append(f'  <rect x="{lf3_x-84}" y="{leaf_y-32}" width="168" height="76" rx="12" fill="{ZONE_G}" stroke="#059669" stroke-width="2.5" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{lf3_x}" y="{leaf_y-6}" text-anchor="middle" fill="#065f46" font-size="16" font-weight="900">Leaf  .E eid</text>\n')
    s.append(f'  <text x="{lf3_x}" y="{leaf_y+16}" text-anchor="middle" fill="#065f46" font-size="12.5" font-weight="800">eid ∈ {{0..632}}</text>\n')
    s.append(f'  <text x="{lf3_x}" y="{leaf_y+34}" text-anchor="middle" fill="#059669" font-size="11.5" font-weight="900">(633 Config Match ✓)</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 24, py + 480, pw - 48, 46, "c_final(v) &gt; 0   ⇒   Leaf = .E eid   ⇒   1 of 633 Reducible Configurations Embedded ✓", ZONE_G, "#059669", "#065f46", 13.8))
    return "".join(s)


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    svg = (
        svg_header()
        + build_header_and_legend()
        + build_panel_1()
        + build_panel_2()
        + build_panel_3()
        + build_panel_4()
        + "</svg>\n"
    )
    SVG_PATH.write_text(svg, encoding="utf-8")
    print("Wrote", SVG_PATH)


if __name__ == "__main__":
    main()
```

### H. Proof Slide 3 Generator ([`docs/navigator/proof_slide3_seedk3_tangle_synthesis.svg`](docs/navigator/proof_slide3_seedk3_tangle_synthesis.svg))

```python
import math
from pathlib import Path

OUT_DIR = Path("/Users/fulkanjou/GraphColour/docs/navigator")
SVG_PATH = OUT_DIR / "proof_slide3_seedk3_tangle_synthesis.svg"

C0 = "#1d4ed8"       # Blue
C1 = "#dc2626"       # Red
C2 = "#d97706"       # Amber
C3 = "#059669"       # Green
DARK = "#1e293b"     # Uncolored vertex
PURPLE = "#7c3aed"   # Separating cycle / algebra

ZONE_0 = "#fef3c7"
ZONE_0_STROKE = "#d97706"
ZONE_1 = "#dbeafe"
ZONE_1_STROKE = "#2563eb"
ZONE_G = "#dcfce7"
ZONE_G_STROKE = "#059669"
ZONE_P = "#f3e8ff"
ZONE_P_STROKE = "#7c3aed"
ZONE_R = "#fef2f2"
ZONE_R_STROKE = "#dc2626"

BG = "#f8fafc"
CARD_BG = "#ffffff"
CARD_BORDER = "#cbd5e1"
TEXT_MAIN = "#0f172a"
TEXT_MUTED = "#475569"
FONT = "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"


def svg_header(w=1320, h=1320):
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{FONT}">
  <defs>
    <filter id="cardShadow" x="-5%" y="-5%" width="110%" height="110%">
      <feDropShadow dx="0" dy="3" stdDeviation="5" flood-color="#0f172a" flood-opacity="0.07"/>
    </filter>
    <marker id="arrowBlue" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2563eb"/>
    </marker>
    <marker id="arrowRed" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#dc2626"/>
    </marker>
    <marker id="arrowGreen" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#059669"/>
    </marker>
    <marker id="arrowPurple" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7c3aed"/>
    </marker>
  </defs>
  <rect width="{w}" height="{h}" fill="{BG}"/>
'''


def draw_node(x, y, col, label, r=18, font_size=14):
    return (
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="3" filter="url(#cardShadow)"/>\n'
        f'  <text x="{x:.1f}" y="{y+5:.1f}" text-anchor="middle" fill="#ffffff" font-size="{font_size}" font-weight="800">{label}</text>\n'
    )


def math_pill(x, y, w, h, text, bg="#f1f5f9", stroke="#cbd5e1", tc="#0f172a", fs=14):
    return (
        f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="10" fill="{bg}" stroke="{stroke}" stroke-width="1.6"/>\n'
        f'  <text x="{x+w/2:.1f}" y="{y+h/2+5:.1f}" text-anchor="middle" fill="{tc}" font-size="{fs}" font-weight="800">{text}</text>\n'
    )


def build_header_and_legend():
    s = ['  <!-- HEADER & LEGEND -->\n']
    s.append(f'  <text x="660" y="48" text-anchor="middle" fill="{TEXT_MAIN}" font-size="26" font-weight="800">Proof Slide 3 (Block 3): Single-Triangle (seedK3) Tangle Synthesis</text>\n')

    s.append(f'  <rect x="40" y="74" width="1240" height="52" rx="12" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.5" filter="url(#cardShadow)"/>\n')

    s.append(draw_node(75, 100, C0, "0", r=13, font_size=12))
    s.append(draw_node(103, 100, C1, "1", r=13, font_size=12))
    s.append(draw_node(131, 100, C2, "2", r=13, font_size=12))
    s.append(f'  <text x="154" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">seedK3 Triangle</text>\n')

    s.append(f'  <rect x="305" y="86" width="90" height="28" rx="7" fill="{ZONE_1}" stroke="#2563eb" stroke-width="1.8"/>\n')
    s.append(f'  <text x="350" y="105" text-anchor="middle" fill="#1e40af" font-size="13" font-weight="800">mul (⋈)</text>\n')
    s.append(f'  <text x="408" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">Glue Boundary</text>\n')

    s.append(f'  <rect x="545" y="86" width="90" height="28" rx="7" fill="{ZONE_R}" stroke="#dc2626" stroke-width="1.8"/>\n')
    s.append(f'  <text x="590" y="105" text-anchor="middle" fill="#991b1b" font-size="13" font-weight="800">elim (∃v)</text>\n')
    s.append(f'  <text x="648" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">Project Interior</text>\n')

    s.append(f'  <rect x="790" y="86" width="110" height="28" rx="7" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="1.8"/>\n')
    s.append(f'  <text x="845" y="105" text-anchor="middle" fill="#5b21b6" font-size="13" font-weight="800">79 Atoms</text>\n')
    s.append(f'  <text x="912" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">4-Strand Blocks</text>\n')

    s.append(f'  <rect x="1065" y="86" width="190" height="28" rx="7" fill="{ZONE_G}" stroke="#059669" stroke-width="1.8"/>\n')
    s.append(f'  <text x="1160" y="105" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">Goal: 633 Safe Sets S₀</text>\n')

    return "".join(s)


def build_panel_1():
    """Panel 1: Single Seed Triangle (K3Prog.seedK3)."""
    s = ['  <!-- PANEL 1: Single Seed Triangle -->\n']
    px, py, pw, ph = 40, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+24}" y="{py+38}" fill="{TEXT_MAIN}" font-size="18.5" font-weight="800">1. Seed Triangle (seedK3)</text>\n')
    s.append(math_pill(px + 318, py + 16, 265, 34, "Base Atom = K₃   (Klein ℤ₂ × ℤ₂ Gauge)", ZONE_1, "#2563eb", "#1e40af", 12.5))

    # Left: Large Colored Triangle K3 with vertices 0 (Blue), 1 (Red), 2 (Amber)
    cx1, cy1 = px + 145, py + 265
    u0 = (cx1, cy1 - 102)
    u1 = (cx1 + 98, cy1 + 72)
    u2 = (cx1 - 98, cy1 + 72)
    s.append(f'  <polygon points="{u0[0]},{u0[1]} {u1[0]},{u1[1]} {u2[0]},{u2[1]}" fill="{ZONE_1}" stroke="#1e293b" stroke-width="3.5"/>\n')
    s.append(f'  <text x="{cx1}" y="{cy1+22}" text-anchor="middle" fill="#1e40af" font-size="22" font-weight="900">K₃</text>\n')
    # Edge inequality labels positioned cleanly outside triangle stroke
    s.append(f'  <text x="{cx1+84}" y="{cy1-22}" text-anchor="middle" fill="#475569" font-size="12.5" font-weight="800">c(a)≠c(b)</text>\n')
    s.append(f'  <text x="{cx1-84}" y="{cy1-22}" text-anchor="middle" fill="#475569" font-size="12.5" font-weight="800">c(a)≠c(c)</text>\n')
    s.append(f'  <text x="{cx1}" y="{cy1+96}" text-anchor="middle" fill="#475569" font-size="12.5" font-weight="800">c(b) ≠ c(c)</text>\n')

    s.append(draw_node(u0[0], u0[1], C0, "0", r=21, font_size=16))
    s.append(draw_node(u1[0], u1[1], C1, "1", r=21, font_size=16))
    s.append(draw_node(u2[0], u2[1], C2, "2", r=21, font_size=16))
    s.append(f'  <text x="{u0[0]}" y="{u0[1]-28}" text-anchor="middle" fill="{C0}" font-size="14" font-weight="800">a</text>\n')
    s.append(f'  <text x="{u1[0]+24}" y="{u1[1]+6}" text-anchor="middle" fill="{C1}" font-size="14" font-weight="800">b</text>\n')
    s.append(f'  <text x="{u2[0]-24}" y="{u2[1]+6}" text-anchor="middle" fill="{C2}" font-size="14" font-weight="800">c</text>\n')
    s.append(f'  <text x="{cx1}" y="{cy1+142}" text-anchor="middle" fill="#1e40af" font-size="15" font-weight="800">K3Prog.seedK3 (a, b, c)</text>\n')

    # Center Arrow: deg 4 pad
    s.append(f'  <line x1="{px+264}" y1="{cy1}" x2="{px+326}" y2="{cy1}" stroke="#2563eb" stroke-width="4.5" marker-end="url(#arrowBlue)"/>\n')
    s.append(f'  <text x="{px+295}" y="{cy1-14}" text-anchor="middle" fill="#1e40af" font-size="13" font-weight="800">deg 4 pad</text>\n')

    # Right: 4-Strand Degenerate Boundary Table (a, b, c, b)
    tx, ty, tw, th = px + 344, py + 128, 232, 245
    s.append(f'  <rect x="{tx}" y="{ty}" width="{tw}" height="{th}" rx="12" fill="#f8fafc" stroke="#94a3b8" stroke-width="2"/>\n')
    s.append(f'  <rect x="{tx}" y="{ty}" width="{tw}" height="38" rx="12" fill="{ZONE_0}" stroke="#d97706" stroke-width="2"/>\n')
    s.append(f'  <text x="{tx+tw/2}" y="{ty+24}" text-anchor="middle" fill="#92400e" font-size="14" font-weight="800">4-Strand Table (a, b, c, b)</text>\n')

    rows = [
        [(C0, "0"), (C1, "1"), (C2, "2"), (C1, "1")],
        [(C0, "0"), (C1, "1"), (C3, "3"), (C1, "1")],
        [(C1, "1"), (C2, "2"), (C3, "3"), (C2, "2")],
        [(C2, "2"), (C0, "0"), (C1, "1"), (C0, "0")],
    ]
    col_x = [tx + 38, tx + 90, tx + 142, tx + 194]
    hdr_lbls = ["a", "b", "c", "b"]
    for idx, hx in enumerate(col_x):
        s.append(f'  <text x="{hx}" y="{ty+60}" text-anchor="middle" fill="#475569" font-size="13.5" font-weight="800">{hdr_lbls[idx]}</text>\n')

    for r_i, row in enumerate(rows):
        ry = ty + 90 + r_i * 40
        s.append(f'  <line x1="{tx+16}" y1="{ry-22}" x2="{tx+tw-16}" y2="{ry-22}" stroke="#e2e8f0" stroke-width="1.5"/>\n')
        for c_i, (col_c, lbl_c) in enumerate(row):
            s.append(draw_node(col_x[c_i], ry, col_c, lbl_c, r=13.5, font_size=12))

    s.append(f'  <text x="{tx+tw/2}" y="{cy1+142}" text-anchor="middle" fill="#92400e" font-size="15" font-weight="800">24 Distinct K₃ Rows</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "c(u) ≠ c(v) ≠ c(w)   ⇒   All Interior Colorings Start From One K₃ Triangle", "#f8fafc", "#cbd5e1", TEXT_MAIN, 14.5))
    return "".join(s)


def build_panel_2():
    """Panel 2: Tangle Algebra: mul (Glue) & elim (∃v)."""
    s = ['  <!-- PANEL 2: Tangle Algebra -->\n']
    px, py, pw, ph = 675, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+24}" y="{py+38}" fill="{TEXT_MAIN}" font-size="18.5" font-weight="800">2. Tangle Algebra: mul &amp; elim (∃v)</text>\n')
    s.append(math_pill(px + 358, py + 16, 224, 34, "Relational Join &amp; Projection", ZONE_P, "#7c3aed", "#5b21b6", 13))

    # Left: Two Tangles T1(a,b,c,d) and T2(d,c,e,f) sharing edge (c,d)
    cx1, cy1 = px + 148, py + 265
    pa = (cx1 - 95, cy1 - 75)
    pb = (cx1 - 95, cy1 + 75)
    pc = (cx1, cy1 + 88)
    pd = (cx1, cy1 - 88)
    pe = (cx1 + 95, cy1 + 75)
    pf = (cx1 + 95, cy1 - 75)

    # T1 polygon (left half)
    s.append(f'  <polygon points="{pa[0]},{pa[1]} {pb[0]},{pb[1]} {pc[0]},{pc[1]} {pd[0]},{pd[1]}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="3"/>\n')
    # T2 polygon (right half)
    s.append(f'  <polygon points="{pd[0]},{pd[1]} {pc[0]},{pc[1]} {pe[0]},{pe[1]} {pf[0]},{pf[1]}" fill="{ZONE_0}" stroke="#d97706" stroke-width="3"/>\n')
    # Shared glued boundary (c, d)
    s.append(f'  <line x1="{pd[0]}" y1="{pd[1]}" x2="{pc[0]}" y2="{pc[1]}" stroke="#059669" stroke-width="5.5"/>\n')

    s.append(f'  <text x="{cx1-48}" y="{cy1+6}" text-anchor="middle" fill="#1e40af" font-size="18" font-weight="900">T₁</text>\n')
    s.append(f'  <text x="{cx1+48}" y="{cy1+6}" text-anchor="middle" fill="#92400e" font-size="18" font-weight="900">T₂</text>\n')

    for pt, lbl, col in [
        (pa, "a", DARK),
        (pb, "b", DARK),
        (pc, "c", C3),
        (pd, "d", C3),
        (pe, "e", DARK),
        (pf, "f", DARK),
    ]:
        s.append(draw_node(pt[0], pt[1], col, lbl, r=16, font_size=13.5))

    s.append(f'  <text x="{cx1}" y="{cy1+142}" text-anchor="middle" fill="#065f46" font-size="15" font-weight="800">mul T₁ T₂  (Glue c–d)</text>\n')

    # Center Arrow: elim v
    s.append(f'  <line x1="{px+272}" y1="{cy1}" x2="{px+332}" y2="{cy1}" stroke="#dc2626" stroke-width="4.5" marker-end="url(#arrowRed)"/>\n')
    s.append(f'  <text x="{px+302}" y="{cy1-14}" text-anchor="middle" fill="#991b1b" font-size="13" font-weight="800">elim v</text>\n')

    # Right: Interior vertex v enclosed by 4 outer boundary ports and projected out
    cx2, cy2 = px + 456, py + 265
    R_w = 94
    v0 = (cx2, cy2 - R_w)
    v1 = (cx2 + R_w, cy2)
    v2 = (cx2, cy2 + R_w)
    v3 = (cx2 - R_w, cy2)
    s.append(f'  <polygon points="{v0[0]},{v0[1]} {v1[0]},{v1[1]} {v2[0]},{v2[1]} {v3[0]},{v3[1]}" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="3"/>\n')
    for pt in [v0, v1, v2, v3]:
        s.append(f'  <line x1="{cx2}" y1="{cy2}" x2="{pt[0]}" y2="{pt[1]}" stroke="#dc2626" stroke-width="3" stroke-dasharray="6,4"/>\n')
    for pt, lbl in [(v0, "a"), (v1, "f"), (v2, "e"), (v3, "b")]:
        s.append(draw_node(pt[0], pt[1], DARK, lbl, r=17, font_size=14))
    s.append(f'  <circle cx="{cx2}" cy="{cy2}" r="29" fill="none" stroke="#dc2626" stroke-width="3" stroke-dasharray="5,3"/>\n')
    s.append(draw_node(cx2, cy2, C1, "∃v", r=20, font_size=13.5))
    s.append(f'  <text x="{cx2}" y="{cy2+142}" text-anchor="middle" fill="#991b1b" font-size="15" font-weight="800">elim v T  (Project Out v)</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "mul T₁ T₂ = T₁ ⋈ T₂     |     elim v T = { ∂c  |  ∃ c(v) ∈ Fin 4,  c ∈ T }", "#f8fafc", "#cbd5e1", TEXT_MAIN, 14.5))
    return "".join(s)


def draw_mini_atom_card(x, y, w, h, title, subtitle, kind, bg, stroke, tc):
    s = []
    s.append(f'  <rect x="{x}" y="{y}" width="{w}" height="{h}" rx="12" fill="{bg}" stroke="{stroke}" stroke-width="2"/>\n')
    s.append(f'  <text x="{x+12}" y="{y+26}" fill="{tc}" font-size="13.5" font-weight="800">{title}</text>\n')
    s.append(f'  <text x="{x+12}" y="{y+46}" fill="#475569" font-size="11.5" font-weight="700">{subtitle}</text>\n')

    # Mini 4-strand diamond on the right side of the card (cleanly separated from left labels)
    cx = x + w - 46
    cy = y + h / 2 + 8
    r = 30
    top = (cx, cy - r)
    right = (cx + r, cy)
    bot = (cx, cy + r)
    left = (cx - r, cy)
    s.append(f'  <polygon points="{top[0]},{top[1]} {right[0]},{right[1]} {bot[0]},{bot[1]} {left[0]},{left[1]}" fill="#ffffff" stroke="{stroke}" stroke-width="2.2"/>\n')

    if kind == "k3":
        s.append(f'  <line x1="{top[0]}" y1="{top[1]}" x2="{bot[0]}" y2="{bot[1]}" stroke="{stroke}" stroke-width="2.2"/>\n')
    elif kind == "diamond":
        s.append(f'  <line x1="{left[0]}" y1="{left[1]}" x2="{right[0]}" y2="{right[1]}" stroke="{stroke}" stroke-width="2.2"/>\n')
    elif kind == "wheel":
        for pt in [top, right, bot, left]:
            s.append(f'  <line x1="{cx}" y1="{cy}" x2="{pt[0]}" y2="{pt[1]}" stroke="{stroke}" stroke-width="1.8"/>\n')
        s.append(f'  <circle cx="{cx}" cy="{cy}" r="5" fill="{C1}"/>\n')
    elif kind == "fan":
        p1 = (cx - 10, cy)
        p2 = (cx + 10, cy)
        s.append(f'  <line x1="{p1[0]}" y1="{p1[1]}" x2="{p2[0]}" y2="{p2[1]}" stroke="{stroke}" stroke-width="1.8"/>\n')
        for pt in [top, left, bot]:
            s.append(f'  <line x1="{p1[0]}" y1="{p1[1]}" x2="{pt[0]}" y2="{pt[1]}" stroke="{stroke}" stroke-width="1.5"/>\n')
        for pt in [top, right, bot]:
            s.append(f'  <line x1="{p2[0]}" y1="{p2[1]}" x2="{pt[0]}" y2="{pt[1]}" stroke="{stroke}" stroke-width="1.5"/>\n')
        s.append(f'  <circle cx="{p1[0]}" cy="{p1[1]}" r="4.2" fill="{C1}"/>\n')
        s.append(f'  <circle cx="{p2[0]}" cy="{p2[1]}" r="4.2" fill="{C1}"/>\n')

    for pt in [top, right, bot, left]:
        s.append(f'  <circle cx="{pt[0]}" cy="{pt[1]}" r="5" fill="{DARK}" stroke="#ffffff" stroke-width="1.5"/>\n')
    return "".join(s)


def build_panel_3():
    """Panel 3: 79 Prime 4-Strand Tangle Atoms."""
    s = ['  <!-- PANEL 3: 79 Prime 4-Strand Tangle Atoms -->\n']
    px, py, pw, ph = 40, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+24}" y="{py+38}" fill="{TEXT_MAIN}" font-size="18.5" font-weight="800">3. 79 Prime 4-Strand Tangle Atoms</text>\n')
    s.append(math_pill(px + 345, py + 16, 236, 34, "17,620 Entries   (K3SynthPure79)", ZONE_G, "#059669", "#065f46", 13))

    # Left: Root seedK3 triangle feeding synthesis tree
    rx, ry = px + 84, py + 265
    t0 = (rx, ry - 48)
    t1 = (rx + 44, ry + 34)
    t2 = (rx - 44, ry + 34)
    s.append(f'  <polygon points="{t0[0]},{t0[1]} {t1[0]},{t1[1]} {t2[0]},{t2[1]}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="3"/>\n')
    s.append(draw_node(t0[0], t0[1], C0, "0", r=13, font_size=11))
    s.append(draw_node(t1[0], t1[1], C1, "1", r=13, font_size=11))
    s.append(draw_node(t2[0], t2[1], C2, "2", r=13, font_size=11))
    s.append(f'  <text x="{rx}" y="{ry+68}" text-anchor="middle" fill="#1e40af" font-size="14" font-weight="800">seedK3</text>\n')

    # Synthesis fan arrows
    for ty_dest in [py + 150, py + 225, py + 305, py + 380]:
        s.append(f'  <line x1="{rx+52}" y1="{ry}" x2="{px+182}" y2="{ty_dest}" stroke="#7c3aed" stroke-width="2.5" marker-end="url(#arrowPurple)"/>\n')

    # Right 2x2 grid of 4-strand Atom cards
    cw, ch = 186, 118
    c1x, c2x = px + 194, px + 394
    r1y, r2y = py + 125, py + 268

    s.append(draw_mini_atom_card(c1x, r1y, cw, ch, "Atom 0: Base K₃", "Ports (a, b, c, b)", "k3", ZONE_1, "#2563eb", "#1e40af"))
    s.append(draw_mini_atom_card(c2x, r1y, cw, ch, "Atom 1: Diamond", "2 Glued K₃", "diamond", ZONE_0, "#d97706", "#92400e"))
    s.append(draw_mini_atom_card(c1x, r2y, cw, ch, "Atom 12: 4-Wheel", "1 Interior Vertex", "wheel", ZONE_P, "#7c3aed", "#5b21b6"))
    s.append(draw_mini_atom_card(c2x, r2y, cw, ch, "Atom 78: Tri-Fan", "Multi-Interior", "fan", ZONE_G, "#059669", "#065f46"))

    s.append(f'  <text x="{px+385}" y="{py+425}" text-anchor="middle" fill="#475569" font-size="14.5" font-weight="800">All 79 Atoms (0 .. 78) Synthesized Exclusively From seedK3</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "all79_progs_cover_atom_graphs = true   (Every Atom Edge Covered by seedK3)", ZONE_G, "#059669", "#065f46", 13.8))
    return "".join(s)


def build_panel_4():
    """Panel 4: Gluing Words W -> 633 Initial Safe Sets S0."""
    s = ['  <!-- PANEL 4: Gluing Words W -> 633 Initial Safe Sets S0 -->\n']
    px, py, pw, ph = 675, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+24}" y="{py+38}" fill="{TEXT_MAIN}" font-size="18.5" font-weight="800">4. Gluing Words W → 633 Safe Sets</text>\n')
    s.append(math_pill(px + 345, py + 16, 236, 34, "249 D + 333 CF + 51 CM = 633", ZONE_0, "#d97706", "#92400e", 13))

    # Left: Configuration inside r-ring assembled by Gluing Word W
    cx1, cy1 = px + 148, py + 265
    R_ring = 98
    ring_pts = []
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        ring_pts.append((cx1 + R_ring * math.cos(ang), cy1 + R_ring * math.sin(ang)))

    s.append(f'  <polygon points="{" ".join(f"{x:.1f},{y:.1f}" for x,y in ring_pts)}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="3"/>\n')

    # Internal triangulation spokes & atoms
    in1 = (cx1, cy1 - 30)
    in2 = (cx1 - 28, cy1 + 26)
    in3 = (cx1 + 28, cy1 + 26)
    s.append(f'  <polygon points="{in1[0]},{in1[1]} {in2[0]},{in2[1]} {in3[0]},{in3[1]}" fill="{ZONE_0}" stroke="#d97706" stroke-width="2.5"/>\n')
    for rpt in ring_pts:
        for ipt in [in1, in2, in3]:
            if math.hypot(rpt[0] - ipt[0], rpt[1] - ipt[1]) < 95:
                s.append(f'  <line x1="{rpt[0]:.1f}" y1="{rpt[1]:.1f}" x2="{ipt[0]:.1f}" y2="{ipt[1]:.1f}" stroke="#64748b" stroke-width="1.8" stroke-dasharray="4,3"/>\n')

    for k, pt in enumerate(ring_pts):
        s.append(draw_node(pt[0], pt[1], DARK, f"r{k+1}", r=15.5, font_size=12))
    for k, pt in enumerate([in1, in2, in3]):
        s.append(draw_node(pt[0], pt[1], C1, f"u{k+1}", r=13.5, font_size=11))

    s.append(f'  <text x="{cx1}" y="{cy1+142}" text-anchor="middle" fill="#1e40af" font-size="15" font-weight="800">Word W (Ring 6 ≤ r ≤ 14)</text>\n')

    # Center Arrow: evalWord W
    s.append(f'  <line x1="{px+266}" y1="{cy1}" x2="{px+328}" y2="{cy1}" stroke="#059669" stroke-width="4.5" marker-end="url(#arrowGreen)"/>\n')
    s.append(f'  <text x="{px+297}" y="{cy1-14}" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">evalWord W</text>\n')

    # Right: Resulting Nat Bitmask S0 = initG0 of 0-swap extendable ring colorings
    bx, by, bw, bh = px + 344, py + 128, 232, 245
    s.append(f'  <rect x="{bx}" y="{by}" width="{bw}" height="{bh}" rx="12" fill="#f8fafc" stroke="#059669" stroke-width="2.2"/>\n')
    s.append(f'  <rect x="{bx}" y="{by}" width="{bw}" height="38" rx="12" fill="{ZONE_G}" stroke="#059669" stroke-width="2.2"/>\n')
    s.append(f'  <text x="{bx+bw/2}" y="{by+24}" text-anchor="middle" fill="#065f46" font-size="14" font-weight="800">Bitmask S₀ = initG0[idx]</text>\n')

    # Visual bitmask grid + ring colorings
    bit_rows = [
        ("c₁ = (0,1,2,0,1,2)", "1", ZONE_G, "#059669", "Extendable ✓"),
        ("c₂ = (0,1,2,1,0,2)", "0", ZONE_R, "#dc2626", "Blocked ✗"),
        ("c₃ = (0,1,3,0,2,1)", "1", ZONE_G, "#059669", "Extendable ✓"),
        ("c₄ = (0,1,3,2,0,3)", "1", ZONE_G, "#059669", "Extendable ✓"),
    ]
    for r_i, (clbl, bitval, rbg, rst, status) in enumerate(bit_rows):
        ry = by + 56 + r_i * 46
        s.append(f'  <rect x="{bx+12}" y="{ry}" width="{bw-24}" height="36" rx="8" fill="{rbg}" stroke="{rst}" stroke-width="1.5"/>\n')
        s.append(f'  <text x="{bx+22}" y="{ry+23}" fill="{TEXT_MAIN}" font-size="12" font-weight="800">{clbl}</text>\n')
        s.append(f'  <text x="{bx+bw-22}" y="{ry+23}" text-anchor="end" fill="{rst}" font-size="12.5" font-weight="900">bit={bitval}</text>\n')

    s.append(f'  <text x="{bx+bw/2}" y="{cy1+142}" text-anchor="middle" fill="#065f46" font-size="15" font-weight="800">633 Certified Bitmasks S₀</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 28, py + 480, pw - 56, 46, "c ∈ S₀ (initG0)   ⇒   ∃ Valid 4-Coloring of Config Interior Matching c on Ring R", ZONE_G, "#059669", "#065f46", 13.8))
    return "".join(s)


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    svg = (
        svg_header()
        + build_header_and_legend()
        + build_panel_1()
        + build_panel_2()
        + build_panel_3()
        + build_panel_4()
        + "</svg>\n"
    )
    SVG_PATH.write_text(svg, encoding="utf-8")
    print("Wrote", SVG_PATH)


if __name__ == "__main__":
    main()
```

### I. Proof Slide 4 Generator ([`docs/navigator/proof_slide4_bitparallel_kempe_closure.svg`](docs/navigator/proof_slide4_bitparallel_kempe_closure.svg))

```python
import math
from pathlib import Path

OUT_DIR = Path("/Users/fulkanjou/GraphColour/docs/navigator")
SVG_PATH = OUT_DIR / "proof_slide4_bitparallel_kempe_closure.svg"

C0 = "#1d4ed8"       # Blue
C1 = "#dc2626"       # Red
C2 = "#d97706"       # Amber
C3 = "#059669"       # Green
DARK = "#1e293b"     # Dark slate
PURPLE = "#7c3aed"   # Purple

ZONE_0 = "#fef3c7"
ZONE_0_STROKE = "#d97706"
ZONE_1 = "#dbeafe"
ZONE_1_STROKE = "#2563eb"
ZONE_G = "#dcfce7"
ZONE_G_STROKE = "#059669"
ZONE_P = "#f3e8ff"
ZONE_P_STROKE = "#7c3aed"
ZONE_R = "#fef2f2"
ZONE_R_STROKE = "#dc2626"

BG = "#f8fafc"
CARD_BG = "#ffffff"
CARD_BORDER = "#cbd5e1"
TEXT_MAIN = "#0f172a"
TEXT_MUTED = "#475569"
FONT = "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"
MONO = "ui-monospace, 'SFMono-Regular', Menlo, Monaco, Consolas, monospace"


def svg_header(w=1320, h=1320):
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{FONT}">
  <defs>
    <filter id="cardShadow" x="-5%" y="-5%" width="110%" height="110%">
      <feDropShadow dx="0" dy="3" stdDeviation="5" flood-color="#0f172a" flood-opacity="0.07"/>
    </filter>
    <marker id="arrowBlue" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2563eb"/>
    </marker>
    <marker id="arrowRed" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#dc2626"/>
    </marker>
    <marker id="arrowGreen" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#059669"/>
    </marker>
    <marker id="arrowPurple" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7c3aed"/>
    </marker>
    <marker id="arrowAmber" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#d97706"/>
    </marker>
  </defs>
  <rect width="{w}" height="{h}" fill="{BG}"/>
'''


def draw_node(x, y, col, label, r=18, font_size=14):
    return (
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="3" filter="url(#cardShadow)"/>\n'
        f'  <text x="{x:.1f}" y="{y+5:.1f}" text-anchor="middle" fill="#ffffff" font-size="{font_size}" font-weight="800">{label}</text>\n'
    )


def math_pill(x, y, w, h, text, bg="#f1f5f9", stroke="#cbd5e1", tc="#0f172a", fs=14):
    return (
        f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="10" fill="{bg}" stroke="{stroke}" stroke-width="1.6"/>\n'
        f'  <text x="{x+w/2:.1f}" y="{y+h/2+5:.1f}" text-anchor="middle" fill="{tc}" font-size="{fs}" font-weight="800">{text}</text>\n'
    )


def build_header_and_legend():
    s = ['  <!-- HEADER & LEGEND -->\n']
    s.append(f'  <text x="660" y="48" text-anchor="middle" fill="{TEXT_MAIN}" font-size="25" font-weight="800">Proof Slide 4 (Block 4): Bit-Parallel Kempe Closure &amp; 7-Line Induction</text>\n')

    s.append(f'  <rect x="40" y="74" width="1240" height="52" rx="12" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.5" filter="url(#cardShadow)"/>\n')

    s.append(f'  <rect x="65" y="86" width="28" height="28" rx="6" fill="{ZONE_G}" stroke="#059669" stroke-width="2"/>\n')
    s.append(f'  <text x="79" y="105" text-anchor="middle" fill="#065f46" font-size="14" font-weight="900">0</text>\n')
    s.append(f'  <text x="105" y="105" fill="#065f46" font-size="14" font-weight="700">Safe Sₘ (Extendable)</text>\n')

    s.append(f'  <rect x="290" y="86" width="28" height="28" rx="6" fill="{ZONE_R}" stroke="#dc2626" stroke-width="2"/>\n')
    s.append(f'  <text x="304" y="105" text-anchor="middle" fill="#991b1b" font-size="14" font-weight="900">1</text>\n')
    s.append(f'  <text x="330" y="105" fill="#991b1b" font-size="14" font-weight="700">Bad Bit Bₘ = 𝒞ᵣ \\ Sₘ</text>\n')

    s.append(f'  <rect x="520" y="86" width="145" height="28" rx="7" fill="{ZONE_1}" stroke="#2563eb" stroke-width="1.8"/>\n')
    s.append(f'  <text x="592.5" y="105" text-anchor="middle" fill="#1e40af" font-size="13" font-weight="800">∃ Pair p, ∀ Match M</text>\n')
    s.append(f'  <text x="678" y="105" fill="{TEXT_MAIN}" font-size="14" font-weight="700">Adversarial Kempe Step</text>\n')

    s.append(f'  <rect x="865" y="86" width="150" height="28" rx="7" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="1.8"/>\n')
    s.append(f'  <text x="940" y="105" text-anchor="middle" fill="#5b21b6" font-size="13" font-weight="800">decide +kernel</text>\n')

    s.append(f'  <rect x="1045" y="86" width="210" height="28" rx="7" fill="{ZONE_G}" stroke="#059669" stroke-width="1.8"/>\n')
    s.append(f'  <text x="1150" y="105" text-anchor="middle" fill="#065f46" font-size="13" font-weight="800">Q.E.D.: M.graph.Colorable 4</text>\n')

    return "".join(s)


def build_panel_1():
    """Panel 1: 1. Bit-Parallel Nat Packing of Ring Colorings."""
    s = ['  <!-- PANEL 1: Bit-Parallel Nat Packing -->\n']
    px, py, pw, ph = 40, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+22}" y="{py+38}" fill="{TEXT_MAIN}" font-size="16.5" font-weight="800">1. Bit-Parallel Nat Packing of Ring Colorings</text>\n')
    s.append(math_pill(px + 382, py + 16, 205, 32, "|𝒞₁₄| = 199,291 Bits   (1 GMP Nat)", ZONE_1, "#2563eb", "#1e40af", 11.5))

    # Top: Canonical ring colorings c0, c1, c2, ..., c_{N-1}
    bits = [
        ("c₀", 0, "S₀"),
        ("c₁", 1, "B₀"),
        ("c₂", 0, "S₀"),
        ("c₃", 1, "B₀"),
        ("c₄", 1, "B₀"),
        ("c₅", 0, "S₀"),
        ("⋯", -1, ""),
        ("cₙ₋₂", 1, "B₀"),
        ("cₙ₋₁", 0, "S₀"),
    ]
    rx = px + 34
    ry = py + 125
    cw = 59
    ch = 68

    # Header bar over register
    s.append(f'  <text x="{px+pw/2}" y="{py+88}" text-anchor="middle" fill="#1e40af" font-size="15" font-weight="800">Single Arbitrary-Precision GMP Nat Register  B₀  (initG0)</text>\n')

    for i, (lbl, bval, tag) in enumerate(bits):
        cx = rx + i * cw
        s.append(f'  <text x="{cx+cw/2:.1f}" y="{ry-10}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="13" font-weight="800">{lbl}</text>\n')
        if bval == 0:
            bg, st, tc = ZONE_G, "#059669", "#065f46"
            bstr = "0"
        elif bval == 1:
            bg, st, tc = ZONE_R, "#dc2626", "#991b1b"
            bstr = "1"
        else:
            bg, st, tc = "#f1f5f9", "#94a3b8", "#475569"
            bstr = "⋯"
        s.append(f'  <rect x="{cx:.1f}" y="{ry:.1f}" width="{cw-4:.1f}" height="{ch:.1f}" rx="8" fill="{bg}" stroke="{st}" stroke-width="2.2"/>\n')
        s.append(f'  <text x="{cx+(cw-4)/2:.1f}" y="{ry+36:.1f}" text-anchor="middle" fill="{tc}" font-size="24" font-weight="900">{bstr}</text>\n')
        if tag:
            s.append(f'  <text x="{cx+(cw-4)/2:.1f}" y="{ry+56:.1f}" text-anchor="middle" fill="{tc}" font-size="11.5" font-weight="800">{tag}</text>\n')

    # Legend badges under register
    s.append(math_pill(px + 34, ry + 84, 255, 34, "Bit = 0  :  c ∈ S₀ = initG0  (0 Swaps)", ZONE_G, "#059669", "#065f46", 12.5))
    s.append(math_pill(px + 310, ry + 84, 260, 34, "Bit = 1  :  c ∈ B₀ = 𝒞ᵣ \\ S₀  (Bad)", ZONE_R, "#dc2626", "#991b1b", 12.5))

    # Butterfly / Pascal Shift Diagram in lower half
    by_top = ry + 148
    s.append(f'  <rect x="{px+34}" y="{by_top-18}" width="{pw-68}" height="175" rx="14" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.6"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{by_top+6}" text-anchor="middle" fill="#5b21b6" font-size="14.5" font-weight="800">Pascal / Butterfly Bit-Shift Lookup  (O(1) Word Shift &amp; Mask)</text>\n')

    bx_nodes = [px + 105, px + 235, px + 365, px + 495]
    top_y = by_top + 40
    bot_y = by_top + 126
    mid_y = (top_y + bot_y) / 2

    # Crossing butterfly arrows
    pairs = [(0, 1, "#2563eb", "arrowBlue"), (1, 0, "#7c3aed", "arrowPurple"),
             (2, 3, "#2563eb", "arrowBlue"), (3, 2, "#7c3aed", "arrowPurple")]
    for i1, i2, col, mk in pairs:
        x1, x2 = bx_nodes[i1], bx_nodes[i2]
        s.append(f'  <line x1="{x1}" y1="{top_y+16}" x2="{x2}" y2="{bot_y-18}" stroke="{col}" stroke-width="3" marker-end="url(#{mk})"/>\n')

    # Opaque pills at crossing centers so text doesn't collide with crossing lines
    s.append(math_pill((bx_nodes[0]+bx_nodes[1])/2 - 44, mid_y - 12, 88, 24, "B &gt;&gt; Δ(M)", "#ffffff", "#7c3aed", "#5b21b6", 11.5))
    s.append(math_pill((bx_nodes[2]+bx_nodes[3])/2 - 48, mid_y - 12, 96, 24, "B &amp;&amp;&amp; mask", "#ffffff", "#2563eb", "#1e40af", 11.5))

    top_lbls = [("c₁", C1), ("Flip(c₁)", C3), ("c₃", C1), ("Flip(c₃)", C3)]
    bot_lbls = [("Flip(c₁)", C3), ("c₁′ ∈ S₀", C3), ("Flip(c₃)", C3), ("c₃′ ∈ S₀", C3)]
    for idx, x in enumerate(bx_nodes):
        tl, tc = top_lbls[idx]
        bl, bc = bot_lbls[idx]
        s.append(math_pill(x - 46, top_y - 14, 92, 30, tl, ZONE_1 if tc == C3 else ZONE_R, tc, "#0f172a", 12.5))
        s.append(math_pill(x - 46, bot_y - 16, 92, 30, bl, ZONE_G, bc, "#065f46", 12.5))

    # Bottom math formula badge
    s.append(math_pill(px + 24, py + 482, pw - 48, 46, "Bit(B₀, c) = 1   ⇔   c ∈ 𝒞ᵣ \\ S₀   (Not Yet Directly Extendable)", "#f8fafc", "#cbd5e1", TEXT_MAIN, 14.5))
    return "".join(s)


def build_panel_2():
    """Panel 2: 2. Adversarial Catalan Quantifier (kempeStep)."""
    s = ['  <!-- PANEL 2: Adversarial Catalan Quantifier -->\n']
    px, py, pw, ph = 675, 148, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+22}" y="{py+38}" fill="{TEXT_MAIN}" font-size="16.5" font-weight="800">2. Adversarial Catalan Quantifier (kempeStep)</text>\n')
    s.append(math_pill(px + 388, py + 16, 198, 32, "∃ Pair ∈ 3,  ∀ Matching M ∈ Cᵣ₋₁", ZONE_P, "#7c3aed", "#5b21b6", 11.5))

    # Top node: c not in S_m
    cx = px + 302
    y_top = py + 100

    # ∃ OR-gate level (3 color pairings)
    y_pair = py + 205
    pair_xs = [px + 115, px + 302, px + 490]
    pair_info = [
        ("p₁: (0,1)|(2,3)", ZONE_R, "#dc2626", "#991b1b", "✗ Fails M₂", False),
        ("p₂: (0,2)|(1,3)", ZONE_G, "#059669", "#065f46", "★ Winning Pair", True),
        ("p₃: (0,3)|(1,2)", ZONE_R, "#dc2626", "#991b1b", "✗ Fails M₁", False),
    ]

    # Branches from c to 3 pairs
    for idx, px_i in enumerate(pair_xs):
        is_win = pair_info[idx][5]
        col = "#059669" if is_win else "#94a3b8"
        sw = "4" if is_win else "2.5"
        dash = "" if is_win else ' stroke-dasharray="6,4"'
        mk = ' marker-end="url(#arrowGreen)"' if is_win else ""
        s.append(f'  <line x1="{cx}" y1="{y_top+24}" x2="{px_i}" y2="{y_pair-24}" stroke="{col}" stroke-width="{sw}"{dash}{mk}/>\n')

    # Draw top node c not in S_m and ∃ OR badge
    s.append(math_pill(cx - 88, y_top - 22, 176, 44, "Bad Ring Coloring  c ∉ Sₘ", ZONE_R, "#dc2626", "#991b1b", 13.5))
    s.append(math_pill(cx - 72, y_top + 34, 144, 26, "∃ Color Pair  (OR |||)", ZONE_0, "#d97706", "#92400e", 12))

    # Draw the 3 pair nodes
    for idx, px_i in enumerate(pair_xs):
        lbl, bg, st, tc, sub, is_win = pair_info[idx]
        s.append(math_pill(px_i - 76, y_pair - 22, 152, 42, lbl, bg, st, tc, 13))
        if not is_win:
            s.append(f'  <text x="{px_i}" y="{y_pair+38}" text-anchor="middle" fill="#991b1b" font-size="12.5" font-weight="800">{sub}</text>\n')

    # From winning pair p2 (center), branch across ALL Catalan matchings M_1, M_2, ..., M_C (∀ AND-gate)
    y_and = py + 262
    y_match = py + 335
    y_safe = py + 432

    match_xs = [px + 100, px + 235, px + 370, px + 505]
    match_lbls = ["Matching M₁", "Matching M₂", "⋯", "Matching M_C"]

    for idx, mx in enumerate(match_xs):
        s.append(f'  <line x1="{pair_xs[1]}" y1="{y_pair+20}" x2="{mx}" y2="{y_match-20}" stroke="#2563eb" stroke-width="3.2" marker-end="url(#arrowBlue)"/>\n')
        s.append(f'  <line x1="{mx}" y1="{y_match+20}" x2="{mx}" y2="{y_safe-26}" stroke="#059669" stroke-width="3.5" marker-end="url(#arrowGreen)"/>\n')

    # ∀ AND badge on the fan-out
    s.append(math_pill(cx - 102, y_and - 13, 204, 28, "∀ Catalan Matching M  (AND &amp;&amp;&amp;)", ZONE_1, "#2563eb", "#1e40af", 12))

    # Draw Catalan matching boxes and target S_m circles
    for idx, mx in enumerate(match_xs):
        ml = match_lbls[idx]
        s.append(math_pill(mx - 56, y_match - 18, 112, 36, ml, ZONE_1, "#2563eb", "#1e40af", 12.5))
        # Target green circle inside S_m
        s.append(f'  <circle cx="{mx}" cy="{y_safe}" r="24" fill="{ZONE_G}" stroke="#059669" stroke-width="2.8" filter="url(#cardShadow)"/>\n')
        s.append(f'  <text x="{mx}" y="{y_safe-2}" text-anchor="middle" fill="#065f46" font-size="11.5" font-weight="900">∈ Sₘ</text>\n')
        s.append(f'  <text x="{mx}" y="{y_safe+14}" text-anchor="middle" fill="#059669" font-size="14" font-weight="900">✓</text>\n')

    # Bottom math formula badge
    s.append(math_pill(px + 20, py + 482, pw - 40, 46, "c ∈ Sₘ₊₁   ⇔   ∃ Color Pair p,  ∀ Catalan Matching M,  ∃ Flip(c, M) ∈ Sₘ", "#f8fafc", "#cbd5e1", TEXT_MAIN, 13.8))
    return "".join(s)


def build_panel_3():
    """Panel 3: 3. Peeling Bad Bits to Zero (runKempeLoop)."""
    s = ['  <!-- PANEL 3: Peeling Bad Bits to Zero -->\n']
    px, py, pw, ph = 40, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+22}" y="{py+38}" fill="{TEXT_MAIN}" font-size="16.5" font-weight="800">3. Peeling Bad Bits to Zero (runKempeLoop)</text>\n')
    s.append(math_pill(px + 372, py + 16, 215, 32, "64 PureCerts Shards   (0 native_decide)", ZONE_G, "#059669", "#065f46", 11.2))

    # Left: Concentric expanding safe sets S0 subset S1 subset S2 subset S_k = C_r
    cx_L = px + 165
    cy_L = py + 265

    rings = [
        (132, ZONE_G, "#059669", "3.2", "", "S_k = 𝒞ᵣ  (100% Safe)", -105, "#065f46"),
        (98, "#dcfce7", "#10b981", "2.4", "6,3", "S₂", -74, "#065f46"),
        (66, "#bbf7d0", "#059669", "2.4", "6,3", "S₁", -43, "#065f46"),
        (36, "#86efac", "#047857", "2.6", "", "S₀", 5, "#064e3b"),
    ]
    for r_rad, fill_c, str_c, sw, dash, lbl, ly_off, tc in rings:
        d_attr = f' stroke-dasharray="{dash}"' if dash else ""
        s.append(f'  <circle cx="{cx_L}" cy="{cy_L}" r="{r_rad}" fill="{fill_c}" fill-opacity="0.7" stroke="{str_c}" stroke-width="{sw}"{d_attr}/>\n')
        s.append(f'  <text x="{cx_L}" y="{cy_L+ly_off}" text-anchor="middle" fill="{tc}" font-size="12.5" font-weight="900">{lbl}</text>\n')

    # Expanding arrows outward from S0
    for ang_deg in [35, 145, 215, 325]:
        ar = math.radians(ang_deg)
        x1 = cx_L + 38 * math.cos(ar)
        y1 = cy_L + 38 * math.sin(ar)
        x2 = cx_L + 122 * math.cos(ar)
        y2 = cy_L + 122 * math.sin(ar)
        s.append(f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="#059669" stroke-width="2.5" marker-end="url(#arrowGreen)"/>\n')

    s.append(f'  <text x="{cx_L}" y="{cy_L+162}" text-anchor="middle" fill="#065f46" font-size="14.5" font-weight="800">S₀ ⊂ S₁ ⊂ S₂ ⊂ ⋯ ⊂ S_k = 𝒞ᵣ</text>\n')

    # Right: Shrinking bad bitmasks B0 -> B1 -> B2 -> B_k = 0
    rx_R = px + 335
    ry_start = py + 115
    row_h = 68

    steps = [
        ("B₀", "1101101110", "78,412 bad", ZONE_R, "#dc2626", "#991b1b"),
        ("B₁", "0100101010", "14,209 bad", ZONE_0, "#d97706", "#92400e"),
        ("B₂", "0000100000", "312 bad", ZONE_0, "#d97706", "#92400e"),
        ("B_k", "0000000000", "0 bad  ✓", ZONE_G, "#059669", "#065f46"),
    ]

    s.append(f'  <text x="{rx_R+120}" y="{py+92}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="14.5" font-weight="800">Shrinking Bad Bitmasks  (Bₘ → 0)</text>\n')

    for idx, (blbl, bbits, bcnt, bg, st, tc) in enumerate(steps):
        yy = ry_start + idx * row_h
        s.append(f'  <rect x="{rx_R}" y="{yy}" width="242" height="44" rx="9" fill="{bg}" stroke="{st}" stroke-width="2"/>\n')
        s.append(f'  <text x="{rx_R+24}" y="{yy+27}" text-anchor="middle" fill="{tc}" font-size="14.5" font-weight="900">{blbl}</text>\n')
        s.append(f'  <text x="{rx_R+102}" y="{yy+27}" text-anchor="middle" fill="{tc}" font-family="{MONO}" font-size="13" font-weight="800">{bbits}</text>\n')
        s.append(f'  <text x="{rx_R+196}" y="{yy+27}" text-anchor="middle" fill="{tc}" font-size="12" font-weight="800">{bcnt}</text>\n')
        if idx < len(steps) - 1:
            s.append(f'  <line x1="{rx_R+121}" y1="{yy+44}" x2="{rx_R+121}" y2="{yy+row_h-2}" stroke="#64748b" stroke-width="2.5" marker-end="url(#arrowBlue)"/>\n')

    # Kernel check badge below B_k
    s.append(math_pill(rx_R, ry_start + 4 * row_h + 6, 242, 38, "decide +kernel : (B_k &amp;&amp;&amp; target) == 0", ZONE_P, "#7c3aed", "#5b21b6", 12))

    # Bottom math formula badge
    s.append(math_pill(px + 20, py + 482, pw - 40, 46, "(B_k &amp;&amp;&amp; ctx.prop) == 0   ⇒   S_k = 𝒞ᵣ   (Every Ring Coloring Reachable in ≤ 5 Swaps)", ZONE_G, "#059669", "#065f46", 13.2))
    return "".join(s)


def build_panel_4():
    """Panel 4: 4. 7-Line Induction (good_soundT) & Q.E.D."""
    s = ['  <!-- PANEL 4: 7-Line Induction & Q.E.D. -->\n']
    px, py, pw, ph = 675, 725, 605, 550
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+22}" y="{py+38}" fill="{TEXT_MAIN}" font-size="16.5" font-weight="800">4. 7-Line Induction (good_soundT) &amp; Q.E.D.</text>\n')
    s.append(math_pill(px + 382, py + 16, 204, 32, "DCheckSound.lean   (215 Modules)", ZONE_1, "#2563eb", "#1e40af", 11.5))

    # Top half: Visual step-down staircase from c in S_k -> c' in S_{k-1} -> ... -> c* in S_0
    steps = [
        (px + 42,  py + 88,  135, 52, "c ∈ S_k", "k Swaps Left", ZONE_0, "#d97706", "#92400e"),
        (px + 188, py + 132, 135, 52, "c′ ∈ S_k₋₁", "k − 1 Swaps", ZONE_1, "#2563eb", "#1e40af"),
        (px + 334, py + 176, 115, 52, "⋯ → S₁", "1 Swap Left", ZONE_P, "#7c3aed", "#5b21b6"),
        (px + 458, py + 220, 122, 54, "c* ∈ S₀", "0 Swaps: Fill!", ZONE_G, "#059669", "#065f46"),
    ]

    # Draw step connectors first
    for i in range(len(steps) - 1):
        x1, y1, w1, h1 = steps[i][:4]
        x2, y2, w2, h2 = steps[i+1][:4]
        s.append(f'  <path d="M {x1+w1:.1f} {y1+h1/2:.1f} L {x2+20:.1f} {y1+h1/2:.1f} L {x2+20:.1f} {y2-4:.1f}" fill="none" stroke="#059669" stroke-width="3.2" marker-end="url(#arrowGreen)"/>\n')
        s.append(f'  <text x="{x2+24:.1f}" y="{y1+h1/2-6:.1f}" text-anchor="middle" fill="#065f46" font-size="11.5" font-weight="800">w lab</text>\n')

    for x, y, w, h, title, sub, bg, st, tc in steps:
        s.append(f'  <rect x="{x}" y="{y}" width="{w}" height="{h}" rx="10" fill="{bg}" stroke="{st}" stroke-width="2.2" filter="url(#cardShadow)"/>\n')
        s.append(f'  <text x="{x+w/2}" y="{y+22}" text-anchor="middle" fill="{tc}" font-size="14.5" font-weight="900">{title}</text>\n')
        s.append(f'  <text x="{x+w/2}" y="{y+41}" text-anchor="middle" fill="{tc}" font-size="11.5" font-weight="800">{sub}</text>\n')

    # Clean dark code pill showing the 2-branch induction
    cy_code = py + 292
    s.append(f'  <rect x="{px+28}" y="{cy_code}" width="{pw-56}" height="106" rx="12" fill="#0f172a" stroke="#334155" stroke-width="2" filter="url(#cardShadow)"/>\n')
    s.append(f'  <text x="{px+48}" y="{cy_code+28}" fill="#93c5fd" font-family="{MONO}" font-size="13.5" font-weight="800">theorem good_soundT  (hg : GoodT mt cf k)  (hP : P k) :</text>\n')
    s.append(f'  <text x="{px+64}" y="{cy_code+56}" fill="#86efac" font-family="{MONO}" font-size="14" font-weight="800">| base k h       =&gt;  ⟨k, hP, h⟩</text>\n')
    s.append(f'  <text x="{px+64}" y="{cy_code+84}" fill="#fcd34d" font-family="{MONO}" font-size="14" font-weight="800">| step k .. ih   =&gt;  ih (w lab) (hclosed ..)</text>\n')

    # Green Q.E.D. banner
    s.append(math_pill(px + 28, py + 414, pw - 56, 52, "sphericalMap_four_color : M.graph.Colorable 4   ✓", ZONE_G, "#059669", "#065f46", 17))

    # Bottom math formula badge
    s.append(math_pill(px + 24, py + 482, pw - 48, 46, "GoodT mt cf k  ∧  P k   ⇒   ∃ k′ ∈ S₀,  P k′  ∧  extendsQ cf k′ = true   ∎", "#f8fafc", "#cbd5e1", TEXT_MAIN, 14))
    return "".join(s)


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    svg = (
        svg_header()
        + build_header_and_legend()
        + build_panel_1()
        + build_panel_2()
        + build_panel_3()
        + build_panel_4()
        + "</svg>\n"
    )
    SVG_PATH.write_text(svg, encoding="utf-8")
    print("Wrote", SVG_PATH)


if __name__ == "__main__":
    main()
```
