# Explaining the Pure-Kernel Lean 4 Proof of the Four-Colour (and Five-Colour) Theorem

This document records the conceptual, architectural, and line-by-line Q&A explanations of our zero-reflection (`0` `native_decide`, `0` `sorry`, `0` custom axioms) Lean 4 formalization of the Four-Colour Theorem (and Five-Colour Theorem) over `Mathlib.Combinatorics.SimpleGraph`.

---

## 1. The Big Picture: Separating the Physical Coloring Process from the Static Lean Proof

One of the easiest things to confuse in the Four-Colour Theorem is **what happens physically when you 4-color a single map** versus **what the ordered modules of the Lean proof are checking at compile time**—especially because the word *"Kempe"* appears in both!

### Part A: The Physical Process of Coloring a Concrete Map (2 Passes: "Shrink Down, Paint Back Up")

Suppose someone hands you a planar map $M$ with $1,000$ vertices. How does our proof actually 4-color $M$?
*(This two-pass physical process is explicitly formalized as a 3-rule terminating graph rewrite system in [`FourColor/K3RewriteSystem.lean`](FourColor/K3RewriteSystem.lean).)*

#### Pass 1 — Shrink the Map Down to a Triangle (Graph Surgery, No Colors Yet)
While your map has more than 4 active vertices:
1. **Triangulate faces ([`SphericalCompletion.lean`](SimpleGraph/PlaneMap/SphericalCompletion.lean)):** Draw missing chords across any face with $\ge 4$ sides so that every face is a triangle ($K_3$). (Adding edges only makes coloring harder, so any 4-coloring of the triangulation restricts back to the original graph.)
2. **Look for an easy topological split ([`ClaimGlue.lean`](FourColor/ClaimGlue.lean)):**
   - **Rule 1 (`degLeFourWheel`):** Does any vertex $x$ have $\le 4$ neighbors? If so, isolate/remove $x$ to get a smaller map.
   - **Rule 2 (`shortSepCycle`):** Is there a separating cycle of length 3, 4, or 5 with vertices both strictly inside and strictly outside? If so, slice the sphere along that cycle into two smaller spherical maps.
3. **If no easy split exists (`Internally6`), find and splice one of the 633 configurations ([`GenericRotOccGlue.lean`](FourColor/GenericRotOccGlue.lean)):**
   - **Rule 3 (`tightK3Patch`):** Compute the Euler curvature charge $10(6 - d)$ at every vertex and fire the **35 local discharging rules** ([`DischargingData633.lean`](FourColor/Discharging/DischargingData633.lean)).
   - Pick any vertex $v$ whose final charge is still $> 0$ (at least one such vertex is guaranteed to exist because total charge is $+120$).
   - Inside the 2-ball neighborhood around $v$, you are **guaranteed** to find an embedded copy of at least one of the **633 RSST reducible configurations** surrounded by an $r$-vertex boundary ring ($6 \le r \le 14$).
   - Cut out (or contract a few interior edges of) that configuration to produce a **strictly smaller spherical map** $M'$.
4. Repeat Pass 1 until the remaining map has $\le 4$ active vertices (such as a single triangle $K_3$ or tetrahedron $K_4$).

#### Pass 2 — Paint the Vertices on the Way Back Up (Physical Kempe Swaps!)
1. **Base case ($\le 4$ vertices):** Assign the $\le 4$ vertices distinct colors from $\{0, 1, 2, 3\}$.
2. **Replay the surgery steps in reverse, putting each removed piece back in:**
   - **Putting back a degree-$\le 4$ vertex $x$ ([`FourColorExtension.lean`](SimpleGraph/PlaneMap/FourColorExtension.lean)):** Either one of the 4 colors is unused among $x$'s neighbors (paint $x$ that unused color), or $x$ has 4 neighbors carrying all 4 distinct colors $(c_0, c_1, c_2, c_3)$ in cyclic order. In the latter case, perform **one physical Kempe swap** ([`SimpleGraph/Coloring/Kempe.lean`](SimpleGraph/Coloring/Kempe.lean)) on the $(c_0, c_2)$ or $(c_1, c_3)$ bichromatic component in the graph to free a color for $x$.
   - **Putting back a short separating cycle ([`ClaimGlue.lean`](FourColor/ClaimGlue.lean)):** Permute the 4 color labels `{0, 1, 2, 3}` on one side of the 3-, 4-, or 5-cycle so the two halves agree on the separating cycle, then glue them together.
   - **Putting back one of the 633 configurations ([`CReducible.lean`](FourColor/Reducibility/CReducible.lean)):** The smaller outer graph $M'$ is now 4-colored, giving a 4-coloring $c$ on the $r$-vertex boundary ring $R$ around the hole:
     - If $c$ directly extends to the interior triangles of the configuration (**0 swaps needed**), paint the interior vertices immediately.
     - Otherwise, perform a finite sequence of **physical Kempe swaps** on bichromatic components in the **exterior graph** $G_{\text{ext}}$ until the ring coloring $c$ transforms into one that *does* extend to the interior, and then paint the interior!

---

### Part B: Why the Static Steps of the Lean Proof Look Different

In [`UnconditionalFourColor.lean`](FourColor/UnconditionalFourColor.lean), Lean is not coloring *one* graph at runtime—it is proving once and for all at compile time that **Pass 1 can never fail to find one of the 633 configurations** and **Pass 2 can never get stuck when performing exterior Kempe swaps**, across *all infinitely many* planar graphs.

That is why the 215-module codebase (`95,085` LOC) is organized into four static compile-time verification blocks:

| Static Proof Block | Core Modules | What It Proves at Compile Time |
|---|---|---|
| **1. Planar & Homological Foundation** | [`SimpleGraph/PlaneMap/`](SimpleGraph/PlaneMap/) (`31` modules, `8,900` LOC) | Proves Euler's formula $\sum (6 - \deg v) = 12$ ([`EulerSharp.lean`](SimpleGraph/PlaneMap/EulerSharp.lean)) and proves via $\mathbb{F}_2$ facial potentials ([`RingJordan.lean`](SimpleGraph/PlaneMap/RingJordan.lean), [`RingChains.lean`](SimpleGraph/PlaneMap/RingChains.lean)) that no matter how large or complex the unknown exterior of an $r$-ring is, its bichromatic Kempe components **must pair ring vertices in a non-crossing Catalan chord matching**. |
| **2. Discharging & 2-Ball Unavoidability** | [`FourColor/Discharging/`](FourColor/Discharging/) & [`FourColor/Immersion/`](FourColor/Immersion/) | Proves that after firing the 35 local discharging schemas, no vertex of degree $d \ge 15$ can ever have positive charge ([`KarpPure66.lean`](FourColor/Discharging/KarpPure66.lean)), and across all $5 \le d \le 14$ (`57` `Damped*` shards, `439,558` leaves), **every 2-ball neighborhood with positive remaining charge contains a rigid copy of one of the 633 configurations** ([`DischargingSoundness.lean`](FourColor/Discharging/DischargingSoundness.lean)). |
| **3. Single-Triangle (`seedK3`) Tangle Synthesis** | [`SingleRuleK3.lean`](FourColor/Tangles/SingleRuleK3.lean), [`K3SynthPure79.lean`](FourColor/Tangles/K3SynthPure79.lean), [`K3SynthDict79.lean`](FourColor/Tangles/K3SynthDict79.lean) | Synthesizes all 79 prime 4-strand tangles (`17,620` canonical entries) and the initial "0-swap" valid ring-coloring bitmask $S_0$ of all 633 configuration interiors deductively from **a single triangle $K_3$ (`seedK3`)** without running a graph-coloring search solver on 633 separate graphs. |
| **4. Bit-Parallel Catalan Kempe Closure** | [`PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean), [`PureTangleSoundness.lean`](FourColor/Tangles/PureTangleSoundness.lean), `PureCerts00..63.lean` | Starting from $S_0$, plays an adversarial game against **all possible Catalan non-crossing exterior matchings** ($S_0 \subset S_1 \subset S_2 \subset \dots \subset S_k$) using bit-parallel GMP `Nat` Pascal/Butterfly sweeps (`by decide +kernel`, `0` `native_decide`) to certify that Pass 2's physical Kempe swaps can never get trapped on any of the 633 configurations. |

---

## 2. Why We Built Both Constructive `PlaneMap` and Homological `SphericalMap`

A natural question is: *Why does `SimpleGraph/PlaneMap/` define both `PlaneMap` and `SphericalMap`, and why does the Five-Colour Theorem only use 8 of those 31 files while the Four-Colour Theorem uses all 31?*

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

## 3. Comparison with *"Proofs from THE BOOK"* (`ProofsInTheBook.Chapter35`) and Our Companion Showcase Modules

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

## 4. What Is Classical vs. What Is Novel in Our Kempe Chain and Tangle Mechanisms

| Layer / Mechanism | Where It Lives | Classical vs. Novel |
|---|---|---|
| **1. Abstract Bichromatic Kempe Swap** | [`SimpleGraph/Coloring/Kempe.lean`](SimpleGraph/Coloring/Kempe.lean) | **Classical math (Kempe 1879 / Heawood 1890), new to Mathlib4:** Defines bichromatic subgraphs, connected Kempe components (`kempeChain`), and proves that swapping colors $a \leftrightarrow b$ on a component preserves proper vertex coloring (`kempeSwap_chain_proper`), ported from our Kempe reconfiguration work into Mathlib4's `SimpleGraph` API. |
| **2. $\mathbb{F}_2$ Homological Jordan–Kempe Separation** | [`SphericalFiveColor.lean`](SimpleGraph/PlaneMap/SphericalFiveColor.lean), [`RingJordan.lean`](SimpleGraph/PlaneMap/RingJordan.lean), [`RingChains.lean`](SimpleGraph/PlaneMap/RingChains.lean) | **Novel formal mechanism:** Instead of continuous Jordan curves in $\mathbb{R}^2$ or Gonthier's cubic permutation hypermaps, closing a $(c_1, c_3)$-Kempe walk $P$ through two spokes of $x$ (or across an $r$-ring) gives an even $\mathbb{F}_2$ edge 1-chain $\varphi_C$. By `R.Fills` ($H_1(\Sigma; \mathbb{F}_2) = 0$), $\varphi_C = \partial_2 c$ for a **0/1 face potential** $c : \text{Face} \to \mathbb{Z}_2$ ("inside/outside" on face corners). Any competing $(c_2, c_4)$-walk $Q$ starts at $c = 1$ and ends at $c = 0$, forcing $Q$ to cross an edge of $P$ and share a vertex (`alternating_walks_intersect`), and forcing exterior ring Kempe chains to form **Catalan non-crossing matchings**. |
| **3. Single-Triangle (`seedK3`) Tangle Synthesis** | [`SingleRuleK3.lean`](FourColor/Tangles/SingleRuleK3.lean), [`K3SynthPure79.lean`](FourColor/Tangles/K3SynthPure79.lean), [`K3SynthDict79.lean`](FourColor/Tangles/K3SynthDict79.lean) | **Novel mathematical & architectural insight:** In RSST (1997) and Gonthier (2005), the initial valid ring colorings $S_0$ for each of the 633 configurations are computed by bespoke backtracking search over 633 separate interior graphs. Here, every interior is generated deductively from **a single triangle $K_3$ (`seedK3`)** via Klein four-group ($\mathbb{Z}_2 \times \mathbb{Z}_2$) relational gluing and 1-vertex existential elimination across 79 prime 4-strand tangles (`17,620` canonical entries). |
| **4. Bit-Parallel GMP `Nat` Pascal/Butterfly Kempe Sweeps** | [`PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean), [`PureTangleSoundness.lean`](FourColor/Tangles/PureTangleSoundness.lean), [`TriTrieBench.lean`](referee_kit/TriTrieBench.lean) | **Novel theorem-proving algorithm:** The outer mathematical criterion (iterated Catalan Kempe closure) is due to Birkhoff/RSST/Gonthier. However, Gonthier's pointer-based ternary tries (`TriTrie`) rely on Coq's in-kernel bytecode VM (`vm_compute`). Our benchmark ([`TriTrieBench.lean`](referee_kit/TriTrieBench.lean)) proved that in Lean 4's non-VM C++ kernel, `TriTrie` scales at $4.46\times$ per ring vertex ($>1,000$ CPU-hours at $r = 14$). `PureTangleKempe.lean` packs the entire canonical ring set ($|\mathcal{C}_{14}| = 199,291$) into a single GMP `Nat` bitvector and executes Catalan Kempe closure via bit-parallel Pascal/Butterfly chromogram transpositions (`by decide +kernel`, `0` `native_decide`) in minutes. |

---

## 5. Deep Dive 1: How We Prove a Finite Sequence of Exterior Kempe Swaps Always Allows Putting the Configuration Back In

Suppose we found configuration $K$ inside an $r$-vertex boundary ring $R$ ($6 \le r \le 14$), removed or contracted its interior, and 4-colored the smaller outer graph $G_{\text{ext}}$. That gives a 4-coloring $c$ on the ring $R$. How does Lean prove at compile time that $c$ can always be transformed by a finite sequence of physical exterior Kempe swaps into a ring coloring that extends to $K$'s interior?

1. **The "0-Swap" Target Set $S_0$:**
   From `seedK3` tangle synthesis ([`SingleRuleK3.lean`](FourColor/Tangles/SingleRuleK3.lean)), Lean computes the exact subset $S_0 \subseteq \mathcal{C}_r$ of canonical ring colorings that **immediately extend** to the interior of $K$ with **0 swaps**.
2. **The Topological Constraint on the Unknown Exterior Graph $G_{\text{ext}}$:**
   At compile time, we do not know what $G_{\text{ext}}$ looks like. However, for any of the 3 color pairings—$\{0,1\}/\{2,3\}$, $\{0,2\}/\{1,3\}$, or $\{0,3\}/\{1,2\}$—our $\mathbb{F}_2$ Jordan theorem on rings ([`RingJordan.lean`](SimpleGraph/PlaneMap/RingJordan.lean) and [`RingChains.lean`](SimpleGraph/PlaneMap/RingChains.lean)) proves that the bichromatic Kempe components of $G_{\text{ext}}$ on the ring $R$ cannot cross each other, and therefore **must realize one of the $C_{r-1}$ planar non-crossing Catalan chord matchings** ($C_5 = 42$ at $r = 6$, up to $C_{13} = 742,900$ / $C_7 = 429$ per color class at $r = 14$).
3. **Iterating the Backward Worst-Case Safe Sets ($S_0 \subset S_1 \subset S_2 \subset \dots \subset S_k$):**
   In [`PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean) (`runKempeLoop`), Lean constructs a growing chain of safe sets:
   - **1-Swap Safe Set ($S_1$):** A ring coloring $c$ is placed in $S_1$ if there exists one of the 3 color pairings such that **for EVERY possible Catalan non-crossing matching $M$ compatible with $c$**, flipping some subset of Kempe components in $M$ lands inside $S_0$.
     *(Consequence: If $c \in S_1$, then no matter which Catalan matching the actual exterior graph $G_{\text{ext}}$ happens to realize, **1 physical Kempe move** in that color pairing is guaranteed to land in $S_0$!)*
   - **2-Swap Safe Set ($S_2$):** All ring colorings $c$ that are guaranteed (across *every* Catalan matching in some color pairing) to land in $S_1$ in 1 Kempe move—and therefore reach $S_0$ in **at most 2 physical Kempe moves**.
   - **$k$-Swap Safe Set ($S_k$):** By iterating $S_0 \subset S_1 \subset S_2 \subset \dots \subset S_k$ (`PureCerts00..63.lean`, proved sound in [`PureTangleSoundness.lean`](FourColor/Tangles/PureTangleSoundness.lean) and connected to graph recoloring in [`FastTangleBridge.lean`](FourColor/Tangles/FastTangleBridge.lean) and [`CReducible.lean`](FourColor/Reducibility/CReducible.lean)):
     - For all **249 D-reducible configurations**, $S_k$ expands until $S_k = \mathcal{C}_r$ (every valid ring coloring is in $S_k$). Thus any ring coloring $c$ sits at some finite depth $x \le k$ and reaches $S_0$ in at most $x$ exterior Kempe moves.
     - For all **384 C-reducible configurations (`333 CF + 51 CM`)**, coloring the smaller *contracted* graph produces a ring coloring inside the contractive image $G_{\text{contract}}$, and `runKempeLoop` certifies that $G_{\text{contract}} \subseteq S_k$, so again at most $x \le k$ exterior Kempe moves walk $c$ into $S_0$ and allow the uncontracted interior to be restored.

---

## 6. Deep Dive 2: Why the $d \ge 15$ Discharging Cutoff (`KarpPure66.lean`) and $5 \le d \le 14$ Unavoidability Are 100% Rock Solid

How can a finite check on $5^5 = 3,125$ patterns in [`KarpPure66.lean`](FourColor/Discharging/KarpPure66.lean) rigorously eliminate **infinitely many** high vertex degrees ($d = 15, 16, 17, \dots, \infty$), and how does that connect to the $5 \le d \le 14$ search trees?

Here is the complete 5-link formal proof chain verified by Lean's pure kernel:

### Link 1: Skew-Symmetric Kirchhoff Conservation Forces a Vertex with $c_{\text{final}}(v) > 0$
- In [`SphericalKirchhoffKarp.lean`](FourColor/Discharging/SphericalKirchhoffKarp.lean#L59-L75) (`spherical_kirchhoff_exists_pos_discharged_vertex`), every vertex $v$ starts with Euler curvature charge $c_0(v) = 10(6 - \deg v)$. By Euler's formula ([`EulerSharp.lean`](SimpleGraph/PlaneMap/EulerSharp.lean)), $\sum_v c_0(v) = +120$.
- Because the transfer on opposite darts sums to zero ($\varphi(d^{\text{sym}}) + \varphi(d) = 0$), total net transfer vanishes ($\sum_v \text{dartNet}(v) = 0$).
- Therefore, $\sum_v c_{\text{final}}(v) = +120 > 0$, which forces **at least one vertex $v_0$** in the triangulation to satisfy:
  $$0 \;<\; 10(6 - \deg v_0) + \text{dartNet } T'\;(\varphi_{66}\;T')\;v_0.$$

### Link 2: Why a Vertex of Degree $d \ge 9$ Never Sends Charge Out, and Each Spoke Only Sees a Finite Window
- Every rule in our 66-rule table (`rules66` in [`DischargingData633.lean`](FourColor/Discharging/DischargingData633.lean), generated from 35 mirror-paired schemas) only sends positive charge *from* a sender of degree $\le 8$.
- In [`DischargingSoundness.lean`](FourColor/Discharging/DischargingSoundness.lean#L313-L319), Lean proves `outTransfer_eq_zero_of_deg_gt_8`: if $v$ has degree $d \ge 9$, $v$ sends $0$ charge out along its outgoing darts, so its net transfer is purely the sum of what flows **in** along its $d$ incoming spoke darts `dartW T' D0 i` ($i = 0, \dots, d - 1$):
  $$\text{dartNet } T'\;(\varphi_{66}\;T')\;v \;=\; \sum_{i=0}^{d-1} \text{outTransfer } T'\;(\text{dartW } T'\;D_0\;i).$$
- Now look at **one single spoke $i$** entering $v$: whether $v$ has degree $15$ or degree $1,000,000$, the rules in `rules66` that can fire along spoke $i$ only inspect:
  1. The **5 consecutive 1-ring neighbor degrees** $(l_0, l_1, l_2, l_3, l_4)$ around spoke $i$, and
  2. The **outer 2-ball vertices** (`vc`) attached to that spoke wedge.
- Moreover, every rule condition in `rules66` clamps degrees into the 5 buckets $\{5, 6, 7, 8, \ge 9\}$.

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

### Link 5: Closing $5 \le d \le 14$ via 1-Root Mutex-Clique Branch-and-Bound + 2-Ball Immersion Rigidity
- With $5 \le d \le 14$ established, [`exists_satisfied_embPure_of_internally6`](FourColor/Discharging/DischargingSoundness.lean#L1079-L1158) splits $d$ into the 10 finite cases $d \in \{5, 6, \dots, 14\}$.
- For each degree $d \in \{5, \dots, 14\}$, we start from **a single unconstrained root** (`[5..9]^{5d}`) representing *all possible* 2-ball degree neighborhoods around a degree-$d$ vertex and branch across the 57 `Damped*` shards (`439,558` leaves, proved sound in [`DampedB2Soundness.lean`](FourColor/Discharging/DampedB2Soundness.lean)):
  - Every branch where the pairwise mutex-clique upper bound on incoming rules minus forced outgoing rules is $\le 0$ is impossible (since $c_{\text{final}}(v) > 0$).
  - Every branch where the upper bound remains $> 0$ terminates at an explicit embedding witness (`4,941` embeddings in `DampedEmb*`) certified by `verifyEmbPure = true` to match one of the **633 reducible configurations**.
- Finally, [`Window2BallRigidity.lean`](FourColor/Immersion/Window2BallRigidity.lean) and [`EmbWitnessToRotOcc.lean`](FourColor/Immersion/EmbWitnessToRotOcc.lean) prove (`hasRotOcc_of_verifyEmbPure`) that in any internally 6-connected triangulation, the local 2-ball walk coordinates of that embedding witness cannot pinch or collide in the global sphere—producing a genuine embedded copy of one of the 633 configurations in the global map.
