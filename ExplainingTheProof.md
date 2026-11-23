# Explaining the Pure-Kernel Lean 4 Proof of the Four-Colour (and Five-Colour) Theorem

This document records the conceptual, architectural, and line-by-line Q&A explanations (including all side-question deep dives) of our zero-reflection (`0` `native_decide`, `0` `sorry`, `0` custom axioms) Lean 4 formalization of the Four-Colour Theorem (and Five-Colour Theorem) over `Mathlib.Combinatorics.SimpleGraph`.

---

## 1. The Big Picture: Separating the Physical Coloring Process from the Static Lean Proof

One of the easiest things to confuse in the Four-Colour Theorem is **what happens physically when you 4-color a single map** versus **what the ordered modules of the Lean proof are checking at compile time**—especially because the word *"Kempe"* appears in both!

### Part A: The Physical Process of Coloring a Concrete Map (2 Passes: "Shrink Down, Paint Back Up")

<p align="center">
  <img src="docs/navigator/how_we_color_any_graph.svg" alt="How Do We 4-Colour Any Planar Graph? (The Physical 2-Pass Algorithm)" width="840" />
</p>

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

## 10. Appendix: Python Generator Scripts for the Part A and Part B 4-Panel SVGs

### A. Generator for [`docs/navigator/how_we_color_any_graph.svg`](docs/navigator/how_we_color_any_graph.svg)

```python
from pathlib import Path

OUT_DIR = Path("/Users/fulkanjou/GraphColour/docs/navigator")
SVG_PATH = OUT_DIR / "how_we_color_any_graph.svg"

# Palette matching f2_jordan_kempe_separation.svg
C0 = "#1d4ed8"       # Color 0: Blue
C1 = "#dc2626"       # Color 1: Red
C2 = "#d97706"       # Color 2: Amber
C3 = "#059669"       # Color 3: Green
DARK = "#1e293b"     # Uncolored vertex / cut hole
PURPLE = "#7c3aed"   # Separating cycle / ring highlight

ZONE_0 = "#fef3c7"
ZONE_0_STROKE = "#d97706"
ZONE_1 = "#dbeafe"
ZONE_1_STROKE = "#2563eb"
ZONE_G = "#dcfce7"
ZONE_G_STROKE = "#059669"
ZONE_P = "#f3e8ff"
ZONE_P_STROKE = "#7c3aed"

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
    <marker id="arrowDark" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#334155"/>
    </marker>
  </defs>
  <rect width="{w}" height="{h}" fill="{BG}"/>
'''


def draw_node(x, y, col, label, r=16, sublabel=None, sub_dy=30, sub_pill=False, font_size=13.5):
    s = [
        f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="2.8" filter="url(#cardShadow)"/>',
        f'  <text x="{x:.1f}" y="{y+4.8:.1f}" text-anchor="middle" fill="#ffffff" font-size="{font_size}" font-weight="800">{label}</text>',
    ]
    if sublabel:
        if sub_pill:
            pw = max(52, len(sublabel) * 7.4)
            s.append(
                f'  <rect x="{x-pw/2:.1f}" y="{y+sub_dy-14:.1f}" width="{pw:.1f}" height="19" rx="5" fill="#ffffff" fill-opacity="0.94" stroke="#cbd5e1" stroke-width="1"/>'
            )
        s.append(
            f'  <text x="{x:.1f}" y="{y+sub_dy:.1f}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="12" font-weight="700">{sublabel}</text>'
        )
    return "\n".join(s) + "\n"


def draw_chain_edge(x1, y1, x2, y2, c_a, c_b, sw=6.5):
    return (
        f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{c_a}" stroke-width="{sw}" stroke-linecap="round"/>\n'
        f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{c_b}" stroke-width="{sw}" stroke-dasharray="9,9" stroke-linecap="round"/>\n'
    )


def build_header_and_legend():
    s = ['  <!-- HEADER & LEGEND -->\n']
    s.append(f'  <text x="660" y="42" text-anchor="middle" fill="{TEXT_MAIN}" font-size="24.5" font-weight="800">How Do We 4-Colour Any Planar Graph? (The Physical 2-Pass Algorithm)</text>\n')
    s.append(f'  <text x="660" y="68" text-anchor="middle" fill="{TEXT_MUTED}" font-size="14.5">Pass 1 shrinks any map down to a ≤ 4-vertex triangle/tetrahedron via 3 surgery rules; Pass 2 replays the steps in reverse to paint every vertex</text>\n')

    s.append(f'  <rect x="40" y="84" width="1240" height="52" rx="12" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.5" filter="url(#cardShadow)"/>\n')

    # Item 1: Uncolored surgery vertices
    s.append(draw_node(74, 110, DARK, "v", r=13))
    s.append(f'  <text x="96" y="115" fill="{TEXT_MAIN}" font-size="13.5" font-weight="700">Pass 1: Uncolored Vertex (Shrink Down)</text>\n')

    # Item 2: The 4 Colors
    for idx, (col, lbl) in enumerate([(C0, "0"), (C1, "1"), (C2, "2"), (C3, "3")]):
        s.append(draw_node(395 + idx * 32, 110, col, lbl, r=12.5))
    s.append(f'  <text x="530" y="115" fill="{TEXT_MAIN}" font-size="13.5" font-weight="700">Pass 2: The 4 Colors (Paint Back Up)</text>\n')

    # Item 3: Surgery Cut / Ring
    s.append(f'  <rect x="795" y="96" width="90" height="28" rx="7" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="1.8" stroke-dasharray="5,3"/>\n')
    s.append(f'  <text x="840" y="115" text-anchor="middle" fill="#5b21b6" font-size="12.5" font-weight="800">Cut / Ring R</text>\n')

    # Item 4: Kempe Swap
    s.append(draw_chain_edge(925, 110, 980, 110, C0, C2, sw=5.5))
    s.append(draw_node(925, 110, C0, "0", r=12))
    s.append(draw_node(980, 110, C2, "2", r=12))
    s.append(f'  <text x="1002" y="115" fill="{TEXT_MAIN}" font-size="13.5" font-weight="700">Physical Kempe Swap (0 ↔ 2)</text>\n')

    return "".join(s)


def build_panel_1():
    """Panel 1 (Top-Left): Pass 1A — Triangulate & Apply Easy Splits (Rule 1 & Rule 2)."""
    s = ['  <!-- PANEL 1: Pass 1A Easy Splits -->\n']
    px, py, pw, ph = 40, 155, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')

    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">1. Pass 1A (Shrink): Triangulate &amp; Apply Easy Splits</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13.2">Before touching the 633 table, pluck degree ≤ 4 vertices and slice separating 3/4/5-cycles.</text>\n')

    # Subcard Left: Rule 1 (degLeFourWheel)
    lx, ly, lw, lh = px + 22, py + 76, 270, 340
    s.append(f'  <rect x="{lx}" y="{ly}" width="{lw}" height="{lh}" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <rect x="{lx+14}" y="{ly+12}" width="242" height="26" rx="6" fill="{ZONE_1}" stroke="{ZONE_1_STROKE}" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{lx+135}" y="{ly+29}" text-anchor="middle" fill="#1e40af" font-size="12.5" font-weight="800">Rule 1: Degree ≤ 4 Wheel Pluck</text>\n')

    # Wheel of 4 around center x
    wx, wy = lx + 135, ly + 150
    top = (wx, wy - 76)
    right = (wx + 76, wy)
    bot = (wx, wy + 76)
    left = (wx - 76, wy)

    # Outer rim triangles
    s.append(f'  <polygon points="{top[0]},{top[1]} {right[0]},{right[1]} {bot[0]},{bot[1]} {left[0]},{left[1]}" fill="#eff6ff" stroke="#64748b" stroke-width="2.2"/>\n')
    # Spokes to x (dashed red to show plucking x)
    for pt in [top, right, bot, left]:
        s.append(f'  <line x1="{wx}" y1="{wy}" x2="{pt[0]}" y2="{pt[1]}" stroke="#dc2626" stroke-width="2.5" stroke-dasharray="6,4"/>\n')
    # Replacement diagonal chord after plucking x
    s.append(f'  <line x1="{top[0]}" y1="{top[1]}" x2="{bot[0]}" y2="{bot[1]}" stroke="#2563eb" stroke-width="2.8" stroke-dasharray="4,4"/>\n')

    for pt, lbl in [(top, "u₀"), (right, "u₁"), (bot, "u₂"), (left, "u₃")]:
        s.append(draw_node(pt[0], pt[1], DARK, lbl, r=15, font_size=12.5))

    s.append(f'  <circle cx="{wx}" cy="{wy}" r="23" fill="none" stroke="#dc2626" stroke-width="2.5" stroke-dasharray="4,3"/>\n')
    s.append(draw_node(wx, wy, "#dc2626", "x", r=17))

    # Arrow down to smaller map text
    s.append(f'  <rect x="{lx+18}" y="{ly+255}" width="234" height="68" rx="8" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{lx+135}" y="{ly+277}" text-anchor="middle" fill="#dc2626" font-size="12.5" font-weight="800">Pluck x (deg(x) ≤ 4)</text>\n')
    s.append(f'  <text x="{lx+135}" y="{ly+296}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.5">Active vertices drop: |V′| = |V| − 1.</text>\n')
    s.append(f'  <text x="{lx+135}" y="{ly+312}" text-anchor="middle" fill="#1e40af" font-size="11.5" font-weight="700">Triangulate remaining 4-face.</text>\n')

    # Subcard Right: Rule 2 (shortSepCycle)
    rx, ry, rw, rh = px + 312, py + 76, 270, 340
    s.append(f'  <rect x="{rx}" y="{ry}" width="{rw}" height="{rh}" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <rect x="{rx+14}" y="{ry+12}" width="242" height="26" rx="6" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{rx+135}" y="{ry+29}" text-anchor="middle" fill="#5b21b6" font-size="12.5" font-weight="800">Rule 2: Separating 3/4/5-Cycle Split</text>\n')

    # Draw a map with a purple 4-cycle waist separating Inside and Outside, splitting into 2 smaller maps
    sx, sy = rx + 135, ry + 138
    s.append(f'  <ellipse cx="{sx}" cy="{sy}" rx="108" ry="74" fill="#fef3c7" fill-opacity="0.6" stroke="#d97706" stroke-width="2"/>\n')
    s.append(f'  <text x="{sx-74}" y="{sy+4}" text-anchor="middle" fill="#92400e" font-size="11.5" font-weight="800">Outside</text>\n')
    s.append(f'  <ellipse cx="{sx+18}" cy="{sy}" rx="54" ry="46" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="3" stroke-dasharray="6,4"/>\n')
    s.append(f'  <text x="{sx+18}" y="{sy+4}" text-anchor="middle" fill="#5b21b6" font-size="11.5" font-weight="800">Inside</text>\n')

    # Cycle vertices on the purple ring
    c_pts = [(sx + 18, sy - 46), (sx + 72, sy), (sx + 18, sy + 46), (sx - 36, sy)]
    for idx, pt in enumerate(c_pts):
        s.append(draw_node(pt[0], pt[1], PURPLE, f"c{idx+1}", r=13, font_size=11))

    # Split explanation box
    s.append(f'  <rect x="{rx+18}" y="{ry+235}" width="234" height="88" rx="8" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{rx+135}" y="{ry+257}" text-anchor="middle" fill="#5b21b6" font-size="12.5" font-weight="800">Slice Along Cycle C (len 3, 4, 5)</text>\n')
    s.append(f'  <text x="{rx+135}" y="{ry+276}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.5">Splits into M_in and M_out</text>\n')
    s.append(f'  <text x="{rx+135}" y="{ry+293}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.5">each with strictly fewer vertices!</text>\n')
    s.append(f'  <text x="{rx+135}" y="{ry+311}" text-anchor="middle" fill="#059669" font-size="11.5" font-weight="800">Result: Internally 6-Connected Map</text>\n')

    # Bottom takeaway pill
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11.5" font-weight="700">Takeaway: Easy splits remove deg ≤ 4 vertices &amp; separating 3/4/5-cycles until min-degree ≥ 5.</text>\n')

    return "".join(s)


def build_panel_2():
    """Panel 2 (Top-Right): Pass 1B — Fire 35 Discharging Rules, Spot a 633 Patch & Splice Down to K3."""
    s = ['  <!-- PANEL 2: Pass 1B Discharging & 633 Splice -->\n']
    px, py, pw, ph = 675, 155, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')

    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">2. Pass 1B (Shrink): Spot a 633 Patch &amp; Splice to Base K₃</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13.2">Fire the 35 local discharging rules; any vertex with Charge &gt; 0 holds one of the 633 patches.</text>\n')

    # Left Box: Discharging on 2-Ball around v
    lx, ly = px + 22, py + 76
    s.append(f'  <rect x="{lx}" y="{ly}" width="265" height="340" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <rect x="{lx+14}" y="{ly+12}" width="237" height="26" rx="6" fill="{ZONE_0}" stroke="{ZONE_0_STROKE}" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{lx+132}" y="{ly+29}" text-anchor="middle" fill="#92400e" font-size="12.5" font-weight="800">Step A: 35 Rules Leave Charge &gt; 0</text>\n')

    # Central hub v (deg 5 or 7) receiving/keeping positive charge
    vx, vy = lx + 132, ly + 150
    import math
    spokes = []
    for k in range(5):
        ang = -math.pi / 2 + k * 2 * math.pi / 5
        spokes.append((vx + 74 * math.cos(ang), vy + 74 * math.sin(ang)))

    # Draw triangles of the 5-wheel
    for k in range(5):
        p1 = spokes[k]
        p2 = spokes[(k + 1) % 5]
        s.append(f'  <polygon points="{vx:.1f},{vy:.1f} {p1[0]:.1f},{p1[1]:.1f} {p2[0]:.1f},{p2[1]:.1f}" fill="#fef3c7" stroke="#d97706" stroke-width="1.8"/>\n')

    # Outgoing / incoming charge arrows
    s.append(f'  <line x1="{spokes[0][0]:.1f}" y1="{spokes[0][1]+16:.1f}" x2="{vx:.1f}" y2="{vy-22:.1f}" stroke="#2563eb" stroke-width="3" marker-end="url(#arrowBlue)"/>\n')
    s.append(f'  <line x1="{spokes[1][0]-14:.1f}" y1="{spokes[1][1]+6:.1f}" x2="{vx+20:.1f}" y2="{vy-6:.1f}" stroke="#2563eb" stroke-width="3" marker-end="url(#arrowBlue)"/>\n')

    degs = ["d=5", "d=5", "d=6", "d=7", "d=6"]
    for pt, dl in zip(spokes, degs):
        s.append(draw_node(pt[0], pt[1], DARK, dl, r=16, font_size=11))

    s.append(draw_node(vx, vy, "#d97706", "+4", r=21, font_size=14))

    s.append(f'  <rect x="{lx+14}" y="{ly+252}" width="237" height="72" rx="8" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{lx+132}" y="{ly+273}" text-anchor="middle" fill="#92400e" font-size="12" font-weight="800">Initial Euler Charge: ∑ 10(6−d) = +120</text>\n')
    s.append(f'  <text x="{lx+132}" y="{ly+291}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.3">After 35 rules, some vertex v (5 ≤ d ≤ 14)</text>\n')
    s.append(f'  <text x="{lx+132}" y="{ly+308}" text-anchor="middle" fill="#dc2626" font-size="11.5" font-weight="800">must retain Final Charge &gt; 0!</text>\n')

    # Right Box: Rule 3 (tightK3Patch) -> Shrink to Base K3
    rx, ry = px + 302, py + 76
    s.append(f'  <rect x="{rx}" y="{ry}" width="281" height="340" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <rect x="{rx+14}" y="{ry+12}" width="253" height="26" rx="6" fill="{ZONE_G}" stroke="{ZONE_G_STROKE}" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{rx+140}" y="{ry+29}" text-anchor="middle" fill="#065f46" font-size="12.5" font-weight="800">Rule 3: Splice 633 Config → Base K₃</text>\n')

    # Top mini-diagram: 6-ring around Birkhoff diamond -> Arrow -> Base K3 triangle
    bx, by = rx + 85, ry + 135
    s.append(f'  <circle cx="{bx}" cy="{by}" r="56" fill="{ZONE_P}" stroke="{PURPLE}" stroke-width="2.8" stroke-dasharray="6,4"/>\n')
    # 4 interior diamond vertices inside the ring
    i_pts = [(bx, by - 22), (bx + 24, by), (bx, by + 22), (bx - 24, by)]
    s.append(f'  <polygon points="{i_pts[0][0]},{i_pts[0][1]} {i_pts[1][0]},{i_pts[1][1]} {i_pts[2][0]},{i_pts[2][1]} {i_pts[3][0]},{i_pts[3][1]}" fill="#fde68a" stroke="#d97706" stroke-width="2"/>\n')
    s.append(f'  <line x1="{i_pts[1][0]}" y1="{i_pts[1][1]}" x2="{i_pts[3][0]}" y2="{i_pts[3][1]}" stroke="#d97706" stroke-width="2"/>\n')
    for pt in i_pts:
        s.append(draw_node(pt[0], pt[1], "#d97706", "5", r=10, font_size=10))
    s.append(f'  <text x="{bx}" y="{by+74}" text-anchor="middle" fill="#5b21b6" font-size="11.5" font-weight="800">633 Patch in r-Ring</text>\n')

    # Arrow right to Base K3
    s.append(f'  <line x1="{bx+64}" y1="{by}" x2="{bx+104}" y2="{by}" stroke="#059669" stroke-width="3.5" marker-end="url(#arrowGreen)"/>\n')
    s.append(f'  <text x="{bx+84}" y="{by-10}" text-anchor="middle" fill="#065f46" font-size="10.5" font-weight="800">repeat</text>\n')

    # Base K3 triangle on right
    tx, ty = rx + 225, ry + 138
    k3_pts = [(tx, ty - 38), (tx + 36, ty + 26), (tx - 36, ty + 26)]
    s.append(f'  <polygon points="{k3_pts[0][0]},{k3_pts[0][1]} {k3_pts[1][0]},{k3_pts[1][1]} {k3_pts[2][0]},{k3_pts[2][1]}" fill="{ZONE_G}" stroke="#059669" stroke-width="3"/>\n')
    for pt in k3_pts:
        s.append(draw_node(pt[0], pt[1], DARK, "•", r=12))
    s.append(f'  <text x="{tx}" y="{by+74}" text-anchor="middle" fill="#065f46" font-size="11.5" font-weight="800">Base K₃ (≤ 4 verts)</text>\n')

    s.append(f'  <rect x="{rx+14}" y="{ry+252}" width="253" height="72" rx="8" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{rx+140}" y="{ry+273}" text-anchor="middle" fill="#065f46" font-size="12" font-weight="800">Splicing Shrinks |V| Strictly</text>\n')
    s.append(f'  <text x="{rx+140}" y="{ry+291}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.3">Remove/contract the 633 patch interior</text>\n')
    s.append(f'  <text x="{rx+140}" y="{ry+308}" text-anchor="middle" fill="#065f46" font-size="11.5" font-weight="800">until only ≤ 4 vertices remain!</text>\n')

    # Bottom takeaway pill
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="12.2" font-weight="700">Takeaway: Pass 1 always terminates at a tiny base graph (≤ 4 vertices) in finitely many steps.</text>\n')

    return "".join(s)


def build_panel_3():
    """Panel 3 (Bottom-Left): Pass 2A — Paint Base K3/K4 & Put Back Degree ≤ 4 Vertices via 1 Kempe Swap."""
    s = ['  <!-- PANEL 3: Pass 2A Base & Degree <= 4 Lift -->\n']
    px, py, pw, ph = 40, 680, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')

    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">3. Pass 2A (Paint Up): Base K₄ &amp; Degree-4 Kempe Swap</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13.2">Paint the ≤ 4-vertex base directly, then put removed degree ≤ 4 vertices back one by one.</text>\n')

    # Left Box: Base K4 colored with 0, 1, 2, 3
    lx, ly = px + 22, py + 76
    s.append(f'  <rect x="{lx}" y="{ly}" width="215" height="340" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <rect x="{lx+12}" y="{ly+12}" width="191" height="26" rx="6" fill="{ZONE_G}" stroke="{ZONE_G_STROKE}" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{lx+107}" y="{ly+29}" text-anchor="middle" fill="#065f46" font-size="12.2" font-weight="800">Step 1: Paint Base (≤ 4)</text>\n')

    kx, ky = lx + 107, ly + 152
    p0 = (kx, ky - 66)
    p1 = (kx + 64, ky + 44)
    p2 = (kx - 64, ky + 44)
    p3 = (kx, ky + 6)
    s.append(f'  <polygon points="{p0[0]},{p0[1]} {p1[0]},{p1[1]} {p2[0]},{p2[1]}" fill="#ecfdf5" stroke="#059669" stroke-width="2.5"/>\n')
    for pt in [p0, p1, p2]:
        s.append(f'  <line x1="{p3[0]}" y1="{p3[1]}" x2="{pt[0]}" y2="{pt[1]}" stroke="#059669" stroke-width="2.2"/>\n')
    s.append(draw_node(p0[0], p0[1], C0, "0", r=15))
    s.append(draw_node(p1[0], p1[1], C1, "1", r=15))
    s.append(draw_node(p2[0], p2[1], C2, "2", r=15))
    s.append(draw_node(p3[0], p3[1], C3, "3", r=15))

    s.append(f'  <rect x="{lx+12}" y="{ly+252}" width="191" height="72" rx="8" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{lx+107}" y="{ly+274}" text-anchor="middle" fill="#065f46" font-size="12" font-weight="800">Trivial Base Case</text>\n')
    s.append(f'  <text x="{lx+107}" y="{ly+292}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.2">≤ 4 active vertices get</text>\n')
    s.append(f'  <text x="{lx+107}" y="{ly+309}" text-anchor="middle" fill="#065f46" font-size="11.5" font-weight="700">4 distinct colors {0,1,2,3}.</text>\n')

    # Right Box: Putting back a degree-4 vertex x via 1 Kempe swap
    rx, ry = px + 252, py + 76
    s.append(f'  <rect x="{rx}" y="{ry}" width="331" height="340" rx="12" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <rect x="{rx+14}" y="{ry+12}" width="303" height="26" rx="6" fill="{ZONE_1}" stroke="{ZONE_1_STROKE}" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{rx+165}" y="{ry+29}" text-anchor="middle" fill="#1e40af" font-size="12.2" font-weight="800">Step 2: Put Back Deg-4 Vertex via Kempe Swap</text>\n')

    # Before swap (left wheel) -> After swap (right wheel)
    w1x, w1y = rx + 76, ry + 148
    w2x, w2y = rx + 256, ry + 148
    R_w = 45

    # Left wheel: neighbors have all 4 colors 0, 1, 2, 3; (1,3)-wall blocks (0,2)-chain
    s.append(f'  <path d="M {w1x-R_w},{w1y} Q {w1x-R_w-14},{w1y-58} {w1x+R_w},{w1y}" fill="none" stroke="{C1}" stroke-width="4.5"/>\n')
    s.append(f'  <path d="M {w1x-R_w},{w1y} Q {w1x-R_w-14},{w1y-58} {w1x+R_w},{w1y}" fill="none" stroke="{C3}" stroke-width="4.5" stroke-dasharray="6,6"/>\n')
    for dx, dy in [(0, -R_w), (R_w, 0), (0, R_w), (-R_w, 0)]:
        s.append(f'  <line x1="{w1x}" y1="{w1y}" x2="{w1x+dx}" y2="{w1y+dy}" stroke="#94a3b8" stroke-width="2" stroke-dasharray="4,3"/>\n')
    s.append(draw_node(w1x, w1y - R_w, C0, "0", r=13))
    s.append(draw_node(w1x + R_w, w1y, C1, "1", r=13))
    s.append(draw_node(w1x, w1y + R_w, C2, "2", r=13))
    s.append(draw_node(w1x - R_w, w1y, C3, "3", r=13))
    s.append(draw_node(w1x, w1y, DARK, "x?", r=14.5, font_size=11.5))
    s.append(f'  <text x="{w1x}" y="{w1y+74}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11" font-weight="700">All 4 colors used</text>\n')

    # Arrow from Before to After
    s.append(f'  <line x1="{w1x+64}" y1="{w1y}" x2="{w2x-64}" y2="{w2y}" stroke="#2563eb" stroke-width="2.8" marker-end="url(#arrowBlue)"/>\n')
    s.append(f'  <text x="{(w1x+w2x)/2}" y="{w1y-10}" text-anchor="middle" fill="#1e40af" font-size="10.5" font-weight="800">swap</text>\n')
    s.append(f'  <text x="{(w1x+w2x)/2}" y="{w1y+16}" text-anchor="middle" fill="#1e40af" font-size="10.5" font-weight="800">0 ↔ 2</text>\n')

    # Right wheel: top neighbor flipped 0 -> 2, freeing color 0 for center x!
    for dx, dy in [(0, -R_w), (R_w, 0), (0, R_w), (-R_w, 0)]:
        s.append(f'  <line x1="{w2x}" y1="{w2y}" x2="{w2x+dx}" y2="{w2y+dy}" stroke="#059669" stroke-width="2.5"/>\n')
    s.append(draw_node(w2x, w2y - R_w, C2, "2", r=13))
    s.append(draw_node(w2x + R_w, w2y, C1, "1", r=13))
    s.append(draw_node(w2x, w2y + R_w, C2, "2", r=13))
    s.append(draw_node(w2x - R_w, w2y, C3, "3", r=13))
    s.append(draw_node(w2x, w2y, C0, "0", r=15))
    s.append(f'  <text x="{w2x}" y="{w2y+74}" text-anchor="middle" fill="#059669" font-size="11" font-weight="800">Color 0 freed for x!</text>\n')

    s.append(f'  <rect x="{rx+14}" y="{ry+252}" width="303" height="72" rx="8" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.2"/>\n')
    s.append(f'  <text x="{rx+165}" y="{ry+273}" text-anchor="middle" fill="#1e40af" font-size="12" font-weight="800">Why 1 Swap Always Works (𝔽₂ Jordan)</text>\n')
    s.append(f'  <text x="{rx+165}" y="{ry+291}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.2">A (1,3)-arch blocks the (0,2)-chain from v₀ to v₂,</text>\n')
    s.append(f'  <text x="{rx+165}" y="{ry+308}" text-anchor="middle" fill="#1e40af" font-size="11.3" font-weight="700">so swapping (0↔2) at v₀ flips v₀ to 2 and frees 0!</text>\n')

    # Bottom takeaway pill
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11.5" font-weight="700">Takeaway: Easy splits lift back up immediately (at most 1 Kempe swap for deg ≤ 4).</text>\n')

    return "".join(s)


def build_panel_4():
    """Panel 4 (Bottom-Right): Pass 2B — Put Back the 633 Configuration via Exterior Kempe Swaps."""
    s = ['  <!-- PANEL 4: Pass 2B Putting Back 633 Configuration -->\n']
    px, py, pw, ph = 675, 680, 605, 500
    s.append(f'  <rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="16" fill="{CARD_BG}" stroke="{CARD_BORDER}" stroke-width="1.8" filter="url(#cardShadow)"/>\n')

    s.append(f'  <text x="{px+24}" y="{py+34}" fill="{TEXT_MAIN}" font-size="18" font-weight="800">4. Pass 2B (Paint Up): Put Back the 633 Configuration</text>\n')
    s.append(f'  <text x="{px+24}" y="{py+56}" fill="{TEXT_MUTED}" font-size="13.2">Flip 1..k Kempe chains in the exterior G_ext until the ring coloring lands in S₀, then paint the interior!</text>\n')

    # 3-Stage horizontal progression inside Panel 4:
    # Stage 1 (Left): Ring coloring c in S_k (blocked interior)
    # Stage 2 (Middle): Exterior Kempe Swaps (S_k -> ... -> S_0)
    # Stage 3 (Right): Interior 633 patch painted!

    y_mid = py + 195
    c1x, c2x, c3x = px + 108, px + 302, px + 496
    R_ring = 66

    # Stage 1: Ring colored, hole not yet extendable
    s.append(f'  <circle cx="{c1x}" cy="{y_mid}" r="{R_ring}" fill="#fef2f2" stroke="#dc2626" stroke-width="3" stroke-dasharray="6,4"/>\n')
    s.append(f'  <text x="{c1x}" y="{y_mid-4}" text-anchor="middle" fill="#991b1b" font-size="12" font-weight="800">Ring c ∉ S₀</text>\n')
    s.append(f'  <text x="{c1x}" y="{y_mid+13}" text-anchor="middle" fill="#dc2626" font-size="11" font-weight="700">(Needs Swaps)</text>\n')

    import math
    r1_cols = [C0, C1, C2, C3, C1, C2]
    r1_lbls = ["0", "1", "2", "3", "1", "2"]
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        rx_pt = c1x + R_ring * math.cos(ang)
        ry_pt = y_mid + R_ring * math.sin(ang)
        s.append(draw_node(rx_pt, ry_pt, r1_cols[k], r1_lbls[k], r=13, font_size=11.5))

    s.append(f'  <text x="{c1x}" y="{y_mid+98}" text-anchor="middle" fill="#991b1b" font-size="12" font-weight="800">1. Outer Ring Colored</text>\n')
    s.append(f'  <text x="{c1x}" y="{y_mid+114}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11">Interior doesn\'t fit yet</text>\n')

    # Arrow 1 -> 2
    s.append(f'  <line x1="{c1x+78}" y1="{y_mid}" x2="{c2x-78}" y2="{y_mid}" stroke="#2563eb" stroke-width="3" marker-end="url(#arrowBlue)"/>\n')

    # Stage 2: Exterior Kempe chain swap arch outside the ring
    s.append(f'  <circle cx="{c2x}" cy="{y_mid}" r="{R_ring}" fill="{ZONE_1}" stroke="#2563eb" stroke-width="3" stroke-dasharray="6,4"/>\n')
    # Exterior Kempe arch connecting top and bottom-right
    p_top = (c2x, y_mid - R_ring)
    p_br = (c2x + R_ring * math.cos(math.pi / 6), y_mid + R_ring * math.sin(math.pi / 6))
    s.append(f'  <path d="M {p_top[0]:.1f},{p_top[1]:.1f} Q {c2x+108:.1f},{y_mid-45:.1f} {p_br[0]:.1f},{p_br[1]:.1f}" fill="none" stroke="{C0}" stroke-width="6.5" stroke-linecap="round"/>\n')
    s.append(f'  <path d="M {p_top[0]:.1f},{p_top[1]:.1f} Q {c2x+108:.1f},{y_mid-45:.1f} {p_br[0]:.1f},{p_br[1]:.1f}" fill="none" stroke="{C2}" stroke-width="6.5" stroke-dasharray="8,8" stroke-linecap="round"/>\n')
    s.append(f'  <text x="{c2x}" y="{y_mid-4}" text-anchor="middle" fill="#1e40af" font-size="12" font-weight="800">S_k → … → S₀</text>\n')
    s.append(f'  <text x="{c2x}" y="{y_mid+13}" text-anchor="middle" fill="#2563eb" font-size="11" font-weight="700">(Flip in G_ext)</text>\n')

    r2_cols = [C2, C1, C2, C3, C1, C0]
    r2_lbls = ["2", "1", "2", "3", "1", "0"]
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        rx_pt = c2x + R_ring * math.cos(ang)
        ry_pt = y_mid + R_ring * math.sin(ang)
        s.append(draw_node(rx_pt, ry_pt, r2_cols[k], r2_lbls[k], r=13, font_size=11.5))

    s.append(f'  <text x="{c2x}" y="{y_mid+98}" text-anchor="middle" fill="#1e40af" font-size="12" font-weight="800">2. Exterior Kempe Swaps</text>\n')
    s.append(f'  <text x="{c2x}" y="{y_mid+114}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11">Walks ring coloring into S₀</text>\n')

    # Arrow 2 -> 3
    s.append(f'  <line x1="{c2x+82}" y1="{y_mid}" x2="{c3x-78}" y2="{y_mid}" stroke="#059669" stroke-width="3" marker-end="url(#arrowGreen)"/>\n')

    # Stage 3: Ring coloring in S0 -> Interior 633 configuration painted!
    s.append(f'  <circle cx="{c3x}" cy="{y_mid}" r="{R_ring}" fill="{ZONE_G}" stroke="#059669" stroke-width="3"/>\n')
    i3_pts = [(c3x, y_mid - 25), (c3x + 26, y_mid), (c3x, y_mid + 25), (c3x - 26, y_mid)]
    r3_pts = []
    for k in range(6):
        ang = -math.pi / 2 + k * 2 * math.pi / 6
        r3_pts.append((c3x + R_ring * math.cos(ang), y_mid + R_ring * math.sin(ang)))
    # Explicit proper triangulation spokes from 6-ring r0..r5 to interior diamond i0(top), i1(right), i2(bot), i3(left)
    for rk, ik in [(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2), (4, 3), (5, 3), (5, 0)]:
        s.append(f'  <line x1="{r3_pts[rk][0]:.1f}" y1="{r3_pts[rk][1]:.1f}" x2="{i3_pts[ik][0]:.1f}" y2="{i3_pts[ik][1]:.1f}" stroke="#059669" stroke-width="1.8"/>\n')
    s.append(f'  <polygon points="{i3_pts[0][0]},{i3_pts[0][1]} {i3_pts[1][0]},{i3_pts[1][1]} {i3_pts[2][0]},{i3_pts[2][1]} {i3_pts[3][0]},{i3_pts[3][1]}" fill="#bbf7d0" stroke="#059669" stroke-width="2.2"/>\n')
    s.append(f'  <line x1="{i3_pts[1][0]}" y1="{i3_pts[1][1]}" x2="{i3_pts[3][0]}" y2="{i3_pts[3][1]}" stroke="#059669" stroke-width="2.2"/>\n')

    for k in range(6):
        s.append(draw_node(r3_pts[k][0], r3_pts[k][1], r2_cols[k], r2_lbls[k], r=13, font_size=11.5))

    i3_cols = [C1, C0, C2, C3]
    i3_lbls = ["1", "0", "2", "3"]
    for pt, col, lbl in zip(i3_pts, i3_cols, i3_lbls):
        s.append(draw_node(pt[0], pt[1], col, lbl, r=11.5, font_size=10.5))

    s.append(f'  <text x="{c3x}" y="{y_mid+98}" text-anchor="middle" fill="#065f46" font-size="12" font-weight="800">3. Paint 633 Interior!</text>\n')
    s.append(f'  <text x="{c3x}" y="{y_mid+114}" text-anchor="middle" fill="#059669" font-size="11" font-weight="700">Whole map 4-colored ✓</text>\n')

    # Summary strip above takeaway
    s.append(f'  <rect x="{px+24}" y="{py+340}" width="{pw-48}" height="74" rx="10" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.3"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+363}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="12.5" font-weight="800">Formalized in K3RewriteSystem.lean (four_color_of_reducesToTrivialK3):</text>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+383}" text-anchor="middle" fill="{TEXT_MUTED}" font-size="11.5">Every step of Pass 1 records a K3RingSplice certificate; Pass 2 walks that tree back up,</text>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+401}" text-anchor="middle" fill="#065f46" font-size="11.5" font-weight="700">applying exterior Kempe swaps (good_soundT) until the entire original graph is properly 4-colored.</text>\n')

    # Bottom takeaway pill
    s.append(f'  <rect x="{px+20}" y="{py+434}" width="{pw-40}" height="44" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.5"/>\n')
    s.append(f'  <text x="{px+pw/2}" y="{py+461}" text-anchor="middle" fill="{TEXT_MAIN}" font-size="11.5" font-weight="700">Takeaway: Finite exterior Kempe swaps adjust the ring into S₀ so the 633 patch drops right back in.</text>\n')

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

### B. Generator for [`docs/navigator/how_lean_proves_every_graph.svg`](docs/navigator/how_lean_proves_every_graph.svg)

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
