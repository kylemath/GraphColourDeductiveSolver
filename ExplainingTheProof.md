# Explaining the Pure-Kernel Lean 4 Proof of the Four-Colour (and Five-Colour) Theorem

This document records the conceptual, architectural, and line-by-line Q&A explanations (including all side-question deep dives) of our zero-reflection (`0` `native_decide`, `0` `sorry`, `0` custom axioms) Lean 4 formalization of the Four-Colour Theorem (and Five-Colour Theorem) over `Mathlib.Combinatorics.SimpleGraph`.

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
