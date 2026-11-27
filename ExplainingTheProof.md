# Explaining the Four-Colour Theorem & Our Pure-Kernel Lean 4 Proof from First Principles

Imagine printing a blank map of countries—real countries on Earth, or any imaginary map you could ever draw on a flat sheet of paper or a globe—and trying to colour every country using **only four crayons** (**Blue `0`**, **Red `1`**, **Amber `2`**, and **Green `3`**) so that **no two countries sharing a border ever get the same colour**. (Countries that touch only at a single corner point, like Utah and New Mexico at Four Corners, don't count as sharing a border—they are allowed to match.)

For more than a century after Francis Guthrie first noticed this pattern in 1852 while colouring a map of the counties of England, mathematicians struggled to prove whether four colours are *always* enough, or whether some gigantic, twisted million-country map might secretly force a fifth colour.

This guide explains **both halves of the story** from scratch, assuming zero background beyond 9th-grade geometry and algebra:

1. **Part 1 — How to Colour Any Map ("Shrink Down, Paint Back Up"):** Given *one* map in front of you, what is the step-by-step recipe to actually 4-colour it?
2. **The Bridge — The "No-Overpass" Law on a Flat Map or Globe:** Why can't two opposite-colour chains ever cross each other, and how do `0` and `1` switches let a computer see "inside vs. outside" without eyes?
3. **Part 2 — How Lean 4 Proves the Recipe *Never* Fails ("Zero Blind Spots"):** How does a computer proof assistant check once and for all—across *infinitely many* possible maps—that Part 1's recipe can never get stuck, why Kempe's pairing trick is mathematically necessary (the **Farkas Duality Trilogy**), and how a skeptical mathematician can verify the entire theorem statement in just **60 lines of pure `Mathlib`** ([`GUIDE.md`](GUIDE.md))?

---

## 0. First Step: Turning Countries into Dots and Lines

Before colouring a map, mathematicians do one simple makeover that makes every map look clean and uniform:

1. Put one dot (called a **vertex**) inside the capital of each country.
2. Whenever two countries share a border, draw a line (called an **edge**) connecting their two dots across that border.

Because the countries sit side-by-side on a flat page or a 3D globe without overlapping, you can draw all these connecting lines **without any two edges crossing each other**. A network of dots and non-crossing edges on a flat page or globe is called a **planar graph** (or **spherical map** $M$).

- Now the Four-Colour Problem becomes crystal clear: **Can we paint every dot `0` (Blue), `1` (Red), `2` (Amber), or `3` (Green) so that the two dots at the ends of every edge always have different colours?**
- The number of edges touching a dot `v` is called its **degree**, written $\deg(v)$—that is simply **how many neighbours country `v` has**.

> **Why People Confuse the Algorithm with the Proof:**
> - **Colouring one map (Part 1)** is an *action movie*: you shrink your map down dot-by-dot until a single triangle is left, paint those 3 dots, and rebuild the map piece-by-piece while flipping colours when needed.
> - **Proving it works for *every* map (Part 2)** is a *safety inspection*: Lean 4 does not colour one map—it proves mathematically at compile time that **shrinking can never run out of valid moves** and **rebuilding can never get trapped**, no matter how huge or diabolical a map someone invents.

---

## Part 1: How to Colour Any Map ("Shrink Down, Paint Back Up")

Suppose someone hands you a huge map $G$ with 1,000 dots. Trying to guess colours from left to right gets you painted into a corner almost immediately. Instead, we use a two-pass boomerang strategy:

- **Pass 1 (Slides 1 & 2 — Shrink Down):** Repeatedly simplify and shrink the map into smaller maps with fewer dots (`|V'| < |V|`) until only a 3-dot triangle ($K_3$) or 4-dot pyramid ($K_4$) remains.
- **Pass 2 (Slides 3 & 4 — Paint Back Up):** Paint that tiny 3- or 4-dot base map effortlessly, then undo every shrink step in reverse order, putting each removed piece back and adjusting colours along the way until the whole 1,000-dot map is painted!

---

### Colouring Slide 1 (Pass 1A — Shrink): Triangulation & Easy Reductions

<p align="center">
  <img src="docs/navigator/color_slide1_easy_reductions.svg" alt="Slide 1 (Pass 1A — Shrink): Triangulation and Easy Reductions" width="860" />
</p>

Before doing anything clever, we clear away every "easy" feature on the map:

1. **Panel 1 — Triangulate Faces (`G ≤ T`):** The open regions between edges are called **faces**. If any face is bounded by 4, 5, or more edges (like the pentagon on the left), draw temporary dashed diagonal edges (**chords**) across it until **every single face on the entire globe is a 3-sided triangle ($K_3$)**.
   - *Why is adding edges allowed?* Every edge is a rule saying *"these two dots can't match."* Adding extra edges only makes colouring **harder**! If we successfully 4-colour the harder all-triangle map $T$, we just erase the temporary dashed chords at the end and our original map $G$ is automatically validly 4-coloured.
2. **Panel 2 — Rule 1A: Pluck `deg(x) ≤ 3`:** If any dot `x` has **3 or fewer neighbours** (`u₀, u₁, u₂`), pluck `x` out of the map and set it aside on a stack! Why? Later, when the smaller map is 4-coloured, `x`'s 3 neighbours can use at most 3 of our 4 colours—so at least 1 colour is guaranteed to be wide open for `x` (`0` swaps needed).
3. **Panel 3 — Rule 1B: Pluck `deg(x) = 4`:** If a dot `x` has **4 neighbours** (`u₀, u₁, u₂, u₃` forming a 4-spoke wheel), pluck `x` out too! Removing `x` leaves a 4-sided hole, so we draw one temporary chord (`u₀–u₂`) across the hole to keep every face a triangle. As we will see in Slide 3, we can *always* put a 4-neighbour dot back using at most **1** two-colour chain swap.
4. **Panel 4 — Rule 2: Slice Short Separating Cycles (`|C| ∈ {3, 4, 5}`):** Suppose a ring `C` of 3, 4, or 5 dots (`c1, c2, c3, c4`) acts like a moat with dots *both* outside it and inside it (`in`). Slice the globe along `C` into **two strictly smaller maps**—an outer map `M_out` and an inner map `M_in`—each keeping its own copy of the boundary ring `c1..c4` (capped off cleanly). If we can 4-colour smaller maps, we colour `M_out` and `M_in` separately and weld them back together along `C` in Pass 2!

**Where Pass 1A stops:** Keep repeating Panels 2, 3, and 4 whenever possible. Either the map shrinks all the way down to a tiny base triangle right here (and you jump straight to Slide 3!), or you reach a stubborn "hard core" map where **every single dot has at least 5 neighbours ($\deg(v) \ge 5$)** and **no 3-, 4-, or 5-dot moat separates the map** (called **internally 6-connected**).

---

### Colouring Slide 2 (Pass 1B — Shrink): Curvature Charge & Splicing a 633 Patch

<p align="center">
  <img src="docs/navigator/color_slide2_discharging_and_633_splice.svg" alt="Slide 2 (Pass 1B — Shrink): Discharging and Splicing a 633 Patch" width="860" />
</p>

What do you do when *every* dot has 5, 6, 7, or more neighbours, so you can't pluck any `deg ≤ 4` dot? You follow the **curvature coins**!

1. **Panel 1 — Initial Curvature Charge (`c₀(v) = 10(6 − deg v)`):** Think of gluing paper equilateral triangles ($60^\circ$ corners) around a dot `v`:
   - **6 triangles** ($6 \times 60^\circ = 360^\circ$) lie **completely flat**—we give a `deg = 6` dot **`0` coins**.
   - **5 triangles** ($5 \times 60^\circ = 300^\circ$) pop up into a **positive dome** so the map can curve around into a closed ball—we give every `deg = 5` dot **`+10` coins**.
   - **7 or more triangles** ($7 \times 60^\circ = 420^\circ$) ruffle into a **negative saddle**—`deg = 7` starts in debt at **`−10` coins**, `deg = 8` at **`−20` coins**, and so on.
   - Here is the magic fact about spheres (Euler's law, proved in Part 2): to close up into a ball, **the starting coin balances of all dots across the entire map ALWAYS add up to exactly `+120`!** (For example, a 12-corner icosahedron has twelve `deg = 5` dots: $12 \times (+10) = +120$.)
2. **Panel 2 — Fire 35 Discharging Rules (`∑ c_final = +120`):** Now each rich `deg = 5` dot (`+10`) sends small fixed payments (`+1` or `+2` coins) across edges to nearby `deg ≥ 7` neighbours in debt, following **35 local sharing rules**. Because coins only move from one dot to another—zero coins are created or destroyed—**the grand total across the whole map is STILL `+120`!** And if a list of numbers adds up to `+120`, **at least one dot `v` on the map MUST end up with a strictly positive balance (`c_final(v) > 0`)**.
   > **Why 35 Rules? (`+10 ÷ 5 = +2` + Traffic Rerouting):** One natural rule does ~90% of the work—every `deg = 5` dot (`+10` coins) tries to hand **`+2` coins** across each of its **5** spokes to neighbours in debt, dropping itself to `0`! The other 34 rules simply reroute blocked `+2` coins whenever two `deg = 5` dots touch each other (`5—5` edge). Whenever so many `deg = 5` domes crowd together that coins still pile up above `0`, that crowded cluster *is* one of the 633 patches.
3. **Panel 3 — Spot 1 of 633 Patches at `c_final(v) > 0`:** Walk straight to any dot `v` that still has `c_final(v) > 0` and look just two steps out around it. You will *always* find one of **633 known small clusters of triangles** (called **reducible configurations**, each surrounded by a ring `R` of `6` to `14` boundary dots).
4. **Panel 4 — Rule 3: Splice Patch → Smaller Map:** Cut out the interior dots of that 633 patch and sew the hole shut with fewer triangles (`|V'| < |V|`). Now your map has strictly fewer dots again! Loop back to Slide 1 and repeat until the map shrinks all the way down to a single triangle $K_3$ (or 4-dot $K_4$).

---

### Colouring Slide 3 (Pass 2A — Paint Back Up): Base Triangle, Welding & Degree-4 Swaps

<p align="center">
  <img src="docs/navigator/color_slide3_paint_base_and_easy_lifts.svg" alt="Slide 3 (Pass 2A — Paint Back Up): Base K4, Cycle Welding, and Degree-4 Swap" width="860" />
</p>

Our map is now shrunk down to a single triangle (or 4-dot pyramid). Time to paint it and rebuild in reverse!

1. **Panel 1 — Paint Base `K₃ / K₄`:** Paint the 3 corners of the base triangle `0` (Blue), `1` (Red), `2` (Amber)—or the 4 corners of $K_4$ `0, 1, 2, 3`. Zero conflicts!
2. **Panel 2 — Undo Rule 2: Weld Cycle `C`:** Whenever we sliced along a 3-dot moat `C`, both smaller pieces `M_out` and `M_in` are now 4-coloured. Because the 3 dots of `C` form a triangle, they must have **3 different colours** in `M_out` (say `0, 1, 2`) and **3 different colours** in `M_in` (say `2, 0, 3`). Just swap paint-bucket labels across all of `M_in` (`2 → 0`, `0 → 1`, `3 → 2`, `1 → 3`) so the 3 moat dots match `M_out` colour-for-colour, then snap the two halves back together!
3. **Panel 3 — Deg-4 Lift A (Repeated Neighbour Colour — Easy!):** Suppose we put back a `deg = 4` dot `x` (erasing the temporary chord). Look at its 4 neighbours `(u₀, u₁, u₂, u₃)`. If any two opposite neighbours share a colour—say `u₀` and `u₂` are both Blue (`0`), while `u₁ = 2` and `u₃ = 1`—then only 3 colours touch `x`, so **Green (`3`) is free**! Paint `x = 3` and move on.
4. **Panel 4 — Deg-4 Lift B (All 4 Colours Around `x` — Kempe's Chain Swap!):** What if the 4 neighbours clockwise around `x` use **all 4 colours**: `u₀ = 0` (Blue), `u₁ = 2` (Amber), `u₂ = 1` (Red), `u₃ = 3` (Green)? No colour is free! Here is the brilliant 1879 trick invented by lawyer and mathematician Alfred Kempe:
   - Follow every alternating **Blue–Red (`0–1–0–1...`) path** starting from `u₀`. That connected cluster of Blue and Red dots is called `u₀`'s **`(0,1)`-Kempe chain**. Notice that if you swap `0 ↔ 1` on *every* dot in that whole cluster, no edge anywhere in the map breaks! (Dots outside the cluster touching it only have colours `2` or `3`, which don't care whether Blue and Red trade places.)
   - **Outcome 1:** If `u₀`'s `(0,1)`-chain **does NOT reach `u₂`**, swapping `0 ↔ 1` on `u₀`'s chain turns `u₀` into Red (`1`) while leaving `u₂` Red (`1`). Now **Blue (`0`) is completely free for `x`!**
   - **Outcome 2:** What if `u₀`'s `(0,1)`-chain **DOES reach `u₂`** (as drawn in Panel 4)? Then that Blue–Red chain, together with `x`, forms a **closed brick wall** trapping `u₁` (Amber `2`) on the inside and `u₃` (Green `3`) on the outside! That means `u₁`'s alternating **Amber–Green (`2–3–2–3...`) chain cannot possibly reach `u₃`**! Swap `2 ↔ 3` on `u₁`'s chain instead: `u₁` becomes Green (`3`), `u₃` stays Green (`3`), and **Amber (`2`) opens up for `x`!**

---

### The Bridge: Why Opposite-Colour Chains Can Never Cross Each Other

<p align="center">
  <img src="docs/navigator/f2_jordan_kempe_separation.svg" alt="Why Opposite-Colour Kempe Chains Can Never Cross: 4 Views of F2 Jordan Separation" width="860" />
</p>

Pause for a moment on Outcome 2 above, because **this single geometric law is the engine behind the entire Four-Colour Theorem**: *Why does a Blue–Red `(0,1)`-chain act like an unbreakable wall against an Amber–Green `(2,3)`-chain?*

> **The Two-Switch "Hex Board" Shortcut:** Think of the 4 colours as two yes/no switches—**`(Land vs. Water)`** and **`(Light vs. Dark)`**: Blue `0` = *Light Land*, Red `1` = *Dark Land*, Amber `2` = *Light Water*, Green `3` = *Dark Water*. Now **both** mysteries become instant common sense:
> - **Why Kempe swaps never break a border:** Coastline borders (Land touching Water) are *already* safe because Land $\ne$ Water, so inside any isolated Land island you can flip **every dot's `Light ↔ Dark` switch** at once without clashing on the coast or inside the island.
> - **Why opposite chains never cross:** Every dot is either Land or Water—so on a flat triangle mesh, a continuous Land bridge from North to South physically blocks Water from flowing West to East (just like in the board game **Hex**!).

1. **Panel 1 — No "Overpasses" in a Planar Graph:** Unlike a highway system with bridges and tunnels, edges in a planar map cannot jump over each other without meeting at a dot. To get from the Left side (`v₃`, Amber `2`) to the Right side (`v₁`, Amber `2`), an Amber–Green walk (`2–3–2...`) would have to step onto some dot `z` belonging to the vertical Blue–Red wall (`0–1–0...`). **Impossible!** Dot `z` already has colour `0` or `1`, and a dot can only hold *one* colour (`{0, 1} ∩ {2, 3} = ∅`).
2. **Panel 2 — How a Computer Tells "Inside" from "Outside" Using Only `0/1` Switches:** Humans use their eyes to see that `v₁` is "inside" a curvy loop and `v₃` is "outside," but drawing curvy lines in computer proofs is famously painful. Instead, our Lean proof gives every triangular face a **single `0` or `1` light-switch bit** (`c = 0` Amber vs. `c = 1` Blue) using one rule: **flip the switch (`0 ↔ 1`) whenever you step across an edge of the closed `(0,1)`-wall**, and **keep the switch the same** across every other edge. Now every triangle touching `v₃` has `c = 0` and every triangle touching `v₁` has `c = 1`. Any path from `v₃` to `v₁` must change face bit from `0` to `1` somewhere, forcing it to hit the `(0,1)`-wall!
3. **Panel 3 — Around a Cut-Out Ring: Non-Crossing Chords (Catalan Matchings):** Look outside a boundary ring `R` around a cut-out 633 patch. If a `(0,1)`-chain connects top and bottom ring dots through the exterior map `G_ext`, it splits the exterior into a `c = 0` zone (left) and a `c = 1` zone (right). Therefore, exterior `(2,3)`-chains can connect ring dots on the **same side (`✓`)**, never **opposite sides (`✕`)**. Just like stretching rubber bands across a circle without letting any two cross, exterior Kempe chains always form a **non-crossing chord matching** (known in math as a **Catalan matching**).
4. **Panel 4 — On a 3D Globe (`SphericalMap`):** Wrap the flat map onto a sphere $S^2$: every closed `(0,1)`-loop acts like an equator dividing the entire planet into a North zone (`c = 1`) and a South zone (`c = 0`).

---

### Colouring Slide 4 (Pass 2B — Paint Back Up): Putting Back a 633 Patch

<p align="center">
  <img src="docs/navigator/color_slide4_put_back_633_kempe.svg" alt="Slide 4 (Pass 2B — Paint Back Up): Re-inserting a 633 Patch via Kempe Swaps" width="860" />
</p>

Finally, how do we put back the interior of a **633 configuration** `K` that we spliced out in Slide 2?

1. **Panel 1 — Open the `r`-Ring Hole `R`:** Undo the temporary splice from Slide 2, opening up the empty hole surrounded by its ring `R` of `r` boundary dots (`6 ≤ r ≤ 14`). Because the smaller map was already 4-coloured, the ring dots `r1..r6` already wear valid colours `c`.
2. **Panel 2 — The Safe-Set Bullseye (`Sₘ → S₀`):** Picture all valid ways to colour the ring `R` as concentric rings on an archery target:
   - **Center Green Bullseye `S₀` (`0` swaps):** Ring colourings that **already allow** us to colour all the missing interior dots of patch `K` immediately without changing anything outside!
   - **Ring `S₁` (`≤ 1` swap):** Ring colourings where **1** exterior Kempe chain swap moves the ring colouring straight into `S₀`.
   - **Rings `S₂, S₃, ..., Sₘ` (`m ≤ 5` swaps):** Within **at most 5 swaps**, the target covers **100% of all possible valid ring colourings**!
3. **Panel 3 — Flip Exterior Kempe Chains:** Look at where our current ring colouring sits on the target. If it isn't in `S₀` yet (say it sits in `S₂`), flip one two-colour Kempe chain out in the exterior map `G_ext` (`0 ↔ 1`, `0 ↔ 2`, etc.). That moves our ring colouring one ring closer toward the center (`S₂ → S₁ → S₀`) while keeping the entire exterior map validly 4-coloured!
4. **Panel 4 — Paint the 633 Interior `K`:** The moment our ring colouring lands inside `S₀`, we paint all the interior dots (`u1, u2, u3, ...`) with their matching valid colours. Once the last removed piece from Pass 1 is restored, **erase any temporary chords from Slide 1 Panel 1—and your entire map is 4-coloured!**

> **Why Do We Need 633 Patches Instead of Just Plucking `deg = 5`?**
> Around a single `deg = 5` dot (`r = 5` ring), all 4 colours can wrap around the pentagon as `(0, 1, 0, 2, 3)`. Trying to flip *two* Hex bridges at once around `1` can tangle when the two arches collide (Heawood's 1890 counterexample to Kempe's original proof). Step out just **one ring wider (`r = 6`)** around four clustered `deg = 5` dots (**Birkhoff's Diamond**, Patch #1 of the 633), and erasing the interior creates enough slack on the 6-ring that every ring colouring falls into `S₀` in `≤ 2` swaps! All **633 patches** are simply the small clusters of `deg = 5` domes (`6 ≤ r ≤ 14`) big enough to clear that 5-ring bottleneck.

---

## Part 2: How Lean 4 Proves the Recipe Works for *Every* Map in the Universe

Wait a second. Colouring one map with that boomerang recipe makes total sense—**if** two huge promises always hold true:

- **Promise A (Pass 1 Never Gets Stuck):** On *every* internally 6-connected triangulation on Earth—whether it has 20 dots or $10^{500}$ dots—firing the 35 coin-sharing rules **always** leaves some positive-balance dot `v` whose 2-step neighbourhood contains one of our **633 patches**.
- **Promise B (Pass 2 Never Gets Trapped):** For *every* one of those **633 patches**, and no matter what crazy billion-dot exterior map `G_ext` surrounds its boundary ring `R`, the bullseye `Sₘ` **always expands to cover 100% of all possible ring colourings**, so Kempe swaps can *never* go around in circles or hit a dead end!

> **Why We Need a Pure-Kernel Computer Proof:**
> In 1879, Alfred Kempe thought he could prove the Four-Colour Theorem on two pages by handling `deg = 5` dots with two simultaneous Kempe swaps—and for **11 years** the whole world believed him, until Percy Heawood (1890) found a 25-dot map where swapping two chains at once tangled up and broke! In 1976, Kenneth Appel and Wolfgang Haken finally proved the theorem by checking 1,936 patches on an IBM mainframe, and in 1997 Robertson, Sanders, Seymour, and Thomas streamlined the list to **633** patches—still far too many millions of sub-cases for any human referee to check by hand without a bug slipping through.
>
> In our repository ([`UnconditionalFourColor.lean`](FourColor/UnconditionalFourColor.lean), `260` active cone modules, `111,557` lines of Lean 4, backed by a **60-line pure-`Mathlib` Euler trust gate** in [`Statements.lean`](FourColor/Statements.lean) and [`Main.lean`](FourColor/Main.lean)), **every single logical step and every single calculation is checked inside Lean 4's tiny, ~8,000-line C++ logical kernel (`by decide +kernel`)**, using **zero unverified compiler shortcuts (`0` `native_decide`)** and **zero unproven gaps (`0` `sorry`)**.

Here are the **five static compile-time proof slides** (Proof Slides 1–5) that make Promises A and B 100% rock solid—culminating in why Kempe chains are geometrically inevitable and how to audit the whole proof from Euler's $V + F = E + 2$.

---

### Proof Slide 1 (Block 1): $\mathbb{F}_2$ `SphericalMap` Foundation — Globe Geometry from `0/1` Switch Math

<p align="center">
  <img src="docs/navigator/proof_slide1_f2_spherical_foundation.svg" alt="Proof Slide 1 (Block 1): F2 SphericalMap Foundation" width="860" />
</p>

Instead of forcing Lean to reason about curvy lines and $\pi$ in the continuous plane $\mathbb{R}^2$, Block 1 ([`SimpleGraph/PlaneMap/`](SimpleGraph/PlaneMap/)) builds all of globe topology out of **$\mathbb{F}_2$ ("light-switch arithmetic")**, where the only numbers are `0` (OFF) and `1` (ON), and flipping a switch twice cancels out (**`1 ⊕ 1 = 0`**):

1. **Panel 1 — `𝔽₂` Chain Complex (`ker ∂₁ = im ∂₂`):** What distinguishes a **sphere** (like a basketball) from a **donut** (a torus, which actually requires up to *7* colours!)? On a sphere, **every closed loop `C` of edges (`∂₁ C = 0`) is the boundary of the faces `c = 1` inside it (`∂₂ c = C`)**! Look at Panel 1: when you turn ON `c = 1` (Blue) on the four triangles inside the red diamond loop `C` and leave `c = 0` (Amber) outside, every interior dashed edge touches *two* `c = 1` triangles so its switches cancel out (`1 ⊕ 1 = 0`), while every red loop edge touches one `1` and one `0` (`1 ⊕ 0 = 1`), leaving **exact loop `C`**! That single algebraic rule (`H₁(Σ; 𝔽₂) = 0`) is Lean's definition of a spherical map.
2. **Panel 2 — `𝔽₂` Euler Bound & `+120` Total Charge (`EulerSharp`):** Counting independent `0/1` switch combinations on Faces (`|F|`), Edges (`|E|`), and Vertices (`|V|`) proves Euler's famous inequality `|E| + 2 ≤ |V| + |F|` in pure linear algebra. On an all-triangle map, every face has 3 sides and every edge borders 2 faces (`3|F| = 2|E|`). Substituting `|F| = (2/3)|E|` gives `3|V| − |E| ≥ 6`. Since summing vertex degrees counts each edge from both ends (`∑ deg(v) = 2|E|`), multiplying `6|V| − 2|E| ≥ 12` by `10` proves **`∑ 10(6 − deg v) ≥ +120`**—the exact `+120` coin budget used in Colouring Slide 2!
3. **Panel 3 — `𝔽₂` Face-Bit Wall (`RingJordan`):** Proves our Bridge law completely rigorously: any closed `(0,1)`-Kempe cycle `C` is the boundary `∂₂ c` of a `0/1` face colouring, splitting the globe into `c(f) = 0` and `c(f) = 1` zones that no `(2,3)`-chain can ever step across.
4. **Panel 4 — Catalan Exterior Ring Matchings (`RingChains`):** Look at a ring `R` of `r` dots around a cut-out patch. Even though there are **infinitely many** possible exterior maps `G_ext` outside `R`, Panel 3 proves their Kempe chains can never cross—so on the boundary ring `R`, `G_ext` can **only** produce one of the finite number of **non-crossing Catalan chord matchings** (`C_{r-1}`). That turns an infinite exterior universe into a finite checklist for Block 4!

---

### Proof Slide 2 (Block 2): 35 Discharging Rules & Witness-Free Circular DP — Proving Pass 1 Never Fails

<p align="center">
  <img src="docs/navigator/proof_slide2_discharging_and_2ball_trees.svg" alt="Proof Slide 2 (Block 2): 35 Discharging Rules and 2-Ball Trees" width="860" />
</p>

Block 2 ([`FourColor/Discharging/`](FourColor/Discharging/)) proves **Promise A**: *Every internally 6-connected triangulation contains at least one of the 633 reducible patches.*

1. **Panel 1 — Skew-Symmetric Kirchhoff Flow (35 Rules):** Whenever dot `u` sends `+2` coins to neighbour `v`, `u` changes by `−2` and `v` changes by `+2` (`T(u, v) = −T(v, u)`). Every coin sent equals a coin received (`∑ T = 0`), so the total final charge across the map still equals `+120` (`∑ c_final(v) = ∑ c₀(v) ≥ +120`). By basic pigeonhole logic, **at least one dot `v` MUST finish with `c_final(v) > 0`**! (For example, in Panel 1, a `deg = 7` dot starting at `−10` receives `+2 + 3 + 2 + 3 + 2 = +12` from five `deg = 5` neighbours and finishes at **`+2 > 0`**.)
2. **Panel 2 — Eliminating Infinitely Many Degrees `d ≥ 15` in One Shot ([`KarpPure66.lean`](FourColor/Discharging/KarpPure66.lean)):** Wait—dot `v` could have degree `5, 6, ..., 50, 1000, ...`! How can a finite computer check infinitely many possible degrees?
   - Under the 35 rules, any dot with `deg ≥ 9` never sends coins *out*, and every rule treats degrees `9, 10, 11, ...` identically as `"9+"` (`5` buckets total: `5, 6, 7, 8, 9+`).
   - Lean checks all $5^5 = 3,125$ local 5-dot spoke windows `[a, b, u, c, d]` around `v` and proves **no single spoke can ever carry more than `+6` coins into `v`** (`cpVal ≤ +6`).
   - Therefore, a dot `v` of degree `d` starts at `10(6 − d)` and receives at most `+6d` across its `d` spokes:
     $$c_{\text{final}}(v) \le 10(6 - d) + 6d = 60 - 4d.$$
   - Look at the bar chart in Panel 2: the instant **`d = 15`**, $60 - 4(15) = 0$, and for `d = 16, 17, ...` it drops deeper and deeper into the negatives (`−4, −8, ...`)! That wipes out **all infinitely many degrees `d ≥ 15` in a single formula**—any dot with `c_final(v) > 0` **must** have **`d ∈ {5, 6, 7, 8, 9, 10, 11, 12, 13, 14}`**!
3. **Panel 3 — Rigid `1 + 5d` Coordinate Grid of a 2-Ball:** For each of those 10 remaining degrees `d ∈ {5..14}`, because the map is all triangles with no short separating moats, knowing the degrees (`∈ {5..9}`) of the `5d` local slots within 2 steps of `v` **uniquely locks in every local triangle** (`# Petals = deg(sᵢ) − 3`).
4. **Panel 4 — 10/10 Witness-Free Circular DP (`0` Trees, `0` Gauges, `811` Decoupled Patterns):** Instead of storing static decision trees or dihedral gauges, Lean's pure-kernel solver ([`H9CircularDP.lean`](FourColor/Discharging/H9CircularDP.lean)) enumerates every canonical spoke link across all 10 degrees (`d = 5..14`, `39,235` words) and solves each residual 2-ball inequality online using 5-bit domain masks, mutex cliques, exact `in - out` cancellation, and charge-first branching against just **`811` decoupled topological fan patterns** (`topoEmbs` expanded in-kernel via `expandTopoEmbs` $\to$ `1,194` concrete across `H9Deg05..14`). Every branch closes either by charge `≤ 0` or by matching one of our **633 patches** right inside `v`'s neighbourhood!

---

### Proof Slide 3 (Block 3): Unified Single-Rule $K_3$ Synthesis — Building All 633 Patches & C-Quotients

<p align="center">
  <img src="docs/navigator/proof_slide3_seedk3_tangle_synthesis.svg" alt="Proof Slide 3 (Block 3): Unified Single-Rule K3 Synthesis" width="860" />
</p>

Now we move to **Promise B**: *Why can every one of the 633 patches always be put back?* First, Lean needs to know the exact green bullseye **`S₀`** (which ring colourings *already* allow the patch interior to be coloured with `0` swaps)—and for the 384 C-reducible patches, the exact set **`S_init`** of ring colourings produced by the smaller contracted quotient—**without** trusting an outside C solver or maintaining giant intermediate lookup tables! Block 3 ([`SingleRuleK3.lean`](FourColor/SingleRuleK3.lean), [`PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean), [`FastTangleData633.lean`](FourColor/Tangles/FastTangleData633.lean)) builds every single one of those sets deductively from **one single triangle** using **one 9-line evaluator**:

1. **Panel 1 — Seed Triangle (`K3Prog.seedK3`):** Start with a single 3-dot triangle `(a, b, c)`. Everyone agrees on when a single triangle is validly 4-coloured: its 3 corners just need 3 *different* colours (`c(a) ≠ c(b) ≠ c(c)`), giving $4 \times 3 \times 2 = 24$ valid colour rows.
2. **Panel 2 — Only Two Operations (`glueK3` & `forgetVertex`):** Think of assembling a patch out of triangles one at a time while tracking only the active "frontier" dots in a bitmask:
   - **`glueK3 (c, d, w)` (Attach One Triangle):** Enforce that the 3 corners of the new triangle `(c, d, w)` have 3 distinct colours (just bitwise `AND` against the frontier bitmasks!).
   - **`forgetVertex v` (Project Interior `∃v`):** Once an interior dot `v` is completely surrounded by glued triangles, nobody outside the patch will ever touch `v` again! So we collapse `v`'s four possible colours `{0, 1, 2, 3}` together with a bitwise `OR` and drop `v` from the frontier.
3. **Panel 3 — In-Kernel Min-Fill Ear-Peeler (`0` Hardcoded `K3Prog`s!):** Every one of the **633** patch interiors and **384** C-quotient contractions is synthesized **on the fly inside Lean's kernel** (`synthMinFillOps` / `synthDProg` / `synthCProg` in [`PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean)) directly from the raw adjacency tables in [`FastTangleData633.lean`](FourColor/Tangles/FastTangleData633.lean) (`1,802` LOC—zero hardcoded `dprog_*`/`cprog_*` ASTs and zero intermediate atom tables!). Even single non-triangle edges (**spoke gadgets**) and ring-merging colour equalities (**3-triangle $V_4$ equality gadgets**) are built purely out of $K_3$ triangles, and Lean proves `checkDProg_sound` and `checkCProg_complete` so every single edge of every patch and quotient is genuinely enforced by a `seedK3` triangle.
4. **Panel 4 — Unified 2-Stratum Registry (`249 D + 384 C = 633`):** Running the exact same 9-line bit-parallel evaluator (`evalK3ProgMask`) on all `1,017` programs produces the certified 0-swap safe sets **`S₀`** (and for the 384 C-patches, their quotient targets **`S_init`**) across just **two** clean strata in [`FastTangleRegistry633.lean`](FourColor/Tangles/FastTangleRegistry633.lean): **`249` D-reducible** patches and **`384` C-reducible** patches (`333` ring-injective + `51` ring-merging unified under one safe-contraction proof).

---

### Proof Slide 4 (Block 4): Bit-Parallel Kempe Basin → Sharp 2-Cone Farkas ($w_3 \equiv 0$) & Q.E.D.

<p align="center">
  <img src="docs/navigator/proof_slide4_bitparallel_kempe_closure.svg" alt="Proof Slide 4 (Block 4): Bit-Parallel Kempe Basin to Sharp Two-Cone Farkas and Q.E.D." width="860" />
</p>

Finally, Block 4 ([`PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean), [`PureTangleSoundness.lean`](FourColor/Tangles/PureTangleSoundness.lean), [`TwoConeFarkas.lean`](FourColor/TwoConeFarkas.lean), and `PureCerts00..63.lean`) proves that starting from `S₀`, exterior Kempe chains **always** force every surviving ring colouring into `S₀` across all 633 patches—and turns that bit-parallel trace into a **zero-round static geometric separator**:

1. **Panel 1 — Bit-Parallel `Nat` Packing (`3¹³ = 1,594,323` V₄ Bits in One Number!):** On the largest ring size (`r = 14`), Lean encodes every $V_4$-normalized ring colouring directly as a bit inside **one single arbitrary-precision whole number (`Nat`)** called `B₀`:
   - **`Bit = 0` (Green):** Already safe inside `S₀` (`0` swaps needed)!
   - **`Bit = 1` (Red):** Still "bad" (`c ∈ S_init \ S₀`—needs Kempe chains).
   - Because big-integer arithmetic processes 64 bits per CPU word in parallel, shifting and masking `B` checks **tens of thousands of Kempe flips in a single step**!
2. **Panel 2 — The Adversarial 2-Cone Catalan Game (`kempeStep`):** Remember from Proof Slide 1 Panel 4 that we *don't know* which map sits outside our ring `R`, only that its Kempe chains form **some** non-crossing Catalan matching `M`. So Lean plays a worst-case game against an adversary using **only two** Klein $V_4$ colour pairings:
   - A bad ring colouring `c ∉ Sₘ` is allowed to enter the next safe ring `Sₘ₊₁` **ONLY IF** there exists **at least one** of the **two** Klein $V_4$ colour pairings (`θ₁: (0,1)|(2,3)` or `θ₂: (0,2)|(1,3)` — an `OR` gate over `θ ∈ {1, 2}`, dropping `θ₃` completely!) that wins against **EVERY SINGLE Catalan matching `M₁, M₂, ..., M_C`** the exterior map could possibly form (an `AND` gate across all matchings!), landing inside `Sₘ ✓` every time!
3. **Panel 3 — Peeling Bad Bits Down to Zero (`runKempeLoop`):** Lean runs this adversarial 2-cone test (`θ ∈ {1, 2}` only!) round after round (`B₀ → B₁ → B₂ → ... → B_k`), watching the safe bullseye expand (`S₀ ⊂ S₁ ⊂ S₂ ⊂ ...`) and the count of red `1` bits plummet until Lean's C++ kernel verifies **`(B_k &&& target) == 0`** across all 64 compact zero-snapshot shards (`PureCerts00..63.lean`, just `70.5 KB` total!). **Zero bad ring colourings survive (`m ≤ 5` rounds)!**
4. **Panel 4 — Sharp 2-Cone Static Farkas Collapse (`TwoConeFarkas.lean`, `w₃ ≡ 0`) & Q.E.D.:** Here is the conceptual punchline! Rather than running a separate procedural swap loop, Lean proves `relative_two_cone_farkas_of_basin`: every bit-parallel 2-cone Kempe basin `InTwoConeBasin r S₀ k` compiles in closed form (via `twoConeBasinFarkasWeight`) into **just two static integer weight vectors `(w₁, w₂)`** (`w₃ ≡ 0`)—using strictly `θ ∈ {1, 2}` of $V_4$—such that:
   - Each $w_\theta$ has **non-negative total weight on every surviving Catalan cube $Q$** of pairing $\theta$ (`0 ≤ ∑_{κ ∈ Q} w_θ κ`), so its inner product with the exterior colouring-count vector $N_{G_{\text{ext}}}$ is always $\ge 0$;
   - Yet their sum equals **$-1$ on every single bad colouring** outside $S_0$ (`w₁ + w₂ = -1` on `S_init \ S₀`)!
   - If the exterior map $G_{\text{ext}}$ could ever avoid $S_0$ completely, we would get the instant one-line contradiction $0 \le \langle w_1 + w_2, N_{G_{\text{ext}}} \rangle = -\sum N_{G_{\text{ext}}}(\kappa) < 0$! Thus `colorable_of_two_cone_basin` closes **all `249` D-reducible and all `384` C-reducible patches uniformly**.

---

### Proof Slide 5 (The Big Picture): The Farkas Duality Trilogy & The 60-Line Pure-`Mathlib` Euler Gate

<p align="center">
  <img src="docs/navigator/proof_slide5_farkas_trilogy_and_euler_gate.svg" alt="Proof Slide 5: The Farkas Duality Trilogy and 60-Line Pure-Mathlib Euler Gate" width="860" />
</p>

Two natural questions arise once you see Blocks 1–4: **(A)** *Wait—do we really need Kempe's colour pairings at all, or could a single static linear equation eliminate all 633 patches directly?* and **(B)** *How can a skeptical mathematician trust that no subtle bug is hiding inside our 111,557-line proof without reading all 260 files?* Proof Slide 5 answers both:

1. **Panel 1 — Trilogy Part I: 1-Cone Zero-Kempe Reducibility ([`PlanarSpanFarkas.lean`](FourColor/PlanarSpanFarkas.lean)):** Even *without* any Kempe chains, the vector $N_{G_{\text{ext}}}$ counting how many ways the exterior map extends each ring colouring always lies inside the linear span $\operatorname{Col}_{\mathbb{Z}}(P_r)$ of non-crossing ring partitions. Finding a single separating vector $w$ with $w^\top P_r = 0$, $w \le 0$ on $S_0$, and $w > 0$ on bad colourings already forces $G_{\text{ext}}$ to hit $S_0$ in **zero Kempe swaps**—certified directly in Lean for **28 RSST D-patches** (including `W₄`, `cf_7`, and the Birkhoff collars)!
2. **Panel 2 — Trilogy Part II: The Degree-14 Barrier ([`ZeroKempeObstruction.lean`](FourColor/ZeroKempeObstruction.lean)):** Can that 1-cone zero-Kempe shortcut finish the whole Four-Colour Theorem? **Provably NO!** Using an explicit 132-vertex internally 6-connected triangulation (`G132`) and inductive gluing of degree-5 `T_6` tiles (`TileTree`), Lean constructs a non-negative `{0, 1}` **planar ghost** $g_T \in \operatorname{Col}_{\mathbb{Z}}(P_{2K+4})$ that vanishes on $S_0$ yet hides inside the 1-cone span—blocking every possible 1-cone hyperplane below degree 15 (`deg14_zero_kempe_obstruction`). In other words, **Kempe's 2-pairing $V_4$ split ($\theta \in \{1, 2\}$) is mathematically necessary and sharp** for bounded-degree unavoidable sets!
3. **Panel 3 — Trilogy Part III: Sharp 2-Cone Static Collapse ([`TwoConeFarkas.lean`](FourColor/TwoConeFarkas.lean), $w_3 \equiv 0$):** The moment you split $V_4$ into just **two** colour pairings $\theta \in \{1, 2\}$, the exterior count vector $N_{G_{\text{ext}}}$ is trapped inside the intersection of **two Catalan cones simultaneously**:
   $$N_{G_{\text{ext}}} \in \operatorname{Cone}_{\mathbb{N}}(\mathcal{K}_1) \cap \operatorname{Cone}_{\mathbb{N}}(\mathcal{K}_2).$$
   That kills every planar ghost and closes **all `633/633` patches** statically with $w_1 + w_2 = -1$ ($w_3 \equiv 0$)! You can spin and inspect this exact cone geometry live in 3D in [`docs/navigator/three_cone_farkas_3d.html`](docs/navigator/three_cone_farkas_3d.html), and read the full historical & geometric deep dive in [`docs/farkas/README.md`](docs/farkas/README.md) ([web guide](docs/farkas/index.html)).

   > **Why Are They Called "Cones," and How Does Farkas Beat Classical Proofs?**
   > - **Subspace vs. Pointed Cone:** Allowing positive *and* negative multipliers ($c_1 v_1 + c_2 v_2$) sweeps out a flat plane through $0$, whereas allowing **only non-negative multipliers** ($\alpha_Q \ge 0$) flares outward from a sharp tip (**apex**) at $0$ like a spotlight beam—a **polyhedral cone**. Because exterior colouring counts $X = N_{G_{\text{ext}}}$ are never negative and every Kempe pairing $\theta$ groups valid colourings into indivisible $2^K$-corner **Catalan $\theta$-cubes**, $X$ sits simultaneously inside two pointed pyramids $\operatorname{Cone}_{\mathbb{N}}(\mathcal{K}_1) \cap \operatorname{Cone}_{\mathbb{N}}(\mathcal{K}_2)$. (By contrast, Whitney's signed expansion $X = P_r y$ allows $y \in \mathbb{Z}$ of both signs, leaving room for a non-negative **planar ghost** $g_T \ge 0$ to hide inside the 1-cone span!)
   > - **Farkas's 1902 Separating Wall vs. Boolean Loops:** Prior proofs (Appel–Haken 1976, RSST 1997, Gonthier 2008) discarded exterior counts, tracked only boolean (`True`/`False`) ring subsets across all 3 pairings $\theta \in \{1,2,3\}$, inducted over multi-round recolouring loops, and suffered from unphysical boolean "parasitic halos" (`C_merge`, $|X|=4$). Using Gyula Farkas's 1902 separating-hyperplane insight, [`TwoConeFarkas.lean`](FourColor/TwoConeFarkas.lean) compiles the basin into **two static weight vectors $(w_1, w_2)$** ($w_3 \equiv 0$) non-negative on every surviving cube of $\mathcal{K}_1, \mathcal{K}_2$ with $w_1 + w_2 = -1$ outside $S_0$—turning $k$ dynamic rounds into a one-line static contradiction $0 \le (w_1 + w_2) \cdot X = -\sum X_{\text{bad}} < 0$ unifying all `249 D` and `384 C` patches (see [`docs/farkas/README.md`](docs/farkas/README.md)).

4. **Panel 4 — The 60-Line Pure-`Mathlib` Zero-Trust Gate ([`Statements.lean`](FourColor/Statements.lean) → [`Main.lean`](FourColor/Main.lean) → [`Challenge.lean`](Challenge.lean)):** A skeptical referee does **not** need to read any of our custom planar-map library to verify what theorem was proved! [`FourColor/Statements.lean`](FourColor/Statements.lean) is just **60 lines** importing **only untouched upstream `Mathlib`** (`0` local files). It defines a spherical map using high-school Euler's formula **$V + F = E + 2$** (`IsEulerSphereMap`) and states the Four-Colour Theorem, a direct Five-Colour Theorem, and non-vacuity ($K_4$ embeds; $K_5$ and $K_{3,3}$ do not). [`FourColor/Main.lean`](FourColor/Main.lean) proves exact equivalence between $V + F = E + 2$ and $\ker \partial_1 = \operatorname{im} \partial_2$ (`isEulerSphereMap_iff`), discharges all six `Challenge.lean` targets (configured for external checking via [`comparator.json`](comparator.json)), and relies strictly on Lean 4's three standard axioms `[propext, Classical.choice, Quot.sound]` (see [`GUIDE.md`](GUIDE.md)):

```lean
-- Stated in 60 lines of pure upstream Mathlib (FourColor/Statements.lean),
-- proved unconditionally with 0 sorry & 0 native_decide (FourColor/Main.lean):
theorem four_color_euler  : ∀ {V : Type*} [Finite V] (G : SimpleGraph V), IsEulerSphereMap G → G.Colorable 4
theorem four_color_planar : ∀ {V : Type*} [Finite V] (G : SimpleGraph V), IsPlanarEuler G → G.Colorable 4
```

---

## Bonus: Four Even Simpler Ways to State the Whole Theorem

In our companion pure-kernel module [`SimpleEquivalences.lean`](FourColor/SimpleEquivalences.lean) (which imports **zero** 633-configuration or discharging files), we also machine-proved that 4-colouring a spherical map is **100% equivalent** to four remarkably compact statements unified by the tetrahedral symmetry exact sequence $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$:

1. **The 13-Word Two-Team Split (`colorable_four_iff_bipartite_teams`):** *You can always split the dots into two teams (**Land** and **Water**) so that neither team contains an odd-length loop.*
2. **Tait's Even Border Loops (`faceColorable_four_iff_two_even_subgraphs`):** *You can always cover every border of a bridgeless globe map using just **two** sets of closed border loops (even subgraphs)—for example, alternating Red–Blue around disjoint even-length loops plus leftover Green chords.*
3. **Two Face-Even Switch Vectors (`colorable_four_iff_submodule_cover`):** *Inside the $\mathbb{F}_2$-linear subspace of edge sets that cross every face boundary an even number of times (`faceEvenSubspace M`), there are always **two** switch vectors whose union covers every edge of the map.* (Having **one** such vector covering all edges is equivalent to **2-colourability**: every face has even length!)
4. **Heawood's 1898 $\pm 1 \pmod 3$ Triangle Signs (`colorable_four_iff_heawood_zmod3`):** *On any spherical triangulation, you can assign every triangle a spin sign $+1$ or $-1$ (modulo $3$) so that around every single dot, the signs of the triangles meeting at that dot add up to a multiple of $3$!*

---

## Quick Glossary Cheat-Sheet

| Term on the Slides | Plain-English Meaning |
|---|---|
| **Vertex (`v`) & Edge** | A **dot** (country) and a **border line** connecting two neighbouring countries. |
| **`deg(v)` (Degree)** | How many edges touch dot `v` (how many neighbours country `v` has). |
| **Triangulation (`T`, `K₃`)** | A map sliced with chords until every face is a 3-sided triangle (`K₃`). |
| **Internally 6-Connected** | Every dot has `deg(v) ≥ 5` and no short loop of 3, 4, or 5 dots separates inside from outside. |
| **Curvature Charge (`c₀`, `c_final`)** | Starting coin balance `10(6 − deg v)` summing to `+120` across the globe; after sharing coins via 35 rules, some dot *must* stay `> 0`. |
| **633 Configurations** | The 633 small triangle patches (inside rings of `6..14` dots) guaranteed to appear near any positive-charge dot and guaranteed to be removable. |
| **`(0,1)`-Kempe Chain** | A connected cluster of alternating Blue (`0`) and Red (`1`) dots; swapping `0 ↔ 1` across the whole cluster keeps the colouring 100% valid. |
| **`𝔽₂` ("Mod-2 Switch Math")** | Arithmetic with just `0` and `1` where `1 ⊕ 1 = 0`; turns "inside vs. outside a closed loop" into `c = 1` vs. `c = 0` triangle switches. |
| **Catalan Matching (`C_{r-1}`)** | A way for exterior Kempe chains to pair up ring dots around a hole **without any two chains crossing**. |
| **`K3Prog` (`seedK3` / `glueK3` / `forgetVertex`)** | Our 3-instruction triangle language, synthesized in-kernel (`synthDProg` / `synthCProg`) to build all `633` patch interiors and `384` C-quotients directly from a single triangle $K_3$ with zero hardcoded ASTs or atom dictionaries. |
| **`S₀` vs. `S_init` & `InTwoConeBasin`** | `S₀` = ring colourings extendable to the patch interior in `0` swaps; `S_init` = target ring colourings (all colourings for `249 D`, C-quotient colourings for `384 C`); `InTwoConeBasin` = colourings pulled into `S₀` in `≤ k` 2-cone Catalan Kempe steps ($\theta \in \{1, 2\}$). |
| **Sharp 2-Cone Farkas (`w₁ + w₂ = −1, w₃ ≡ 0`)** | Static zero-round geometric certificate compiled from `InTwoConeBasin` (`twoConeBasinFarkasWeight`) across just two Klein $V_4$ Catalan cones, closing all `633` patches uniformly. |
| **Planar Ghost (`g_T`)** | A non-negative `{0, 1}` vector inside the 1-cone linear span $\operatorname{Col}_{\mathbb{Z}}(P_r)$ that vanishes on $S_0$, proving 1-cone linearity cannot eliminate degree $\le 14$ without Kempe pairings. |
| **`IsEulerSphereMap` (`Statements.lean`)** | Pure-`Mathlib` (60-line, `0` local imports) definition of a finite spherical map via Euler's formula $V + F = E + 2$, proved equivalent to `IsPlanar ∧ Connected` in `Main.lean`. |
| **`by decide +kernel`** | Evaluated step-by-step directly inside Lean 4's tiny logical kernel (`0` external C compiler trust, `0` `native_decide`, `0` `sorry`). |
