# A Quiet Evening on the Plateau: Reviewing *four_colour_formal_2026*

**DRAMATIS PERSONAE**

- **GEORGES GONTHIER** — Principal Researcher, INRIA Saclay; architect of SSReflect and Mathematical Components; author of the 2005 Coq formalization of the Four-Colour Theorem and lead architect of the Feit–Thompson Odd Order formalization.

**SETTING**

*Late November, shortly after 19:30. An upper-floor office on the Plateau de Saclay. Outside the tall double-glazed window, fine Île-de-France rain streaks horizontally through the sodium glow of the courtyard lamps. The corridor has gone silent.*

*Inside, only the desk lamp is lit. On the left of the desk: a small white porcelain espresso cup—half empty, long cold—beside a Rhodia `5×5` quadrillé notepad, a fountain pen, and a green-barrelled Staedtler HB pencil resting in the groove of a brass sharpener. Before him, a wide matte monitor split cleanly down the middle: on the left pane, a 40-page PDF (`four_colour_formal_2026.pdf`); on the right, a dark terminal running Emacs with three buffers tiled over `lean/` and `python/`.*

---

## ACT I — First Contact: Carriers, Maps, and Old Ghosts

*Georges scrolls past the title block of the PDF—noticing "Department of Psychology & Neuroscience and Mental Health Institute" with a faint, non-judgmental tilt of his head—and stops on the Abstract (p. 1), then flips forward to Table 1 on page 4.*

*His eyes narrow slightly at two cells in the first row:*

> `Gonthier (2008) [19] | Combinatorial carrier: Hypermap (σ_e, σ_n, σ_f) | Verification: Coq vm (~60k LOC)`

*He reaches for the cold espresso, takes half a sip, winces almost imperceptibly, and sets the cup back onto its saucer with a dry click.*

> *Georges, inside:* "`Coq vm`? In December 2004? Benjamin Grégoire and Xavier Leroy did not integrate `vm_compute` into Coq until version 8.1—nearly two years after `four_color` compiled. Every single chromogram tree in `gtree.v` and `kempetree.v` reduced inside Coq 7.3 and 8.0's pure term reducer, in just over an hour. I wrote three pages in the *Notices* article explaining how lazy `let`-sharing made that work without a bytecode machine. People cite [19] and never read past page 1385."

*He turns to Section 7.3 (p. 33) to check whether Table 1 was merely shorthand. He reads:*

> *"In Coq's 2005 formalization [19], symbolic radix-tree pruning (`gtree.v`) scaled well because Coq's bytecode virtual machine (`vm_compute`) compiles functional tree traversals to native C/OCaml closures."*

*Georges uncaps his fountain pen and writes a single crisp marginal note on the Rhodia pad: **`p.4 Tab 1 & p.33 §7.3 — vm_compute anachronism (Coq 8.0 pure compute, ~1h; Grégoire–Leroy = Coq 8.1, 2006).`** Then he underlines it once and looks back at page 3, where the introduction contrasts "native simple graphs" with "permutation hypermaps $(\sigma_e, \sigma_n, \sigma_f)$."*

> *Georges, inside:* "Very well. Let us see how one defines a planar map on a `SimpleGraph` *without* three dart permutations satisfying $\sigma_e \sigma_n \sigma_f = 1$."

*In the right-hand terminal pane, he opens `FourColor/UnconditionalFourColor.lean` (85 lines), reads lines 48–66 (`sphericalMap_four_color` and `spherical_four_color_fintype`), and follows the import chain straight down to `SimpleGraph/PlaneMap/RotationSystem.lean` and `SimpleGraph/PlaneMap/SphericalMap.lean`.*

*On screen, lines 38–52 of `RotationSystem.lean` appear:*

```lean
structure RotationSystem (G : SimpleGraph V) where
  next : Equiv.Perm G.Dart
  next_fst : ∀ d : G.Dart, (next d).fst = d.fst

def reversal {G : SimpleGraph V} : Equiv.Perm G.Dart :=
  { toFun := SimpleGraph.Dart.symm ... }

def faceNext (R : RotationSystem G) : Equiv.Perm G.Dart :=
  reversal.trans R.next
```

*One of Georges's eyebrows rises two millimetres. A dry, almost affectionate half-smile crosses his face.*

> *Georges, inside:* "Voilà. `G.Dart` is the set of darts; `reversal` is $\sigma_e$, a fixed-point-free involution because `G` is loopless; `R.next` is $\sigma_n$, fixing base vertices; and `faceNext := reversal.trans R.next` is $\sigma_f^{-1}$, so $\sigma_e \circ \sigma_f^{-1} = \sigma_n$. It *is* an Edmonds–Tutte combinatorial map—a plain hypermap whose node cycles are indexed by `V` and whose darts inject into ordered pairs! And look at `spherical_four_color_fintype` in `UnconditionalFourColor.lean:58`: the user does not hand the theorem a planar `SimpleGraph`—the user must hand it `(R : RotationSystem G)` and `(hFills : R.Fills)`. That is an explicit cellular embedding witness, not unembedded graph planarity."

*He jots on the grid pad: **`RotationSystem G = dart-permutation map + SimpleGraph faithfulness + isolated vertices. Top theorem still takes (R, hFills), not unembedded Planar G (no Kuratowski, no Whitney, no Mac Lane unembedded 2-basis -> R construction, no R² patch bridge).`***

*Then he opens `SimpleGraph/PlaneMap/SphericalMap.lean` (lines 43–53) and `SimpleGraph/PlaneMap/EulerSharp.lean` (lines 79–118), expecting boilerplate. Instead, after twenty seconds, his pen stops moving.*

*He reads `SphericalMap.lean:49–53`:*

```lean
def Fills [DecidableEq V] [Fintype G.Dart] [DecidableRel G.Adj]
    (R : RotationSystem G) : Prop :=
  ∀ z : G.CycleSpace, z ∈ R.faceBoundarySpan
```

*And then he scrolls slowly through the forty lines of `euler_sharp_of_fills` in `EulerSharp.lean:79–118`—watching `Module.finrank_quotient_add_finrank`, `SimpleGraph.finrank_cycleSpace_eq`, and a single auxiliary `F'-1` spanning-set argument establish $|E| + 2 \le n + |F|$ over $\mathbb{F}_2$ without connectedness, without non-isolation, without surgical induction on bridges.*

*He switches buffers to `SimpleGraph/PlaneMap/SphericalFiveColor.lean:110–254` (`walkEdgeCoeff` and `alternating_walks_intersect`) and `SimpleGraph/PlaneMap/RingJordan.lean:26–34` (`rotation_arc_separation`). He leans back slightly in his chair, fingers steepled against his chin.*

> *Georges, inside:* "Ah. Now *that* is genuinely well thought out. In 2004 I took the opposite road: I defined `planar m` numerically by Euler's genus formula, because everything in `ssrbool`/`finset` wanted a decidable boolean predicate, and then I paid in blood across `jordan.v` and `patch.v` to prove that genus zero implies the combinatorial Moebius contour property. Here he reverses the implication: he takes vanishing cellular $H_1(\Sigma; \mathbb{F}_2)$—Mac Lane's face-spanning condition—as the definition of `Fills`. Then Kempe-chain separation on alternating walks costs fifty lines via mod-2 dart-multiplicity `walkEdgeCoeff`, without ever extracting a simple cycle from a walk, and Euler's inequality drops out of Mathlib's `Module.finrank` in forty lines—even when the graph is disconnected! That is not rhetoric; that is the right algebraic invariant in the right place."

*He makes a neat star `[★]` in the margin of his pad beside `SphericalMap.Fills` and `EulerSharp.lean`, then adds a smaller corrective note underneath:*

> *Georges, inside:* "Though someone was in a hurry writing Section 2.3: Figure 1A (p. 7) and Theorem 2.1 (p. 10) credit `alternating_walks_intersect` to `FourColorExtension.lean` and state it for arbitrary interleaved indices $0 \le i < k < j < \ell < d$ via simple-subpath extraction $P'$. In reality `alternating_walks_intersect` lives in `SphericalFiveColor.lean:213` for three consecutive spokes `v₁, v₂, v₃` using `walkEdgeCoeff` directly on unpruned walks, while the general four-spoke theorem is `rotation_arc_separation` in `RingJordan.lean:26`. And between his two carriers—inductive `PlaneMap` and homological `SphericalMap`—he proves `SphericalMap.ofPlaneMap` (`SphericalMap.lean:103`), i.e., `PlaneMap ⊆ SphericalMap`, without proving the converse completeness theorem that every connected `SphericalMap` arises from `vertex`/`grow`/`split`. Worth noting cleanly."

---

## ACT II — Simple-Graph Contractions, Classical Choice, and the "Zero Counterexample" Claim

*Georges turns to Section 3 (pp. 12–15) and opens `FourColor/ClassicalPlanarInterface.lean`, `FourColor/Reducibility/ClaimGlue.lean`, `FourColor/Reducibility/CContract.lean`, `FourColor/Reducibility/CGlueMerge.lean`, and `FourColor/Immersion/EmbWitnessToRotOcc.lean`.*

*First, he checks the line count of `ClassicalPlanarInterface.lean`.*

> *Georges, inside:* "Page 4 says `ClassicalPlanarInterface.lean, 24 lines`. The file in front of me has 73 lines—and its own header comment on line 9 says `18,035 LOC` while `verify_standalone.py` counts `18,129 LOC` across the 61 classical modules. Small fossils from earlier drafts, but a referee checks the stratigraphy."

*Next, he reads `CContract.lean` (822 lines) and `CGlueMerge.lean` (229 lines) carefully, tracing how multi-edge C-reducible contractions work when parallel edges and self-loops are forbidden by the `SimpleGraph` type.*

*He pauses at `Sweep2` in `CContract.lean:188–250` and `NoClassChord` / `RingCoh` / `RingD1` in `CGlueMerge.lean:84–225`, nodding slowly.*

> *Georges, inside:* "I wondered how he avoided cheating on C-reducibility. In a hypermap, contracting a cluster of interior edges is local dart surgery—parallel edges and digons are harmless intermediate states, and Birkhoff's internal 5-connectedness kills loops at the end. On `SimpleGraph`, contracting even one edge of a triangle merges two neighbours into a double edge if you aren't careful, and completing faces by triangulating the interior creates new chords that weren't in the configuration! Deleting non-contracted interior edges first via `eraseEdge`—which preserves `Fills` cleanly—and routing identification paths through facial `splitMap` chords inside merged faces (`Sweep2`), while splitting C-configurations into `333 CF` (forests) and `51 CM` (merged ring vertices) guarded by `Internally6` (`NoShortSep`), is honest geometric work. Same for `walkRightPure` and `outerApex_walkRightPure` in `EmbWitnessToRotOcc.lean:191–314`: when two spokes of a 2-ball share a degree-5 outer apex, the third ring can pinch back onto $B_2(v_0)$. Catching that in the immersion witness rather than hand-waving local-to-global embeddings deserves real credit."

*Then his gaze lands on the bolded refrain repeated across the Abstract (p. 1), Section 1.2 (p. 3), Table 2 (p. 6), Section 3 (p. 12), and Section 6 (p. 29):*

> *"the entire codebase contains zero `MinimalCounterexample` definitions or indirect counterexample contradictions ... establishing the theorem by forward strong induction on vertex count."*

*Georges picks up the green Staedtler pencil, places it into the brass sharpener over the wastebasket, and gives it two slow, deliberate turns. Cedar shavings curl onto the paper below.*

*He opens `SimpleGraph/PlaneMap/MinimalFrame.lean:18–23` and `FourColor/Reducibility/ClaimGlue.lean:52–70`, then runs a quick `grep` across `lean/` in his head—confirming the counts from his terminal buffer: **75 occurrences of `by_contra`**, **15 occurrences of `Classical.choose`**, **119 `noncomputable` declarations**, and top-level reliance on `[propext, Classical.choice, Quot.sound]`.*

*He stares at lines 52–60 of `ClaimGlue.lean`:*

```lean
theorem noSep_or_colorable {n : ℕ} (T : Triangulation n)
    (hSmall : SmallerColorable T) :
    NoSep T ∨ Nonempty (T.toSphericalMap.G.Coloring (Fin 4)) := by
  by_cases hns : NoSep T
  · exact Or.inl hns
  · right
    simp only [NoSep, not_forall] at hns
    rcases hns with ⟨k, hk3, hk5, C, hC, hSep⟩
    ...
```

> *Georges, inside:* "Come now. Let us be serious. Writing `SmallerColorable T → Colorable T` instead of `MinimalCounterexample T → False` is contraposition! And look at `noSep_or_colorable`: `by_cases hns : NoSep T`, followed by classical `not_forall` (`¬∀x, P x ⊢ ∃x, ¬P x`) over undecidable propositions, plus `by_contra hAll` in `SphericalKirchhoffKarp.lean:70` to conjure a positive-charge vertex, plus `by_contra` in `SphericalCompletion.lean:88` to triangulate! Because everything sits inside `Prop` (`Nonempty (G.Coloring (Fin 4))`) above `Classical.choice`, you cannot run `sphericalMap_four_color` on the icosahedron and extract an explicit 4-colouring inside Lean! In 2005, `four_color_finite` in Coq used **zero classical axioms**—`Print Assumptions` returned `Closed under the global context`—because every decidable case split on finite graphs was constructive in `ssrbool`. Repackaging classical excluded middle as 'forward strong induction with zero minimal counterexamples' is a pleasant expository device—especially `SmallerColorable` for handling the `n → n+1` star surgery in `Sep5Star.lean`, and the pedagogical `RedTree` in `K3RewriteSystem.lean`—but mathematically and constructively it is classical indirect proof in positive clothing. I will say so plainly."

---

## ACT III — The Single-$K_3$ Claim, 79 Prime Tangles, and 246 Megabytes of Hexadecimal

*Georges turns to Section 4 (pp. 15–22): "Single-Triangle Chromatic Tangles." He opens `FourColor/SingleRuleK3.lean` (1,291 lines), `FourColor/Tangles/K3SynthExec.lean` (2,358 lines), `FourColor/Tangles/K3SynthDict79.lean` (4,339 lines), and `FourColor/Tangles/FastTangleRegistry633.lean` (682 lines).*

*First, he inspects the 4-pole boundary-tangle decomposition itself: slicing 621 configurations into linear chains of 4-pole transfer operators and 6 into bowties over a shared dictionary of 79 prime atoms (`dict79Exec`). He traces `tangleCompose` and `evalLinearWord`.*

> *Georges, inside:* "Factoring configuration interiors across 2-chords of the outer ring—treating each piece as a relational transfer operator on boundary colourings—is genuinely nice combinatorics. In RSST and in my `cfreducible.v`, each of the 633 configurations is compiled as its own tree-shaped syntax presentation from scratch; sharing 79 canonical 4-pole atoms across 627 interiors makes the common sub-architecture of the RSST catalogue visible. That part has real mathematical substance."

*Then he scrolls up to `SingleRuleK3.lean:206–215` (`K3Prog`: `seedK3`, `glueK3`, `forgetVertex`) and lines 318–340 (`spokeGadget`), comparing them against the sweeping claim in the Abstract and Section 4.1 (pp. 15–16) that "every reducible interior is chromatically generated from a single root triangle $K_3$."*

*He reads `spokeGadget` on lines 335–340 of `SingleRuleK3.lean`:*

```lean
def spokeGadget (p : K3Prog) (a b w z : ℕ) : K3Prog :=
  .forgetVertex (.glueK3 (.glueK3 p a b z) z b w) z
```

*Georges laughs—a brief, quiet puff of air through his nose—and taps the eraser end of his pencil twice against the desk.*

> *Georges, inside:* "Of course! Look at what `spokeGadget` is doing over a 4-element palette: given *any* edge $\{a,b\}$ already present in the graph, glue a synthetic non-planar vertex $z \ge 1000$ to $\{a,b\}$, glue $\{z,b,w\}$ on $\{z,b\}$, and project out $z$ (`forgetVertex ... z`). Because $\{a,b\}$ already uses two distinct colours from `Fin 4`, there are two colours left for $z$, so $\exists c(z) \in \mathrm{Fin}\,4,\; c(z) \neq c(a) \wedge c(z) \neq c(b) \wedge c(z) \neq c(w)$ holds *if and only if* $c(w) \neq c(b)$ (wait—check the indices: `.glueK3 p a b z` forces $z \notin \{c(a), c(b)\}$, and `.glueK3 _ z b w` forces $w \neq z$ and $w \neq b$; since $|\mathrm{Fin}\,4 \setminus \{c(a), c(b)\}| = 2$, there exists $c(z) \notin \{c(a), c(b), c(w)\}$ for *every* $c(w) \neq c(b)$!). That defines the binary disequality relation $\neq$ primitive-positively from the ternary all-distinct relation of $K_3$! Once you have binary $\neq$ via existential quantification over dummy vertices $z \ge 1000$, `K3Prog` can express the 4-colouring relation of *any* connected graph containing one triangle—including $K_5$! That is not a planar-triangulation theorem about RSST configurations; it is trivial primitive-positive CSP expressivity over a 4-element domain!"

*He runs a quick count over `K3SynthExec.lean` and `FastTangleRegistry633.lean` in his terminal to see how heavily `spokeGadget` is actually used, and checks the numbers against Section 4.1 (p. 16).*

> *Georges, inside:* "Aha. Look at the numbers:
> 1. Page 16 claims `spokeGadget` is *'invoked 52 times across 35 programs: 17 times to encode genuine open-boundary hinge spokes ... and 35 times when the greedy triangle-ear compiler peels an interior spoke'*. In `K3SynthExec.lean`, synthetic vertices `1000`/`1001` are forgotten **54 times across 52 programs**—`M_18` (lines 649–650) and `M_19` (lines 680–681) each invoke two gadgets, and `M_40`, `M_41` also use them! Whoever wrote the prose added $17 + 35 = 52$, confused the 35 peeled spokes with '35 programs', and forgot to update after expanding the dictionary from 74 to 79 (the stale header `72 Base + 2 Derived = 74` is still sitting on line 160 of `K3SynthExec.lean`!). So two-thirds of the 79 prime atoms (52/79) rely on synthetic non-planar helper vertices!
> 2. And what about the 6 single-hub wheels—configurations `11, 20, 99, 104, 108, 240` in `FastTangleRegistry633.lean`? They call `mkPureWheelDEntry` (`PureTangleSoundness.lean:9171–9179`), which evaluates `wheelRingValidMask` directly and **never touches `dict79Exec` or `seedK3` at all** in the main proof cone!"

*Now Georges opens `referee_kit/TriTrieBench.lean` (493 lines), `FourColor/Tangles/PureTangleKempe.lean` (4,084 lines), and `FourColor/Tangles/PureCerts35.lean`. He checks the line count of `PureCerts35.lean`—137 lines—and then glances at the byte size in `dired`: **`9,488,326` bytes**.*

*Georges stops dead. He blinks once, types a one-line shell summation over `FourColor/Tangles/PureCerts*.lean`, and watches the total print on his dark screen:*

```text
PureCerts00..63: 64 files, ~6,500 lines, 245,959,132 bytes (234.56 MiB), 61,494 `0x` hex literals.
Total .lean codebase: 260,779,250 bytes (248.70 MiB).
```

*He opens `PureCerts35.lean` at line 13 (`private def snap_612_0 : NTree := ...`), watching solid walls of 4,096-digit hexadecimal `Nat` literals fill the buffer, and jumps to lines 115–135 (`KempeChunkChain.step 5 snap_612_3.eval snap_612_4 ... by decide +kernel`).*

*This time Georges leans all the way back, removes his glasses, polishes them slowly with the corner of a handkerchief, and puts them back on.*

> *Georges, inside:* "Well, well, well. Let us savour the full irony of this.
> Throughout the manuscript, the size of the formalization is quoted in *lines of code*—`95,085 LOC`, with `34,308 LOC` of certificate data—and Section 8.4 (p. 36) proudly notes `(0 hex strings)` for the discharging search, while Section 7.3 (p. 33) extols Lean 4's 'minimal (~8,000 lines without a bytecode VM)' C++ kernel TCB!
> Meanwhile:
> First, `PureCerts00..63` packs **246 megabytes**—94.3% of the entire repository—into ~6,500 lines by putting 70 kilobytes of hexadecimal per line! My entire 2005 Coq formalization, all `.v` files combined, was under 2.5 megabytes of plain ASCII text with zero intermediate state snapshots.
> Second, *why* are there 246 megabytes of `snap_c_k` hex trees? Because at ring size $r=14$, even Lean 4's C++ kernel **wired to `libgmp`**—which is >70,000 lines of hand-tuned C and architecture-specific assembly sitting squarely inside the TCB whenever `decide +kernel` evaluates `Nat.land`, `Nat.lor`, `Nat.xor`, and `Nat.shiftLeft`!—cannot execute 115 Kempe rounds of configuration 612 in one reduction without blowing memory or heartbeats! So Python precomputes the intermediate bitset after every 5 rounds (`snap_612_0` through `snap_612_22`), serializes 9.5 megabytes of hex literals into a 137-line Lean file, and asks `decide +kernel` + `libgmp` to check each 5-round transition step!
> Mind you—and I must be scrupulously fair here—stepwise verification of untrusted intermediate invariants (`KempeChunkChain.step`) *is* completely logically sound! The kernel verifies initial containment, every 5-round closure step, and target reachability; Python is *not* trusted. And the trick in `TriTrieBench.lean:160–187` (`dup2` to stop Lean's eager $\zeta$-substitution from duplicating recursion branches) and `attribute [local irreducible]` in `VerifiedRot633.lean:36` (our old `nosimpl` / `locked` from SSReflect!) show real mastery of kernel reduction mechanics.
> What is wrong in Section 7.3 is the diagnosis of *why* `TriTrieBench` blew up to $>1,000$ extrapolated CPU-hours while `gtree.v` took one hour in Coq 8.0's pure reducer! Look at `TriTrieBench.foldSurvivingS1` (`TriTrieBench.lean:369–399`): in every Kempe round, for each colour pair, it *regenerates all Catalan chromograms from scratch* (`genCgS1`) and scans the surviving colouring trie! In `kempetree.v` (`ctree_restrict`), we maintained **two coupled tries simultaneously**—a ternary trie of surviving colourings (`gtree`) *and* a quaternary trie of active chromograms (`ctree`)—pruning dead chromogram subtrees dynamically across rounds inside Coq's lazy Krivine machine! Comparing a one-sided trie that re-enumerates Catalan words every round in a non-sharing reducer against `gtree.v`/`kempetree.v` and blaming the difference on a non-existent `vm_compute` misses both the data structure and the reduction strategy."

*He writes six dense, crystal-clear lines on his Rhodia pad, double-checking every line number.*

---

## ACT IV — Kirchhoff–Karp Discharging, Mutex Cliques, and Final Verification

*The rain outside has eased to a steady drip along the window ledge. Georges turns to Section 5 (pp. 23–28) and opens `FourColor/Discharging/SphericalKirchhoffKarp.lean` (137 lines), `FourColor/Discharging/DischargingData633.lean` (775 lines), `FourColor/Discharging/DampedB2Core.lean` (935 lines), `FourColor/Discharging/DampedB2Soundness.lean` (7,221 lines), and `referee_kit/SkepticalAudit.lean` (719 lines).*

*He reads `SphericalKirchhoffKarp.lean` from top to bottom—especially lines 91–126 (`cpVal_le_six`), where `omega` disposes of every degree $d \ge 15$ in three lines because all 66 directed rule instances have strictly positive weight ($w_r \in \{1,2\}$ at scale $M = 10$), sender degree $\le 8$, and 5-gram local max-SAT ceiling $\le 6$ (`KarpPure66.lean`). Then he inspects `buildMutexCliques` in `DampedB2Core.lean:126–139` and the dihedral gauge-checkpoint pruning in `DampedB2Soundness.lean`.*

*He nods—three slow, decisive nods of genuine professional respect.*

> *Georges, inside:* "Now *this* Layer 4B is very clean work. Let us distinguish clearly what is new from what comes from RSST. Look at Table 4 in Appendix A (`schemas35`): 3 schemas on sender degree 5, 6 on degree 6, 20 on degree 7, 6 on degree 8—sender cutoff $d \le 8$, scale $M=10$, total 35 schemas. Compare RSST's 32 rules: 2 on degree 5, 6 on degree 6, 18 on degree 7, 6 on degree 8—the exact same sender cutoff $d \le 8$! He should cite and compare RSST's 32 rules explicitly instead of presenting `schemas35` as if materialized purely out of an LP solver from thin air.
> *However*, splitting the few signed/compound conditions so that *every* rule weight is strictly positive, collapsing Karp's cycle-mean potential to $\Phi \equiv 0$ (`cp3Gram <= 6`) so $10(6-d) + 6d = 60 - 4d < 0$ kills $d \ge 15$ by pure `omega` without RSST's hubcap machinery (`hubcap.v` / `part.v`), and replacing degree-by-degree bespoke scripts with a uniform `[5,9]^{5d}` branch-and-bound verifier pruned by `buildMutexCliques` and 6,245 dihedral gauge checkpoints (`Damped*.lean` is only 9.70 MiB total, genuinely `0` hex strings!)—that is a substantial, elegant engineering and proof-architectural simplification."

*Finally, he opens `referee_kit/SkepticalAudit.lean` (lines 441–641) and `python/verify_standalone.py` (1,867 lines), checking the output of the four-stage standalone Python verifier in his terminal buffer (`[1/4] PASS`, `[2/4] PASS`, `[3/4] PASS`, `[4/4] PASS`) and scanning the companion files `BookShowcase.lean`, `K3RewriteSystem.lean`, and `SimpleEquivalences.lean`.*

> *Georges, inside:* "And I do appreciate `SkepticalAudit.lean`. Proving `k5TorusRotation_not_fills` (`SkepticalAudit.lean:598–641`) directly via a meridian functional without invoking the Four-Colour Theorem itself shows the author asked the right skeptical question: *could `R.Fills` be vacuously false or accidentally trivial?* And shipping a zero-dependency Python script (`verify_standalone.py`) that independently re-executes all 79 `K3Prog` syntheses, all 633 Kempe closures, the 3,125 5-gram ceiling, and all 39,235 2-ball discharging link words is first-rate scientific hygiene. Notice also why Section 7.1 says `219 files (97,214 lines)` while the directory has `222 files (98,634 lines)`: the three companion files added in Section 7.2 (`BookShowcase.lean` 573 + `K3RewriteSystem.lean` 203 + `SimpleEquivalences.lean` 644 = 1,420 lines) were written after the audit count was frozen ($219 + 3 = 222$, $97{,}214 + 1{,}420 = 98{,}634$)."

*Georges glances at the clock on the wall: 22:40. He sets the cold espresso cup aside, pulls a fresh buffer (`review_gonthier.md`) onto the right half of his screen, rests his wrists lightly on the edge of the keyboard, and translates three hours of unsparing forensic notes into measured, courteous, surgical prose.*

> *Georges, inside:* "Give full credit to the homological `Fills` architecture, the loopless simple-graph contraction and 2-ball immersion geometry, the 79-tangle 4-pole factorization, the positive-weight Kirchhoff–Karp hub elimination, and the zero-`native_decide` verification discipline. And then dismantle—politely, line by line, without a single wasted adjective—every historical inaccuracy about Coq's reducer, every rhetorical overstatement about hypermaps, constructivity, and 'single-$K_3$ generation', and the 246-megabyte hexadecimal elephant hiding inside `95,085 lines`."

*He begins to type.*

---

# Referee Report

**Manuscript:** *A Formal Proof of the Four-Colour Theorem on Simple Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging*  
**Author:** Kyle Elliott Mathewson  
**Accompanying Artefact:** Lean 4 formalization (`222` `.lean` files, `98,634` lines, `260.8 MB`) and Python verification/generation suite (`4` scripts, `6,500` lines)

---

## 1. Summary and Overall Evaluation

This manuscript presents the first complete machine-checked proof of the Four-Colour Theorem in Lean 4, working on Mathlib's `SimpleGraph V` equipped with a combinatorial rotation system satisfying Mac Lane's cellular $\mathbb{F}_2$ cycle-space spanning condition (`RotationSystem.Fills`). All 215 Lean modules in the active dependency cone of `UnconditionalFourColor.lean` are verified without `sorry`, custom axioms, `unsafe` declarations, or `native_decide` compiler trust (`decide +kernel` throughout), cleanly factored across a single deductive interface (`FourColor/ClassicalPlanarInterface.lean`). I also independently ran the accompanying zero-dependency Python cross-verifier (`verify_standalone.py`) against the Lean source tree, confirming the AST/cone audit, all 79 prime tangle syntheses, all 633 RSST configuration reductions (`249 D + 333 CF + 51 CM`), the 3,125 5-gram cycle-mean bound, and all 39,235 2-ball discharging link words.

**This is a substantial, serious, and genuinely impressive piece of formal mathematics and proof engineering.** Several architectural choices—most notably taking vanishing cellular first homology $H_1(\Sigma(G,R); \mathbb{F}_2) = 0$ as the primary planarity predicate, carrying out C-reducible contractions and 2-ball configuration immersions directly on loopless simple graphs without multigraph intermediates, factoring 627 of the 633 RSST configuration interiors across 2-pole cuts into 79 prime 4-pole transfer operators, and eliminating degree $\ge 15$ hubs and bespoke hubcap scripts via strictly positive discharging weights ($\Phi \equiv 0$) and mutex-clique/gauge-checkpoint branch-and-bound—are real contributions that advance the state of the art of mechanized graph theory.

At the same time, **the manuscript suffers from several significant conceptual overclaims, historical inaccuracies regarding the 2005 Coq formalization [19] and trusted-computing-base (TCB) trade-offs, and concrete discrepancies between the prose and the Lean source code.** None of these issues impugns the logical soundness of the formal proof, which is solid; however, all of them require candid revision before publication so that the mathematical and computational claims match what the code actually proves and executes.

Below I detail first what the formalization genuinely achieves (Section 2), then five major architectural, historical, and TCB revisions required in the exposition (Section 3), and finally a line-by-line list of manuscript-vs.-code discrepancies (Section 4).

---

## 2. Genuine Contributions Worth Highlighting

1. **Cellular $\mathbb{F}_2$ Homology (`RotationSystem.Fills`) as Primary Spherical Invariant (`SphericalMap.lean`, `EulerSharp.lean`, `SphericalFiveColor.lean`).**  
   In my 2005 Coq development [19], planarity of a hypermap was defined numerically via the Euler-characteristic equation (`genus m == 0`), which made decidability immediate in `ssrbool` at the cost of a long combinatorial proof (`jordan.v`, `patch.v`) to recover the Moebius/Jordan contour property. Reversing that arrow in `SimpleGraph/PlaneMap/SphericalMap.lean:49–53`—defining `R.Fills` directly by `∀ z : G.CycleSpace, z ∈ R.faceBoundarySpan`—pays remarkable dividends:
   - Kempe-chain separation on alternating walks (`alternating_walks_intersect`, `SphericalFiveColor.lean:213–254`, and `rotation_arc_separation`, `RingJordan.lean:26–34`) follows directly from mod-2 walk-edge multiplicity (`walkEdgeCoeff`, `SphericalFiveColor.lean:110–117`) without even needing to prune walks to simple cycles.
   - Edge deletion preserves `Fills` cleanly (`SphericalDelete.lean`), avoiding connected-component surgery.
   - The sharp Euler inequality $|E| + 2 \le n + |F|$ (`euler_sharp_of_fills`, `EulerSharp.lean:79–118`) is proved in 40 lines of linear algebra (`Module.finrank_quotient_add_finrank` + `SimpleGraph.finrank_cycleSpace_eq`) without connectedness or non-isolation hypotheses.

2. **Honest Simple-Graph Geometry for C-Contractions and 2-Ball Immersions (`CContract.lean`, `CGlueMerge.lean`, `EmbWitnessToRotOcc.lean`).**  
   Forcing every intermediate graph to remain a loopless, parallel-edge-free `SimpleGraph` removes conveniences that hypermaps take for granted. Two pieces of formal geometry stand out:
   - In `FourColor/Reducibility/CContract.lean:188–250, 665–750` and `CGlueMerge.lean:84–225`, multi-edge contractions avoid premature facial triangulation (which could introduce forbidden chords) by deleting non-contracted interior edges (`eraseEdge`) and routing identification sweeps (`Sweep2`) through facial `splitMap` chords, while partitioning C-reducibility into `333 CF` (contraction forests) and `51 CM` (merged-ring contractions) guarded by `NoClassChord` and internal 6-connectedness (`Internally6`).
   - In `FourColor/Immersion/EmbWitnessPure.lean:34–39` and `EmbWitnessToRotOcc.lean:191–314` (`walkRightPure` / `outerApex_walkRightPure`), the formalization catches and resolves a genuine geometric subtlety: when two spokes of $B_2(v_0)$ share a degree-5 outer apex, facial triangles in $B_3(v_0)$ can pinch back onto $B_2(v_0)$ rather than extending freely into the exterior.

3. **4-Pole Pathwidth Factorization (`79` Prime Tangles) and Zero-Potential Discharging (`SphericalKirchhoffKarp.lean`, `DampedB2Core.lean`).**  
   Decomposing `621` RSST interiors into linear chains and `6` into bowties over a canonical dictionary of `79` 4-pole boundary-tangle transfer operators (`FastTangleData633.lean`, `K3SynthDict79.lean`) uncovers shared combinatorial sub-structure across the RSST catalogue that per-configuration syntax trees leave implicit. On the discharging side, splitting rules into `35` strictly positive mirror-paired schemas (`R = 66` at scale $M = 10$, sender cutoff $d \le 8$) collapses Karp's cycle-mean potential to $\Phi \equiv 0$, bounds incoming flow by `6 * d` via a single 3,125-case 5-gram check (`KarpPure66.lean`), eliminates all $d \ge 15$ vertices in three lines of `omega` (`cpVal_le_six`, `SphericalKirchhoffKarp.lean:91–126`), and replaces RSST's hubcap apparatus with a uniform single-root branch-and-bound search pruned by pairwise mutex cliques (`buildMutexCliques`, `DampedB2Core.lean:126–139`) and 6,245 dihedral gauge checkpoints.

4. **Auditability (`ClassicalPlanarInterface.lean`, `SkepticalAudit.lean`, `verify_standalone.py`).**  
   Isolating the classical planar reduction engine behind a single crystal-clear record (`PlanarReductionSystem`, `ClassicalPlanarInterface.lean:22–53`), proving non-vacuity and negative controls such as `no_sphericalMap_K33` (`SkepticalAudit.lean:441–523`) and the non-circular meridian refutation `k5TorusRotation_not_fills` (`SkepticalAudit.lean:598–641`), and providing an independent zero-dependency Python verifier (`verify_standalone.py`) set a high standard for referee transparency.

---

## 3. Major Architectural, Historical, and TCB Revisions Required

### 3.1 `RotationSystem G` *Is* a Dart-Permutation Map, and What Specification Boundary Remains
Throughout the Abstract, Section 1.2 (p. 3), Table 1 (p. 4), and Section 8 (p. 35), the manuscript claims to "replace permutation hypermaps $(\sigma_e, \sigma_n, \sigma_f)$" with a "native simple-graph formulation." Looking at `SimpleGraph/PlaneMap/RotationSystem.lean:38–66`:
- `G.Dart` is the finite type of oriented edges;
- `reversal : Equiv.Perm G.Dart` (`Dart.symm`, line 45) is a fixed-point-free involution $\sigma_e$;
- `R.next : Equiv.Perm G.Dart` (line 39) is the vertex rotation $\sigma_n$;
- `R.faceNext := reversal.trans R.next` (lines 51–52) is $\sigma_f^{-1}$, satisfying $\sigma_e \circ \sigma_f^{-1} = \sigma_n$ identically!

Thus `RotationSystem G` **is** a classical Edmonds–Tutte dart-permutation map (a plain hypermap) coupled to `G.Adj` (enforcing simplicity of the underlying 1-skeleton and permitting isolated vertices). While enforcing simplicity on `G` at every surgical step is a genuine achievement (Section 2.2 above), the manuscript must be much more accurate about what the top-level theorems require:
1. **Explicit embedding input vs. unembedded planarity:** The flagship theorems `sphericalMap_four_color` and `spherical_four_color_fintype` (`UnconditionalFourColor.lean:48–66`) do **not** take an unembedded graph `G : SimpleGraph V` satisfying a graph-theoretic planarity predicate (`Planar G`, Kuratowski minor exclusion, or Mac Lane's *actual* 1937 unembedded theorem, which constructs a rotation system *from* an abstract 2-basis of `G.CycleSpace`!). Instead, the caller must explicitly supply the cellular embedding `(R : RotationSystem G)` together with `(hFills : R.Fills)`. Calling `R.Fills` "Mac Lane's algebraic planarity criterion" (pp. 1, 8, 33) conflates Mac Lane's unembedded 2-basis characterization of planar graphs with vanishing cellular $H_1(\Sigma(G,R); \mathbb{F}_2)$ of an *already embedded* combinatorial map $(G, R)$.
2. **Incomplete bridge between `PlaneMap` and `SphericalMap`:** Between the formalization's two internal planar carriers, `SphericalMap.ofPlaneMap` (`SphericalMap.lean:103–109`) proves `PlaneMap ⊆ SphericalMap`, giving `planeMap_four_color` (`UnconditionalFourColor.lean:70–72`), and `SimpleEquivalences.lean` connects `SphericalMap` to face-bounded 2-cell complexes and genus-zero connected maps. However, the converse completeness theorem—that every connected `SphericalMap` can be constructed inductively by `PlaneMap.vertex`/`grow`/`split`—is not proved.
3. **Comparison with Coq 2005 topological bridge:** Table 1 (p. 4) characterizes [19] simply as "Hypermap $(\sigma_e, \sigma_n, \sigma_f)$", omitting that the 2005 Coq proof *also* formalized the topological bridge from planar maps of open rectilinear regions in $\mathbb{R}^2$ (`real_model` / `four_color` in [19, pp. 1384–1385]) down to combinatorial hypermaps, whereas continuous $\mathbb{R}^2$ topology lies outside the present Lean development (as noted late in Section 7.4, p. 33). Table 1 and Section 1 should state this symmetrically.

### 3.2 Historical Mischaracterization of Coq's Reducer (`vm_compute`), `TriTrie`, and the `libgmp` + 246 MB Hexadecimal TCB
Three closely related claims in Table 1 (p. 4), Section 4.4 (pp. 20–21), Section 7.3 (pp. 32–33), and Section 8.4 (p. 36) require correction:

1. **Coq 2005 did *not* use `vm_compute`.**  
   Table 1 (`Coq vm (~60k LOC)`) and Section 7.3 (p. 33) state that my 2005 formalization scaled because Coq's bytecode virtual machine (`vm_compute`) compiled `gtree.v` to native C/OCaml closures. **This is historically false.** My formal proof was completed in December 2004 under Coq 7.3.1 / 8.0, *before* Grégoire and Leroy's `vm_compute` entered Coq 8.1 (2006). As explicitly described in [19, pp. 1388–1390], all 633 reducibility computations ran inside Coq's **pure term-reduction kernel (`compute`)** in roughly one hour.
2. **Why `gtree.v` took ~1 hour in Coq's pure reducer whereas `TriTrieBench.lean` extrapolates to $>1,000$ hours.**  
   Section 7.3 attributes `TriTrieBench.lean`'s slowdown entirely to Lean's lack of a VM and eager $\zeta$-substitution (cleverly mitigated for $S_3$ normalization via `dup2` in `TriTrieBench.lean:160–187`). Inspection of `TriTrieBench.foldSurvivingS1` (`TriTrieBench.lean:369–399`) reveals a deeper algorithmic difference: in every Kempe round and for every colour pair, `TriTrieBench` **re-enumerates all Catalan signed chromograms from scratch** (`genCgS1`) against the surviving colouring trie! In `kempetree.v` (`ctree_restrict`), we maintained **dual coupled radix tries**—a ternary trie of surviving colourings (`gtree`) *and* a quaternary trie of active chromograms (`ctree`)—pruning dead chromogram branches across rounds inside Coq's lazy Krivine call-by-need machine (which also preserves `let`-sharing natively). Section 7.3 should accurately distinguish these two effects.
3. **The `libgmp` TCB and the unmentioned 246 MB hexadecimal snapshot footprint (`PureCerts00..63`).**  
   - Section 7.3 (p. 33) praises Lean 4's C++ kernel TCB as "minimal (~8,000 lines without a bytecode VM)." Yet `PureTangleKempe` achieves its speed because Lean 4's kernel overrides arbitrary-precision `Nat` arithmetic and bitwise primitives (`Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`) with **GNU MP (`libgmp`)**—over **70,000 lines of C and architecture-specific assembly** inside the effective TCB! Relying on `libgmp` is a completely reasonable engineering choice, far safer than `native_decide` + `clang`, and the manuscript acknowledges hardware-accelerated `Nat` in Section 4.4 (p. 20); however, claiming an "~8,000-line" TCB in Section 7.3 while leaning heavily on `libgmp` bitwise bignums is inconsistent.
   - More strikingly, quoting repository size solely in *lines of code* (`95,085 LOC`, with `34,308 LOC` for 130 data modules, p. 30) and writing `(0 hex strings)` in Section 8.4 (p. 36, true only for Layer 4B `Damped*.lean` at `9.70 MiB`) obscures the actual physical size of Layer 4A's certificates: **`FourColor/Tangles/PureCerts00..63.lean` comprises `245,959,132` bytes (`246.0 MB` / `234.56 MiB`)—94.3% of the entire `260.8 MB` Lean source tree—containing `61,494` multi-thousand-digit `0x...` hexadecimal `NTree` literals across 29 chunked shard files** (e.g., `PureCerts35.lean` has just `137` lines, yet weighs **`9.49 MB`**—nearly `70 KB` per line—encoding 23 5-round checkpoint snapshots `snap_612_0..snap_612_22` for configuration `612`!).  
   - To be completely clear: **checking externally precomputed 5-round Kempe snapshots via `KempeChunkChain.step` (`PureCerts35.lean:115–135`) is 100% logically sound**—the kernel verifies every transition without trusting Python. Nevertheless, the paper *must* report the **246 MB** source footprint transparently alongside the line counts, and acknowledge the computational contrast: whereas Coq 8.0's pure reducer computed all 633 closures end-to-end from initial state inside `< 2.5 MB` of total `.v` source with zero intermediate snapshots, Lean 4's pure reducer (even with `libgmp`) required **246 MB of externally precomputed Kempe checkpoints** to bring $r = 13, 14$ configurations within kernel memory and heartbeat limits.

### 3.3 Classical Axioms vs. Constructivity and the "Zero Minimal Counterexample" Rhetoric
The Abstract (p. 1), Section 1.2 (p. 3), Table 2 (p. 6), Section 3 (p. 12), and Section 6 (p. 29) repeatedly emphasize that the codebase contains "zero `MinimalCounterexample` definitions or indirect counterexample contradictions," presenting the proof as a "forward strong induction" in contrast to Birkhoff/RSST.

1. **Syntactic contraposition under `Classical.choice`:** Defining `SmallerColorable T` (`MinimalFrame.lean:18–23`, `ClaimGlue.lean:30–32`) and proving `SmallerColorable T → Colorable T` rather than `MinimalCounterexample T → False` is a clean way to organize strong induction—particularly when `Sep5Star.lean` maps a size-$m$ side to `m + 1 < n`—and `K3RewriteSystem.lean` provides a nice structural reduction tree (`RedTree`) once embeddings are given. However, **logically it is classical contraposition, not a constructive or contradiction-free proof**:
   - The Lean codebase contains **75 occurrences of `by_contra`**, **15 occurrences of `Classical.choose`**, and **119 `noncomputable` declarations** (`macro "dne"` is even defined on line 20 of `CContract.lean`).
   - Crucially, `ClaimGlue.noSep_or_colorable` and `noShortSep_or_colorable` (`ClaimGlue.lean:52–70`) split via classical excluded middle (`by_cases hns : NoSep T`) and apply classical `not_forall` (`¬∀ ⊢ ∃`) over undecidable propositions to extract separating cycles non-constructively; `SphericalKirchhoffKarp.exists_pos_netCharge_of_zero_potential` (`SphericalKirchhoffKarp.lean:70`) extracts the positive-charge vertex by `by_contra hAll`; and `SphericalCompletion.lean:88, 99` triangulates via `by_contra`.
2. **Comparison with Coq 2005 constructivity:** Because `sphericalMap_four_color` targets `Prop` (`Nonempty (M.G.Coloring (Fin 4))`) and depends on `[propext, Classical.choice, Quot.sound]`, Lean cannot execute it to compute a 4-colouring of a concrete planar graph. By contrast, `four_color_finite` in my 2005 Coq proof was **100% axiom-free (`Closed under the global context`) and constructive** over finite hypermaps. The manuscript should drop the claim of avoiding "indirect contradictions" and state explicitly that Layers 1–3 rely on `Classical.choice` (`propext`, `Quot.sound`), whereas Layers 4A–4B are decidable/constructive.

### 3.4 "Single Root Triangle $K_3$" vs. Primitive-Positive CSP Variable Elimination (`SingleRuleK3.lean`)
The title, Abstract, and Section 4.1 (pp. 15–16) claim that "every reducible interior is chromatically generated from a single root triangle $K_3$" via `K3Prog` (`seedK3`, `glueK3`, `forgetVertex`). Two facts in the code show that this phrasing overstates a standard relational-algebra phenomenon as a geometric property of reducible configurations:
1. **`spokeGadget` gives universal 4-colouring CSP expressivity via non-planar dummy vertices:** In `SingleRuleK3.lean:318–340`, `spokeGadget p a b w z` glues two triangles onto an existing edge $\{a,b\}$ through a synthetic vertex $z \ge 1000$ and immediately projects out $z$ via `forgetVertex`. Over a 4-element colour set, because $\{a,b\}$ consumes two colours, $\exists c(z) \notin \{c(a), c(b), c(w)\}$ holds if and only if $c(w) \neq c(b)$. Thus `spokeGadget` primitive-positively defines the binary disequality relation $\neq$ from ternary $K_3$ constraints! Once binary $\neq$ is available, `K3Prog` can express the 4-colouring relation of **any connected graph containing at least one triangle—planar or non-planar (including $K_5$)!** Indeed, **52 of the 79 prime atoms (65.8%)** in `K3SynthExec.lean` invoke synthetic non-planar vertices $z \in \{1000, 1001\}$ (`spokeGadget`). Thus `K3Prog` is a clean variable-elimination DSL for 4-colouring CSPs, *not* a theorem that RSST interiors grow geometrically by pasting planar triangles.
2. **Six wheel configurations bypass `seedK3` and `dict79Exec` in the main proof cone:** In `FastTangleRegistry633.lean`, the 6 single-hub wheels (`cid ∈ {11, 20, 99, 104, 108, 240}`, i.e., degree-5..10 wheels) are registered via `mkPureWheelDEntry` (`PureTangleSoundness.lean:9171–9179`), which evaluates `wheelRingValidMask` directly without invoking `dict79Exec` or `seedK3` at all (only the companion showcase `BookShowcase.lean` exhibits wheel syntheses). The prose should state explicitly that `627/633` configurations (`621` linear + `6` bowties) factor through `dict79Exec` in the main proof cone while the `6` elementary wheels use direct wheel masks.

### 3.5 Relationship of `schemas35` (`R = 66`) to RSST's 32 Discharging Rules
Sections 5.1–5.2 (pp. 23–25) and Appendix A (Table 4, pp. 39–40) present the 35 positive rule schemas (`schemas35`) as if synthesized *ab initio* via Benders LP cutting planes, without comparing them to RSST's 32 discharging rules [30]. Inspecting `DischargingData633.lean` and Table 4 shows the exact same sender-degree cutoff ($d \le 8$) and nearly identical degree distribution:
- **RSST (32 rules):** 2 on sender deg 5, 6 on deg 6, 18 on deg 7, 6 on deg 8;
- **`schemas35` (35 schemas):** 3 on sender deg 5, 6 on deg 6, 20 on deg 7, 6 on deg 8 (at integer scale $M = 10$ with weights $w \in \{1, 2\}$).

Explicitly comparing `schemas35` against RSST's 32 rules will actually *strengthen* Section 5: it clarifies that the true innovation is **eliminating signed/negative adjustments by splitting multi-condition rules into positive-only interval schemas**, which is precisely what collapses Karp's cycle-mean potential to $\Phi \equiv 0$, gives the universal `6 * d` inflow ceiling (`cpVal_le_six`), eliminates $d \ge 15$ by `omega`, and enables single-root `[5,9]^{5d}` mutex-clique verification without hubcaps.

---

## 4. Specific Line-by-Line Discrepancies and Corrections

1. **Page 4, Section 1.3 & `ClassicalPlanarInterface.lean:9` (Line counts):**  
   Page 4 states `(`FourColor/ClassicalPlanarInterface.lean`, 24 lines, 0 `native_decide`)`. The actual file `FourColor/ClassicalPlanarInterface.lean` has **73 lines** (the `PlanarReductionSystem` structure alone spans lines 22–53). Moreover, the docstring at `ClassicalPlanarInterface.lean:9` states `18,035 LOC` for the classical modules, whereas the 61 pre-cut classical files actually total **18,129 lines** (`8,900` in 31 `SimpleGraph/` files + `9,229` in 30 `FourColor/Reducibility/` files), as reported on p. 30 and verified by `verify_standalone.py`.

2. **Page 7 (Figure 1A), Page 10 (Section 2.3 & Theorem 2.1) (`alternating_walks_intersect` location and statement):**  
   Both Figure 1A and Section 2.3 attribute `alternating_walks_intersect` to `FourColorExtension.lean`, and Theorem 2.1 states it for arbitrary interleaved spoke indices $0 \le i < k < j < \ell < d$ with a proof sketch that "extracts a simple sub-path $P'$ of $P$." In the Lean codebase:
   - `alternating_walks_intersect` is in **`SimpleGraph/PlaneMap/SphericalFiveColor.lean:213–254`** (imported by `FourColorExtension.lean`), proved specifically for three rotation-consecutive neighbours `v₁, v₂, v₃` (`v₂ = next v₁`, `v₃ = next v₂`) and **without** extracting a simple sub-path $P'$, because `walkEdgeCoeff` (`SphericalFiveColor.lean:110–117`) evaluates mod-2 edge multiplicity directly on arbitrary walks!
   - The general four-spoke separation for arbitrary $0 \le i < k < j < \ell < d$ is `rotation_arc_separation` in **`SimpleGraph/PlaneMap/RingJordan.lean:26–34`**.

3. **Page 16, Section 4.1 (`spokeGadget` invocation count and stale dictionary comments):**  
   Page 16 states that `spokeGadget` is *"invoked 52 times across 35 programs: 17 times to encode genuine open-boundary hinge spokes ... and 35 times when the greedy triangle-ear compiler peels an interior spoke."* Direct inspection of `FourColor/Tangles/K3SynthExec.lean` shows that synthetic helper vertices $z \ge 1000$ (`1000`, `1001`) are forgotten **54 times across 52 programs** (`M_18` at lines 649–650 and `M_19` at lines 680–681 each invoke two helper vertices; `M_40` and `M_41` also invoke gadgets, bringing the program count to 52 and gadget count to 54; "35 programs" appears to be a confusion with the number 35 in $17 + 35 = 52$). In addition, stale comments remain at `K3SynthExec.lean:160` (`72 Base + 2 Derived = 74`, whereas the file contains 79 programs `M_0..M_78`) and `SingleRuleK3.lean:1239` (`C = 586`).

4. **Page 29 (Box 6) vs. `EmbWitnessToRotOcc.lean:9, 159` (Hub degree cap `100` vs. `150`):**  
   `VerifiedRot633.lean:387` and Box 6 (p. 29) enforce `R.degree D0.fst ≤ 100`, whereas `EmbWitnessToRotOcc.lean:9, 159` proves the bridge under `R.degree D0.fst ≤ 150` (both far above the active $d \le 14$ regime, since $100 \le 150$, so sound, but worth harmonizing in the comments).

5. **Page 30, Section 7.1 (Total repository file and line counts: `219 / 97,214` vs. `222 / 98,634`):**  
   Section 7.1 states that the audit scanned *"all 219 Lean 4 source files across the entire research repository (97,214 lines)"*. The artefact actually contains **222 `.lean` files totaling 98,634 lines**: the 215 active cone files (`95,085` lines) + 4 `referee_kit`/example files (`2,129` lines) = `219` files (`97,214` lines), plus the 3 companion showcase files added in Section 7.2 (`BookShowcase.lean` `573` + `K3RewriteSystem.lean` `203` + `SimpleEquivalences.lean` `644` = `1,420` lines; $219 + 3 = 222$, $97{,}214 + 1{,}420 = 98{,}634$).

6. **Stale `native_decide` / `allowUnsafeReducibility` comments in Lean docstrings:**  
   - `FourColor/Immersion/EmbWitnessPure.lean:7–8` still contains an obsolete module docstring claiming *"so it also compiles to native C (`libEmbWitnessPure.dylib`) for sub-second `native_decide` reflection!"* (left over from an earlier development stage; no C library or `native_decide` exists in the codebase).
   - `FourColor/Tangles/FastTangleCerts633.lean:70` states `zero allowUnsafeReducibility`, whereas `FourColor/VerifiedRot633.lean:36, 272, 364` (and `DischargingSoundness.lean`) legitimately use `set_option allowUnsafeReducibility true in attribute [local irreducible] ...` as an elaborator-level unfolding lock (analogous to SSReflect's `nosimpl` / `locked`, completely benign for kernel soundness). That comment in `FastTangleCerts633.lean` should clarify "in this module" so skeptical readers are not surprised when grepping `VerifiedRot633.lean`.

7. **Packaging path in `verify_standalone.py:1800`:**  
   When the Python scripts are separated into `python/` outside `lean/referee_kit/`, `verify_standalone.py:1800` (`import generate_from_first_principles as gfp`) expects `generate_from_first_principles.py` in `REF_DIR` (`lean/referee_kit/`) and `REPO_ROOT = Path(__file__).resolve().parent.parent`. Adding `Path(__file__).resolve().parent` to `sys.path` and accepting an optional `--repo-root` CLI flag in `verify_standalone.py` will allow referees to run all four stages out-of-the-box regardless of archive directory layout.

---

## 5. Recommendation

**Accept subject to major expositional revision (no new Lean formalization required, though minor docstring cleanups are encouraged).**

The formalization itself is a tour de force: proving the Four-Colour Theorem end-to-end in Lean 4 on `SimpleGraph` with zero `native_decide`, clean homological foundations (`RotationSystem.Fills`), genuine simple-graph contraction and 2-ball immersion geometry, 4-pole tangle factorization, and hubcap-free positive Kirchhoff–Karp discharging is an enduring contribution to mechanized mathematics. Once the historical errors concerning Coq's 2005 pure-kernel proof, the `246 MB` hexadecimal `PureCerts` + `libgmp` TCB accounting, the exact scope of `RotationSystem.Fills` and `Classical.choice`, the CSP nature of `spokeGadget` (plus the 6 wheel bypasses), the comparison to RSST's 32 rules, and the concrete file/line discrepancies listed above are corrected with the candour the code itself deserves, this will be a landmark paper.
