# THE MATHEMATICAL MICROSCOPE AND THE PILLOWCASE ORBIFOLD
### A Blind Refereeing Session in Five Acts, Followed by the Complete Referee Report

**Reviewer:** Richard Evan Schwartz (Chancellor's Professor of Mathematics, Brown University)  
**Packet Inspected:** `four_colour_formal_2026.pdf` (40 pp.), `lean/` (222 `.lean` modules, 98,634 lines), `python/` (`verify_standalone.py`, `generate_from_first_principles.py`, `build_paper_assets.py`, `add_docstrings.py`)  

---

## PART I: THE REVIEW-WRITING SCENE

### SETTING

**Kassar House, Third Floor, Brown University — Providence, Rhode Island.**  
Late afternoon, November 23, 2026. Outside the tall sash windows overlooking George Street, the maples are bare and a damp New England dusk is settling in at 4:15 p.m. Inside, a cast-iron steam radiator clanks at irregular intervals, like someone hitting a pipe with a wrench in Morse code.

**RICH SCHWARTZ** (late 50s, rumpled flannel shirt, reading glasses perched half an inch too low on his nose) sits at a wide oak desk buried under strata of geometric archaeology: taped card-stock models of acute triangulated polyhedra, three dog-eared Strathmore unlined Bristol sketchpads, a mug of lukewarm dark roast with a faint ring of oat milk, an open 16-inch MacBook Pro, and a plastic cup bristling with colored felt-tip pens. Four of those pens—**red, blue, green, and yellow** Sharpie fine-points—have already been pulled out and lined up parallel to the trackpad like surgical instruments.

On the left half of his screen: `four_colour_formal_2026.pdf` in Preview.  
On the right half: two iTerm2 tabs—one inside `blind_packet/lean/`, one running an interactive `python3` shell—and an empty buffer in Emacs titled `referee_report.txt`.

---

### ACT I: FOUR PENS AND A HOMOLOGY CLASS

*(Rich scrolls past the title of `four_colour_formal_2026.pdf`, squints at the author block, takes off his glasses, wipes them on his flannel sleeve, and puts them back on.)*

**RICH** *(mutters aloud)*  
"Department of Psychology, Neuroscience and Mental Health Institute, and Computing Science Programme, University of Alberta." Huh. Okay. Let's see what we've got here.

*(He reads the Abstract on p. 1, then Box 1 on p. 2, then jumps ahead for thirty seconds to Section 1.4 on p. 6: "Methodology, Human–AI Collaboration, and Zero-Trust Epistemic Standards.")*

> *Rich, inside:*  
> Well, thank God he just comes right out and says it on page 6 instead of pretending seven monks in Edmonton hand-carved 95,000 lines of Lean 4 by candlelight. "Agentic artificial-intelligence systems directed by the author assisted extensively..." Good. Honest. And look at the next sentence: *"our epistemic standard assigns zero evidentiary weight to informal prose, offline LP solver logs, or tactic generation history."*  
> Buddy, I am going to hold you to every syllable of that sentence. Especially the "zero evidentiary weight to informal prose" part, because my radar is already pinging. Let's see if the theorem is real first.

*(He clicks into the terminal and opens `FourColor/UnconditionalFourColor.lean` and `SimpleGraph/PlaneMap/SphericalMap.lean`.)*

```lean
theorem colorable_def_eq {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k = Nonempty (G →g (⊤ : SimpleGraph (Fin k))) := rfl

theorem sphericalMap_four_color {n : ℕ} (M : SimpleGraph.SphericalMap n) :
    M.graph.Colorable 4 :=
  FourColor.four_color_sphericalMap M
```

*(Rich leans closer to the screen, scrolling through `SphericalMap.lean` lines 60–130, then `SimpleGraph/PlaneMap/FourColorExtension.lean`, then `SimpleGraph/PlaneMap/EulerSharp.lean`. He uncaps the red and blue pens and starts drawing on a fresh sheet of his Bristol pad.)*

*(On the pad, he draws a central vertex $x$ with five spokes $v_0, v_1, v_2, v_3, v_4$ radiating out like a starfish. He traces a wiggly red-green Kempe path $P$ from $v_0$ to $v_2$ out in the graph $M \setminus \{x\}$, closes it into a loop $C$ through $(v_2, x)$ and $(x, v_0)$, and shades the triangular and polygonal faces on one side of the loop in pale blue cross-hatching: $c = 1$ on the $v_1$ side, $c = 0$ on the $v_3$ side.)*

> *Rich, inside:*  
> Wait a minute. That's actually *really* nice.  
> Think about how awful planar graph foundations usually are in formal proof assistants. Either you spend two years proving the Jordan Curve Theorem for polygonal arcs in $\mathbb{R}^2$, or you do what Gonthier did—which was brilliant for Coq in 2005, don't get me wrong—and throw away vertices and edges altogether in favor of cubic permutation hypermaps $\sigma_e \sigma_n \sigma_f = 1$, and then anyone who just wants a theorem about a finite simple graph has to hire a translator.  
> Here he just equips `G : SimpleGraph V` with a single-orbit vertex rotation system `R` and defines genus zero as $H_1(\Sigma(G,R); \mathbb{F}_2) = 0$: every even edge 1-chain $\varphi$ is the coboundary $\partial_2 c$ of a $\mathbb{Z}_2$ face potential!  
> Look what happens when you delete an edge $e$: an even 1-chain on $M \setminus e$ extends by $0$ on $e$, so $\partial_2 c(e) = 0$, which means $c$ takes the *same* value on the two faces meeting at $e$, so $c$ descends immediately to the merged face! Deletion closure is three lines!  
> Wait—how does he get Euler's formula without an inductive construction history if $M$ is disconnected or has weird faces? Let me look at `EulerSharp.lean`.

*(He reads `SimpleGraph/PlaneMap/EulerSharp.lean`—all 132 lines of it—and lets out a genuine, delighted whistle.)*

**RICH**  
`im ∂₁` sits in the even-sum hyperplane of $\mathbb{F}_2^V$, so $\dim \mathrm{im}\,\partial_1 \le n - 1$. Constant potential $\mathbf{1}$ is in $\ker \partial_2$, so $\dim \mathrm{im}\,\partial_2 \le F - 1$. `Fills` says $\ker \partial_1 \subseteq \mathrm{im}\,\partial_2$. Rank-nullity on $\partial_1$: $E \le (F - 1) + (n - 1) = F + n - 2$!

> *Rich, inside:*  
> That's 132 lines of Lean, zero reflection, works on disconnected maps, works with isolated vertices, and gives $2E + 12 \le 6n$ on any triangulation! Okay, whoever designed Layer 1—human, silicon, or centaur—has actual mathematical taste. I'm putting that in the report.

*(He flips forward to Section 3, pp. 12–14, and opens `FourColor/Reducibility/CContract.lean` and `FourColor/Reducibility/CGlueMerge.lean` alongside `FourColor/ClassicalPlanarInterface.lean`.)*

*(He pauses at `ClassicalPlanarInterface.lean`, checks the line count at the bottom of Emacs: `73 lines`.)*

**RICH** *(squinting at PDF p. 4)*  
Page 4 says `ClassicalPlanarInterface.lean, 24 lines`. It's 73 lines. And its own docstring on line 9 says `18,035 LOC` while Table 2 says `18,129 LOC`. And page 30 says `219 Lean 4 source files (97,214 lines)`, while `find lean -name "*.lean" | wc -l` just gave me `222` files and `98,634` lines because he added the three companion modules `BookShowcase.lean` (573), `K3RewriteSystem.lean` (203), and `SimpleEquivalences.lean` (644)—$97,214 + 1,420 = 98,634$!—after freezing the text macros. Classic late-night paper-freeze drift. Note it down, harmless.

*(He reads `Sweep2` in `CContract.lean` and sketches a spoke-contraction on his pad: contracting $ab$ when $M$ is a `SimpleGraph`, stepping around the cyclic neighbors $w_0 = a, w_1, \dots, w_{d-1}$ of $b$, erasing $b w_k$ to merge two faces, and inserting the chord $a w_k$ via `splitMap` **only if** $\neg M.\mathrm{Adj}(a, w_k)$.)*

> *Rich, inside:*  
> Oh, that's a real subtlety on `SimpleGraph`! When you contract a 3-edge or 4-edge spoke forest $X$ one edge at a time, isolating $b$ after the first edge contraction leaves non-triangular faces around $a$, so you can't assume the intermediate map is still a triangulation, *and* you can't create parallel edges when $a$ and $w_k$ are already adjacent. Stepping around $b$'s rotation orbit and conditionally splitting the merged face preserves `Fills` without ever leaving `SimpleGraph`. And splitting the 384 C-reducers into 333 fold-safe (`CF`, distinct ring labels) and 51 merged-ring (`CM`, `CGlueMerge.lean`, where `NoClassChord` kills exterior chords between identified ring slots via `Internally6 T` because $|X| \le 4$ bounds the connecting interior path to $\le 3$ vertices, giving a separating 3-, 4-, or 5-cycle)—that's genuinely clean surgical graph theory.

*(He types a few crisp bullet points of praise into `referee_report.txt`, takes a sip of cold coffee, winces at the temperature, and scrolls to **Section 4, page 14**.)*

---

### ACT II: KEMPE'S GHOST, SINGLE-HUB WHEELS, AND UNDERSCORE HYPOTHESES

*(Rich reads Section 4.1, pp. 15–16, opening `FourColor/SingleRuleK3.lean` and `FourColor/Tangles/K3SynthExec.lean`. On his Bristol pad, he draws two triangles $(a,b,z)$ and $(a,z,w)$ sharing the edge $(a,z)$, with $z$ marked in yellow ink: `fresh helper z >= 1000`.)*

**RICH**  
Let's check the `spokeGadget`. You only want three constructors in `K3Prog`: `seedK3`, `glueK3`, `forgetVertex`. What if an atom cut slices across a triangle and leaves a bare non-triangular spoke $(a, w)$ hanging off an existing triangle edge $(a, b)$? You glue $(a, b, z)$ and $(a, z, w)$ on a fresh vertex $z$ and immediately project out $z$. Forward: $(a,b,z)$ proper gives $c(a) \ne c(b)$, $(a,z,w)$ proper gives $c(a) \ne c(w)$. Backward: if $c(a) \ne c(b)$ and $c(a) \ne c(w)$, the set $\{c(a), c(b), c(w)\}$ uses at most 3 of the 4 colors, so there's always a color left for $z$!

> *Rich, inside:*  
> Cute! Genuinely cute. Twelve lines in `SingleRuleK3.lean`, completely transparent. Let me check the invocation count he gives on page 16: *"Across the 79 atom programs in `K3SynthExec.lean`, this helper-vertex gadget ($z \ge 1000$) is invoked 52 times across 35 programs: 17 times to encode genuine open-boundary hinge spokes ... and 35 times when the greedy triangle-ear compiler peels an interior spoke..."*

*(Out of sheer computational-experimentalist reflex, Rich greps `spokeGadget` per program in `K3SynthExec.lean`: **54** invocations across **52** programs—50 programs call `spokeGadget` once, 2 call it twice!)*

**RICH** *(snorts)*  
Ha! **54** invocations across **52** programs! Somebody saw the number `52` (the number of *programs* using `spokeGadget`), misremembered it as `52` *invocations*, knew 17 of them were open-boundary hinge spokes, and subtracted $52 - 17 = 35$ in their head to invent "across 35 programs ... and 35 times"! Classic! That's why we check the files.

*(He turns to **page 17, Section 4.2**, reads the first paragraph, and freezes mid-reach for his coffee mug.)*

*(On screen, page 17, lines 12–15 of Section 4.2, and Table 3 right above it:)*  
> *"Consequently, 627 of the 633 configurations (all except the 6 single-hub wheels $W_5, \dots, W_{10}$) factor into linear or bowtie gluing words over just 79 prime four-strand boundary-tangle atoms (`FastTangleData633.dict79Exec`; Table 3)..."*

*(And then his eye drops to the next page—**page 18, lines 14–17**, plus **Table 8 on page 31** (`cert_Birkhoff_dReducible (+3)`):)*  
> *"Independently, `SingleRuleK3.lean` also certifies pure-kernel `decide` D-reducibility derivations (`0 native_decide`) for $W_5$, the Birkhoff diamond (`0.7322`, $r = 6, m = 4, |\mathrm{Ext}| = 16$), the prime $W_5$ configuration `P_00` ($r = 8, m = 6, |\mathrm{Ext}| = 104$), and `L_0 ◦ R_0` (`2.122`, $r = 7, m = 4, |\mathrm{Ext}| = 39$)."*

*(Rich stares at pages 17 and 18 for five full seconds. Then he bursts out laughing—a loud, barking laugh that echoes off the Kassar House ceiling.)*

**RICH**  
HOLD THE PRESSES!  
First, on page 17: *"all except the 6 single-hub wheels $W_5, \dots, W_{10}$"* are in the 633 reducible configurations?! $W_6$ is reducible?! A single degree-6 vertex surrounded by a 6-ring is reducible?! Every flat hexagonal patch on Earth reduces?! And $W_7, W_8, W_9, W_{10}$?!  
**AND THEN ON PAGE 18 HE SAYS `SingleRuleK3.lean` PROVES $W_5$ IS D-REDUCIBLE?!**  
Somebody dig up Alfred Bray Kempe and Percy John Heawood! If $W_5$ were D-reducible, every degree-5 vertex in a planar triangulation would D-reduce immediately, Kempe's 1879 proof would have been completely right, and we wouldn't need 633 configurations!

*(Hands flying, Rich jumps to `SingleRuleK3.lean` line 1103 in Emacs, then runs a Python parser on `FastTangleRegistry633.lean` and `DischargingData633.lean`.)*

```lean
/-- Kernel Certificate 2: Projecting out buried hub `0` of `W₅` (`C_02`) leaves `5` `S₄`-canonical
3-colorings of the 5-cycle rim (`5 × 24 = 120` labeled proper 5-rim colorings avoiding hub `0`!). -/
theorem cert_C02_wheel5 :
    (evalK3ProgCanon prog_C02).length = 5 ∧ (evalK3Prog prog_C02).length = 120 := by
  decide
```

**RICH** *(slapping his knee)*  
LOOK AT `SingleRuleK3.lean` LINE 1103!  
`cert_C02_wheel5` **doesn't** prove $W_5$ is D-reducible! Of course it doesn't—Lean's kernel wouldn't let you prove `false`! `cert_C02_wheel5` just checks that projecting out the hub of $W_5$ leaves the `5` canonical three-colorings of the 5-cycle rim (out of $|\mathcal{C}_5| = 10$ proper 4-colorings of a 5-cycle; the other 5 use all four colors `[0,1,2,0,3]`, where single-pair Kempe swaps get stuck in `[0,1,2,0,3]`'s orbit—Heawood 1890!). Whoever summarized `SingleRuleK3.lean` for page 18 and Table 8 saw four `cert_*` theorems at the bottom of the file and lumped `cert_C02_wheel5` in with the three actual D-reducibility certificates (`Birkhoff`, `P_00`, `L_00 ◦ R_00`)!

*(And on his terminal, his Python script prints the actual 6 `WheelDEntry` configurations in `FastTangleRegistry633.lean`:)*

```
cf_11  (r=9,  m=6)  degs = [5, 5, 6, 6, 6, 6]
cf_20  (r=11, m=7)  degs = [6, 5, 6, 6, 6, 6, 6]
cf_99  (r=12, m=8)  degs = [7, 5, 5, 6, 6, 6, 6, 6]
cf_104 (r=11, m=9)  degs = [6, 5, 6, 6, 6, 7, 5, 6, 5]
cf_108 (r=12, m=9)  degs = [6, 5, 6, 6, 6, 6, 7, 5, 6]
cf_240 (r=14, m=11) degs = [7, 5, 5, 5, 6, 6, 7, 6, 6, 6, 6]
```

> *Rich, inside:*  
> Look how clear the crime scene is: in `FastTangleRegistry633.lean`, 6 configurations use the constructor `mkPureWheelDEntry` (`cf_11, cf_20, cf_99, cf_104, cf_108, cf_240`). Every single one of them has $6 \le m \le 11$ interior vertices and ring size $9 \le r \le 14$—they are **buried interior wheel / double-wheel patches** whose interior planar cutwidth exceeds 2 poles! Table 3 abbreviated them as `(+ 6 wheels)`, and whoever drafted Section 4.2 hallucinated `"all except the 6 single-hub wheels W_5, ..., W_10"`—contradicting `4 <= m <= 12` two sentences earlier!

*(Wait—Rich looks at `cf_20` on his terminal screen: `r = 11, m = 7, degs = [6, 5, 6, 6, 6, 6, 6]`. His eyes narrow. He looks back at **Remark 4.3 on page 18**.)*

**RICH** *(reading Remark 4.3 slowly)*  
*"Surrounding a single buried interior hub of degree $d$ exclusively by flat degree-six rim vertices yields a minimal ring length of $r_{\min}(W_d) = 2d - 2$ ($r = 8, 10, 12, 14$ for $d = 5, 6, 7, 8$), whereas inserting positive-curvature degree-five rim vertices to compress $r$ below $2d - 2$ creates an embedded smaller reducible wheel ($W_5$ or the Birkhoff diamond [8, 48]) that renders the larger patch non-minimal..."*

*(Rich drops the blue pen onto the desk. He grabs a clean corner of his Bristol pad and draws the regular equilateral triangular tiling of the Euclidean plane—Thurston's $\mathbb{Z}[\zeta_6]$ lattice, cited right there in that sentence as `[44]`!)*

*(He puts a black dot at the center vertex $u$ ($d = 6$), draws its 6 interior rim neighbors $v_1, \dots, v_6$ each of degree $6$, draws the radius-2 hexagonal ring around them, and taps his pen tip around its perimeter, counting aloud:)*

**RICH**  
One, two, three, four, five, six, seven, eight, nine, ten, **eleven, TWELVE**!  
$r = 2d = 12$, NOT $2d - 2 = 10$!  
Plug $m = d + 1$ (1 central hub + $d$ rim vertices!), $6Q_{\mathrm{int}} = (6 - d) + d(6 - 6) = 6 - d$, and $f_{\mathrm{int}} = d$ into **his own Equation (9) two inches higher on page 18**:
$$r = 4 + 2(d + 1) - (6 - d) - d = 2d!$$

> *Rich, inside:*  
> He forgot to count the central hub in $m$! If you plug $m = d$ instead of $m = d + 1$ into $4 + 2m - (6 - d) - d$, you get $2d - 2$!  
> And look: if $d = 7$ or $d = 8$ and you surround the hub *exclusively* by degree-6 rim vertices, then $6Q_{\mathrm{int}} = 6 - d \in \{-1, -2\} < 0$, violating his own Proposition 4.2 two lines earlier (`6Q_int >= 0` on all 633 configs)! Why does `P_00` ($d = 5$) hit $r = 8 = 2(5) - 2$? Because you **can** put two non-adjacent degree-5 rim vertices on a buried $W_5$ (`degs = [5, 5, 6, 5, 6, 6]`, $r = 8, m = 6$) without creating a $W_5$ (since $W_5$ isn't reducible anyway!) and without creating a Birkhoff diamond (which requires *four* interior degree-5 vertices, not two)! And he repeats `r_min(W_d) = 2d - 2` on page 35 right before citing Thurston `[44]` and me `[37]`!

*(Now Rich opens `FourColor/Tangles/PureTangleKempe.lean` and `FourColor/Tangles/PureTangleSoundness.lean` to see how those 6 `WheelDEntry` configs—and the other 627 configs—actually use `seedK3` and `dict79Exec`. He scrolls to lines 8985–9075 of `PureTangleSoundness.lean` and lines 3070–3179 of `PureTangleKempe.lean`. His eyebrows shoot all the way up.)*

```lean
theorem pure_linearD_good (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (cf : FastTangleExec.Conf)
    (_hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hCert : checkPureLinearDCert dict W cf = true) : ...
```

**RICH** *(whispering)*  
Wait a second. Look at line 8987 of `PureTangleSoundness.lean`: `_hValid`. With a leading underscore!  
And line 9017 in `pure_bowtieD_good`: `_hValid`. With a leading underscore!  
Why is `checkPrimeDictValid dict = true`—the flagship `dict79Exec_valid_from_seedK3` theorem!—an *unused variable* in `pure_linearD_good` and `pure_bowtieD_good`?!

*(He reads `capMaskVec` at line 3087 and `bimodStepVec` at line 3130 of `PureTangleKempe.lean`.)*

> *Rich, inside:*  
> OH! Look at `PureTangleKempe.lean`!  
> In `PureTangleKempe.lean`, `capMaskVec` and `bimodStepVec` **never read `canonTable` at all!** They compute the 16-bit pole masks on the fly via bit-parallel backtracking DFS (`capDfs` and `bimodDfs`) directly on the raw atom adjacency lists `Co.intAdj` and `Mo.intAdj`!  
> Let's trace the exact truth of how `seedK3` / `dict79Exec` sits in the proof term of `sphericalMap_four_color`:
> 1. `K3SynthDict79.dict79Exec_valid_from_seedK3` *is* genuinely proved in Lean's pure kernel from `seedK3` and `spokeGadget`, certifying all 17,620 `canonTable` entries of `dict79Exec`. As a standalone theorem (Theorem 4.1), it's 100% real.
> 2. **However**, when `PureCerts00..63` certify all 633 configurations via `decide +kernel`, `PureTangleKempe` never looks up a single entry of `canonTable`—it runs bit-parallel DFS (`capDfs`, `bimodDfs`, `capPinchDfs`, and monolithic `confDfs` on the 6 buried wheels)!
> 3. Consequently, on **all 249 D-reducible configurations** (237 linear + 6 bowtie + 6 wheel), `dict79Exec_valid_from_seedK3` does **zero deductive work** (`_hValid` is unused in `pure_linearD_good` and `pure_bowtieD_good`, and absent in `pure_wheelD_good`)!
> 4. On the **384 C-reducible configurations** (`333 CF + 51 CM`), `hValid` *is* used in `mkPureLinearCEntry` / `mkPureLinearCEntryM`, because the quotient completeness bridge routes through `TangleEngine.evalMarkedWord16_complete_XCompat` (which reads `canonTable` on *unmarked* atoms not touched by the contracted spoke-forest $X$, and runs `capHasExt`/`bimodHasExt` DFS on *marked* atoms) before translating `evalMarkedWord16` right back into `evalMarkedWordMask` (`capDfs`/`bimodDfs`)! Meanwhile `SingleRuleK3.validProgColoring_mapVerts_iff` (p. 16) is never called outside `SingleRuleK3.lean`.
>
> Again: **the proof of 4CT is 100% sound**, and both `SingleRuleK3` and `PureTangleKempe` (with `TriTrieBench.lean`'s $4.46\times$ WHNF scaling study!) are super cool! Just don't tell the reader in the Abstract that `seedK3` eliminated interior backtracking across all 633 configurations when `PureTangleKempe` literally runs `capDfs`/`bimodDfs`/`confDfs` on all 633 certificates and ignores `_hValid` on all 249 D-reducers!

---

### ACT III: ZERO POTENTIAL AND THE HAT PINCH

*(Rich moves into Sections 5, 6, and 7—pages 20–34—opening `FourColor/Discharging/SphericalKirchhoffKarp.lean`, `KarpPure66.lean`, `DampedB2Core.lean`, `Window2BallRigidity.lean`, `Window2BallChords.lean`, `EmbWitnessToRotOcc.lean`, `SkepticalAudit.lean`, and `SimpleGraph/PlaneMap/Icosahedron.lean`.)*

*(He reads `SphericalKirchhoffKarp.lean`—all 137 lines of it—and nods with genuine admiration.)*

```lean
theorem cpVal_le_six (a b c d e : Fin 5) : cpVal a b c d e ≤ 6 := by
  unfold cpVal beta5 beta6
  split_ifs <;> omega
```

**RICH**  
Trading 3 extra symmetric schemas ($32 \to 35$, $R = 66$ positive rules, $w \in \{1,2\}$, sender cutoff $n_U \le 8$) so Karp's Bellman–Ford potential on the 625-state de Bruijn shift graph collapses identically to $\Phi \equiv 0$, every spoke into a $d \ge 9$ hub brings in at most `cpVal <= 6` tenth-units, and $c_1(v_0) \le 10(6 - d) + 6d = 60 - 4d \le 0$ kills every $d \ge 15$ in three lines of `omega`—that is genuinely slick mathematics. Search messy offline with Benders cuts; verify a zero-potential closed form in the kernel.

*(He flips to **Section 6, pages 27–29**, stares at Figure 4A, and picks up the green and red pens to sketch a degree-5 shared hat $a_1$ between spokes $w_1$ and $w_2$ on his Bristol pad: four of $a_1$'s five cyclic darts already point to $Z[t+1], w_2, w_1, Z[t-1]$ inside $B_2(v_0)$, leaving **only one** fifth dart into $B_3(v_0)$, pinching `outerApex(Z, t) = outerApex(Z, t - 1)`.)*

> *Rich, inside:*  
> Now *that* (`isPinchPure`, `outerApex_pinch`, `walkRightPure`, `outerApex_walkRightPure` in `EmbWitnessToRotOcc.lean`) truly earns the "formalization as mathematical microscope" title. On paper you'd wave your hands at "clearly the 2-ball degree tree embeds the configuration," and never notice that a chain of degree-5 shared hats collapses distinct formal outer-ring slots onto a single $B_3(v_0)$ vertex until the rotation-system isomorphism fails in Lean. And `SkepticalAudit.lean` + `Icosahedron.lean` (proving `fills` via a $20 \times 30$ $\mathbb{Z}_2$ dual-spanning-tree integration matrix, and refuting `k5TorusRotation.Fills` via an explicit meridian 3-cycle on $T^2$ without calling 4CT) is exemplary epistemic hygiene.

*(Rich switches to his second terminal tab to run `python/verify_standalone.py` from scratch.)*

*(Steps `[1/4]`, `[2/4]`, and `[3/4]` pass cleanly—and then Step `[4/4]` crashes with `FileNotFoundError: .../blind_packet/FourColor/Discharging/DischargingData633.lean` because `verify_standalone.py` imports `generate_from_first_principles as gfp`, whose hardcoded `REPO_ROOT = dirname(dirname(__file__))` assumes the scripts sit inside `lean/referee_kit/`!)*

*(Rich overrides `gfp.{REPO_ROOT, DISC_DIR, FAST_DIR}` in a 5-line wrapper and re-runs Step `[4/4]`. It passes all 39,235 link words—printing:)*

```
PASS: 35 schemas -> 66 mirror-paired positive rules (`rules66`, `scaleM10 = 10`),
exact 3,125 5-gram max-SAT <= cp3Gram <= 6 (d>=15 -> <= 0),
39,235 words (27,471 zero-witness = 23,855 depth-0 UB<=0 + 3,616 rule-only DFS; 11,764 2-ball B&B).
```

**RICH** *(checking Table 7 on p. 26 and Figure 3C on p. 23, then `build_paper_assets.py` lines 959–969)*  
Aha! Live solver says `27,471` rule-only (`23,855 + 3,616`) and `11,764` witness B&B; Table 7 and Figure 3C say `25,823` (`23,855 + 1,968`) and `13,412`! Why? Because `CertD05..14.lean` were deleted when moving to `DampedDeg05..14.lean`, so `build_paper_assets.py` fell back on lines 959–969 to a stale `prev_metrics` JSON! Both sum to `39,235` and all `57` `Damped*` shards verify cleanly, so the proof is fine—he just needs to regenerate his table from live code and fix `gfp`'s path resolution.

---

### ACT IV: KLEIN'S MODULAR CURVE WALKS INTO A BAR

*(Rich turns to **Section 8, pages 34–37**, reading 8.1 $\to$ 8.2 $\to$ 8.3 $\to$ 8.4.)*

*(At **Section 8.1, p. 35**—where $\mathrm{lcm}(6, 10) = 30$ is proclaimed to be realized by the 30-edge, 60-dart icosahedron, "the underlying triangulation of Felix Klein's compactified level-5 modular curve $X(5) = \overline{\mathbb{H}/\Gamma(5)}$"—Rich groans into his palms.)*

**RICH**  
$M = 10$ is **RSST's LP integer scaling factor**! If RSST had multiplied their rule weights by $M = 7$, would $\mathrm{lcm}(6,7) = 42$ summon Hurwitz's Klein quartic?!

*(Then on **p. 35 (Section 8.1)** and **p. 36 (Section 8.3)**, he spots the claim that interior vertices in `rsst633Configs` have positive/flat degrees $d_v \in \{5,6\}$ or negative-curvature saddles $d_v \in \{7,8\}$—and points straight at his terminal census:)*

```
int_deg_counts: [(5, 2793), (6, 1399), (7, 819), (8, 255), (9, 55), (10, 11), (11, 1)]
```

**RICH**  
Sixty-seven configurations in `rsst633Configs` have interior hubs of degree **9, 10, or 11** (`cf_566` through `cf_632`, where `cf_632` has an interior vertex of degree 11)! Whoever wrote Section 8 confused the *non-center clamping threshold* `8` (`n_U <= 8` in `schemas35` and `hv >= 1` in `EmbWitnessPure.lean`) with the interior vertex degrees of the 633 configurations!

*(At **Section 8.2, p. 35**, Rich picks up his cardboard disphenoid and smiles—then winces.)*

> *Rich, inside:*  
> Okay, realizing $K_4$ as a rhombic disphenoid on alternating corners $(\pm a, \pm b, \pm c)$ of a non-square box ($a > b > c > 0$) so its orientation-preserving symmetry group is strictly $V_4 = \{\mathrm{id}, (01)(23), (02)(13), (03)(12)\}$ and $K_4 / V_4 \cong S^2(2,2,2)$ is the $(2,2,2)$ pillowcase orbifold whose unfolded half is a single triangle—**that part is genuinely sweet elementary geometry!**  
> **But** two sentences earlier he conflates it with the canonical barycentric Belyi map $\beta_T : S^2 \to \mathbb{P}^1$ of degree $2|F(T)|$ (which sends *all* vertices to $0$, edge midpoints to $1$, face centers to $\infty$, exists on non-4-colorable torus triangulations too, and has nothing to do with whether a simplicial map $c : T \to K_4$ pulls back the degree-$|F(T)|$ pillowcase map $\pi_{V_4} \circ c$!), and at the end of the paragraph he compares boolean existential quantifier elimination (`forgetVertex`) to 3D quantum Turaev–Viro $6j$-symbol state sums!

*(At **Section 8.3, pp. 35–36**, Rich reads the citation to Thurston `[44]` and his own 2026 preprint **Schwartz `[37]`** (*The Four Color Theorem meets Shapes of Polyhedra*, arXiv:2604.12059), followed by Hadwiger–Nelson / Isbell's 7-coloring.)*

> *Rich, inside:*  
> Look, I'm flattered he read my April preprint `[37]`! And yes, Thurston's $\mathbb{B}^9 / \mathrm{PU}(1,9;\mathbb{Z}[\zeta_6])$ parameterizes non-negatively curved equilateral sphere triangulations ($d_v \le 6$), and in `[37]` I study proper 4-colorings of octahedral ($d_v \in \{4,6\}$) / Eisenstein sphere triangulations via their developing maps and rational polyhedral cones.  
> **But nothing in his proof touches $\mathbb{Z}[\zeta_6]$ holonomy, cone metrics, octahedral degree-4 vertices, or polyhedral cones!** Mentioning $\mathbb{B}^9 / \mathrm{PU}(1,9;\mathbb{Z}[\zeta_6])$ solely because $6 - 6 = 0$—right after miscomputing $r_{\min}(W_d) = 2d - 2$ instead of $2d$, missing 67 interior hubs of degrees $9..11$, and swerving into metric unit-distance Hadwiger–Nelson coloring of $\mathbb{R}^2$—makes Section 8 look like an AI word-association kaleidoscope!  
> Whereas the *very last paragraph of Section 8.4* (retaining exact $\mathbb{Z}$ coloring multiplicities over planar non-crossing partition subspaces to get linear Farkas nullspace certificates with zero Kempe swaps on $6 \le r \le 10$) is a genuinely interesting, concrete experimental-math direction! Keep the disphenoid pillowcase (cleaned up) and the integer Farkas paragraph; cut the rest of Section 8 to the bone!

---

### ACT V: SIGNING OFF

*(Rich takes a long sip of hot peppermint tea, reads back through his Emacs buffer from top to bottom—making sure every critique cites exact page numbers, theorem names, and line numbers, and that his tone is collegial, unvarnished, and constructive—saves the file, and smiles.)*

> *Rich, inside:*  
> Climbing the Four-Color Theorem on `SimpleGraph` inside Lean 4's pure kernel with zero `native_decide` is a real achievement. Taking down the plastic flamingos on the summit cairn will take him a weekend, and then he'll have a paper worthy of the code.

---

## PART II: COMPLETE WRITTEN REFEREE REPORT

### Referee Report on *"A Formal Proof of the Four-Colour Theorem on Simple Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging"*

#### 1. Summary and Recommendation

This manuscript and its accompanying verification archive present an unconditional, machine-checked proof of the Four-Colour Theorem formulated directly on `Mathlib.Combinatorics.SimpleGraph` inside Lean 4's pure kernel (`215` active modules totaling `95,085` LOC in the transitive dependency cone of `FourColor/UnconditionalFourColor.lean`, plus `7` audit and showcase modules totaling `222` `.lean` files / `98,634` LOC, and a standalone Python 3 cross-verification and asset suite). Across the entire 215-module cone, `#print axioms` on `sphericalMap_four_color`, `planeMap_four_color`, and `spherical_four_color_fintype` depends exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `native_decide` compiler-reflection axioms, **zero** `sorry`s, **zero** custom axioms, and **zero** `MinimalCounterexample` proof-by-contradiction wrappers.

I inspected the 40-page PDF alongside key Lean 4 modules across all four architectural layers and executed the standalone Python verification suite (`verify_standalone.py` and `generate_from_first_principles.py`) from scratch.

My evaluation divides sharply between **the formal Lean 4 proof** and **certain stretches of the manuscript's exposition**:

- **The formalization itself (Layers 1–4 and the audit suite in Sections 2, 3, 5, 6, and 7) is a tour de force.** Working directly on `SimpleGraph` via cellular $\mathbb{F}_2$ cycle-filling (`SphericalMap`), proving sharp Euler and Jordan–Kempe separation by elementary $\mathbb{F}_2$ linear algebra, handling triangulation-free multi-edge contractions and merged-ring loop-freeness (`333 CF + 51 CM`), designing a positive 35-schema ($R=66$) 2-ball Kirchhoff flow whose Karp cycle-mean potential vanishes identically ($\Phi \equiv 0$, eliminating $d \ge 15$ in three lines of `omega`), resolving local-to-global 2-ball immersion across degree-5 shared-apex pinches (`walkRightPure`), and engineering a bit-parallel GMP `Nat` Pascal/Butterfly Kempe engine to eliminate `native_decide` up to $r = 14$ represent substantial, lasting contributions.
- **However, the manuscript prose in Section 4 and especially Section 8 contains several demonstrably false mathematical assertions about the author's own codebase, an overstated architectural claim regarding how `seedK3`/`dict79Exec` is actually consumed in `PureTangleKempe`/`PureTangleSoundness`, stale cached metrics in Table 7 and Figure 3C, a path-resolution bug in `verify_standalone.py`, and speculative analogies in Section 8 that range from conflated to numerological.** In short, the Lean kernel maintained complete rigor, while the English commentary drifted away from the code in several places.

**Recommendation:** **Major Revision.** The formal proof is sound and impressive, and I strongly support eventual publication once the factual errors, architectural overstatements, speculative analogies in Section 8, and minor code-vs.-manuscript discrepancies itemized below are thoroughly corrected.

---

#### 2. Major Strengths of the Formalization

1. **Homological `SphericalMap` foundation on `SimpleGraph` (`SimpleGraph/PlaneMap/SphericalMap.lean`, `FourColorExtension.lean`, `EulerSharp.lean`):** Equipping `G : SimpleGraph V` with a vertex rotation system `R` satisfying $H_1(\Sigma(G,R); \mathbb{F}_2) = 0$ (`RotationSystem.Fills`: every even edge 1-chain is a mod-2 face coboundary) makes edge/subgraph deletion closure (`SphericalDelete.lean`), alternating Kempe-walk intersection (`alternating_walks_intersect` in `FourColorExtension.lean`), the 300-line reflection-free Five-Colour Theorem (`SphericalFiveColor.lean`, `BookShowcase.lean`), and the 132-line $\mathbb{F}_2$ rank-nullity proof of $|E| + 2 \le |V| + |\mathrm{Face}|$ (`edge_card_bound_sharp` in `EulerSharp.lean`) remarkably clean and directly usable on `Mathlib`'s native graph type. The one-module import cut `FourColor/ClassicalPlanarInterface.lean` is a clean architectural boundary, and `SimpleEquivalences.lean` is a crisp algebraic bonus.
2. **Forward support induction and `SimpleGraph` spoke-forest contraction (`MinimalFrame.lean`, `CContract.lean`, `CGlueMerge.lean`):** `Sweep2` (`contract_edge'` in `CContract.lean`) solves a genuine `SimpleGraph` obstacle: contracting multi-edge spoke forests ($2 \le |X| \le 4$) without assuming intermediate maps remain triangulated and without introducing parallel edges (splicing `splitMap` around $b$ only when $\neg M.\mathrm{Adj}(a, w_k)$). Partitioning the 384 C-reducers into `333 CF` (fold-safe) and `51 CM` (merged-ring, `CGlueMerge.lean` with `RingCoh`, `RingD1`, and `NoClassChord` / `cycChord_sound`) is transparent and rigorous.
3. **Zero-potential Kirchhoff–Karp discharging and mutex-clique envelopes (`SphericalKirchhoffKarp.lean`, `KarpPure66.lean`, `DampedB2Core.lean`):** Trading RSST's 32 signed schemas (and manual $d \ge 12$ fan/hat caps) for 35 mirror-symmetric positive 2-ball schemas ($R=66$, $w \in \{1,2\}$, sender cutoff $n_U \le 8$) so that Karp's Bellman–Ford potential collapses to $\Phi \equiv 0$ and `cpVal_le_six` bounds every incoming spoke sector by $6$ tenth-units in three lines of `omega` ($c_1(v_0) \le 10(6-d)+6d = 60-4d \le 0$ for $d \ge 15$) is genuinely elegant. Closing $5 \le d \le 14$ from a single `[5,9]^{5d}` root per degree via `buildMutexCliques` and shared dihedral gauge checkpoints (`DampedB2Core.lean`) under `decide +kernel` is equally well engineered.
4. **2-ball immersion rigidity and degree-5 shared-apex pinches (`Window2BallRigidity.lean`, `Window2BallChords.lean`, `EmbWitnessToRotOcc.lean`):** Proving `oneRing_no_chord`, `fan_injective_across_sectors`, and `fan_chord_characterization` from `Internally6 T'`, and resolving the $B_2(v_0) \to B_3(v_0)$ outer-hat pinch when an embedded 2-ring shared apex $a_i$ has host degree 5 (`isPinchPure`, `outerApex_pinch`, `walkRightPure`, `outerApex_walkRightPure`), is an illuminating example of formal typechecking uncovering subtle discrete geometry.
5. **Non-VM kernel scaling analysis and zero-trust audit (`TriTrieBench.lean`, `PureTangleKempe.lean`, `SkepticalAudit.lean`, `Icosahedron.lean`):** Measuring the $4.46\times$ WHNF scaling of `TriTrie` (`dup2`, `tripleS3` avoiding $\zeta$-duplication and `WellFounded.fix`) in `TriTrieBench.lean` and designing the bit-parallel Pascal-comb / Butterfly-XOR sweep over GMP `Nat` bitvectors in `PureTangleKempe.lean` is top-tier proof engineering. The positive and negative semantic probes in `SkepticalAudit.lean` and `Icosahedron.lean` (`potentialCoeffs` dual-tree coboundary certificate on the 5-regular icosahedron; non-circular exclusion of $K_{3,3}$; direct meridian refutation `k5TorusRotation_not_fills` on $T^2$) are models of how formalizations should be audited.

---

#### 3. Major Issues Requiring Revision

##### M1. Two serious mathematical errors in Section 4.2 regarding wheels ($W_5, \dots, W_{10}$ on p. 17 and "$W_5$ D-reducibility" on p. 18 / Table 8)

1. **Page 17 (Section 4.2, lines 12–15) & Table 3 (p. 17):** The text states:
   > *"Consequently, 627 of the 633 configurations (all except the 6 single-hub wheels $W_5, \dots, W_{10}$) factor into linear or bowtie gluing words over just 79 prime four-strand boundary-tangle atoms..."*

   This is **false**. A single-hub wheel $W_d$ has $m = 1$ interior vertex and ring length $r = d$. None of $W_5, \dots, W_{10}$ belongs to `rsst633Configs`: $W_5$ has $r = 5$ (outside $6 \le r \le 14$) and is not 4-color D-reducible, while $W_6, \dots, W_{10}$ are not reducible at all ($W_6$ embeds in the flat triangular lattice!). Moreover, two sentences earlier on p. 17, the text correctly notes $4 \le m \le 12$ across all 633 configurations. Direct inspection of `FastTangleRegistry633.lean` and `DischargingData633.lean` shows that the 6 `mkPureWheelDEntry` (`WheelDEntry`) configurations are:
   - `cf_11` ($r = 9, m = 6$, interior degrees `[5, 5, 6, 6, 6, 6]`),
   - `cf_20` ($r = 11, m = 7$, `[6, 5, 6, 6, 6, 6, 6]`),
   - `cf_99` ($r = 12, m = 8$, `[7, 5, 5, 6, 6, 6, 6, 6]`),
   - `cf_104` ($r = 11, m = 9$, `[6, 5, 6, 6, 6, 7, 5, 6, 5]`),
   - `cf_108` ($r = 12, m = 9$, `[6, 5, 6, 6, 6, 6, 7, 5, 6]`), and
   - `cf_240` ($r = 14, m = 11$, `[7, 5, 5, 5, 6, 6, 7, 6, 6, 6, 6]`).
   They are multi-vertex configurations containing *buried interior wheel / double-wheel cores* whose planar interior cutwidth exceeds 2 poles.

2. **Page 18 (Section 4.2, lines 14–17) & Table 8 (p. 31, `cert_Birkhoff_dReducible (+3)`):** Page 18 states:
   > *"Independently, `SingleRuleK3.lean` also certifies pure-kernel `decide` D-reducibility derivations (`0 native_decide`) for $W_5$, the Birkhoff diamond (`0.7322`, $r = 6, m = 4, |\mathrm{Ext}| = 16$), the prime $W_5$ configuration `P_00` ($r = 8, m = 6, |\mathrm{Ext}| = 104$), and `L_0 ◦ R_0` (`2.122`, $r = 7, m = 4, |\mathrm{Ext}| = 39$)."*

   **$W_5$ is famously NOT D-reducible**—if $W_5$ were D-reducible, every degree-5 vertex would reduce immediately and Kempe's 1879 proof would have succeeded! Inspecting `FourColor/SingleRuleK3.lean` lines 1103–1105 reveals that `cert_C02_wheel5` does **not** certify D-reducibility of $W_5$: it proves `(evalK3ProgCanon prog_C02).length = 5 ∧ (evalK3Prog prog_C02).length = 120`, i.e., projecting out the central hub of $W_5$ yields the 5 canonical three-colorings of its 5-rim (whereas $|\mathcal{C}_5| = 10$, and the 5 four-colorings `[0,1,2,0,3]` fail single-swap Kempe closure). Only **three** D-reducibility certificates appear in `SingleRuleK3.lean` (`cert_Birkhoff_dReducible`, `cert_P00_dReducible`, and `cert_L00_R00_glued_dReducible`). Both p. 18 and Table 8 (`(+2)` rather than `(+3)`) must be corrected.

##### M2. Architectural seam between `seedK3`/`dict79Exec` and the actual `PureTangleKempe` proof path (Abstract, p. 1; Section 1.2, p. 4; Section 4, pp. 14–20; Tables 1 & 3)

The Abstract (p. 1), Section 1.2 (p. 4), Table 1 (p. 4), and Section 4 present Layer 4A as *"factoring interior colourability across all 633 RSST configurations ... from a single proper triangle"* rather than running backtracking interior solvers, with `dict79Exec` deductively synthesized from `seedK3` *"inside the proof term of the main theorem."*

While `K3SynthDict79.dict79Exec_valid_from_seedK3` **is** genuinely proved from `seedK3` and `spokeGadget` in Lean's pure kernel (Theorem 4.1 is completely true and verified), inspecting `FourColor/Tangles/PureTangleKempe.lean` and `FourColor/Tangles/PureTangleSoundness.lean` reveals a major unacknowledged architectural seam created when the project migrated from `FastTangleExec` to `PureTangleKempe`:
- In `PureTangleKempe.lean` (lines 3070–3179), `capMaskVec` and `bimodStepVec` **never read `canonTable` at all**: they compute the 16-pole compatibility masks on the fly via bit-parallel backtracking DFS (`capDfs`, `bimodDfs`, `capPinchDfs`, and monolithic `confDfs` on the 6 buried-wheel configs) directly on the raw atom adjacency lists (`intAdj`, `ringAdj`, `topAdj`, `botAdj`). Consequently, none of the 64 certificate shards `PureCerts00..63` computationally uses the 17,620 `seedK3`-synthesized `canonTable` entries!
- In `PureTangleSoundness.lean`, `pure_linearD_good` (line 8987) and `pure_bowtieD_good` (line 9017) explicitly mark the dictionary-validity hypothesis with a leading underscore `(_hValid : FastTangleExec.checkPrimeDictValid dict = true)` because **it is completely unused on all 237 linear and 6 bowtie D-reducible configurations** (and absent altogether on `pure_wheelD_good`, line 9045). Thus, across **all 249 D-reducible configurations**, `dict79Exec_valid_from_seedK3` does zero deductive work!
- On the **384 C-reducible configurations** (`333 CF + 51 CM`), `hValid` *is* used in `mkPureLinearCEntry` / `mkPureLinearCEntryM` (lines 9076, 9102, 9217–9221), where `TangleEngine.evalMarkedWord16_complete_XCompat` uses `dict.canonTable` (certified by `hValid`) on *unmarked* atoms not touched by `eqR`/`eqI` and falls back to `capHasExt`/`bimodHasExt` DFS on *marked* atoms, before `evalMarkedWordMask_of_evalMarkedWord16` translates that back into `evalMarkedWordMask` (`capDfs`/`bimodDfs`). Meanwhile, `SingleRuleK3.validProgColoring_mapVerts_iff` (cited on p. 16) is never called outside `SingleRuleK3.lean`.

**How to address this:** This does *not* affect the soundness of `sphericalMap_four_color`, and `SingleRuleK3` + `K3SynthDict79` remains a lovely standalone structural result. Either (a) modify `PureTangleKempe`'s unmarked evaluators to read `canonTable` directly so `hValid` genuinely drives D-reducibility and unmarked C-reducibility without re-running `capDfs`/`bimodDfs`, **or** (b) describe the actual two-engine architecture candidly in the Abstract, Section 1.2, and Section 4.3 (noting that `dict79Exec` is certified from `seedK3` and used in the C-quotient completeness bridge, while `PureTangleKempe` evaluates atom/wheel masks via bit-parallel DFS over `mLocal <= 10` / `m <= 11`).

##### M3. Arithmetic error $r_{\min}(W_d) = 2d - 2$ (instead of $2d$) in Remark 4.3 (p. 18) and Section 8.3 (p. 35)

In **Remark 4.3 (p. 18)**—and repeated in **Section 8.3 (p. 35)**—the manuscript states:
> *"Surrounding a single buried interior hub of degree $d$ exclusively by flat degree-six rim vertices yields a minimal ring length of $r_{\min}(W_d) = 2d - 2$ ($r = 8, 10, 12, 14$ for $d = 5, 6, 7, 8$), whereas inserting positive-curvature degree-five rim vertices to compress $r$ below $2d - 2$ creates an embedded smaller reducible wheel ($W_5$ or the Birkhoff diamond [8, 48])..."*

This formula is off by $2$, contradicting **Equation (9)** immediately above it on page 18:
- A single buried hub of degree $d$ surrounded exclusively by $d$ interior rim vertices of degree $6$ has **$m = d + 1$** interior vertices (the hub plus $d$ rim vertices), $f_{\mathrm{int}} = d$ purely interior triangles, and interior curvature sum $6Q_{\mathrm{int}}(K) = (6 - d) + d(6 - 6) = 6 - d$.
- Substituting into Equation (9) ($r = 4 + 2m - 6Q_{\mathrm{int}}(K) - f_{\mathrm{int}}$) gives
  $$r = 4 + 2(d + 1) - (6 - d) - d = 2d \quad (r = 10, 12, 14, 16 \text{ for } d = 5, 6, 7, 8),$$
  **not** $2d - 2$! (Plugging $m = d$ instead of $m = d + 1$ produces the erroneous $2d - 2$.) Geometrically, in the flat equilateral triangular lattice ($d = 6$), the radius-2 hexagon around a vertex has $12$ vertices, not $10$; compare `cf_20` ($d=6$ hub with *one* degree-5 rim vertex and five degree-6 rim vertices), which already has $r = 11$.
- Furthermore, for $d \in \{7, 8\}$, surrounding the hub *exclusively* by degree-6 rim vertices gives $6Q_{\mathrm{int}}(K) = 6 - d \in \{-1, -2\} < 0$, contradicting Proposition 4.2's kernel-verified fact that $6Q_{\mathrm{int}}(K) \ge 0$ across all 633 configurations! Minimal buried wheels achieve $r = 2d - 2$ (such as `P_00` at $r = 8$ for $d = 5$) precisely *because* two non-adjacent rim vertices can have degree 5 without creating a Birkhoff diamond (and $W_5$ itself is not reducible). Also, consider toning down the title of Proposition 4.2 ("Quantized Sixth-Turn Patch Folding"): it is a clean two-line application of $V - E + F = 1$ to $K$ and $G_{\mathrm{int}}$.

##### M4. False claim that interior degrees in `rsst633Configs` lie in $\{5, 6, 7, 8\}$ (Section 8.1, p. 35; Section 8.3, p. 36)

Both **Section 8.1 (p. 35, line 2)** and **Section 8.3 (p. 36, lines 2–5)** state that interior vertices in `rsst633Configs` have degrees $d_v \in \{5, 6\}$ or negative-curvature saddles $d_v \in \{7, 8\}$.

In fact, parsing `DischargingData633.rsst633Configs` directly gives the interior degree census:
$$5:\; 2{,}793,\quad 6:\; 1{,}399,\quad 7:\; 819,\quad 8:\; 255,\quad \mathbf{9:\; 55,\quad 10:\; 11,\quad 11:\; 1}.$$
Exactly **67 configurations** in `rsst633Configs` (`cf_566` through `cf_632`) contain an interior vertex of degree $9$, $10$, or $11$ (e.g., `cf_566` has $r=10, m=7$, degrees `[9,5,5,5,5,5,5]`; `cf_632` has $r=12, m=9$, degrees `[11,5,5,5,5,5,5,5,5]`). The prose evidently confused the *non-center clamping/sender threshold* $d \le 8$ (`schemas35` and `hv >= 1` in `EmbWitnessPure.lean`, where `hv = 0` permits arbitrary center hub degree) with the interior vertex degrees of the configurations.

##### M5. Speculative and muddled geometric analogies in Section 8 (pp. 34–37)

Section 8 currently reads like an unedited brainstorm of mathematical buzzwords that have no deductive connection to the proof and frequently misstate the geometry:
1. **Klein's modular curve $X(5)$ numerology (Section 8.1, pp. 34–35):** $M = 10$ is merely RSST's integer clearing denominator for LP rule weights ($1/5 = 2/10$, $1/10 = 1/10$). Observing that $\mathrm{lcm}(6, 10) = 30$ equals the edge count of the icosahedron and invoking Felix Klein's level-5 modular curve $X(5) = \overline{\mathbb{H}/\Gamma(5)}$ is pure numerology (the icosahedron has 30 edges because $5V = 2E$ and $6V - 2E = 12 \implies V = 12, E = 30$, regardless of whether discharging weights are scaled by $M = 10$, $M = 15$, or rational numbers). Please delete this analogy.
2. **Belyi cover $\beta_T$ vs. the disphenoid pillowcase quotient $K_4 / V_4$, and Turaev–Viro $6j$-symbols (Section 8.2, p. 35):** Realizing $K_4$ as a rhombic disphenoid on alternating corners $(\pm a, \pm b, \pm c)$ of a box ($a > b > c > 0$) so $\mathrm{Isom}^+(K_4) = V_4$ and $K_4 / V_4 \cong S^2(2,2,2)$ (the $(2,2,2)$ pillowcase orbifold, unfolded into two triangles) *is* a genuinely nice elementary geometric picture of Kempe color-pair involutions. **However**, Section 8.2 conflates two different maps: the canonical barycentric Belyi cover $\beta_T : S^2 \to \mathbb{P}^1$ of degree $2|F(T)|$ (vertices $\mapsto 0$, edge midpoints $\mapsto 1$, face centers $\mapsto \infty$) exists on *every* triangulated surface of *any* genus (including `k5TorusRotation`!) regardless of 4-colorability, whereas composing a proper 4-coloring $c : T \to K_4$ with $\pi_{V_4} : K_4 \to S^2(2,2,2)$ yields a degree-$|F(T)|$ orbifold covering sending *every* vertex to the single orbifold vertex and the three $V_4$ edge-color-difference classes to the three order-2 cone points! Furthermore, `forgetVertex` is boolean existential quantifier elimination ($\exists$), not a 3-manifold quantum state sum like Turaev–Viro $6j$-symbols ($\sum$). Keep the disphenoid/pillowcase explanation of $V_4$ (untangled from $\beta_T$), and drop Turaev–Viro.
3. **Thurston's $\mathbb{B}^9 / \mathrm{PU}(1,9;\mathbb{Z}[\zeta_6])$ [44], Schwartz [37], and Hadwiger–Nelson (Section 8.3, pp. 35–36):** Neither Thurston's complex-hyperbolic cone-manifold moduli space [44] nor Schwartz's polyhedral coloring cones for octahedral/Eisenstein sphere triangulations [37] plays any mathematical role here: `rsst633Configs` are local combinatorial discs with $d_v \ge 5$ (no degree-4 octahedral vertices, no $\mathbb{Z}[\zeta_6]$ holonomy or developing maps, and interior saddles up to $d_v = 11$). Likewise, Isbell's 7-coloring for the continuous Euclidean unit-distance Hadwiger–Nelson problem ($\chi(\mathbb{R}^2) \in \{5,6,7\}$) restricts non-adjacent points at metric distance $1$ and is unrelated to planar graph coloring. Cut Hadwiger–Nelson, and if [44, 37] are mentioned at all, keep it to a one-sentence contrast noting that flat degree-6 vertices carry zero Euler charge here just as they carry zero curvature in equilateral cone metrics, without claiming `rsst633Configs` sit inside $\mathbb{B}^9$.
4. **Beraha constants vs. integer Farkas nullspace certificates (Section 8.4, pp. 36–37):** Beraha numbers $B_n = 4\cos^2(\pi/n) \to 4$ govern complex/quantum Tutte–Temperley–Lieb specializations where signed multiplicities cancel, whereas Layer 4A operates over the idempotent boolean semiring $(\{0,1\}, \vee, \wedge)$. By contrast, the **final paragraph of Section 8.4**—observing that retaining exact integer coloring multiplicities over the planar non-crossing partition subspace yields Kempe-free linear Farkas nullspace certificates on small D-reducible configurations ($6 \le r \le 10$)—is concrete, mathematically meaningful, and well worth keeping as the forward-looking conclusion of a much shorter Section 8.

---

#### 4. Minor Discrepancies, Stale Metrics, and Reproducibility Fixes

1. **`spokeGadget` invocation count (Section 4.1, p. 16):** Page 16 states that `spokeGadget` ($z \ge 1000$) in `K3SynthExec.lean` *"is invoked 52 times across 35 programs: 17 times to encode genuine open-boundary hinge spokes ... and 35 times when the greedy triangle-ear compiler peels an interior spoke..."* Direct inspection of `K3SynthExec.lean` (confirmed by `verify_standalone.py` Step `[2/4]`) shows **54 invocations across 52 programs** (50 programs invoke `spokeGadget` once, and 2 invoke it twice). Evidently `52` programs was misread as `52` total invocations ($52 - 17 = 35$).
2. **Stale rule-only vs. witness-DFS split in Table 7 (p. 26) and Figure 3C caption (p. 23):** Table 7 and Figure 3C report `25,823` rule-only link words (`23,855` depth-0 + `1,968` rule-only DFS) and `13,412` witness-bearing B&B trees (`25,823 + 13,412 = 39,235`). Running `verify_standalone.py` / `generate_from_first_principles.py` live from `schemas35` and `rsst633Configs` outputs **`27,471` zero-witness words (`23,855` depth-0 + `3,616` rule-only DFS) and `11,764` 2-ball B&B words** (`27,471 + 11,764 = 39,235`). Inspecting `build_paper_assets.py` lines 909–969 shows why: after `CertD05..14.lean` were removed in favor of `DampedDeg05..14.lean`, `build_paper_assets.py` fell back to stale `prev_metrics` values rather than querying the live solver.
3. **`verify_standalone.py` path bug in Step `[4/4]` (`verify_standalone.py:1800`, `generate_from_first_principles.py`):** While `verify_standalone.py` resolves `REPO_ROOT` dynamically if unpacked outside `referee_kit/`, Step `[4/4]` imports `generate_from_first_principles as gfp`, whose module-level `REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))`, `DISC_DIR`, and `FAST_DIR` are hardcoded to assume `python/` lives inside `lean/referee_kit/`. Propagating `vs.REPO_ROOT` to `gfp` (or adding `--repo-root`) fixes `FileNotFoundError` immediately, after which all 4/4 standalone checks pass cleanly.
4. **Module and line-count mismatches:**
   - **Page 4 (Section 1.3):** States `FourColor/ClassicalPlanarInterface.lean` is `"24 lines"`; the actual file is **73 lines** (and line 9 of its docstring says `18,035 LOC` for the 61 classical modules vs. Table 2's `18,129 LOC`).
   - **Page 30 (Section 7.1):** States `"all 219 Lean 4 source files across the entire research repository (97,214 lines)"`; the archive actually contains **222 `.lean` files (98,634 lines)** because the three zero-reflection companion modules discussed on pp. 31–32 (`BookShowcase.lean` [573], `K3RewriteSystem.lean` [203], `SimpleEquivalences.lean` [644], totaling `1,420` lines) bring `219 -> 222` and `97,214 -> 98,634`. (The active 215-module cone count of `95,085` LOC is exact.)
   - **Page 30 (Section 7.1 static scan description):** Mention in a parenthetical that `FourColor/Reducibility/CContract.lean:146` defines a pure-syntax local tactic shorthand `macro "dne" ... => `(tactic| Classical.byContradiction ...)` (which expands through `Classical.choice` and does not touch `Lean.Environment`), so an external reader grepping `macro ` understands why it is benign.
5. **Verbatim signature & docstring polish:**
   - **Box 6 (p. 29):** Displays `(clampedLink T' D0)` and monomorphic `fastTangleRegistry633` / `activeCfgs633` in `hasRotOcc_of_verifyEmbPure`, whereas `EmbWitnessToRotOcc.lean:1532` is polymorphic over `{R} (V : VerifiedRotRegistry R) {cfgsById}` and inlines the `List.range` clamped-link map (no `clampedLink` definition exists). Either note that Box 6 abbreviates the inline expression or add `abbrev clampedLink` in Lean.
   - **Stale internal docstrings:** `EmbWitnessToRotOcc.lean:9` says `degree D0.fst <= 150` while line 1536 uses `<= 100`; `K3SynthExec.lean:160` says `72 Base + 2 Derived = 74` (from the earlier $C=586$ checkpoint) above the 79 programs; `TriTrieBench.lean:4` cites "Section 7.2" instead of Section 7.3.
