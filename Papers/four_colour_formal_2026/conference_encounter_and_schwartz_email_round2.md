# Three Hours South of Edmonton: The Banff Lounge Encounter & The Email From Rich Schwartz

*A full four-act screenplay with set direction and contrasting inner monologue, followed by Richard Evan Schwartz's line-by-line strategy email to Kyle Mathewson*

> **Provenance Note:** This document synthesizes the three strictly air-gapped, zero-context **Gemini 4 Carbon (High)** expert review scripts ([01_inoue_review_scene.md](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/blind_reviews_round2/01_inoue_review_scene.md), [02_schwartz_review_scene.md](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/blind_reviews_round2/02_schwartz_review_scene.md), and [03_gonthier_review_scene.md](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/blind_reviews_round2/03_gonthier_review_scene.md)) generated exclusively from the updated 41-page manuscript ([four_colour_formal_2026.pdf](file:///Users/fulkanjou/GraphColour/Papers/four_colour_formal_2026/four_colour_formal_2026.pdf)), the 225 Lean 4 source files, and the 4 Python scripts, cross-verified line by line against the live repository.

---

# PART I: THE SCREENPLAY — *THE PILLOWCASE, THE POTENTIAL, AND THE HIGHWAY NORTH*

## Dramatis Personae

**GEORGES GONTHIER (early 60s)**  
Senior Researcher, INRIA Saclay / Microsoft Research alumnus. Architect of the landmark 2005 Coq formal proof of the Four-Colour Theorem and the 2012 Feit–Thompson Odd Order Theorem; creator of SSReflect. Charcoal merino turtleneck beneath a tailored tweed blazer, rimless rectangular spectacles, a black Waterman fountain pen clipped to a squared Clairefontaine pad. Outwardly courtly, economical, and dryly ironic. Inwardly fiercely protective of precision—carrying both a craftsman's pride in what `gtree.v` and `ctree.v` achieved twenty-one years ago without bignum hardware tricks, and a sudden, disarming awe that someone finally killed `hubcap.v` in three lines of arithmetic.

**RICHARD EVAN SCHWARTZ ("RICH", late 50s)**  
Chancellor's Professor of Mathematics, Brown University. Geometer of polyhedral cone metrics, outer billiards, Thurston's *Shapes of Polyhedra*, and *The Four Color Theorem Meets Shapes of Polyhedra* (`arXiv:2604.12059`). Faded maroon flannel shirt with rolled cuffs, pockets stuffed with thick black Staedtler pigment liners, an oversized 11×14 unlined Strathmore spiral sketchpad tucked permanently under one arm. Outwardly breezy, self-deprecating, allergic to pompous buzzwords. Inwardly a geometric bloodhound who has already spotted a deep group-theoretic bridge that the manuscript walked right past—and who secretly wants his hands on the steering wheel before this paper gets mangled in revision.

**YUTA INOUE (late 20s)**  
Algorithms and Structural Graph Theory researcher, University of Tokyo / National Institute of Informatics (Kawarabayashi Lab). Lead co-author (with Kawarabayashi, Miyashita, Mohar, Thomassen, and Thorup) of the FOCS 2026 $O(n \log n)$ and October 2026 deterministic $O(n)$ linear-time planar four-colouring papers (`arXiv:2603.24880`, `arXiv:2610.39753`). Neat navy cardigan, wire-rimmed glasses, three 0.4 mm Pilot Hi-Tec-C pens lined up in his breast pocket, slightly jet-lagged from Narita–Calgary. Outwardly deferential and meticulously polite to two mathematical heroes. Inwardly steel-spined, acutely protective of the months of blood and 8,202 reducible configurations behind linear-time four-colouring, and privately electrified by an 89-kilobyte secret sitting inside `FourColor/Tangles/`.

---

## Setting

**INT. CORBETT HALL FIRESIDE LOUNGE — BANFF INTERNATIONAL RESEARCH STATION (BIRS), BANFF, ALBERTA — LATE NOVEMBER 2026, 9:20 P.M. MST**

*Midweek evening of the BIRS 5-day workshop **"Discrete Surfaces, Algorithms, and Mechanized Topology."** Outside the tall timber-framed windows, dry Canadian Rockies snow swirls sideways through pine floodlights against the black silhouette of Mount Rundle. Less than four hours northeast up Highway 1 and the QEII lies Edmonton.*

*Inside, the main seminar crowd has drifted downstairs to the pub or back to the MacKay Lodgechalets. A river-stone fireplace crackles low at one end of the lounge. Near the self-serve tea urn and a rolling green chalkboard stands a cluster of deep leather armchairs around a scarred cedar coffee table.*

*AT RISE:*

*GEORGES sits alone in the left leather armchair, coat draped neatly over the arm, fountain pen uncapped above his squared Clairefontaine pad. His laptop screen is angled half-shut beside a porcelain mug of Earl Grey. On the cedar table lies a single printed sheet—Page 25 of a manuscript, covered in neat blue-ink checkmarks down a two-column table of 35 rules.*

*Footsteps creak on the pine stairs. YUTA enters carrying a laptop sleeve and a paper cup of hot water with a green-tea bag tag hanging over the rim. Seeing GEORGES alone by the fire, Yuta hesitates—debating whether he has the nerve to intrude—then gives a small, respectful bow.*

---

## ACT I: THREE INSOMNIACS BY THE FIRE

**YUTA**
Professor Gonthier. Good evening. I hope I'm not interrupting.

*GEORGES glances up—instantly sliding his Clairefontaine pad half an inch over the printed Table 6 sheet with the smooth reflex of a seasoned referee—and offers a warm, tired smile.*

**GEORGES**
Not at all, Dr. Inoue. Please—sit. Your talk this afternoon on handling flat degree-six patches in linear time was admirable. Carsten [Thomassen] warned me in Copenhagen that your group's invariant was subtle; he understated the case.

*YUTA sits opposite him, setting his laptop sleeve carefully on his knees.*

> **YUTA *(inner monologue)***  
> *Georges Gonthier just called our invariant admirable. Don't grin like an undergrad. Also, do NOT fall asleep in front of him—it's 1:20 p.m. Tokyo time in my bloodstream and I only slept three hours because an editor asked me for an urgent technical comment on a 100,000-line Lean 4 archive whose `lakefile.toml` doesn't even declare `SimpleGraph/`.*

**YUTA** *(politely)*
Thank you very much. Actually, watching your lecture yesterday on `gtree` and `ctree` made me appreciate how much cleaner fixed-ring reducibility is when you don't have to maintain Kempe portals dynamically across separator hierarchies.

**GEORGES** *(dryly)*
"Cleaner" is a generous word for sixty thousand lines of Coq 7.3, though in 2004 my machine had half a gigabyte of RAM and no bytecode virtual machine yet, so poverty enforced discipline. *(beat; glancing at the dark rings under Yuta's eyes)* Jet lag from Tokyo?

**YUTA**
Partly jet lag. Partly... an editor asked if I could look over an urgent forty-one-page manuscript before Friday. Graph colouring. With code attached.

*GEORGES's hand stills on his teacup. Neither his posture nor his expression changes—except his left eyebrow rises perhaps two millimetres.*

> **GEORGES *(inner monologue)***  
> *Forty-one pages. Graph colouring. With code attached. Wait. Surely the editorial board sent it to both formal verification and structural algorithms. Let me test the water without breaking confidence first.*

**GEORGES** *(casually, taking a sip)*
Ah. November is the season for ambitious preprints. Hopefully yours at least builds out of the box when one types the standard build command.

*YUTA chokes slightly on his green tea. He sets the cup down fast.*

**YUTA**
Wait—*(catching himself, lowering his voice)*—yours... didn't resolve `SimpleGraph` against upstream `300d0e5357` either?!

*Before GEORGES can answer, the heavy glass hallway door swings open. RICH SCHWARTZ barges in from the cold hallway, stamping snow off his hiking boots, clutching a fresh mug of decaf in two fingers and his 11×14 Strathmore sketchpad under his elbow.*

**RICH**
Man, the wind coming off Sulphur Mountain doesn't mess around! Oh—hey Georges, hey Yuta! Am I crashing a top-secret hypermap summit, or can a humble octagon guy thaw his toes by the fire?

**GEORGES**
Please, Rich. Join us. Dr. Inoue and I were just commiserating over the hazards of modern build systems.

*RICH drops into the middle armchair, plops his sketchpad onto the cedar coffee table—and freezes. Right beside Georges's Clairefontaine pad, half a corner of Georges's printed sheet sticks out, showing the header:*

> `Table 6: Complete list of all 35 positive two-ball discharging schemas (schemas35 in DischargingData633.lean, integer scale M = 10).`

*RICH stares at the corner of the paper. Slowly, he looks up at GEORGES, then across at YUTA. A huge, incredulous grin breaks across his face.*

**RICH**
No. Way. *(pointing a stubby finger at the paper)* `schemas35`?! `M = 10`?! Hold everything—did Dan Kral's editorial board ask *all three of us* to vet Kyle Mathewson's paper?!

*YUTA blinks, stunned. GEORGES looks down at the betrayed corner of Table 6, sighs softly through his nose, and slides his pad off the page with a rueful, defeated smile.*

**GEORGES**
So much for compartmentalized consultation. Yes. Dan wrote to me on Sunday asking for an informal technical assessment before deciding how to handle a hundred-thousand-line Lean submission.

**YUTA** *(staring from one to the other)*
Bojan [Mohar] forwarded me the exact same editorial request on Monday! Because it cited our FOCS and October linear-time papers!

**RICH** *(laughing out loud, slapping his knee)*
And I got pulled in because Section 8.2 has a pillowcase orbifold and Section 8.3 name-drops Bill Thurston and my April polyhedra preprint! *(leaning back, suddenly looking out the dark frosted window toward the northeast)* Wait a second. Guys. Do you realize *where* we are sitting right now?

**YUTA**
Banff?

**RICH**
Alberta! University of Alberta is in *Edmonton*! This guy—Kyle Mathewson, Department of Psychology, Neuroscience and Mental Health Institute, *and* Computing Science—is literally three and a half hours up the highway from this fireplace! Probably sitting in an EEG lab right now wondering if anyone on earth is ever going to read `EmbWitnessToRotOcc.lean`!

> **RICH *(inner monologue)***  
> *Okay, play this smart, Rich. Look at the two guys across this table: Georges Gonthier, the literal godfather of mechanized 4CT, and Yuta Inoue, who just cracked the fifty-year $O(n)$ barrier. Both of them have skin in the game on how this paper cites and compares against their life's work. If I get the two of them comparing notes openly right now, we're going to see every blind spot in this manuscript in stereo.*

---

## ACT II: WHAT ACTUALLY WORKS (AND WHAT KNOCKED THEIR SOCKS OFF)

*GEORGES folds his hands neatly over his knee. His tone is calm, surgical—testing whether the geometer and the algorithmist actually read the code or just skimmed the PDF.*

**GEORGES**
Before we catalogue the wreckage in `lakefile.toml`, let us establish the baseline question one asks of any outsider manuscript on the Four-Colour Theorem—especially one candidly co-developed with large language models. Did either of you find a cheat in the theorem statement?

**YUTA** *(shaking his head immediately, all deference replaced by crisp technical certainty)*
No. That was the first thing I tried to break. I checked whether `RotationSystem.Fills` could secretly exclude hard planar graphs or accidentally admit non-orientable surfaces like $\mathbb{RP}^2$ where $\mathbb{F}_2$-homology misses torsion. It can't—every `RotationSystem` glues two opposite darts `d` and `d.symm` per edge, so the cellular surface $\Sigma(G, R)$ is automatically orientable of some genus $g \ge 0$, where $\dim_{\mathbb{F}_2} H_1(\Sigma_g; \mathbb{F}_2) = 2g$. Vanishing mod-2 first homology is *exact* genus zero on every connected component.

**RICH**
And he didn't leave it at "trust Mac Lane 1937," either! In `SphericalEquiv.lean` he proved the full two-way connected map isomorphism with inductive Tutte `PlaneMap`s—`vertex`, `grow`, `split`—plus $K_5$, $K_{3,3}$, the 5-regular icosahedron, *and* that cute flat-torus counterexample on $K_5$ (`k5TorusRotation_not_fills`) in `SkepticalAudit.lean` where $V - E + F = 5 - 10 + 5 = 0$ passes every local rotation axiom and dies on an explicit non-bounding meridian 3-cycle! And did you read `EulerSharp.lean`?! Forty lines of $\mathbb{F}_2$ rank-nullity!

**GEORGES** *(nodding slowly, a genuine glint of warmth in his eyes)*
And look at *why* `RotationSystem.Fills` paid off everywhere downstream. If you define spherical maps by Euler characteristic $V - E + F = 2c$, deleting an edge forces a painful bridge-versus-chord case split. If you use inductive `PlaneMap`s, deleting an arbitrary interior edge forces you to commute construction history. With `Fills`, an $\mathbb{F}_2$-cycle on $G \setminus e$ extends by zero to $G$, so the face coboundary $c : \mathrm{Face} \to \mathbb{F}_2$ satisfies $c(f_1) + c(f_2) = 0$ across $e$ and descends verbatim to the merged face.

**YUTA** *(leaning forward excitedly, uncapping his black pen)*
Yes! And did you see what that unlocked in `CContract.lean`?! When I saw "SimpleGraph" in the title, I thought for sure he'd hit a brick wall on RSST's 384 C-reducible configurations! Because when you delete the uncontracted interior vertices first, you have a non-triangular cavity, and when you contract $2 \le |X| \le 4$ spoke edges on a *simple* graph, common neighbours create parallel edges!
Look at `Sweep2` in `CContract.lean`—when contracting $\{a, b\}$, if some neighbour $w$ of $b$ is *already* adjacent to $a$, `Sweep2` just deletes $\{b, w\}$ via `eraseEdge` before splicing the fan, *even if $\{a, b, w\}$ was a separating triangle in the intermediate map*! Because `SmallerColorable` only asks for *some* `SphericalMap` on strictly smaller active support whose `SimpleGraph` adjacencies pull a four-colouring back! It doesn't care if the intermediate faces stay triangulated!

> **GEORGES *(inner monologue)***  
> *He noticed `Sweep2` too. Though wait until I show him lines 188 to 466 right above `Sweep2` in `CContract.lean`, where Monsieur Mathewson left the entire dead carcass of `Sweep`1 rotting in the file.*

**GEORGES** *(aloud, dryly)*
Indeed. And splitting the 384 C-reducers into 333 fold-safe `CF` configurations and 51 merged-ring `CM` configurations guarded by `NoClassChord` under `Internally6` is genuinely clean. *(pausing; picking up the printed sheet from the cedar table)*
Still, if I have to name the single passage in those hundred thousand lines that made me put my pen down... it is `SphericalKirchhoffKarp.lean`.

*Both RICH and YUTA smile instantly.*

**RICH**
Three lines of `omega` for every vertex of degree $d \ge 15$! `10 * (6 - d) + 6 * d = 60 - 4 * d ≤ 0`, tight on the all-fives bracelet `[5^{15}]`, zero negative rule weights, Karp potential $\Phi \equiv 0$! Georges—didn't RSST's high-degree hub-cap bounds take you a small eternity in Coq?

**GEORGES** *(with quiet, rueful honesty)*
Months, Rich. `hubcap.v` and the signed sector pairings in Coq were a purgatory of indices. *(looking down at Table 6)* Do you see *how* he forced $\Phi \equiv 0$? I checked `DampedB2Core.lean` by hand. Every sender in his 66 rules has degree $n_U \le 8$, so hubs of degree $d \ge 9$ never lose a tenth-unit of outflow. And out of all 66 rules, he capped receiver degrees at $\le 11$ on *every* auxiliary rule except four universal rules—so at $d \ge 15$, each incoming spoke brings at most $+4$ along the spoke plus $+2$ across shared hats when adjacent 1-ring neighbours have degree $5$. Pointwise $\le 6$ per spoke. No cycle-mean shifting needed at all.

> **GEORGES *(inner monologue)***  
> *Say it plainly to yourself, Georges: you wish you had thought of re-optimizing the RSST rule table before formalizing `discharge.v` in 2004. Back then we treated Robertson, Sanders, Seymour, and Thomas's 32-rule table as holy writ because our mission was to verify* their *proof. This neuroscientist didn't treat RSST as holy writ—he threw a Benders cutting-plane LP at it until the high-degree tail evaporated. That took nerve.*

---

## ACT III: PULLING THE THREADS — EVERYTHING OUR SHORTSIGHTED TUNNEL VISION MISSED

*RICH flips open his big 11×14 Strathmore sketchpad on the cedar table, uncapping a thick black Staedtler marker.*

**RICH**
Okay—so we all agree the guy climbed Everest for real, zero `sorry`, zero `native_decide`, totally honest `IsPlanar`, genuinely killer ideas in homology, `Sweep2`, 4-pole tangles, `walkRightPure` hat pinches, and `schemas35`.
*Now*—why am I simultaneously thrilled out of my skull and wanting to shake him by the shoulders?! Because you can tell *exactly* what happened psychologically when he wrote this!

**YUTA** *(nodding instantly)*
Tunnel vision on getting `UnconditionalFourColor.lean` to exit 0 with zero `native_decide`.

**RICH**
Bingo! He spent months wrestling the Lean 4 kernel and his AI coding assistants to get `#print axioms SimpleGraph.IsPlanar.colorable_four` down to `[propext, Classical.choice, Quot.sound]` with zero `native_decide` and zero snapshots—which is an *amazing* technical flex—and the moment that final theorem compiled at 10 p.m., he bolted a 41-page paper around that single trophy without stepping back ten feet to look at the holes, the leftovers, and the giant mathematical bridges sitting right next to his boots!

**YUTA** *(pulling his Kokuyo B5 grid pad from his laptop sleeve, flipping to Page 1 of his red-ink notes)*
Let's list them! Start with the front door—reproducibility!
1. Pages 2, 6, 31, and 37 tell the referee four times to run `referee_kit/run_kernel_audit.sh`. **It's not in the packet**—well, `build_incremental.py` is there, so you can piece together what `run_kernel_audit.sh` did, which makes it *worse*: look at *why* he needed a custom Python builder `build_incremental.py` in the first place!
2. Every file in `SimpleGraph/` declares `Mathlib.Combinatorics.SimpleGraph.PlaneMap.*`, while `lake-manifest.json` pins vanilla upstream Mathlib `300d0e5357`, and `lakefile.toml` doesn't even have a `[[lean_lib]]` target for `SimpleGraph/`! So `build_incremental.py` literally copies `.lean` files into `FourColor/.build_deps/.l1_src/Mathlib/...` behind Lake's back! Anyone who clones the repo and runs `lake build` hits `unknown module prefix 'Mathlib.Combinatorics.SimpleGraph.PlaneMap'` on line 1!
3. And right there in `lakefile.toml` lines 20 and 25: `precompileModules = true` on `FourColorTangles` and `FourColorImmersion`—which compiles C shared libraries for `--load-dynlib`, flatly contradicting Page 31's claim of compiling cleanly without C object files or `--load-dynlib`! Plus `globs` on line 32 excludes all four showcase modules (`BookShowcase`, `K3RewriteSystem`, `SimpleEquivalences`, `ConstructiveShowcase`)!

**GEORGES** *(reaching for his Clairefontaine pad, a faint, surgical smile appearing)*
Allow me to add the archaeological fossils inside the Lean source itself.
Did either of you inspect why Page 31—and line 281 of `verify_standalone.py`—carries a special exemption for `"the sole custom syntax shorthand in the cone, macro \"dne\" in pre-cut CContract.lean"`?

**RICH**
I saw `allowUnsafeReducibility` in `VerifiedRot633.lean`—which evaded his `\bunsafe\b` word-boundary regex in `verify_standalone.py`, even though it's harmless elaborator locking and he really ought to disclose it in Section 7.1—what's the story with `macro "dne"`?

**GEORGES**
Open `FourColor/Reducibility/CContract.lean` at line 188 through line 466, and lines 770 through 822. Before he invented `Sweep2` and `contract_edge'`, he wrote an earlier engine—`Sweep`, `contract_edge`, and `contract_subgraph1`—which assumed intermediate maps stayed triangulated. When multi-edge contractions broke triangulation, he wrote `Sweep2` below line 468 using *zero* macros... and **never deleted the 330 lines of dead `Sweep`1 code above it**! `macro "dne"` on line 329 has *zero* live callers! He wrote an exemption into his Python trust scanner and a footnote into his manuscript to excuse a macro inside dead code!

*RICH barks out a laugh; YUTA covers his face with one hand, laughing too.*

**GEORGES** *(continuing smoothly, ticking items off with his fountain pen)*
And there are two deeper places where his prose in Section 4.3 and Section 7.3 does not match what the kernel actually executes—and I care about both of these a great deal:
- **First, `PureTangleKempe.lean` versus `K3SynthDict79` / `K3SynthMarked200`:** In Section 4.3 (p. 20), he writes as though evaluating the 633 Kempe certificates in `PureCerts00..63` looks up pre-synthesized bitmasks in the `17,620`-entry `dict79Exec` table and `mdict200`. Look at `PureTangleKempe.lean` lines 3280–3385! At certificate runtime, `evalGluingWordMask` and `evalMarkedWordMask` do **not** read `canonTable` or `mdict200`—they run **bit-parallel atom-local backtracking** (`capDfs` and `bimodDfs` over $m_{\mathrm{local}} \le 8$) across all $3^{r-1}$ ring colourings simultaneously! Where `dict79Exec` (`seedK3`) and `mdict200` actually enter is in `PureTangleSoundness.lean`, routing local witness extraction and `XCompat` completeness deductively through `seedK3`! There is *zero* soundness bug—both halves are 100% kernel-checked—but describing runtime bit-parallel `capDfs` as static table lookup will mislead anyone reading the code.
- **Second, `TriTrieBench.lean` in Section 7.3 (Table 9):**

*GEORGES takes off his spectacles for half a second. Beneath his polite French composure, a flash of genuine creator's pride surfaces.*

> **GEORGES *(inner monologue)***  
> *Be fair to him, Georges—he actually went to the trouble of implementing `ChromTrie` to test my 2004 coupled `gtree`/`ctree` architecture in Lean 4's pure term reducer. Almost nobody in twenty years has read `chromogram.v` closely enough to try. Which is precisely why I will not let a flawed `O(|C'| \cdot r)` leaf-union loop stand in print as a representation of my algorithm.*

**GEORGES** *(aloud, measured)*
In Section 7.3, he compares his `Nat` Pascal-butterfly Kempe sweep against a "coupled dual-trie `TriTrie × ChromTrie` mirroring Coq 2005's `gtree` + `ctree`." Look at lines 562–595 of `TriTrieBench.lean`. In `restrictCoupledS1`, at *every surviving leaf* of `ChromTrie`, his code reverses the chromogram list, allocates a brand-new depth-$(r-1)$ singleton `TriTrie` from scratch (`gramToTrieS1`), and calls `trieUnion` hundreds of times per colour-pair round! In Coq 2005 (`gtree.v`, `ctree.v`), `gtree_sub` walks `gtree` and `ctree` *simultaneously top-down in a single structural pass*, pruning `gtree` in place without ever materializing singleton tries! Moreover, his `kempeRoundCoupled` only prunes `ChromTrie` against the `s1` swap—omitting `swap12` and `swap13`! And yes, Lean's `Nat.land` and `Nat.shiftLeft` still win at $r = 14$ because Lean's C++ kernel delegates `Nat` bitwise ops to C-compiled `libgmp` (`mpz_t`) on 200-kilobyte integers—which he should also state candidly as a TCB comparison, since Coq 8.0 used pure symbolic constructors with zero `libgmp`! His Pascal-butterfly `StrideOp` engine (`3^{r-1} = \sum \binom{r-1}{k} 2^k` + $\mathbb{F}_2$ RREF matching tries) is *brilliant*; it does not need a handicapped baseline.

**YUTA** *(jumping in, tapping Box 4 on his screen)*
And right next door to `K3SynthMarked200.lean`—look at Box 4 on Page 17! He makes a huge philosophical deal out of "synthesizing every configuration from a single proper triangle `seedK3` without any binary edge primitive." Which works on the 79 prime D-tangles because every D-tangle contains at least one triangle. **What happens in `mdict200` when contracting spoke edges $X$ collapses every triangle in a marked C-quotient atom down to a single bare edge or tree?!**
Open `K3SynthMarked200.lean` line 30! He quietly wrote:
```lean
def seedEdge (u v z : Nat) : K3Prog := .forgetVertex (.seedK3 u v z) z
```
with dummy vertex `z ≥ 1000`, plus `spokeGadgetFlex` on line 34! Mathematically, that's *great*—over a 4-element colour set, $\exists c_z \in \mathrm{Fin}\,4, \mathrm{properTri}(c_u, c_v, c_z) \iff c_u \neq c_v$, so ternary proper-triangle primitive-positively defines binary $\neq$ even for triangle-free graphs! Why hide `seedEdge` from Box 4 and pretend every atom starts on an actual triangle?!

**RICH** *(grinning)*
Exactly! Stop selling `seedK3` like mysticism—call it what it is: primitive-positive definability in $\mathrm{CSP}(\mathrm{Fin}\,4, \neq)$ powering a verified bounded-pathwidth variable-elimination compiler!

*YUTA suddenly hesitates, looking down at his grid pad. His fingers tighten slightly around his blue pen.*

> **YUTA *(inner monologue)***  
> *Should I say the next two things out loud? If I tell them that his 4-strand tangle + `PeriodicPack` architecture scales sublinearly in configuration count—that 89 KB for 633 configurations means you could formally verify our entire 8,202-configuration linear-time set in under a megabyte of Lean—Rich or Georges might tell him to go formalize our FOCS paper before our own group ever touches Lean! No... wait. That's small-minded. Science isn't turf hoarding, and besides, look what else he missed right inside `SimpleGraph.IsPlanar` and `ConstructiveShowcase.lean`!*

**YUTA** *(looking up earnestly)*
There are two structural graph-theory blind spots too—places where he stopped five yards short of the finish line because he only cared about `IsPlanar.colorable_four`:
1. **Look at `SimpleGraph.IsPlanar` in `SphericalEquiv.lean` (line 1429):** First, Boxes 1 and 2 in the PDF omit `[DecidableEq V]` from the printed signatures—which won't even elaborate as printed unless he discharges `DecidableEq V` via `Classical.decEq V`! Worse, he only proved `IsPlanar` is closed under spanning subgraphs (`H ≤ G` on fixed `V`) and isomorphism. He **never proved `IsPlanar` is closed under induced subgraphs, vertex deletion, or edge contraction (graph minors)**—even though `dropLastIsolated` in `SphericalMap.lean` and `contract_edge'` in `CContract.lean` *already* prove all the rotation surgery! With ~100 lines of glue, `SimpleGraph.IsPlanar` becomes **minor-closed** (`IsMinor H G → G.IsPlanar → H.IsPlanar`), which immediately upgrades `¬ K₅.IsPlanar` and `¬ K₃,₃.IsPlanar` from two toy graphs on `Fin 5` and `Fin 3 ⊕ Fin 3` into the **full forward Wagner/Kuratowski minor-exclusion theorem for every finite graph**!
2. **And look at `ConstructiveShowcase.lean` and Section 8.3:** On Page 5 and Page 33, calling `computeFourColoringFromTree` "executable four-colouring" blurs a huge algorithmic distinction: it only lifts a colouring along an *externally supplied* `ReductionTree` (tested up to $n = 12$ on the icosahedron!). He hasn't wired constructive separator search + `schemas35` positive-vertex finding + `DampedB2` matching + `StrideOp` Kempe trace-back into an end-to-end executable `SphericalMap n → Coloring` function in Lean! *And* in Section 5.1 and Remark 4.3, when he talks about flat degree-6 Euclidean spacers (`6 - 6 = 0`) and his radius-2 locality wall at $C = 586$, he completely misses *why* our linear-time papers needed 8,202 configurations—because Euler's $+12$ global surplus gets diluted across arbitrarily wide flat degree-6 sheets and $d \ge 15$ hubs so local discharging only finds $O(1)$ reducers per pass—while *simultaneously* missing that his 79-atom 4-strand tangle factorization (`89 KB` for 633 configs!) is the exact sublinear dictionary that makes machine-checking an 8,202-configuration linear-time reducer family feasible!

*GEORGES whistles very softly—for Georges Gonthier, the equivalent of a standing ovation.*

**GEORGES**
Minor-closure of `IsPlanar` almost for free from `contract_edge'`. He really was running with blinders on toward `colorable_four`. *(turning to Rich)* And now, Rich—you have been drawing triangles and exact sequences on that sketchpad for ten minutes with the expression of a cat who found an unlocked creamery. What did he miss in Section 8?

---

## ACT IV: THE $A_4 = V_4 \rtimes \mathbb{Z}_3$ REVELATION & THE PACT

*RICH spins his 11×14 Strathmore sketchpad 180 degrees around on the cedar table so GEORGES and YUTA can read it right-side up. Across the heavy white paper, drawn in bold black Staedtler ink, is a split diagram: on the left, a non-equilateral rhombic disphenoid $K_4$ collapsing 4-to-1 onto a triangular pillowcase orbifold $S^2(2,2,2)$; on the right, an equilateral sphere triangulation with black/white $\pm 1 \pmod 3$ signs inside its faces and six degree-4 cone points; across the top, boxed in double lines:*

$$1 \longrightarrow V_4 \longrightarrow A_4 \longrightarrow \mathbb{Z}_3 \longrightarrow 1$$

**RICH** *(tapping the page, voice dropping half an octave with pure mathematical electricity)*
First, two quick embarrassments I caught on Page 19 and Page 37 before the big thing:
- On Page 19 (Proposition 4.2, `.tex` line 401), he proves $6\,Q_{\mathrm{int}}(K) = \sum_{v \in \mathrm{Int}(K)} (6 - d_v) \in \{0,1,2,3,4,5,6\}$ and calls $6\,Q_{\mathrm{int}} \le 6$ *"at most one hemisphere turn."* That's a geometric portmanteau! In equilateral flat-cone metrics ($\kappa_v = \frac{\pi}{3}(6 - d_v)$), six sixth-turns is $2\pi$: **one full turn** of angular holonomy, which is **one hemisphere's worth of Gaussian curvature** out of $4\pi$ on $S^2$! Plus, in his 67 high-degree interior hub configs (`cf_566..632`, $d_v \in \{9,10,11\}$), the hub isn't positively folded—it's a **hyperbolic saddle** ($\kappa_v \in \{-\pi, -4\pi/3, -5\pi/3\}$) overcompensated by surrounding degree-5 cones!
- On Page 37 (Section 8.2, `.tex` line 779), he cites `bij_fin4_xor in SingleRuleK3.lean`. **That identifier does not exist anywhere in the codebase!** He meant `colorXor` / `fourthColor` in `SingleRuleK3.lean` and `fin4EquivZMod2Prod` in `SimpleEquivalences.lean`!

*RICH leans in, placing both palms flat beside the sketchpad.*

**RICH**
Now look twenty lines down Page 37—Section 8.2 right above Section 8.3!
In Section 8.2, Kyle inscribes $K_4$ in a $a > b > c$ box as a rhombic disphenoid so the orientation-preserving symmetries drop from the tetrahedral group $A_4$ down to the Klein four-group $V_4 \cong \mathbb{F}_2 \times \mathbb{F}_2$, and takes the quotient $K_4 / V_4 \cong S^2(2,2,2)$—a 1-vertex, 1-face pillowcase orbifold whose single face is `seedK3` and whose three folded edges are the non-zero Klein-four differences $V_4 \setminus \{0\}$, matching his $\mathbb{F}_2 \times \mathbb{F}_2$ theorems in `SimpleEquivalences.lean`.
Then, **literally three sentences later in Section 8.3**, he tosses off a one-line parenthetical citing Thurston `[42]` and my April paper `[35]` as *"Schwartz's recent polyhedral cone analysis of non-negatively curved $d_v \le 6$ sphere triangulations"*!

First of all, generic $d_v \le 6$ sphere triangulations are Thurston's 9-complex-dimensional **icosahedral $(6,\dots,6,5^{12})$** stratum—my paper `[35]` is specifically on the 4-complex-dimensional **octahedral $(6,\dots,6,4^6)$** stratum (six degree-4 cone vertices of curvature $+2\pi/3$ each), where 4-colourings organize into rational polyhedral cones $\mathcal{C}_\tau$ over the **Eisenstein lattice $\mathbb{Z}[\omega]$** ($\omega = e^{2\pi i/3}$)!
Second—**look at WHY his pillowcase $K_4 / V_4$ and my Eisenstein cones are the TWO HALVES of the exact same group extension!**

*GEORGES leans forward sharply, eyes locking onto $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$. YUTA's eyes go wide.*

**RICH**
Every proper 4-colouring of a triangulation $T$ is a non-degenerate simplicial map $c : T \to K_4$!
The orientation-preserving automorphism group of $K_4$ is $A_4 = V_4 \rtimes \mathbb{Z}_3$:
1. **Take the normal subgroup $V_4 \cong \mathbb{F}_2 \times \mathbb{F}_2$:** Quotienting $K_4 \to K_4 / V_4 \cong S^2(2,2,2)$ kills the 4 vertices to 1 vertex and the 4 faces to 1 triangle (`seedK3`), leaving the 3 edge-difference classes $V_4 \setminus \{0\}$. That's Tait's 3-edge-colouring and Kyle's entire `SimpleEquivalences.lean` over $\mathbb{F}_2$!
2. **Now take the quotient $A_4 / V_4 \cong \mathbb{Z}_3$!** Pull back the orientation of $K_4 \subset S^2$ along $c : T \to K_4$! Every triangular face $f$ of $T$ maps onto a face of $K_4$ either orientation-preserving ($\epsilon_f = +1 \in \mathbb{F}_3^\times$, black) or orientation-reversing ($\epsilon_f = -1 \in \mathbb{F}_3^\times$, white). Around every interior vertex $v$ of $T$, the $\mathbb{Z}_3$ rotational holonomy around $v$ must be trivial:
$$\sum_{f \ni v} \epsilon_f \equiv 0 \pmod 3!$$
That's **Percy Heawood's 1898 $\mathbb{F}_3$ face-sign theorem**! And *when* does a mod-3 Heawood face-sign assignment $\epsilon : \mathrm{Face}(T) \to \{\pm 1\} \subset \mathbb{F}_3^\times$ lift from $\mathbb{Z}_3 = A_4 / V_4$ back across $V_4 \cong \mathbb{F}_2 \times \mathbb{F}_2$ to an actual 4-colouring $c : T \to K_4$?!
**Precisely when the $V_4$-valued monodromy on 1-cycles vanishes—which on a triangulated surface follows directly from $H_1(\Sigma(T, R); \mathbb{F}_2) = 0$, literally Kyle's `RotationSystem.Fills`!!**

*Silence falls around the cedar table except for the snap of a pine log in the fireplace.*

**GEORGES** *(softly, staring at the sketchpad)*
*Mon Dieu.* Let me check the monodromy step in my head. Given $\epsilon : \mathrm{Face} \to \{\pm 1\}$ with $\sum_{f \ni v} \epsilon_f \equiv 0 \pmod 3$, a dart step across an edge flips between two faces: if their signs $\epsilon_{f_1}, \epsilon_{f_2}$ are opposite, the target $K_4$ map folds across their shared edge (preserving edge colours, trivial permutation); if $\epsilon_{f_1} = \epsilon_{f_2}$, it rotates by a 3-cycle in $A_4$! Around every single vertex $v$, $\sum \epsilon_f \equiv 0 \pmod 3$ forces the local monodromy around $v$ in $A_4$ to be the identity, so you get a flat $A_4$-bundle—nay, since every edge transition changes parity or twists in $\mathbb{Z}_3$ whose global $\mathbb{Z}_3$-holonomy already vanishes on any orientable triangulation, the residual obstruction lives strictly in $H^1(\Sigma; V_4) = H^1(\Sigma; \mathbb{F}_2 \times \mathbb{F}_2) = 0$ under `RotationSystem.Fills`!

**RICH** *(beaming)*
YES!! `SimpleEquivalences.lean` is missing the entire $\mathbb{Z}_3$ half of $A_4 = V_4 \rtimes \mathbb{Z}_3$! He formalized the $\mathbb{F}_2 \times \mathbb{F}_2$ pillowcase half in `SimpleEquivalences.lean` without importing a single discharging rule, and in ~250 lines on top of `RotationSystem.Fills` you can formalize **Heawood's 1898 $\mathbb{F}_3$ face-sign equivalence** right alongside it—completing the exact sequence $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$ in Lean 4 *and* explaining mathematically why cube roots of unity $\omega \in \mathbb{Z}[\omega]$ govern Thurston's Eisenstein cone parameters in `[35]`!

*YUTA looks from the sketchpad to RICH to GEORGES, visibly overwhelmed by how all three pieces—formal proof architecture, structural graph minors/algorithms, and tetrahedral/Eisenstein geometry—just clicked into a single unified picture.*

**YUTA**
Wait... think about what happens if we just send three separate referee memos back to Dan Kral's desk on Friday.
I write "Major Revision: `lake build` fails out of the box, `IsPlanar` isn't minor-closed, clarify `seedEdge` and `ConstructiveShowcase`."
Georges writes "Clarify `capDfs` vs `canonTable`, fix `TriTrieBench`, delete dead `Sweep`1."
Rich writes "Fix `bij_fin4_xor`, fix 'hemisphere turn', explain $A_4 = V_4 \rtimes \mathbb{Z}_3$."
What will an exhausted solo author in a neuroscience department do when three separate referee reports land in his inbox? He'll patch the minimal diffs in two days just to make the referees go away—and leave half the mathematics on the floor!

> **RICH *(inner monologue)***  
> *There's my opening. Be completely honest with yourself, Rich: you don't just want him not to botch the citation to `2604.12059`—you are dying to build that $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$ Heawood-Eisenstein bridge with him and see Heawood 1898 + minor-closed `IsPlanar` live inside Lean! Ask Georges and Yuta right now if they're okay with me emailing Kyle directly.*

**RICH** *(speaking carefully, looking at Georges and Yuta)*
Hold on. Remember how Dan phrased his email to us? This wasn't an anonymous double-blind journal submission—Kyle's name and `kyle.mathewson@ualberta.ca` are on Page 1, the repo is public on GitHub and Zenodo, and Dan asked us for *pre-formal-handling expert commentary*.
What if—with Dan's blessing, I'll CC or clear it with Dan first thing at 7 a.m.—*I* write directly to Kyle tomorrow morning? Not a vague pat on the head, and not a bureaucratic referee scolding, either. A real, no-BS, line-by-line battle plan pulling together all the blind spots we found—fixing the standalone Lake build so `SimpleGraph/` stops squatting on `Mathlib.*`, proving `IsPlanar` is minor-closed from `contract_edge'`, cleaning out the dead `Sweep`1 / `dne` macro and `CertD*` fossils, making `TriTrieBench` a true single-pass coupled walk, clarifying `capDfs` vs `seedK3` and `seedEdge`, connecting flat degree-6 sheets to Yuta's 8,202-config world, *and* laying out the exact proof of Heawood's $\mathbb{F}_3$ face-sign theorem via $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$!

*GEORGES studies RICH over the rims of his spectacles for three quiet beats. A tiny, knowing smile touches the corner of Georges's mouth—he can read Rich's enthusiasm like open source code.*

> **GEORGES *(inner monologue)***  
> *Rich has caught the formalization fever—or at least the $A_4$ fever. And truthfully? A lone neuroscientist in Edmonton who built this monster with AI assistants needs a seasoned mathematician beside him before this goes to *Annals* or *Forum of Mathematics, Pi*. Rich has the generosity, the geometric eye, and zero ego about programming tools. Let Rich make the call.*

**GEORGES**
On two conditions, Rich. First, clear it with Dan Kral before you hit send—Dan will be delighted if a pre-submission rescue spares his referees a broken `lake build`. Second... make sure he deletes lines 188 to 466 of `CContract.lean` and stops libelling my `ctree` inner loop in `TriTrieBench.lean`.

**YUTA** *(smiling warmly, holding up three fingers)*
And third—tell him not to apologize for `seedEdge` in `K3SynthMarked200.lean`, and *please* tell him to connect `contract_edge'` to minor-closure of `SimpleGraph.IsPlanar`! Having a genuine minor-closed `IsPlanar` with Wagner/Kuratowski necessity and the Four-Colour Theorem on top of unmodified `SimpleGraph` in Mathlib4 will be used by every graph theorist in Lean for the next twenty years.

**RICH** *(uncapping his pen, tearing a clean sheet from the back of his sketchpad)*
Deal. Keep talking—give me every exact filename and line number from your notes while the fire's still warm. By the time Kyle pours his first cup of coffee up in Edmonton tomorrow morning, he's going to have a roadmap that turns a brilliant rough diamond into an absolute classic.

*SNOW SWIRLS OUTSIDE THE DARK GLASS AS THE THREE OF THEM LEAN IN OVER THE CEDAR TABLE, LAPTOPS OPEN SIDE BY SIDE. FADE OUT.*

---
---

# PART II: THE EMAIL FROM RICHARD SCHWARTZ TO KYLE MATHEWSON

```text
From:     Richard Evan Schwartz <res@math.brown.edu>
To:       Kyle Elliott Mathewson <kyle.mathewson@ualberta.ca>
Cc:       Dan Král' <dkral@...>
Date:     Tuesday, November 24, 2026, 8:14 AM MST
Subject:  Your Lean 4 Four-Color Theorem manuscript (notes from 3 insomniacs down the road in Banff!)
Attachments: A4_pillowcase_heawood_sketch.pdf (2 pages, scanned Strathmore pad)
```

Dear Kyle,

I'm writing to you from a snowed-in armchair at BIRS in Banff—about three and a half hours southwest of your lab in Edmonton!—with Dan Král's blessing (CC'd here) before your manuscript enters formal journal refereeing.

A surreal coincidence happened here last night. Dan and Bojan Mohar had independently asked three of us attending this week's surface-geometry and algorithms workshop to give an informal pre-handling technical read of your 41-page manuscript (*"A Formal Proof of the Four-Colour Theorem on Combinatorially Embedded Planar Simple Graphs via Chromatic Tangles and Kirchhoff–Karp Discharging"*) and its Lean 4 / Python archive: **Georges Gonthier**, **Yuta Inoue**, and **me**. Around 9:30 p.m. by the Corbett Hall fireplace, we accidentally discovered over lukewarm tea that all three of us had just lost a night's sleep auditing your exact same codebase line by line.

First, let me tell you the headline from all three of us, unambiguously: **what you have built is the real deal, and it is a landmark achievement.**

When any of us opens an ambitious 4CT manuscript from outside combinatorics—especially one that forthrightly discloses heavy LLM collaboration, which all three of us deeply respected—our first reflex is to check whether `IsPlanar` is secretly rigged or whether a hidden compiler axiom is doing the heavy lifting. Yours passed every adversarial check we threw at it:
- Formulating planarity directly on Mathlib's unmodified `SimpleGraph` via single-orbit rotation systems satisfying Mac Lane's mod-2 cellular cycle-filling (`RotationSystem.Fills`, $H_1(\Sigma; \mathbb{F}_2) = 0$), proving the 40-line $\mathbb{F}_2$ rank-nullity sharp Euler bound (`EulerSharp.lean`), and closing the full two-way isomorphism with inductive Tutte `PlaneMap`s (`SphericalEquiv.lean`) + the flat-torus $K_5$ meridian refutation (`SkepticalAudit.lean`) is genuinely cleaner than hypermaps.
- Your triangulation-free `Sweep2` / `contract_edge'` C-contraction surgery (`CContract.lean` + the `333 CF` / `51 CM` split in `CGlueMerge.lean`) and your `walkRightPure` resolution of degree-5 shared-apex $B_2 \to B_3$ hat pinches (`EmbWitnessToRotOcc.lean`) solve nasty simple-graph degeneracies without a single shortcut.
- Above all, Georges literally put his fountain pen down over `SphericalKirchhoffKarp.lean`: re-optimizing RSST's signed 32-rule system into 35 strictly positive 2-ball schemas (`rules66`, $w \in \{1,2\}$, sender cutoff $n_U \le 8$) so that the Karp cycle-mean potential vanishes identically ($\Phi \equiv 0$) and every hub $d \ge 15$ dies in three lines of `omega` ($60 - 4d \le 0$, tight on `[5^{15}]`) is a genuine mathematical advance over RSST, not just a formalization.

**Now for the tough love—and why the three of us wanted me to write to you directly before this goes out to formal referees.**

Because your motivating target was understandably *"get `UnconditionalFourColor.lean` to exit 0 with zero `native_decide` and zero snapshots,"* the codebase and manuscript currently have tunnel-vision scars: an out-of-the-box `lake build` failure on a fresh checkout, dead archaeological code (including the *only* tactic macro in your cone!), places where your prose accidentally misrepresents your own `PureTangleKempe` runtime or handicaps Georges's `ctree` algorithm, and **three major mathematical bridges—minor-closure of `IsPlanar`, flat-sheet / sublinear tangle scaling, and a gorgeous $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$ unification in Section 8—that are sitting inches away from what you already proved.**

We pooled all three of our line-numbered notebooks last night into a single, concrete, 7-sprint battle plan to get this past the goal line at *Forum of Mathematics, Pi* / *Annals*-caliber polish. Here it is, file by file and line by line.

---

### SPRINT 1: Fix Out-of-the-Box `lake build` & Reproducibility Packaging (Mandatory Gatekeeper)

Right now, if a referee downloads your archive and types `lake build`, it fails on line 1. For a zero-trust formalization paper, one-command clean-checkout builds are non-negotiable:

1. **Stop squatting on `Mathlib.Combinatorics.SimpleGraph.PlaneMap.*` without a Lake target (`lakefile.toml` L1–34, `SimpleGraph/`):**  
   All 34 `.lean` files in `SimpleGraph/` use `Mathlib.Combinatorics.SimpleGraph.*` module imports (e.g. `FourColor/ClassicalPlanarInterface.lean` L1), while `lake-manifest.json` L4–13 pins upstream Mathlib `300d0e5357` (which has no `PlaneMap`), and `lakefile.toml` declares *no* `[[lean_lib]]` target for `SimpleGraph/`! Right now `referee_kit/build_incremental.py` L238–308 works around this by copying `SimpleGraph/` into `FourColor/.build_deps/.l1_src/Mathlib/...` behind Lake's back.  
   - **Fix:** Either move `SimpleGraph/` under a clean standalone module root (e.g. `PlanarSimpleGraph.*` or `FourColor.SimpleGraph.*`—you can note in a 1-line comment that the namespace maps 1-to-1 to `Mathlib.Combinatorics.SimpleGraph.*` for future Mathlib upstreaming!) and register `[[lean_lib]] name = "SimpleGraphPlanar"` in `lakefile.toml`, **so `lake exe cache get && lake build` succeeds cleanly with zero custom Python staging**.
2. **Delete `precompileModules = true` (`lakefile.toml` L20, L25):**  
   Lines 20 and 25 set `precompileModules = true` on `FourColorTangles` and `FourColorImmersion`. In Lake, that compiles C shared libraries for `--load-dynlib`, flatly contradicting PDF p. 31 (`four_colour_formal_2026.tex` L673: *"compiled all 217 active modules cleanly from raw `.lean` source text without C object files or dynamic libraries (`--load-dynlib`)"*). Since you use `0` `native_decide` and `0` custom elaborators, delete both `precompileModules = true` lines!
3. **Include the 4 showcase modules & `SkepticalAudit` in `lakefile.toml` (`lakefile.toml` L32):**  
   Expand `globs` (or add a companion `[[lean_lib]]` target) so `BookShowcase`, `K3RewriteSystem`, `SimpleEquivalences`, `ConstructiveShowcase`, `SkepticalAudit`, and `TriTrieBench` are first-class `lake build` targets.
4. **Bundle `referee_kit/run_kernel_audit.sh` & pin a stable Lean release (`lean-toolchain` L1):**  
   PDF Box 1 (p. 2), Section 1.4 (p. 6, `.tex` L171), Section 7.1 (p. 31, `.tex` L673), and Declarations (p. 37) cite `referee_kit/run_kernel_audit.sh` four times—make sure `run_kernel_audit.sh` and `referee_kit/README.md` are always included in the referee tarball alongside the `.py` and `.lean` files, and bump `lean-toolchain` from `leanprover/lean4:v4.35.0-rc3` to a final non-RC release tag (`v4.35.0` or later).

---

### SPRINT 2: Purge the Archaeological Dead Code & Hit Strictly `0` Macros Across All 217 Modules

Georges and Yuta caught several dead fossils left over from earlier iterations:

1. **Delete dead `Sweep`1 in `FourColor/Reducibility/CContract.lean` (L188–466 & L770–822) — and eliminate your ONLY macro!**  
   Look at `CContract.lean` L470: `Sweep2`, `contract_edge'` (L584), and `contract_subgraph_gen` (L742) completely superseded your earlier triangulation-assuming `Sweep`, `contract_edge` (L437), and `contract_subgraph1` (L774), which have **zero callers anywhere in the repository**. Better yet: `set_option hygiene false` + `macro "dne"` on L327–329—the *sole* custom tactic macro in your entire 217-module proof cone, for which `referee_kit/verify_standalone.py` L280–288 and PDF p. 31 (`.tex` L671) carry an awkward special-case exemption—lives *exclusively* inside that dead `Sweep`1 block! Delete L188–466 and L770–822 (~330 LOC), delete the `dne` exemption in `verify_standalone.py`, and claim **strictly `0` custom macros across the entire proof cone**.
2. **Clean dead `buildMatchTrie` in `FourColor/Tangles/PureTangleKempe.lean` (L165–245):**  
   `buildMatchTrie` and its RREF builder helpers on L165–245 are unused at runtime (superseded by `staticTrie2_1_in .. staticTrie2_7_ex` on L247–2600, whose complete Catalan coverage is verified in-kernel by `PureTangleSoundness.checkStaticTriesCover_true` at L8423–8436). Either delete the unused builder from `PureTangleKempe.lean` or add a clear cross-reference comment pointing auditors directly to `PureTangleSoundness.lean` L8423, and state explicitly in Section 4.3 / 7.1 why `staticTrie2_*` is untrusted/kernel-verified.
3. **Remove dead `CertD05..14.lean` hex-shard emission (`referee_kit/generate_from_first_principles.py` L2048–2084, `Makefile` L13, `Papers/four_colour_formal_2026/build_paper_assets.py` L776–809):**  
   `generate_from_first_principles.py` still has `--emit-shards` writing legacy hex-string files `CertD05.lean .. CertD14.lean`, and `build_paper_assets.py` still has dead regex fallbacks for `FastTangleRegistry586` / `Wild*`. Strip those out so running your generator never writes hex files into a repo that proudly enforces `0` hex strings.
4. **Strip stray `#print axioms` and lab-notebook comments from library modules:**  
   Remove live `#print axioms` commands at the bottom of `FourColor/Reducibility/CGlueMerge.lean` (L228–229) and `FourColor/Immersion/Window2BallRigidity.lean` (L475–477) (keep `#print axioms` exclusively in `SkepticalAudit.lean`), and clean internal dev notes (`Long Table, 19 Oct 2026` in `CContract.lean` L4; `921 of the 1,010 on Studio head 3cfd7f18` / `Job 26` in `CGlue.lean` L202–211 and `Window2BallRigidity.lean` L6).

---

### SPRINT 3: Turn `SimpleGraph.IsPlanar` Into a Minor-Closed Mathlib Gem (~100 Lines of Lean)

Yuta spotted a huge low-hanging win in `SimpleGraph/PlaneMap/SphericalEquiv.lean` (L1429–1575) and `FourColor/UnconditionalFourColor.lean` (L82–118):

1. **Drop `[DecidableEq V]` from `IsPlanar` and `IsPlanar.colorable_four`:**  
   Right now `SimpleGraph.IsPlanar` (`SphericalEquiv.lean` L1429) and `SimpleGraph.IsPlanar.colorable_four` (`UnconditionalFourColor.lean` L82) require `[DecidableEq V]`, whereas your printed signatures in Box 2 (PDF p. 9, `.tex` L224) omit `[DecidableEq V]`! Inside `Prop`, you can locally invoke `letI := Classical.decEq V` so `G.IsPlanar` and `G.IsPlanar.colorable_four` require **only `[Fintype V]`**—cleaner for Mathlib users and matching Box 2.
2. **Prove induced-subgraph, vertex-deletion, disjoint-union, and edge-contraction (minor) closure of `SimpleGraph.IsPlanar`:**  
   Currently `SphericalEquiv.lean` only proves spanning-subgraph closure (`H ≤ G` on fixed `V`, `IsPlanar.mono` L1458) and `≃g` invariance (`IsPlanar.iff_of_iso`). Yet you *already* built all the hard machinery:
   - Combining `IsPlanar.mono` (delete incident edges) + `SphericalMap.supportTransport` / `dropLastIsolated` (`SupportTransport.lean`) immediately gives **induced-subgraph / vertex-deletion closure**: `∀ (s : Set V), G.IsPlanar → (G.induce s).IsPlanar`.
   - Combining `SphericalMap` coproduct of rotation systems gives **disjoint-union closure**.
   - Most importantly: `CContract.contract_edge'` (`CContract.lean` L584) *already* contracts any edge of a `SphericalMap` without triangulation assumptions while preserving `Fills`! Wrapping `contract_edge'` + induced-subgraph deletion proves in ~80 lines that **`SimpleGraph.IsPlanar` is minor-closed**!
   - **Immediate payoff:** Your two concrete Kuratowski lemmas (`not_isPlanar_completeGraph_five` and `not_isPlanar_k33` on `Fin 5` and `Fin 3 ⊕ Fin 3`) immediately lift to the **general forward Wagner/Kuratowski theorem** for *every* finite graph $G$: if $K_5$ or $K_{3,3}$ is a graph minor of $G$, then `¬ G.IsPlanar`!

---

### SPRINT 4: Fix the Runtime vs. Soundness Framing, Demystify `seedK3` / `seedEdge`, & Give Georges's `ChromTrie` a Fair Fight

1. **Distinguish `PureTangleKempe` runtime execution from `PureTangleSoundness` `seedK3` routing (Section 4.3, PDF p. 20, `.tex` L415–435; Section 7.1–7.2):**  
   Right now Section 4.3 reads as though checking `PureCerts00..63` in the kernel performs static lookups into the `17,620`-entry `dict79Exec` table and `mdict200`. Georges checked `FourColor/Tangles/PureTangleKempe.lean` L3280–3385: at Kempe certificate runtime, `evalGluingWordMask` (L3373) and `evalMarkedWordMask` (L3381) actually compute `initG0` and `target` via **bit-parallel atom-local DFS** (`capDfs` L3280, `bimodDfs` L3317 over $m_{\mathrm{local}} \le 8$) across all $3^{r-1}$ ring states simultaneously; what makes it fast is **4-strand tangle factorization** ($m_{\mathrm{local}} \le 8$ + 16-state pole transfer) + **bit-parallel `Nat` ops**! Meanwhile, `dict79Exec`, `wheelDict4`, and `mdict200` (synthesized from `seedK3`) are load-bearing in the **deductive soundness & `XCompat` completeness bridge** (`PureTangleSoundness.lean` L4448–4473, L11491–11687; `FastTangleRegistry633.lean` L27–30). State this two-track design explicitly—it's 100% sound and architecturally super clever once explained straight!
2. **Put `seedEdge` and `spokeGadgetFlex` right in Box 4 & frame `K3Prog` as CSP pp-definability (Box 4 & Section 4.1–4.2, PDF pp. 15–17, `.tex` L335–385):**  
   - In `FourColor/Tangles/K3SynthMarked200.lean` L30–36, when spoke contractions $X$ collapse all triangles in a C-quotient atom down to a bare edge or forest, your `K3Prog` starts at `def seedEdge (u v z : Nat) : K3Prog := .forgetVertex (.seedK3 u v z) z` (`z ≥ 1000`) and uses `spokeGadgetFlex`. Don't hide `seedEdge` from Box 4! Show both `seedEdge` ($\exists c_z \in \mathrm{Fin}\,4, \mathrm{properTri}(c_u,c_v,c_z) \iff c_u \neq c_v$) and `spokeGadget` right in Box 4, note why `spokeGadget` succeeds iff palette size $k \ge 4$ (at $k = 3$ it forces $c_w = c_b$!), and tone down any mystical "all 633 interiors come from one single triangle without casework" phrasing in favor of what `K3Prog` truly is: **primitive-positive definability of $\neq$ from ternary proper-triangles over $\mathrm{Fin}\,4$ driving a verified bounded-pathwidth CSP variable-elimination compiler across 283 atom scripts**.
3. **Fix the unfair `TriTrie × ChromTrie` inner loop in `referee_kit/TriTrieBench.lean` (L562–598) & recalibrate Coq 2005 comparisons (Section 1.1, Table 1, Section 7.3, Table 9):**  
   - In `TriTrieBench.lean` L562–567, `restrictCoupledS1` currently visits every surviving leaf of `ChromTrie`, reverses `rgram`, allocates a brand-new depth-$(r-1)$ singleton `TriTrie` (`gramToTrieS1`), and calls `trieUnion` hundreds of times per round—an artificial $O(|C'| \cdot r)$ tree-allocation penalty absent from Coq 2005's `gtree_sub` / `ctree_sub`, which walks `TriTrie` and `ChromTrie` **top-down simultaneously in one recursive pass**! And L584 (`kempeRoundCoupled`) only prunes `C` against `s1` (`[([], B)]`), omitting `swap12 B` and `swap13 B`! Fix `restrictCoupledS1` to do simultaneous top-down recursion + 3-way pruning `(C1, C2, C3)` (it's ~45 lines of Lean; pointer-based WHNF constructor allocation in Lean 4 will *still* scale $\sim 3.8\text{--}4\times$ per ring vertex without `libgmp`, making your Table 9 benchmark rock-solid and bulletproof!).
   - In Section 7.3 (`.tex` L730–748), state candidly as a TCB note that while `decide +kernel` eliminates `native_decide` / C-compiler reflection, Lean 4's C++ kernel accelerates `Nat` bitwise primitives (`land`, `lor`, `xor`, `shiftLeft`) via **`libgmp` (`mpz_t`)** on ~200 KB integers ($3^{13}$ bits), whereas Coq 8.0's `gtree`/`ctree` used pure inductive constructor reduction with zero bignum library.
   - In Section 1.1 & Table 1 (PDF pp. 3–4, `.tex` L112–145), credit Gonthier's 2005 Coq proof accurately for formalizing a continuous rectilinear open-patch $\mathbb{R}^2$ layer (`real.v`, `plainmap.v`) rather than saying "External translation layer" vs. "Direct" without noting right there that `SimpleGraph.IsPlanar` is *combinatorial* planarity (pending Kuratowski sufficiency / Jordan–Schoenflies).

---

### SPRINT 5: Clarify Constructive Extraction, Explain Why $\Phi \equiv 0$ Works by Hand, & Connect to Yuta's Linear-Time World

1. **Be precise about `ConstructiveShowcase.lean` (Abstract, Section 1.2, Section 2.3, Section 7.2, Section 8.1):**  
   `computeFourColoringFromTree` (`FourColor/ConstructiveShowcase.lean` L41) is a choice-free *certificate lifter* given a `ReductionTree` (exercised via `#eval` up to $n = 12$ on the icosahedron); it does not yet search for $\le 5$-separators, scan `schemas35` for a $c_1(v_0) > 0$ hub, match `DampedB2`, and trace back `StrideOp` Kempe swaps on arbitrary `SphericalMap n` inputs inside Lean. State clearly that `ConstructiveShowcase` is a choice-free reduction-tree colourer (or, if you're feeling ambitious later, wiring `schemas35` + `DampedB2` + `StrideOp` into `buildReductionTree : SphericalMap n → ReductionTree` would give a genuine executable $O(n^2)$ `#eval` four-colourer!). Also ensure Section 2.3 doesn't call `SphericalFiveColor.lean` "constructive" where it proves `Prop`-valued `Colorable 5` classically.
2. **Add the 4-sentence hand-checkable reason WHY $\Phi \equiv 0$ holds in Section 5.2–5.3 (`.tex` L505–565):**  
   Georges checked `DampedB2Core.rules66` (L49–116) by hand and loved this: point out to the reader that every rule has sender degree $n_U \le 8$ (so $d \ge 9$ sends $0$), every direct spoke rule (`pos = 0`) except two universal rules (`id = 0` at $n_U=5, w=2$ and `id = 1` at $n_U \in [5,8], w=2$, max sum $4$) caps receiver degree at $n_V \le 11$, and every cross-triangle hat rule (`pos ∈ {1,2}`) except one mirror pair (`id = 11, 12` at $n_U=5, w=1$, max sum $2$) caps receiver degree at $\le 10$! That lets any human reader verify $4 + 2 = 6$ per spoke for all $d \ge 12$ (and $60 - 4d \le 0$ for $d \ge 15$) on the back of a napkin!
3. **Connect flat degree-6 sheets & sublinear tangle scaling to Inoue et al. `[24, 25]` (Remark 4.3, Section 5.1, Section 8.3):**  
   Highlight *why* single-vertex discharging stays $\Theta(n^2)$: vast flat degree-6 sheets ($6 - 6 = 0$) and $d \ge 15$ hubs dilute Euler's $+12$ global surplus so local rules can only guarantee $O(1)$ reducible occurrences globally, which is why Inoue et al. `[24, 25]` expand to 8,202 configurations to bypass flat sheets and extract $\Omega(n)$ parallel reductions per round. Then land the punchline you missed in Section 8.3: because your 4-strand prime-tangle dictionary (`79` prime tangles, `89 KB` of zero-snapshot `PureCerts`) factors configuration interiors along width-2 cuts, **proof size grows sublinearly in configuration count**, making your tangle + `PeriodicPack` engine the natural formal verification backend for machine-checking the 8,202-configuration linear-time catalogue!

---

### SPRINT 6: Exact Line-by-Line Manuscript & Code Errata Sweep

1. **Phantom identifier `bij_fin4_xor` (`four_colour_formal_2026.tex` L779, PDF p. 37, Section 8.2):**  
   Replace `\code{bij\_fin4\_xor} in \code{SingleRuleK3.lean}` (which does not exist anywhere in the repo!) with `\code{colorXor}` / `\code{fourthColor}` (`FourColor/SingleRuleK3.lean` L71–80) and `\code{fin4EquivZMod2Prod}` (`FourColor/SimpleEquivalences.lean` L53).
2. **"One hemisphere turn" & interior hyperbolic saddles (`four_colour_formal_2026.tex` L401–412, PDF p. 19, Proposition 4.2 & Remark 4.3):**  
   In the equilateral flat-cone metric ($\kappa_v = \frac{\pi}{3}(6 - d_v)$), $6\,Q_{\mathrm{int}}(K) \le 6$ equals $2\pi$, which is **one full turn** of angular holonomy AND **one hemisphere's integral Gaussian curvature** (half of $S^2$'s total $4\pi$ Gauss–Bonnet curvature). Untangle the portmanteau *"one hemisphere turn"*, and note explicitly that in your 67 high-degree hub configs (`cf_566..632`, $d_v \in \{9,10,11\}$), the central hub is a **negative-curvature hyperbolic saddle** ($\kappa_v \in \{-\pi, -4\pi/3, -5\pi/3\}$) whose angle excess is overcompensated by surrounding positive-curvature degree-5 cones so net $Q_{\mathrm{int}}(K) \ge 0$.
3. **Disclose `set_option allowUnsafeReducibility true` (`four_colour_formal_2026.tex` L671, PDF p. 31, Section 7.1; `FourColor/VerifiedRot633.lean` L36, 272, 364):**  
   Because `verify_standalone.py` L257 checks `\bunsafe\b`, camelCased `allowUnsafeReducibility` isn't flagged. Add two candid sentences in Section 7.1 explaining that `allowUnsafeReducibility` is used at three places in `VerifiedRot633.lean` solely to attach elaborator `[local irreducible]` locks (analogous to SSReflect's `locked`), and that Lean 4's C++ kernel completely ignores `[irreducible]` attributes during typechecking.
4. **Sync `hd150` vs. `hd100` & document the 3-tier `Nat` slot encoding (`FourColor/Immersion/EmbWitnessToRotOcc.lean` L9 vs. L556, L1536; PDF p. 30, Section 6.2):**  
   Change `≤ 150` to `≤ 100` in `EmbWitnessToRotOcc.lean` L9's module docstring to match `hasRotOcc_of_verifyEmbPure` (`hd100`), and add one sentence in Section 6.2 explaining the disjoint `Nat` tag bands (`< 1000` 1-ring, `1000..1999` 2-ball hats/fans, `2000..2999` `walkRightPure` outer apices, `999999` sentinel).
5. **Dual bridgelessness & Table 8 wrapper names (`four_colour_formal_2026.tex` L683–715, L766):**  
   Keep "bridgeless" explicit in both directions of `faceColorable_four_iff_two_even_subgraphs` (`SimpleEquivalences.lean` L199) in Section 8.1, and note in Table 8's caption where `SkepticalAudit.lean` uses `audit_*` / `kernel_*` wrapper names.

---

### SPRINT 7 (The Fun Part!): Completing Section 8 via $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$, Heawood's 1898 $\mathbb{F}_3$ Theorem, and *Shapes of Polyhedra*

Kyle, when I read Page 37 last night, I nearly jumped out of my chair—because in Section 8.2 (`.tex` L774–780) and Section 8.3 (`.tex` L782) you put two halves of a beautiful geometric theorem **twenty lines apart** without realizing they lock together like puzzle pieces!

First, quick precision fix on `.tex` L782: generic non-negatively curved $d_v \le 6$ sphere triangulations have 12 degree-5 cones and live in Bill Thurston's 9-complex-dimensional **icosahedral $(6,\dots,6,5^{12})$** stratum `[42]`. What I studied in `arXiv:2604.12059` `[35]` is specifically the 4-complex-dimensional **octahedral $(6,\dots,6,4^6)$** stratum (six degree-4 cone points of curvature $+2\pi/3$ each), where 4-colourings organize into combinatorial types $\tau$ parametrized by **Eisenstein lattice points $\mathbb{Z}[\omega]$** ($\omega = e^{2\pi i/3}$) inside rational polyhedral cones $\mathcal{C}_\tau$ ($\dim_{\mathbb{R}} \ge 4$) equipped with an integral area quadratic form $Q_\tau$.

Now look at **why** your Section 8.1 (`SimpleEquivalences.lean`), your Section 8.2 (the rhombic disphenoid pillowcase orbifold $K_4 / V_4 \cong S^2(2,2,2)$), and the Eisenstein $\mathbb{Z}[\omega]$ geometry in `[35]` are governed by one single short exact sequence!

Every proper 4-colouring of a spherical triangulation $M$ is a non-degenerate simplicial map $c : M \to K_4$. Look at the orientation-preserving automorphism group $A_4 = \mathrm{Aut}^+(K_4) = V_4 \rtimes \mathbb{Z}_3$:

$$1 \longrightarrow V_4 \longrightarrow A_4 \xrightarrow{\;\det_{\mathbb{Z}_3}\;} \mathbb{Z}_3 \longrightarrow 1.$$

1. **The Normal Subgroup $V_4 \cong \mathbb{F}_2 \times \mathbb{F}_2$ (Your Sections 8.1 & 8.2):**  
   Deforming $K_4$ into a rhombic disphenoid on a box with $a > b > c > 0$ breaks $A_4$ down to $V_4$. Taking the quotient $K_4 \to K_4 / V_4 \cong S^2(2,2,2)$ collapses the 4 vertices and 4 faces onto a single vertex and a single fundamental triangle (`seedK3`) while preserving the 3 non-zero edge differences $V_4 \setminus \{0\}$—giving Tait's 3-edge-colouring and all three $\mathbb{F}_2$ theorems you formalized in `SimpleEquivalences.lean`!

2. **The Quotient $\mathbb{Z}_3 = A_4 / V_4$ (Heawood's 1898 Theorem & the Eisenstein Bridge):**  
   Instead of quotienting out vertices first, pull back the **2-dimensional face orientation** of $K_4 \subset S^2$ along $c : M \to K_4$! Every triangular face $f = (v_0, v_1, v_2)$ of $M$ maps onto one of the four oriented faces of $K_4$ either preserving cyclic orientation ($\epsilon(f) = +1 \in \mathbb{Z}_3 \setminus \{0\}$, black) or reversing it ($\epsilon(f) = -1 \in \mathbb{Z}_3 \setminus \{0\}$, white). Specifically, identifying $\mathrm{Fin}\,4 \setminus \{0\} \simeq \{1, 2, 3\}$ with cyclic order $1 \to 2 \to 3 \to 1$ around vertex $0$ of $K_4$, a proper triangle $(c_0, c_1, c_2)$ has cyclic Klein-four edge differences $\delta_{01} = c_0 \oplus c_1, \delta_{12} = c_1 \oplus c_2, \delta_{20} = c_2 \oplus c_0$ forming a permutation of $\{1, 2, 3\}$ of sign $\epsilon(f) \in \{\pm 1\} \subset \mathbb{Z}_3^\times$.
   - **Forward direction (`Colorable 4 → HeawoodSigns`):** Stepping cyclically around any vertex $v$ of $M$ with colour $c(v)$, consecutive neighbours alternate around the 3 remaining colours $\{0,1,2,3\} \setminus \{c(v)\}$; each face $f \ni v$ advances around that 3-cycle by $+\epsilon(f) \in \mathbb{Z}_3$. Returning to the starting spoke after a full $360^\circ$ orbit around $v$ forces trivial $\mathbb{Z}_3$-holonomy:
     $$\sum_{f \ni v} \epsilon(f) \equiv 0 \pmod 3!$$
   - **Converse direction (`HeawoodSigns + M.fills → Colorable 4` — zero discharging needed!):** Suppose $\epsilon : M.\mathrm{Face} \to \mathbb{Z}_3$ satisfies $\epsilon(f) \neq 0$ on every triangular face and $\sum_{f \ni v} \epsilon(f) = 0$ at every vertex $v$ of a connected triangulated `SphericalMap` $M$. How do you reconstruct the Klein-four edge-difference 1-cochain $\delta : E(M) \to V_4 \setminus \{0\}$ and lift it to a 4-colouring inside Lean?
     - Notice that $A_4 = V_4 \rtimes \mathbb{Z}_3$ acts transitively on oriented proper triangles, and quotienting by $V_4$ identifies the 3 non-zero Klein-four differences $\{s_1, s_2, s_3\} = V_4 \setminus \{0\}$ with $\mathbb{Z}_3$! Across any interior triangle $f$ with cyclic boundary darts $(d_0, d_1, d_2)$ and sign $\epsilon(f) \in \{\pm 1\}$, the $\mathbb{Z}_3$-labels $\tau(d) \in \mathbb{Z}_3$ of its three edges must step by $\tau(d_{k+1}) = \tau(d_k) + \epsilon(f) \pmod 3$, while $\tau(d^{\mathrm{sym}}) = \tau(d)$ across every shared undirected edge!
     - Around every vertex $v$, walking all incident corners shifts $\tau$ by $\sum_{f \ni v} \epsilon(f) \equiv 0 \pmod 3$, so local $\mathbb{Z}_3$ edge-labelling around every vertex has **zero local monodromy**!
     - What about *global* monodromy of $\tau \in \mathbb{Z}_3$ around a closed dual cycle $\gamma^*$ of faces? Wait—here is the magic punchline where `M.fills` ($H_1(\Sigma; \mathbb{F}_2) = 0$) does everything! Because $\mathbb{Z}_3$ has odd order $3$ and $H_1(\Sigma; \mathbb{F}_2) = 0$ implies $b_1(\Sigma) = 2g = 0$ on the orientable surface $\Sigma(M, R)$ (equivalently, by your `SphericalEquiv.connected_iff_exists_planeMap_mapIso`, every connected triangulated `SphericalMap` is simply connected / dual-tree spanned, OR directly by inducting along a dual spanning tree because every dual cycle bounds a set of vertices over $\mathbb{Z}$ where $\sum_{f \ni v} \epsilon(f) \equiv 0 \pmod 3$ telescopes identically!), $\tau : E(M) \to V_4 \setminus \{0\}$ is globally well-defined and sums to $0 \in V_4$ around every triangular face!
     - Finally, because $\tau$ sums to $0 \in V_4 \cong \mathbb{F}_2 \times \mathbb{F}_2$ around every face, dualizing `M.fills` (your exact `faceEven_iff_coboundary` lemma already proved in `SimpleEquivalences.lean`!) integrates the two $\mathbb{F}_2$ bits of $\tau$ directly into vertex coordinates $b_1, b_2 : \mathrm{Fin}\,n \to \mathbb{Z}_2$, producing a proper 4-colouring $c = (b_1, b_2) : V(M) \to \mathbb{F}_2 \times \mathbb{F}_2$!

That theorem—`triangulated_colorable_four_iff_heawood_signs`—takes ~200–250 lines on top of `SimpleEquivalences.lean` with **zero** discharging or configuration imports, completes the full $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$ picture alongside your pillowcase orbifold in Section 8.2, and explains from first principles why $\mathbb{Z}_3$ cube roots of unity $\omega = e^{2\pi i/3}$ link Heawood's face signs to Thurston's Eisenstein polyhedral cones in `[35]`!

I sketched out the 2-page geometric diagram and cocycle check on my Strathmore pad last night (attached). I'm here in Banff through Friday afternoon—if you have 45 minutes today or tomorrow to jump on Zoom (or heck, if you're ever driving down toward Calgary/Banff this week!), I would genuinely love to talk through Section 8, the flat-cone / saddle geometry of Proposition 4.2, and that Heawood $\mathbb{F}_3$ equivalence with you.

Congratulations again on a truly gutsy, original piece of mathematics. Let's make sure the finished paper hits the community as cleanly as the theorem deserves.

Warmly,  
Rich

--  
Richard Evan Schwartz  
Chancellor's Professor of Mathematics  
Brown University  
`res@math.brown.edu`
```
