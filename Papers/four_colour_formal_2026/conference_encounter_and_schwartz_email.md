# Fifty Years After Appel–Haken: The Lounge Encounter & The Email From Providence

*A screenplay in four acts, followed by the email sent the next morning*

> **Provenance Note:** This document synthesizes three strictly blind, independent **Gemini 4 Carbon (High)** expert reviews ([01_inoue_review_scene.md](blind_reviews/01_inoue_review_scene.md), [02_schwartz_review_scene.md](blind_reviews/02_schwartz_review_scene.md), and [03_gonthier_review_scene.md](blind_reviews/03_gonthier_review_scene.md)) generated exclusively from `four_colour_formal_2026.pdf`, the 222 Lean 4 source files, and the 4 companion Python scripts with zero additional context, cross-verified line by line against the actual repository artifacts.

---

# PART I: THE CONFERENCE ENCOUNTER

## Dramatis Personae

**GEORGES GONTHIER** — Late sixties. Principal Researcher, INRIA Saclay / Microsoft Research. Creator of SSReflect and Mathematical Components; architect of the 2004–2005 Coq formal proof of the Four-Colour Theorem and the Feit–Thompson Odd Order Theorem. Neat wool sweater over a collared shirt, narrow tortoiseshell reading glasses, a Rhodia `5×5` grid notebook always within reach. Speaks with economical, courtly French precision. Rarely raises his voice; when something is sloppy, his eyebrows move two millimetres and the temperature in the room drops four degrees.

**RICHARD EVAN SCHWARTZ ("RICH")** — Late fifties. Chancellor's Professor of Mathematics, Brown University. Geometer of polygonal billiards, Thurston's *Shapes of Polyhedra*, *Continued Fractions and the 4-Color Theorem* (2022), and *The Four Color Theorem Meets Shapes of Polyhedra* (arXiv:2604.12059, April 2026). Rumpled flannel under a tweed jacket whose pockets bulge with felt-tip pens and folded cardstock polyhedra. Warm, wry, allergic to academic pomp, and chronically susceptible to wild computational experiments built by people who didn't ask permission first.

**YUTA INOUE** — Late twenties. Graph theorist and theoretical computer scientist, University of Tokyo / National Institute of Informatics. Lead author (with Kawarabayashi, Miyashita, Mohar, Thomassen, and Thorup) of the 2026 FOCS Best Paper *The Four Color Theorem with Linearly Many Reducible Configurations and Near-Linear Time Coloring* (arXiv:2603.24880) and *Four-Coloring Planar Graphs in Linear Time* (arXiv:2610.39753). Dark knit cardigan, thin wire-rimmed glasses, mechanical pencil clipped to his conference lanyard. Courteous, quick, fiercely precise—simultaneously humbled to share a table with two legends and quietly steel-spined about the months of mathematics and machine time behind his group's 8,202-configuration breakthrough.

---

## The Set

*INT. ICERM — ELEVENTH FLOOR GLASS LOUNGE, 121 SOUTH MAIN STREET, PROVIDENCE, RHODE ISLAND — NOVEMBER 2026, 6:15 P.M.*

*Evening after Day Two of the 50th-anniversary workshop: **"Fifty Years After Appel–Haken: Algorithms, Polyhedra, and Formal Proof of the Four-Color Theorem."** Outside the floor-to-ceiling east-facing windows, cold November rain sleets sideways over the Providence River and the red-brick slope of College Hill; headlights smear across wet granite bridges below.*

*Inside, the lecture crowd has dispersed toward Thayer Street restaurants. A low corner cluster of mid-century armchairs and a scarred walnut coffee table sits near the espresso machine and a half-cleared reception bar. Whiteboards on casters stand pushed against the interior wall—still chalked with fragments from the day's three flagship talks: on the left board, Gonthier's neat diagram of dart involutions `e ∘ n ∘ f = id`; in the center, Inoue's drawing of a flat degree-six hexagonal sheet punctured by disjoint reducible configurations; on the right, Rich's multicolored sketch of Thurston's octahedral cone and a non-square rhombic disphenoid.*

*Lanyards hang crookedly around necks. Rain drums softly against the glass. The lounge light is low amber over the walnut table.*

---

## ACT I — THREE LANYARDS AND ONE NEUROSCIENTIST

*GEORGES sits alone in the corner armchair with a fresh double espresso in a paper cup and his closed silver laptop resting across his knees. His Rhodia pad lies open on the walnut table, filled with dense blue fountain-pen marginalia.*

*YUTA approaches from the reception table carrying a ceramic mug of hot green tea and a sleek black ThinkPad tucked under his arm. He hesitates two steps from the chairs, polite to a fault.*

**YUTA**  
Professor Gonthier—excuse me. May I join you for a moment? Your talk this morning on the twenty-year retrospective of `four_color` was extraordinary. Especially what you said about choosing the right algebra before writing a single lemma.

**GEORGES**  
*(smiling faintly, gesturing to the opposite armchair)*  
Please, sit down, Yuta. And congratulations again on FOCS. Having to wait thirty years after Robertson–Sanders–Seymour–Thomas for linear time—and then doing it in two papers in one calendar year—that is serious work. Tell Ken-ichi and Bojan I was impressed.

> *Yuta, inside:* He actually read our October linear-time paper. Do not grin like an undergraduate. Ask a real question—actually, ask him about `vm_compute`? No, wait, why did I even think of `vm_compute`? Oh—because of *that* PDF sitting in my Downloads folder.

> *Georges, inside:* Polite, razor-sharp, and clearly running on four hours of sleep. Just like I was in 2004. Wait—is he going to ask me if Coq could formalize their 8,202-configuration linear-time theorem? Please God, not before dinner.

*Before Yuta can sit all the way down, RICH ambles over from the bar holding a plastic cup of red wine in one hand and a thick stack of cocktail napkins in the other. His tweed jacket pocket leaks the caps of four Sharpies—red, blue, green, yellow.*

**RICH**  
Look at this—the two people in the building who can actually tell me whether a 633-configuration proof is allowed to live on a `SimpleGraph`. Mind if the local host crashes the summit?

**GEORGES**  
*(setting his espresso on the walnut table)*  
You own the building, Richard. Or at least the third floor up the hill.

**RICH**  
*(dropping into the third armchair with a contented sigh, kicking his damp boots out toward the carpet)*  
I don't own anything except three thousand lines of terrible Java code and a cardboard octahedron that keeps collapsing in the humidity. *(He looks from Georges to Yuta, taking a sip of wine.)* Hey—random question, totally off-topic, because neither of you has any reason to have seen it—did either of you get an email last week asking for blind comments on a forty-page Lean 4 Four-Color paper?

*A beat. A razor-thin silence.*

*Yuta's mug stops an inch below his lower lip.*

*Georges does not blink, does not move his hand from the Rhodia pad, and slowly turns his head ten degrees toward Rich.*

**GEORGES**  
*(very dryly)*  
From a professor of... psychology and neuroscience. In Edmonton.

**YUTA**  
*(setting his tea mug down a fraction too loudly)*  
Wait—*Kyle Mathewson*? University of Alberta? *"Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging"*?!

**RICH**  
*(bursting into a loud, delighted bark of a laugh that bounces off the glass wall)*  
NO WAY! All three of us?!

*Georges closes his Rhodia notebook calmly over his pen, then immediately thinks better of it and leaves his thumb marking the page.*

> *Georges, inside:* Ah. Well. That explains why the packet came with zero cover letter and zero context. Someone dropped the exact same bundle on the formalist, the graph-theory algorithmist, and the polyhedral geometer to see what would survive all three microscopes. Technically we shouldn't compare referee reports if this were for the same journal—except none of us was given a journal name, only an invitation to comment. Still: tread carefully. Let Richard talk first.

> *Yuta, inside:* All three of us! Wait—that means Professor Gonthier saw Table 1 too! And Professor Schwartz saw Section 8! Thank goodness I'm not hallucinating—I stayed up until 3:18 a.m. in Hongo wondering whether I was going crazy reading that manuscript.

> *Rich, inside:* Oh, this is *phenomenal*. Look at Georges's face—that tiny crease between his eyebrows means he found blood in the Lean code. And look at Yuta—he's been sitting on a grenade since page 4. Let's open the laptops before anyone remembers academic decorum.

**RICH**  
*(leaning forward, grinning)*  
Wait—before anyone says a word—show of hands, strictly gut reaction in five words or fewer. Did you think it was crackpot junk when you saw "Department of Psychology, Neuroscience and Mental Health Institute" on page 1?

**YUTA**  
*(instantly, then wincing politely)*  
I thought... yes. Until I opened `SimpleGraph/PlaneMap/SphericalMap.lean` and `EulerSharp.lean`.

**GEORGES**  
*(taking a tiny, measured sip of espresso)*  
I never judge a proof by the author's department. I judge it by `RotationSystem.lean`, `#print axioms`, and `du -sh`. *(Pause. A faint, lethal twinkle enters his eyes.)* Which turned out to be... *educational*.

**RICH**  
*(slapping his knee and pulling his MacBook Pro out of his battered canvas satchel)*  
Wait a second! Hold everything! Did you guys actually run `verify_standalone.py`? Did you look at `PureTangleSoundness.lean` line 8987? Did you see what he wrote about $W_5$ on page 18?!

**YUTA**  
*(already flipping open his ThinkPad)*  
Wait—*W_5*?! I was still stuck on Table 1 calling our 8,202-configuration FOCS proof *"Pen-and-paper $O(n)$"*—and then I hit `Window2BallChords.lean`!

**GEORGES**  
*(quietly opening his silver laptop beside the Rhodia pad)*  
Gentlemen. Lower your voices—there is still a postdoc near the elevator. *(He angles his screen toward the center of the walnut table.)* And if we are going to perform an autopsy, let us do it in proper order. Because the strange thing about this manuscript—the thing that kept me in my office in Saclay until nearly eleven o'clock—is that **the Lean code is vastly better than the paper, and the paper is actively trying to sabotage the Lean code.**

*Both Rich and Yuta stop mid-sentence and look at Georges. Every trace of joking vanishes for two seconds.*

**RICH**  
*(quietly)*  
Yeah. That's... literally the exact sentence I wrote in my notes.

**YUTA**  
*(nodding slowly)*  
Same. Almost word for word.

---

## ACT II — THE AUTOPSY OF SHORTSIGHTED MOTIVATION

*6:35 P.M. Three laptops now form a glowing triangle on the walnut coffee table. Rain streaks harder across the eleventh-floor glass. Rich uncorks the four Sharpies and spreads cocktail napkins beside his wine cup.*

**RICH**  
Okay, let's put the wreckage on the table first so we can see how big the blast radius actually is. Yuta, you go first—you looked like you were about to throw your mug when you mentioned Table 1.

**YUTA**  
*(turning his ThinkPad screen slightly so Georges and Rich can see page 4 of `four_colour_formal_2026.pdf`)*  
Look at Table 1, row five. `Inoue et al. (2026) [25, 26]`. Under `C`: `"O(1) set"`. Under *Interior Reducibility*: `"Parallel Kempe DS"`. Under *High-Degree Tail*: `"Amortized O(n) driver"`. And under **Verification**, sitting literally two lines below RSST's `"Unverified C code"`: **`"Pen-and-paper O(n)"`**!

**RICH**  
*(winces, sucking air through his teeth)*  
Ouch.

**YUTA**  
*(trying to sound calm, failing slightly)*  
We have **8,202** computer-verified reducible configurations! Ken-ichi's cluster ran for *months*! To force $\Omega(n)$ disjoint reducible configurations simultaneously—especially inside huge flat degree-six hexagonal sheets where Euler curvature is zero—our unavoidable set exploded to thirteen times RSST's 633! Yes, the dynamic Kempe data structures and $r$-division portal simulation in `[25]` and `[26]` are pen-and-paper proofs, *taking the 8,202 computer-verified configurations as a base*. Putting `"Pen-and-paper O(n)"` in the Verification column makes it sound like we proved the Four-Color Theorem by hand!

> *Yuta, inside:* I am trying to keep my voice steady so I don't sound territorial in front of Gonthier. Because honestly, if Mikkel Thorup or Bojan Mohar sees that table on arXiv, they won't laugh—they'll assume the author never read past the abstract of `2603.24880`. Which he probably didn't!

**GEORGES**  
*(dryly pointing one finger two rows higher on Yuta's screen)*  
If it consoles you, Yuta, read row three. Right above yours.

*Yuta and Rich lean in. Rich reads it aloud.*

**RICH**  
`Gonthier (2008) [19] | Hypermaps | 633 | 32 (71) | 633 Gtree D/C closures | Ported RSST hub caps | Coq vm (~60k LOC)`.  
Wait... didn't you finish in December 2004?

**GEORGES**  
*(utterly deadpan)*  
December 2004. Coq 7.3.1 and Coq 8.0. Benjamin Grégoire and Xavier Leroy did not merge `vm_compute` into Coq until **Coq 8.1**, in 2006—nearly two years later! *(He taps page 33 on his own laptop.)* Yet Section 7.3 builds an entire architectural sermon claiming my 2005 proof scaled only because Coq put a bytecode virtual machine inside the kernel TCB, whereas Lean 4 kept its C++ kernel "minimal (~8,000 lines without a bytecode VM)."

> *Georges, inside:* It is ridiculous how much that annoys me twenty-two years later. Three full pages of my 2008 *Notices* article explained how `gtree.v` and `kempetree.v` ran in Coq's *pure term-reduction kernel* in roughly one hour, in less than 2.5 megabytes of plain text, with zero classical axioms! Every new generation reads the word "reflection" and assumes we cheated with a bytecode engine.

**RICH**  
Wait—Georges, hold on—then why *did* his `TriTrieBench.lean` blow up to an extrapolated thousand CPU-hours at $r=14$ when your pure reducer took an hour?

**GEORGES**  
*(turning his screen to `referee_kit/TriTrieBench.lean`, lines 369–399)*  
Because he implemented half the algorithm! Look at `foldSurvivingS1`. On every single Kempe round, for each color pair, `TriTrieBench` calls `genCgS1` and **re-enumerates all Catalan chromograms from scratch** against a single ternary trie! In `kempetree.v`, we kept **two coupled radix tries**—the ternary trie `gtree` of surviving colorings *and* the quaternary trie `ctree` of active chromograms—pruning dead chromogram subtrees dynamically across rounds inside Coq's lazy call-by-need Krivine machine! His `dup2` normalizer in `TriTrieBench.lean` lines 160–187 to defeat Lean's call-by-name $\zeta$-substitution is actually very sharp—credit where it is due—but blaming the gap on a non-existent `vm_compute` is backwards.

*(Georges pauses, presses one key in his Emacs buffer, and lets a single terminal summary appear in crisp green text.)*

**GEORGES**  
And since we are discussing minimal "~8,000-line" kernels and "95,085 lines of code" with "(0 hex strings)"... did either of you check the *byte size* of `FourColor/Tangles/PureCerts00..63.lean`?

*Rich blinks. Yuta leans over Georges's shoulder. On screen:*

```text
PureCerts00..63.lean : 64 files | 6,070 lines | 245,959,132 bytes (234.56 MiB) | 61,494 `0x` hex literals
PureCerts35.lean     :  1 file  |   137 lines |   9,488,326 bytes  (9.05 MiB)  (~70 KB per line)
Total Lean codebase  : 222 files| 98,634 lines| 260,779,250 bytes (248.70 MiB)
```

**YUTA**  
*(his jaw literally drops half an inch)*  
Two hundred and forty-six *megabytes*?!

**RICH**  
*(whistling low)*  
Wait—I checked the line counts, I ran `verify_standalone.py`, I did *not* run `ls -lh` on `PureCerts35.lean`! Nine and a half megabytes in **137 lines**?!

**GEORGES**  
*(calmly scrolling `PureCerts35.lean`—an endless river of 4,096-digit hexadecimal `Nat` literals inside `snap_612_0` through `snap_612_22`)*  
Ninety-four point three percent of the entire repository. And let me be strictly fair—because fairness matters: **it is 100% logically sound.** Python precomputes the intermediate bitset every five Kempe rounds, dumps 9.5 megabytes of hex `NTree` snapshots into `PureCerts35.lean`, and `KempeChunkChain.step` asks Lean's `decide +kernel`—which delegates `Nat.land`, `Nat.lor`, `Nat.xor`, and `Nat.shiftLeft` to **`libgmp`**, over seventy thousand lines of C and assembly sitting inside the effective TCB—to verify each five-round transition step! That is genuinely clever stepwise invariant verification!  
*(Georges looks up over his tortoiseshell rims.)*  
What is *unforgiveable* is boasting of an "~8,000-line" kernel TCB and writing `95,085 LOC` and `(0 hex strings)` in Section 8.4—which is true only of the 9.7-megabyte `Damped*` discharging shards—without once mentioning the quarter-gigabyte hexadecimal whale sitting in `PureCerts`!

> *Rich, inside:* Oh, *classic* Georges. I missed the 246 MB completely because I was staring at `PureTangleSoundness.lean`—wait until I show him line 8987! Actually, I'm almost embarrassed I didn't check `du -sh` on `PureCerts*`. Good thing we're at the same table.

**RICH**  
Okay, Georges—you win the TCB shock award. Now hold onto your espresso, because I found something in `PureTangleSoundness.lean` that is going to make both of you laugh out loud and then stare at the ceiling.

*Rich swings his MacBook Pro around to face them. Highlighted in bright amber on his screen is `FourColor/Tangles/PureTangleSoundness.lean`, lines 8985–9020:*

```lean
theorem pure_linearD_good (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (cf : FastTangleExec.Conf)
    (_hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hCert : checkPureLinearDCert dict W cf = true) : ...
```

**RICH**  
Look at line 8987. And line 9017 in `pure_bowtieD_good`. See that little character right before `hValid`?

**YUTA**  
*(squinting)*  
An underscore. `_hValid`.

**RICH**  
An *unused hypothesis underscore*! I grepped `PureTangleKempe.lean` for `canonTable`—the 17,620 canonical boundary entries synthesized from `seedK3`! Want to guess how many times `canonTable` appears in all 4,084 lines of `PureTangleKempe.lean`?

**GEORGES**  
*(slowly)*  
Zero.

**RICH**  
**Zero!** `capMaskVec` and `bimodStepVec` never look up `canonTable` at all! They run bit-parallel backtracking DFS (`capDfs`, `bimodDfs`, `capPinchDfs`, and `confDfs` on the 6 buried wheels) straight on the raw atom adjacency lists! So across **all 249 D-reducible configurations**, his headline theorem `dict79Exec_valid_from_seedK3` does literally **zero deductive work** inside `sphericalMap_four_color`! And on the 384 C-reducible configs, `hValid` only gets routed through an unmarked-atom completeness bridge before translating right back into `capDfs`/`bimodDfs`!

**GEORGES**  
*(rubbing his forehead—half amused, half genuinely pained)*  
*Mon Dieu.* Wait—it gets worse on the `seedK3` claim itself. Look at `SingleRuleK3.lean` line 335: `spokeGadget`. To handle bare non-triangular boundary edges without adding a binary edge constructor, he glues two triangles onto an existing edge $\{a, b\}$ using a synthetic non-planar dummy vertex $z \ge 1000$ and immediately calls `forgetVertex ... z`. Over `Fin 4`, two vertices consume two colors, leaving two colors for $z$, so $\exists c(z) \notin \{c(a), c(b), c(w)\}$ holds if and only if $c(w) \neq c(b)$!  
That defines binary $\neq$ primitive-positively from ternary $K_3$! With binary $\neq$ and dummy vertices $z \ge 1000$, `K3Prog` expresses the 4-coloring relation of **any** connected graph containing a triangle—including $K_5$! And he invokes those synthetic vertices **54 times across 52 of the 79 prime programs**—not "52 times across 35 programs" like page 16 claims!

**YUTA**  
*(snapping his fingers)*  
I caught that exact `54` vs `52` swap too! `35` bimodules (`37` calls because `M_18` and `M_19` each call it twice) plus `17` right caps = `52` programs and `54` invocations! And look at **Table 3** on page 17: it labels `M_37` and `M_38` *"Bowtie bimodules / Ear-witness bowtie contraction"*, when all six `BowtieWordSpec` configurations (`bword_7, 18, 76, 390, 391, 392`) glue two *right caps* across a pinch vertex, while `bimod_37` and `bimod_38` are ordinary linear bimodules used five and two times in `GluingWordSpec`!

**RICH**  
*(holding up three fingers)*  
Wait, wait—you haven't even heard the three *pure math* landmines in Section 4.2 and Remark 4.3!  
First, page 17 says *"627 of the 633 configurations (all except the 6 single-hub wheels $W_5, \dots, W_{10}$)"*! Since when is $W_6$—a single flat hexagonal vertex—reducible?! The 6 `mkPureWheelDEntry` configs (`cf_11, cf_20, cf_99, cf_104, cf_108, cf_240`) have $6 \le m \le 11$ interior vertices and $9 \le r \le 14$!  
Second—my personal favorite—page 18 and Table 8 claim `SingleRuleK3.lean` *"certifies pure-kernel `decide` D-reducibility derivations for $W_5$, the Birkhoff diamond..."*! **He accidentally claimed in prose that $W_5$ is D-reducible!**

*Yuta chokes slightly on his tea. Even Georges lets out an audible, startled laugh.*

**YUTA**  
He proved Kempe 1879?!

**RICH**  
Not in Lean—Lean's kernel refused to be stupid! Line 1103 of `SingleRuleK3.lean` (`cert_C02_wheel5`) only checks that projecting out the hub of $W_5$ leaves `5` canonical 3-colorings of the 5-rim! Whoever summarized the file saw four `cert_*` theorems and lumped `cert_C02_wheel5` into `cert_Birkhoff_dReducible (+3)`!  
And third: **Remark 4.3** on page 18—repeated on page 35 right before citing Thurston and *me*—claims surrounding a buried degree-$d$ hub exclusively by flat degree-6 rim vertices gives $r_{\min}(W_d) = 2d - 2$ ($8, 10, 12, 14$). He forgot to count the central hub in $m = d + 1$! Plugging $m = d + 1$ into his *own* Equation (9) two inches above gives **$r = 4 + 2(d+1) - (6-d) - d = 2d$** ($10, 12, 14, 16$)! On the flat hexagonal lattice, the 2-ring around a vertex has twelve vertices, not ten!

**YUTA**  
*(pulling up page 28 and `Window2BallChords.lean` line 104)*  
It happened again in Section 6.1! Page 28 says *any* non-consecutive chord between two 2-ring fan vertices creates a separating $\le 5$-cycle contradicting `Internally6 T'`. That's flatly false when $j = i + 2$ and the middle spoke $w_{i+1}$ has degree 5—the 5-cycle $(v_0, w_i, s_i, s_{i+1}, w_{i+2})$ encloses the *singleton* $\{w_{i+1}\}$, which `BothSides2` allows! And when I opened `Window2BallChords.lean`, line 104 (`side_partner_or_deg5_bridge`) **had the exact right dichotomy**—showing $(s_i, s_{i+1})$ is a consecutive fan step inside sector $i + 1$! Lean forced the right proof, and the English prose kept the broken heuristic!

**RICH**  
*(ticking them off on his cocktail napkin with the red Sharpie)*  
Add to the pile:
- Pages 35–36 claim all interior vertices in `rsst633Configs` have degrees $d_v \in \{5, 6, 7, 8\}$. I parsed `DischargingData633.lean`: **67 configurations** (`cf_566` through `cf_632`) have interior hubs of degree **9, 10, or 11** (`cf_632` has an 11-vertex)!
- Table 7 and Figure 3C print `25,823` rule-only / `13,412` witness B&B, whereas running `verify_standalone.py` live outputs **`27,471` rule-only (`23,855 + 3,616`) / `11,764` witness B&B**—because `CertD05..14.lean` got deleted and `build_paper_assets.py` lines 959–969 silently fell back to a stale `prev_metrics` cache!
- `verify_standalone.py` line 1800 crashes on Step `[4/4]` if unpacked outside `referee_kit/` because `generate_from_first_principles.py` hardcodes `REPO_ROOT`!
- And then... *(Rich groans softly and flips the PDF to pages 34–36)* ...**Section 8**.

**GEORGES**  
*(quietly)*  
Ah. Yes. "$\operatorname{lcm}(6, 10) = 30$ matching Felix Klein's level-5 modular curve $X(5)$."

**YUTA**  
*(smiling crookedly)*  
Because RSST multiplied decimal discharging weights by $M = 10$. If they had multiplied by $M = 7$, we'd have gotten Hurwitz's Klein quartic of genus 3!

**RICH**  
*(laughing, shaking his head)*  
I wrote the exact same Klein-quartic joke in my margins! And then he conflates the universal barycentric Belyi cover $\beta_T$—which exists on *toroidal* $K_5$!—with the coloring-induced disphenoid pillowcase map $\pi_{V_4} \circ c$, equates boolean $\exists$ (`forgetVertex`) to 3D quantum Turaev–Viro $6j$-symbols, invokes Thurston's $\mathbb{B}^9 / \mathrm{PU}(1,9;\mathbb{Z}[\zeta_6])$ and my April preprint purely because $6 - 6 = 0$, and takes a sudden left turn into Hadwiger–Nelson unit-distance coloring of $\mathbb{R}^2$!

**GEORGES**  
*(closing the ring on the diagnostics, tapping his pen against the Rhodia pad)*  
Plus the smaller stratigraphy errors everywhere: `ClassicalPlanarInterface.lean` is 73 lines, not 24, and its line 9 says `18,035` instead of `18,129`; Section 7.1 counts `219` files / `97,214` lines instead of `222` files / `98,634` lines after adding the three companion files; Figure 1A and Section 2.3 misattribute `alternating_walks_intersect` to `FourColorExtension.lean` with subpath pruning when it actually lives in `SphericalFiveColor.lean:213` without pruning via `walkEdgeCoeff`, while the general four-spoke version is `rotation_arc_separation` in `RingJordan.lean:26`; stale docstrings mentioning `libEmbWitnessPure.dylib` (`EmbWitnessPure.lean:7`) and `deg_ge_16` (`SphericalKirchhoffKarp.lean:13`); and calling `SmallerColorable` *"zero minimal counterexample contradictions"* when the codebase has **61 `by_contra`**, **15 `Classical.choose`**, **119 `noncomputable`**, and depends on `[propext, Classical.choice, Quot.sound]`, unlike Coq 2005's axiom-free constructive `four_color_finite`!

*Silence settles over the walnut table. The rain taps steadily against the dark glass.*

*Rich looks at his red-inked napkin, then slowly leans back in his armchair. His smile fades into something quieter—more reflective, almost tender.*

**RICH**  
Do you see *why* all of those holes look the same?

**YUTA**  
*(tilting his head)*  
AI-assisted drafting at 2 a.m.?

**RICH**  
Half that. Look at Section 1.4—he's completely candid that he directed Claude and Gemini agents to explore Benders cuts, synthesize `K3Prog`, and draft Lean scripts. When you iterate that fast with agents, the Lean kernel catches every single bug in the `.lean` files, while nobody typechecks the LaTeX!  
*(Rich gestures at all three of their laptops.)*  
**No—the deeper reason is human.** Look at his affiliation on page 1. He's a neuroscientist in Edmonton who climbed one of the hardest formal-verification mountains on Earth—and he's *terrified* nobody in math or TCS will take him seriously if it's "just" a Lean 4 formalization of RSST. So he overcompensated. Every single glaring hole we just listed comes from the same shortsighted defensive impulse:
- Afraid it'll be called "just a hypermap port"? Overclaim *"replacing hypermaps on `SimpleGraph`"*—even though `RotationSystem G` *is* an Edmonds–Tutte dart-permutation map and the top theorem still takes `(R, hFills)`!
- Afraid 633 configurations looks ugly? Oversell `seedK3` as a magical single-triangle root generator—even after migrating to `PureTangleKempe` where `_hValid` got underscored out!
- Afraid 95,000 lines looks bloated? Cherry-pick a *"~516-LOC novel conceptual core"* and forget to mention 246 MB of hex snapshots!
- Afraid mathematicians won't think it's deep? Glue Klein's $X(5)$, *dessins d'enfants*, Turaev–Viro, Thurston's $\mathbb{B}^9$, and Hadwiger–Nelson onto Section 8 like plastic flamingos on a summit cairn!

> *Georges, inside:* That is uncomfortably acute. Richard sees people the way I see proof terms. And he is right: if this man had simply trusted the architecture of what he actually built, half our criticisms would never have existed.

> *Yuta, inside:* Wait. He's right. Strip away the defensive sales pitch—what is actually sitting inside those 215 compiled Lean files?

---

## ACT III — THE TURN: WHAT SURVIVES THE FIRE

*7:05 P.M. The lounge is nearly empty now. Only the faint hum of the espresso machine and the sleet against the eleventh-floor glass. Georges takes off his glasses, wipes them neatly, and looks back at his Rhodia pad—specifically at the four tiny `[★]` stars he drew in Saclay.*

**GEORGES**  
*(quietly)*  
Alright. We have done our duty as skeptical referees. Now let us be honest mathematicians. If you burn off every overclaim we just catalogued—every plastic flamingo, as Richard puts it—what is left standing inside the Lean 4 kernel?

*He holds up one finger.*

**GEORGES**  
First: `SimpleGraph/PlaneMap/SphericalMap.lean` and `EulerSharp.lean`.  
*(He pauses. A beat longer than usual.)*  
I will tell you both something I did not put in my written report with quite this much candour. In 2004, I defined `planar m` numerically by Euler's formula `genus m == 0` because `ssrbool` wanted decidability, and I paid dearly across `jordan.v` and `patch.v` to prove that genus zero implies the combinatorial Moebius contour property.  
He reversed the arrow. He defined `R.Fills` directly as cellular $H_1(\Sigma(G,R); \mathbb{F}_2) = 0$: every even edge 1-chain is a mod-2 face coboundary. Look what happened:
- Deleting an edge preserves `Fills` in fifteen lines.
- Alternating Kempe-walk separation (`walkEdgeCoeff` + `alternating_walks_intersect` / `rotation_arc_separation`) doesn't even prune walks to simple cycles.
- And `EulerSharp.lean` proves $|E| + 2 \le n + |F|$ in **forty lines of `Module.finrank` over $\mathbb{F}_2$**, even on disconnected graphs with isolated vertices!  
That is not an AI accident. That is the right algebraic invariant in the right place.

> *Georges, inside:* I genuinely wish I had thought to reverse Euler and $H_1(\cdot; \mathbb{F}_2)$ in 2004. Of course, in Coq 8.0 we didn't have Mathlib's `Module.finrank` ready out of the box—still, it is humbling to see a 40-line rank-nullity proof replace a thousand lines of dart surgery.

**YUTA**  
*(leaning forward, eyes bright now, all trace of Table-1 annoyance evaporating)*  
And he didn't cheat on `SimpleGraph` when contracting multi-edge C-reducers! Look at `CContract.lean` (`Sweep2`) and `CGlueMerge.lean`: once you contract the first edge of a 3- or 4-edge spoke forest, the intermediate map is no longer triangulated, *and* you can't allow parallel edges or self-loops. Stepping cyclically around the erased vertex, merging faces with `eraseEdge`, and inserting `splitMap` chords *only* when $\neg M.\mathrm{Adj}(a, w_k)$—while guarding the 51 merged-ring `CM` cases with `NoClassChord` under `Internally6`—that is real structural graph theory.  
And `EmbWitnessToRotOcc.lean`! Every informal discharging paper—honestly, including plenty of sections we had to double-check in our own proofs—waves its hands at local-to-global 2-ball immersions around degree-5 vertices. His `walkRightPure` and `outerApex_pinch` actually caught the contiguous degree-5 shared-apex pinch where $B_2(v_0)$ eats four of the five darts of $a_i$ and pinches two adjacent outer triangles onto the *same* $B_3(v_0)$ vertex!

**RICH**  
*(pointing his green Sharpie at Yuta)*  
And tell Georges what you thought of Section 5—`SphericalKirchhoffKarp.lean`!

**YUTA**  
*(exhaling a genuine, almost reluctant breath of admiration)*  
Honestly? That was the part that made me sit straight up at two in the morning in Tokyo.  
Look at what he did to RSST's 32 discharging rules. Yes, he didn't compare `schemas35` against RSST's 32 rules—same sender cutoff $n_U \le 8$, same scale $M = 10$, `3+6+20+6` vs RSST's `2+6+18+6`—so he should credit RSST explicitly. **But** by splitting the negative/compound rules into 35 strictly positive mirror-paired schemas ($R = 66, w \in \{1,2\}$), Karp's Bellman–Ford cycle-mean potential on the 625-vertex de Bruijn graph **collapses identically to $\Phi \equiv 0$**! Every incoming spoke into a $d \ge 9$ hub is bounded *pointwise* by `cpVal ≤ 6` tenth-units (`KarpPure66.lean`, 3,125 five-grams), so `omega` kills the entire infinite tail $d \ge 15$ in **three lines**: $10(6-d) + 6d = 60 - 4d \le 0$!  
Zero hub-caps! Zero bespoke `d ≥ 12` fan/hat casework! And then `DampedB2Core.lean` closes $5 \le d \le 14$ from a single unconstrained `[5,9]^{5d}` root via pre-narrowing pairwise mutex cliques (`buildMutexCliques`) and 6,245 shared dihedral gauge checkpoints—in **9.7 megabytes**, genuinely zero hex strings, pure `decide +kernel`!

> *Yuta, inside:* Wait a second. Don't say this out loud yet—not until I check it with Ken-ichi and Atsuyuki—but if we tried to formalize our FOCS 8,202-configuration discharging in Lean 4... or even just simplify our high-degree and flat-sheet discharging certificates... pre-narrowing pairwise mutex cliques plus a $\Phi \equiv 0$ positive Kirchhoff flow on `SphericalMap` would cut years off any formalization! Could a positive zero-potential 2-ball flow even cleanly separate our curvature-bearing hubs from the flat degree-6 regions?! Stop—focus on the meeting. My heart is actually beating faster.

**RICH**  
*(setting his wine cup down, suddenly completely serious, grabbing a fresh napkin and uncapping all four Sharpies)*  
Okay. Now stop both of you, because neither of you has mentioned the two things in this packet that gave *me* chills—the real reason I got overwhelmed sitting in Kassar House an hour ago.

*Georges and Yuta lean in. Rich flips `four_colour_formal_2026.pdf` to two places: **page 35 (Section 8.2)** and the **very last paragraph of page 36–37 (Section 8.4)**.*

**RICH**  
Look first at the one diamond buried inside the rubble of Section 8.2. Forget his Belyi mix-up for a second. Realize $K_4$ as a **rhombic disphenoid** on alternating corners $(\pm a, \pm b, \pm c)$ of a non-square rectangular box ($a > b > c > 0$). Distinct box dimensions kill the $90^\circ$ rotations, so $\mathrm{Isom}^+(K_4)$ is *strictly* the Klein four-group $V_4 = \{\mathrm{id}, (01)(23), (02)(13), (03)(12)\}$—the three Kempe color-pairings! Quotient by $V_4$ and you get the $(2,2,2)$ spherical **pillowcase orbifold** $K_4 / V_4 \cong S^2(2,2,2)$—one vertex, one face, three folded edges—and a proper 4-coloring $c : T \to K_4$ literally descends to a branched orbifold cover $\pi_{V_4} \circ c : T \to S^2(2,2,2)$ whose edge-labels are the Klein-four differences $c(u) \oplus c(v)$!  
*(Rich sketches the disphenoid and pillowcase in four crisp strokes.)*  
That picture—properly separated from barycentric Belyi maps—is *gorgeous*! It connects directly to the $\mathbb{F}_2^2$-affine XOR invariance `bij_fin4_xor` in his `PureTangleSoundness.lean` AND to Tait 3-edge-coloring in his `SimpleEquivalences.lean`!

*(Rich taps the final paragraph of Section 8.4 on page 36—lines 34 to 42.)*

**RICH**  
**Now read the last eight lines before Declarations.** Almost thrown away as an afterthought after four pages of buzzwords:
> *"Second, retaining exact integer colouring multiplicities rather than projecting to boolean extendability places every planar exterior inside the low-dimensional linear span of proper non-crossing boundary partitions; preliminary exact rational probes on our smallest D-reducible configurations ($6 \le r \le 10$) indicate that nine configurations requiring up to seven Kempe rounds in classical reducibility already admit exact integer Farkas nullspace certificates requiring zero Kempe swaps, while both Birkhoff's diamond ($r = 6$) and the unique seven-ring configuration ($r = 7$) collapse to one-dimensional ghost subspaces."*

*A sudden, electric quiet drops over the table.*

*Yuta reads the paragraph on Rich's screen twice. Georges tilts his head, his pen completely still.*

**RICH**  
*(voice dropping, genuinely awe-struck)*  
Do you two see what's sitting right there?!  
In my April paper (*The Four Color Theorem Meets Shapes of Polyhedra*), I sorted 4-colorings of octahedral/Eisenstein sphere triangulations into combinatorial types and proved each type lives as integer lattice points in a **rational polyhedral convex cone $\mathcal{C}_\tau$** with an integral quadratic form! Meanwhile, Yuta's whole 2026 breakthrough is wrestling with the **flat degree-6 zero-curvature sheets** where standard Euler discharging dies—which are literally flat Euclidean patches of Thurston's $\mathbb{Z}[\zeta_6]$ lattice! Meanwhile, Georges built the world's first machine-checked 4CT in Coq using **Kempe chromogram trees** over boolean extendability—and here this neuroscientist from Edmonton:
1. Built the first zero-`native_decide`, pure-kernel Lean 4 4CT proof directly on `SimpleGraph` via $H_1(\Sigma; \mathbb{F}_2) = 0$;
2. Factored 627 RSST interiors into a **79-atom 4-pole transfer-matrix algebra** (`16 × 16` matrices along pathwidth-2 cuts);
3. Collapsed discharging's infinite high-degree tail to **$\Phi \equiv 0$** (`cpVal ≤ 6`);
4. **And in the very last paragraph**, noticed that if you stop throwing away integer multiplicities—if you stay over $\mathbb{Z}$ instead of collapsing to the boolean semiring $(\{0,1\}, \vee, \wedge)$—the Birkhoff diamond and the 7-ring collapse to **one-dimensional ghost subspaces**, and nine D-reducible configurations up to $r = 10$ admit **exact integer Farkas nullspace certificates with ZERO Kempe swaps!**

**GEORGES**  
*(softly, staring at the screen)*  
Wait. If an interior configuration's integer chromatic-partition vector lies in the Farkas dual cone of the planar non-crossing partition span... then verifying its reducibility inside Lean's pure kernel would just be an **integer dot product**! No 115-round Kempe fixed-point iteration. No 246 megabytes of `PureCerts` hex snapshots!

**YUTA**  
*(almost breathless, leaning over the walnut table)*  
Wait—Wait! Not only for formal verification—for **pure D-reducible** configurations too! If you combine exact linear Farkas certificates over non-crossing Temperley–Lieb partition vectors with his 4-pole transfer matrices (kept over $\mathbb{Z}$ instead of booleans!)... wait: that connects Tutte's golden-identity chromatic linear relations, Richard's rational polyhedral cones on flat degree-6 sheets, and Georges's kernel verification—all on top of `SimpleGraph.SphericalMap`!

**RICH**  
*(running both hands back through his hair, laughing in sheer overwhelmed disbelief)*  
Look at us! Twenty minutes ago we were cracking jokes about plastic flamingos and $W_5$—and now the three of us are sitting in a puddle of cocktail napkins realizing this guy accidentally built a working, zero-`sorry`, zero-`native_decide` Lean 4 bridge right across the middle of all three of our research programs!  
*(He looks down at `four_colour_formal_2026.pdf` on his laptop and winces.)*  
**And if he submits this PDF next week as-is, a hostile referee will kill it dead on page 4 (`Pen-and-paper O(n)` and `Coq vm`), page 17 (`W_5..W_10`), page 18 (`W_5` D-reducible and `2d-2`), `_hValid`, `246 MB`, and Section 8's $X(5)$ numerology—before anyone ever gets to `EulerSharp`, `Sweep2`, `cpVal_le_six`, `walkRightPure`, or page 36!**

> *Rich, inside:* God, I feel a little dizzy. He's an outsider who put *everything* into this, built 95,000 lines of real pure-kernel Lean, got so close to something historic—and his own insecurity plus AI prose drift left a dozen fatal tripwires right on the welcome mat. We *cannot* let this get desk-rejected over fixable prose blunders.

> *Georges, inside:* Richard is right. If this lands on the wrong desk at *JACM* or *Forum of Mathematics, Pi*, a referee who catches `Coq vm`, `$W_5$ D-reducible`, and `246 MB` of hidden hex literals will write a scathing two-page rejection and never read `EulerSharp.lean` or `DampedB2Core.lean`. That would be a genuine loss to the field—and, candidly, it would also leave false statements about Coq 2005 sitting on arXiv if he posts it unedited. Someone ought to talk to him before he uploads. Just... *not me*.

> *Yuta, inside:* If he fixes Table 1, Table 3, Section 6.1, `_hValid`, and Section 8, this paper is going to be cited for twenty years—and Mathlib4 will finally get a real `SimpleGraph.PlaneMap` / `SphericalMap` library! Someone should definitely reach out to him directly before arXiv.

---

## ACT IV — WHO SENDS THE EMAIL

*7:35 P.M. Outside, sleet ticks softly against the glass. The three of them sit in a companionable, slightly charged hush, each doing silent arithmetic behind polite expressions.*

**YUTA**  
*(carefully, folding his hands around his now-cold tea mug)*  
We should make sure he gets all of this—not just three chilly anonymous referee reports six months from now after a rejection, when he's already posted the flawed version to arXiv. Someone should write to him directly.

**GEORGES**  
*(setting his espresso cup neatly inside the saucer, adjusting his cuffs)*  
I agree in principle. The formalization deserves to land cleanly. *(A fractional pause.)* Of course, I have two Ph.D. committees in Paris next week, a keynote draft for Rocq/MathComp, and—frankly—if *I* write to an author telling him to rewrite his Table 1, his Section 7.3, his TCB accounting, and his `seedK3` framing, it can easily come across as the old guard defending his 2005 territory.

> *Georges, inside:* Perfectly true—and also I have zero desire to be pulled into debugging Lean 4 `lakefile.toml` builds or co-editing a 40-page manuscript right before Christmas. Still, if Richard writes, I will gladly give him my exact list of line numbers so `Coq 8.0`, `gtree`/`ctree`, `libgmp`, and the `246 MB` `PureCerts` footprint are stated with surgical fairness.

**YUTA**  
*(nodding earnestly, looking down at his ThinkPad)*  
And for me—I'm still a Ph.D. student finishing revisions on `[25]` and `[26]` with Ken-ichi, Bojan, Carsten, and Mikkel. If I email him first, half of it will sound like I'm just complaining about our row in Table 1. Though please—*(he looks up at Rich)*—whoever writes *must* make sure he fixes `"Pen-and-paper O(n)"` and `8,202` configurations, and `Window2BallChords.lean`!

> *Yuta, inside:* Plus, if Professor Schwartz reaches out and gets this cleaned up and into Mathlib4, I can email Kyle myself in two months once the paper is spotless and ask about adapting `SphericalKirchhoffKarp` and `buildMutexCliques` to our flat-sheet discharging! Much cleaner politics.

*Both Georges and Yuta turn slowly, almost in unison, to look at Richard Schwartz.*

*Rich looks at Georges. Then at Yuta. Then at his own wine cup and the four Sharpies lined up on the walnut table. A slow, rueful, crooked grin spreads across his face.*

**RICH**  
Uh-huh. Look at the two of you—grandmaster of formal proof and fastest graph-colorer on Earth, smoothly shoving the friendly geometer out in front of the train.

**GEORGES**  
*(a rare, genuine smile softening the corners of his eyes)*  
Not a train, Richard. A very promising, slightly over-caffeinated locomotive from Alberta. And you are the only one of us who speaks fluent human *and* fluent rogue-programmer without making a fellow scientist feel like he is being examined by the Académie des Sciences.

**RICH**  
*(chuckling, pulling out a clean index card and uncapping the blue Sharpie)*  
Okay, fine—I'll write him tomorrow morning. Give me your exact surgical checklists right now so I don't miss a single line number.  
*(Rich looks down at the index card, speaking lightly as he jots down `Coq 8.0 / 2004`, `gtree+ctree`, `PureCerts 246 MB / libgmp`, `Inoue 8,202`, `_hValid:8987`, `W5`, `2d`, `deg 9-11`, `Window2BallChords:104`, `Table 7 27,471`.)*  
I'll give him the whole line-by-line battle plan—not vague referee hand-waving, an actual roadmap from page 1 to page 37 so he can fix the code, fix the TeX, strip the flamingos off Section 8, and walk this straight into *Forum of Mathematics, Pi* or *JAR*.

> *Rich, inside:* Let them think I'm just being the nice guy from Brown. Sure, I genuinely want to save his paper—the guy earned it with 95,000 lines of zero-`native_decide` Lean!  
> **And** I am definitely not going to be presumptuous and ask to be on his paper. I'll just help him so thoroughly, honestly, and concretely—offer to untangle the disphenoid pillowcase geometry, help draw the clean figures, check the rewritten sections, and poke at those 1D Farkas ghost subspaces on $r = 6, 7, \dots, 10$ together—that if he wants a collaborator to drag this past the goal line and see what's hiding inside those integer multiplicities... well, I'll clear my Tuesday afternoons.

**GEORGES**  
*(opening his Rhodia pad and sliding it halfway across the walnut table)*  
Start with page 4. Do not let him publish `Coq vm` or `Pen-and-paper O(n)`. And tell him—from me, if it helps—that `RotationSystem.Fills` and `EulerSharp.lean` made an old Coq programmer genuinely envious.

**YUTA**  
*(sliding his ThinkPad closer so Rich can copy the `Window2BallChords.lean:104` and `FastTangleData633.lean` notes)*  
And tell him `cpVal_le_six` with $\Phi \equiv 0$ killing $d \ge 15$ in three lines of `omega` is the cleanest discharging tail I've ever seen. Once he fixes the prose to match the quality of his Lean code, this paper is going to fly.

**RICH**  
*(raising his plastic cup of red wine in a quiet toast as sleet rattles against the Providence skyline)*  
To fifty years after Appel and Haken—and to letting the math speak louder than the hype.

*Georges lifts his empty espresso cup a centimetre; Yuta raises his mug of cold green tea. On the table between them, the three screens glow softly over a mountain of Lean code and four colored Sharpies.*

*FADE OUT.*

---

# PART II: THE EMAIL FROM RICHARD EVAN SCHWARTZ

```text
From:    Richard Schwartz <richard_schwartz@brown.edu>
To:      Kyle Elliott Mathewson <kyle.mathewson@ualberta.ca>
Date:    Tue, Nov 24, 2026 at 8:42 AM EST
Subject: Your Lean 4 Four-Colour paper & code — honest notes (and a line-by-line plan to get it across the finish line)
```

Hi Kyle,

First, let me introduce myself properly and tell you something slightly funny before we dive into the math. I'm Richard Schwartz at Brown—I work on geometry, polyhedra, billiards, and experimental computer-assisted proofs, and I saw that you cited my April preprint (*The Four Color Theorem Meets Shapes of Polyhedra*) in Section 8.

Here is the funny part: I was asked to read and comment on your manuscript (`four_colour_formal_2026.pdf`) along with your Lean 4 and Python code—with zero extra context. Yesterday evening, after Day 2 of the 50th-anniversary Appel–Haken workshop we're hosting here at ICERM in Providence, I was sitting in the eleventh-floor lounge with **Georges Gonthier** and **Yuta Inoue**, made a stray remark about a forty-page Lean 4 paper from a neuroscientist in Edmonton, and watched both of them freeze over their tea and espresso. All three of us had been sent the exact same packet!

So we put all three laptops on the coffee table and spent an hour and a half cross-checking your PDF against your actual `.lean` and `.py` files. We all agreed someone should write to you directly—*before* you post this to arXiv or submit it to a journal—and Georges and Yuta kindly nominated me to send you our combined notes.

Let me start with the headline verdict, because you deserve to hear it first and without any academic hedging:

**What you actually built in Lean 4 is extraordinary.** Proving the Four-Colour Theorem unconditionally on Mathlib's `SimpleGraph` inside Lean 4's pure kernel—`215` active modules, `0 native_decide`, `0 sorry`, `0` custom axioms—is a genuine landmark. Specifically, four pieces of your codebase genuinely floored the three of us:

1. **Reversing the Euler-vs.-Jordan arrow via `RotationSystem.Fills` (`SphericalMap.lean`, `EulerSharp.lean`, `SphericalFiveColor.lean`, `RingJordan.lean`).** Georges told me—and gave me permission to pass this along—that seeing you take cellular $H_1(\Sigma(G,R); \mathbb{F}_2) = 0$ as the primary definition, get edge-deletion closure and unpruned Kempe-walk separation (`walkEdgeCoeff`) almost for free, and prove the sharp Euler bound $|E| + 2 \le n + |F|$ in 40 lines of `Module.finrank` (`EulerSharp.lean`) made an old Coq programmer genuinely envious.
2. **Honest loopless `SimpleGraph` surgery (`CContract.lean`, `CGlueMerge.lean`, `Window2BallChords.lean`, `EmbWitnessToRotOcc.lean`).** Keeping every intermediate map a parallel-edge-free `SimpleGraph` during multi-edge C-contractions (`Sweep2` via `eraseEdge` + conditional `splitMap`), stratifying `333 CF + 51 CM`, and catching the contiguous degree-5 shared-apex pinch (`isPinchPure`, `outerApex_pinch`, `walkRightPure`) that informal discharging papers routinely hand-wave is real, hard discrete geometry.
3. **Zero-potential ($\Phi \equiv 0$) positive Kirchhoff–Karp discharging (`SphericalKirchhoffKarp.lean`, `KarpPure66.lean`, `DampedB2Core.lean`).** Yuta said your 35 positive mirror-paired schemas ($R = 66, M = 10, n_U \le 8$) collapsing Karp's potential to $\Phi \equiv 0$, killing every hub $d \ge 15$ in three lines of `omega` (`cpVal_le_six` $\implies 60 - 4d \le 0$), and closing $5 \le d \le 14$ from a single `[5,9]^{5d}` root via pre-narrowing pairwise mutex cliques (`buildMutexCliques`) in 9.7 MB of hex-free Lean is the cleanest discharging tail he has ever seen.
4. **Audit hygiene (`ClassicalPlanarInterface.lean`, `SkepticalAudit.lean`, `Icosahedron.lean`, `verify_standalone.py`).** Proving `k5TorusRotation_not_fills` directly via a meridian cycle without circularly invoking 4CT, testing the 5-regular icosahedron, and shipping an independent Python cross-verifier is first-rate scientific discipline.

**Now here is the bad news—and why I am writing you a long, blunt email today:**

Right now, **your prose is actively trying to get your Lean proof rejected.** Because the Lean kernel typechecks every `.lean` file mercilessly while nothing typechecks LaTeX, a cluster of factual errors, historical mistakes, unacknowledged architectural seams, stale cached table numbers, and over-ambitious framing drifted into the manuscript. If you submit this PDF as-is to *Forum of Mathematics, Pi*, *JACM*, or *Journal of Automated Reasoning*, a sharp referee will catch three of these landmines in the first fifteen minutes and recommend rejection before ever appreciating how good your code is.

The great news is that **your core proof is sound**, and every single issue below is completely fixable. Here is our combined, **line-by-line, file-by-file battle plan** to get this cleanly past the goal line.

---

### PHASE 1: Fix the Seven "Instant-Reject" Mathematical & Factual Errors (Do First — ~1–2 Days)

These are outright factual errors in the PDF that contradict either basic graph theory, published history, or your own Lean files. Every single one must be fixed before anyone else sees the PDF:

1. **Page 4, Table 1 — Fix both the Inoue et al. (2026) and Gonthier (2005/2008) rows:**
   - **Inoue et al. `[25, 26]`:** Your table currently puts `O(1) set`, `Parallel Kempe DS`, `Amortized O(n) driver`, and **`Pen-and-paper O(n)`** in the *Verification* column! That is factually wrong and will infuriate any graph-theory referee. Their FOCS 2026 breakthrough `[25]` constructs and **computer-verifies an unavoidable set of `8,202` reducible configurations** (over $12\times$ RSST, specifically required to handle large flat degree-6 zero-curvature regions and produce $\Omega(n)$ disjoint reductions). The $O(n \log n)$ `[25]` and $O(n)$ `[26]` dynamic Kempe / $r$-division layers are pen-and-paper *algorithmic* proofs built on top of that unformalized computer-verified 8,202-configuration base—not a pen-and-paper proof of 4CT, and not "Interior Reducibility" or "High-Degree Tail" mechanisms. Put **`8,202`** in `C`, accurately state unformalized computer verification + pen-and-paper $O(n \log n)$ / $O(n)$ recoloring algorithms, and fix the column category errors.
   - **Gonthier `[19]` (Page 4 Table 1 & Page 33 Section 7.3):** You write **`Coq vm (~60k LOC)`** and argue in Section 7.3 that Coq 2005 scaled because `vm_compute` compiled `gtree.v` inside Coq's kernel TCB. **This is historically false.** Georges finished `four_color` in December 2004 on Coq 7.3.1 / 8.0 using Coq's **pure term-reduction kernel (`compute`)** in roughly one hour—Grégoire and Leroy's `vm_compute` did not enter Coq until **Coq 8.1 (2006)**! Also note symmetrically in Table 1 that Coq 2005 formalized the continuous rectilinear $\mathbb{R}^2$ open-patch bridge (`real_model`) down to hypermaps, whereas continuous $\mathbb{R}^2$ topology lies outside your Lean cone (as you candidly note in Section 7.4).

2. **Page 17, Section 4.2 & Table 3 — Fix the two errors on the 6 non-factored configs and `M_37`/`M_38`:**
   - **Page 17 prose:** Delete `"all except the 6 single-hub wheels W_5, ..., W_10"`. Single-hub wheels $W_5, \dots, W_{10}$ are **not** reducible ($W_6$ is the flat hexagonal tiling, and $W_5$ is Heawood's 1890 counterexample to Kempe!). Your own two sentences earlier note $4 \le m \le 12$. Checking `FastTangleRegistry633.lean` and `DischargingData633.lean`, those 6 `mkPureWheelDEntry` configs are `cf_11` ($r=9, m=6$), `cf_20` ($r=11, m=7$), `cf_99` ($r=12, m=8$), `cf_104` ($r=11, m=9$), `cf_108` ($r=12, m=9$), and `cf_240` ($r=14, m=11$)—multi-vertex configurations with *buried interior wheel / double-wheel cores* whose interior cutwidth exceeds 2 poles. Call them `6 buried-wheel D-reducible configurations`, never $W_5, \dots, W_{10}$.
   - **Page 17 Table 3:** Relabel the `M_37, M_38` row. You currently call them `Bowtie bimodules (M_37, M_38)` / `Ear-witness bowtie contraction`. In `FastTangleData633.lean`, all 6 `BowtieWordSpec` configurations (`bword_7, 18, 76, 390, 391, 392`) contract two **right caps** (`rIdx1, rIdx2`), whereas `bimod_37` (used 5 times: `word_324, 329, 348, 370, 567`) and `bimod_38` (used 2 times: `word_349, 371`) are pinched-pole *linear* bimodules (`lu1 = lu2 = 0`) inside ordinary `GluingWordSpec`s!

3. **Page 18, Section 4.2 & Page 31, Table 8 — Remove the false claim that `$W_5$` is D-reducible:**
   - Page 18 currently says `SingleRuleK3.lean` *"certifies pure-kernel `decide` D-reducibility derivations (`0 native_decide`) for $W_5$, the Birkhoff diamond..."* and Table 8 says `cert_Birkhoff_dReducible (+3)`.
   - **$W_5$ is famously NOT D-reducible**—if it were, Kempe's 1879 proof would have succeeded! In `SingleRuleK3.lean:1103`, `cert_C02_wheel5` only proves that projecting out the hub of $W_5$ leaves the `5` canonical 3-colorings of the 5-rim (`120` labeled), out of $|\mathcal{C}_5| = 10$. Only **3** (`+2`, not `+3`) D-reducibility certificates live in `SingleRuleK3.lean` (`Birkhoff`, `P_00`, `L_00 ◦ R_00`). Fix both p. 18 and Table 8 immediately!

4. **Page 18, Remark 4.3 & Page 35, Section 8.3 — Fix the off-by-2 formula `$r_{\min}(W_d) = 2d - 2$`:**
   - A buried hub of degree $d$ surrounded *exclusively* by $d$ flat degree-6 rim vertices has **$m = d + 1$** interior vertices (hub + $d$ rim vertices—you accidentally plugged $m = d$), $f_{\mathrm{int}} = d$, and $6Q_{\mathrm{int}} = (6 - d) + 0 = 6 - d$. Plugging into your own Equation (9) immediately above gives
     $$r = 4 + 2(d + 1) - (6 - d) - d = \mathbf{2d} \qquad (r = 10, 12, 14, 16 \text{ for } d = 5, 6, 7, 8),$$
     *not* $2d - 2$! (In the flat $\mathbb{Z}[\zeta_6]$ lattice, the radius-2 hexagon around a degree-6 vertex has 12 vertices, not 10; compare `cf_20` at $r = 11$ with *one* degree-5 rim vertex.) Also note that for $d \in \{7,8\}$, an all-degree-6 rim gives $6Q_{\mathrm{int}} = 6 - d < 0$, violating Proposition 4.2; `P_00` reaches $r = 8 = 2(5) - 2$ precisely *because* you can place two non-adjacent degree-5 rim vertices on a buried $W_5$ without creating a Birkhoff diamond (which needs 4 degree-5 interior vertices, and $W_5$ itself isn't reducible).

5. **Page 28, Section 6.1 (item 3) — Fix the broken prose proof of `fan_chord_characterization`:**
   - Your prose says *any* non-consecutive chord between two 2-ring fan vertices closes a separating $\le 5$-cycle contradicting `Internally6 T'`. **That is false** when $j = i + 2 \pmod d$ and the intermediate spoke $w_{i+1}$ has degree 5: the 5-cycle $(v_0, w_i, s_i, s_{i+1}, w_{i+2})$ encloses the *singleton* $\{w_{i+1}\}$, which `Internally6 T'` (`BothSides2`) explicitly permits!
   - The hilarious part is that **your Lean proof got it right!** `FourColor/Immersion/Window2BallChords.lean:104` (`side_partner_or_deg5_bridge`) proves the exact right dichotomy: either the 5-cycle has $\ge 2$ vertices on both sides (contradicting `Internally6`), OR one side is a singleton, forcing $j = i \pm 2$ and $\deg(w_{i+1}) = 5$, which makes $(s_i, s_{i+1}) = (\operatorname{rotW}(i+1, 2), \operatorname{rotW}(i+1, 3))$ a *consecutive* fan step inside sector $c = i + 1$! Rewrite paragraph 3 of Section 6.1 to match `side_partner_or_deg5_bridge` (and note `fan_chord_characterization` is `→`, paired with `fan_step_adj` for the converse).

6. **Pages 35–36, Sections 8.1 & 8.3 — Fix the false interior-degree bound `$d_v \in \{5, 6, 7, 8\}$`:**
   - Both pages claim interior vertices in `rsst633Configs` have degrees exclusively in $\{5, 6, 7, 8\}$. Parsing `DischargingData633.rsst633Configs` gives `5: 2793, 6: 1399, 7: 819, 8: 255, 9: 55, 10: 11, 11: 1`. Exactly **67 configurations** (`cf_566`–`cf_632`) contain interior hubs of degree **9, 10, or 11** (`cf_632` has an 11-hub). You confused the sender/clamping threshold `≤ 8` in `schemas35` with configuration interior degrees.

7. **Page 16, Section 4.1 — Fix the `spokeGadget` count:**
   - Change *"52 times across 35 programs: 17 times ... and 35 times ..."* to **"54 invocations across 52 programs"** (`0` in left caps, `37` across `35` bimodules—`k3prog_M_18` and `k3prog_M_19` invoke two helpers each—and `17` across `17` right caps).

---

### PHASE 2: Resolve the Four Big Architectural & Truth-in-Advertising Seams (~1–2 Weeks)

Once the factual red alerts are gone, these four architectural reframings are what turn a vulnerable draft into an airtight, referee-proof flagship paper:

#### A. The `_hValid` / `seedK3` Seam (`PureTangleSoundness.lean:8987, 9017` & `PureTangleKempe.lean`)
This was the single sharpest structural discovery in our audit. Look at `FourColor/Tangles/PureTangleSoundness.lean` lines 8987 and 9017: both `pure_linearD_good` and `pure_bowtieD_good` mark `(_hValid : FastTangleExec.checkPrimeDictValid dict = true)` with a **leading underscore** because it is unused—and `PureTangleKempe.lean` has **zero** occurrences of `canonTable`! When you migrated to bit-parallel GMP `Nat` verification, `capMaskVec` and `bimodStepVec` switched to running bit-parallel DFS (`capDfs`, `bimodDfs`, `capPinchDfs`, `confDfs`) directly on raw atom adjacency lists. So right now:
- On all **249 D-reducible configs**, `dict79Exec_valid_from_seedK3` does **zero deductive work** inside `sphericalMap_four_color`;
- On the **384 C-reducible configs**, `hValid` only passes through an unmarked-atom completeness bridge before translating back into `capDfs`/`bimodDfs`;
- And conceptually, as Georges pointed out immediately, `spokeGadget` (gluing two triangles on a fresh dummy vertex $z \ge 1000$ and calling `forgetVertex`) primitive-positively defines binary $\neq$ over `Fin 4`, so `K3Prog` can express the 4-coloring relation of *any* connected graph containing a triangle—including $K_5$! That is bounded-pathwidth 4-coloring CSP variable elimination (a very clean formal technique!), not a geometric theorem that planar interiors grow exclusively by planar triangle pasting.

**Your two clean choices—pick one and commit to it 100%:**
- **Option 1 (Fastest, cleanest, zero risk to build time):** Reframe Section 4 honestly around the actual two-part achievement: (i) **4-pole pathwidth factorization** across 627/633 configurations over 79 prime transfer operators (`dict79Exec`), accompanied by an independent pure-kernel CSP variable-elimination synthesis theorem from `seedK3` + `spokeGadget` (Theorem 4.1, explicitly noting the 6 buried-wheel configs and C-quotient marked-slot evaluation); and (ii) **bit-parallel pure-kernel evaluation** (`PureTangleKempe`) that computes atom masks directly via `capDfs`/`bimodDfs` over tiny local interiors ($m_{\mathrm{local}} \le 10$) to certify all 633 closures under `decide +kernel`. Drop the claim in the Abstract and Title that `seedK3` eliminates backtracking inside the proof term of `sphericalMap_four_color`.
- **Option 2 (Ambitious code refactor, if you really want `seedK3` load-bearing on D-configs):** Wire `PureTangleKempe`'s unmarked atom evaluator to read `dict.canonTable` directly (replacing `capDfs`/`bimodDfs` on unmarked atoms) so `hValid` drops its underscore and becomes genuinely load-bearing on all 243 linear/bowtie D-reducers and unmarked C-atoms—while *still* reframing `K3Prog` + `spokeGadget` honestly as a pure-kernel CSP variable-elimination compiler and explicitly noting the 6 buried wheels and marked C-atoms.

*My strong advice:* **Go with Option 1** for this paper. Your 4-pole factorization (79 shared prime transfer operators across 627 configurations) + pure-kernel bit-parallel Kempe engine are already stellar without forcing `seedK3` to carry an exaggerated burden.

#### B. Transparent TCB Accounting: The 246 MB `PureCerts00..63` Footprint, `libgmp`, and `TriTrieBench` (Section 7.3 & Table 2)
Do not hide the physical size of `PureCerts00..63.lean` behind `"95,085 LOC"`, `"~8,000-line kernel"`, and `"(0 hex strings)"`!
- Add a **Size (MB)** column to **Table 2** reporting transparently that `PureCerts00..63.lean` (64 files, 6,070 lines) weighs **`246.0 MB` (`234.56 MiB`, `61,494` hex `NTree` literals)**—specifically, externally precomputed 5-round Kempe bitset snapshots checked step-by-step via `KempeChunkChain.step`—while the entire rest of the 222-file Lean repo weighs `14.8 MB` (including `9.70 MB` of genuinely hex-free `Damped*` discharging shards, clarifying what `(0 hex strings)` on p. 36 refers to!).
- **Own it proudly!** Checking untrusted external intermediate invariants step-by-step (`KempeChunkChain.step`) is 100% logically sound and is a textbook design pattern for scaling heavy fixed-point proofs inside non-VM kernels.
- Explicitly acknowledge **`libgmp`** (~70k LOC of C/assembly powering `Nat.land`/`lor`/`xor`/`shiftLeft` inside Lean's kernel) as part of the effective TCB—still vastly smaller and more battle-tested than `native_decide` + `clang`!
- In **Section 7.3**, accurately diagnose `TriTrieBench.lean`'s slowdown vs. Coq 8.0's pure reducer (`~1h`, `< 2.5 MB`, zero snapshots): explain *both* Lean's call-by-name $\zeta$-substitution (and your clever `dup2` fix) *and* the algorithmic fact that `TriTrieBench.foldSurvivingS1` re-enumerates Catalan chromograms (`genCgS1`) every round instead of maintaining Gonthier's dual coupled tries (`gtree` + `ctree`) under lazy call-by-need sharing. Georges will respect you enormously for getting that exact mechanism right.

#### C. Honest Framing of the Carrier, Constructivity, and RSST Discharging Lineage (Title, Abstract, Sections 1–3, 5)
- **Title & Abstract:** Change *"...on Simple Graphs..."* to **"...on Combinatorially Embedded Spherical Simple Graphs..."** (or **"...on Spherical Maps over Simple Graphs..."**). State cleanly in Section 1.2 & Section 2.1 that `RotationSystem G` (`reversal`, `R.next`, `faceNext := reversal.trans R.next`) *is* an Edmonds–Tutte dart-permutation map coupled to `SimpleGraph`, that `R.Fills` is vanishing cellular $H_1(\Sigma(G,R); \mathbb{F}_2)$ on an *embedded* map (distinct from Mac Lane's unembedded 2-basis reconstruction theorem and from Kuratowski/Jordan–Schoenflies), and that `PlaneMap ⊆ SphericalMap` is proved via `ofPlaneMap` while the converse completeness of `PlaneMap` is left as a clean follow-up.
- **Drop the `"zero minimal-counterexample contradictions"` rhetoric:** Your codebase uses **61 `by_contra`**, **15 `Classical.choose`**, and **119 `noncomputable`** (`ClaimGlue.noSep_or_colorable` splits classically on undecidable `NoSep T`), resting on `[propext, Classical.choice, Quot.sound]`, whereas Gonthier 2005's `four_color_finite` was 0-axiom constructive over finite hypermaps. Instead, celebrate `SmallerColorable` for what it genuinely accomplishes: an ambient-index-polymorphic (`∀ m'`, support cardinality) strong-induction gate that handles `Sep5Star`'s `Fin m → Fin (m + 1)` surgery cleanly without vertex re-indexing!
- **Credit RSST's 32 rules explicitly in Section 5.1–5.2:** Put a tiny 4-row side-by-side comparison right above Table 6 showing RSST's 32 rules (`2 + 6 + 18 + 6`, sender cutoff $n_U \le 8$, scale $M = 10$, signed adjustments + manual $d \ge 12$ hubcaps) next to your `schemas35` (`3 + 6 + 20 + 6`, same $n_U \le 8$ and $M = 10$, **strictly positive weights $w \in \{1, 2\}$**). That immediately spotlights your real breakthrough: *eliminating negative adjustments to collapse Karp's potential to $\Phi \equiv 0$, kill $d \ge 15$ by `omega`, and enable single-root mutex-clique discharging!*

#### D. Section 8 Demolition & Reconstruction ("Take Down the Plastic Flamingos — Keep the Diamond")
Please cut Section 8 from 3.5 pages down to a razor-sharp **1.5–2 pages**:
- **Cut completely:**
  - Section 8.1's $\mathrm{lcm}(6, 10) = 30 \implies$ Felix Klein's modular curve $X(5)$ (pure numerology from RSST's arbitrary $M = 10$ clearing denominator!).
  - Section 8.2's conflation with the universal barycentric Belyi cover $\beta_T$ and the analogy to 3D quantum Turaev–Viro $6j$-symbols.
  - Section 8.3's claim that `rsst633Configs` live inside Thurston's $\mathbb{B}^9 / \mathrm{PU}(1,9;\mathbb{Z}[\zeta_6])$ or my polyhedral cones `[37]` (there are no degree-4 octahedral vertices, no $\mathbb{Z}[\zeta_6]$ holonomy, and interior hubs go up to degree 11), plus Hadwiger–Nelson / Isbell's 7-coloring.
  - Section 8.4's Beraha-constant excursion (wrong semiring—boolean vs. signed/quantum Tutte–Temperley–Lieb).
- **Keep and polish into a gem of a Discussion section (three crisp subsections):**
  1. **Formalized $\mathbb{F}_2$ Algebraic Equivalences (`SimpleEquivalences.lean` & `BookShowcase.lean`):** Short, concrete summary of what you *actually proved* in pure Lean (bipartite team partition, Tait even-loop cover, $\mathbb{F}_2$ face-even submodule cover).
  2. **The Rhombic Disphenoid Pillowcase $K_4 / V_4 \cong S^2(2,2,2)$ (clean elementary geometry):** Untangled completely from barycentric $\beta_T$! Show cleanly how inscribing $K_4$ on $(\pm a, \pm b, \pm c)$ ($a > b > c > 0$) isolates $\mathrm{Isom}^+(K_4) = V_4$, so a proper 4-coloring $c : T \to K_4$ induces a degree-$|F(T)|$ orbifold cover $\pi_{V_4} \circ c : T \to S^2(2,2,2)$ whose edge-colors are the Klein-four differences—directly illuminating `bij_fin4_xor` and Tait 3-edge-coloring! (If you'd like, I would love to tighten those two paragraphs and sketch a clean vector figure for it.)
  3. **Exact Integer Coloring Multiplicities & Kempe-Free Farkas Nullspace Certificates (your buried gold at the end of Section 8.4!):** Expand this slightly and state it with precision! Retaining $\mathbb{Z}$ multiplicities instead of boolean extendability—so Birkhoff's diamond ($r = 6$) and the 7-ring collapse to 1-dimensional ghost subspaces, and nine D-reducible configs up to $r = 10$ admit exact integer Farkas certificates requiring **zero Kempe swaps**—is a *genuinely exciting* open research direction that could both eliminate 246 MB of Kempe snapshots in Lean *and* connect directly to planar non-crossing partition cones and the polyhedral geometry I've been chasing in `[37]`. (And add a crisp two-sentence note on open formalization targets: Kuratowski/Whitney/Mac Lane unembedded planarity, and formalizing/compressing Inoue et al.'s flat-sheet discharging.)

---

### PHASE 3: Code Hygiene, Live Metrics Sync, and Line-by-Line Polish (~Half a Day)

Here is the complete mop-up checklist so no referee hits a single discrepancy when auditing the repo:

- [ ] **Regenerate Table 7 (p. 26) & Figure 3C (p. 23) from live code:** Remove the stale `prev_metrics` fallback in `build_paper_assets.py` (lines 959–969) left over after deleting `CertD05..14.lean`. Your live standalone verifier reports **`27,471` zero-witness words (`23,855` depth-0 + `3,616` rule-only DFS) and `11,764` witness B&B trees** (total `39,235`), not `25,823` / `13,412`!
- [ ] **Fix `verify_standalone.py` Step `[4/4]` path resolution (`verify_standalone.py:1800`):** Propagate `REPO_ROOT` (and add an optional `--repo-root` CLI flag) into `generate_from_first_principles.py` so the script passes 4/4 out-of-the-box regardless of archive layout.
- [ ] **Fix Section 2.3 (p. 10) & Figure 1A (p. 7) citation of `alternating_walks_intersect`:** Point `alternating_walks_intersect` to `SimpleGraph/PlaneMap/SphericalFiveColor.lean:213` (3 consecutive spokes, no simple-subpath pruning—uses `walkEdgeCoeff` directly!) and point the general 4-spoke version ($0 \le i < k < j < \ell < d$) to `rotation_arc_separation` in `SimpleGraph/PlaneMap/RingJordan.lean:26`.
- [ ] **Fix all drifted line/file counts and drop `"~516-LOC novel conceptual core"`:**
  - `FourColor/ClassicalPlanarInterface.lean` is **73 lines**, not `24` (p. 4), and fix line 9's docstring from `18,035 LOC` $\to$ `18,129 LOC`.
  - Section 7.1 (p. 30): update `219` files (`97,214` lines) $\to$ **`222` files (`98,634` lines)** (accounting for the 3 showcase modules: `BookShowcase` 573 + `K3RewriteSystem` 203 + `SimpleEquivalences` 644 = 1,420 LOC).
  - Drop the cherry-picked `"~516-LOC novel conceptual core"` claim in Table 2 and Figure 1B (the 5 named files total 1,774 lines; let the honest `7,446` top-level / `35,202` soundness / `34,308` data / `18,129` classical breakdown—plus MB sizes—speak for itself).
- [ ] **Harmonize Box 6 (p. 29) & Immersion degree caps:** Either add `abbrev clampedLink` in `EmbWitnessToRotOcc.lean` or note Box 6 abbreviates the inline `List.range` expression; harmonize `degree D0.fst ≤ 100` (`VerifiedRot633.lean:387`, `EmbWitnessToRotOcc.lean:1536`) vs. `≤ 150` (`EmbWitnessB2Geometry.lean:146`, `EmbWitnessToRotOcc.lean:9`).
- [ ] **Purge stale internal Lean docstrings** (so skeptical referees grepping the tree don't panic):
  - `FourColor/Immersion/EmbWitnessPure.lean:7–8` — delete leftover `"compiles to native C (libEmbWitnessPure.dylib) for sub-second native_decide reflection!"`
  - `FourColor/Discharging/SphericalKirchhoffKarp.lean:11–14` — update `karp_tail_eliminates_deg_ge_16` $\to$ `deg_ge_15`.
  - `FourColor/Tangles/K3SynthExec.lean:160` — update `72 Base + 2 Derived = 74` $\to$ `79`.
  - `FourColor/Tangles/FastTangleBridge.lean:7` — remove stale `Std.Data.HashMap` / native-compiled description.
  - `FourColor/Tangles/FastTangleCerts633.lean:70` — clarify `zero allowUnsafeReducibility` is local to that module (since `VerifiedRot633.lean:36, 272, 364` benignly uses `set_option allowUnsafeReducibility true in attribute [local irreducible]` as an unfolding lock, just like SSReflect's `locked`).
  - `referee_kit/TriTrieBench.lean:4` — update `"Section 7.2"` $\to$ `"Section 7.3"`.
  - Section 7.1 (p. 30): add a one-line parenthetical noting the benign local tactic macro `macro "dne"` at `CContract.lean:146`, and in Section 5.2 / Box 5 clarify that `cpVal`'s `Fin 5` arguments represent shifted excess degrees $\min(\deg, 9) - 5 \in \{0,\dots,4\}$.

---

### PHASE 4: Publication Strategy & Next Steps

Once Phases 1–3 are done (honestly, most of this is a focused long weekend of TeX surgery and half a day of script/docstring cleanup), I see two winning venues:

1. **Flagship paper (*Forum of Mathematics, Pi* or *Journal of Automated Reasoning*):** With the prose calibrated to match the actual rigor of the Lean kernel, a clean 28–32 page version of this manuscript—leading with homological `SimpleGraph` foundations, honest `Sweep2` simple-graph contractions, 79-atom 4-pole factorization, $\Phi \equiv 0$ Kirchhoff–Karp discharging, degree-5 pinch immersion rigidity, and sound stepwise pure-kernel verification—will sail through peer review.
2. **Standalone Mathlib4 PR of Layer 1 (`SimpleGraph/PlaneMap`, 31 modules, 8,900 LOC, 0 reflection):** That library alone (`RotationSystem.Fills`, `EulerSharp`, `SphericalFiveColor`, `SimpleEquivalences`) is immediately reusable by the entire Lean 4 combinatorics community independently of the 4CT certificates.

Kyle, I know getting a 2,000-word critique out of the blue can feel like drinking from a firehose, so let me say it one more time: **I only spent six hours on your code and wrote you this blueprint because the underlying mathematics and Lean engineering are the real deal.**

If you'd like to talk through any of this, I'm happy to jump on a Zoom call next week. More than that—if you want another pair of hands to get this across the finish line, I'd genuinely enjoy helping you:
- rework Section 4.2 / Remark 4.3, Section 6.1, and Section 8 directly in LaTeX so the discrete geometry is bulletproof;
- draw clean geometric figures for the rhombic disphenoid $K_4 / V_4$ pillowcase and the degree-5 shared-apex pinch (`walkRightPure`);
- sanity-check the final rewritten draft (and run a final cold verification pass on `verify_standalone.py` and the regenerated tables) before you push to arXiv; and
- **once this paper is safely out the door**, poke around together at those exact integer coloring multiplicities and 1D Farkas ghost subspaces on $r = 6, 7, \dots, 10$—I have a hunch they talk directly to the rational polyhedral coloring cones I've been playing with in Java, and I'd love to see your exact rational probe scripts!

Take a couple days to digest all this, and drop me a line whenever you're ready to chat. Congratulations again on climbing the mountain—now let's clean off the summit cairn so everyone can see the view.

Warmly,

Rich

---
Richard Evan Schwartz  
Chancellor's Professor of Mathematics  
Department of Mathematics, Brown University  
Box 1917, 151 Thayer Street, Providence, RI 02912  
`richard_schwartz@brown.edu`
