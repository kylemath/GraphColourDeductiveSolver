# In the Mentor's Office: A 54-Turn Academic Mentorship Dialogue on the Lean 4 Four-Colour Proof, Unified Framing, and Publication Strategy

**Date:** November 18, 2026  
**Setting:** A cluttered corner faculty office, Department of Mathematics, late November afternoon into early evening snowfall  
**Participants:**
- **Mentor (`Gemini 4 Carbon High`):** Senior Professor of Structural Graph Theory & Formalized Mathematics
- **Researcher (`Mentee`):** Lead author of `GraphColourDeductiveSolver` (`UnconditionalFourColor.lean`)

---

## Act I — The Cold Skeptical Audit on the Desk (Turns 01–10)

### Turn 01/54 — Mentor (Carbon)

### Scene: A Cluttered Corner Office, Department of Mathematics — Late Afternoon, November 18, 2026

*[Stage direction: Grey November dusk settles early over campus outside the tall north window. Inside, warm desk lamps illuminate floor-to-ceiling shelvesbowing under Robertson–Seymour offprints, Mohar and Thomassen monographs, and dog-eared printouts of Gonthier’s SSReflect hypermap scripts. The long wall whiteboard has been freshly wiped clean, four uncapped dry-erase markers lined on the tray. On the oak desk between two steaming mugs of black coffee sits a crisp, stapled 16-page printout—`lean_four_colour_deductive_audit.pdf`—next to a marked-up copy of `HANDOFF_2026-11-18.md`. The Mentor slides one mug across the desk, leans back, and taps the stapled audit with a red pen.]*

Come in, sit down, grab that coffee while it's still hot. First—before I put on the hostile-referee spectacles—let me just say it out loud: `UnconditionalFourColor.olean` compiled cleanly against unmodified Mathlib4. Out of more than six thousand experimental Lean files in that workspace, you actually closed the entire 141-module, 63,059-line deductive cone from `SimpleGraph` all the way to `sphericalMap_four_color` and `planeMap_four_color` with zero `sorry` and zero custom axioms. People spend half a career talking about doing something like this; you went into the trenches and closed the loop.

Now, here is why I asked you to block off the whole afternoon before you push a single commit public or send anything out for review. We have six things to hammer out before we leave this room: first, a cold-eyed autopsy of this 16-page skeptical audit on my desk; second, the 2026 prior-art minefield so you don't walk into an ambush; third, whether this is one flagship paper or two, and what code upgrades have to land while the repo is still private; fourth, the exact narrative arc and what happens to the five drafts currently sitting in `Papers/`; fifth, target journal strategy; and sixth, how we release the Mathlib4 `PlaneMap` library, the interactive Proof Navigator in `docs/`, and the audit kit.

*[Stage direction: Flips open page 1 of `lean_four_colour_deductive_audit.pdf`, circling a paragraph in the Introduction.]*

Let's start with Act I—the cold skeptical audit. Suppose I'm Referee 1 at a top journal, I don't trust `HANDOFF_2026-11-18.md`, and I clone `GraphColourDeductiveSolver` onto a clean machine and run `verify_unconditional_four_color.sh`. Tell me plainly, stripped of all celebration: what does `UnconditionalFourColor.lean` *actually* prove in Lean's kernel, and what happened the very first time the skeptical audit ran your verification script on a fresh checkout?

### Turn 02/54 — Researcher

*[Stage direction: Sits down, wraps both hands around the coffee mug, opens a laptop beside the stapled audit printout, and gives a wry, self-deprecating laugh.]*

Thanks—honestly, hearing that out loud makes the last month of fighting 2-ball chord lemmas feel real. Because I'll admit, when we decided to run a zero-trust audit from first principles today, part of me braced for some subtle definitional cheat we'd talked ourselves past at 2 a.m.

Here is the unvarnished answer to your Referee 1 question. First, what happened when we ran `verify_unconditional_four_color.sh` cold on the consolidated checkout? **It crashed immediately.** It threw `unknown module prefix 'VerifiedRot586'`, because during the repository cleanup we git-ignored `.build/` and `.build_deps/` without chaining `build_upstream_deps.sh` and the Layer 4 build targets into the top-level verifier. Worse, when we actually read `verify_unconditional_four_color.sh` line by line, we realized it piped `#print axioms` into `head -n 14` and grepped *only* for `sorryAx`! If a referee had run that script cold, they'd have gotten a build failure in two seconds—and even if `.build/` had been cached, `head -n 14` was slicing off 605 lines of axiom output.

Once we threw away every assumption and compiled all 141 transitive modules from raw `.lean` text on `lean4:v4.35.0-rc3`—and double-checked that the upstream Mathlib4 checkout at commit `300d0e5357` had zero modified tracked files—what `UnconditionalFourColor.lean` *actually* proves in the kernel is two exact universally quantified theorems over unmodified `Mathlib.Combinatorics.SimpleGraph.Colorable 4`: one for any `SphericalMap n` (a finite simple graph with a single-orbit vertex rotation system whose $\mathbb{F}_2$ cycle space equals its facial coboundary space) and one for any `PlaneMap n` (inductively built from a single vertex by leaf additions and facial chord splits). No altered `Colorable` predicate—`G.Colorable 4` is definitionally `Nonempty (G →g ⊤)` by `rfl`—zero `sorry`, zero custom `axiom` or `opaque`, and zero `@[extern]` or `@[implemented_by]` tricks anywhere in all 6,148 Lean files.

### Turn 03/54 — Mentor (Carbon)

*[Stage direction: Chuckles grimly, underlining `head -n 14` in red ink on page 3 of `lean_four_colour_deductive_audit.pdf` before flipping to Table 2.]*

`head -n 14` in a verification script for the Four-Colour Theorem—thank goodness you caught that yourself in an adversarial audit instead of letting Georges Gonthier or Jeremy Avigad find it five minutes after cloning your repo! That right there justifies the entire audit exercise. Fix that script so a cold checkout builds Layers 2 through 4 cleanly from source and parses every single axiom line without truncation.

Now look at Table 2 right here with me, because when I first read `HANDOFF_2026-11-18.md`, my pulse spiked on one detail. In your handoff summary, the breakdown of the 616 `native_decide` certificates said: `FastTangleCerts586: 587`, `DischargingPure: 13`, `DCheck: 10`, `VerifiedRot586: 2`, and—right there in black and white—`SimpleGraph: 4`. For a Mathlib4 maintainer, seeing `SimpleGraph: 4` under compiler-trusted reflection is an instant red flag: it looks like `native_decide` leaked down into your foundational `PlaneMap` and `SphericalMap` definitions!

Walk me through what `SkepticalAudit.lean` actually found when you inspected the untruncated qualified names of those four `SimpleGraph.SphericalMap.*` axioms, and what that means for the cleanliness of Layers 1 and 2—oh, and while you're at it, tell me about those `.dylib` shared libraries (`libk3_tl_fast.dylib` and `libtl_closure_fast.dylib`) sitting in the workspace, because a paranoid referee grepping for binaries is going to ask whether Lean ever touches them.

### Turn 04/54 — Researcher

*[Stage direction: Leans forward and points to Table 2 on page 5 of the printout, then pulls up `DischargingSoundness.lean` on the laptop screen.]*

That `SimpleGraph: 4` line in the handoff doc fooled us too until `SkepticalAudit.lean` dumped the full 619-entry `#print axioms` list without grouping by top-level prefix! Those four axioms are `cp3125MatchCpVal_ok`, `cpMaxBounds_ok`, `buildUbEqExpected_ok`, and `karpAt_ok`. Every single one of them lives in **Layer 4**, inside `discharging/DischargingSoundness.lean`—they only carry the `SimpleGraph.SphericalMap.*` prefix because `DischargingSoundness.lean` opens `namespace SimpleGraph.SphericalMap` at the top of the file so dot-notation works cleanly on `T : SphericalMap m`!

What that means is huge for Mathlib4: **Layer 1 (`SimpleGraph/PlaneMap`, all 37 modules, 11,564 lines) and Layer 2 (`StudioMathLean`, all 10 modules, 4,376 lines) have literally zero `native_decide` axioms.** Not one. Every Jordan parity lemma, Kempe chain swap, homological Euler bound, and minimal-frame theorem is pure kernel type theory over the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

And good catch on those two `.dylib` files—if a referee runs `find . -name "*.dylib"`, they'll spot `libk3_tl_fast.dylib` and `libtl_closure_fast.dylib` immediately. Those are pure Python `ctypes` research accelerators from when we were exploring the Temperley–Lieb closure space offline; Lean never loads, links, or knows they exist, and our static scan confirmed `0` `@[extern]` declarations across all 6,148 `.lean` files. The only `.dylib` plugins Lean's evaluator touches during `native_decide` elaboration (`--load-dynlib`) are compiled strictly from `lean -c` C output emitted by Lean itself from our pure `.lean` modules (`SingleRuleK3`, `FastTangleExec`, `DischargingPure`). Frankly, before we make the repo public, we should either quarantine those two Python `.dylib` binaries out of the tree or replace them with a clean Makefile so nobody mistakes a Python scratch binary for a foreign-function backdoor.

### Turn 05/54 — Mentor (Carbon)

*[Stage direction: Nods approvingly, jotting "Purge precompiled Python .dylibs before public release" on the corner of the whiteboard, then taps the middle rows of Table 2 in `lean_four_colour_deductive_audit.pdf`.]*

Definitely strip those precompiled Python `.dylib` binaries out of git history or build them strictly on demand in an isolated Python directory—never hand a skeptical referee a binary blob they have to reverse-engineer just to prove Lean ignores it. And the fact that all 47 modules across Layers 1 and 2 (`15,940` lines of code!) sit at literally zero `native_decide` is gold; hold onto that thought for when we talk about upstreaming to Mathlib4.

Now let's talk about the third nuance in this audit, because this one cuts right to the heart of your mathematical story. In `UnconditionalFourColor.lean`, you export `sphericalMap_four_color`, `planeMap_four_color`, and right underneath them, `single_K3_generates_all_74_prime_tangles : K3SynthExec.checkAll74FromSeedK3 = true`. When I read `HANDOFF_2026-11-18.md`, my casual impression was that the main four-colour proof *literally executes* `seedK3` to generate the 74 prime boundary tangles (`15,567` balanced partitions) on its deductive path to `Colorable 4`.

*[Stage direction: Peers over reading glasses at `mentee`.]*

Then I read page 5 of the skeptical audit, and `SkepticalAudit.lean` caught something subtle in the axiom cones: `single_K3_generates_all_74_prime_tangles` is currently a *companion theorem* on the exact same `dict74Exec` data constant, not an internal premise inside the proof term of `sphericalMap_four_color`! Walk me through how `dict74Exec` is actually wired right now between `FastTangleCerts586.dict74Exec_valid` and `K3SynthDict74`, and tell me candidly: right now, is that decoupling a soundness shield or a rhetorical landmine if we pitch this as a "single-triangle proof"?

### Turn 06/54 — Researcher

*[Stage direction: Walks up to the clean whiteboard, picks up the blue marker, and draws a central box labeled `dict74Exec (74 prime tables, 15,567 entries)` with two arrows branching out of it.]*

Look at this Y-junction—because you just put your finger on the single sharpest thing `SkepticalAudit.lean` uncovered. Right now, there is one concrete constant in memory, `FastTangleData586.dict74Exec`. On the left branch, `FastTangleCerts586.dict74Exec_valid` checks `checkPrimeDictValid dict74Exec = true` by running local proper-4-colouring backtracking on each of those 74 prime subgraphs (`EvalPrimeSpec`), and *that* is the theorem `FastTangleBridge` feeds into all 586 configuration certificates and ultimately into `sphericalMap_four_color`. On the right branch, `K3SynthDict74` evaluates 74 straight-line `K3Prog` wiring expressions starting solely from `SingleRuleK3.K3Prog.seedK3`—a single triangle—and certifies `checkAll74FromSeedK3 = true`, proving bit-for-bit equality with that exact same `dict74Exec` table!

If I'm being brutally honest with you? Right now it's **both** a soundness shield and a rhetorical landmine. For pure trust in `sphericalMap_four_color`, the decoupling was originally defensive: even if someone doubted our triangle-gluing interpreter `K3SynthExec`, `sphericalMap_four_color` didn't care because `dict74Exec` was already validated directly against subgraph colourings.

**But** if we submit a flagship paper claiming *"We deductively reduce the Four-Colour Theorem to a single $K_3$ rule,"* and a sharp Lean referee runs `#print axioms sphericalMap_four_color` and notices `K3SynthDict74` isn't even in its dependency cone? They'll skewer us! They'll say: *"Your main proof term still uses 74 local backtracking checks; the $K_3$ synthesis is just a side theorem bolted onto the end of the file."* And the crazy part is we *already* proved `evalK3ProgCanonFast_iff_EvalK3` in `K3SynthExec.lean`—we're one short bridge lemma away from routing `sphericalMap_four_color` straight through `seedK3`!

### Turn 07/54 — Mentor (Carbon)

*[Stage direction: Walks up beside `mentee` at the whiteboard, picks up the red marker, and draws a dotted arrow connecting the `seedK3` branch directly into `sphericalMap_four_color` with a question mark beside it.]*

Leave that Y-junction right there on the board—do not erase it, because in twenty minutes we are coming back to whether you should weld that bridge shut before anyone outside this room ever sees the repository. A formal referee *always* runs `#print axioms` on the headline theorem, and if the title or abstract promises single-triangle synthesis, the dependency cone had better match the prose 100%.

While we're staring at `#print axioms`, let's interrogate the elephant in Table 2: **616 `._native.native_decide.ax_1_1` axioms**—587 in `FastTangleCerts586`, 13 in `DischargingPure` covering those `42,328` link words, 10 in `DCheck`, 4 in `DischargingSoundness`, and 2 in `VerifiedRot586`. Now, you and I both know `native_decide` in Lean 4 isn't `sorry`, and there's zero `@[extern]` C++ hiding underneath. Still, if Georges Gonthier or Mario Carneiro is sitting on your referee panel, they're going to point out that Coq's 2005 proof reduced everything inside the kernel's own conversion checker, whereas `native_decide` trusts Lean's code generator and C compiler (`lean -c` + `clang`).

What puzzles me when I look at the first row of Table 2 is that `karpPotentialCheck_ok`—checking all `3,125` five-grams against `1,512`—compiled with **zero** `native_decide` and **zero** standard axioms via pure kernel `decide`, and so did `cert_Birkhoff_dReducible`! Why did `karpPotentialCheck_ok` sail through Lean's pure kernel reducer while the other 616 certificates needed `native_decide`? What specific data structures inside `FastTangleExec` and `DischargingPure` choked the kernel WHNF reducer?

### Turn 08/54 — Researcher

*[Stage direction: Taps the `Array.anyM.loop` note in `SkepticalAudit.lean` on the laptop screen, shaking head with a grin.]*

We actually tested that exact question empirically in `SkepticalAudit.lean` today! We tried replacing `by native_decide` with pure kernel `by decide` on a tiny $r = 4$ ring check in `DCheck` and on `FastTangleExec.checkLinearDCert` for a single small configuration—thinking, *"Hey, $r = 6$ only has $C_6 = 132$ Catalan colourings, surely the kernel reducer will chew through one configuration in half a second!"*

Instead, Lean's kernel hung immediately at max heartbeats! When we inspected the trace, it wasn't the combinatorial size at all—it was **`Array` indexing and `Array.anyM.loop` / `Std.HashMap`**. In Lean 4's compiled runtime, `Array.get!` is an `O(1)` C pointer dereference, and `for x in arr` compiles to a tight machine loop. Inside Lean's **kernel WHNF reducer**, however, `Array` is just a wrapper around a linked `List`, every bounds-checked array lookup unfolds `Fin` arithmetic and list traversal, and monadic `for`/`anyM` loops compile through well-founded recursion combinators (`WellFounded.fix`) whose proof terms explode when unfolded symbolically!

Compare that with `SphericalKirchhoffKarp.karpPotentialCheck_ok` (`3,125` 5-grams) and the five `SingleRuleK3` theorems (`cert_Birkhoff_dReducible`, `cert_Bernhart_dReducible`, `cert_Pent55_dReducible`, `cert_Tri555_dReducible`). Both of those were written over plain structural `List` recursion with `Nat`/`Int` pattern matching—zero `Array`, zero `HashMap`, zero `WellFounded.fix`—and Lean's kernel chewed through all `3,125` 5-grams with `0` `native_decide` and even `0` classical axioms! Even `DischargingPure` (`CertPure0..3`) was already halfway converted to `List`, except a few inner lookups and `String` hex-decoders still blocked pure kernel reduction.

### Turn 09/54 — Mentor (Carbon)

*[Stage direction: Returns to the desk, takes a slow sip of coffee, and turns to Section 2 ("Layer 1: Combinatorial Plane Maps, Homological Spherical Maps...") of `lean_four_colour_deductive_audit.pdf`.]*

`Array.anyM.loop` and `WellFounded.fix` choking the kernel WHNF reducer while plain structural `List` recursion sails through `3,125` five-grams with zero axioms—bookmark that, too, because when we get to Act III we're going to have a serious talk about whether `616` has to stay `616` or whether we can drive it all the way to `0`.

Before we leave Act I, let's nail down the fourth skeptical nuance: the mathematical boundary at the very top of `UnconditionalFourColor.lean`. A classical topologist—or a fussy structural graph theorist—picks up your theorem statement and sees `M : SimpleGraph.SphericalMap n` and `M : SimpleGraph.PlaneMap n`, not "a finite graph continuously embedded with Jordan-arc edges in $\mathbb{R}^2$" and not "a finite graph with no $K_5$ or $K_{3,3}$ minor."

Two sharp questions before we close the book on the audit: first, how did the five positive and negative semantic probes in `SkepticalAudit.lean` prove beyond a shadow of a doubt that `SphericalMap` and `PlaneMap` are neither vacuous nor permissive of higher-genus impostors like toroidal $K_5$? And second, where *exactly* is the boundary line between your combinatorial/homological carrier and continuous $\mathbb{R}^2$ planarity—and is that boundary one inch narrower, wider, or cleaner than Gonthier's 2005 hypermap formulation?

### Turn 10/54 — Researcher

*[Stage direction: Flips to page 4 of the audit printout and sketches a quick torus with $K_5$'s five 4-cycle faces on the corner of a yellow legal pad.]*

That was actually my favourite part of writing `SkepticalAudit.lean`, because if you accidentally over-constrain `SphericalMap`, you could vacuously "prove" 4-colourability by only admitting 4-degenerate graphs—and if you under-constrain `RotationSystem.Fills`, you'd accidentally let toroidal graphs sneak in and prove `False`!

So we hit it from both sides inside Lean's kernel. **Positively**, we instantiated `planeMap_four_color` on `PlaneMap.tetrahedron` ($K_4$) and `sphericalMap_four_color` on `Icosahedron.sphericalMap`—12 vertices, 30 edges, strictly 5-regular. Every single vertex of the icosahedron has degree 5, so Layer 1's degree-$\le 4$ Kempe reduction is completely helpless on it; the theorem *has* to survive triangulation, discharging, and configuration reduction. **Negatively**, we proved `no_sphericalMap_K5` and `no_planeMap_K5` (since $K_5$ isn't 4-colourable by pigeonhole), and then we hand-built `k5TorusRotation`: an explicit cyclic 4-regular rotation system on $K_5$ with 5 quadrangular facial orbits on the torus ($V - E + F = 5 - 10 + 5 = 0$). Lean's kernel certified by `decide` that `k5TorusRotation` is a completely valid `RotationSystem`, and then proved `¬ k5TorusRotation.Fills`—because a non-contractible meridian cycle on $\mathbb{T}^2$ cannot be written as an $\mathbb{F}_2$ sum of face boundaries!

As for where the exact boundary sits: `SphericalMap` is literally Saunders Mac Lane's 1937 algebraic planarity criterion ($H_1(\Sigma; \mathbb{F}_2) = 0$ on a connected cellular rotation system), and `PlaneMap` is Tutte-style constructive planar map generation—both sitting **directly on `Mathlib.Combinatorics.SimpleGraph`**. What we do *not* formalize inside Lean is the continuous Jordan–Schoenflies theorem in $\mathbb{R}^2$ or Kuratowski's theorem turning an unembedded $\{K_5, K_{3,3}\}$-minor-free graph into a rotation system. Compared to Gonthier's 2005 Coq proof, Gonthier added a rectilinear open-patch discretization of $\mathbb{R}^2$ at the top, *but* his entire graph-theoretic core lived on permutation triples (`hypermap`: `e ∘ n ∘ f = id`) rather than simple graphs—so for any discrete mathematician or Mathlib user working with actual graphs, our `SimpleGraph` boundary is vastly cleaner, provided we state candidly in Section 1 that our domain is combinatorial genus-0 maps rather than point-set curves in $\mathbb{R}^2$.

## Act II — Navigating the 2026 Prior-Art Minefield (Turns 11–20)

### Turn 11/54 — Mentor (Carbon)

*[Stage direction: Closes `lean_four_colour_deductive_audit.pdf` with a satisfied slap, stands up, walks to the left third of the long whiteboard, and draws a heavy red box titled `DEAD ON ARRIVAL IN 2026`.]*

Good. That closes Act I: the deductive chain is real, `SphericalMap` is literally Mac Lane's 1937 $\mathbb{F}_2$ homology criterion directly over `SimpleGraph`, toroidal $K_5$ dies at the gate, the 5-regular icosahedron goes through cleanly, and we know the exact four engineering warts we need to address.

Now put down your coffee for a second, because we need to enter Act II: **the 2026 prior-art minefield**. Whenever a group finishes a 63,000-line tour de force, there is an overwhelming temptation to reach for one of two lazy headline pitches—and in November 2026, *both* of those pitches will get your paper desk-rejected in forty-eight hours.

*[Stage direction: Writes two bullet points inside the red box with sharp strokes of the marker: `1. "First Lean 4 Proof of 4CT"` and `2. "Faster 4-Colouring Algorithm / Patentable Solver"`.]*

Look at Bullet 1: if you even *whisper* "first Lean 4 formalization of the Four-Colour Theorem," every ITP referee knows `corun1024/4ct` already ported Gonthier's 2005 Coq/SSReflect proof of the 633-configuration RSST hypermap architecture into Lean 4 earlier this year. And look at Bullet 2: I glanced at `todays_solver_surface_report.tex` in `Papers/solver_surface_report/`, where you got that sleek $O(n \log n)$ compiled BDD runtime sheet—and somebody in a university tech-transfer office always asks if a fast colouring engine is patentable. First, pure mathematical algorithms and formal proofs aren't patentable subject matter anywhere that matters, and trying to wall off a Four-Colour proof behind IP would make you a pariah in both math and Mathlib; second, on pure asymptotic speed, Inoue, Kawarabayashi, and colleagues (`arXiv:2610.39753`) just smashed Robertson–Sanders–Seymour–Thomas's $O(n^2)$ barrier all the way down to optimal deterministic **$O(n)$ linear time** this autumn! So tell me honestly: with "first in Lean 4" taken by `corun1024/4ct` and "optimal $O(n)$ algorithm" taken by Inoue et al., why does the mathematical world *need* your proof?

### Turn 12/54 — Researcher

*[Stage direction: Laughs, picks up the green marker, and walks up to the middle panel of the whiteboard right next to the red `DEAD ON ARRIVAL` box.]*

You're preaching to the converted—in fact, I flipped the GitHub repo back to private last night while we asked ourselves that exact patent-and-algorithm question! Once we looked coldly at Inoue, Kawarabayashi, Miyashita, Mohar, Thomassen, and Thorup's two 2026 papers (`arXiv:2603.24880` and `arXiv:2610.39753`), any illusion of competing on asymptotic colouring runtime evaporated. Our discharging lemma (`spherical_kirchhoff_exists_pos_discharged_vertex`) finds *one* positive-charge vertex per pass, and our 359 C-reducible configurations unwind through spoke-tree contractions and global Kempe-chain flood-fills—so extracted as a solver, it sits squarely in RSST's $O(n^2)$ complexity class (even if our compiled BDD decision diagram evaluates the 281 local rules in 434 instructions per vertex!), while DSATUR smokes any 4CT reducer by orders of magnitude on general industrial graphs where 5 colours are fine. Patents are 100% off the table.

And on `corun1024/4ct`—thank goodness we checked that head-on instead of stumbling into review blind. `corun1024/4ct` is an impressive engineering feat, **but it is a translation of Gonthier's 2005 Coq proof, which is itself a translation of RSST's 1997 proof.** Think about that: from 1997 to 2026, every verified proof of the Four-Colour Theorem has been the *exact same mathematical proof*—633 D-reducible configurations treated as 633 separate subgraph backtracking black boxes, glued over permutation hypermaps where simple graphs disappear!

*[Stage direction: Writes across the top of the center whiteboard panel: `NEW PROOF ARCHITECTURE, NOT A PORT`.]*

Why does the mathematical world need *ours*? Because for half a century, mathematicians have complained that computer proofs of 4CT tell you *that* every configuration reduces without telling you *why* they all reduce from a common algebraic root. We didn't port RSST or Gonthier—we discovered a **new, genuinely compositional mathematical proof** directly on `SimpleGraph`, where interior colourability factors algebraically down to **a single triangle**.

### Turn 13/54 — Mentor (Carbon)

*[Stage direction: Eyes light up; grabs the black marker and draws four numbered slots down the center whiteboard panel under `NEW PROOF ARCHITECTURE, NOT A PORT`, labeling Slot 1: `1. Single-Rule K3 -> 74 Prime 4-Strand Tangles -> 586 Configs`.]*

Now *that* sentence—"from 1997 to 2026, every verified proof of the Four-Colour Theorem has been the exact same mathematical proof"—belongs in paragraph two of your introduction. `corun1024/4ct` faithfully ported a twenty-year-old Coq script of a thirty-year-old hypermap proof; you changed the mathematics itself. Let's put all four genuinely original breakthroughs up on this board and stress-test every single one as if Paul Seymour were sitting in that armchair.

Start with **Breakthrough 1: `seedK3` and the 4-strand chromatic tangle algebra**. If I walk into a graph theory seminar and say, *"We don't run 586 independent subgraph-colouring solvers; every interior colourability table factors from a single triangle $K_3$ through 74 prime 4-strand tangles,"* every hand in the room goes up at the words **4-strand**. Because our configurations have rings of size $6 \le r \le 14$! Naively, an $r$-ring configuration talks to the outside world through $r$ boundary vertices, so its Temperley–Lieb or chromatic boundary algebra ought to have $r$ strands, which blows up exponentially as $r$ hits 14.

Convince Paul Seymour right here at the board: how do you bottleneck configurations with rings up to size 14 and up to 12 interior vertices through a **4-strand** tangle interface (`15,567` canonical balanced partitions across 74 prime tables), and what are the exact combinators in `K3Prog` that build every single one of those 74 primes from `seedK3` alone?

### Turn 14/54 — Researcher

*[Stage direction: Steps to the whiteboard, draws an $r = 12$ configuration disk sliced vertically by internal planar cuts of size $\le 4$, and writes the three constructors of `K3Prog` underneath.]*

Here is the exact geometric secret you hand Paul Seymour—and it comes straight from pathwidth of planar configuration interiors. Yes, the outer ring $R$ has up to $r = 14$ vertices, so *globally* there are up to $74{,}697$ Catalan colourings on the whole ring. **But you never need an $r$-strand operator in the middle of the disk!** Every one of our 586 configurations has a small interior (at most 12 interior vertices) that decomposes across planar cuts meeting at **at most 4 interface poles**—two poles on the left cap, two poles on the right cap, or a bowtie pinch (`BowtieJoin`). Each prime building block carries its own outer ring arc plus at most 4 active stitching poles, and modulo $S_4$ first-appearance canonicalization, every single interior piece across all 586 configurations collapses into just **74 prime tables** (72 base tables + 2 bowtie-pinch bimodules, `15,567` canonical entries total)!

Now look at how `SingleRuleK3` generates *all 74* of those prime tables with **zero** subgraph backtracking, using an inductive language `K3Prog` with literally **three constructors**:
1. `seedK3 (u v w)` — a single proper triangle `{u, v, w}` (`ca != cb && cb != cc && ca != cc`);
2. `glueK3 p (a b w)` — paste one new triangle `(a, b, w)` onto edge `(a, b)`, where Klein 4-group XOR (`a ^^^ b ^^^ c` on `Fin 4`) gives deterministic 1-swap forced colours; and
3. `forgetVertex p h` — **existentially project out** a completed interior hub `h` the moment all its incident triangles have been glued, keeping the active frontier tiny!

Even better—what if a C-reducible quotient $K / X$ needs a bare non-facial spoke or quotient edge that isn't part of a facial triangle? We proved `spokeGadget_iff`: gluing *two* `K3` triangles on a fresh dummy apex $z$ and immediately calling `forgetVertex z` expresses an arbitrary single edge $(u, v)$ (`exists_color_avoiding_three`), with zero extra constructors! So every wheel core, Birkhoff diamond, bowtie bimodule, and C-quotient reduces algebraically to `seedK3` + `glueK3` + `forgetVertex`.

### Turn 15/54 — Mentor (Carbon)

*[Stage direction: Whistles softly at `spokeGadget_iff`, circles `seedK3 + glueK3 + forgetVertex` in green on the whiteboard, and writes Slot 2 underneath: `2. Native SimpleGraph + F_2 Homology (H_1 = 0) vs. Hypermaps`.]*

`spokeGadget_iff` synthesizing a bare non-facial quotient edge out of two triangles and an existential `forgetVertex`—Paul Seymour is going to smile at that one. That is genuine algebraic combinatorics: bounded pathwidth of configuration interiors meeting relational tree-decomposition (`seedK3`, `glueK3`, `forgetVertex`), rather than 586 brute-force SAT calls.

Now let's put **Breakthrough 2** under the same microscope: **native `Mathlib.Combinatorics.SimpleGraph` plus $\mathbb{F}_2$ homology ($H_1 = 0$) instead of permutation hypermaps**. Remember *why* Gonthier in 2005—and `corun1024/4ct` copying him in 2026—abandoned simple graphs and reformulated everything as Tait 3-edge-colourings of cubic permutation hypermaps (`e ∘ n ∘ f = id`). In Coq twenty years ago, proving the discrete Jordan curve theorem for alternating vertex-coloured Kempe chains on a `SimpleGraph` looked like a combinatorial nightmare, whereas Moebius/Euler genus formulas on permutation triples are ten lines of group orbit counting. The price, of course, was that for twenty-one years no graph theorist could plug a formal 4CT lemma into an actual `SimpleGraph` library!

Tell me how you beat the trap that scared Gonthier off simple graphs: when two bicoloured vertex Kempe chains—say $\{1,2\}$ and $\{3,4\}$—try to cross inside an $r$-ring on `SimpleGraph (Fin n)`, how does your $\mathbb{F}_2$ homological `Fills` carrier (`SphericalMap`) plus `PlaneMap` (`JordanEven`) give you rock-solid Kempe-chain separation *without* passing through hypermaps or Tait edge-colourings?

### Turn 16/54 — Researcher

*[Stage direction: Draws a vertex $x$ (or an $r$-ring) on the whiteboard with four cyclically ordered attachments $v_0, v_1, v_2, v_3$, shading half the faces `1 : ZMod 2` and the other half `0 : ZMod 2`.]*

Look how clean it becomes once you drop hypermaps and use $\mathbb{F}_2$ homology (`ZMod 2`) directly on `SimpleGraph`! Suppose $v_0, v_1, v_2, v_3$ appear in cyclic rotation order around a hub $x$ (or around an $r$-ring), and suppose a $\{1, 3\}$-Kempe walk $p'$ joins $v_0$ to $v_2$ while a $\{2, 4\}$-Kempe walk $q'$ tries to join $v_1$ to $v_3$ without touching $x$.

Close $p'$ through the two spokes $(v_2, x)$ and $(x, v_0)$ to get an even-degree 1-chain on `M.graph`. Because `M : SphericalMap n` satisfies `M.rotation.Fills`, that closed 1-chain is the $\mathbb{F}_2$ coboundary of an explicit **face-region indicator** $c_0 : \text{Face} \to \mathbb{Z}_2$! In the cyclic dart order around $x$, $c_0$ flips across dart $(x, v_0)$ and stays constant across $(x, v_1)$ until $(x, v_2)$—so the faces incident to $q'$ at $v_1$ sit in the $c_0 = 1$ region while the faces at $v_3$ sit in the $c_0 = 0$ region. As $q'$ walks from $v_1$ to $v_3$ avoiding $x$, the only way the local face indicator can flip from $1$ to $0$ in $\mathbb{Z}_2$ is for $q'$ to hit a vertex $z$ in the support of $p'$! That's literally one general lemma, `alternating_walks_intersect`, and the moment $z \in p' \cap q'$, $z$ would have to carry a colour in $\{1, 3\} \cap \{2, 4\} = \emptyset$—contradiction!

Zero Tait 3-edge-colouring detours, zero dual-graph blowups, and `FourColorExtension.lean` proves `four_colour_hopposite` in thirty lines directly on `M.graph.induce`! Even better, for `PlaneMap` (`JordanEven.lean`), constructor induction on leaf-grow and chord-split (`liftSplitCoeffs`) proves `Fills` constructively, so every `PlaneMap` automatically inherits `SphericalMap` at zero extra cost.

### Turn 17/54 — Mentor (Carbon)

*[Stage direction: Taps the `ZMod 2` face-shading sketch on the whiteboard with the cap of the marker, grinning, then writes Slot 3 right beneath Slot 2: `3. Zero-Axiom 5-Gram Karp Potential Tail Bound (d >= 16) + 2-Hop Kirchhoff`.*]

`alternating_walks_intersect` via $\mathbb{Z}_2$ face-coboundary parity—honestly, that thirty-line proof of `four_colour_hopposite` belongs in graduate graph theory textbooks. Instead of dragging students through dual cubic multigraphs and Tait edge-colourings just to swap a Kempe chain at a degree-5 vertex, you let $H^1 = 0$ over $\mathbb{F}_2$ do the topology directly on `SimpleGraph`.

Now take me to **Breakthrough 3**: **the 2-hop skew-symmetric Kirchhoff flow (`R = 281` rules at denominator scale `M = 2,520`) and that zero-axiom 5-gram Karp potential tail bound (`karpPotentialCheck_ok`) killing every hub of degree $d \ge 16$**. Anyone who has ever read RSST's 1997 discharging paper—or suffered through Gonthier's `discharge.v`—remembers that finite degrees $5 \le d \le 11$ are just brute-force enumeration, whereas the *infinite* degree tail $d \ge 12$ is where human proofs turn into a swamp of ad-hoc fan-splitting, hats, and inductive degree bounds.

Walk me through the magic trick in `SphericalKirchhoffKarp.lean`: how do you turn an *infinite* family of arbitrary cyclic spoke links of degree $d = 16, 17, 100, 10{,}000$ into a single finite `3,125`-case check (`5^5` five-grams bounded by `1,512 / 2,520 = 0.6`), proven in Lean's pure kernel with **zero** axioms?

### Turn 18/54 — Researcher

*[Stage direction: Flips to Figure 1A on page 13 of `lean_four_colour_deductive_audit.pdf` and points to the two crossing straight lines—initial Euler charge $6 - d$ vs. the post-discharging ceiling $6 - 0.4 d$.]*

That infinite tail $d \ge 12$ used to terrify me in RSST—all those pages of bespoke "hat" and "fan" lemmas just to cap incoming charge per sector! Here is how `SphericalKirchhoffKarp.lean` turns that entire infinite family into one uniform `3,125`-entry finite check.

First, scale Euler's Gauss–Bonnet charge by $M = 2{,}520 = \mathrm{lcm}(1, \dots, 10)$, so every vertex starts at integer charge $c_0(v) = 2{,}520(6 - \deg(v))$, and define dart flow via skew-symmetrization $\varphi(e) = \mathrm{out}(e^{\mathrm{sym}}) - \mathrm{out}(e)$ so global conservation $\sum_v c_1(v) = \sum_v c_0(v) \ge 30{,}240 > 0$ holds identically in three lines. Now look at any center hub $v_0$ of degree $d \ge 9$. Every single rule in `rules281` restricts the sender's degree to $5 \le n_U \le 8$—so $v_0$ sends **zero** outgoing charge! It only receives charge along its $d$ spokes $w_0, \dots, w_{d-1}$.

Along spoke $w_i$, a 2-hop rule tests degrees in $w_i$'s local 2-ball. If we pessimistically **relax** every unconstrained outer 2-ring fan vertex—letting every compatible positive rule fire and keeping negative deductions only when forced by $v_0$'s own 1-ring (`evalMaxsatChecked`)—the maximum incoming charge along spoke $w_i$ becomes a pure function $c^+(L_{i-2}, L_{i-1}, L_i, L_{i+1}, L_{i+2})$ of **five consecutive clamped 1-ring degrees** around $v_0$, each in $\{5, 6, 7, 8, 9\}$! That turns arbitrary cyclic spoke neighbourhoods of degree $d = 16$ or $d = 10{,}000$ into closed walks on the $5^4 = 625$-vertex de Bruijn graph with $5^5 = 3{,}125$ edges, where Karp's maximum-cycle-mean / Bellman–Ford potential bound applies. Even cleaner: for `rules281`, even with zero potential ($\phi_{625} \equiv 0$), **every single one** of the $3{,}125$ five-grams satisfies $c^+ \le 1{,}512$—literally $0.6$ Euler units per spoke—which Lean's pure kernel verifies by `decide` in `karpPotentialCheck_ok` with **zero axioms**! Sum over all $d$ spokes: $2{,}520(6 - d) + 1{,}512 d = 15{,}120 - 1{,}008 d$, which is $\le -1{,}008 < 0$ for every $d \ge 16$, and filters $9 \le d \le 15$ down to `9,156` surviving dihedral words—leaving just **one** canonical word, $5^{15}$, at $d = 15$!

### Turn 19/54 — Mentor (Carbon)

*[Stage direction: Writes `15,120 - 1,008 d < 0 (d >= 16)` in crisp letters under Slot 3, shakes head in genuine admiration, and writes Slot 4 at the bottom of the center panel: `4. Sub-633 Formal Registry (586 = 227 D + 309 CF + 50 CM): Spoke-Tree CGlueMerge + 2-Ball Immersion Rigidity`.]*

One surviving word $5^{15}$ at degree 15, and everything $d \ge 16$ annihilated by a $5^5$ de Bruijn ceiling with literally zero axioms—that replaces ten pages of agonizing RSST fan-cap inequalities with half a page of clean mathematics.

Now finish the whiteboard picture for Act II with **Breakthrough 4**, because there is a reason RSST stopped at 633 configurations and Gonthier kept as close to pure D-reducibility on hypermaps as humanly possible. To compress the unavoidable set below 633 down to **586 active configurations** (`227` D-reducible plus `359` C-reducible: `309 CF` and `50 CM`), you had to walk straight into two formalization buzzsaws that scare every graph theorist:

First, **C-contraction on a `SimpleGraph` (`CGlueMerge`)**: in a hypermap or multigraph you can contract arbitrary edges lazily, whereas contracting `359` different spoke-forest patterns inside a `SimpleGraph` threatens to create self-loops or collapse distinct ring vertices unless short separating cycles (`Sep4`, `Sep5`) are ruled out with surgical precision. Second, **2-ball immersion rigidity (`hasRotOcc_of_verifyEmbPure`)** across those `42,328` positive-charge link words (`25,496` immersion + `16,832` embedded): in a small triangulation $T$, a radius-2 neighbourhood template around $v_0$ isn't guaranteed to embed injectively—two boundary vertices of the abstract 2-ball might collide in $T$! How did you slay both of those dragons without adding a single axiom?

### Turn 20/54 — Researcher

*[Stage direction: Taps Slot 4 on the whiteboard and pulls up `todays_solver_surface_report.pdf` beside `EmbWitnessToRotOcc.lean` on the laptop.]*

Those two buzzsaws were the hardest code in the entire 63,000 lines—and there's actually a deep phase-transition reason why we landed at **586** instead of stopping at 633 or pushing to 550! When we mapped the $(C, R)$ Benders surface, we found a sharp radius-2 locality wall right around $C \approx 588$: down to 586 configurations, mirror-closed 2-hop/3-ball rules compress cleanly to $R = 281$ rules, whereas pushing below 584 causes a vertical explosion into thousands of 3-ball rules.

To reach 586 on `SimpleGraph`, we split C-reducibility into two explicit formal strata over internal 6-connectivity (`SepAll` killing separating 3-, 4-, and non-trivial 5-cycles in minimal counterexamples):
- For the **`309 CF` (fold-safe)** configurations, spoke-forest contraction keeps all $r$ outer ring vertices pairwise distinct (`CGlueU`), so no ring vertices identify;
- For the **`50 CM` (merged-ring)** configurations (`CGlueMerge.lean`), contracting interior paths *intentionally identifies* pairs of non-adjacent ring vertices! On `SimpleGraph`, the danger is creating a self-loop—which happens if and only if two merged ring vertices were *already* adjacent across an exterior chord or short path in $T$. Internal 6-connectivity plus explicit cycle-length guards prove loop-freeness of the contracted `SphericalMap` quotient $T / X$ with zero hand-waving, so induction colours the strictly smaller quotient and lifts a constrained colouring back to the ring!

And for **2-ball immersion rigidity**: across the `42,328` surviving canonical link words, `25,496` die immediately because their unconditional upper bound already satisfies $\mathrm{ub}_0 \le 0$, leaving `16,832` words closed by register-bitmask branch-and-bound trees whose leaves emit 2-ball witnesses. In `Window2BallRigidity.lean` and `Window2BallChords.lean`, internal 6-connectivity proves three local-to-global rigidity theorems around $v_0$: the 1-ring is chordless (`oneRing_no_chord`), interior 2-ring fan vertices are injective across sectors except at shared facial triangle apices (`fan_injective_across_sectors`), and the *only* 2-ring chords are consecutive fan steps and degree-5 bridges (`fan_chord_characterization`). The one sneaky geometric trap Lean caught for us was **degree-5 outer pinches**, which `EmbWitnessToRotOcc.lean` resolves cleanly via `walkRightPure` right-walk boundary representatives (`hostB2_inj`)!

## Act III — Rejecting Salami-Slicing & Locking In Two Pre-Submission Upgrades (Turns 21–30)

### Turn 21/54 — Mentor (Carbon)

*[Stage direction: Freezes mid-step, points the marker straight at `mentee`, and repeats slowly.]*

Hold on—listen to the sentence that just came out of your mouth: *"The one sneaky geometric trap Lean caught for us was degree-5 outer pinches."* That takes us straight into **Act III**, which is the single biggest strategic fork in the road this afternoon: **one unified flagship paper, or two separate papers?**

Let me play the cautious, conventional department chair for sixty seconds, because you are going to hear this advice from half our colleagues. A traditionalist looks at those four pillars on the whiteboard and says: *"Don't mix church and state! Write Paper A as a pure, 35-page structural graph theory paper—`seedK3`, the 4-strand prime tangles, the 5-gram de Bruijn Karp bound, and the 586 D+C registry—with zero Lean syntax so classical combinatorialists don't break out in hives. Then write Paper B for ITP or JAR on the 63,059-line Lean 4 formalization!"*

Before I tell you what I think of that advice, push back on the cautious chair yourself. Did you sit down with a legal pad, invent those four clean mathematical objects in isolation, and then hand them over the wall to Lean 4—or what actually happened inside the trenches when the math and the typechecker collided?

### Turn 22/54 — Researcher

*[Stage direction: Slaps a hand lightly on the stack of early `Papers/` printouts on the desk, leaning forward.]*

Honestly, splitting it into Paper A and Paper B feels completely disjoint—and worse, **dishonest about how the proof actually came into existence**. You only have to look at `four_colour_programme_2026.tex` sitting right here in `Papers/` to see proof of that! When we started on paper and in Python, we were chasing continuous primal–dual LP dual weights and developing-map holonomies. The *moment* we tried to force those ideas through Lean 4's kernel, everything flabby or hand-wavy shattered against the typechecker—and what grew back in its place was cleaner mathematics!

We didn't invent `SphericalMap` over $\mathbb{F}_2$ on a chalkboard and then translate it; Lean's refusal to let us wave our hands past Jordan arcs on `SimpleGraph` *forced* us back to Mac Lane's $\mathbb{F}_2$ coboundary condition. We didn't invent the integer $M = 2{,}520$ 5-gram Karp bound out of pure aesthetic whim; formalizing LP dual floats was ugly, whereas `karpPotentialCheck_ok` gave us a 3,125-case integer ceiling that compiled in zero axioms! And we certainly didn't foresee `walkRightPure` for degree-5 outer pinches or explicit loop-free cycle guards on the 50 `CM` merged-ring contractions until `EmbWitnessToRotOcc.lean` and `CGlueMerge.lean` refused to typecheck without them!

Think about how crazy the "cautious chair" split would be for referees, too: in "Pure Math Paper A," how on earth does a graph-theory referee verify 281 2-hop rules across 16,832 branch-and-bound trees and 50 merged-ring C-contractions *without* the Lean proof? We'd be asking them to trust unverified Python scripts—re-creating the exact 1977 Appel–Haken trust crisis we just solved! Meanwhile, "Lean Paper B" stripped of the tangle algebra and Karp phase-diagram story looks like plumbing for magic constants. They are two halves of one scientific organism.

### Turn 23/54 — Mentor (Carbon)

*[Stage direction: Slams the cap back onto the red marker, smiles broadly, and writes across the top of the right-hand whiteboard panel: `DECISION: ONE UNIFIED FLAGSHIP PAPER (MATH + LEAN CO-EVOLUTION)`.]*

Do not let *anyone* talk you out of what you just said. Seriously—if you split this into two papers, you amputate both legs. A "pure combinatorics" paper with 281 2-hop rules, 16,832 branch-and-bound witnesses, and 50 merged-ring contractions *without* Lean forces graph-theory referees back into the 1977 Appel–Haken nightmare of trusting unverified scripts; and a "pure formalization" paper stripped of the `seedK3` algebra and Karp bound gets misread by glancing editors as *"didn't `corun1024/4ct` already do 4CT in Lean 4?"* Together, the formalization *is* the mathematical proof's referee, and Lean's typechecker is the reason those clean invariants exist in the first place.

Now, here is the bargain we strike if we aim this unified flagship paper at the very top of mathematics: **while the repository is still private, we eliminate every gap between the headline mathematical claim and the Lean proof term.** There are two code upgrades we need to lock in right now.

*[Stage direction: Walks back to the Y-junction from Turn 06 and traces the dotted red arrow solid, writing `UPGRADE A: Route sphericalMap_four_color deductively through seedK3` on the right panel.]*

Take **Upgrade A** first. Right now, `sphericalMap_four_color` gets `dict74Exec` validity from `FastTangleCerts586.dict74Exec_valid` (74 local subgraph backtracking checks), while `K3SynthDict74` proves on the side that `seedK3` generates `dict74Exec`. Tell me concretely: what exact bridge theorem connects `K3SynthExec.evalK3ProgCanonFast_iff_validColoring` and `K3SynthDict74` directly into `FastTangleBridge`, so that `sphericalMap_four_color` *literally* derives all 586 configurations from `seedK3`—and how many days of Lean work is that?

### Turn 24/54 — Researcher

*[Stage direction: Pulls up the bottom of `K3SynthExec.lean` on the laptop, showing `capsL` (6), `bimods` (39), and `capsR` (29)—$6 + 39 + 29 = 74$—and traces the exact bridge at the whiteboard.]*

I just opened `K3SynthExec.lean` to check the exact plumbing—and honestly, **Upgrade A is at most 1 to 2 days of focused Lean work**, because 90% of it is already written!

Look at what we already proved:
1. `SingleRuleK3` proves `evalK3ProgCanon_iff_validColoring` and `validProgColoring_iff_allTriangles` with zero `sorry` and zero `native_decide`: a frontier assignment appears in `evalK3ProgCanon p` if and only if it extends to a proper 4-colouring of all triangles in `p`.
2. `K3SynthExec` proves `mem_evalK3ProgCanonFast`, linking the fast deduplicated evaluator `synthCapCanonTableExec` / `synthBimodCanonTableExec` directly to `evalK3ProgCanon`, and `K3SynthDict74` proves `checkAll74FromSeedK3 = true` across all `6` left caps, `39` bimodules, and `29` right caps (`6 + 39 + 29 = 74`), verifying `startsFromSeedK3 p` and `synth... == C.canonTable`.

Why wasn't that wired straight into `FastTangleBridge` yet? Only one tiny link was missing: `FastTangleBridge` asks `dict74Exec_valid` for soundness—meaning every entry in `C.canonTable` extends to a proper colouring of the cap or bimodule's *target graph edges* (`C.edges`). To derive `dict74Exec_valid` directly from `checkAll74FromSeedK3`, all we need is a tiny boolean edge-coverage checker `checkProgCoversEdges p C.edges = true` (verifying that every target edge $(u, v)$ in each of the 74 caps/bimodules appears either inside a `seedK3`/`glueK3` triangle of `p` or across a two-triangle `spokeGadget` in `p`)! Prove that 40-line soundness lemma once, delete the standalone `dict74Exec_valid` backtracking `native_decide` axiom, and `sphericalMap_four_color` **literally derives all 74 prime tables and all 586 configurations from `seedK3` inside its own proof term**!

### Turn 25/54 — Mentor (Carbon)

*[Stage direction: Draws a heavy checkmark beside `UPGRADE A (1–2 days: checkProgCoversEdges -> seedK3 inside main cone)`, then writes underneath it: `UPGRADE B: 616 native_decide -> 0 (Pure Kernel Reduction)`. Turns around, leaning against the whiteboard tray with arms crossed.]*

Forty lines for `checkProgCoversEdges` and one-to-two days of work to weld `seedK3` straight into the deductive spine of `sphericalMap_four_color`—that is an absolute no-brainer. Consider Upgrade A locked.

Now let's get real about **Upgrade B: driving all 616 `native_decide` certificates down to zero**, so `#print axioms sphericalMap_four_color` prints `[propext, Classical.choice, Quot.sound]` and *nothing else*. Every formal-methods purist on earth—from the Lean FRO to the Coq/Rocq crowd—would stand up and applaud if a 586-configuration `SimpleGraph` Four-Colour proof verified 100% inside Lean 4's pure kernel without compiler-trusted C evaluation.

*But* take off the rose-tinted glasses and give me a hard-nosed engineering reality check before we promise ourselves `616 -> 0`. `karpPotentialCheck_ok` worked by `decide` because $5^5 = 3{,}125$ small integers is tiny. In `FastTangleCerts586`, your rings go up to $r = 14$—that's up to **74,697 Catalan states** per configuration!—and in `DischargingPure` you have **16,832 branch-and-bound witness trees** across `42,328` link words. If you rip out `Array.get!` and `Std.HashMap` and naive-replace them with plain linked `List` lookups, won't Lean 4's kernel WHNF reducer explode in memory or hit tens of millions of heartbeats on the $r = 13, 14$ shards? How do you actually architect a pure-kernel checker that finishes in minutes instead of OOM-crashing?

### Turn 26/54 — Researcher

*[Stage direction: Lets out a breath and nods seriously, sketching a 3-way branching tree of depth $r - 1 \le 13$ on the whiteboard next to `UPGRADE B`.]*

You're right to call me on that—if we naively swapped `Std.HashMap Nat Unit` for `List Nat` on an $r = 14$ ring with $74{,}697$ Catalan colourings, $O(N^2)$ list scans inside Lean 4's tree-based kernel reducer would OOM-crash at 32 GB before finishing a single shard! Remember too that unlike Rocq's `vm_compute`, Lean 4's pure kernel has no bytecode VM—it reduces raw lambda/constructor terms on the heap.

There *is* a proven data structure that beats that wall—it's essentially Gonthier's `Gtree` trick adapted to Lean 4 inductive types:
1. **Replace `Nat`-bitpacked hash tables with an inductive radix trie (`ColTrie`) of depth $\le 13$**: after $S_4$ canonicalization fixes the first two colours, every $r$-ring state is just a word of length $r - 2 \le 12$ over a 3-letter step alphabet (`inductive TriTrie | empty | full | branch (a b c : TriTrie)`). There is zero `Nat` multiplication, zero bit-shifting, and zero `WellFounded.fix`—tangle contraction, Kempe-mate pairing, and linear elimination schedules become pure structural zipper recursion over constructors of depth 12!
2. **Pre-expand hex strings in `CertD05..15`**: right now `DischargingData586` stores hex strings decoded at evaluation time; emitting generated constructor trees directly into ~20 small `.lean` shards lets `verifyShardPure` run by pure structural recursion.

**Here is my honest timeline fear, though:** Upgrade A (`seedK3` wired into the main cone) is 1–2 days, low risk. Upgrade B—rewriting `FastTangleBridge`'s equivalence proof from bitpacked `Nat` arrays over to `TriTrie` and tuning shard memory across 586 $r \le 14$ certificates—could take **two to three solid weeks** of kernel-reduction profiling. Should we hold the entire paper hostage until `native_decide` hits `0`, or how should we timebox Upgrade B so perfectionism doesn't stall us into January?

### Turn 27/54 — Mentor (Carbon)

*[Stage direction: Points enthusiastically at `inductive TriTrie | empty | full | branch (a b c : TriTrie)` on the whiteboard, underlining `empty` and `full` twice.]*

`TriTrie` with `empty` and `full` short-circuiting constructors—yes! That is *exactly* why Gonthier's `Gtree` flew inside Coq's kernel: when you intersect or union two ternary tries of depth $\le 12$ by structural recursion on constructors, there is zero `Nat` arithmetic, zero `WellFounded.fix`, and whole monochromatic or saturated subtrees collapse in $O(1)$ pointer steps.

And here is how a seasoned PI answers your two-to-three-week question: **investing three weeks while the repo is still private to make `#print axioms sphericalMap_four_color` print `[propext, Classical.choice, Quot.sound]`—and literally nothing else—turns a very strong paper into an unassailable historical monument.** Think about it: `corun1024/4ct` and almost every heavy combinatorial proof in Lean 4 right now leans on `native_decide` or external certificates somewhere, or ports hypermaps. Walking into review with zero `native_decide` silences the entire "you trusted `clang` and the code generator" objection before Referee 2 can even type it.

*However*, we don't sign a blank cheque—we de-risk it with a **48-hour worst-case spike** right after Upgrade A lands! Before touching all 586 shards, test `TriTrie` kernel `decide` on the single ugliest $r = 14$ configuration (`74,697` Catalan states) and test constructor-expanded `verifyShardPure` on the degree-8 discharging shard (`25,395` words). While we're talking about perfectionism traps, though, I saw something dangerous in `HANDOFF_2026-11-18.md`: `docs/navigator/` still marks sub-586 compression (`C = 585, 584, 573, 568`) as "active optimization." Tell me you're willing to **freeze $C = 586, R = 281$ right now** for the flagship proof so you aren't chasing $C = 568$ while rewriting `TriTrie`!

### Turn 28/54 — Researcher

*[Stage direction: Raises right hand in a mock oath, laughing in relief, then writes `FREEZE: C = 586, R = 281 (Locality Phase Transition Knee)` on the whiteboard.]*

Deal—100% frozen! Honestly, I needed somebody to tell me to take my hands off the Benders optimizer. Chasing $C = 573$ or $C = 568$ was pure leaderboard addiction, and `todays_solver_surface_report.tex` already proved *why* stopping at $C = 586, R = 281$ is mathematically principled rather than arbitrary: $C \approx 588$ is the exact geometric knee of the radius-2 locality phase transition! Dropping just four configurations from $586$ to $582$ blows the discharging table up tenfold from $R = 281$ to $R = 2{,}858$ 3-ball rules. $C = 586, R = 281$ is the sweet spot where the unavoidable set beats RSST's $633$ while the rule table stays human-inspectable.

And I love your **48-hour worst-case spike** rule for Upgrade B—that completely eliminates the open-ended bogeyman:
- **Days 1–2:** Ship Upgrade A (`checkProgCoversEdges` + routing `sphericalMap_four_color` deductively through `seedK3`) and fix `verify_unconditional_four_color.sh` + purge the two Python `.dylib` files.
- **Days 3–4 (The 48-hour `TriTrie` spike):** Benchmark pure kernel `by decide` on one maximal $r = 14$ configuration (`74,697` states) over `TriTrie` and on `CertD08` (`25,395` canonical degree-8 words, which is 60% of the entire discharging corpus!) split into 8 constructor-tree sub-shards.
- **Decision gate at Hour 48:** If an $r = 14$ config checks in $< 15$ seconds and a 3,000-word `CertD08` sub-shard checks in $< 30$ seconds under 4 GB RAM, we take two weeks and drive `native_decide` all the way from **616 to 0**! And even in the unlikely event Lean 4's non-VM kernel chokes on $r = 14$ heap size, we'll have an exact empirical benchmark table explaining *why* to any referee.

### Turn 29/54 — Mentor (Carbon)

*[Stage direction: Draws a clean box around the Days 1–4 + 2-week schedule on the right panel of the whiteboard, adding a small `git tag v1.0-audit-616` note in the margin.]*

Now *that* is a disciplined engineering plan—freezing $(C, R) = (586, 281)$ right at the geometric knee of the radius-2 locality phase transition turns "why did you stop at 586?" from an apology into a theorem-backed structural insight! Just promise me one piece of basic lab hygiene before you touch a single line of `FastTangleBridge` on Day 1: cut an immutable local git tag (`v1.0-audit-616`) on the exact commit audited by `SkepticalAudit.lean` so that even mid-refactor, your verified baseline is never in jeopardy.

One quick sanity check before we close Act III and move to the manuscript itself: we talked about the two giant buckets—the `587` `FastTangleCerts586` axioms (`TriTrie`) and the `13` `DischargingPure` shards (dominated by `CertD08`'s `25,395` words). What about the other **16 `native_decide` certificates**—the `10` in Layer 3's `DCheck` (`DCheckRingMeet` and `DCheckR1`), the `4` in `DischargingSoundness` (`cp3125MatchCpVal_ok`, `cpMaxBounds_ok`, `buildUbEqExpected_ok`, `karpAt_ok`), and the `2` in `VerifiedRot586`? Are any of those sixteen hiding a nasty surprise, or do they fall right alongside `TriTrie` so the whole cone genuinely hits **0 `native_decide`**?

### Turn 30/54 — Researcher

*[Stage direction: Jots `git tag v1.0-audit-616` at the top of the legal pad, then ticks off the remaining three rows of Table 2 with a finger.]*

`git tag v1.0-audit-616` goes on `HEAD` before I open a single editor buffer—promise!

And I actually checked every one of those remaining 16 `native_decide` calls during the audit today—not one of them is a computational monster; they're all collateral damage from `Array` and hex-string literals:
- **The 4 in `DischargingSoundness`** (`cp3125MatchCpVal_ok`, `cpMaxBounds_ok`, `buildUbEqExpected_ok`, `karpAt_ok`): those range over at most `3,125` 5-grams and `281` rules—the *exact* same scale as `karpPotentialCheck_ok`! The only reason they needed `native_decide` was that `rules281` is currently decoded at runtime from a hex string (`rules281Hex`) into an `Array`. Emit `rules281` directly as a 281-element `List` constructor literal, and all four compile by pure `decide` in under two seconds.
- **The 2 in `VerifiedRot586`** (`checkRot586_ok` and `activeCfgs586_match`): just a 586-item structural match between the 2-ball rotation templates and the configuration list—swap `Array.all` for `List.all` and `decide` eats it alive.
- **The 10 in `DCheck`** (`DCheckRingMeet` and `DCheckR1`): four of those are short-cycle ring-meet checks on tiny rings $r \in \{3, 4, 5\}$ ($5, 14,$ and $42$ states!) for `SepAll`, and the other six validate the base-4 Catalan `Array` tables up to $r = 14$—which either vanish completely when `FastTangleBridge` moves to `TriTrie` or reduce to structural recursion on `TriTrie`!

So if the 48-hour spike passes on `r = 14` `TriTrie` and `CertD08`, we don't land at `16`—we genuinely land at **`0` `native_decide` across the entire 141-module cone**.

## Act IV — Framing Style, Manuscript Architecture & Consolidating Existing Drafts (Turns 31–40)

### Turn 31/54 — Mentor (Carbon)

*[Stage direction: Walks back to the oak desk, fans out the five subdirectories of `Papers/` across the blotter—`four_colour_programme_2026`, `four_colour_expmath`, `solver_surface_report`, `lean_four_colour_deductive_audit.pdf`, and `KempePaper`—and taps them one by one.]*

`0` `native_decide` across all 141 modules—if that 48-hour spike clears, you are going to have the cleanest computer-verified proof of a major theorem in modern formal mathematics.

Now sit back down and look at this spread on my desk, because it brings us into **Act IV: Framing Style, Narrative Arc, and Consolidating Your Drafts**. Right now in `Papers/`, I count five distinct strata of your thinking from October 6th to November 18th: an early October Kempe reconfiguration draft (`initial_draft_oct2026` and `KempePaper`), two November 1st drafts (`four_colour_programme_2026` and `four_colour_expmath`) still subtitled *"A First-Principles Experimental Mathematics Account"* about LP duals and developing-map holonomy, November 15th's `todays_solver_surface_report.tex` full of internal lab notes about a $(C, R, \log_{10}\mathrm{Ops})$ surface, and today's crystal-clear `lean_four_colour_deductive_audit.tex`.

Before we decide which of those drafts get cannibalized, retired, or spun out, let's nail the **framing thesis** and **editorial voice** of the flagship paper. If you write it like an ITP proceedings paper full of tactic blocks and monad plumbing, Bojan Mohar and Paul Seymour's community will put it down on page 3; if you write it like a loose experimental-math exploration, Jeremy Avigad and Georges Gonthier's community won't see the exact kernel boundary. What do you think of framing the entire paper around **"formalization as a mathematical microscope"**—the thesis that forcing the Four-Colour Theorem directly onto `SimpleGraph` inside a proof kernel didn't merely *verify* an old proof, it *compressed and revealed* the algebraic structure (`seedK3`, $\mathbb{F}_2$ coboundaries, the 5-gram Karp ceiling, and the $C = 586$ locality knee)? And how much actual Lean code belongs on the page?

### Turn 32/54 — Researcher

*[Stage direction: Picks up `lean_four_colour_deductive_audit.pdf` in one hand and `four_colour_programme_2026.pdf` in the other, weighing them visibly.]*

**"Formalization as a mathematical microscope"** hits the bullseye—because it answers *both* communities' deepest skepticism in one breath. To a pure combinatorialist who asks, *"Why should I care about a proof assistant when RSST proved 4CT in 1997?"*, the answer is: *because forcing 4CT onto `SimpleGraph` inside a strict kernel stripped away hypermaps, ten pages of hub-cap inequalities, and 586 black-box backtracking tables, exposing Mac Lane's $\mathbb{F}_2$ coboundary, a 3-constructor $K_3$ tangle algebra, and a 5-gram de Bruijn bound!* And to a formal-methods researcher who asks, *"Didn't someone already port Gonthier to Lean 4?"*, the answer is: *porting freezes 1997 mathematics in amber; co-designing inside Lean discovered a structurally simpler proof.*

On how much Lean code belongs on the page, I have a very strong conviction after writing `lean_four_colour_deductive_audit.tex` today: **zero tactic scripts in the body of the paper.** Tactic blocks (`rcases`, `simp only`, `omega`) are machine assembly—putting twenty lines of tactic script in Section 3 drives graph theorists out of the room while teaching type theorists nothing they couldn't read in the repo.

Instead, every section should be written in classical, self-contained mathematical prose—definitions, geometric diagrams of the 4-strand cuts and degree-5 outer pinches, and complete mathematical arguments—paired at the end of each subsection with **pure type-level specification anchors**: the 4-line `structure SphericalMap`, the 3-constructor `inductive K3Prog`, and the exact statement of `sphericalMap_four_color`, keeping file identifiers in brief parenthetical notes. A combinatorialist reads clean mathematics; a formalist sees the exact kernel types with zero translation fog!

### Turn 33/54 — Mentor (Carbon)

*[Stage direction: Nods emphatically, picks up a fresh black marker, clears a clean rectangle at the top of the left whiteboard panel, and writes `RULE: ZERO TACTIC SCRIPTS IN PROSE — TYPE SIGNATURES AS FORMAL INTERFACES`.]*

Write that rule in stone above your desk. Remember how Tom Hales wrote the Flyspeck paper, and how Buzzard, Commelin, and Massot wrote the Liquid Tensor paper: classical mathematicians read theorems, definitions, and proof ideas; formalists verify the specification boundary (`structure SphericalMap`, `inductive K3Prog`, `sphericalMap_four_color`, `#print axioms`). Nobody on earth wants to read `simp only [Fin.isValue]` in print.

Now let's put the **Working Title** and **Section-by-Section Architecture** up on this board. Both of your current LaTeX titles miss the mark for a flagship submission: `four_colour_programme_2026.tex` still says *"Developing-Map Holonomy... A First-Principles Experimental Mathematics Account"*—which undersells an unconditional deductive proof—while `lean_four_colour_deductive_audit.tex` reads like a compliance audit rather than a landmark work of mathematics.

You want a title that a graph theorist cites for the mathematics *and* a logician cites for the `SimpleGraph` formalization—something sober, classic, and unmistakable, say along the lines of:
*"Single-Triangle Chromatic Tangles, Kirchhoff–Karp Discharging, and a Deductive Proof of the Four-Colour Theorem on Simple Graphs"* (or *"The Four-Colour Theorem via Single-Triangle Chromatic Tangles and Homological Plane Maps"*). Which direction sings to you—and if you map the paper from Section 1 to the final conclusion, what are the exact sections that carry the reader cleanly from `SimpleGraph` all the way to `Colorable 4`?

### Turn 34/54 — Researcher

*[Stage direction: Steps up to the board, eyes lingering on both candidate titles, then writes a fused 16-word title across the clean rectangle.]*

Look what happens if we fuse the best DNA of your two candidates with Tom Hales's Flyspeck cadence:

> ***A Formal Proof of the Four-Colour Theorem on Simple Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging***

Every word in that title earns its keep: **"A Formal Proof"** signals unconditional machine verification on the scale of Flyspeck; **"on Simple Graphs"** immediately separates us from Gonthier's hypermaps and `corun1024/4ct`; and **"via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging"** tells every combinatorialist right in the table of contents that the underlying mathematics is genuinely new!

And if we map the paper out as a tight ~35-page unified narrative, seven sections carry the reader along the exact bottom-up deductive arc without a single forward-reference loop:
1. **Introduction & Architectural Overview** — Why 1977/1997/2005 proofs remained monolithic, how Lean 4 acted as a mathematical microscope, the four new pillars, and exact comparison against RSST, Gonthier, `corun1024/4ct`, and Inoue et al. (2026).
2. **Homological Spherical Maps and Constructive Plane Maps on `SimpleGraph`** — Rotation systems, Mac Lane's $\mathbb{F}_2$ cycle-filling condition ($H_1 = 0$), discrete Jordan parity (`alternating_walks_intersect`), Heawood $\deg \le 4$ Kempe reduction, and facial triangulation completion.
3. **Minimal Counterexamples, Short Separating Cycles, and Spoke-Tree C-Contraction** — Sharp homological Euler bound ($E \le 3V - 6$), internal 6-connectivity (`SepAll`), and formal loop-freeness of fold-safe (`309 CF`) and merged-ring (`50 CM`) quotients on `SimpleGraph`.
4. **The Single-Triangle Chromatic Tangle Algebra (`seedK3`)** — The 3-constructor language (`seedK3`, `glueK3`, `forgetVertex`), Klein 4-group XOR, the two-triangle `spokeGadget`, synthesis of all 74 prime 4-strand tangles, and compositional Kempe closure across all 586 configurations.
5. **Skew-Symmetric 2-Hop Kirchhoff Flow, the 5-Gram Karp Tail Ceiling, and the $C = 586$ Locality Knee** — Why Benders synthesis exhibits a locality phase transition near $C \approx 588$, the $M = 2{,}520$ 281-rule table, zero-axiom elimination of all $d \ge 16$ via the $5^5$ de Bruijn ceiling, and branch-and-bound verification across the `42,328` canonical words for $5 \le d \le 15$.
6. **Local-to-Global 2-Ball Immersion Rigidity** — Proving `oneRing_no_chord`, cross-sector fan injectivity, degree-5 outer-pinch resolution (`walkRightPure`), and final assembly of `sphericalMap_four_color` and `planeMap_four_color`.
7. **Skeptical Verification Audit & Specification Boundaries** — Complete axiom census (`[propext, Classical.choice, Quot.sound]` after Upgrade B), positive/negative kernel probes ($K_4$, 5-regular icosahedron, toroidal $K_5$), independent Python cross-verification, and the exact combinatorial-versus-$\mathbb{R}^2$ topological boundary.

### Turn 35/54 — Mentor (Carbon)

*[Stage direction: Steps back two paces from the whiteboard, reads the 16-word title out loud from end to end, and taps the board twice with the back of the knuckles.]*

*"A Formal Proof of the Four-Colour Theorem on Simple Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging."* Don't touch a syllable of that title. It has Hales's gravitas, it signals `SimpleGraph` right in the headline, and it names both mathematical engines (`Single-Triangle Chromatic Tangles` and `Kirchhoff–Karp Discharging`) without a drop of marketing froth. And your seven-section bottom-up spine mirrors the exact four-layer dependency cone of `UnconditionalFourColor.lean`, so a reader never has to take a forward promise on faith.

Now let's be ruthless editors with a scalpel on the five existing folders sitting in `Papers/` right now, because leaving overlapping half-finished manuscripts lying around is how researchers either dilute their best result or trip over self-overlap in peer review. Walk me down the line on my desk:
1. `four_colour_programme_2026` and `four_colour_expmath` (the twin November 1st *Experimental Mathematics* drafts on primal–dual LP discharging and developing-map holonomy);
2. `lean_four_colour_audit_2026` (`lean_four_colour_deductive_audit.tex`);
3. `solver_surface_report` (`todays_solver_surface_report.tex` on the $(C, R, \log_{10}\mathrm{Ops})$ surface and compiled BDDs); and
4. `KempePaper` plus `initial_draft_oct2026` (*Spin Glasses, Magic Gems, and the Four Colour Theorem*).

Which ones get cannibalized into the new flagship and retired, which ones survive as distinct papers or companion artifacts, and why?

### Turn 36/54 — Researcher

*[Stage direction: Stacks the folders into three neat piles on the desk—Flagship Spine, Harvest-&-Archive, and Standalone Expository—sliding two duplicate printouts together.]*

First, I just checked byte sizes across those folders, and two pairs are literally duplicates of each other: `four_colour_programme_2026.tex` and `four_colour_expmath.tex` are identical `81,566`-byte copies from November 1st, and `initial_draft_oct2026` is just an older snapshot of `KempePaper/paper` from October 6th! Taking a ruthless scalpel to all five gives a super clean three-pile plan:

1. **Pile 1 — The Flagship Spine (`lean_four_colour_deductive_audit_2026`):** Today's 16-page deductive reconstruction (`lean_four_colour_deductive_audit.tex` + `audit_macros.tex`) already follows the exact bottom-up mathematical spine and zero-list prose style; we promote *that* directly into the new ~35-page flagship manuscript (`Papers/four_colour_formal_2026/`), keeping `SkepticalAudit.lean` and `generate_audit_data.py` alongside it as the executable Referee Verification Kit.
2. **Pile 2 — Harvest Two Jewels, Then Archive (`four_colour_programme_2026`, `four_colour_expmath`, `solver_surface_report`):** Publishing a November 1st "experimental LP/holonomy" draft *after* finishing an unconditional deductive proof would totally undercut our own headline! Instead, we harvest just two genuine scientific insights into Section 5 of the flagship—a concise 2-page subsection explaining how primal–dual Benders cutting planes *discovered* the 281 integer rules offline, plus the $(C, R)$ phase-diagram figure from `solver_surface_report` proving the sharp radius-2 locality wall right at $C \approx 588$ (stripping out internal lab nicknames like "North Peak" and "East Valley")—and move all three superseded drafts cleanly into `archive/`.
3. **Pile 3 — Keep Orthogonal as Historical/Pedagogical Outreach (`KempePaper`):** Delete the duplicate `initial_draft_oct2026`, and keep *Spin Glasses, Magic Gems, and the Four Colour Theorem* completely separate! It has zero theorem overlap with the Lean proof—it's about frustrated Kempe-chain landscapes, Heawood/Errera counterexamples, and physical intuition, pairing naturally with the interactive web essays in `docs/kempe/` and `docs/physics/` for an expository venue like the *Monthly* or *Mathematical Intelligencer* *after* the flagship is out.

### Turn 37/54 — Mentor (Carbon)

*[Stage direction: Sweeps `four_colour_programme_2026`, `four_colour_expmath`, `solver_surface_report`, and `initial_draft_oct2026` into a neat archive stack at the corner of the desk, leaving only `lean_four_colour_deductive_audit.pdf` front and center and `KempePaper` off to the side.]*

That three-pile surgery just saved you six months of editorial confusion. Retiring those identical `81,566`-byte November 1st drafts into `archive/` before they ever leak onto the internet is essential—nothing confuses a community faster than seeing a tentative "experimental LP" preprint beside an unconditional formal proof. And keeping *"Spin Glasses and Magic Gems"* (`KempePaper`) completely orthogonal for an expository venue afterward is pure good taste; if Paul Seymour saw "Magic Gems and protein misfolding" inside Section 2 of a Four-Colour proof, he'd close the PDF!

Two sharp editorial questions on the flagship manuscript before we lock Act IV:
1. When you bring the phase diagram from `todays_solver_surface_report.tex` into Section 5—after scrubbing out lab slang like "North Peak," "East Valley," and "board #169"—what do you do with the *third* coordinate, $\log_{10}\mathrm{Ops}$ and the `434`-instruction compiled BDD runtime sheet? Remember our red `DEAD ON ARRIVAL` box on the whiteboard: if you put an empirical runtime plot next to Inoue et al.'s optimal $O(n)$ paper, are you inviting a referee to think you're competing on colouring speed?
2. I noticed two great habits in your drafts: `generate_audit_data.py` auto-emitting `audit_macros.tex` so prose numbers never drift from the `.olean` build, and the footnote in `four_colour_programme_2026.tex` promising a full disclosure of the human–AI research architecture. How should the flagship paper design its core figures and write that AI/verification disclosure so top-tier math editors view it with total respect rather than suspicion?

### Turn 38/54 — Researcher

*[Stage direction: Crosses out `log10(Ops)` on the legal pad with a single decisive stroke.]*

Cut $\log_{10}\mathrm{Ops}$ and the `434`-instruction BDD benchmark out of the flagship completely—you just saved us from walking right back into our own trap! In the flagship paper, we project the phase diagram strictly onto the **2D mathematical proof-complexity plane $(C, R)$**: configuration count $C$ versus mirror-closed rule parts $R$. That 2D curve answers a pure structural question every combinatorialist cares about—*why RSST sat on a flat shelf at $C = 633$, how symmetry closure opens a corridor down to $C = 586, R = 281$, and why a genuine radius-2 locality wall explodes $R$ past $2{,}800$ below $C = 584$*—without ever hinting that we're pitching a runtime colouring competitor to Inoue et al.!

For the visual storyboard, four crisp, clutter-free figures carry the entire 35-page paper (with every number driven automatically by `audit_macros.tex` from the live `.olean` build):
- **Fig. 1:** The $\mathbb{Z}_2$ face-coboundary proof of `alternating_walks_intersect` alongside the 4-layer deductive module DAG;
- **Fig. 2:** Planar 4-pole decomposition (`capsL`, `bimods`, `capsR`) and the `K3Prog` constructors (`seedK3`, `glueK3`, `forgetVertex`, and the two-triangle `spokeGadget`) synthesizing Birkhoff and a merged-ring C-quotient;
- **Fig. 3:** Four-panel quantitative synthesis combining the $(C, R)$ locality wall at $C \approx 588$ with the Karp $6 - 0.4 d$ ceiling, the `42,328`-word degree census, and the `586` D/CF/CM registry split;
- **Fig. 4:** The 2-ball rigidity geometry showing a degree-5 outer pinch resolved by `walkRightPure` alongside loop-free `CM` spoke contraction.

And on the **human–AI disclosure**: zero coyness and zero defensiveness! Following Terence Tao's PFR norm, we state plainly in Section 1.5 (*Methodology and Epistemic Trust*) and the Declarations section that agentic AI systems assisted in Benders cutting-plane exploration and Lean 4 tactic generation—**and that this is precisely why the epistemic standard of the paper is zero-trust kernel verification**: prose and AI-drafted tactics carry zero authority; only unmodified Mathlib4 definitions, the 3 standard Lean axioms, and the adversarial positive/negative probes in `SkepticalAudit.lean` count as evidence.

### Turn 39/54 — Mentor (Carbon)

*[Stage direction: Writes the four-figure storyboard (`Fig 1: Z_2 Jordan & 4-Layer DAG`, `Fig 2: 4-Pole Tangles & K3Prog`, `Fig 3: (C, R) Wall + Karp 6 - 0.4d`, `Fig 4: Degree-5 Pinch & CM Contraction`) on the board, then taps the author line on `four_colour_programme_2026.pdf`.]*

Cutting $\log_{10}\mathrm{Ops}$ down to the pure 2D mathematical $(C, R)$ curve is the single cleanest editorial cut we've made all afternoon—and anchoring your AI disclosure in Terence Tao's PFR standard (*"generation has zero epistemic authority; only unmodified Mathlib4 + the 3-axiom Lean kernel + adversarial `SkepticalAudit.lean` probes carry authority"*) turns what could have been a lightning rod into a badge of scientific integrity. One tiny graphic-design rule on those four figures while you rebuild them: keep the panels pure geometry and clean curves—no cluttered text callout boxes pasted across the plot area, keep legends tiny in an empty corner, and put all exact counts (`227 D / 309 CF / 50 CM`, `42,328` words) in the LaTeX captions via `audit_macros.tex`.

Before we step into Act V on journal selection, let me say one candid mentor-to-colleague thing about *tone*. Look at the affiliation footnote on your draft: *Department of Psychology and Neuroscience & Computing Science Programme*. Walking into pure structural graph theory from outside a traditional math department—especially on the Four-Colour Theorem, where editors get twenty crank submissions a year!—means the first two pages of your paper are an instant shibboleth test. How do we make sure that within ninety seconds of opening page 1, a hardened math editor realizes *"Whoa—this is serious, insider-grade mathematics backed by an airtight Lean 4 kernel"*?

### Turn 40/54 — Researcher

*[Stage direction: Nods slowly, appreciating the bluntness, and circles the abstract of `lean_four_colour_deductive_audit.pdf` with a pencil.]*

Thank you for saying that out loud—because you're 100% right. Any editor at a serious combinatorics journal has PTSD from opening Four-Colour submissions from non-math departments and finding a three-page Kempe fallacy disguised in new notation! Passing that **90-second Page-1 shibboleth test** has to be engineered deliberately into the very first screenful of PDF:

1. **Put the exact Lean 4 theorem signature and axiom census on Page 2:** No crank in history has ever submitted a 141-module, 63,059-line proof compiling from raw source against unmodified upstream Mathlib4 (`300d0e5357`) where `#print axioms` outputs `[propext, Classical.choice, Quot.sound]`—plus adversarial kernel proofs that the 5-regular icosahedron passes and toroidal $K_5$ is rejected! Putting that 6-line formal specification box and one-command Docker/Lake verifier on Page 2 ends any "is there a hidden Kempe bug?" suspicion in ten seconds flat.
2. **Never pretend finite casework disappeared:** Cranks promise "a short human proof with zero casework." On line 4 of our abstract, we state soberly that the proof certifies a 586-configuration D+C unavoidable registry and a 281-rule 2-hop discharging flow—and that the mathematical advance is *algebraic compression* (`seedK3` generating all 74 prime tangles, and a 5-gram Karp ceiling killing $d \ge 16$), not magic elimination of finite certificates.
3. **Speak native insider graph theory from Sentence 1:** Anchor `SphericalMap` immediately in Mac Lane (1937), contrast hypermaps vs. `SimpleGraph` via Gonthier (2008) and `corun1024/4ct` (2026), and cite Inoue et al. (2026) accurately on the algorithmic side—with zero bulleted hype, zero exclamation marks, and zero physics metaphors anywhere in the manuscript.

## Act V — Target Venue Strategy, Referee Kit & Launch Choreography (Turns 41–48)

### Turn 41/54 — Mentor (Carbon)

*[Stage direction: Draws a vertical divider for Act V on the whiteboard and writes four journal names in a ranked column: `Forum of Mathematics, Pi`, `Forum of Mathematics, Sigma`, `Experimental Mathematics`, and `Journal of Automated Reasoning (JAR)`.]*

That three-point Page-1 shibboleth strategy—exact Lean theorem + 3-axiom census on Page 2, upfront honesty about 586 configs and 281 rules, and zero-hype Mac Lane/RSST prose from Sentence 1—will get you past any editor's spam filter in sixty seconds.

Now welcome to **Act V: Target Venue Selection, Referee Strategy, and Launch Choreography**. Look at the four venues on the board. On November 1st, your TeX header said *"Prepared for submission to Experimental Mathematics."* That made total sense three weeks ago when you had LP heuristics and partial certificates. Today, once Upgrades A and B land, you will hold an unconditional, pure-kernel formal proof of the Four-Colour Theorem directly over `SimpleGraph`, driven by two genuinely new mathematical reductions (`seedK3` 4-strand tangles and the 5-gram Karp ceiling).

Walk me through how you weigh these four options right now: why is *Experimental Mathematics* or *JAR* leaving half your achievement on the floor, and when you look at Cambridge's diamond open-access flagships—***Forum of Mathematics, Pi*** (where Tom Hales published Flyspeck in 2017!) versus ***Forum of Mathematics, Sigma***—do you swing for *Pi* first, or go straight to *Sigma*?

### Turn 42/54 — Researcher

*[Stage direction: Studies the four journal names on the board, tapping `Pi` and `Sigma` thoughtfully.]*

Looking at those four side by side makes it obvious why our November 1st target is obsolete: *Experimental Mathematics* is for computational exploration short of a full proof, so sending an unconditional deductive proof there leaves the formal achievement on the floor; conversely, *JAR* is a great home for pure verification engineering, *but* graph theorists don't read *JAR*, so `seedK3` and the 5-gram Karp bound would get buried inside a specialist CS silo.

Cambridge's *Forum of Mathematics* solves both problems at once: diamond open access, zero page cap for a self-contained 35-page unified paper, and an editorial board spanning both discrete mathematics and interactive theorem proving!

Here's where I genuinely want your seasoned instinct between ***Pi*** and ***Sigma***, though. Part of me looks at Hales et al. (2017) in *Pi* and wants to swing for *Pi*—especially if Upgrades A and B land so we walk in with `0` `native_decide` and a single-triangle algebraic reduction of one of the most famous theorems in mathematics. **But** my inner skeptic hears a *Pi* editor saying: *"Flyspeck settled lingering referee doubt over Kepler for the first time; 4CT already had Gonthier (2005), so even a radically cleaner new proof on `SimpleGraph` belongs in `Sigma` rather than `Pi`."* Since Cambridge lets *Pi* transfer directly to *Sigma*, is swinging for *Pi* first a low-cost upside shot (provided `native_decide = 0`), or would an immediate submission straight to a combinatorics/logic editor at *Forum of Mathematics, Sigma* show sharper self-awareness and save us two months?

### Turn 43/54 — Mentor (Carbon)

*[Stage direction: Circles `Forum of Mathematics, Pi` as `#1` with a solid arrow pointing down to `Forum of Mathematics, Sigma` as `#2 (Pre-Authorized Cascade)`, and `Combinatorica / JAR` as `#3`.]*

Your inner skeptic just articulated the exact objection a *Pi* editor will weigh—*"Kepler needed Flyspeck to clear referee doubt; 4CT already had Gonthier in 2005."* And yet here is why a seasoned editor still tells you to **swing for *Pi* first—conditional on landing Upgrades A and B (`seedK3` in the cone and `0` `native_decide`)**:

Unlike sending a long shot to *Annals* and losing five months, *Pi* and *Sigma* share Cambridge's unified *Forum* editorial board! *Pi* runs its generality triage in **two to three weeks**. In the closing paragraph of your *Pi* cover letter, you write with total collegiality: *"We submit to Pi because reducing the Four-Colour Theorem on simple graphs to a single-triangle chromatic algebra inside Lean 4's pure three-axiom kernel resolves Gonthier's twenty-year hypermap isolation and introduces a structural compression of broad mathematical interest; should the Editors judge a new proof of a known theorem better suited to Forum of Mathematics, Sigma, we warmly welcome direct transfer to Sigma's Discrete Mathematics and Logic/Foundations clusters."* That costs you at most two weeks, signals quiet confidence rather than hubris, and if it transfers to *Sigma*—which is already top-tier—the handling editors arrive warmed up! (And if Upgrade B hits any snag and keeps `native_decide`, you go straight to *Sigma* on Day 1.)

Now think about the two referees that handling editor—say a Kevin Buzzard, Henry Cohn, or Daniel Kráľ type—is going to pick: **Referee A** is a classical structural graph theorist who has never installed `elan` in their life; **Referee B** is a Lean 4 kernel hawk who will try to break your definitions in twenty minutes. What do we hand each of those two referees so neither one blocks the paper?

### Turn 44/54 — Researcher

*[Stage direction: Grins at that cover-letter phrasing, jotting `"Pi -> pre-authorized Sigma transfer (if native_decide == 0; else Sigma Day 1)"` on the pad.]*

That *Pi*-to-*Sigma* cover-letter wording is surgical—zero ego, two weeks max triage cost, and a crisp objective gate (`native_decide = 0` earns the *Pi* shot; otherwise straight to *Sigma*).

Now look at how we disarm **both** referees on Day 1 so neither feels excluded or suspicious:

- **For Referee A (the Graph Theorist who has never installed `elan`):**
  First, Sections 2–6 read as complete, classical discrete mathematics with zero tactic code. Second, if Referee A wants to audit the finite tables (`rules281`, the `3,125` 5-grams, the `74` prime tangles from `seedK3`, and the `42,328` link words) on their laptop in ten seconds without touching Lean, we include a **single-file, zero-dependency Python standard-library verifier** (an expanded `verify_standalone.py` derived from `generate_audit_data.py`—no `pip`, no C extensions!) plus a static, offline-viewable atlas of all 74 prime tangles and 586 configurations so they can visually inspect any ring, spoke-tree contraction, or `K3Prog` derivation!
- **For Referee B (the Lean 4 Kernel Hawk):**
  We ship a **Referee Verification Kit** at the repository root: (1) a clean, isolated 141-file Lake package (purged of the 6,000 scratch experiments!) pinned to `lean4:v4.35.0-rc3` and Mathlib4 `300d0e5357`, with a `Dockerfile` and one-command cold-source build script; (2) `SkepticalAudit.lean` executing automatically at the end of the build—checking `Colorable 4` by `rfl`, proving $K_4$ and the 5-regular icosahedron positively, rejecting $K_5$ and toroidal $K_5$ negatively, and parsing the full untruncated `#print axioms` list; and (3) **`lean4checker --fresh`** wired right into CI so the exported `.olean` environment is replayed from scratch by an independent external kernel checker!

### Turn 45/54 — Mentor (Carbon)

*[Stage direction: Underlines `141-file clean Lake package + lean4checker --fresh + verify_standalone.py` on the whiteboard, nodding with deep satisfaction.]*

Pause and appreciate what you just said about isolating those **141 active modules (`63,059` LOC)** into a clean, top-level Lake build instead of making Referee B spelunk through `6,148` scratch files and paths named `backgroundMaterial/.../wheeldis/out/job_ST123/lean/`! Seriously—when a formalist opens a repository and sees a clean `lakefile.toml` with four crystal-clear library roots, `SkepticalAudit.lean`, and `lean4checker --fresh` green in GitHub Actions, 90% of referee friction evaporates on the spot.

Now let's choreograph the **exact privacy-to-public launch sequence** so you don't trip over broken URLs or unminted DOIs on submission day. Right now, `GraphColourDeductiveSolver` is private—which is exactly where it should stay while Upgrades A and B run, while the 6,000 scratch experiments and precompiled Python `.dylib` files get quarantined, and while the 35-page manuscript is finalized.

Walk me step-by-step through Launch Week once every check is green: in what exact order do you flip GitHub public, mint the archival Zenodo DOI (because *Forum of Mathematics* requires permanent archival code citations, not just a mutable GitHub branch!), upload to arXiv (`math.CO` vs. `cs.LO`?), and submit to *Forum of Mathematics, Pi*?

### Turn 46/54 — Researcher

*[Stage direction: Writes a numbered 5-step Launch Week timeline down the bottom of the Act V column on the whiteboard.]*

Getting that sequence right avoids the classic chicken-and-egg trap where the paper cites a broken DOI or arXiv freezes before CI runs on a cold runner! Here is the exact 5-step Launch Week sequence:

1. **T-minus 48 Hours (Still Private — Reserve DOI & Dry-Run Clean Repo):** Keep the 6,000 experimental scratch files in a separate private lab-notebook archive so the public repo contains *only* the clean 141-module Lake package, the Referee Verification Kit, the flagship `.tex` source, and `docs/`. Use Zenodo's **"Reserve DOI"** button on a draft upload to lock in `10.5281/zenodo.XXXXXXX` *before* going public, and bake that exact DOI into Section 1.5 and `references.bib`!
2. **Launch Morning, 09:00 (Flip Public + Cold Cloud CI + Publish Zenodo):** Flip `kylemath/GraphColourDeductiveSolver` to public, watch GitHub Actions run a completely cold build + `SkepticalAudit.lean` + `lean4checker --fresh` + `verify_standalone.py` to green on Ubuntu/macOS runners, cut tag `v1.0.0`, and click Publish on the reserved Zenodo archive so the DOI resolves live.
3. **Launch Morning, 11:00 (Submit to arXiv before 14:00 ET cutoff):** Primary category **`math.CO` (Combinatorics)**, cross-listed to **`cs.LO` (Logic in Computer Science)**. Making `math.CO` primary puts it at the top of every graph theorist's morning feed right where Inoue et al. appeared, while `cs.LO` reaches every Lean, Rocq, and Isabelle researcher simultaneously.
4. **Announcement Night, 20:30 ET (Submit to *Forum of Mathematics, Pi*):** As soon as the permanent `arXiv:2612.XXXXX` identifier goes live, submit to *Pi* with the live arXiv link, live Zenodo DOI, green `lean4checker` CI link, and our pre-authorized *Sigma* cascade cover letter.
5. **Day +1 Morning (Lean Zulip Technical Post):** Post a sober, technical summary on the Lean Zulip (`#new members` / `#mathlib4` showcase)—no breathless press-release adjectives, just the exact `SimpleGraph` theorem statement, `[propext, Classical.choice, Quot.sound]`, the `seedK3` + Karp ideas, and an invitation to Mathlib maintainers on upstreaming Layer 1!

### Turn 47/54 — Mentor (Carbon)

*[Stage direction: Taps Step 1 ("Zenodo Reserve DOI") and Step 5 ("Lean Zulip Technical Post") on the whiteboard with an approving grin.]*

Using Zenodo's "Reserve DOI" 48 hours early so the exact permanent DOI is compiled into the arXiv PDF on v1—that is veteran launch craft. And putting `math.CO` primary with `cs.LO` cross-listed is essential: you want structural graph theorists seeing this in their morning `math.CO` digest right alongside Robertson–Seymour and Inoue et al., not discovering it six months later by rumour from computer science.

One sharp operational check on Step 2 and Step 5 before we close Act V and map out the ancillary releases in Act VI. Right now your `lean-toolchain` sits on a release candidate—`leanprover/lean4:v4.35.0-rc3`—and your top-level theorems quantify over `{n : ℕ} (M : SimpleGraph.SphericalMap n)` (`SimpleGraph (Fin n)` rather than arbitrary `[Fintype V] [DecidableEq V]`). The morning you post on Lean Zulip, thirty razor-sharp Mathlib4 maintainers are going to clone `v1.0.0` before coffee, and I guarantee the very first two replies will be: *"Nice! Can you bump `-rc3` to stable `v4.35.0`?"* and *"Can `sphericalMap_four_color` lift from `Fin n` to arbitrary finite vertex types `V` via `Fintype.equivFin`?"* Can we anticipate both of those before Launch Morning so Day +1 on Zulip is pure wind in your sails?

### Turn 48/54 — Researcher

*[Stage direction: Snaps fingers and writes `v4.35.0 stable` and `[Fintype V] wrapper` right beside `UPGRADE A` on the board.]*

Oh, I can literally hear Yaël Dillies or Bhavik Mehta typing that `[Fintype V]` comment on Zulip five minutes after we post! Both of those are effortless wins to bake in before `v1.0.0`:
- **Stable toolchain bump:** Moving off `v4.35.0-rc3` onto the tagged stable `leanprover/lean4:v4.35.0` release (and its matching Mathlib4 release commit) guarantees nobody hits an ephemeral release-candidate toolchain warning two years from now.
- **Universe-polymorphic `[Fintype V]` wrapper:** Right underneath `sphericalMap_four_color` on `Fin n`, a 15-line corollary transporting rotation systems and `SimpleGraph.Colorable 4` across `Fintype.equivFin V` via `SimpleGraph.Iso` gives Mathlib users the idiomatic `{V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)` signature right out of the box—so Day +1 on Zulip starts from *"Look how idiomatic the API already is"* instead of fixing nitpicks in live comments!

## Act VI — Master Sharing Plan for All Ancillary Repository Material (Turns 49–54)

### Turn 49/54 — Mentor (Carbon)

*[Stage direction: Moves to the final open column on the far right of the whiteboard, titles it `ACT VI: ECOSYSTEM & ASSET RELEASE PLAN`, and taps `SimpleGraph/PlaneMap` in `HANDOFF_2026-11-18.md`.]*

Adding that 15-line `[Fintype V]` isomorphism wrapper on `v4.35.0` stable before Launch Morning is going to make Mathlib maintainers smile from ear to ear. Which brings us straight into **Act VI: what we do with all the other jewels sitting inside this repository** so nothing gets lost and nothing tangles up the flagship submission.

Start with **Layer 1 (`SimpleGraph/PlaneMap`—37 active modules in the 4CT cone, 72 modules total in `SimpleGraph/`, zero `native_decide`)** and the **Referee Verification Kit (`SkepticalAudit.lean` + `generate_audit_data.py`)**. In `HANDOFF_2026-11-18.md`, you sketched three upstream Mathlib4 tiers: Tier 1 (`RotationSystem`, `PlaneMap`, `JordanTwoSides`), Tier 2 (`SphericalMap` and the standalone `five_color_theorem`!), and Tier 3 (`SphericalCompletion` and `SphericalFourContact`). Now let me give you one veteran Mathlib warning: if you open a 12-module, 3,500-line PR against Mathlib4 *before* submitting your flagship paper, reviewers will rightly ask for API renamings (`Dart` conventions, bundled vs. unbundled `RotationSystem`, universe polymorphism) and break your Layer 2–4 imports every week!

Tell me how you're going to decouple and sequence those Mathlib4 PRs—breaking those three tiers into bite-sized 250-line PRs *after* `v1.0.0` and the *Pi* submission are frozen—and how `lean_four_colour_audit_2026` (`SkepticalAudit.lean` + `generate_audit_data.py`) gets packaged as a self-contained **Referee Verification Kit** pinned against the frozen snapshot.

### Turn 50/54 — Researcher

*[Stage direction: Draws two parallel horizontal tracks under `ACT VI`—Track 1 labeled `v1.0.0 Frozen Proof Artifact` and Track 2 labeled `mathlib4 Upstream Fork (200–300 LOC PRs)`—with a firewall line between them.]*

That warning just saved us from weeks of self-inflicted build breakage! Trying to adapt 48,000 lines of Layer 2–4 proofs to live Mathlib4 PR review comments *before* submitting the paper would be madness. Putting a hard **freeze-and-fork firewall** between the two tracks makes everything effortless:

- **Track 1 — Frozen Proof Repo & `referee_kit/`:** `v1.0.0` (and its Zenodo archive) stays permanently pinned to `lean4:v4.35.0` and a single immutable Mathlib4 SHA. Right at the repo root, we place `referee_kit/` containing `Dockerfile`, `SkepticalAudit.lean`, `verify_standalone.py` (expanded from `generate_audit_data.py` to cross-check `rules281`, the `3,125` Karp 5-grams, `seedK3` $\to$ 74 prime tangles, and all `42,328` link words in pure Python stdlib), `lean4checker --fresh`, and a one-page `README.md` with two copy-paste commands—one for Referee A (10 seconds in Python) and one for Referee B (full cold kernel replay).
- **Track 2 — Post-Submission Mathlib4 Upstreaming Campaign (Starting Day +2):** On a clean `mathlib4` fork—so API bikeshedding never touches `v1.0.0`—we slice Layer 1 into ~18–20 focused **200-to-350-line PRs** guided by the Zulip maintainers:
  1. *Wave 1:* `SimpleGraph.RotationSystem`, facial orbits, and constructive `PlaneMap` (`grow`, `split`, `JordanEven`);
  2. *Wave 2:* Homological `SphericalMap`, `alternating_walks_intersect`, `FourColorExtension`, and the **standalone Five-Colour Theorem (`SphericalFiveColor`)**—which lands a major theorem straight into Mathlib4 in under 4,000 lines with zero reflection!
  3. *Wave 3:* `SphericalCompletion`, `SphericalFourContact`, and the Platonic map witnesses (`tetrahedron`, `icosahedron`).

### Turn 51/54 — Mentor (Carbon)

*[Stage direction: Draws a bold checkmark beside `Track 1: Frozen v1.0.0 + referee_kit/` and `Track 2: 250-LOC Mathlib4 PRs (Wave 2 = 5-Colour Theorem!)`, then opens the laptop browser tab to `docs/navigator/tangles.html` and glances at `catalogue.json`.]*

Landing the standalone **Five-Colour Theorem** into Mathlib4 in Wave 2 via 250-line PRs—while `v1.0.0` sits behind a concrete firewall—is going to win you instant allies across the entire Mathlib community.

Now let's finish the Act VI map with the last two assets: your **interactive web suite in `docs/`** and **`KempePaper`**. You built something genuinely rare in `docs/`: not just the **Proof Navigator** (`docs/navigator/index.html` and `tangles.html` at Revision 147, letting anyone click straight through the reduction funnel from 586 configs to 74 prime tangles to `seedK3`), but fifteen interactive visualizers (`docs/kempe/`, `docs/66666/`, `docs/cages/`, `docs/trap/`, `docs/physics/`, `docs/game/`). Two practical catches I noticed, though: first, `catalogue.json` at the repo root is still stale—it says `"id": "GraphColouring"`, `"title": "GraphColouring"`, with empty `"categories": []` and `"tags": []`, and you must *not* enable GitHub Pages while the repo is private; second, `docs/navigator/forecast.json` still says `probability: 0.99` and shows your messy exploratory tree (`killed: 57, exploring: 32`, sub-586 nodes).

How should we polish `docs/` and `catalogue.json` for the moment the repo flips public on Launch Morning—and how should you time and position `KempePaper` (*Spin Glasses, Magic Gems, and the Four Colour Theorem*) alongside those interactive Kempe essays so it shines on its own terms without muddying the deductive flagship?

### Turn 52/54 — Researcher

*[Stage direction: Pulls up `catalogue.json` and `docs/navigator/index.html` side by side on the laptop, wincing slightly at `"probability": 0.99` before smiling.]*

Good grief, imagine a *Pi* referee clicking our URL and seeing `"probability": 0.99` and `exploring: 32` on a finished theorem! Here is how we make `docs/`, `catalogue.json`, and `KempePaper` click into place without stepping on each other's toes:

1. **Refocus `docs/` around an authoritative Interactive Proof Blueprint:**
   Before Launch Morning, we make the default landing view of `docs/navigator/` a crystal-clean **Interactive Proof Blueprint & Configuration Atlas**—100% verified status, linking every node directly to the 141 Lean modules across Layers 1–4, with interactive visualizers for every single one of the `74` prime tangles (stepping through `seedK3` $\to$ `glueK3` $\to$ `forgetVertex` live in the browser!) and all `586` D/CF/CM configurations. That immediately doubles as the visual atlas for Referee A! All the fun exploratory artifacts—the killed Benders branches, `origami_k3_hinge_fold.gif`, `magnetic_k3_tile.scad`, and the fifteen playable essays (`docs/kempe/`, `docs/cages/`, `docs/66666/`, `docs/game/`)—get tucked cleanly under a clearly labeled *"Interactive Exploration & Discovery History"* tab so nobody confuses playful pedagogy with the formal proof.
2. **Keep GitHub Pages strictly OFF while private; update `catalogue.json` at the `v1.0.0` public flip:**
   While the repo stays private, GitHub Pages stays disabled. On Launch Morning when we flip `kylemath/GraphColourDeductiveSolver` public, we update `catalogue.json` (`"id": "GraphColourDeductiveSolver"`, proper title and one-liner, populated `"categories"` and `"tags"` `["lean4", "formal-verification", "graph-theory", "four-colour-theorem", "combinatorics"]`, `"demoUrl": "https://kylemath.github.io/GraphColourDeductiveSolver/"`), capture a crisp `screenshot.png` of the Proof Blueprint for `README.md`, set hierarchical GitHub topics (`project-science`, `lean4`, `graph-theory`), and turn on GitHub Pages!
3. **Hold `KempePaper` back 6 weeks in its own standalone repo:**
   Instead of leaving `KempePaper` inside the formal proof repo, we move *Spin Glasses, Magic Gems, and the Four Colour Theorem* into its own dedicated repository, let the formal flagship establish our mathematical credibility on `math.CO` and Zulip first, and then—six weeks later—polish and submit `KempePaper` (paired with the interactive `docs/kempe/` and `docs/physics/` toys) to *The Mathematical Intelligencer* or the *Monthly*, citing our flagship paper for the formal resolution!

### Turn 53/54 — Mentor (Carbon)

*[Stage direction: Caps the last marker, tosses it onto the tray with a satisfying clatter, and steps back to the center of the room. Outside the tall north window, campus streetlights have flickered on through the November dark, catching the first dry flakes of Edmonton snow. Every square inch of the long whiteboard—from the red `DEAD ON ARRIVAL` box on the far left to `Track 2: Mathlib4 Wave 2 (5-Colour Theorem)` and `KempePaper (+6 Weeks, Intelligencer)` on the far right—glows under the desk lamps. Pulls out a phone, snaps a high-resolution panorama of the entire whiteboard, and picks up the lukewarm mug of coffee.]*

Stand back here for a second and look at that board from left to right. Two hours ago you walked in with six thousand Lean files, five competing LaTeX drafts, `616` `native_decide` axioms, a broken cold-checkout shell wrapper, a stale `catalogue.json`, and an open question about whether to split the combinatorics from the formalization. Right now, every single piece of this project has an exact job, an exact home, and zero strategic contradictions:

One unified, 35-page flagship paper—***A Formal Proof of the Four-Colour Theorem on Simple Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging***—anchored in "formalization as a mathematical microscope," zero tactic scripts in the prose, four razor-clean figures driven by `audit_macros.tex`, and a private engineering gate that tags `v1.0-audit-616`, welds `seedK3` straight into `sphericalMap_four_color`, drives `native_decide` down to `0` via `TriTrie` after a 48-hour spike, bumps to stable `v4.35.0` with a `[Fintype V]` wrapper, and ships a bulletproof `referee_kit/` (`SkepticalAudit.lean` + `lean4checker --fresh` + `verify_standalone.py`) on Launch Morning right into `math.CO`/`cs.LO` and *Forum of Mathematics, Pi* with a pre-authorized *Sigma* cascade. Meanwhile, Layer 1 flows cleanly into Mathlib4 in 250-line PRs starting Day +2, `docs/` opens as an authoritative Interactive Proof Blueprint once public, and `KempePaper` gets its own victory lap six weeks later.

*[Stage direction: Raises the coffee mug toward `mentee` with a warm, proud smile.]*

I've just sent that whiteboard photo to both of us, and I'll type up our full meeting notes and master checklist tonight while it's fresh. Before you pack up your laptop and brave the snow—tell me the exact sequence of commands you're running first thing tonight so I know you aren't secretly opening the sub-586 Benders optimizer when you get home!

### Turn 54/54 — Researcher

*[Stage direction: Clinks mugs with the Mentor, snaps a backup photo of the whiteboard, slips `lean_four_colour_deductive_audit.pdf` and the laptop into the backpack, and zips up a winter coat by the office door.]*

Hands off the Benders optimizer—you have my word! Not a single run below $C = 586$ until the *Forum of Mathematics* acceptance email is framed on the wall.

Here is my exact Tonight Sequence the minute I sit down at home:
1. Run `git tag -a v1.0-audit-616 -m "Audited 141-module, 616-native_decide unconditional baseline"` so today's verified milestone is frozen in stone forever.
2. Clean the workspace deck while the repo stays strictly private and GitHub Pages stays off: delete those two precompiled Python `.dylib` binaries, fix `verify_unconditional_four_color.sh` so a cold build compiles Layers 2–4 cleanly and parses every single `#print axioms` line without `head -n 14`, archive the superseded November 1st LP drafts (`four_colour_programme_2026`, `four_colour_expmath`, `solver_surface_report`, and the duplicate `initial_draft_oct2026`), and spin `KempePaper` aside for January.
3. Open `K3SynthExec.lean` and write the 40-line `checkProgCoversEdges` soundness bridge (**Upgrade A**), routing `sphericalMap_four_color` deductively through `SingleRuleK3.K3Prog.seedK3`—and tomorrow morning, start the 48-hour `TriTrie` + `CertD08` pure-kernel `decide` spike (**Upgrade B**).

Walking in here two hours ago, I was worried we'd have to chop the math and the Lean proof into disjoint pieces just to fit somebody else's disciplinary box. Walking out, we have one honest, unified paper where the mathematics and the machine kernel tell the exact same story from a single triangle up. Thanks for keeping me honest—see you in forty-eight hours with the `TriTrie` numbers!

*[Stage direction: Steps out into the hallway, pulls on a toque, and heads toward the stairwell as the office door clicks shut.]*

---

## Appendix: The Office Whiteboard Panorama — Agreed Charter & Master Execution Plan

### 1. Dead-on-Arrival Pitches (Explicitly Ruled Out)
- **Do NOT pitch *"First Lean 4 Formalization of the Four-Colour Theorem"*:** `corun1024/4ct` (2026) already ported Gonthier's 2005 Coq proof of the 1997 RSST hypermap architecture into Lean 4.
- **Do NOT pitch *"Faster Planar Colouring Algorithm"* or pursue patents:** Inoue, Kawarabayashi, Miyashita, Mohar, Thomassen, and Thorup (`arXiv:2603.24880` and `arXiv:2610.39753`, 2026) achieved optimal $O(n)$ linear-time planar 4-colouring via $\Omega(n)$ parallel reductions and sub-logarithmic Kempe data structures, whereas extracting our proof yields an $O(n^2)$ RSST-class reducer; meanwhile DSATUR dominates general/heuristic constant-factor speed. Strip $\log_{10}\mathrm{Ops}$ and runtime BDD benchmarks from the flagship paper.
- **Do NOT split into "Math Paper A" + "Lean Paper B":** Salami-slicing re-creates the 1977 Appel–Haken unverified-script trust problem for combinatorics referees, makes the formalization look like magic-constant plumbing to type-theory referees, and hides the true scientific story that Lean 4's kernel *forced* the mathematical compression.

### 2. The Four Genuine Scientific Pillars
1. **Single-Triangle Chromatic Tangle Algebra (`seedK3` $\to$ 74 Prime Tangles $\to$ 586 Configurations):** Replaces monolithic subgraph backtracking with a 3-constructor language (`seedK3`, `glueK3`, `forgetVertex`, plus the two-triangle `spokeGadget`) generating all 74 prime 4-strand annular chromatic tables (`6` left caps + `39` bimodules + `29` right caps = `15,567` canonical entries).
2. **Homological `SphericalMap` directly over `Mathlib.Combinatorics.SimpleGraph`:** Replaces Gonthier's permutation hypermaps (`e ∘ n ∘ f = id`) and continuous $\mathbb{R}^2$ curve topology with Mac Lane's $\mathbb{F}_2$ cycle-filling condition ($H_1(\Sigma; \mathbb{F}_2) = 0$) in zero-reflection Layers 1–2 (`15,940` LOC across 47 modules).
3. **Zero-Axiom 5-Gram Karp Tail Elimination (`karpPotentialCheck_ok`):** Bounds incoming sector transfer across all $5^5 = 3{,}125$ clamped 5-grams by $1{,}512 / 2{,}520 = 0.6$ Euler units (`by decide`, `0` reflection axioms), unconditionally eliminating all hubs of degree $d \ge 16$ via $6 - 0.4 d < 0$ and collapsing $9 \le d \le 15$ to `9,156` surviving canonical words (and a single word $5^{15}$ at $d = 15$).
4. **Sub-633 Unavoidable Registry at the Locality Knee ($C = 586, R = 281$) with Formal C-Contractions & 2-Ball Rigidity:** Certifies `227` D-reducible, `309` fold-safe C-reducible (`CF`), and `50` merged-ring C-reducible (`CM`) configurations on `SimpleGraph` (`CGlueMerge.lean`), paired with local-to-global 2-ball immersion rigidity and degree-5 outer-pinch resolution (`walkRightPure` in `EmbWitnessToRotOcc.lean`).

### 3. Pre-Submission Engineering Checklist (While Repo Remains Strictly Private)
- [ ] **Step 0 — Freeze Baseline:** Tag current verified state as `git tag -a v1.0-audit-616`; freeze registry optimization at $(C, R) = (586, 281)$ (no sub-586 Benders runs).
- [ ] **Step 1 — Hygiene & Cold-Build Packaging:** Remove precompiled Python `.dylib` scratch binaries (`libk3_tl_fast.dylib`, `libtl_closure_fast.dylib`); isolate the **141 active proof modules (`63,059` LOC)** into a clean top-level Lake build away from the ~6,000 experimental scratch files; fix `verify_unconditional_four_color.sh` to run a full cold build and untruncated `#print axioms` audit.
- [ ] **Step 2 — Upgrade A (1–2 Days):** Prove the ~40-line `checkProgCoversEdges` target-edge coverage bridge in `K3SynthExec.lean` / `FastTangleBridge.lean` so `sphericalMap_four_color` deductively derives `dict74Exec` validity directly from `SingleRuleK3.K3Prog.seedK3` inside its own proof term.
- [ ] **Step 3 — Upgrade B (48-Hour Spike $\to$ 2-Week Refactor):** Benchmark structural ternary tries (`inductive TriTrie | empty | full | branch (a b c : TriTrie)`) on maximal $r = 14$ (`74,697` Catalan states) and constructor-expanded sub-shards of `CertD08` (`25,395` words), plus `List` literals for the 16 small `DischargingSoundness`/`VerifiedRot586`/`DCheck` checks, driving `native_decide` from **`616` $\to$ `0`** (`[propext, Classical.choice, Quot.sound]` only).
- [ ] **Step 4 — Toolchain & API Polish:** Bump `v4.35.0-rc3` to stable `leanprover/lean4:v4.35.0` and add a 15-line universe-polymorphic `{V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)` wrapper via `Fintype.equivFin`.

### 4. Flagship Manuscript Blueprint & Consolidation of `Papers/`
- **Working Title:** *A Formal Proof of the Four-Colour Theorem on Simple Graphs via Single-Triangle Chromatic Tangles and Kirchhoff–Karp Discharging*
- **Framing Thesis & Style:** *"Formalization as a mathematical microscope."* Classical mathematical prose from Sentence 1 (zero tactic blocks in body prose; crisp type-level specification boxes at section boundaries; Page-2 formal theorem & 3-axiom census shibboleth; Terence Tao PFR-style epistemic disclosure).
- **Seven-Section Spine (~35 Pages, 4 Clean Macro-Driven Figures):**
  1. Introduction & Architectural Comparison (RSST 1997, Gonthier 2008, `corun1024/4ct` 2026, Inoue et al. 2026)
  2. Homological `SphericalMap` & Constructive `PlaneMap` on `SimpleGraph` ($\mathbb{F}_2$ Jordan parity, $\deg \le 4$ Kempe, triangulation)
  3. Minimal Counterexamples, Internal 6-Connectivity (`SepAll`), and Loop-Free `CF`/`CM` Spoke-Tree Contractions
  4. The Single-Triangle Chromatic Tangle Algebra (`seedK3` $\to$ 74 Prime Tangles $\to$ 586 Configurations)
  5. Skew-Symmetric 2-Hop Kirchhoff Flow ($R = 281$), the 2D $(C, R)$ Locality Wall, and the 5-Gram Karp Tail Ceiling
  6. Local-to-Global 2-Ball Immersion Rigidity (`walkRightPure` degree-5 outer pinches $\to$ `HasRotOcc`)
  7. Skeptical Verification Audit (`SkepticalAudit.lean` positive/negative probes, `lean4checker --fresh`, topological boundary)
- **Disposition of Existing `Papers/` Directories:**
  - `lean_four_colour_audit_2026/` $\to$ **Expand directly into the flagship manuscript** + `referee_kit/`.
  - `four_colour_programme_2026/`, `four_colour_expmath/`, `solver_surface_report/`, `initial_draft_oct2026/` $\to$ Harvest 2-page Benders rule-discovery note and 2D $(C, R)$ phase diagram into Section 5, then **move superseded drafts to `archive/`**.
  - `KempePaper/` (*Spin Glasses, Magic Gems, and the Four Colour Theorem*) $\to$ **Spin out into a standalone repository** for submission +6 weeks post-launch to *The Mathematical Intelligencer* or *American Mathematical Monthly*.

### 5. Target Venue Cascade & Launch Choreography
- **Target Venue Cascade:**
  1. ***Forum of Mathematics, Pi*** (Cambridge University Press — diamond OA, no page cap; unlocked once `native_decide = 0` and `seedK3` is in the main cone), with collegial **pre-authorized direct transfer** in the cover letter to:
  2. ***Forum of Mathematics, Sigma*** (Discrete Mathematics + Logic/Foundations clusters; Day-1 target if any `native_decide` remains).
  3. ***Combinatorica* / *Journal of Automated Reasoning (JAR)*** (backup tier).
- **Dual-Referee Kit (`referee_kit/`):**
  - *For Referee A (Graph Theorist, zero Lean setup):* Zero-dependency Python stdlib `verify_standalone.py` + browsable visual atlas of all 74 prime tangles and 586 configurations.
  - *For Referee B (Lean Kernel Hawk):* Clean 141-module Lake build + `Dockerfile` + `SkepticalAudit.lean` + `lean4checker --fresh` CI.
- **Launch Sequence:** Reserve Zenodo DOI at T-48h $\to$ Flip GitHub repo public + verify green cloud CI + publish `v1.0.0` Zenodo archive + enable GitHub Pages & updated `catalogue.json` at 09:00 $\to$ Submit arXiv (`math.CO` primary, `cs.LO` cross-list) at 11:00 $\to$ Submit to *Forum of Mathematics, Pi* on arXiv announcement night $\to$ Post sober technical summary on Lean Zulip Day +1.

### 6. Sharing Roadmap for Remaining Repository Assets
- **Layer 1 Mathlib4 Upstreaming (Starting Day +2 on a Separate `mathlib4` Fork):** ~18–20 bite-sized (200–350 LOC) PRs insulated from frozen `v1.0.0`: *Wave 1* (`RotationSystem`, `PlaneMap`, `JordanEven`), *Wave 2* (`SphericalMap` + **standalone Five-Colour Theorem**), *Wave 3* (`SphericalCompletion`, `SphericalFourContact`, Platonic witnesses).
- **Interactive Web Suite (`docs/`):** Keep GitHub Pages disabled while private; re-center default landing view on a 100%-verified **Interactive Proof Blueprint & 74-Tangle / 586-Config Atlas**, tucking exploratory history and playable essays (`docs/kempe/`, `docs/cages/`, `docs/66666/`, `docs/physics/`) under a dedicated *"Interactive Exploration & Discovery History"* tab upon public release.
