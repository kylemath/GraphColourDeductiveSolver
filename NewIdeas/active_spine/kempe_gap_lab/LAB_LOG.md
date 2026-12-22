# Lab log: a readable proof of the four-colour theorem

Newest entry last. Each entry gives the question, what was done, what came out and where the files are. Add entries; do not rewrite old ones. If an entry turns out to be wrong, add a correction that points back to it.

**Goal.** The theorem is already proved by computer in this repo. We want a proof a person can follow without a large case check.

## Where things stand (21 December 2026)

| Idea | Status | Entry |
|---|---|---|
| Fixed gap: swaps alone always free a degree-5 vertex | **False** (87-vertex graph) | 1 |
| Moving gap: swaps plus slides always win | Open; survived a directed attack | 2, 9 |
| Doubling: at least 2^(r-3) boundary colourings complete | True for r <= 8 given the four-colour theorem (computer check); **cannot drive the induction by itself** | 3, 4, 5 |
| Quarter law: at least 1/4 of colourings around a degree-5 gap are good | **Lead idea.** Open; implies the four-colour theorem. Exact check up to width 6 | 6, 7, 8, 11 |
| Geometry (Kronheimer-Mrowka) | Open; needs specialists | 10 |

**Words used.** *Gap*: the one uncoloured vertex. *Good colouring*: one whose colours around the gap leave a colour free. *Region*: a disk cut into triangles, with r vertices on its boundary. *Width*: the longest boundary allowed while a region is built one vertex at a time.

## Entry 1. Fixed gap: refuted

- **Question.** Can Kempe swaps always free a degree-5 vertex in an internally 6-connected triangulation?
- **Did.** Took the 87-vertex graph from Righi's preprint (github.com/righi/kempe-degree-five) and rechecked it with our own code. Also ran it through this repo's archived `ueno_core.py`.
- **Result.** No. Swaps reach exactly 20 colourings, all blocked. Plan A0 is therefore false in its "every degree-5 vertex" form.
- **Files.** [check.py](code/check.py), [a0.py](code/a0.py), graphs [g67](data/g67.rot), [g81](data/g81.rot), [g87](data/g87.rot) (line 1: colours; then the neighbours of each vertex in order).

## Entry 2. Moving gap: first test

- **Question.** Does letting the gap slide to a neighbour break these traps?
- **Result.** Yes, for all 540 first slides on six trapped graphs (67, 81, 87, 99, 137 and 142 vertices).
- **Caution.** All six graphs come from one project. About 12,600 small triangulations also passed, but none had a trap, so they say little.
- **Files.** [hole.py](code/hole.py), [hole2.py](code/hole2.py), [n99.py](code/n99.py), [trap2.cpp](code/trap2.cpp).

## Entry 3. Doubling conjecture: found and tested

- **Question.** Is there a stronger statement that induction could carry?
- **Result.** Candidate: at least 2^(r-3) boundary colourings, up to renaming colours, can be completed. It holds for every region of width at most 8, and for about 30.8 million random regions with boundary up to 12 (repeats not removed).
- **Files.** [01_worst_case_sets.cpp](code/01_worst_case_sets.cpp) ([output](data/01_worst_case_sets.txt)), [02_random_wide_regions.cpp](code/02_random_wide_regions.cpp) ([output](data/02_random_wide_regions.txt)), [03_brute_force_check.py](code/03_brute_force_check.py) ([output](data/03_brute_force_check.txt)).

## Entry 4. Is doubling stronger than the theorem?

- **Did.** Looked for the smallest boundary set allowed by (a) the four-colour theorem, (b) Kempe chains, (c) both.
- **Result.** Neither is enough alone. Together they force 2^(r-3) for r = 4 to 8, whatever the width. Up to r = 8, doubling is a *consequence* of the theorem.
- **Induction step.** For r = 4 to 7: if the set obeys Kempe chains, and each of the r versions made by joining two boundary vertices at distance 2 has at least 2^(r-4) colourings, then the set has at least 2^(r-3).
- **Bug found and fixed.** The first run of `step.py` reused helper variables and gave contradictory answers. It was discarded. The linked output is from the fixed version.
- **Dead end.** The averaged version of the step is false for abstract sets from r = 5.
- **Files.** [hit.py](code/hit.py) ([output](data/hit.txt)), [kempe_min.py](code/kempe_min.py) ([output](data/kempe_min.txt)), [both.py](code/both.py) ([output](data/both.txt)), [step.py](code/step.py) ([output](data/step.txt)), [avg.py](code/avg.py) ([output](data/avg.txt)).

## Entry 5. Can doubling close Kempe's gap? No

- **Why.** At a degree-5 vertex, doubling guarantees 4 boundary colourings. Kempe's stuck case has 5, so doubling does not exclude it.
- **Also.** Tracking *which* colourings are possible gives new independent obstructions at every length: 1, 3, 6, 29 for r = 5 to 8 (figure 2, left). No finite list in sight.
- **Files.** [gen.py](code/gen.py) ([output](data/gen.txt)).

## Entry 6. Count colourings instead: the quarter law

- **Clue.** On the 87-vertex graph, swaps fail completely from one starting point, yet 10,574,918,710 of 20,736,956,930 colourings (51%) are good. Our count matches the preprint's exactly.
- **Did.** Searched for regions with the lowest good share.
- **Result.** The lowest share found is exactly 1, 1/2, 1/4, 1/8, 1/16 for degrees 3 to 7.

![Lowest good share by degree](figures/fig1_halving_law.png)

- **Quarter law (conjecture).** Around a degree-5 gap, at least 1/4 of all colourings are good. A counterexample to the four-colour theorem would have 0, so the law implies the theorem.
- **Same law in plain terms.** Pick a random colouring and two neighbours of the gap with exactly one other neighbour between them. On average over the five pairs, they match with probability at least 1/4, the rate for independent random colours. A counterexample would give exactly 1/5. The identity is: match chance = (1 + good share) / 5.
- **Credit.** By our derivation, the degree-5 case is the conjecture of Dvorak and Lidicky, "Coloring count cones of planar graphs" (arXiv 1907.04066). They report it for near-cubic graphs with fewer than 30 vertices. Compare with their exact inequality before citing. We have not found the pattern for degrees 6 and 7 elsewhere, after a brief search.
- **Files.** [frac.cpp](code/frac.cpp), [exact5.py](code/exact5.py) ([output](data/exact5.txt)), [match.py](code/match.py) ([output](data/match_chance.txt)).

## Entry 7. Does the quarter law sustain its own induction?

- **Did.** Started from the quarter law and Kempe chains only. Used linear programming to add whatever further laws were needed until adding a vertex never broke any of them.
- **Result.** It closes at width 5, 6 and 7, needing 1, 8 and 187 types of law (figure 2, right). So the law holds for all regions of width at most 7, with any number of vertices inside.

![Growth of the two approaches](figures/fig2_growth.png)

- **Limits.** These are floating-point results, not yet exact certificates. Dvorak and Lidicky report a similar closure up to 8. The growth means a proof needs one formula that covers all the laws, not a list.
- **Files.** [closure.py](code/closure.py) ([output](data/closure.txt)), [closeit.py](code/closeit.py) ([output](data/closeit7.txt)).

## Entry 8. How much slack is there in realistic graphs?

- **Did.** Computed the good share at every degree-5 vertex of the trapped graphs, then searched internally 6-connected graphs for the lowest share.
- **Result.** Lowest found: 0.302 (26 vertices). The trapped graphs stay above 0.40. The 38-vertex search reached 0.330 but tested only 614 graphs.

![Good share against the floor](figures/fig3_slack.png)

- **Files.** [slack.cpp](code/slack.cpp) ([known graphs](data/slack_known.txt), [search](data/slack_search_i6c.txt)).

## Entry 9. Moving gap: directed attack

- **Did.** Repeatedly altered the 67- and 87-vertex graphs, keeping the trap and favouring changes that made slides harder to win.
- **Result.** 746,814 changes tried, 182,011 trapped graphs kept (repeats not removed). **No slide was ever blocked.**
- **Limits.** The search stays near two starting graphs, and most altered graphs were not checked for internal 6-connectivity.
- **Files.** [mg.cpp](code/mg.cpp), [mkrot.py](code/mkrot.py), outputs [1](data/mg_g67_seed1.txt), [2](data/mg_g87_seed2.txt), [3](data/mg_g87_seed11.txt), [4](data/mg_g67_seed12.txt).

## Entry 10. Geometry route: status

- **Known.** Kronheimer and Mrowka proved their invariant is non-zero for bridgeless planar webs, and that its size is at least the number of colourings. Equality would prove the four-colour theorem.
- **Open.** 2025 lecture notes (arXiv 2507.17119) still state equality as a conjecture.
- **Claimed proof.** Zhuang's 2022 preprint (arXiv 2202.13091) has one version and no journal reference listed. From a machine summary, not a full reading, its key step (a skein relation) is asserted without a detailed check. Do not rely on it.
- **Closed shortcut.** Boozer (arXiv 2304.07659) shows the combinatorial version is not the same functor.
- **Verdict.** Parked. Nothing here that we can usefully compute.

## Entry 11. Width 6 in exact arithmetic

- **Question.** Does the width-6 closure of entry 7 survive without floating point?
- **Did.** Reran it with integer laws, checking every implication in rational arithmetic (z3).
- **Result.** It closes: 76 checks, one law type at length 5 and 8 at length 6. This settles item 2 of "Next" below. Width 7 is still floating point only.
- **Limits.** One program, not independently re-implemented. The argument that these moves build every region of width at most 6 is not written out here. It is not a Lean proof.
- **Seen, not analysed.** The laws are named by how they arise (`hub+4`, `hub+4+3`, `hub+4+3+3`, ...), a repeated "+3" step. This may point to a general formula.
- **Files.** [exact6.py](code/exact6.py) ([output](data/exact6.txt), [laws](data/exact_laws_6.json)). Needs `z3-solver`. Run `python3 exact6.py 6` from `code/`.

## Next

1. Find one formula for the 8 laws at length 6, then test it on the 187 at length 7.
2. ~~Turn the width-6 closure into exact fractions.~~ Done, entry 11.
3. Try a direct proof of the "match at least as often as chance" form.
4. Keep attacking the quarter law on larger internally 6-connected graphs.

## Rerunning

Python needs numpy, scipy, python-sat, networkx and matplotlib. Compile C++ with `g++ -O3 -march=native -std=c++17`. Run from `code/`. `hit.py`, `both.py` and `gen.py` read `lists.txt`, made by `./dump 8 200`. `slack` and `mg` take a graph name and read the `.rot` file beside it. `a0.py`, `hole*.py`, `n99.py` and `mkrot.py` contain paths to our working copies of the two repositories; edit these first. The figures come from [make_figures.py](code/make_figures.py), and `dump` from [dump.cpp](code/dump.cpp).
