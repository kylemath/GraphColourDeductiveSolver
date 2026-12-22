# Handoff: the search for a readable proof of the four-colour theorem

Written 21 December 2026. **Nothing here solves the problem.** Full step-by-step record with links to code, data and figures: [LAB_LOG.md](LAB_LOG.md).

## The goal

The theorem is already proved by computer in this repo. We want a proof a person can read and check, with no large case list.

## Where it stands

| Line of attack | Status |
|---|---|
| Fixed gap: Kempe swaps alone free any degree-5 vertex | **False** |
| Moving gap: swaps plus "slides" always win | Open |
| Doubling: at least 2^(r-3) boundary colourings extend | Cannot close Kempe's gap; set aside |
| **Quarter law** | **Lead.** Open |
| Geometry (Kronheimer-Mrowka) | Parked |

## The lead: the quarter law

**Conjecture.** Take an internally 6-connected planar triangulation T and a degree-5 vertex v. Among all 4-colourings of T minus v, at least 1/4 use at most three colours on the neighbours of v.

- A smallest counterexample to the four-colour theorem would have none, so the law implies the theorem.
- Equivalent form: over the five pairs of neighbours of v that have one neighbour between them, a random colouring makes the pair match with probability at least 1/4 on average.
- By our derivation this is the Dvorak-Lidicky conjecture (arXiv 1907.04066). **Their exact inequality has not been compared with ours.** Do this before claiming anything.
- Computer evidence: closes for width at most 5, 6 and 7, needing 1, 8 and 187 law types. Width 6 is checked in exact rational arithmetic (entry 11). Width 7 is floating point.
- Lowest good share found in internally 6-connected graphs: 0.302 (26 vertices). The search was small.

**The obstacle.** The number of laws grows quickly with width. A proof needs one formula that covers all of them.

## Findings that affect the rest of the repo

- **Plan A0 is false in its "every degree-5 vertex" form.** On an 87-vertex graph from Righi's preprint (github.com/righi/kempe-degree-five), swaps reach exactly 20 colourings, all blocked. The "at some degree-5 vertex" form is not refuted and was not tested. `BARRIERS_CATALOG.md` has not been updated.
- **Moving gap.** All 540 first slides win on six trapped graphs, all from that one project. A directed attack (746,814 alterations) found no blocked slide, but most altered graphs were not checked for internal 6-connectivity.

## What to do next

1. Compare the quarter law with Dvorak and Lidicky's statement.
2. Find one formula for the 8 laws at width 6 (`data/exact_laws_6.json`), then test it on the 187 at width 7.
3. Check width 7 exactly. `code/exact6.py` lacks the vertex-fusing move that `code/closeit.py` uses from width 7, so add it first.
4. Try a direct proof of the "match at least as often as chance" form.
5. Search larger internally 6-connected graphs for a good share below 1/4. A search on 26 and 30 vertices was stopped before it gave output.

## Review of pull request 7

Made on 21 December from the code and notes. No proofs were re-run, and these points have not been rechecked since.

- **m(5) >= 33 priority.** A September preprint by Sumit Kumar Jha and the public repository `AyushAg1002/property-b-m5-lower33` claim the same bound. A "first" or "world record" claim needs to account for both.
- **What Lean states for m(5).** The summary theorem checks numerical inequalities. It says nothing about hypergraphs, and some cases exist only in Python.
- **`pure_rsst_r13_567_end_to_end` is conditional.** It assumes the local nonnegativity and vertex-charge bounds.
- **The all-degree r <= 13 target is not closed.**
- **Visibility.** The README says the repository is private. GitHub reports it as public.

## Cautions

- Entries 1 to 10 use floating point wherever the log says so. Nothing in this folder is a Lean proof.
- `a0.py`, `hole.py`, `hole2.py`, `n99.py` and `mkrot.py` contain paths to our working copies. Edit them before running.
- The graph files `g67`, `g81`, `g87` come from Righi's project (MIT licence, Copyright (c) 2026 Michael Amor Righi). Keep that credit if you reuse them.
- The definitions of the moving-gap and doubling statements are also kept as notes in the claude.ai project "GraphColouring".
