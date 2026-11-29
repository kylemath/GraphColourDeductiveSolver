# Next-Agent Handoff: Closing Moonshot 1 Lemma 3 (`moonshot1/jordan-tether-core`)

> **ROUND 15 UPDATE — READ FIRST.** `Bridge Lemma P-EO`, `L1`, `L4`, `FSE`/`FSE-1(B)` and `L3(b)` are
> **refuted** on `V71_I6C` by an explicit closed `TRUE_Ueno` 20-cycle (`ueno_core.V71_DEEP_CYCLE`, checked
> from scratch in verifier section [7]). The old "certified UNSAT on `V71_I6C`" record came from the
> tether depth bound `MD=18`; that cycle's chain has depth 25. Plans A1(B), A2 and the `L3(b)` half of A3
> below are therefore **dead**; they are kept only so the reasoning trail is visible. Details, the proved
> Theorem 22, and the `C1-POCKET` reduction are in `THEOREM_22_AND_V71_REFUTATION.md`; the revised target
> list is `CORE_SPINE_AND_BARRIERS.md` §4 and §4′ below.

## 1. Starting State & Hard Guardrails
- **Branch:** `moonshot1/jordan-tether-core` (branched cleanly off `main` `5774d1aae`).
- **Workspace Root:** `/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/ueno_jordan_tether/`
- **Core Files (read these 3 first — everything is self-contained, stdlib + `pysat` only):**
  1. `CORE_SPINE_AND_BARRIERS.md` — Active 12-theorem Grade-A backbone (Theorems 0, 1, 5, 6, 9c, 10a–b, 11, 15A–B, 16A/B/D, 17A–C, 18A–B, 19A–C, 20A–C), 3 stand-alone reducibility wins, 1-page "Do-Not-Reattempt" barrier registry, and the exact open closing gap.
  2. `ueno_core.py` — Zero-pickle builders for all 7 litmus benchmarks (`Errera`, `HB_L5`, `V71_I6C`, `T67`, `T77`, `Ring_d7_5r`, `Fisk_Torus`), Ueno step/orbit engine, four-pocket decomposition, Theorem 17B Steiner spin certificates, Theorem 20C zero-depth spin walls, and fast `Dvar`-connectedness CaDiCaL SAT encoder.
  3. `verify_core_spine.py` — 9-second standalone regression verifier (`PYTHONPATH=NewIdeas/ueno_jordan_tether python3 NewIdeas/ueno_jordan_tether/verify_core_spine.py`).
  4. `tether_forensics.py` — Round 15 SAT harness (three flip-set models, exact tether, selectors for UNSAT cores); its subcommands reproduce every non-verifier number in the Round 15 write-up.
  5. `THEOREM_22_AND_V71_REFUTATION.md` — Round 15: the `V71_I6C` refutation and its root cause, the full proof of Theorem 22 (innermost lock wall), the `C1-POCKET` tether reduction, `T67` UNSAT-core forensics, the hub observation, and the list of refuted candidate mechanisms. (Verifier is now ~13–18 s; `--t67` adds the `T67` contrast, ~60–90 s.)
- **Full Historical Archive (read-only reference, do NOT copy bloat back in):**
  - Branches `moonshot1/theorems-0-21-clean` (`1e46dea1e`) and `moonshot1/ueno-pentagram-tjoin` (`bbbd3510e`) hold all 73 earlier exploration files, `PROOF_SPINE_THEOREMS_0_TO_21.md`, and the 5-pathway audit (`NewIdeas/global_planar_invariants/REPORT.md`).
- **HARD GUARDRAILS (NEVER VIOLATE):**
  - **NEVER** modify `FourColor/`, `SimpleGraph/`, `Challenge.lean`, `lakefile.toml`, or `main`.
  - **NEVER** run `lake`.
  - **NEVER** stage or commit the 3 stray compiled binaries in `NewIdeas/moonshot1_heawood_f3/c_deg5_*` (if still present on disk).

---

## 2. The Exact Objective (Lemma 3 -> Human-Readable 4CT Proof)
Let $T$ be a vertex-minimal planar $5$-chromatic triangulation ($\kappa(T)=\delta(T)=5$, internally $6$-connected by Theorem 0), $v_0 \in V_5(T)$, and $D := T - v_0$. Every proper $4$-coloring of $D$ canonicalizes into $X_r(D)$ and lies on a closed periodic **`TRUE_Ueno`** $5m$-cycle $\mathcal{O} = (\phi_0, \dots, \phi_{5m-1})$ ($10 \mid L = 5m$ unconditionally by Thm 10b; $L \notin \{5, 10, 15\}$ by Thm 11; $20 \mid L$ whenever $K_{\mathrm{frozen}}(\mathcal{O}) \neq \emptyset$ by Thm 5).

Moreover, in a counterexample, at **every** phase $t \in \mathbb{Z}_L$, the **entire** $\alpha$-fiber $\mathcal{F}_{r_t}^{(\alpha)}(s_t)$ of size $2^{\mathrm{loops}_\alpha(s_t)}$ (Theorem 16D) and transverse fibers $\mathcal{F}^{(\beta)}, \mathcal{F}^{(\gamma)}$ (Theorem 19A) must remain inside $X_{r_t}(D)$ ("$\alpha$-safe" at all $L$ phases).

**Goal:** Derive a **finite, computer-free deductive contradiction** showing that no closed `TRUE_Ueno` $5m$-cycle on a $\kappa(T)=5$ planar triangulation can be $\alpha$-safe at all $L$ phases. *(Round 15: the shortcut targets of §4 that would have implied this are mostly refuted; see §4′.)*

---

## 3. The Central Structural Discovery: The Planar Boundary-to-Collar Jordan Tether
Before attempting any proof, internalize the sharpest diagnostic boundary we have uncovered:
- **Refutation under `C1-STRONG` (disconnected $E_t$):** If we relax `TRUE_Ueno` by dropping the single requirement that $E_t = C_{a_t, b_t}(u_2(t))$ is a **connected** Kempe component anchored at $u_2(t) \in C_5(v_0)$ (keeping every local shift-register, $C_4$-winding, degree, and 1-step-lock law: Theorems 5, 9c, 18A, 19A), then:
  - `L3(b)` is **refuted** (`T295`, $\kappa=4$, $|L|=33 \ll 147$),
  - `Bridge Lemma P-EO` / `L1` (`[t, t+1]`) is **refuted** (`T67` `[1, 2]` SAT),
  - `Bridge Lemma L4` (`[t, t+5]`) and `FSE` are **refuted** (`T67` `[0, 5]` with $z = 56 \in K_{\mathrm{frozen}}$ SAT!).
- **Genus-1 Refutation (`Fisk_Torus`):** On the $V=33$ 5-chromatic torus, `0/236` extensions separate $u_2$ from $\{u_0, u_4\}$ because non-contractible $H_1(T^2)$ chains break planar Jordan separation.

**Implication:** Any valid proof of Lemma 3 **MUST** explicitly combine:
1. **Planarity / Jordan Separation** on $D$ ($H_1(D; \mathbb{Z}_2) = 0$, four-pocket nesting & two-rooted pocket tree $\mathcal{T}(s)$ of Theorems 15A, 17A–B, 19B), **AND**
2. **Global Connectedness of $E_t = C_{a_t, b_t}(u_2(t))$** (every flipping interior vertex—in particular every flipping neighbor $b \in N_D(z)$ of $K_{\mathrm{frozen}}$—must be connected by an alternating $\{a_t, b_t\}$-path all the way back to $u_2(t) \in C_5(v_0)$, slicing across the spin walls $P(\phi_t) = \partial_D^*(L(\phi_t), R(\phi_t))$!).

---

## 4′. Revised Plan after Round 15 (supersedes §4)

**What Round 15 established**
- *Refuted on `V71_I6C`:* `P-EO`, `L1`, `L4`, `FSE`/`FSE-1(B)`, `L3(b)`. On closed 20-cycles `P-EO`/`L1`/`L4`/whole-fibre `FSE` are exact theorems of the four tube graphs `Errera`, `HB_L5`, `T67`, `T77` and nothing more.
- *Proved:* Theorem 22 — the lock wall $S_t$ is the outer frontier of $E_t$; pocket $\Pi_t = E_t \sqcup \mathrm{holes}$; island/outer trichotomy; $W_{13}(t+1) = W_{12}(t)$; pentagram crossing $S_t \cap S_{t+2} \subseteq E_{t+1}$.
- *Localisation:* on closed 20-cycles of the four tube graphs `TRUE_Ueno` coincides with `C1-POCKET` (**wall opacity**: nothing beyond the lock wall is recoloured; islands never occur), so every `C1-STRONG` cheat is an outer recolouring. On `T67` a single tethered phase, at two $B$-ring vertices, already kills `[1,2]`.
- *Still unbroken everywhere, including the `V71_I6C` counterexamples:* `K_frozen != empty`; `L3(a)`; "not all 20 phases $\alpha$-safe" (depth $\le 30$ on `V71_I6C`); the **hub**: exactly one interior vertex is never inside a lock pocket, and it sits on a lock wall whenever its colour allows.

**Do next, in this order**
1. **Re-certify at exact depth.** Re-run every surviving claim on `V71_I6C` and `Ring_d7_5r` with `MD = |V|-2` (or via `C1-POCKET`, which is depth-free but converges slowly on these two graphs). Until then treat all their UNSAT records as unverified. `Ring_d7_5r` has no exact result at all yet.
2. **Characterise the $\alpha$-safe phases of the deep `V71_I6C` cycles.** Every one sampled so far (14 samples) has exactly 6, of both parities (e.g. `{4,10,12,14,16,17}`); in the 6 profiled in detail, five safe phases have the hub in canonical team $\{0,1\}$ and exactly one in $\{2,3\}$, and exactly one safe phase has $|L|<|R|$. Find what replaces the parity law: the true statement is weaker than `P-EO` and stronger than "not all safe".
3. **Hub Conjecture.** Try to prove $\bigcup_t \Pi_t \ne V(D)\setminus C_5$ for closed `C1-POCKET` cycles — five rotating corner pockets bounded by walls that are transported and crossed as in Theorem 22(e)–(f). It needs no $\alpha$-fibre and implies `K_frozen != empty`.
4. **Bring in the transverse fibres.** A real counterexample is also $\beta$- and $\gamma$-safe at every phase (Thm 19A). With the $\alpha$-only parity lemmas gone, test whether the deep `V71_I6C` cycles survive $\beta$/$\gamma$-safety; if they do not, a mixed-fibre lemma is the natural replacement for `P-EO`.
5. **Widen the zoo before conjecturing again.** Every orbit statement so far is about closed **20**-cycles at poles of tube-like graphs (no other degree-5 vertex that was run on `Errera`, `HB_L5`, `T67`, `T77` carries a closed 20-cycle, bar `T77`'s second pole). Build non-tube $\kappa=5$ examples with closed cycles, and test $L=40$.

## 4. Prioritized Attack Plans (pre-Round-15; A1(B), A2 and `L3(b)` are refuted — see the banner)

### Plan A1 (Highest-Leverage 2-Step Path): `Bridge Lemma FSE-1` + `K_frozen != empty`
1. **Prove `Bridge Lemma FSE-1` (Frozen-Core Single-Component Detonation):**
   - *Statement:* Let $\mathcal{O}$ be a closed `TRUE_Ueno` $5m$-cycle on planar $D$, and let $z \in K_{\mathrm{frozen}}(\mathcal{O})$. Whenever $s_t^{\mathrm{can}}(z) = 1$, there exists a **single** interior $\alpha$-component $C_k$ of $\phi_t$ such that $\mathcal{J}_{C_k}(\phi_t) \notin X_{r_t}(D)$ (breaking $\alpha$-safety at phase $t$).
   - *Verified empirical structure (`0 / 710` violations across `71` orbits on all 6 planar benchmarks):*
     - **Regime 1 ($z \in R(\phi_t)$):** A single component $C_k \subseteq A_R(\phi_t)$ unlocks!
     - **Regime 2 ($z \in B_L(\phi_t)$):** A single component $C_k \subseteq A_L(\phi_t) \sqcup B_L(\phi_t)$ unlocks!
     - *(Never use aggregate $\mathcal{J}_{A_R}$ or $\mathcal{I}_\alpha$ — `T67` Orbit #8 `t=4` shows multiple $A_R$ components can cancel; single-component $\mathcal{J}_{C_k}$ is clean and exact via Theorem 17B!)*
   - *Concrete deductive wedge to test first:*
     - Fix $z \in K_{\mathrm{frozen}}(\mathcal{O})$ with raw color $c_*$, and inspect a phase $t$ where $s_t^{\mathrm{can}}(z) = 1$ (which happens at $L/2$ of the $L$ phases!).
     - By Theorem 9c, every neighbor $b \in N_D(z)$ avoids $c_*$, has $\Delta\theta(b) = 0$ ($k(b) = L/4$), and flips **only** at steps where $c_* \notin \{a_t, b_t\}$ — **and** every flip of $b$ requires a connected $\{a_t, b_t\}$-path $E_t$ from $u_2(t)$ to $b$ that **cannot pass through $z$**.
     - Contrast the `C1-STRONG` SAT counterexample on `T67 [0, 5]` ($z = 56 \in K_{\mathrm{frozen}}$) against the `TRUE_Ueno` UNSAT core on `Errera`, `HB_L5`, and `T67`! Extract a minimal UNSAT core (using `ueno_core.py`'s `Dvar` clauses) to see **which exact $E_t$ tether clauses** kill the `T67 [0, 5]` counterexample when connectedness is turned on!
2. **Prove `K_frozen(O) != empty` for closed `TRUE_Ueno` $5m$-cycles on $\kappa(T)=5$ planar triangulations** (`0 / 71` empty orbits; `14 / 14` triangulations `UNSAT`).
   - *Hint:* Check whether the connected $E_t$ tether + $\deg \ge 5$ / Theorem 18A `11`-block equidistribution ($k(v) \in [1, \lfloor(L-1)/3\rfloor]$) + Euler curvature $\sum (6 - \deg(v)) = +12$ forces an interior untouched core $K_{\mathrm{frozen}}$, **or** whether Plan A2 bypasses `K_frozen` altogether.

### Plan A2 (Single-Shot, Zero `K_frozen` Assumption): `Bridge Lemma P-EO`
- *Statement:* On any closed `TRUE_Ueno` $5m$-cycle $\mathcal{O}$, no even phase $t_0$ and odd phase $t_1$ are simultaneously $\alpha$-safe (`100 / 100` pairs `UNSAT` on `Errera`, `HB_L5`, `T67`, `T77`, `V71_I6C`).
- *Start with the two cleanest special cases:*
  - **`L1` (`[t, t+1]`):** At consecutive phases, Theorem 18A gives $s_{t+1}^{\mathrm{can}} = s_t^{\mathrm{can}} \oplus 1 \oplus \mathbf{1}_{E_t}$ and Theorem 19C maps the hemisphere boundary $P(t) \to P(t+1)$ explicitly across the connected $E_t$ set. Extract the exact `TRUE_Ueno` UNSAT core vs. the `C1-STRONG` `[1, 2]` SAT counterexample on `T67`!
  - **`L4` (`[t, t+5]`):** Same $5$-ring $r_{t+5} = r_t$, opposite parity! Theorem 20B gives exact $5$-step spin conjugation $s_{t+5}^{\mathrm{can}} = 1 \oplus s_t^{\mathrm{can}} \oplus \bigoplus_{j=0}^4 \mathbf{1}_{E_{t+j}}$ with boundary apex parities $\{1, 1, 0, 1, 0\}$.
- **Big strategic prize:** Proving `L1` (just **two consecutive phases** `[t, t+1]` cannot both be $\alpha$-safe on a closed `TRUE_Ueno` $5m$-cycle!) immediately kills Lemma 3 **without** ever needing `K_frozen != empty`! Wait: also check if `L1` holds on *open* paths of length $k$ — remember `V71_I6C` admits an open length-7 all-$\alpha$-safe path! So `L1` requires **closed-cycle periodicity** (which enters via Theorem 18A/9c global `11`-block constraints or closed-loop winding)! Pinpointing *how* periodicity + `E_t` connectedness kill `[t, t+1]` on `Errera`/`HB_L5`/`T67` is a prime target for MUS / UNSAT-core forensics.

### Plan A3 (Quantitative Volume-Corridor Path): `Bridge Lemma L3`
- **`L3(a)`:** $\min_{t \in \mathcal{O}} |L(\phi_t)| < |V(D)|/2$ along every closed `TRUE_Ueno` $5m$-cycle.
- **`L3(b)`:** Every $\alpha$-safe phase on a closed `TRUE_Ueno` $5m$-cycle satisfies $|L(\phi_t)| > |R(\phi_t)|$ (already zero-depth SAT-certified `UNSAT` via Theorem 20C across all `20/20` phases of `V71_I6C`, `T67`, `T77`, `Errera`, `HB_L5`).
- Compare `L3(b)` with Theorem 19B's volume corridor ($A_R = \emptyset \implies |W_0| \ge (n+8)/3$; $B_L = \emptyset \implies |W_0| \le (2n-4)/3$) and Theorem 19C(b)'s transverse frontier descent.

### Plan B (Parallel Publishable Fallback): Pure-$\mathcal{R}_\pm$ Reducibility + Discharging
- If global closed-cycle Lemma 3 reveals a deep remaining obstruction, we already have 3 clean stand-alone reducibility wins (Corollary 10d Birkhoff diamond $\le 12$ steps, Corollary 13B $(5;5,5,5,*,*)$ fan $\le 7$ steps, and Theorem 3-I isolated-pentagon caps $K_{30}, K_{27}, K_{45}$ on the archive branch) ready to expand into a compact pure-$\mathcal{R}_\pm$ unavoidable set.

---

## 5. Research Workflow & Pitfall Checklist (Follow Strictly)
1. **Run `verify_core_spine.py` first** (`~9.2s`) to confirm your environment and baseline.
2. **Fast Falsification Protocol:** Before investing time proving *any* conjectured intermediate lemma, test it computationally against:
   - `Errera`, `HB_L5`, `T67`, `T77`, `V71_I6C` (I6C), and `Ring_d7_5r` (`CLEAN_I6C`),
   - `Fisk_Torus` ($g=1$: must fail or be vacuous on the torus),
   - `C1-STRONG` (disconnected $E_t$: verify whether your lemma genuinely uses $E_t$-connectedness!).
3. **Never use BFS depth truncation (`MD_K`)** when encoding $K_{01}/K_{23}$ — it caused a soundness bug (`T67` false MUS) in earlier rounds. Always use exact zero-depth **Theorem 20C** (`uc.spin_wall_20c`) or exact **Theorem 17B** (`uc.steiner_anchored_spin_cert`).
4. **SAT Warm-Up Trick for Large Graphs (`V71_I6C`, `Ring_d7_5r`):** Always call 1 unconstrained `solve()` for a closed 20-cycle on the same CaDiCaL instance first so it learns the base lock clauses; subsequent assumption queries drop from `>15s` to `0.01s–0.12s`.
5. **Respect the Barrier Table (`CORE_SPINE_AND_BARRIERS.md` §3):** Do **not** re-attempt static single-frame `S_safe`, `UNION64`, finite open-path horizons ($k \le 15$), pure-$\mathcal{R}_+$ I6C exclusion, single `S01`/`S23`, Baldridge–McCarty static ribbon caps, Baxter/Kasteleyn heights, Chevalley–Warning mod-3 counting, Agol–Krushkal $Q=4$ Gram matrix radicals, or linear 1-point marginals.
6. **No depth-truncated UNSAT.** `make_closed_true_ueno_20_solver(..., MD=18)` bounds the depth of $E_t$; on `V71_I6C` that hid the counterexamples. For any UNSAT claim use `MD = |V|-2`, or the depth-free `C1-POCKET` route (`tether=False` + `add_pocket_cuts_22`), and say which one was used. SAT answers are always re-validated from scratch.
7. **Vary the pole.** Re-test any new orbit conjecture with other degree-5 vertices as $v_0$ and in both ring orientations, and state for how many of them closed cycles exist at all.
8. **Hostile-Referee Gate:** Whenever you think you have proved a new Theorem (Theorem 22+), audit every logical step adversarially (explicit hypotheses, edge cases, non-vacuity, `Fisk_Torus` / `C1-STRONG` contrast) and add deterministic assertions to `verify_core_spine.py` before committing.
