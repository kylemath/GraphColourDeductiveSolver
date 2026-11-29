# Next-Agent Handoff: Closing Moonshot 1 Lemma 3 (`moonshot1/jordan-tether-core`)

## 1. Starting State & Hard Guardrails
- **Branch:** `moonshot1/jordan-tether-core` (branched cleanly off `main` `5774d1aae`).
- **Workspace Root:** `/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/ueno_jordan_tether/`
- **Core Files (read these 4 first — everything is self-contained, stdlib + `pysat` only):**
  1. `CORE_SPINE_AND_BARRIERS.md` — Active 13-theorem Grade-A backbone (Theorems 0, 1, 5, 6, 9c, 10a–b, 11, 15A–B, 16A/B/D, 17A–C, 18A–B, 19A–C, 20A–C, **22A–E**), 3 stand-alone reducibility wins, 1-page "Do-Not-Reattempt" barrier registry (incl. the watershed `V71_I6C` `dist=25` refutation of `L1/L4/P-EO/FSE-1/L3(b)`), and the exact zero-truncation open closing gap.
  2. `THEOREM_22_JORDAN_TETHER.md` — Complete human-readable proofs of Theorems 22A–E (`C1-POCKET` Steiner lock-wall reduction, `T67` minimal tether MUS table) and the full forensic audit of `V71_DEEP25_RAW0`.
  3. `ueno_core.py` — Zero-pickle builders for all 7 litmus benchmarks (`Errera`, `HB_L5`, `V71_I6C` + `V71_DEEP25_RAW0`, `T67`, `T77`, `Ring_d7_5r`, `Fisk_Torus`), `spin_tree_22a`, `pocket_lock_wall_22d`, zero-`Dvar`/zero-`MD` `make_closed_c1_pocket_20_solver`, and exact `MD = V - 5` default `make_closed_true_ueno_20_solver`.
  4. `verify_core_spine.py` — Standalone regression verifier (`PYTHONPATH=NewIdeas/ueno_jordan_tether python3 NewIdeas/ueno_jordan_tether/verify_core_spine.py`, `~42s`).
- **Full Historical Archive (read-only reference, do NOT copy bloat back in):**
  - Branches `moonshot1/theorems-0-21-clean` (`1e46dea1e`) and `moonshot1/ueno-pentagram-tjoin` (`bbbd3510e`).
- **HARD GUARDRAILS (NEVER VIOLATE):**
  - **NEVER** modify `FourColor/`, `SimpleGraph/`, `Challenge.lean`, `lakefile.toml`, or `main`, and **NEVER** run `lake`.
  - **NEVER** stage or commit the 3 stray compiled binaries in `NewIdeas/moonshot1_heawood_f3/c_deg5_*` (if present).
  - **NEVER** use BFS depth truncation (`MD_K` for $K_{01}/K_{23}$, or `MD < T["V"] - 5` in `make_closed_true_ueno_20_solver`) for any `UNSAT` claim! Use zero-depth `make_closed_c1_pocket_20_solver` (`MD = \infty`) or exact `MD = T["V"] - 5`.

---

## 2. Two Major Breakthroughs Already Established on This Branch

1. **Theorem 22A–E & `C1-POCKET` Sufficiency (`THEOREM_22_JORDAN_TETHER.md` §2):**
   - Proved the unified spin-component tree $\widehat{\mathcal{T}}(s_t)$ & rooted subtree $\mathcal{S}^+(E_t)$ (**22A**), chiral surgery & directed flip-balance (**22B**), unconditional 2-step frozen-star conjugation $\phi_{t_3+2}^{\mathrm{can}}|_{\overline{N}_D(z)} = \phi_{t_3}^{\mathrm{can}}|_{\overline{N}_D(z)} \oplus 1$, diagonal-edge propagation, & collar $P_3$-reciprocity (**22C**), exact pointwise wall transport $W_{13}(t+1) \equiv W_{12}(t)$ & planar Pentagram crossing `0110110` law (**22D**), and the zero-`Dvar`, zero-`MD`-cap `C1-POCKET` Steiner certificate (**22E**).
   - **Crucial discovery:** On `Errera`, `HB_L5`, `T67`, and `T77`, **merely confining $F_t \subseteq \mathcal{P}_2(t)$ (`C1-POCKET`, even allowing disconnected `{0,3}`-islands inside $\mathcal{P}_2(t)$!)** already renders `NoFrozen`, `Eye == empty`, `Fail L3(a)`, `L1-3`, and `FSE-2` **EXACT ZERO-DEPTH `UNSAT`** (whereas all 5 are **SAT** under `C1-STRONG` on `T67`)! On `V71_I6C`, `C1-POCKET` alone also certifies `NoFrozen` `EXACT UNSAT`.
2. **Watershed `V71_I6C` `dist = 25` Deep-Chain Audit (`THEOREM_22_JORDAN_TETHER.md` §3):**
   - Exposed that legacy `MD = 18` silently cut off connected $E_t$ chains of eccentricity `25 > 18` on `V71_I6C`.
   - At exact `MD = V - 5 = 66`, `ueno_core.V71_DEEP25_RAW0` (`0.02s` verified in `verify_core_spine.py` §6) **simultaneously refutes `L1` (`[1,2]`), `L4` (`[17,2]`), `P-EO`, `FSE-1` (`t=2` via $\overline{N}_D(1) \subseteq K_{01}(2) \sqcup K_{23}(2)$), and `L3(b)` (`t=1`, $|L|=28 < 42=|R|$)** on `I6C` planar `V71_I6C`!
   - **Surviving Zero-Truncation Targets at `MD = 66` on `V71_I6C`:** **`Bridge Lemma FSE-2`** (all 4 orientations `[0,2],[2,4],[1,3],[3,5]` `EXACT UNSAT`), **`Bridge Lemma L1-3`** (`[0,1,2]` `EXACT UNSAT` $\implies$ `Safe[0..19]` `EXACT UNSAT`!), **`K_frozen != empty`** (`EXACT UNSAT`), and **`L3(a)`** (`EXACT UNSAT`). (Bonus: `18 / 20` degree-5 vertices of `V71_I6C` — every class except the two `(5;5,5,7,7)` poles already reducible in $\le 7$ steps by Corollary 13B — admit **zero** closed `TRUE_Ueno` 20-cycles!)

---

## 3. Prioritized Attack Plans to Close Lemma 3

### Plan A1 (Sharpest 2-Step Path): `Bridge Lemma FSE-2` + `K_frozen != empty` (or `Eye != empty`)
1. **Prove `Bridge Lemma FSE-2`:** *For any $z \in K_{\mathrm{frozen}}(\mathcal{O})$ on a closed `TRUE_Ueno` (or `C1-POCKET`!) $5m$-cycle, the paired $s^{\mathrm{can}}(z) = 1$ phases $[t_3, t_3+2]$ ($\phi_{t_3}^{\mathrm{can}}(z) = 3, \phi_{t_3+2}^{\mathrm{can}}(z) = 2$) are never both $\alpha$-safe.*
   - **Exact algebraic starting point (Theorem 22C(2)):** Across $t_3 \to t_3+1 \to t_3+2$, $\overline{N}_D(z) \cap (F_{t_3} \cup F_{t_3+1}) = \emptyset$, so $\phi_{t_3+2}^{\mathrm{can}} \equiv \phi_{t_3}^{\mathrm{can}} \oplus 1$ ($s_{t_3+2}^{\mathrm{can}} \equiv s_{t_3}^{\mathrm{can}}$) on the entire closed star $\overline{N}_D(z)$!
   - **Forensic clue from `V71_DEEP25_RAW0`:** At `t = 2`, $z = 1$ survived $\alpha$-safety **only** by placing $\overline{N}_D(1) \subseteq K_{01}(2) \sqcup K_{23}(2)$ ($A_R(2) = \emptyset$), whereas at **every** other even phase (`t = 0, 4, 6, 8, 10, 12, 14, 16, 18`), $1 \in S_{\mathrm{cert}}(t)$ detonated via $N_D(1) \cap (A_R(t) \cup B_L(t)) \neq \emptyset$! Note that open 2-step `FSE-2B` without periodicity is SAT on `T67`, so closed-cycle periodicity (`C1-POCKET` Pentagram walls $W_{12}(t)$ / collar $P_3$-reciprocity $m_1(b)+m_2(b) \ge 1$) is essential!
2. **Prove `K_frozen(O) != empty` (or Pentagram Eye $\mathcal{E}_{\mathrm{eye}}(\mathcal{O}) \neq \emptyset$) on $\kappa(T) = 5$ planar triangulations:**
   - Remember $\kappa = 4$ `T295` has $K_{\mathrm{frozen}} = \emptyset$, so the proof **must** use $\kappa(T) = 5$ (no separating $3$- or $4$-cycles in $T$) + `C1-POCKET` Pentagram wall containment $F_t \subseteq \mathcal{P}_2(t)$.

### Plan A2 (Single-Shot, Zero `K_frozen` / Zero $\kappa=5$ Bottleneck): **`Bridge Lemma L1^(3)`** or **`Bridge Lemma L1-3`**
- **`Bridge Lemma L1^(3)` (Sharpest 2-Step 3-Fiber Target — Resurrects Consecutive Exclusion!):**
  - *Statement:* No **two** consecutive phases $[t, t+1]$ on a closed `TRUE_Ueno` $5m$-cycle are simultaneously $(\alpha \wedge \beta \wedge \gamma)$-safe (`Safe3`).
  - *Certified status:* **`EXACT UNSAT` even under pure `C1-STRONG`** on `Errera`, `HB_L5`, `T67` (`11.2s`), and `T77` (`9.9s`), and **`EXACT FULL-DEPTH `UNSAT` at `MD = 66 = V - 5`** across **all $20$ consecutive pairs** on `V71_I6C`!
  - *Exact algebraic weapon (**Theorem 23B**):* Under $\mathcal{R}_+ : \phi_t \mapsto \phi_{t+1}$, $V_{\mathrm{int}}^{(\beta)}(\phi_{t+1}) \equiv V_{\mathrm{int}}^{(\gamma)}(\phi_t)$ pointwise and $\widetilde{\mathcal{R}}_+ : \mathcal{F}_{r_t}^{(\gamma)}(\phi_t) \xrightarrow{\sim} \mathcal{F}_{r_{t+1}}^{(\beta)}(\phi_{t+1})$ commutes **unconditionally** with every interior flip!
- **`Bridge Lemma L1-3` ($\alpha$-Only 3-Step Target):**
  - *Statement:* No $3$ consecutive phases $[t, t+1, t+2]$ are simultaneously $\alpha$-safe (`C1-STRONG UNSAT` on `Errera/HB_L5/T67/T77`; `TRUE_Ueno MD = 66 UNSAT` on `V71_I6C`).

### Plan A3 (Resurrected Hemisphere Majority Law): **`L3(a)` + `Bridge Lemma L3(b)^(3)`** (or `Theorem 19C(b)` + `L2`)
- **`L3(a)` + `L3(b)^(3)`:** $\min_{t \in \mathcal{O}} |L(\phi_t)| < |V(D)|/2$ (`L3(a)`), whereas **every $3$-fiber safe (`Safe3`) phase on $\mathcal{O}$ satisfies $|L(\phi_t)| > |R(\phi_t)|$** (`L3(b)^(3)` — `C1-POCKET UNSAT` on `Errera, HB_L5, T67, T77` and **`EXACT FULL-DEPTH `UNSAT` at `MD = 66`** across all $20$ phases of `V71_I6C`, killing the `(|L|,|R|)=(28,42)` `t=1` exception on `V71_DEEP25_RAW0` via $\gamma$-unsafety!).

---

## 4. Pitfall & Soundness Checklist
1. **Run `verify_core_spine.py` first** (`~42s`) before and after any edits.
2. **Zero Truncation Rule:** Never pass `MD < T["V"] - 5` for `UNSAT` claims; prefer `make_closed_c1_pocket_20_solver` (zero `Dvar`, zero `MD`) whenever `C1-POCKET` suffices, and `MD = None` (`T["V"] - 5`) in `make_closed_true_ueno_20_solver` when full $E_t$-connectedness inside $\mathcal{P}_2(t)$ is needed.
3. **Mandatory Litmus Gate:** Test every new lemma against `V71_DEEP25_RAW0` (`0.01s`!), `Ring_d7_5r`, `T67` (`C1-STRONG` vs `C1-POCKET`), and `Fisk_Torus` ($g = 1$).
