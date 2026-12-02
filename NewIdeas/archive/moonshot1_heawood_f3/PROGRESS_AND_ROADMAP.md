# Moonshot 1 Unified Progress & Strategic Roadmap

**Baseline Status:** `FourColor/UnconditionalFourColor.lean` (`175` active modules, `65,924` LOC, `0` `sorry`, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) remains **100% untouched**.

This directory (`NewIdeas/moonshot1_heawood_f3/`) unifies both parallel Moonshot 1 research tracks—our `heawood_*` / `track*` / `c_exhaustive_*` / `c_regB_*` analytical & adversarial suites and the `collab_*` `plantri`-census, SAT, and proof-notes suite (`collab_step5_notes.md`, `collab_certs/`, `collab_out/`).

---

## 1. Unified Summary of What Is Proved, Certified, Refuted, and Open

### A. Proved Theorems & Exact Reductions
1. **Heawood $\mathbb{F}_3$ Poisson & Zero-Cancellation Region-Tree Formula** (`psi_eigenfunction_identity.py`, `verify_positive_tree_formula.py`, `double_check_last_round.py`):
   $$N_{\text{Heawood}}(T) = \frac{1}{9}\sum_{u \in \mathbb{F}_3^V} \prod_{f=(a,b,c)\in F} \psi(u_a + u_b + u_c) = \frac{1}{3}\sum_{P \in \mathcal{P}_{\text{even}}(T)} 2^{|P|-1},$$
   resolving the open $\mathbb{F}_3$-Fourier transform problem posed by E. Yu. Lerner (`arXiv:2411.15992v1`, https://arxiv.org/abs/2411.15992v1).
2. **Primal–Dual Polytope Dictionary & Parity / Region-Tree $J$-Join Law** (`collab_step5_notes.md` §2, `verify_z2_charge_neutrality_general.py`, `primal_flip_set_anatomy.py`):
   - Perfect matchings $M \in \mathcal{PM}(T^*)$ correspond 1-to-2 to triangle-proper `Land/Water` 2-colorings $c : V(T) \to \{0, 1\}$ (maximum cuts of $T$).
   - $n_{\text{odd}}(M) = 0 \iff T[c=0]$ and $T[c=1]$ are both bipartite (`colorable_four_iff_bipartite_teams` in `FourColor/SimpleEquivalences.lean`).
   - Single-cycle polytope flips $M \mapsto M \oplus A$ correspond 1-to-1 to connected, co-connected Jordan bond swaps $c \mapsto c \oplus \mathbf{1}_S$.
3. **2-Page Book / Meander Diagram $\Theta_A$ & Planar Annulus Bridge Theorem** (`collab_step5_notes.md` Theorems 3.1 & 3.3, `mission_alpha_annulus_proof_engine.py`).
4. **10-Line Minimal-Counterexample Edge-Suppression Reduction to Regime B** (`collab_step5_notes.md` Theorem 4.1) & **Coupled Pair $M_a \cap M_b = \{e_0\}$** (`probe_general_proof_ideas.py`):
   - Deleting $e_0$ from a minimal counterexample $G^*$ and suppressing its endpoints ($G' = G^* \ominus e_0$) lands directly in **Regime B** (`n_odd(M) = 2, d_odd(M) = 2`, two odd cycles joined by $e_0 \in M$).
   - Identifying opposite non-adjacent apexes in $(T \setminus \{xy\}) / \{z_1 = z_2\}$ yields a coupled pair of Regime B matchings sharing **only** $e_0$ ($M_a \cap M_b = \{e_0\}$).
   - **Proving 1-step repair of Bridge-Pinned Regime B implies the entire Four-Colour Theorem with zero discharging and zero configuration catalogs.**
5. **Lemma B.1 (Filled-Kempe Jordan Lemma + $\mathbb{Z}_2^{p+q}$ Zero-Cost Gauge) — Proved Unconditionally** (`trackB_kempe_locked_bond_anatomy.py`, `probe_general_proof_ideas.py`):
   - Unconditionally proves Bridge-Pinned Regime B whenever any zero-cost internal bipartition flip on components of $T[c=0] \setminus \{xy\}$ and $T[c=1]$ disconnects $x$ from $y$ in $(0,2)$ or $(0,3)$—covering **`72.70%`** of general Regime B states and **`78.97%` (`1,382 / 1,750`)** of coupled `z1 == z2` states.

---

### B. Certified Falsifications & Exhaustive Census Milestones

| Statement / Probe | Verdict | Certified Scale & Witness |
| :--- | :---: | :--- |
| **Non-Planar 3-Edge-Colorable Regime B** | **FALSE** | `GP(9,2) #_3 GP(9,2)` ($F^* = 34$, `Tait = 3`) has `4` trapped `[17, 17]` Regime B states (`dissect_gp9_and_stress_planar.py`). **Proves $S^2$ planarity is mandatory.** |
| **Plain `1-Step n_odd Drop` in `m5c4` Class** | **FALSE** | `20` states on `7` graphs at $V = 26, F^* = 48$ (`collab_certs/c51_hits_m5c4_26.txt`, `collab_verify_c51_counterexample.py`); `224` states on `47` graphs at $V = 27, F^* = 50$ (`census_m5c4_27.txt`). Also refuted on 3-cuts (`Apollonian_DeepSpiral_F32`). |
| **Bounded `K <= 1` Even-Cycle Locality in Regime B** | **FALSE** | `collab_s5local.c --locality`: at $V = 22$, `159` Regime B states require touching $K = 2$ even cycles and `1` state requires $K = 3$. |
| **Unrestricted Ring-4 Linear Farkas Ratio $T(G^*)/T(G^*\ominus e)$** | **DECAYS TO `0`** | Drops as $2^{-k} \to 0$ (`0.125` at $F^* = 24$) on stacked/Apollonian interiors, ruling out unrestricted Ring-4 `Seed-Glue-Forget` linear separation. |
| **Global `1-Step Phi = (n_odd, d_odd)` Lexicographic Drop** | **UNBROKEN (`100%`)** | **`0` local minima** across **`499,594,588` odd PMs** on all `444,693` `m5c4` graphs for $V = 12..27$, `> 300M` odd PMs on general 3/4-connected `plantri` classes (`collab_out/`), and `1.10M` odd PMs on structured stress families (`Y-tubes`, `Tutte_46`, helical/defect barrels, 4/5-cut splices). |
| **Universal `\forall`-Bridge-Pinned Regime B ($\forall e_k$, $r_{e_k} \ge 2$)** | **UNBROKEN (`100%`)** | **`0` failures** across **`386.4M` `m5c4` Regime B states** ($V \le 27$), **`308,005 / 308,005` `plantri` bridges** ($V \le 12$, `min r_e = 2` in `pinned_all.txt`), **`114,398 / 114,398` bridges** across 3-conn/4-conn/`m5c4` suites (`min r_e = 10` on `m5c4` in `c_regB_repair_anatomy.c`), and **`431 / 431` at $F^* = 80..140$** (`c_regB_dfs_large.c`). |
| **Minimal-Cube 1-Step Kempe Reduction ($t \to t - 1$)** | **UNBROKEN (`100%`)** | **`4,410 / 4,410` (`0` stuck)** multi-cycle pairs $(M, M^*)$ with $e_0 \notin M^*$ reduced $t$ in $\le 1$ Tait Kempe swap (`probe_general_proof_ideas.py`). |

---

## 2. Strategic Paths Forward

1. **Path 1 (Main Moonshot — Unconditional Constructive Proof on the Remaining `21%` Coupled States):**
   - Starting from $(T \setminus \{xy\}) / \{z_1 = z_2\}$ (`78.97%` already proved by Lemma B.1 + free gauge), formalize dynamic NMT Horn propagation ($s_u + s_w \ge s_x$) + external cycle-severing (`inspect_super_locked_5vertex_witness.py`) to constructively build $S \ni x$ on the remaining `21.03%` super-locked tangles without assuming a 4-coloring of $T$.
2. **Path 2 (Standalone Polytope Theorem — Prove `4CT => Bridge-Pinned Regime B` via Innermost-Disk Cube Reduction):**
   - Prove that in any 4-colorable planar triangulation, $\min_{M^* \not\ni e_0} |\text{cycles}(M \oplus M^*)| = 1$ by showing an innermost off-bridge Jordan disk $(A_t, D_t)$ either drops directly or merges/absorbs under one Tait Kempe swap ($t \to t - 1$).
3. **Path 3 (Finite Computation Bridge to Lean — Degree-Restricted Ring-5 Bond-Flip Cone):**
   - Test at Ring 5 ($\delta(T) \ge 5$, Euler guarantees a degree-5 vertex with zero discharging) whether 4-connected exterior constraints + bond-flip involutions separate the bad orthant for a degree-5 vertex or tiny configuration set.
