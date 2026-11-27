# Call to Arms: Closing Step 5 of the Global Heawood–Petersen Proof Spine for the Four-Colour Theorem

**Repository:** `/Users/kylemathewson/GraphColourDeductiveSolver`  
**Active Research Directory:** `NewIdeas/moonshot1_heawood_f3/`  
**Rule #1 (Do Not Touch Core Proof Cone):** `FourColor/UnconditionalFourColor.lean` (`175` modules, `65,924` LOC) is already a 100% complete, axiom-clean (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`) formal proof of 4CT via RSST-633 + `TwoConeFarkas`. **Do NOT edit files inside `FourColor/`** unless writing a new standalone module outside the 175-module cone; keep exploratory scripts and proofs inside `NewIdeas/moonshot1_heawood_f3/` (and never run `lake`; if checking Lean, use `python3 referee_kit/build_incremental.py`).

---

## 1. The Mission (What We Are Trying to Prove)

We are pursuing a **high-risk, zero-discharging, zero-catalogue ("Book") proof of the Four-Colour Theorem** using global topology on $S^2$ ($H_1(S^2) = 0$) rather than local configuration catalogues.

We have **already reduced the entire Four-Colour Theorem to a single geometric/polyhedral lemma (Step 5)** along a 5-step deductive spine where **Steps 1–4 are unconditionally proved and computationally double-checked**:

1. **Step 1 — Connectivity Reduction (Classical, 3 lines):**
   Splitting along separating triangles and vertices of degree $\le 4$ reduces 4CT to simple **min-degree-$\ge 5$, 4/5-connected planar triangulations $T = (V, E, F)$** on $S^2$, whose duals $G^* = T^*$ (`|V(G^*)| = F = 2|V| - 4`) are **3-connected, cyclically $\ge 4/5$-edge-connected planar cubic graphs**.
2. **Step 2 — Heawood $\mathbb{F}_3$ Face-Sign Equivalence (Formally Proved in `FourColor/SimpleEquivalences.lean`):**
   Using $H_1(S^2) = 0$, $T$ is 4-colorable $\iff$ there exists $x \in \{\pm 1\}^F \subset (\mathbb{F}_3^\times)^F$ with $M_T x \equiv 0 \pmod 3$ ($N_{\text{Heawood}}(T) > 0$), where $M_T \in \{0, 1\}^{V \times F}$ is the vertex-face incidence matrix.
3. **Step 3 — Exact $\mathbb{F}_3$ Poisson-Eigenfunction & Zero-Cancellation Region-Tree Identity (Proved & Verified in `psi_eigenfunction_identity.py`, `verify_positive_tree_formula.py`, `double_check_last_round.py`):**
   - By Vigneron's parity lock on $S^2$, every Heawood signing satisfies $\prod_{f \in F} \psi(x_f) = (-1)^{|V|}$, where $\psi(0)=0, \psi(1)=+1, \psi(2)=-1$ satisfies $\widehat{\psi} = i\sqrt{3}\,\psi$ under the $\mathbb{F}_3$-Fourier transform (completing the open Fourier program posed in E. Yu. Lerner, Nov 2024, `arXiv:2411.15992v1`, p. 11).
   - Poisson summation + grouping by uncolored connected monochromatic regions $P = \{R_1, \dots, R_k\}$ (whose adjacency graph is **always a tree** $\mathcal{T}(P)$ on $S^2$ by the Jordan Curve Theorem) cancels **100% of negative terms** to yield the strictly positive identity:
     $$3\,N_{\text{Heawood}}(T) \;=\; \sum_{P \in \mathcal{P}_{\text{even}}(T)} 2^{|P|-1} \;=\; \sum_{\text{even 2-factors } \mathcal{F} \text{ of } G^*} 2^{c(\mathcal{F})}.$$
   - Thus $T$ is 4-colorable $\iff G^*$ admits an **even 2-factor** (a perfect matching $M$ of $G^*$ whose complementary 2-factor $E(G^*) \setminus M$ has $n_{\text{odd}}(M) = 0$ odd cycles).
4. **Step 4 — Petersen's 1891 Theorem (1-Page Classical Proof, Zero 4CT):**
   Every bridgeless cubic graph $G^*$ **already possesses a perfect matching $M_0$**, hence a 2-factor $E(G^*) \setminus M_0$ with an **even** number $n_{\text{odd}}(M_0) \in \{0, 2, 4, \dots\}$ of odd cycles.
5. **STEP 5 — THE OPEN TARGET TO PROVE (OR FALSIFY!):**
   Recall (Balinski / Chvátal / Naddef–Pulleyblank) that two perfect matchings $M, M'$ are **adjacent vertices on the 1-skeleton of Edmonds' Perfect Matching Polytope $\mathcal{PM}(G^*)$** iff $M \oplus M' = A$ is a **single simple $M$-alternating cycle**.
   Define the lexicographic Lyapunov potential on vertices $M \in \mathcal{PM}(G^*)$:
   $$\Phi(M) \;=\; \bigl(n_{\text{odd}}(M),\;\; d_{\text{odd}}(M)\bigr)$$
   (or $\Psi(M) = (n_{\text{odd}}(M), d_{\text{odd}}(M), |C(M)|)$), where $d_{\text{odd}}(M)$ is the sum over odd cycles of $E(G^*) \setminus M$ of shortest-path distance in $G^*$ to the nearest other odd cycle, and $|C(M)|$ is the total number of 2-factor cycles.

   > **Target Theorem (Step 5 — Polyhedral Zero-Local-Minima Theorem):**
   > Let $G^* = T^*$ be the planar cubic dual of a min-degree-$\ge 5$, 4-connected planar triangulation $T$ on $S^2$, and let $M$ be any perfect matching of $G^*$ with $n_{\text{odd}}(M) > 0$. Then there exists a **single simple $M$-alternating cycle $A$** in $G^*$ such that $\Phi(M \oplus A) < \Phi(M)$ (or $\Psi(M \oplus A) < \Psi(M)$).

---

## 2. Hard Empirical Facts & Known Traps (Do NOT Waste Time Re-Discovering These!)

Read and run the existing scripts in `NewIdeas/moonshot1_heawood_f3/` first (`< 3s` each):
- **Zero Counterexamples Found So Far:**
  - `step5_adversarial_falsifier.py`: Exhaustively checked **100% of all `1,574` perfect matchings (`736` with $n_{\text{odd}} > 0$)** across 6 min-degree-5 planar cubic graphs (`Dodecahedron`, `Errera*`, `MinDeg5_V18..V22`, up to $F^* = 40$): **`736 / 736` (`100%`)** dropped $\Phi(M)$ (and even $n_{\text{odd}}(M)$ directly!) in 1 step. Adversarial hill-climbing on `Goldberg G(2,0)*` ($F^* = 80$) and `MinDeg5_V30..V50` ($F^* = 56..96$) found **`0 / 159` local minima**.
  - `branch1_annulus_dichotomy_probe.py`:
    - When two nearest odd cycles are **adjacent (`min_dist == 1`, `217` states)**: **`217 / 217` (`100%`)** annihilated $n_{\text{odd}}$ using vertices of $C_1 \cup C_2$ plus **at most 1 even cycle** (`65.9%` inside $C_1 \cup C_2$ alone!).
    - When **separated (`min_dist >= 2`, `48` states)**: **`46 / 48` (`95.8%`)** strictly dropped $\Psi$ via a short local cycle of length $\le 8$, and **`2 / 2`** remaining `I-O-I-O` barrel states resolved via a global tunnel cycle!
- **THREE TRAPS ALREADY FALSIFIED (Avoid These Dead Ends!):**
  1. **Trap 1 — $|A|$ CANNOT be bounded by $O(1)$ (`step5_hardest_adversary.py`):** On a long icosahedral barrel `Barrel(L)` ($F^* = 10L$) with polar 5-cycles separated by $L - 1$ concentric 10-cycles whose matched spokes strictly alternate `North, South, North, South`, *no* $M$-alternating cycle touching the North 5-cycle has length $< 4L$. Every alternating walk marches monotonically pole-to-pole and closes at exact length `|A*| = 4L`, dropping $n_{\text{odd}} : 2 \to 0$ in 1 global step. **Your proof MUST allow unbounded simple alternating cycles!**
  2. **Trap 2 — Arbitrary component of $M \oplus M^*$ (`H_strong`) is FALSE (`check_conjecture_5_1_unbounded.py`):** Even if $M^*$ is a valid Tait matching (`n_odd(M^*) = 0`), $M \oplus M^* = A_1 \sqcup \dots \sqcup A_t$ can have $t \ge 2$ components where **no single $A_i$ drops $n_{\text{odd}}$ on its own** (e.g., `Errera`: `[(8,0), (12,0)]`). You cannot prove Step 5 just by taking one component of $M \oplus M^*$ blindly.
  3. **Trap 3 — Non-planar 3-connected cubic graphs FAIL (`K_6` on $\mathbb{R}P^2$ = Petersen snark):** Petersen has `0` decreasing cycles from `(5, 5)`. **Any valid proof of Step 5 MUST explicitly use planarity of $S^2$**—specifically one of:
     - **Jordan Curve / Non-Crossing Annular Bridges** (cycles of $E(G^*) \setminus M$ form a region tree $\mathcal{T}(P)$ and bridges across an annulus preserve cyclic order, unlike Petersen's $\times 2 \pmod 5$ twist);
     - **Primal Bipartite Quadrangulation (`branch4_quadrangulation_bipartition_probe.py`)**: Deleting $M$'s primal edges turns $T$ into a spanning planar quadrangulation $Q_M = T \setminus M$, which is **100% bipartite (`V_black + V_white`) on $S^2$** so every edge of $M$ is `BB` or `WW` (whereas on $K_6$/$\mathbb{R}P^2$, $K_6 \setminus M$ has 6 vertices and 10 edges $> 9$, so it is **never bipartite** by Turán's theorem!);
     - **Kasteleyn Planar Pfaffian Orientation (`branch2_kasteleyn_pfaffian_probe.py`)**: Verified exact identity $3\,N_{\text{Heawood}}(T) = \mathbb{E}_{\sigma \in \{\pm 1\}^E}[\det(K \odot (1 + i\sigma))]$.

---

## 3. Concrete Parallel Attack Assignments for Collaborating Agent(s)

Pick **one (or more)** of these three high-impact missions and push hard—both trying to **prove** it mathematically and trying to **falsify** it computationally:

### Mission Alpha (Pure Graph Theory — Prove the Two-Case Planar Annulus Lemma for Step 5)
Prove Step 5 directly by splitting into the two geometric regimes verified in `branch1_annulus_dichotomy_probe.py`:
1. **Regime A (Separated Odd Cycles, $d_{\text{odd}} \ge 2$):** Let $C_1$ be an innermost odd cycle and $E_1$ the unique adjacent even cycle in $\mathcal{T}(P)$ separating $C_1$ from another odd cycle $C_2$. Label vertices of $E_1$ as `I` (matched inward toward $C_1$'s side), `O` (matched outward toward $C_2$'s side), or `K` (chord of $E_1$). Prove the **Alternating-Transmission Lemma**: *either* two inward-reachable steps turn back on $E_1$ creating a local alternating cycle inside $\text{Inside}(E_1) \cup E_1$ that merges $E_1$ inward (strictly dropping $d_{\text{odd}}$ or $|C|$), *or* alternating walks from $C_1$ transmit through $E_1$ outward by induction all the way to another odd cycle (as in `Barrel(L)`).
2. **Regime B (Adjacent Odd Cycles, $\text{dist}(C_1, C_2) = 1$):** Using **planar non-crossing bridges** across the annulus between $C_1$ and $C_2$ (and planar non-crossing chords in their disks), prove why `C_1 U C_2` (+ at most 1 neighboring even cycle) **always** contains an $M$-alternating cycle that merges `(odd, odd) -> even` or parity-flips `(odd, odd) -> (even, even)`—pinpointing the exact step where Petersen's non-planar cross-cap fails!

### Mission Beta (Primal Quadrangulation `Q_M = T \ M` Bipartition Reformulation)
Translate Step 5 completely into the **bipartite planar quadrangulation $Q_M = (V_B \sqcup V_W, E(T) \setminus M)$** (`branch4_quadrangulation_bipartition_probe.py`):
- In $Q_M$, every matched edge $e \in M$ is a diagonal (`BB` or `WW`) inside one of the $|V| - 2$ quadrilaterals of $Q_M$.
- Flipping an $M$-alternating cycle $A$ is simply **rotating diagonals inside a closed ribbon of quadrilaterals**!
- Work out the exact closed-form combinatorial criterion on `(Q_M, BB/WW diagonals)` for `n_odd(M) == 0`, and test whether switching `BB <-> WW` / rotating quadrilateral ribbons yields a much simpler proof of Step 5 on $Q_M$!

### Mission Gamma (Ruthless Adversarial Falsifier at Scale $V = 50..150$ + Non-Hamiltonian / 4-Cut Edge Cases)
Try to **BREAK** Step 5 (`Phi(M) = (n_odd, d_odd)` and `Psi(M) = (n_odd, d_odd, |C|)`)!
- Test genuine non-Hamiltonian 3-connected planar cubic graphs with **3-edge-cuts** (Tutte's 46-vertex graph, Goldner–Harary duals) AND cyclically 4- vs. 5-edge-connected graphs (Barnette–Bosák–Lederberg 38-vertex non-Hamiltonian cyclically 4-connected cubic graph, Georges' cyclically 5-connected non-Hamiltonian cubic graph, twisted fullerene nanotubes) using SAT / integer programming / simulated annealing to search for ANY perfect matching $M$ with $n_{\text{odd}}(M) > 0$ where **every** simple $M$-alternating cycle $A$ satisfies $\Phi(M \oplus A) \ge \Phi(M)$.
- *Either* finding a single planar trap (which tells us immediately how to sharpen $\Phi(M)$!) *or* proving via SAT/IP that small annular patches have zero traps is a massive win.
