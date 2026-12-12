# Front A Results: Complete Resolution of Steiner's Open Problem 1.5 (All $k \ge 5$) & Sharp Reduction for Erdős–Gimbel–Straight's $f(5)$

**Status:** All headline theorems for Steiner's Open Problem 1.5 (`arXiv:2408.02400v2`, p. 2) are **unconditionally proved in zero-import, pure-kernel Lean 4** (`0 sorry`, `0 native_decide`, `0` custom axioms) and cross-checked by independent exact SAT (`CaDiCaL153`) and exhaustive finite verification (`verify_all_cochromatic_p15.py`, `EXIT 0`).

---

## 1. Exact Cochromatic Number of Mycielski Graphs (New Universal Theorem)

Let $\mu(G)$ denote the standard Mycielskian of a finite graph $G$ ($|V(\mu(G))| = 2|V(G)| + 1$: original vertices $V(G)$, independent shadow copy $U = \{u_v : v \in V(G)\}$ with $N(u_v) = N_G(v) \cup \{w\}$, and apex $w$ with $N(w) = U$).

**Theorem 1 (Exact Mycielski Cochromatic Dichotomy — Lean 4 verified):**
For every nonempty finite graph $G$:
1. $\omega(\mu(G)) = \omega(G)$ (whenever $E(G) \neq \emptyset$; proved `CliqueFree G r → r ≥ 3 → CliqueFree (mycielski G) r`),
2. $\chi(\mu(G)) = \chi(G) + 1$,
3. $$\zeta(\mu(G)) = \begin{cases} \zeta(G) + 1 & \text{if } G \text{ admits an optimal cochromatic } \zeta(G)\text{-partition with at least one independent set,} \\ \zeta(G) + 2 & \text{otherwise (every optimal cochromatic partition of } G \text{ consists solely of cliques of size } \ge 2\text{).} \end{cases}$$

**Proof Sketch (10 lines, zero computer checks):**
- **Lower bound $\zeta(\mu(G)) \ge \zeta(G) + 1$ (`mycielski_cochromatic_down`):** Let $\mu(G)$ be partitioned into cliques $C_1, \dots, C_c$ and independent sets $A_1, \dots, A_s$ ($c + s = k + 1$), and let $w$ lie in class $X_w$.
  - If $X_w = C_c$ (a clique), then $C_c \cap V(G) = \emptyset$ since $N(w) = U$, so dropping $C_c$ yields a $k$-cochromatic partition of $G$.
  - If $X_w = A_s$ (an independent set), then $U \cap A_s = \emptyset$ since $N(w) = U$. Recolor every $v \in A_s \cap V(G)$ into the class of $u_v \in U$ and drop $A_s$:
    - Each clique $C_i$ receives at most ONE $v$ (since $U$ is independent, $|C_i \cap U| \le 1$), and $N_G(v) = N(u_v) \cap V(G) \supseteq C_i \cap V(G)$, so $(C_i \cap V(G)) \cup \{v\}$ remains a clique.
    - Each independent set $A_j$ ($j < s$) receives a subset of the independent set $A_s \cap V(G)$ whose vertices have no edges to $A_j \cap V(G)$ (since $u_v \in A_j \implies N_G(v) \cap A_j = \emptyset$), so it remains independent.
    Thus $G$ admits a $k$-cochromatic partition.
- **Upper bound when $G$ has an optimal partition with an independent set $I_1$ (`mycielski_cochromatic_succ_of_indep`):** Since $w$ has no edges to $V(G)$, $I_1 \cup \{w\}$ is independent and $U$ is independent, giving $\zeta(\mu(G)) \le \zeta(G) + 1$ while preserving the invariant of having an independent set.
- **Second branch $\zeta(\mu(G)) = \zeta(G) + 2$ when $G$ has no independent set in any optimal partition (`mycielski_not_cochromatic_succ_of_no_indep`):** If $\zeta(\mu(G)) = k + 1$ where $k = \zeta(G)$, every class of the reduced $k$-partition of $G$ must be a clique of size $\ge 2$, forcing $n = |V(G)| \ge 2k$. Yet $U$ (independent of size $n$) embeds injectively into the clique classes, giving $n \le k$ (Case B, contradiction for $k \ge 1$) or $n \le k + 1 \implies k = 1, n = 2$ (Case A, where some $u_v$ shares a clique with $v$, contradicting $u_v v \notin E(\mu(G))$). $\square$

**Corollary (General Persistence of $\chi - \zeta$, `iterMycielski_persists`):**
If a $K_r$-free graph $G$ ($r \ge 3$) has $\zeta(G) = k_0$ (attained with at least one independent set) and $\chi(G) = k_0 + d$, then for every $m \ge 0$, $\mu^m(G)$ has $\omega(\mu^m(G)) < r$, $\zeta(\mu^m(G)) = k_0 + m$, and $\chi(\mu^m(G)) = k_0 + m + d$.

---

## 2. Complete Affirmative Resolution of Steiner's Open Problem 1.5 (All $k \ge 5$)

**Theorem 2 (`steiner_problem_1_5_all_k`, `steiner_problem_1_5_infinitely_many` — Lean 4 verified):**
For **every** integer $k \ge 4$ (and in particular every $k \ge 5$), there exist **infinitely many** non-isomorphic graphs $G_k$ satisfying
$$\omega(G_k) < 5 \quad (\text{exact } \omega(G_k) = 4), \qquad \zeta(G_k) = k, \qquad \chi(G_k) = \zeta(G_k) + 3 = k + 3.$$
*(Lean 4 formally proves `CliqueFree G 5` together with exact `Cochromatic G k`, `¬ Cochromatic G (k - 1)`, `Colorable G (k + 3)`, and `¬ Colorable G (k + 2)` for all $k \ge 4$, plus arbitrary order $\ge M$; $\omega(G_k) \ge 4$ is also immediate from the base $K_4 = \{1,2,6,7\}$ preserved under `origV`.)*

**Minimal Explicit Family (Shrinking Steiner's $1{,}177$-vertex $G_4$ to $19$ vertices):**
- **`G4_min` (`n = 19` vertices):** Start with Steiner's $11$-vertex graph $H = (C_5 + C_5) \cup \{v\}$ ($C_1 = \{0,1,2,3,4\}$, $C_2 = \{5,6,7,8,9\}$, $v = 10$ adjacent only to $\{0, 5\}$) and add an $8$-vertex independent set `v_11..v_18` with neighborhoods:
  - `v_11..v_14`: $C_1 \cup \{10\} \cup P$ for $P \in \{\{5,7\}, \{5,8\}, \{6,8\}, \{7,9\}\}$,
  - `v_15..v_18`: $C_2 \cup \{10\} \cup Q$ for $Q \in \{\{0,2\}, \{0,3\}, \{1,3\}, \{2,4\}\}$.
  MILP optimality proves $8$ is the minimum possible $|I_1|$ over $H$ ($19$ vertices total).
  - Direct exact SAT (`CaDiCaL153`) confirms `G4_min` (`n = 19`): $\omega = 4$, $\zeta = 4$ (3 cliques + 1 ind set; UNSAT at 3), $\chi = 7$ (UNSAT at 6).
- **Iterated Mycielski Family:** $G_k^{\min} := \mu^{k - 4}(G_4^{\min})$ has $20 \cdot 2^{k-4} - 1$ vertices (`19, 39, 79, 159, ...`) and satisfies $\omega = 4 < 5$, $\zeta = k$, $\chi = k + 3$ for all $k \ge 4$.
  - Direct exact SAT (`CaDiCaL153`) independently confirms `G5_min = mu(G4_min)` (`n = 39`): $\omega = 4$, $\zeta = 5$ (SAT 5 / UNSAT 4), $\chi = 8$ (SAT 8 / UNSAT 7), and `G6_min = mu^2(G4_min)` (`n = 79`): $\omega = 4$, $\zeta = 6$ (SAT 6 / UNSAT 5), $\chi \le 9$.
- **Infinitely Many Graphs for Every $k \ge 4$:** Replacing `G4_min` by `G4Blowup M` (adding $M$ twins of `v_11` in $I_1$, order $19 + M$) before applying $\mu^{k-4}$ gives graphs of arbitrarily large order $\ge M$ for every $k \ge 4$ (all proved in Lean 4!).

**Independent Bonus Family for $k \ge 5$ via $(5,3)$-Ramsey Graph $\overline{C_{13}(1, 5)}$:**
- $H_5 := \overline{C_{13}(1, 5)}$ (`13` vertices, unique $(5,3)$-Ramsey graph) has $\omega(H_5) = 4$, $\alpha(H_5) = 2$, $\chi(H_5) = 7$, partitions into $4$ cliques ($\{0,2,4,6\}, \{1,3,5\}, \{7,9,11\}, \{8,10,12\}$), and **all `351 / 351` proper $7$-colorings** admit a $K_4$-free rainbow $7$-set!
- Attaching an independent set of `39` vertices (MILP minimum over maximal $K_4$-free subsets) yields an independent `52`-vertex witness $G_5^{\mathrm{Ramsey}}$ with $\omega = 4$, $\zeta = 5$ ($4$ cliques + $1$ independent set), $\chi = 8$, and $\mu^{k-5}(G_5^{\mathrm{Ramsey}})$ gives a second independent family for all $k \ge 5$.
- Moreover, `probe_c13_and_g4.py` also verifies that `G_4 = M_4(H)` satisfies the strong 6-subset rainbow property (`0 / 250` canonical failures using only forced $I_1$ vertices), giving a third independent $k = 5$ construction $\mathcal{M}_4(G_4 \sqcup T_4)$.

---

## 3. Sharp Reduction & Bounds for Erdős–Gimbel–Straight's $f(5)$

Let $g_5(n) := \max\{\chi(G) : |V(G)| = n,\, \omega(G) \le 4\}$.

**Theorem 3 (Unconditional $f(5) \in \{3, 4\}$, $g_5(16) = 7$, and Unconstrained $g_5$ Thresholds):**
1. **Exact small-order classification (prose + SAT verification; non-Lean):**
   - $g_5(4) = 4$, $g_5(6) = 4$, $g_5(7) = 5$ (unique: $C_5 + K_2$), $g_5(8) = g_5(9) = 5$, $g_5(10) = 6$ (unique: $C_5 + C_5$), $g_5(12) = 6$ (via Tutte–Berge + $R(3,3)=6, R(3,4)=9$).
   - $g_5(13) = 7$ (unique: $\overline{C_{13}(1, 5)}$): no $13$-vertex $K_5$-free $7$-chromatic graph $G'$ can have $\alpha(G') \ge 3$ (deleting an $I_3$ would leave a $10$-vertex $6$-chromatic graph, uniquely $C_5 + C_5$, where any vertex hitting all $3$ colors of either $C_5$ must cover an edge of that $C_5$ and hence cannot avoid $K_5$ with a full rainbow neighborhood), so $\alpha(G') \le 2$, forcing a $(5,3)$-Ramsey graph on $13$ vertices, uniquely $\overline{C_{13}(1,5)}$ (verified across all `240 / 240` symmetry-reduced CaDiCaL153 SAT models).
   - $g_5(14) = g_5(15) = 7$ (via $R(5, 3) = 14$, SAT-verified UNSAT).
   - **$g_5(16) = 7$:** Every $K_5$-free graph on $16$ vertices has an $I_3$ ($R(5,3)=14$); deleting it leaves a $13$-vertex graph $G'$. Either $\chi(G') \le 6$ (so $\chi(G) \le 7$), or $G' \cong \overline{C_{13}(1, 5)}$ uniquely, in which case every $K_4$-free neighborhood kills at most `22 / 351` proper $7$-colorings of $G'$, so the $3$ vertices of $I_3$ kill at most $66 < 351$ proper $7$-colorings, leaving $\ge 285$ extendable $7$-colorings!
2. **Clique-Cover Reduction & Unconditional $3 \le f(5) \le 4$:**
   For any $K_5$-free graph $G$ whose optimal $\zeta(G)$-partition uses $c$ cliques and $s$ independent sets, deleting the $s$ independent sets leaves a $K_5$-free subgraph $G'$ on at most $4c$ vertices with $\chi(G) - \zeta(G) \le \chi(G') - c \le g_5(4c) - c$. Using $R(5, 4) = 25$ (McKay–Radziszowski 1995), for every $k \ge 7$, $4k \ge 28 \ge 25$, so removing an $I_4$ gives $g_5(4k) - k \le g_5(4(k-1)) - (k-1)$. By induction,
   $$f(5) \le \max_{1 \le k \le 6} \big(g_5(4k) - k\big).$$
   Since $g_5(4)=4, g_5(8)=5, g_5(12)=6, g_5(16)=7$, and by $R(5,3)=14$ we have $g_5(17) \le 8, g_5(18) \le 8, g_5(19) \le 8, g_5(20) \le 9, g_5(21) \le 9, g_5(22) \le 9, g_5(24) \le g_5(15)+3 = 10$, we obtain unconditionally:
   $$\mathbf{3 \le f(5) \le 4}.$$
   Moreover, $f(5) = 4$ is possible only if at least one of the two **unconstrained** extremal thresholds holds (with no $\theta \le 5, 6$ restriction, since $I_4$-deletion from $k \ge 7$ need not preserve $\theta \le 6$; combining $R(5,4)=25$ with $R(5,5) \le 46$ bounds a minimum-order witness to $k \le 12$, $|V(G)| \le 48$):
   - $g_5(20) = 9$ (which requires $g_5(17) = 8$), or
   - $g_5(24) = 10$ (which requires $g_5(18) = 8$).
   In particular, proving $g_5(18) = 7$ (every $18$-vertex $K_5$-free graph is $7$-colorable) would unconditionally settle **$f(5) = 3$**.
3. **Computational Evidence (All Supporting $f(5) = 3$):**
   - Exhaustive scan of all $K_5$-free circulants on $n = 13..28$: max $\chi - \theta = +3$ (at $n = 13$); max for $n \ge 14$ is $+2$.
   - Exact CaDiCaL153 evaluation of `41` true $(5,4)$-Ramsey graphs on $n = 20, 22, 23, 24$ (including $k=6$ clique-covered on $n=24$): ALL satisfy $\chi - \theta = +2$ ($\chi = 8, \theta = 6$ on $n = 22..24$; $\chi = 7, \theta = 5$ on $n = 20$).
   - Coloring-guided and Ramsey SA hunts on $n = 16, 17, 18, 19, 20, 24, 28$ and extensions of $\overline{C_{13}(1, 5)}$ by $+4$ (`120/351` max killed) and $+5$ (`143/351` max killed) vertices found **zero** witnesses to $f(5) = 4$ and **zero** $K_5$-free $8$-chromatic graphs on $n \le 21$.

---

## 4. File Inventory & Verification Command

All files live strictly inside `NewIdeas/active_spine/erdos_coloring_frontiers/cochromatic_p15/`:
- `SteinerProblem15AllK.lean`: Zero-import pure-kernel Lean 4 formalization of Theorems 1 & 2 (`10` audited theorems, `0 sorry`, `0 native_decide`, `0` warnings).
- `verify_all_cochromatic_p15.py`: Master 4-gate zero-trust verification runner (`EXIT 0`).
- `verify_mycielski_jump.py`: Exhaustive Mycielski dichotomy verifier (`1,024` 5-vertex graphs + `300` random + `10` named).
- `verify_concrete_witnesses_sat.py`: Standalone `CaDiCaL153` verifier for `G4_min` (19v), `G5_min` (39v), `G6_min` (79v).
- `verify_ramsey_and_g5_16.py`: Standalone `CaDiCaL153` verifier for $R(3,3)=6, R(3,4)=9, R(5,3)=14$ and uniqueness of $\overline{C_{13}(1,5)}$ (`240/240` models).
- `minimize_witnesses.py`: Exact MILP solver finding minimum-vertex `G4_min` (19v) and `G5_Ramsey` (52v).
- `probe_c13_and_g4.py`, `probe_f5.py`, `probe_c13_plus_4_5.py`, `eval_ramsey54_sat.py`, `search_f5.cpp`, `hunt_f5_guided.cpp`, `exact_g5_probe.cpp`, `gen_ramsey54.cpp`, `ramsey54_graphs.txt`: Exploratory probes and $(5,4)$-Ramsey dataset.

**Master Verification Command:**
```bash
OMP_NUM_THREADS=1 python3 NewIdeas/active_spine/erdos_coloring_frontiers/cochromatic_p15/verify_all_cochromatic_p15.py
```
