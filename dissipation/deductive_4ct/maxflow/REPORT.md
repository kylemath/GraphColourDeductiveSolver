# Deductive Idea 1 — Global Max-Flow & Discrete Gauss-Bonnet Isoperimetric Law ($R \to 1$)

**Directory:** `/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/`  
**Artifacts:**
- Solver, pocket/torus generators, exact rational Dinic + LP dual certifiers, and negative controls: [analyze_maxflow_isoperimetric.py](file:///Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/analyze_maxflow_isoperimetric.py)
- Certified numerical & exact-rational output JSON: [maxflow_results.json](file:///Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/maxflow_results.json)
- Mirror-closed $k=1$ degree-only rule test (`NC2`): [nc2_degree_only_rules.txt](file:///Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/nc2_degree_only_rules.txt)

---

## Executive Summary & Candid Deductive Verdict

In local `Window2Ball` discharging on the `588`-configuration unavoidable frontier ([active_588.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt)), rule tables expand to `415..604` raw 41-slot parts (`366..375` after enantiopure symmetry compression) because a 2-hop local rule cannot coordinate capacity across multi-hub `5 -> 6 -> 7 -> 7` inflection corridors without topology-specific context splits.

We investigated replacing the entire 41-slot rule table with **one global capacitated network flow** (in RSST scale $M=10$, where initial charge is $10(6 - \deg v)$: $+10$ per $\deg 5$ source, $0$ at $\deg 6$ relays, and sink demand $10(\deg v - 6)$ at $\deg \ge 7$ vertices) governed by the Max-Flow / Min-Cut discrete Gauss-Bonnet inequality:
$$\forall S \subseteq V(G), \qquad \Phi_c(S) := \sum_{v \in S} 10(6 - \deg v) - \sum_{(u,w) \in \partial^+ S} c(u, w) \le 0.$$

Our investigation yields **two sharp, complementary theorems** — a **dramatic positive collapse of rule complexity ($R: 604 \to 1..3$) on all `active_588`-free open patches, corridors, and $\Delta \le 12$ closed zero-Euler tori**, paired with an **exact topological obstruction explaining why unbounded-hop ($k = \infty$) global flow cannot stand alone on closed genus-0 spheres $S^2$**:

1. **Positive Multi-Hop Routing & Exact Jordan-Cut Stratification ($R = 1..3$, Zero 41-Slot Context):**
   - Allowing conservation/relay routing at hop radius $k \ge 2$ (`k = 3` at the tight `{5,6,7}` boundary $c_0 = 10/3$) **completely eliminates the local 2-ball `5-6-7-7` corridor rule explosion**. Across all `110,087` `{5,6,7}` `R7` 2-balls in [world_567_7_std.pkl](file:///Users/fulkanjou/GraphColour/dissipation/w16/data/world_567_7_std.pkl), stitched multi-hub `LR` corridors (`P1`), adversarial `active_588`-free pockets built around dropped RSST configs (`id=19, 114, 93` in `RSST 633 \ active_588`, `P2..P4`), arbitrary-size `{5, 8}` bridge-trees (`Pocket_58_tree_t5`), and a **new infinite family of closed zero-Euler `RSST-633`-free `{5, 12}` Truncated-Honeycomb Tori** (`Torus_5_12`), global flow achieves **exact `0.0` deficiency** using:
     - **$R = 1$** uniform capacity $c_0 = 5.0$ (exact `[5,5,5,5]`-free threshold for pure-source sets $S \subseteq V_5$, extended to general $S \subseteq V$ on `active_588`-free open patches and $\Delta \le 12$ zero-Euler tori by the 5-config pure-`{5,6}` killer set `{1, 3, 6, 18, 20}`; with $c_0^* = 10/3 = 3.3333$ on all `active_588`-free pure `{5,6,7}` patches!),
     - **$R = 2$** non-upward capacity $c(5, \ge 6) = 5,\; c(\ge 6, \ge 6) = 3,\; c(*, 5) = 0$, or
     - **$R = 3$** strict-downhill DAG capacity $c(5,6)=4,\; c(5,7+)=5,\; c(6,7+)=4$ (with $c(6,6)=c(7,7)=0$).
   - By contrast, restricting to **$k = 1$** fails both in deterministic local degree-only discharging on `world_567` (exact LP minimax excess $t^* = \mathbf{30/7 = 4.285714}$ in scale 10; `fast_compress` rejects mirror-closed degree-only rules on `20,084` leaves, `NC2`) and in $k=1$ capacitated flow on the `active_588`-free pockets `P2, P3, P4` (deficiencies `10.0, 10.0, 15.0` even at $c_0 = 5.0$).

2. **Exact Closed-$S^2$ Global Obstruction (Candid Negative Deductive Result):**
   - On **any** closed planar triangulation $G$ of the sphere $S^2$, Euler's formula $|E| = 3|V| - 6$ forces total curvature
     $$\sum_{v \in V(G)} 10(6 - \deg v) = +120 > 0, \qquad \partial^+ V(G) = \emptyset \implies \Phi_c(V(G)) = +120 > 0$$
     for **every** edge capacity function $c \ge 0$ (`MaxFlow <= TotalSinkDemand = TotalSourceSupply - 120`).
   - Worse, because $\Phi_c$ is **submodular rather than additive** across complementary hemispheres,
     $$\Phi_c(A) + \Phi_c(V \setminus A) = 120 - \mathrm{cap}_c(\partial^+ A) - \mathrm{cap}_c(\partial^- A),$$
     open-patch / hemisphere feasibility ($\Phi_c(A) \le 0$ and $\Phi_c(V \setminus A) \le 0$ whenever mutual equatorial cut capacity is $\ge 120$, e.g. $\Phi_6(H_{\text{north}}) = \Phi_6(H_{\text{south}}) = 0$ on `S12` while $\Phi_6(V) = +120$) **cannot glue additively** to $\Phi_c(V) \le 0$. (Note too that because `RSST 633` and `active_588` are unavoidable on closed $\delta \ge 5$ spheres, no closed $\delta \ge 5$ sphere avoids them globally.)
   - Conversely, trying to salvage a global cut criterion on $S^2$ by asking only that *proper* subsets satisfy $\Phi_c(S) \le 0$ for an unconstrained $c$ is **vacuously satisfied on every triangulation including the `Icosahedron`** (`S12`, `12` deg-5 vertices, `hits=[0]`) at $c = 1000$, where $\max_{\emptyset \subsetneq S \subsetneq V} \Phi_c(S) = -4890.0 < 0$ while $\Phi_c(V) = +120.0$ (`NC4`).
   - **Conclusion:** Unbounded-hop ($k = \infty$) global max-flow **cannot** serve as a standalone deductive 4CT unavoidability proof on closed $S^2$. Any valid discharging contradiction against $\sum_{v \in V} (6 - \deg v) = +12$ must bound the conservation horizon $k < \infty$ (or fix an antisymmetric edge potential $f(u,v) = -f(v,u)$ summing to $0$ on $G$) so vertex balances sum locally across $S^2$ — and once $k$ is bounded, the problem reduces back to a finite $k$-ball LP (`k=1` fails with $t^* = 30/7$; `k=2` needs `366..604` rules; `k=3` still leaves positive excess on `{5,6,7}` per [swarm_3ball/theory/REPORT.md](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/theory/REPORT.md)).

---

## 1. Exact Discrete Gauss-Bonnet Law & Five Sharp Jordan-Cut Regimes

### 1.1 Combinatorial Gauss-Bonnet Identity for Vertex Subsets
Let $G = (V, E)$ be any triangulation of an orientable surface (or interior of a triangulated disk). For any vertex subset $S \subseteq V$ inducing $G[S] = (S, E_S)$ with outgoing cut $\partial^+ S = \{(u, w) : u \in S,\; w \notin S\}$, summing vertex degrees gives $\sum_{v \in S} \deg_G(v) = 2|E_S| + |\partial^+ S|$. Substituting into the discrete curvature $K(S) := \sum_{v \in S}(6 - \deg_G(v))$ yields the **exact discrete Gauss-Bonnet identity**:
$$K(S) = 2\bigl(3|V_S| - |E_S|\bigr) - |\partial^+ S|.$$

When $G[S]$ is a chordless planar configuration interior bounded by a simple ring of length $r$ ($|V_{\text{tot}}| = |V_S| + r$, internal triangulation Euler relation $|E_S| + |\partial^+ S| + r = 3(|V_S| + r) - 6$ minus exterior face triangles $r - 3$), this simplifies to the classical ring-surplus identity:
$$|\partial^+ S| = K(S) + 2r - 6 \quad \Longleftrightarrow \quad \mathcal{I}(S) := \frac{K(S)}{|\partial^+ S|} = \frac{K(S)}{K(S) + 2r - 6}.$$

Under uniform directed edge capacity $c(u, w) = c_0$ (in RSST $M=10$ units), a cut $S$ is feasible iff $10 K(S) \le c_0 |\partial^+ S|$, so the critical uniform capacity threshold is $c_0^* = 10 \sup_S \mathcal{I}(S)$.

### 1.2 Complete Stratification of $\sup_S \mathcal{I}(S)$ Across Five Regimes

Using exact polynomial-time Dinkelbach fractional programming coupled with exact `fractions.Fraction` Dinic `s-t` min-cut (`exact_max_isoperimetric_subset` in [analyze_maxflow_isoperimetric.py](file:///Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/analyze_maxflow_isoperimetric.py#L1018-L1087)), together with analytical obstruction proofs and explicit surface constructions, we certified all five sharp regimes in `task3_gauss_bonnet_and_jordan_cuts` of [maxflow_results.json](file:///Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/maxflow_results.json#L596-L821):

| Regime | Domain / Degree & Unavoidable Constraints | Exact $\sup_S \frac{K(S)}{\|\partial^+ S\|}$ | Exact $c_0^*$ ($M=10$) | Tight Witness Pocket $S$ (`hits_633`, `hits_588`) |
| :--- | :--- | :---: | :---: | :--- |
| **I(a)** | Single `R7` 2-ball interior (`110,087` hubs in `world_567`), all $\partial^+ S$ | **`3/11`** (`0.272727`) | **`30/11`** (`2.7273`) | 3 consecutive `5`-spokes (`mask=14`) on `w7=(5,5,5,6,6,6,7)`, `s7=(5,7,7,6,6,6,7)`: $K=3, \|\partial^+ S\|=11$ |
| **I(b)** | Single `R7` 2-ball interior, non-5 / strict-downhill exits ($c(*,5)=0$) | **`1/2`** (`0.500000`) | **`5`** (`5.0000`) | Single `deg 5` spoke (`mask=4`) with link `(5,5,7,5,7)`: $K=1, \|\partial_{\ge 6}^+ S\|=2$ (`0` zero-exit pockets) |
| **II** | Multi-hub pure `{5, 6, 7}` pockets (`RSST-633`-free **or** `active_588`-free) | **`1/3`** (`0.333333`) | **`10/3`** (`3.3333`) | Single `(5,5,5)` triangle in `7`-sea: $\|V_S\|=3, \|E_S\|=3, K=3, \|\partial^+ S\|=9$ (`[]`, `[]`) |
| **III** | Bounded-degree `{5..11}` disk & annular pockets (`RSST-633`-free) | **`3/7`** (`0.428571`) | **`30/7`** (`4.2857`) | $t$-triangle `(5,5,5)` bridge-tree in `8`-sea: $\frac{3t}{7t+2} \nearrow \frac{3}{7}$; exact `18/42 = 3/7` on 6-triangle annulus around `deg 12` (`[]`, `[]`) |
| **IV** | `{5, 12+}` open pockets (`active_588`-free) & $\Delta \le 12$ **closed zero-Euler tori** | **`1/2`** (`0.500000`) | **`5`** (`5.0000`) | `Torus_5_12` ($N=7L^2$, $L=3,5,8$), $S = V_5$: $\|V_S\|=6L^2, \|E_S\|=9L^2, K=6L^2, \|\partial^+ S\|=12L^2$ (`[]`, `[]`) |
| **V** | Closed genus-0 sphere $S^2$ ($\chi=2$): Euler $V(G)$ & hemisphere submodularity | **`+\infty`** (`12 / 0`) | **`+\infty`** | $S = V(G)$ ($K=12, \|\partial^+ V\|=0$, south-pole cap hits `[0,1,119,156]`); $\Phi_6(H_N)=\Phi_6(H_S)=0$ vs $\Phi_6(V)=+120$ on `S12` |

### 1.3 Deductive Proofs of the Sharp Thresholds

1. **Why Pure `{5, 6, 7}` Pockets Stop at Exactly `1/3` (`Regime II`, Including General $S \subseteq V_5 \cup V_6 \cup V_7$):**  
   A single `(5,5,5)` triangle in a `7`-sea achieves $K(S)/|\partial^+ S| = 3/9 = 1/3$ (`Pure_{5,6,7}_triangle_(5,5,5)`). Adding a fourth `deg 5` vertex adjacent to two vertices of the triangle creates a `(5,5,5,5)` diamond (`id=0`, `[5,5,5,5]`), jumping the ratio to $4/10 = 2/5$ (`NC1`).
   - **Pure-source subsets $S \subseteq V_5$:** Two `(5,5,5)` triangles cannot share an edge (`id=0`), nor can they be joined by a `(5, 5)` bridge edge $uv$: in a triangulation, both common neighbors $x, y$ of $uv$ see two `5`s from triangle 1 and two `5`s from triangle 2 (**4 consecutive `deg 5` neighbors**), which is killed in `{5, 6, 7}` at $\deg x = 5$ by `id=0` ($m=4$), at $\deg x = 6$ by `id=1` (`[6; 5,5,5]`, $m=4$), and at $\deg x = 7$ by `id=23` (`[7; 5,5,5,5]`, $m=5$). Any connected `id=0`-free component of $V_5$ with $t \le 1$ triangles and $p \ge 0$ non-triangle vertices has $|V_S| = 3t + p$ and $|E_S| \le 3t + p - (1 - t)$, giving $3K(S) - |\partial^+ S| = 2(|E_S| - |V_S|) \le 0$.
   - **Closing $\deg 6, 7 \in S$:** Adding a $\deg 6$ vertex $w$ to $S$ changes $3K(S) - |\partial^+ S|$ by $\Delta_w = 0 - (6 - 2\deg_{G[S]}(w)) = 2\deg_{G[S]}(w) - 6$ (and adding a $\deg 7$ vertex $z$ gives $\Delta_z = 2\deg_{G[S]}(z) - 10$), so any $w \in V_6$ with $\deg_{G[S]}(w) \le 3$ (or $z \in V_7$ with $\deg_{G[S]}(z) \le 5$) has $\Delta \le 0$. When $\deg_{G[S]}(w) = 4$ on a $\deg 6$ hinge $w$ with cyclic link `(5,5,7,5,5,7)` ($\Delta_w = +2$): hinging two `(5,5,5)` triangles at $w$ (`|V_S|=7, |E_S|=10 \implies 6/16 = 3/8 > 1/3`) is literally `id=2` ($m=7$); replacing one triangle with a `(5, 5)` edge `(x_1, x_2)` (`|V_S|=6, |E_S|=8 \implies 5/15 = 1/3`) only ties `1/3`; and chaining a second $\deg 6$ hinge $w'$ across `(x_1, x_2)` (`|V_S|=10, |E_S|=15 \implies 8/22 = 4/11 > 1/3`) forces $x_1$'s remaining two neighbors to avoid `5` (`id=1`) and `6` (`id=3`, `[6,5,6,5]`), forcing both to be `7`s and forming `id=140` (`[7,5,6,5,7,6,5] \in active_588`). Combined with the 5-config pure-`{5,6}` wheel killer set `{1, 3, 6, 18, 20}` and 7-config `deg 7` killer set `{23, 25, 32, 35, 46, 75, 99}` (all inside `active_588`), **both `RSST-633`-free and `active_588`-free pure `{5,6,7}` pockets share the exact supremum `1/3` ($c_0^* = 10/3$)**.

2. **Why `{5, 8}` Bridge-Trees Reach `3/7` (`Regime III`) — and Why Closed `{5, 8}` Tori Cannot Avoid `RSST 633`:**  
   At $\deg x = 8$, RSST's smallest consecutive-`5` fan configuration is `id=323` (`[8; 5,5,5,5,5]`, **5** consecutive `5`s), so **4 consecutive `5`s around an `8` are legal**! Bridging $t$ disjoint `(5,5,5)` triangles by $t-1$ edges inside an `8`-sea (`build_tree_of_5_triangles_sphere(t, sea_deg=8)`, which embeds an `RSST-633`-free open pocket `near_t` inside a south-pole-capped sphere) produces an `RSST-633`-free open region `near_t` for every $t \ge 1$ with:
   $$|V_S| = 3t, \quad |E_S| = 3t + (t-1) = 4t - 1, \quad K(S) = 3t, \quad |\partial^+ S| = 2(3(3t) - (4t-1)) - 3t = 7t + 2,$$
   certified explicitly for $t = 1..6$ (`1/3, 3/8, 9/23, 2/5, 15/37, 9/22`, all with `hits_633 = []`) and achieving **`18/42 = 3/7` at finite size** on `Annular_6_five_triangles_around_12` ($|V_S|=18, |E_S|=24, 3|V_S|-|E_S|=30, K=18, |\partial^+ S|=42$, `hits_633 = []`; note that wrapping 4 or 5 triangles around a central `8` or `10` is killed by `id=323..325` and `id=621`, while filling the central `12` in `Annular_6` lowers $18/42 \to 12/30 = 2/5$).  
   *(Bonus explanation of W16's negative torus search:* on a closed `{5, 8}` torus, Euler forces $|V_5| = 2|V_8|$; if every `5` has $\le 2$ five-neighbors as in strip tori, each `8` averages $\ge 6$ total `5`-neighbors, hitting `id=324`!)*

3. **Exact `1/2` Bound: Pure-Source `id=0`-Free Theorem, Role of Pure-`{5,6}` Killers `{1,3,6,18,20}`, & Closed `{5, 12}` Tori (`Regime IV`):**  
   - **Pure-Source Bound ($S \subseteq V_5$) on `id=0`-Free Graphs:** *In any triangulation $G$ avoiding `id=0` (`[5,5,5,5]`), every nonempty pure-source subset $S \subseteq V_5$ satisfies $\mathcal{I}(S) \le 1/2$ ($c_0^* \le 5.0$).*  
     *Proof:* If any $v \in S \subseteq V_5$ had $\deg_{G[S]}(v) \ge 4$, 4 of its 5 cyclic neighbors would lie in $V_5$, forcing 3 consecutive degree-5 neighbors and inducing a `(5,5,5,5)` diamond (`id=0`). Thus $\deg_{G[S]}(v) \le 3$ for all $v \in S$, giving $|\partial^+ S| = \sum_{v \in S}(5 - \deg_{G[S]}(v)) \ge 2|S| = 2K(S) \implies \mathcal{I}(S) \le 1/2$.
   - **Why General $S \subseteq V$ ($\deg 6 \in S$) Requires `active_588`'s Pure-`{5,6}` Killers `{1, 3, 6, 18, 20}`:**  
     Avoiding `id=0` **alone** does *not* bound $\mathcal{I}(S) \le 1/2$ once $\deg 6$ collars enter $S$:
     - *Open `id=0`-free planar disk counterexample (`NC1`):* Embedding the 35-vertex `{5,6}` core of Goldberg `S42` (`10` fives + `25` sixes; $V_5$ is independent so `id=0` hits `= []`, while `hits_588 = [6]`) inside a `12`-sea yields $K(S) = 10, |\partial^+ S| = 16 \implies \mathcal{I}(S) = \mathbf{5/8 = 0.625 > 1/2}$ (`R1_uniform_5p00` deficiency $= +20.0$; repeated Loop subdivisions send $\mathcal{I}(S) \to \infty$).
     - *Closed `id=0`-free zero-Euler torus counterexample:* Loop-subdividing a zero-Euler torus containing a sink $z$ of degree $D > 12$ gives an `id=0`-free ($\chi=0$) torus where the complement cut $V \setminus \{z\}$ has $K(V \setminus \{z\}) = D - 6$ and $|\partial^+(V \setminus \{z\})| = D \implies \mathcal{I}(V \setminus \{z\}) = \mathbf{1 - 6/D > 1/2}$ (e.g., $D = 16 \implies 5/8 = 0.625$).  
     In **`active_588`-free** graphs, the 5-config pure-`{5,6}` killer set `{1, 3, 6, 18, 20}` kills every pure-`{5,6}` 1-wheel around a $\deg 6$ hub with $\ge 1$ five, blocking `{5,6}` collar concentration and extending $\mathcal{I}(S) \le 1/2$ to all subsets $S \subseteq V$ on `active_588`-free open patches (where adding any vertex $z$ of degree $D \ge 13$ to $S$ strictly decreases $2K(S) - |\partial^+ S|$ by $\Delta_z = 12 - 3D + 2\deg_{G[S]}(z) \le 12 - D \le -1 < 0$) and on all $\Delta \le 12$ `active_588`-free closed zero-Euler tori. *(Note: on a pure `{5, D}` `id=0`-free closed torus, Euler $|V_5| = (D-6)|V_D|$ and $2|V_5| \le E(V_5, V_D) \le D|V_D|$ force $2(D-6) \le D \implies \mathbf{D \le 12}$; only if mixed degrees create a sink $z$ of degree $D \ge 13$ on a closed torus does $V \setminus \{z\}$ require incoming sink capacity $c(u, z) \ge 10(1 - 6/D)$.)*
   - **Exact Realization (`build_exact_5_12_honeycomb_torus(L)`):** Because `RSST 633` has maximum interior degree `11` (`id=632`), **zero** RSST configurations embed into a `{5, 12}` triangulation where every `deg 5` vertex has cyclic link `(5, 5, 12, 5, 12)` and every `deg 12` vertex surrounds a 6-triangle honeycomb cell. We constructed this closed zero-Euler torus family for $L = 3, 5, 8$ ($N = 63, 175, 448$ vertices, $\chi = 0$, **`hits_633 = []` and `hits_588 = []` across the entire closed surface**), attaining $K(V_5)/|\partial^+ V_5| = 6L^2 / 12L^2 = \mathbf{1/2}$ identically (with Dinic confirming $\max_{S \subseteq V} \mathcal{I}(S) = 1/2$).

---

## 2. Exhaustive Analysis of `world_567_7_std.pkl` (`114,091` 2-Balls)

Scanning all `114,091` `active_588`-free `{5,6,7}` 2-balls in [world_567_7_std.pkl](file:///Users/fulkanjou/GraphColour/dissipation/w16/data/world_567_7_std.pkl) (`110,087` `R7` + `2,020` `S5` + `1,984` `C6` rows) established four exact structural facts (`task1_world_567_and_patches.world_567_analysis` in [maxflow_results.json](file:///Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/maxflow_results.json#L12-L140)):

1. **Exact 2-Ball Subset Ratios (`171` connected interior subsets $\times$ `110,087` `R7` hubs = `18,824,877` cuts):**
   - Over all outgoing edges $\partial^+ S$: $\max \mathcal{I}(S) = \mathbf{3/11 = 0.272727}$ ($c_0^* = 30/11 = 2.7273$), attained on the W16 core hub `w7=(5,5,5,6,6,6,7), s7=(5,7,7,6,6,6,7)` at `mask=14` (`3` consecutive `deg 5` spokes: $K=3, |\partial^+ S|=11$).
   - Over non-5 exits ($\deg w \ge 6$) and strict-downhill exits ($\deg w > \deg u$): $\max \mathcal{I}_{\ge 6}(S) = \max \mathcal{I}_{\text{dh}}(S) = \mathbf{1/2 = 0.500000}$ ($c^* = 5.0$), with **`0 / 110,087` zero-exit downhill pockets**.

2. **5-Config Pure-`{5,6}` `deg 6` Wheel Lemma & 7-Config Isolated `deg 7` Sink Lemma:**
   - **`deg 6` Pure-`{5,6}` Wheel Killers (`5` configs):** Exhaustive testing of all $2^6 - 1 = 63$ pure-`{5,6}` 1-wheels around a `deg 6` hub with $\ge 1$ five proves that **just 5 configurations** in `active_588` — **`{1, 3, 6, 18, 20}`** (`id=1` `[6; 5,5,5]`, `id=3` `[6; 5,6,5]`, `id=6` `[6; 5,6,6,5]`, `id=18` `[6; 5,5,6,6,6,6]`, `id=20` `[6; 5,6,6,6,6,6]`) — kill every such wheel (`max_5s_around_6_with_pure56_ring = 0`), guaranteeing **every `deg 6` neighbor of a `deg 5` vertex touches at least one vertex of degree $\ge 7$**.
   - **`deg 7` Isolated Multi-5 Sink Killers (`7` configs):** Across all `110,087` `R7` 2-balls and all `120` cyclic `{5,6}^7` wheels with $\ge 2$ fives, **just 7 configurations** in `active_588` — **`{23, 25, 32, 35, 46, 75, 99}`** — ensure every `deg 7` hub with zero `7+` neighbors has **at most `1` neighbor of degree 5** (`max_5s_around_7_with_no_7plus_nbr = 1`), absorbing its lone `+10` input directly into its own `-10` sink demand.

3. **Exact $k=1$ Deterministic Degree-Only LP Infeasibility (`57` Distinct Degree Multisets):**
   - Solving the exact minimax excess LP for 1-hop antisymmetric degree-only transfers $(r_{56}, r_{57}, r_{67})$ over all `114,091` rows of `world_567_7_std.pkl` gives strictly positive minimax post-discharge excess:
     $$t^* = \mathbf{\frac{30}{7} = 4.285714}\text{ (scale 10)} \quad \left(\frac{3}{7} = 0.428571\text{ in unit charge}\right)$$
     at $(r_{56}, r_{57}, r_{67}) = \left(\frac{85}{42}, \frac{20}{7}, \frac{40}{21}\right) = (2.023810, 2.857143, 1.904762)$ (certified by active rows `S5(n6=0, n7=2)` and `R7(n5=5, n6=0)`).

---

## 3. Multi-Hop ($k = 1, 2, 3, 4, \infty$) vs. Parametric Capacity Laws ($R = 1..6$)

### 3.1 Benchmark Patches, Frontier Pockets (`RSST 633 \ active_588`), and Tori
We evaluated six tiny degree-pair capacity laws ($R = 1..6$ parameters, **zero** 41-slot topology rules) across six verified surface instances (`task1_world_567_and_patches` & `task2_parametric_laws_and_hop_sweep` in [maxflow_results.json](file:///Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/maxflow_results.json#L141-L595)):
- **`P1_LR_corridor_633free`** (`|V_core|=12`, `|V_region|=61`: `6` fives, `3` sixes, `3` sevens in an open `{7,8}`-buffered patch capped on a `603`-vertex sphere; region `hits_633=[]`, `hits_588=[]`): Stitched multi-hub `{5,6,7}` patch joining a `(5,5,5)` triangle + 3 extra `5`-sources across 3 locally saturated `deg 7` hubs and `5 -> 6 -> 7` inflection corridors.
- **`P2_id19_pure56_588free`** (`|V_core|=20`: `3` fives, `13` sixes, `2` sevens, `2` eights; `hits_633=[19]`, `hits_588=[]`): Dropped RSST pure-`{5,6}` config `id=19` surrounded by a maximal `active_588`-free `6`-collar.
- **`P3_id114_crowded77_588free`** (`|V_core|=20`: `7` fives, `7` sixes, `3` sevens, `3` eights; `hits_633=[114]`, `hits_588=[]`): Dropped RSST crowded `{5,7}` pocket `id=114` (`7` fives + `2` sevens = `+50` interior surplus) + maximal `6`-collar.
- **`P4_id93_enclosed5_588free`** (`|V_core|=22`: `5` fives, `11` sixes, `5` sevens, `1` nine; `hits_633=[93]`, `hits_588=[]`): Dropped RSST config `id=93` containing a **completely enclosed `deg 5` vertex** (`link = (5,5,6,7,6)`) + maximal `6`-collar.
- **`Pocket_58_tree_t5_633free`** (`15` deg-5 vertices in 5 bridged triangles in an `8`-sea; `hits_633=[]`, `hits_588=[]`, $c_0^* = 150/37 = 4.0541$).
- **`Torus_5_12_L3_closed_633free`** (`63`-vertex closed zero-Euler `{5, 12}` torus: `54` fives + `9` twelves; `hits_633=[]`, `hits_588=[]`, $c_0^* = 5.0000$).

### 3.2 Parametric Laws Tested ($M = 10$ Scale)
1. **`R1_uniform_3p34` ($R=1$):** $c(u, w) = 10/3 = 3.3333$ on all directed edges (exact `{5,6,7}` Jordan-cut threshold).
2. **`R1_uniform_5p00` ($R=1$):** $c(u, w) = 5.0$ on all directed edges (exact `[5,5,5,5]`-free threshold for $S \subseteq V_5$; extended to general $S \subseteq V$ on `active_588`-free open patches and $\Delta \le 12$ zero-Euler tori by `{1, 3, 6, 18, 20}`).
3. **`R2_nonupward_5_3` ($R=2$):** $c(5, \ge 6) = 5.0,\; c(\ge 6, \ge 6) = 3.0,\; c(*, 5) = 0$.
4. **`R3_strict_downhill_only` ($R=3$):** $c(5,6)=4.0,\; c(5,7+)=5.0,\; c(6,7+)=4.0$, with **$c(6,6) = c(7,7) = 0$** (strictly downhill DAG, zero level relays).
5. **`R4_with_level_relays` ($R=4$):** $c(5,6)=4.0,\; c(5,7+)=5.0,\; c(6,7+)=4.0,\; c(6,6)=c(7,7)=3.0$.
6. **`R6_rsst_scale_table` ($R=6$):** $c(5,6)=4.0,\; c(5,7)=4.5,\; c(5,8+)=5.0,\; c(6,6)=2.5,\; c(6,7+)=4.0,\; c(7,7+)=3.0$.

### 3.3 Exact Flow Deficiency Table Across Hop Radii $k \in \{1, 2, 3, 4, \infty\}$

Every entry below is certified by **both** bounded-hop Primal/Dual LP (`max_duality_gap = 5.12e-13` across all `180` solves) and exact rational `Fraction` Dinic at $k = \infty$:

| Instance | Law ($R$) | $k=1$ | $k=2$ | $k=3$ | $k=4$ | $k=\infty$ (Exact) | Min-Cut $\|S^*\|$ ($k=\infty$) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`P1_LR_corridor_633free`** | `R1_uniform_3p34` ($1$) | `10.0` | **`0.0`** | `0.0` | `0.0` | **`0`** | `0` |
| *(RSST-633-free `{5,6,7}`)* | `R1_uniform_5p00` ($1$) | `0.0` | `0.0` | `0.0` | `0.0` | **`0`** | `0` |
| | `R2..R4` ($2..4$) | `0.0` | `0.0` | `0.0` | `0.0` | **`0`** | `0` |
| | `R6_rsst_scale_table` ($6$) | `3.0` | **`0.0`** | `0.0` | `0.0` | **`0`** | `0` |
| **`P2_id19_pure56_588free`** | `R1_uniform_3p34` ($1$) | `16.666667` | **`0.0`** | `0.0` | `0.0` | **`0`** | `0` |
| *(`active_588`-free, `hits_633=[19]`)* | `R1_5p00`, `R2`, `R3`, `R4` | `10.0` | **`0.0`** | `0.0` | `0.0` | **`0`** | `0` |
| | `R6_rsst_scale_table` ($6$) | `11.5` | **`0.0`** | `0.0` | `0.0` | **`0`** | `0` |
| **`P3_id114_crowded77_588free`** | `R1_uniform_3p34` ($1$) | `23.333333` | **`0.0`** | `0.0` | `0.0` | **`0`** | `0` |
| *(`active_588`-free, `hits_633=[114]`)* | `R1_5p00`, `R2`, `R3`, `R4` | `10.0` | **`0.0`** | `0.0` | `0.0` | **`0`** | `0` |
| | `R6_rsst_scale_table` ($6$) | `11.5` | **`0.0`** | `0.0` | `0.0` | **`0`** | `0` |
| **`P4_id93_enclosed5_588free`** | `R1_uniform_3p34` ($1$) | `23.333333` | **`3.333333`** | **`0.0`** | `0.0` | **`0`** | `0` |
| *(`active_588`-free, `hits_633=[93]`)* | `R1_5p00`, `R2`, `R3`, `R4` | `15.0` | **`0.0`** | `0.0` | `0.0` | **`0`** | `0` |
| | `R6_rsst_scale_table` ($6$) | `16.5` | **`0.0`** | `0.0` | `0.0` | **`0`** | `0` |
| **`Pocket_58_tree_t5_633free`** | `R1_uniform_3p34` ($1$) | `26.666667` | `26.666667` | `26.666667` | `26.666667` | **`80/3`** (`26.666667`) | `15` |
| *(`{5, 8}` 5-triangle tree)* | `R1_5p00`, `R2`, `R3`, `R4`, `R6` | **`0.0`** | `0.0` | `0.0` | `0.0` | **`0`** | `0` |
| **`Torus_5_12_L3_closed_633free`** | `R1_uniform_3p34` ($1$) | `180.0` | `180.0` | `180.0` | `180.0` | **`180`** | `54` |
| *(Closed `{5, 12}` torus, $\chi=0$)* | `R1_5p00`, `R2`, `R3`, `R4`, `R6` | **`0.0`** | `0.0` | `0.0` | `0.0` | **`0`** | `0` |

### 3.4 Key Takeaways from the Multi-Hop Sweep
- **`k=1` vs `k=2, 3` Phase Transition on `active_588`-Free Pockets:** On all three frontier pockets `P2` (`id=19`), `P3` (`id=114`), and `P4` (`id=93`), **every single capacity law ($R=1..6$) fails at $k=1$** (`10.0` to `23.33` deficiency) because interior `deg 5` vertices sit inside `{5, 6}` collars or locally saturated `deg 7` hubs (`id=114` packs seven `5`s around just two `7`s). Simply allowing **$k = 2$** hops clears `P1, P2, P3, P4` to **`0.0`** for `R1_5p00..R6`! Under the tight `{5,6,7}` capacity `R1_uniform_3p34` ($c_0 = 10/3$), `P4` (`id=93`, which encloses an interior `deg 5` vertex at distance $\ge 2$ from outer sinks) exhibits a clean 3-stage decay: `23.333333` ($k=1$) $\to$ `3.333333` ($k=2$) $\to$ **`0.0` ($k=3$)**.
- **Why `R3_strict_downhill_only` ($c(6,6)=c(7,7)=0$) Clears `P1..P4` — and Where `c(7,7+) > 0` Helps Under Tighter Downhill Rates:** Because the 5-config pure-`{5,6}` killer set `{1, 3, 6, 18, 20}` forces every `deg 6` neighbor of a `deg 5` vertex to touch `{7, 8+}` directly (`5 -> 6 -> 7+` in 2 hops), and the 7-config lemma `{23, 25, 32, 35, 46, 75, 99}` prevents `deg 7` hubs from trapping $\ge 2$ `deg 5`s without a `7+` neighbor, `R3_strict_downhill_only` (`c(5,6)=4, c(5,7+)=5, c(6,7+)=4`) already clears all six benchmark instances with `c(6,6)=c(7,7)=0`. When downhill capacities are tightened to `c(5,6)=2, c(5,7+)=7/2, c(6,7+)=3` on `P3_id114_crowded77_588free` (`c77_relay_separation_on_P3_id114`), `c(7,7+)=0` traps `deficiency = 6` across the 9-vertex `id=114` pocket, whereas turning on `c(7,7+)=3` unlocks the `7 -> 7+` relay and strictly lowers deficiency to `5` (`cut_size = 4`).
- **Exact Threshold Separation Beyond `{5,6,7}`:** `R1_uniform_3p34` ($c_0 = 10/3$) succeeds on all `{5,6,7}` / `dropped_45` instances (`P1..P4`) at $k \ge 3$, while failing by exact rational margins on `Pocket_58_tree_t5` ($150 - \frac{10}{3}\cdot 37 = \mathbf{80/3}$, min-cut $|S^*|=15$) and `Torus_5_12_L3` ($540 - \frac{10}{3}\cdot 108 = \mathbf{180}$, min-cut $|S^*|=54$), matching our Regime II vs. Regime III/IV theorems to the exact fraction.

---

## 4. Behavioral Negative Controls (`NC1..NC4`)

In strict compliance with `/Users/fulkanjou/.gemini/config/rules/anti_goodharting.md`, every core mathematical claim is paired with an automated behavioral negative control in [analyze_maxflow_isoperimetric.py](file:///Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/analyze_maxflow_isoperimetric.py#L1636-L1902) that fails immediately when its structural hypothesis is broken (`task4_behavioral_negative_controls` in [maxflow_results.json](file:///Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/maxflow_results.json#L822-L883)):

| Control | Hypothesis Tested | Perturbation / Falsification Setup | Observed Behavioral Result | Status |
| :--- | :--- | :--- | :--- | :---: |
| **`NC1`** | Small `5-5` / `{5,6}` configs in `active_588` enforce `{5,6,7}` `1/3` bound, extend `1/2` across $\deg 6$ collars, & forbid sinkless `{5,6}` spheres | **(a)** Drop `id=0` (`[5,5,5,5]`): 4-vertex `5`-diamond in `7`-sea (`hits_588=[0]`); **(b)** Drop `id=6, 20`: Goldberg spheres `S42` (`[6]`) & `S162` (`[20]`); **(c)** Open `id=0`-free 35-vertex `S42` `{5,6}` disk in `12`-sea (`id=0` hits `=[]`, `hits_588=[6]`) | **(a)** $\mathcal{I}(S)$ jumps from `1/3` to **`4/10 = 2/5`**; **(b)** `S42/S162` have **`MaxFlow = 0, Deficiency = +120`** (1 `6-6` flip restores `MaxFlow = 20`); **(c)** Open `{5,6}` disk gives $\mathcal{I}(S) = \mathbf{10/16 = 5/8 > 1/2}$ (`R1_5p00` deficiency **`+20.0`**) | **PASS** |
| **`NC2`** | $k=1$ local degree-only rules without 41-slot context cannot discharge `active_588` | Synthesize optimal integer `SCALE 60` mirror-closed degree-only rule file [nc2_degree_only_rules.txt](file:///Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/nc2_degree_only_rules.txt) (`6` parts: `w56=12, w57=17, w67=11, w5_89=30, w6_89=24, w7_89=18`, `mirror_closed=True`) and run `fast_compress --mode sep` on `active_588.txt` vs. baseline [synth_rules_588.txt](file:///Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt) | `nc2_degree_only_rules.txt` is **rejected (`rc=1`, `violated=20,084` leaves)** and `world_567` LP gives $t^* = \mathbf{30/7 > 0}$, while positive control `synth_rules_588.txt` passes (`rc=0`, `violated=0`) | **PASS** |
| **`NC3`** | Primal Max-Flow deficiency equals Dual Min-Cut surplus to machine precision & catches cut-orientation bugs | Compare Primal vs. explicit Dual Min-Cut LP across all `180` `(instance, law, k)` solves + exact rational Dinic; then plant a cut-orientation bug ($\partial^+ S \mapsto \partial^- S$) on `Torus_5_12_L3` under `R2_nonupward_5_3` | Across all `180` solves, **`max_primal_dual_lp_gap = 5.12e-13 < 1e-12`** and Dinic gap $= 0$; planted $\partial^- S$ bug reports bogus surplus **`+540.0` vs. true `0.0`** (`dplus_cap=540.0`, `dminus_cap=0.0`) | **PASS** |
| **`NC4`** | On closed $S^2$, $\Phi_c(V) = +120$ is a topological Euler tautology that cannot be bypassed by testing only proper subsets $S \subsetneq V$ with unconstrained $c$ | Evaluate all $2^{12} - 2 = 4,094$ nonempty proper subsets $S \subsetneq V$ of the `Icosahedron` (`S12`, `12` deg-5 vertices, `hits=[0]`) at capacity $c = 1000$ | Every proper subset satisfies $\Phi_c(S) \le \mathbf{-4890.0} < 0$, while $\Phi_c(V) = \mathbf{+120.0}$ — proving behaviorally why $c$ or hop radius $k$ must be localized on $S^2$ | **PASS** |

---

## 5. Reproducibility

Everything in this directory runs deterministically from scratch in ~2 minutes using standard Python 3 (`numpy`, `scipy`) plus the read-only reference binaries/datasets:

```bash
python3 /Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/analyze_maxflow_isoperimetric.py
```
