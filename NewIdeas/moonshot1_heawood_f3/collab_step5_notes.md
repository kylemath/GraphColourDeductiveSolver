# Step 5 of the Heawood–Petersen spine: what is proved, what is false, what is open

Collaboration notes, 27 Nov 2026. Everything here lives in `NewIdeas/moonshot1_heawood_f3/collab_*`
(branch `claude/step5-heawood-petersen-4ct-a8cfca`). Nothing in `FourColor/` was touched and no Lean was run.

Status words used below: **proved** (complete argument written here), **certified** (exhaustive exact
computation, reproducible with the scripts named), **empirical** (holds on everything computed, no proof),
**false** (explicit certified counterexample).

---

## 0. Bottom line

| # | Statement | Status |
|---|---|---|
| A | Step 5, `Phi`-version: every odd matching of a class graph has a one-cycle move lowering `Phi = (n_odd, d_odd)` | **open**; no counterexample among all class graphs with `V(T) <= 26` (certified, §5), larger orders running |
| B | "Conjecture 5.1": some one-cycle move always lowers `n_odd` | **false in the class** — 20 states on 7 graphs at `V(T) = 26`, `F* = 48` (certified, engine-free certificate, §5.2) |
| C | Regime B (two odd cycles joined by a matched edge can be annihilated by one cycle) | **empirical**, and **proved to imply the Four-Colour Theorem on its own** (Theorem 4.1). So it cannot be closed by a short annulus argument unless that argument proves the 4CT |
| D | Regime A, "tunnels outward to the other odd cycle" | **false** as stated (same counterexamples as B); the weaker "`d_odd` can be lowered" is **empirical** |
| E | Planar annulus theorem for bridge-only moves, and where Petersen's twist breaks it | **proved** (Theorem 3.3) |
| F | Dictionary: matchings = triangle-proper 2-colourings = maximum cuts; moves = bond swaps; parity law | **proved** (§2) |

The practical consequence of C: the spine does not need Steps 3–4 or the descent on `Phi` to reach the 4CT.
Induction on a minimal counterexample lands directly in a Regime B state, where `Phi` can only fall by
reaching `n_odd = 0`. Step 5 restricted to those states is therefore a one-move strengthening of the 4CT
("every edge is reducible by a single generalised Kempe move"), no weaker than the theorem it is meant to prove.

---

## 1. Setting

`T` is a simple triangulation of `S^2` with `V` vertices, `G* = T*` its cubic dual with `n = 2V - 4` vertices.
The **class** is: `T` has minimum degree `>= 5` and no separating triangle; equivalently `G*` is planar, cubic,
has all faces of length `>= 5`, and is cyclically 4-edge-connected.

For a perfect matching `M` of `G*`, `F = E \ M` is a 2-factor, `n_odd(M)` its number of odd cycles,
`d_odd(M)` the sum over odd cycles of the distance in `G*` to the nearest other odd cycle,
`Phi = (n_odd, d_odd)`, `Psi = (n_odd, d_odd, #cycles)`. A **move** is `M -> M xor A` for one simple
`M`-alternating cycle `A`; moves are exactly the edges of the perfect matching polytope.

Two elementary facts are used throughout.

* `d_odd >= n_odd`, with equality iff every odd cycle is at distance 1 from another one. Call such a state
  **tight**. At a tight state `Phi` can fall only if `n_odd` falls.
* A state with `(n_odd, d_odd) = (2, 2)` is one whose two odd cycles are joined by an edge, necessarily a matched
  edge. These are the **Regime B** states; they can improve only by reaching `n_odd = 0`.

---

## 2. Mission Beta: the primal dictionary

### Theorem 2.1 (matchings are triangle-proper 2-colourings; proved)

Call `c : V(T) -> Z_2` *triangle-proper* if no face of `T` is monochromatic, and let `M(c)` be the set of dual
edges `e*` with `e` monochromatic. Then `c -> M(c)` maps triangle-proper colourings onto perfect matchings of
`G*`, and `M(c) = M(c')` iff `c' = c` or `c' = c + 1`.

*Proof.* A triangle that is not monochromatic has colour pattern 2+1, hence exactly one monochromatic edge, so
every vertex of `G*` lies on exactly one edge of `M(c)`. Conversely let `M` be a perfect matching and `Q` the
set of primal edges whose duals are not in `M`. Every triangle contains exactly two edges of `Q`. A cycle `Z`
of `T` is, as a `Z_2`-chain, the sum of the boundaries of the triangles on one side of it (Jordan curve
theorem, i.e. `H_1(S^2; Z_2) = 0`), so `|Z ∩ Q| ≡ sum over those triangles of |∂t ∩ Q| ≡ 0 (mod 2)`. Thus the
cochain `1_Q` is a coboundary: there is `c` with `c(u) != c(v)` exactly for `uv ∈ Q`, unique up to a constant
because `T` is connected. It is triangle-proper and `M(c) = M`. ∎

*Remarks.* (i) This is the only place the topology enters, and it is exactly where `RP^2` and the torus fail:
there `1_Q` is a cocycle but need not be a coboundary (`branch4_quadrangulation_bipartition_probe.py` observed
the bipartiteness of `Q_M = T \ M` numerically; the argument above is the reason). (ii) `Q = δ(c^{-1}(0))` has
`2V - 4` edges, the largest a cut of a triangulation can have, so *perfect matchings of `G*` are the maximum
cuts of `T`*. (iii) The engine stores a state as this colouring: one bit per face of `G*`.

### Theorem 2.2 (moves are bond swaps; proved)

Let `c, c'` be triangle-proper and `S = {v : c(v) != c'(v)}`. Then `M(c) xor M(c')` is the dual of the edge
cut `δ(S)`, and it is a single cycle iff both `T[S]` and `T[V \ S]` are connected. Moreover, for an arbitrary
`S`, the colouring `c + 1_S` is triangle-proper iff in every triangle the *apex* (the vertex coloured
differently from the other two) lies on the same side of `S` as at least one of the two base vertices;
equivalently, `δ(S)` never contains both bichromatic edges of a triangle.

*Proof.* An edge changes between monochromatic and bichromatic exactly when one endpoint is in `S`. In a
connected plane graph a cut is a bond (minimal cut) iff both sides induce connected subgraphs, and bonds are
exactly the cuts whose duals are single cycles. For the last part write `s_v = [v ∈ S]` and let the triangle
have apex `a` and base `b_1 b_2`. After the swap it is monochromatic iff `s_{b_1} = s_{b_2} = 1 - s_a`. ∎

So the polytope neighbours of `M` are the connected, co-connected vertex sets `S` whose swap keeps every
triangle bichromatic, and in code a move is `code(M xor A) = code(M) XOR mask(S)`.

### Theorem 2.3 (parity law; proved)

Let `O` be the set of odd-degree vertices of `T` (odd faces of `G*`).

1. For every cycle `C` of `G*` and either side `X` of it, `|C| ≡ |O ∩ X| (mod 2)`.
2. Let the *regions* be the connected components of the monochromatic graph `H_M = (V(T), M-primal edges)`.
   The cycles of `F` are the edges of a tree on the regions. Give a region weight `|O ∩ R| mod 2` and let `J`
   be the set of odd-weight regions. Then the odd cycles of `F` are exactly the edges of the unique `J`-join
   of that tree; in particular `n_odd(M) >= |J| / 2`.
3. `n_odd(M)` is the number of faces of the plane graph `H_M` whose total boundary length is odd.
4. The following are equivalent: `n_odd(M) = 0`; every region contains an even number of odd-degree
   vertices; `H_M` is bipartite. In that case `c` together with a bipartition of `H_M` is a proper
   4-colouring of `T`.

*Proof.* (1) `sum_{v ∈ X} deg(v) = 2 e(X) + |δ(X)|` and `|δ(X)| = |C|` (handshake; the legacy
`mission_beta_quadrangulation_ribbon_theory.py` found this identity). (2) The cycles of `F` are disjoint
Jordan curves crossing exactly the bichromatic edges, so the components of their complement are the regions
and the adjacency graph is a tree. By (1) the cycle between two adjacent regions is odd iff the regions on
one side of it have odd total weight, which is the definition of the `J`-join. (3) Each face of `H_M` is the
annulus between a face boundary of one region and a face boundary of the adjacent region; it contains exactly
one cycle `C` of `F` and `|C|` equals the sum of the two boundary-walk lengths. (4) `n_odd = 0` iff the
`J`-join is empty iff `J` is empty. If `H_M` is bipartite all boundary walks are even, so all cycles are even
by (3). Conversely root the region tree; a leaf region has a single face, so it is a tree and its boundary
walk is even; going up, the face of a region `R` towards each child is even (cycle even, child side even), and
the face towards the parent is then even because the face lengths of `T[R]` sum to `2|E(T[R])|`; all faces of
`T[R]` even means `T[R]` is bipartite. ∎

*Reading of the 4CT in this language.* `T` is 4-colourable iff `T` has a maximum cut whose complement is
bipartite. Step 5 is a statement about local search for such a cut by bond swaps.

---

## 3. Mission Alpha: anatomy of one move

### Theorem 3.1 (theta diagram; proved)

Write `A = (m_1, g_1, ..., m_k, g_k)` with `m_i ∈ M`, `g_i ∈ F`. Call a cycle of `F` *touched* if it contains
some `g_i`. Deleting the `g_i` from the touched cycles leaves exactly `k` paths ("arcs"), each with at least
two vertices, whose endpoints are the `2k` vertices of `A`. Let `Θ` be the cubic multigraph on `V(A)` with
edge classes `α = {m_i}`, `β = {g_i}`, `γ = {arcs}` and put `ω(γ)` = number of vertices of the arc. Then

* `Θ` is properly 3-edge-coloured and `A = α ∪ β` is a Hamiltonian cycle of it;
* the touched cycles of `F` are the `β ∪ γ` cycles and the cycles of `F xor A` through `A` are the `α ∪ γ`
  cycles; the length of each is the sum of `ω(γ)` over the arcs it contains;
* on `S^2` every arc lies strictly inside or strictly outside the Jordan curve `A`, and arcs are pairwise
  disjoint, so the inside chords are pairwise non-crossing and so are the outside chords (a 2-page book
  embedding of the chord diagram of `γ`).

*Proof.* At a vertex of `A` exactly one `F`-edge is on `A` (the other edge of `A` there is matched), so two
`g_i` are never adjacent on a cycle; hence the arcs have two distinct ends, each vertex of `A` ends exactly one
arc, and there are `k` arcs. A touched cycle alternates arcs and removed edges, so its length is
`sum (ω(γ) - 1) + #β = sum ω(γ)`; the same count with `α` gives the new cycles. An arc shares no vertex with
`A` except its ends and no edge with `A`, so it lies in one of the two discs. ∎

**Corollary 3.2 (proved).** If `A` touches `t` odd cycles and creates `t'` odd cycles then `t' ≡ t (mod 2)`
and `n_odd(M xor A) = n_odd(M) - t + t'`. Lowering `n_odd` needs `t >= 2`; changing the set of odd cycles at
all needs `t >= 1`. (The engine's pruning rests on this.)

**Where Petersen fails.** For the `(5,5)` 2-factor of the Petersen graph and the 8-cycle
`x_0 y_0 y_2 x_2 x_3 y_3 y_1 x_1`, the four arcs have ends at positions `(4,8), (1,5), (3,7), (2,6)` around
`A`: every two chords cross, the crossing graph is `K_4`, and no 2-page embedding exists. The new cycles are
again two pentagons. Planarity is used in Step 5 only through the third bullet of Theorem 3.1.

### Theorem 3.3 (annulus theorem for bridge-only moves; proved)

Let `C_1, C_2` be two cycles of `F`. A *bridge* is a matched edge with one end on each. On `S^2` the bridges
lie in the annulus between `C_1` and `C_2`, are pairwise disjoint, and therefore have a cyclic order
`b_1, ..., b_p`, in which their ends occur in the same cyclic order on `C_1` and on `C_2`.

Suppose `A` is an alternating cycle with `V(A) ⊆ V(C_1) ∪ V(C_2)` all of whose matched edges are bridges. Then
either `A` is the boundary of a quadrilateral face, or `A` uses **every** bridge, `p = 2j` is even, the
`C_2`-ends of `(b_1, b_2), (b_3, b_4), ...` are adjacent on `C_2` and the `C_1`-ends of
`(b_2, b_3), ..., (b_{2j}, b_1)` are adjacent on `C_1`. In both cases `F xor A` replaces `C_1` and `C_2` by
**one** cycle of length `|C_1| + |C_2|`. In particular two odd cycles become one even cycle.

*Proof.* `A` alternates bridge, edge of `C_2`, bridge, edge of `C_1`. Two bridges `b = xy`, `b' = x'y'`
split the annulus into two rectangles. If `y, y'` are adjacent on `C_2`, the rectangle whose `C_2`-side is the
edge `yy'` contains no other bridge, since a bridge needs an end on that side; so `b, b'` are cyclically
consecutive, and likewise for two bridges whose `C_1`-ends are adjacent. Following `A`: after
`b^1, b^2` (empty rectangle on one side of `b^2`) the next bridge `b^3` is cyclically adjacent to `b^2`. If
it lies on the same side, `b^3 = b^1` and `A` is the 4-cycle bounding that rectangle. Otherwise `A` proceeds
monotonically round the annulus and, being simple and closed, uses all `p` bridges with the stated
adjacencies. In that case the arcs of `C_1` are `[x_1..x_2], [x_3..x_4], ...` and those of `C_2` are
`[y_2..y_3], ..., [y_{2j}..y_1]`, and the walk
`x_1 ⇝ x_2 → y_2 ⇝ y_3 → x_3 ⇝ x_4 → ... → y_{2j} ⇝ y_1 → x_1` uses every arc once: one cycle. The 4-cycle
case is the same computation with `j = 1`. ∎

The proof is the planarity statement "bridges keep their cyclic order across the annulus". On the Petersen
graph the order is twisted by `i -> 2i (mod 5)` and the conclusion fails. Theorem 3.3 is the complete answer
to "why can an adjacent pair not lock like the cross-cap" **in the bridge-only case**. It does not cover moves
that use chords of `C_1`, `C_2` or pass through a third cycle, and by §4 no argument of this local kind can
cover them all.

### Proposition 3.4 (rigid odd faces; proved)

Let `X` be an edge cut of `G*` one of whose sides has an odd number of vertices, with `|X| = 5` and `X ⊆ M`
(for example the five spokes of a pentagonal face whose boundary is a cycle of `F`). Every perfect matching
meets `X` in an odd number of edges, and the three classes of a Tait colouring meet it in `1, 1, 3` edges. So
every Tait matching `M*` satisfies `|(M xor M*) ∩ X| ∈ {2, 4}`: any repair, in one cycle or many, must pass
through that pentagon. This is why the polar barrel needs a cycle of length `4L`, and why two such pentagons
with no pair of disjoint alternating routes between them have no `n_odd`-lowering move at all (§5.2).

---

## 4. The reduction: Regime B alone implies the 4CT

**RB.** For every class graph `G*` and every perfect matching `M` with exactly two odd cycles joined by a
matched edge, there is a simple `M`-alternating cycle `A` with `n_odd(M xor A) = 0`.

RB is Step 5 (either version) restricted to tight states with `n_odd = 2`: at such a state `Phi` cannot fall
with `n_odd = 2`, and under `Psi` a finite descent on the number of cycles ends at `n_odd = 0`.

### Lemma 4.0 (proved)

For an edge `e = u_1 u_2` of `G*` let `G* ~ e` be the cubic graph obtained by deleting `e` and suppressing
`u_1, u_2`, and let `e_1', e_2'` be the two new edges. The perfect matchings `M ∋ e` of `G*` with exactly two
odd cycles, one through each of `u_1, u_2`, are the sets `M' + e` where `M'` is a perfect matching of
`G* ~ e` avoiding `e_1', e_2'` whose 2-factor is all-even and has `e_1', e_2'` on different cycles.

*Proof.* Subdividing `e_i'` by `u_i` lengthens the cycle through it by one. ∎

### Theorem 4.1 (proved)

RB implies the Four-Colour Theorem.

*Proof.* Let `G*` be a bridgeless planar cubic graph with no 3-edge-colouring and the fewest vertices. By the
classical reductions (vertices of degree at most 4 and separating triangles of `T`) it is in the class. Pick
any edge `e = u_1 u_2`. `G* ~ e` is planar and cubic; it has no loop or multiple edge because `G*` has girth
`>= 5`, and no bridge because a bridge `f` would make `{e, f}` a 2-edge-cut of `G*`. Being smaller, it has a
3-edge-colouring. Some colour class `M'` avoids both `e_1'` and `e_2'` (two classes if they share a colour,
one otherwise). The 2-factor of `M'` is all-even. If `e_1'` and `e_2'` lie on the same cycle, that cycle gains
two vertices in `G*` and `M' + e` has an all-even 2-factor, so `G*` is 3-edge-colourable, a contradiction.
Otherwise, by Lemma 4.0, `M = M' + e` has exactly two odd cycles, joined by the matched edge `e`. RB gives
`A` with `n_odd(M xor A) = 0`, again a contradiction. ∎

**Consequences.**

1. Regime A (separated odd cycles), Petersen's theorem and the positive tree formula are not needed to get from
   Step 5 to the 4CT. They are needed only if one insists on starting from an arbitrary matching.
2. RB is a one-move form of the reducibility of a single edge: in 4-colouring terms, *every 4-colouring of
   `T - xy` with `c(x) = c(y)` can be turned into a proper 4-colouring of `T` by moving one connected,
   co-connected vertex set across a 2+2 split of the colours and recolouring inside the two halves*. Ordinary
   Kempe changes are the special case where the set is a Kempe component with connected complement. A single
   edge is not reducible by Kempe chains in the usual sense, so RB genuinely asks for more than the classical
   toolkit gives.
3. Hence a proof of "adjacent odd cycles never lock" would be a new proof of the 4CT. The census supports RB
   strongly (§5.3), but support is all it is.

---

## 5. Mission Gamma: exhaustive results

All counts are exhaustive over **every** perfect matching of **every** graph in the stated family, produced by
`collab_s5engine.c` (cross-checked state by state against an independent brute-force classifier, including
graphs where local minima exist; `collab_s5.py` self-test) fed by the copy of `plantri 5.8` already on this
machine.

### 5.1 The class: no local minimum of `Phi` through `V(T) = 26`

| `V(T)` | `F*` | graphs | odd matchings | no `n_odd`-lowering move | `Phi` minima | Regime B states |
|---|---|---|---|---|---|---|
| 12–22 | 20–40 | 958 | 223,107 | 0 | 0 | 184,595 |
| 23 | 42 | 2,054 | 744,901 | 0 | 0 | 607,680 |
| 24 | 44 | 7,209 | 3,572,152 | 0 | 0 | 2,877,638 |
| 25 | 46 | 24,963 | 16,846,556 | 0 | 0 | 13,424,277 |
| 26 | 48 | 89,376 | 81,687,284 | **20** | 0 | 63,912,108 |

(Orders 27 and 28 are running; see `collab_out/census_m5c4_*.txt`.) The 3-connected minimum-degree-5 family
(`plantri -m5`, which adds separating triangles) gives the same picture through `V = 26` and contains every
non-Hamiltonian planar cubic graph of girth 5 up to 48 vertices (2 at 44, 4 at 46, 3 at 48 vertices); all of
their states pass.

### 5.2 Conjecture 5.1 is false in the class

At `V(T) = 26` there are 20 states on 7 graphs with **no** alternating cycle lowering `n_odd`
(`collab_certs/c51_hits_m5c4_26.txt`). `collab_verify_c51_counterexample.py` certifies four of them without
the engine, by two independent methods (polytope adjacency against all 2,136 matchings, and direct enumeration
of all 65–67 alternating cycles). In each of the 20:

* `n_odd = 2`; the two odd cycles are pentagonal faces with all five spokes matched (Proposition 3.4),
  at distance 4 to 7; the rest of the 2-factor is one or two long even cycles;
* `T` has one vertex of degree 10, 11 or 12;
* 53–65 of the 56–70 alternating cycles through an odd cycle lower `Phi` through `d_odd`.

So the previously reported "736/736, and even `n_odd` directly" does not extend: `d_odd` is doing real work,
and "tunnels outward to the other odd cycle" is not a theorem.

### 5.3 Outside the class the same pattern, earlier

| family | first order with a state having no `n_odd`-lowering move | `Phi` minima found |
|---|---|---|
| all 3-connected planar cubic (`plantri`, all triangulations) | `V = 11` (18 vertices); 229,300 such states at `V = 15` | 0 through `V = 15` (94.7M odd matchings at `V = 15`) |
| 4-connected, degree 4 allowed (`-c4`) | `V = 15` (26 vertices) | 0 through `V = 18` (107M odd matchings at `V = 18`) |
| minimum degree 4 (`-m4`) | `V = 15` | 0 through `V = 16` |

Three regularities hold in every one of these families, on more than `3·10^8` odd matchings:

1. every state with no `n_odd`-lowering move has `n_odd = 2` and its two odd cycles at distance `>= 4`
   (`FAILSLACK` histograms: slack `d_odd - n_odd ∈ {6, 8, 10, 12}`);
2. every tight state has an `n_odd`-lowering move; in particular RB holds for all planar 3-connected cubic
   graphs on at most 26 vertices, not only in the class;
3. the number of `n_odd`-lowering cycles at a tight state is never 0 or 1. Its minimum is 2 in the full
   planar family (orders 7–13), 3–6 in the 4-connected family, and at least 19 in the class (`V <= 22`).

Item 3 says Regime B states in the class are far from locking at these sizes: the scarcest one still has 19
single-cycle repairs.

---

## 6. What remains, stated exactly

* **Open 1 (RB).** Prove or refute: a perfect matching with two odd cycles joined by a matched edge is at
  polytope distance 1 from a Tait matching. By Theorem 4.1 this is at least as hard as the 4CT. By §5.3 it
  survives for every planar 3-connected cubic graph on at most 26 vertices.
* **Open 2 (far pairs).** Prove or refute: if no two odd cycles are adjacent, some move lowers `d_odd` without
  raising `n_odd`. Needed only for the descent version of the spine. A natural sufficient condition: for a
  shortest path `u_0 u_1 ... u_d` between two odd cycles there is an alternating cycle through the matched
  edge `u_0 u_1` after which the new cycle through that edge is the only new odd cycle.
* **Not available.** "Some move always lowers `n_odd`" (false, §5.2), and any bound on `|A|` (the barrel).

## 7. Reproducing

```
python3 collab_s5.py                         # build the engine, run the cross-validation self-test
python3 collab_verify_c51_counterexample.py  # engine-free certificate for §5.2
./collab_census_lane.sh m5c4 2 "-m5 -c4" 22  # exhaustive census of one order (single thread)
```

Encodings: graph = 1 byte `n` + `3n` adjacency bytes in rotation order (hex); state = 1 bit per face of `G*`
(the 2-colouring of Theorem 2.1, hex); move = XOR with a bond mask (Theorem 2.2).
