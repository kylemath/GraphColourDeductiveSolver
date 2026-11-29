# Round 15 — V71_I6C Refutation of the α-Bridge Lemmas, Theorem 22 (Innermost Lock Wall) & the Tether Reduction

> **Status.** §R is a from-scratch-validated explicit counterexample (no solver needed to check it).
> §2–§3 are a complete hand proof (planarity + elementary duality only). The `C1-POCKET` results of §4–§5
> are exact SAT results with **no BFS/depth truncation** (no distance variables at all); the `T67` core
> forensics of §6 use a tether whose depth bound was verified sufficient on `T67`; every `V71_I6C` UNSAT
> statement is depth-bounded and says so. §7 is an empirical regularity, labelled as such. §8 is the
> hostile-referee audit (including an independent reviewer pass). §9 lists candidate mechanisms tested and
> refuted. **Scope of every computational statement: closed 20-cycles, $v_0 = 0$** ($L = 40, 60, \dots$ untested).
> Nothing here closes Lemma 3.

---

## 0. Summary

1. **Refutation (§R).** `Bridge Lemma P-EO`, `L1` (`[t,t+1]`), `L4` (`[t,t+5]`), `FSE` / `FSE-1(B)` and
   `L3(b)` are **false as stated**. `V71_I6C` (certified I6C, $\kappa=5$) carries closed `TRUE_Ueno`
   20-cycles on which consecutive phases are both $\alpha$-safe. The earlier "100% unbroken, certified
   UNSAT on `V71_I6C`" record is an artefact of the tether encoding's depth bound `MD=18`: these cycles
   have a Kempe chain $E_t$ of depth 25. On `Errera`, `HB_L5`, `T67`, `T77` the statements `P-EO` (hence
   `L1`, `L4`) and whole-fibre `FSE` are exact theorems of closed 20-cycles; `L3(b)` is exact only on
   `Errera`/`HB_L5`, and `FSE-1(B)` (single-component form) is only orbit-level evidence anywhere.
2. **Localisation of the tether (§4–§6).** Connectedness of $E_t$ splits into "no *outer* component is
   recoloured" (wall opacity) and "no *island* is recoloured" (Theorem 22(d)). On all four tube graphs
   the second half is never exercised: closed cycles satisfying wall opacity alone (model **`C1-POCKET`**)
   *are* the `TRUE_Ueno` cycles. So every closed `C1-STRONG` cheat — in particular each `T67`
   counterexample to `[1,2]`, `[0,5]`, `K_frozen != empty`, weak `L3(a)` — recolours a vertex *beyond the
   innermost $\{1,2\}$-lock wall* $S_t$. This is a characterisation and a depth-free exact encoding, not
   evidence that a weaker hypothesis than the tether suffices.
3. **Theorem 22 (§2–§3, proved).** $S_t$ is the outer frontier of $E_t$, a connected $\{1,2\}$-chain
   through $u_1,u_3$; the lock pocket is $\Pi_t = E_t \sqcup \mathrm{holes}(E_t)$; every other
   $\{0,3\}$-component is an *island* or *outer*; $R_+$ carries the $\{1,2\}$-wall at $t$ to the
   $\{1,3\}$-wall at $t+1$ pointwise; consecutive walls cross only on the next chain.
4. **What survives on every cycle examined, including the `V71_I6C` counterexamples:** `K_frozen != empty`,
   `L3(a)`, and the hub regularity of §7 (exactly one vertex is never inside a lock pocket).

---

## R. Refutation of `P-EO`, `L1`, `L4`, `FSE`, `L3(b)` on `V71_I6C`

**Certificate.** `ueno_core.V71_DEEP_CYCLE` is a list of 20 raw colourings of $D = $ `V71_I6C` $- v_0$
($v_0 = 0$, ring `[2,3,4,5,6]`). `verify_core_spine.py` section [7] checks, with no SAT solver and without
the `ueno_core` dynamics helpers:

1. each $\phi_t$ is a proper 4-colouring with the scheduled ring colours and **both** locks;
2. $\phi_{t+1}$ is obtained from $\phi_t$ by swapping exactly $E_t = C_{a_t,b_t}(u_2(t))$, and
   $\phi_{20} = \phi_0$ — a closed `TRUE_Ueno` 20-cycle;
3. by **brute force over the entire $\alpha$-fibre** at every phase (fibre sizes 2–128), the $\alpha$-safe
   phases are exactly $\{4, 10, 12, 14, 16, 17\}$ (Theorem 17B's certificate agrees at all 20 phases);
4. $K_{\mathrm{frozen}} = \{1\}$; the $E_t$-depths are
   `[9,9,13,1,1,13,6,15,14,6,25,1,4,3,3,17,1,15,9,1]`, maximum **25**.

**Consequences.**

| lemma (as stated in `CORE_SPINE_AND_BARRIERS.md` §4) | violated by |
| :--- | :--- |
| `P-EO`: no even and odd phase both $\alpha$-safe | phases 16 and 17 |
| `L1`: no `[t,t+1]` both $\alpha$-safe | phases 16, 17 |
| `L4`: no `[t,t+5]` both $\alpha$-safe | phases 12, 17 |
| `FSE` / `FSE-1(B)`: frozen $z$ with $s_t^{\mathrm{can}}(z)=1$ $\Rightarrow$ phase $t$ unsafe (by a single component) | $z=1$, $t=17$: the whole fibre is locked |
| `L3(b)`: every $\alpha$-safe phase has $|L|>|R|$ | phase 16: $(|L|,|R|) = (28,42)$ |

This is not an isolated orbit: with the tether depth bound raised to 34, `P-EO`- and `FSE`-violating closed
cycles are found in both ring orientations. Every deep cycle sampled (14 samples, not de-duplicated) has
exactly six $\alpha$-safe phases, of both parities; in the six profiled in detail, five safe phases have
the hub in canonical team $\{0,1\}$ and exactly one has it in $\{2,3\}$, and exactly one safe phase has
$|L|<|R|$.

**Root cause.** `make_closed_true_ueno_20_solver(..., MD=18)` forces every recoloured vertex to lie within
$E_t$-distance 18 of $u_2(t)$. That is exact on `Errera` ($|V(D)|=16$), SAT-verified exact on `T67`, and
no cycle of depth 19–34 exists on `T77`; on `V71_I6C` it silently discards the cycles above. Reproduced
with the repo's own solver and the same lazy 17B cuts, `P-EO` negation on `V71_I6C`:
`MD=18` $\to$ **UNSAT** (the old record), `MD=26` $\to$ **SAT** (exact $R_+$ cycle, $\alpha$-safe phases
`[0,2,4,6,7,14]`). It is the same class of bug as the `MD_K` truncation of $K_{01}/K_{23}$ already
recorded in the handoff.

**Unaffected / surviving.** `K_frozen != empty`: "empty" is UNSAT on `V71_I6C` with depth $\le 34$ in both
orientations, and all sampled deep cycles have $K_{\mathrm{frozen}} = \{1\}$. On the certificate cycle,
checked directly: `L3(a)` ($\min|L| = 3 < 35$), Theorem 22 at all 20 phases, and the hub (§7: the
never-pocketed set is exactly $\{1\}$, with the wall pattern). Lemma 3 itself is untouched: 14 of the 20 phases are still $\alpha$-unsafe, and "all 20 phases $\alpha$-safe" is
UNSAT on `V71_I6C` with depth $\le 30$ (repo solver). Not yet exact: none of the `V71_I6C` UNSAT statements
in this paragraph has been run at full depth $|V|-2 = 69$.

---

## 1. Setting

$T$ is a simple triangulation of $S^2$, $v_0$ a vertex of degree 5 with link cycle $(u_0,\dots,u_4)$,
$D := T - v_0$. A proper 4-colouring $\phi$ of $D$ is *canonical at $r=1$* if
$(\phi(u_0),\dots,\phi(u_4)) = (0,1,0,2,3)$. Put
$$E(\phi) := C_{0,3}(u_2), \qquad E^-(\phi) := C_{0,2}(u_0).$$
The first lock is $u_1 \leftrightarrow_{\{1,2\}} u_3$, the second is $u_1 \leftrightarrow_{\{1,3\}} u_4$;
$X_1(D)$ is the set of colourings with both. $R_+$ swaps $0 \leftrightarrow 3$ on $E$; in the new frame
($r \mapsto r+2$, $(u_0',\dots,u_4') = (u_2,u_3,u_4,u_0,u_1)$) colours transform by
$$\text{off } E:\ 0\mapsto 2',\ 1\mapsto 3',\ 2\mapsto 1',\ 3\mapsto 0'; \qquad \text{on } E:\ 0\mapsto 0',\ 3\mapsto 2'. \tag{$\ast$}$$
No hypothesis on $\kappa(T)$, $\delta(T)$ or chordlessness of the ring is used below.

## 2. Statement

**Theorem 22.** Let $\phi$ be canonical at $r=1$.

**(J) Jordan dichotomy.** Exactly one of the following holds: (i) $E \cap \{u_0,u_4\} \neq \emptyset$;
(ii) $u_1 \leftrightarrow_{\{1,2\}} u_3$.

Assume (ii) from now on, and let $O$ be the component of $D - E$ containing $u_4$,
$S := N_D(E) \cap O$, $\Pi := V(D) \setminus O$.

**(a) Outer region.** $\{u_0,u_1,u_3,u_4\} \subseteq O$ and $D[O]$ is connected.

**(b) Innermost lock wall.** $D[S]$ is connected, $u_1,u_3 \in S$, and $\phi(S) \subseteq \{1,2\}$.
Hence $S \subseteq C_{1,2}(u_1)$: $S$ is a lock chain, and it is the one hugging $E$.

**(c) Pocket.** $\Pi$ is exactly the component of $u_2$ in $D - C_{1,2}(u_1)$. Moreover
$\Pi = E \sqcup \mathrm{holes}(E)$ where $\mathrm{holes}(E)$ is the union of the components of $D-E$
other than $O$; $\Pi \cap C_5(v_0) = \{u_2\}$; and $N_D(\Pi) = S$.

**(d) Trichotomy.** Every $\{0,3\}$-Kempe component $H$ of $\phi$ is exactly one of:
$H = E$; an **island** ($H \subseteq \mathrm{holes}(E)$, containing no ring vertex); or **outer**
($H \subseteq O \setminus S$). $C_{0,3}(u_0)$ and $C_{0,3}(u_4)$ are outer.

**(e) Wall opacity and exact wall transport.** Suppose also $\phi \in X_1(D)$ and $\phi' = R_+\phi$. Then
raw colours are unchanged on $O \sqcup \mathrm{holes}(E)$ (in particular on $S$), and in the new frame
$$E = E^-(\phi') = C'_{0,2}(u_0'), \qquad S \subseteq C'_{1,3}(u_1') \ \text{with}\ u_1' = u_3,\ u_4' = u_1 \in S,$$
i.e. the $\{1,2\}$-wall of $\phi$ **is** the $\{1,3\}$-wall of $\phi'$, and the first-lock pocket of $\phi$
is the second-lock pocket of $\phi'$. (Dually, with $(E^-, \{1,3\}, u_0)$ in place of
$(E,\{1,2\},u_2)$, parts (J)–(d) hold for the second lock.)

**(f) Wall crossing.** Let $\phi_t,\phi_{t+1},\phi_{t+2}$ be consecutive states of an $R_+$-path in $X$,
with walls $S_t, S_{t+2}$ and chains $E_t, E_{t+1}$.
1. $E_{t+1} \cap S_t \neq \emptyset$, and every vertex of it has colour $1$ at time $t$ and $3$ at $t+1$.
2. **Pentagram crossing.** $S_t \cap S_{t+2} \subseteq E_{t+1}$; each such vertex has colours
   $1, 3, 2$ at times $t, t+1, t+2$.
3. If moreover $\phi_{t-1},\dots,\phi_{t+5}$ are on the path, a vertex of $S_t \cap S_{t+2}$ has the forced
   colour window $2,1,3,2,1,3,c$ with $c \in \{0,2\}$ at times $t-1,\dots,t+5$, i.e. $q = 0110110$
   (a backward flip squeezed between two `11`-blocks).

**Provenance.** (J) is the classical Kempe–Heawood Jordan argument and the pocket half of (c) is the
spine's Theorem 6. New here: the wall as the *outer frontier of $E$* and its connectedness (b), the
identification $\Pi = E \sqcup \text{holes}$ with $N_D(\Pi) = S$ (c), the trichotomy (d), pointwise wall
transport (e), and the crossing statements (f) (the inclusion (f.2) was also found independently by a
parallel agent).

## 3. Proof

Work in $T$. Since $E \subseteq V(D)$, $v_0 \notin E$.

**(J), direction (ii) $\Rightarrow$ not (i).** A $\{1,2\}$-path $P$ from $u_1$ to $u_3$ closes up through
$v_0$ to a cycle $\Gamma$ of $T$. At $v_0$ the cycle uses the edges to $u_1$ and $u_3$, so $u_2$ lies on one
side of $\Gamma$ and $u_0,u_4$ on the other (Jordan curve theorem, rotation at $v_0$). $E$ is connected,
contains $u_2$, and is disjoint from $\Gamma$ (colours $0,3$ against $1,2$; $v_0 \notin E$), so it stays on
$u_2$'s side. The converse direction is (b) below.

**(a).** Assume not (i). Let $O^+$ be the component of $T - E$ containing $v_0$. The neighbours
$u_0,u_1,u_3,u_4$ of $v_0$ are not in $E$ ($u_1,u_3$ by colour, $u_0,u_4$ by assumption), so they lie in
$O^+$. Put $O := O^+ \setminus \{v_0\}$. Any $x \in O$ has a path to $v_0$ inside $T[O^+]$; its last vertex
before $v_0$ is one of $u_0,u_1,u_3,u_4$ ($u_2 \in E$), and these four are joined inside $D[O]$ by the ring
edges $u_3u_4, u_4u_0, u_0u_1$. So $D[O]$ is connected and equals the component of $D-E$ containing $u_4$.

**(b).** Let $X' := V(T) \setminus O^+ \supseteq E$. Every component of $T - E$ other than $O^+$ has all its
outside neighbours in $E$, so $T[X']$ is connected; $T[O^+]$ is connected by definition. Thus
$\delta(O^+)$ is a bond of the connected plane graph $T$, and its dual edges form a **simple cycle**
$f_1 e_1 f_2 e_2 \cdots f_n e_n$ of the dual graph (this is the only place planarity enters). Each face
$f_i$ is a triangle with vertices on both sides, so exactly two of its edges, $e_{i-1}$ and $e_i$, are cut
edges and they share the lone vertex of $f_i$. Let $y_i \in O^+$ be the $O^+$-end of $e_i$. If the lone
vertex of $f_i$ is in $O^+$ then $y_{i-1} = y_i$; otherwise $y_{i-1} \neq y_i$ are the two $O^+$-vertices
of $f_i$ and are adjacent. So $(y_1,\dots,y_n)$ is a closed walk in $T[O^+]$ that visits every vertex of
$S^+ := N_T(E) \cap O^+$ (vertices of $X' \setminus E$ have no neighbour in $O^+$).
The only neighbour of $v_0$ in $X'$ is $u_2$, so exactly one $e_{i_0}$ is incident with $v_0$; the faces
on $v_0u_2$ are $(v_0,u_1,u_2)$ and $(v_0,u_2,u_3)$, whose lone vertex is $u_2 \in X'$, so the walk reads
$\dots,u_1,v_0,u_3,\dots$ with a single occurrence of $v_0$. Deleting it leaves a walk from $u_3$ to $u_1$
in $D[O]$ covering $S = S^+ \setminus \{v_0\}$. Hence $D[S]$ is connected and contains $u_1,u_3$.
A vertex $x \in S$ is adjacent to some $e \in E$ and not in $E$; if $\phi(x) \in \{0,3\}$ then $x$ would
belong to the $\{0,3\}$-component of $e$, i.e. to $E$. So $\phi(S) \subseteq \{1,2\}$, whence
$S \subseteq C_{1,2}(u_1) \ni u_3$. This proves (ii), completing (J).

**(c).** $C_{1,2}(u_1)$ is connected, disjoint from $E$ and contains $u_1 \in O$, so
$C_{1,2}(u_1) \subseteq O$; thus $\Pi = V(D)\setminus O$ avoids it, and $D[\Pi] = T[X']$ is connected and
contains $u_2$. Conversely a path in $D - C_{1,2}(u_1)$ from $u_2$ that leaves $\Pi$ must step from some
$a \in \Pi$ to some $b \in O$; distinct components of $T-E$ are non-adjacent, so $a \in E$ and
$b \in S \subseteq C_{1,2}(u_1)$, a contradiction. So $\Pi$ is the component of $u_2$ in
$D - C_{1,2}(u_1)$. The same step shows $N_D(\Pi) = S$, and $\Pi \cap C_5 = \{u_2\}$ by (a).

**(d).** $H \neq E$ is connected and disjoint from $E$, so it lies in one component of $D - E$: a hole, or
$O$; in the latter case it misses $S$ by colour. Ring vertices lie in $O \cup \{u_2\}$.

**(e).** $R_+$ recolours $E$ only. By $(\ast)$ the vertices of $E$ carry $\{0',2'\}$ afterwards and every
neighbour of $E$ outside $E$ (old colour $1$ or $2$) carries $3'$ or $1'$, so $E$ is a full
$\{0',2'\}$-component; it contains $u_2 = u_0'$. $S$ is unrecoloured, connected, coloured $\{1,2\} \mapsto
\{3',1'\}$ and contains $u_3 = u_1'$ and $u_1 = u_4'$. The pocket statements follow because $O$, $S$, $\Pi$
were defined from the vertex set $E$ and the ring alone.

**(f).** (1) If $E_{t+1} \cap S_t = \emptyset$, then by (e) and $(\ast)$ the set $S_t$ is coloured
$\{1',3'\} \mapsto \{3'',0''\}$ at time $t+2$; it is connected and contains $u_4' = u_2''$ and
$u_1' = u_4''$, so $E_{t+2} \ni u_4''$, contradicting $\phi_{t+2} \in X$. A common vertex has a colour in
$\{0',3'\} \cap \{1',3'\}$ at $t+1$, i.e. $3'$, i.e. $1$ at time $t$. (2) $v \in S_t$ has colour in
$\{1',3'\}$ at $t+1$; if $v \notin E_{t+1}$ it has colour in $\{3'',0''\}$ at $t+2$, not in
$\{1'',2''\} \supseteq \phi_{t+2}(S_{t+2})$. So $v \in E_{t+1}$ with $3' \mapsto 2''$. (3) Colour $1$ only
arises from $2$ (off-chain), giving colour $2$ at $t-1$; colour $2$ at $t+2$ is never on a chain so it
becomes $1$, then $3$; and $3$ becomes $0$ or $2$. $\blacksquare$

**Where planarity is used.** Twice: the Jordan step "(ii) $\Rightarrow$ not (i)", and "a bond has a simple
dual cycle" in (b). On `Fisk_Torus` it is the **first** that visibly fails: **236/236** colourings satisfy
(i) *and* (ii) simultaneously. The second would fail for a colouring with "not (i)" (a bond's dual may be
several disjoint non-contractible cycles), but no such colouring exists on `Fisk_Torus` (0/236), so (b) is
vacuous there.

## 4. Corollary 22.1 — the exact gap between `C1-STRONG` and `TRUE_Ueno`

A `C1-STRONG` step at phase $t$ recolours $F_t = E_t \sqcup (\text{some islands}) \sqcup (\text{some outer
interior components})$, by 22(d). Define

| model | flip set $F_t$ |
| :--- | :--- |
| `C1-STRONG` | any union of $\{0,3\}$-components containing $u_2$, no other ring vertex |
| **`C1-POCKET`** | as above, but $F_t \subseteq \Pi_t$ — **no outer component** (islands still allowed, no connectedness) |
| `TRUE_Ueno` | $F_t = E_t$ |

`TRUE_Ueno` $\subseteq$ `C1-POCKET` $\subseteq$ `C1-STRONG`. Equivalently `C1-POCKET` is "wall opacity":
*nothing on or beyond $S_t$ changes colour at step $t$* (22(e) without the connectedness of $F_t$).
Because the two inclusions are monotone, **any UNSAT certificate for `C1-POCKET` is a certificate for
`TRUE_Ueno` that needs no depth parameter.**

**Are the inclusions strict on closed cycles?** `C1-STRONG` $\supsetneq$ `C1-POCKET` on `T67` (§5). But
`C1-POCKET` $=$ `TRUE_Ueno` on closed 20-cycles of all four tube graphs: "a pocket-confined cycle that
recolours a vertex outside $E_t$" is UNSAT on `Errera` and `HB_L5` (full depth) and on `T67` and `T77`
(depth $\le 40$), both orientations. No graph is known where an island is recoloured on a closed cycle, so
on present evidence wall opacity is not a weaker hypothesis than the tether — it is the tether, seen as
"no recolouring beyond $S_t$".

## 5. Three-model contrast (exact SAT, closed 20-cycles, $v_0 = 0$; harness runs use both ring orientations, the verifier one)

Negations tested: `P-EO` = some even and some odd phase both $\alpha$-safe (covers all 100 pairs);
`FSE` = some frozen $z$ with $s_t^{\mathrm{can}}(z)=1$ at an $\alpha$-safe phase; `Kf` = `K_frozen` empty;
`wL3a` = every phase has $|L|>|R|$.

| graph | `C1-STRONG` | `C1-POCKET` | `TRUE_Ueno` |
| :--- | :--- | :--- | :--- |
| `Errera`, `HB_L5` | `P-EO`, `FSE`, `Kf` all UNSAT (no contrast: graphs too small) | all UNSAT | all UNSAT |
| `T67` | `P-EO` SAT, `FSE` SAT, `Kf` SAT, `wL3a` SAT ($\min(|L|-|R|)=6$); **all 190 phase pairs SAT** (incl. `[1,2]`, `[0,5]`) | `[1,2]`, `[0,5]`, `P-EO`, `FSE`, `Kf`, `wL3a` **UNSAT** | UNSAT |
| `T77` | (CEGAR for `FSE` did not converge in $2\cdot10^5$ cuts — not reported) | `P-EO`, `FSE`, `Kf`, `wL3a` **UNSAT** | UNSAT |
| `V71_I6C` | — | (contains `TRUE`, hence SAT for `P-EO`, `FSE`) | depth $\le 34$: `P-EO` **SAT**, `FSE` **SAT** (§R), `Kf` UNSAT |
| `Ring_d7_5r` | not run | not completed | exact-depth re-run not completed — **status open** |

Read this as: *on `T67`, what separates `C1-STRONG` (where every pair of phases can be $\alpha$-safe) from
`TRUE_Ueno` is exactly recolouring beyond the lock wall.* On `V71_I6C` the lemmas are false even for
`TRUE_Ueno` (§R), so no tether property rescues them in general. `L3(b)` was not run under any exact model
on `T67`/`T77`; `FSE` is tested in its whole-fibre form (UNSAT of "frozen $z$, $s_t(z)=1$, phase $t$
$\alpha$-safe"), which does not certify the single-component form `FSE-1(B)`. The `C1-STRONG` witnesses on `T67` necessarily recolour beyond the wall
(the validated `[1,2]` witness in the verifier does so 54 times over the cycle).

## 6. `T67` forensics (ring orientation `get_vertex_cycle(T,0)` only; exact tether encoding with selectors on the tether clauses, depth 40–65, exact because no `T67` cycle is deeper than 18)

**Phase-level minimal cores** (which phases must be tethered for UNSAT; $\tau$ = any phase by the
$\mathbb{Z}_5 \times$ schedule symmetry of `T67`):

| target | minimal sets of tethered phases |
| :--- | :--- |
| `[1,2]` $\alpha$-safe | $\{19\}$ alone; also $\{0,3\}$ |
| `[0,5]` $\alpha$-safe | $\{17,19\}$; also $\{17,18\}$ and $\{0,5\}$ |

**Single tether at $\tau$ only** kills exactly these 9 of the 190 pairs (all of opposite parity):
$(\tau,\tau{+}3)$, $(\tau{+}1,\tau{+}4)$, $(\tau{+}1,\tau{+}16)$, $(\tau{+}2,\tau{+}3)$, $(\tau{+}2,\tau{+}17)$,
$(\tau{+}4,\tau{+}5)$, $(\tau{+}12,\tau{+}17)$, $(\tau{+}16,\tau{+}17)$, $(\tau{+}17,\tau{+}18)$. No single
phase is killed by one tether, and `FSE` (frozen $z$, $s_0(z)=1$, phase 0 safe) survives every single tether.

**Vertex-level minimal cores** (which vertices' flips must be tethered; minimal cores are not unique):

| target, tethered phases | minimal (phase, vertex) cores found |
| :--- | :--- |
| `[1,2]`, $\{19\}$ | `(19,58)`, `(19,59)` — two vertices, `B[1]`, `B[2]` (same core from both search orders) |
| `[0,5]`, $\{0,5\}$ | `(0,61)`, `(5,61)` — `B[4]` twice |
| `[0,5]`, $\{17,19\}$ | `(17,60)`, `(19,59)`, `(19,60)`; also `(17,60)`, `(19,52)`, `(19,59)` |
| `[0,5]`, $\{17,18\}$ | `(17,60)`, `(18,57)`, `(18,58)` |

All but one of these vertices lie on the Errera $B$-ring (57–61), at distance 2 from the far pole $z=56$,
i.e. the collar of the collar of the hub (§7); the exception, 52, is on the adjacent $A$-ring.

**Frozen pole.** `TRUE_Ueno` + "$z=56$ is recoloured at least once" is UNSAT; under `C1-STRONG` it is SAT,
`[1,2]` is SAT with $z$ unfrozen (the witness drags $z$ into $K_{01}$), but `[0,5]` forces $z$ frozen.

## 7. Observation 22.H — the hub (empirical; **not** a theorem)

On every sampled closed `TRUE_Ueno` 20-cycle (`Errera`, `HB_L5`, `T67`, `T77`, `V71_I6C`, `Ring_d7_5r`;
both orientations; 1–3 orbits each) **and on the deep `V71_I6C` counterexample of §R**:

1. $D \setminus (\bigcup_t \Pi_t \cup C_5) $ is **exactly one vertex** $z$ (the *hub*). It is frozen and has
   degree 5 in all cases — and in all cases it is the far pole of the tube (vertex 1 on `Errera`, `HB_L5`,
   `V71_I6C`, `Ring_d7_5r`; 56 on `T67`; 41 on `T77`). On the shallow `V71_I6C` orbits it is one of 6–7
   frozen vertices (the others *do* enter pockets, as $\{1,2\}$-coloured vertices inside holes of $E_t$);
   on the deep cycles $K_{\mathrm{frozen}} = \{1\}$ is the hub alone.
2. $z \in S_t \iff \phi_t(z) \in \{1,2\}$ and $z \in S^-_t \iff \phi_t(z) \in \{1,3\}$: the hub is on a lock
   wall — adjacent to $E_t$ — at every phase where its colour permits it, giving the rigid 4-periodic
   pattern (colour 2: on the $\{1,2\}$-wall; colour 1: on both walls; colour 3: on the $\{1,3\}$-wall;
   colour 0: on neither).
3. No island is ever present: holes of $E_t$ contain only $\{1,2\}$-coloured vertices.

**Hub Conjecture.** On every closed `C1-POCKET` cycle of a planar disk, $\bigcup_t \Pi_t$ misses an
interior vertex. This implies `K_frozen != empty` (target (A)) and is strictly stronger; it is a statement
about five rotating corner pockets failing to cover the disk, with no reference to $\alpha$-fibres.
Caveats: the evidence is sampled `TRUE_Ueno` cycles only (which coincide with `C1-POCKET` cycles on the
four tube graphs, §4); the hub has always been the far pole of a tube-like graph; and the $\alpha$-lemmas
that looked equally unbroken on the same graphs are now refuted.

## 8. Hostile-referee audit

| attack | outcome |
| :--- | :--- |
| **`V71_I6C`** (I6C, no symmetry about $v_0$) | Theorem 22(a)–(f) asserted on 3 orbits × 20 phases × 2 orientations and on the deep counterexample: pass (holes are non-empty here: 215–220 hole-vertex incidences, so (c)–(d) are exercised non-trivially). Hub observation: pass. **The bridge lemmas themselves fail here (§R).** |
| **`Ring_d7_5r`** (`CLEAN_I6C`) | 22(a)–(f): pass on 1 orbit × 2 orientations. Hub: pass. Bridge lemmas with exact depth: **not completed — open**; the `MD=18` record for this graph should be treated as unverified. |
| **`Fisk_Torus`** ($g=1$) | (J) is violated by 236/236 colourings (chain reaches $\{u_0,u_4\}$ **and** $u_1 \leftrightarrow_{\{1,2\}} u_3$): the Jordan step "(ii) $\Rightarrow$ not (i)" fails. Parts (a)–(f) are vacuous there (no colouring has "not (i)"). |
| **`C1-STRONG`** | 22(J)–(d),(f.2 as colour bookkeeping) are static and hold for any colouring with the first lock; they therefore **cannot** separate the models. What separates them is 22(e): the validated `T67` `[1,2]` witness violates wall opacity. Theorem 22 is the *definition-level* gap, the SAT table is the evidence that the gap is what matters. |
| Vacuity of hypotheses | 22 needs only the first lock; on `C_1(Errera)` it applies to 8/12 colourings and (J) splits 12/12 correctly. |
| Is `C1-POCKET` really weaker than `TRUE`? | As a definition yes (islands may be recoloured). On closed 20-cycles of the four tube graphs **no**: the two models coincide (§4). No example of a recoloured island on a closed cycle is known. |
| Soundness of the lazy pocket cut | If every vertex of the model's wall $S$ keeps a colour in $\{1,2\}$ then, $D[S]$ being connected through $u_1$ (22(b)), $S \subseteq C'_{1,2}(u_1)$ and the new pocket lies in the component of $u_2$ in $D - S$, which is the old $\Pi$ (22(c)). So the clause "flip of $v \notin \Pi \Rightarrow$ some wall vertex carries an active colour" is valid in every `C1-POCKET` cycle. |
| Two independent encoders | `tether_forensics.Lab` (used for §5–§6) and the repo's `make_closed_true_ueno_20_solver(tether=False)` + `add_pocket_cuts_22` (verifier [6], [8]) agree on every `Errera`/`HB_L5`/`T67` query that both ran. |
| Independent reviewer | A separate reviewer re-derived the §R certificate with its own script (rotation, both locks, exact flip sets, whole-fibre brute force, $(|L|,|R|)$, $\kappa=5$/I6C) and re-checked the proof of Theorem 22 and the soundness of the pocket cut; it could not break any of the three. Its objections to the surrounding claims are incorporated in this version. |

**What Theorem 22 does not do.** It proves no bridge lemma (and §R shows the $\alpha$-bridge lemmas are not
there to be proved), and it gives no reason why the pockets fail to cover the disk. The Tether Reduction is
a finite computation on four graphs, all of which carry their closed cycles at a 5-fold-symmetric pole.

**Referee notes on the inherited record** (found while auditing, not fixed here):

1. *Evidence base is narrow.* Taking any other degree-5 vertex as $v_0$ (exact tether, `MD = |V|-2`), **no
   closed 20-cycle exists at all**: `Errera` (both other symmetry classes), `HB_L5` (the other class), `T67` (all 20 other vertices
   that were run; the 6 vertices of the Errera cap, 56 and 62–66, were not completed), `T77` (40 of the 41
   others; the 41st is the second pole $v_0=41$, which behaves like pole 0). All orbit evidence comes from
   poles of tube-like graphs.
2. *`MD=18` is a depth truncation of $E_t$, and it is not exact on `V71_I6C`* (§R). Any UNSAT claim made
   with it on `V71_I6C` or `Ring_d7_5r` — `P-EO`, `FSE`, `L3`, `K_frozen`, the `[t,t+5]` cosets — must be
   re-run with `MD = |V|-2`, or through `C1-POCKET`, which has no depth parameter.
3. *Section [3] of the verifier* still asserts `FSE`/`L3(b)` on the one shallow `V71_I6C` orbit the `MD=18`
   search returns. That assertion is true of that orbit and says nothing about the graph.
4. *Section [4] of the verifier* ran `P-EO`, `L3(a)`, `L3(b)` on `HB_L5` with `MD=18` although
   $|V(D)| = 26$; it now uses `MD = |V|-2`. Its `L3(b)` test still constrains phase 0 only, which is
   without loss of generality only because `Errera` and `HB_L5` have the 5-fold symmetry that makes a
   time shift a symmetry of the model.
5. *$L = 20$ only.* Theorem 5 gives $20 \mid L$ when a frozen vertex exists, not $L = 20$. No encoding in
   the repo searches $L = 40$ or longer.

## 9. Candidate mechanisms tested and refuted this round (do not re-attempt)

| candidate | holds on | refuted by |
| :--- | :--- | :--- |
| **`P-EO`, `L1`, `L4`, `FSE`, `FSE-1(B)`, `L3(b)`** | `P-EO`/`L1`/`L4`/whole-fibre `FSE`: exact on `Errera`, `HB_L5`, `T67`, `T77`. `L3(b)`: exact on `Errera`, `HB_L5` only. `FSE-1(B)`: orbit samples only | `V71_I6C` deep closed cycle, §R |
| **Ring dominance** $k(v) \ge m$ (equivalently $W(v) \le W(\text{ring})$, or "no vertex is canonically 0 more than $2/5$ of the time") | `Errera`, `HB_L5`, `T67` (and separates `TRUE` from `C1-STRONG` on `T67`) | closed `TRUE` cycles with $k(v)\le 3$ on `T77`, `V71_I6C`, `Ring_d7_5r` |
| **Flip bound** $f(v)+b(v) \le m$ | same three | $\ge 5$ flips on `T77`, `V71_I6C`, `Ring_d7_5r` |
| **No triple hold** (no vertex flips forward at 3 consecutive steps) | same three | 4 consecutive forward flips on `T77`, `V71_I6C` |
| Ring dominance + flip bound as *the* mechanism | — | `C1-STRONG` + both still admits `[1,2]` on `T67` |
| One tethered phase suffices for `FSE` | — | SAT for every single $\tau$ on `T67` |
| Keystone unlock (a vertex adjacent to $E_t$ and to $C_{0,3}(u_0)\cup C_{0,3}(u_4)$ lies on every lock chain, so flipping its $\alpha$-domain unlocks) | the cut-vertex part is true (Jordan) | the unlock part fails: flipping the domain can sever $E_t$ itself (`Errera` $t=2$) |

## 10. Reproduce

```
export PYTHONPATH=NewIdeas/ueno_jordan_tether
python3 NewIdeas/ueno_jordan_tether/verify_core_spine.py          # sections [1]-[7], ~15 s
python3 NewIdeas/ueno_jordan_tether/verify_core_spine.py --t67    # + section [8], ~60-90 s more
python3 NewIdeas/ueno_jordan_tether/tether_forensics.py CMD ...   # everything else quoted above
```

Verifier: [1] the 236/236 torus violation; [4] bridge lemmas on `Errera`/`HB_L5`, now at exact depth;
[5] 22(J)–(f) on full `C_1(Errera)` and on all 20 phases of the `Errera`, `HB_L5`, `V71_I6C` orbits, plus
the hub regression; [6] `C1-POCKET` UNSAT certificates on `Errera`/`HB_L5`; **[7] the §R counterexample,
from scratch, plus Theorem 22 and the hub on it**; [8] (`--t67`) a `T67` `C1-STRONG` `[1,2]` witness
validated from scratch (Kempe-closed flip sets, $\alpha$-safety at phases 1 and 2, recolouring beyond the
wall) against `C1-POCKET` UNSAT for `[1,2]`, `[0,5]`, `P-EO`, `FSE`, `Kf`.

`tether_forensics.py` subcommands and the claim each reproduces:

| command | reproduces |
| :--- | :--- |
| `contrast T67 40`, `contrast T77 40` | §5 table rows (`C1-STRONG` on `T77` may not converge) |
| `islands GRAPH [MD]` | §4: `C1-POCKET` $=$ `TRUE_Ueno` on closed cycles |
| `cores`, `single` | §6 phase cores, vertex cores, single-tether pair table |
| `deep V71 34 4` | §R: deep cycles in both orientations, their safe phases, `Kf`, "all 20 safe" |
| `rootcause` | §R: repo solver, `MD=18` UNSAT versus `MD=26` SAT |
| `poles GRAPH` | §8 note 1: other degree-5 poles |

Not reproduced by a committed script: the §9 winding/flip-count refutations (ring dominance, flip bound,
consecutive forward flips) and the hub survey on `T67`/`T77`/`Ring_d7_5r` orbits; these were one-off
scratch runs.
