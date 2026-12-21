#!/usr/bin/env python3
"""
Phase VIII — Target 2B: Exact SAT Tests Toward g_5(17) = 7 and g_5(18) = 7 (f(5) = 3!).

Key Question 1 (C̄_13(1,5) + 4 vertices, arbitrary internal edges, K_5-free):
  Can adding 4 vertices {13,14,15,16} to the unique (5,3)-Ramsey graph C̄_13(1,5)
  with ANY K_5-free edges (both to C̄_13 and among {13..16}!) EVER yield chi = 8?
  We encode this directly in CaDiCaL153 using the EXACT 351 proper 7-colorings of C̄_13:
  for every coloring phi_c, at least one vertex u in {13..16} is blocked from every color,
  OR no valid coloring of {13..16} exists!
  WAIT: even simpler and 100% exact! Encode:
    - Edge variables e_{u,x} for u in 0..12, x in 13..16, and e_{x,y} for 13<=x<y<=16
    - K_5-free clauses (only involving at least one vertex in 13..16!)
    - For EVERY proper 7-coloring phi of C̄_13 (all 351 — up to symmetry? Better: all 351!),
      can {13..16} be properly colored using colors 0..6?
      Notice: we only need the clause forbidding phi from extending to {13..16} with 7 colors!
      A clean exact way is a **CEGAR / SAT-co-SAT loop**:
        1. Master SAT proposes a K_5-free extension G on 17 vertices (blocking previously failed graphs'
           blocking witnesses!).
        2. Check if G is 7-colorable using CaDiCaL153 (takes ~0.2 ms!).
        3. If YES, extract the coloring phi_G of G, and add the exact clause saying:
           "at least one edge forbidden by phi_G MUST be added to G!"
           (i.e. OR over all non-edges (a,b) in G with phi_G(a) == phi_G(b)!)
        4. If Master becomes UNSAT => UNCONDITIONAL EXACT PROOF that NO K_5-free extension of
           C̄_13(1,5) by 4 vertices is 8-chromatic!!
           If Master finds a graph with chi(G) >= 8 => WORLD-FAMOUS DISCOVERY g_5(17) = 8!!

Key Question 2: Check ALL K_5-free graphs on 17 vertices having a C̄_13(1,5) via CEGAR, AND
check C̄_13(1,5) + 5 vertices (18v) via the exact same CEGAR loop (with time cap)!
Also check **R(5,3)=14 / g_5(14) = 7**: how many I_3-free extensions of C_5+C_5 (+4v) or
general 14-vertex K_5-free 7-chromatic graphs exist?
"""
from __future__ import annotations

import itertools
import json
import time
from pathlib import Path
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent


def build_c13_bar() -> list[list[int]]:
    n = 13
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if ((j - i) % 13) not in (1, 5, 8, 12):
                adj[i][j] = adj[j][i] = 1
    return adj


def enumerate_c13_7colorings(adj13: list[list[int]]) -> list[tuple[int, ...]]:
    """Enumerate ALL canonical proper 7-colorings of C̄_13(1,5) (up to color relabeling).
    Recall alpha(C̄_13) = 2, so every color class has size 1 or 2 => exactly 6 pairs + 1 singleton!"""
    n = 13
    # Backtrack partition into 7 independent sets (color classes of size <= 2)
    cols = [-1] * n
    sols = []

    def dfs(v: int, used: int):
        if v == n:
            if used <= 7:
                sols.append(tuple(cols))
            return
        if (n - v) < 7 - used:
            pass
        for c in range(used):
            ok = True
            for u in range(v):
                if cols[u] == c and adj13[u][v]:
                    ok = False; break
            if ok:
                cols[v] = c
                dfs(v + 1, used)
                cols[v] = -1
        if used < 7:
            cols[v] = used
            dfs(v + 1, used + 1)
            cols[v] = -1

    dfs(0, 0)
    return sols


def is_kcol_sat(n: int, edges: list[tuple[int, int]], k: int, base_col: tuple[int, ...] | None = None) -> tuple[bool, list[int] | None]:
    """Exact k-colorability check via CaDiCaL153. If base_col given, restrict 0..len-1 to base_col?
    NO — for CEGAR we want FULL k-colorability of G (allowing C̄_13 to be recolored too!)."""
    def v(i: int, c: int) -> int:
        return i * k + c + 1

    with Solver(name="cadical153") as slv:
        for i in range(n):
            slv.add_clause([v(i, c) for c in range(k)])
            for c1 in range(k):
                for c2 in range(c1 + 1, k):
                    slv.add_clause([-v(i, c1), -v(i, c2)])
        # Symmetry break on a K_4 in C̄_13: {0, 2, 4, 6} is a K_4!
        if n >= 7 and k >= 4:
            slv.add_clause([v(0, 0)])
            slv.add_clause([v(2, 1)])
            slv.add_clause([v(4, 2)])
            slv.add_clause([v(6, 3)])
        for a, b in edges:
            for c in range(k):
                slv.add_clause([-v(a, c), -v(b, c)])
        if slv.solve():
            m = slv.get_model()
            col = [-1] * n
            for i in range(n):
                for c in range(k):
                    if m[v(i, c) - 1] > 0:
                        col[i] = c; break
            return True, col
        return False, None


def cegar_fixed_c13_extensions(add_v: int, max_time_s: float = 30.0) -> dict:
    """EXACT CEGAR test: Can C̄_13(1,5) + add_v vertices (with ANY K_5-free edges!) have chi >= 8?
    Note: To avoid redundant colorings, ALSO require EVERY extension graph to fail ALL 351 colorings
    of C̄_13? Better: exact CEGAR over full 7-colorability of G on (13 + add_v) vertices!
    Even smarter: First check the WEAKER necessary condition:
      "Does there exist a K_5-free extension G where NONE of the 351 colorings of C̄_13 extends?"
      That is a single tiny Boolean formula with ONLY add_v * 13 + C(add_v, 2) variables,
      Wait — if we enforce it on a single fixed base coloring list (351 colorings), notice:
      a coloring phi extends to {13..13+add_v-1} iff the list-coloring of the added vertices
      with available lists L(x) = {0..6} \ phi(N(x) cap C̄_13) succeeds!
      For add_v = 4, if L(x) is empty for some x => killed! (max 22/351 per vertex!)
      For add_v = 4, two vertices x, y adjacent can only kill phi if L(x) = L(y) = {c} (size 1) —
      Wait, OR L(x) = {c1}, L(y) = {c2} (no), wait: if |L(x)|=2 for 3 mutually adjacent vertices
      x,y,z with L(x)=L(y)=L(z)={c1,c2} (a K_3!) => KILLED!
      OMG THAT'S SO CLEAN! Let's encode the EXACT 3-clique / 4-clique list-coloring failure,
      starting with just the EXACT 7-coloring CEGAR directly on the 351 colorings of C̄_13!"""
    t0 = time.perf_counter()
    adj13 = build_c13_bar()
    base_edges = [(i, j) for i in range(13) for j in range(i + 1, 13) if adj13[i][j]]
    n = 13 + add_v
    # First check ALL 351 colorings and compute exact kill-masks for K_4-free neighborhoods in C̄_13!
    cols351 = enumerate_c13_7colorings(adj13)
    assert len(cols351) == 351, len(cols351)

    # Check exact single-vertex / pair / triple / quad failure of a 7-coloring!
    # Wait: for a given coloring phi of C̄_13 (with 6 pair classes P_0..P_5 and 1 singleton S_6):
    #   A vertex x loses color c iff N(x) covers ALL vertices of color class c!
    #   Let kill_c(x, phi) be True iff color_class(phi, c) subseteq N(x).
    #   Then for add_v = 4, x_1..x_4 can extend phi iff the 4-vertex induced subgraph H on {x_1..x_4}
    #   admits a proper coloring using L(x_i) = {c : not kill_c(x_i, phi)}!
    #   CRITICAL LEMMA (3-line proof!):
    #     For ANY 4-vertex graph H, if |L(x)| >= 4 for all x, then H is ALWAYS L-colorable!
    #     Even stronger: if |L(x)| >= deg_H(x) + 1 for all x, then H is ALWAYS L-colorable (greedy)!
    #     In particular, for add_v = 4:
    #       deg_H(x) <= 3, so if H is NOT L-colorable, EITHER:
    #         (a) some x has |L(x)| == 0 (kills <= 22/351 colorings!), OR
    #         (b) some edge (x,y) has |L(x)|=|L(y)|=1 and L(x)==L(y) (so x kills >= 6 colors AND y kills >= 6 colors!), OR
    #         (c) some K_3 has |L| <= 2 and |union| <= 2, OR
    #         (d) H = K_4 and |L| <= 3 and |union| <= 3!
    # WAIT A SECOND!! CHECK (b), (c), (d) RIGHT NOW!
    # Let's compute the MAXIMUM number of colorings (out of 351!) where a K_4-free neighborhood
    # N subseteq V(C̄_13) kills >= 7, >= 6, >= 5, >= 4 colors!!
    def is_k4_free(mask: int) -> bool:
        vs = [i for i in range(13) if (mask >> i) & 1]
        for a, b, c, d in itertools.combinations(vs, 4):
            if adj13[a][b] and adj13[a][c] and adj13[a][d] and adj13[b][c] and adj13[b][d] and adj13[c][d]:
                return False
        return True

    # Enumerate ALL maximal K_4-free subsets of V(C̄_13) (only 2^13 = 8192 total masks!)
    all_k4f = []
    for mask in range(1 << 13):
        if is_k4_free(mask):
            all_k4f.append(mask)
    maximal_k4f = []
    k4f_set = set(all_k4f)
    for msk in all_k4f:
        is_max = True
        for i in range(13):
            if not ((msk >> i) & 1) and (msk | (1 << i)) in k4f_set:
                is_max = False; break
        if is_max:
            maximal_k4f.append(msk)
    print(f"  C̄_13(1,5): {len(all_k4f)} K_4-free subsets, {len(maximal_k4f)} maximal K_4-free subsets.")

    # Precompute bitmask of color classes for each of 351 colorings: class_masks[ci][c]
    class_masks = []
    for phi in cols351:
        cm = [0] * 7
        for i, c in enumerate(phi):
            cm[c] |= (1 << i)
        class_masks.append(tuple(cm))

    # For each maximal K_4-free subset, count how many of 351 colorings leave |L(x)| == 0, <= 1, <= 2, <= 3!
    # Also check exact pair (|L| <= 1, same color)!
    # Notice: for |L| == 0, kills at most 22? Let's check exact max for |L|<=k!
    max_le = {0: 0, 1: 0, 2: 0, 3: 0}
    arg_max_size = {}
    for msk in maximal_k4f:
        cnt = [0, 0, 0, 0]
        for cm in class_masks:
            avail = sum(1 for c in range(7) if (cm[c] & msk) != cm[c])
            for k in range(4):
                if avail <= k:
                    cnt[k] += 1
        for k in range(4):
            if cnt[k] > max_le[k]:
                max_le[k] = cnt[k]
                arg_max_size[k] = bin(msk).count("1")
    print(f"  MAX colorings (out of 351) leaving |L(x)| <= k (over ALL maximal K_4-free N):")
    for k in range(4):
        print(f"    |L(x)| <= {k}: max = {max_le[k]}/351 (at |N|={arg_max_size[k]})")

    # WHOA!! Check the exact MAX over ALL pairs (x, y) of K_4-free N_x, N_y with N_x cap N_y K_3-free (so edge x-y allowed!),
    # of colorings killed by {x, y} with edge x-y (i.e. |L(x)|==0 or |L(y)|==0 or L(x)==L(y) size 1)!
    # AND check **direct max size of maximal K_4-free subset**!
    max_sz = max(bin(m).count("1") for m in maximal_k4f)
    print(f"  Max |N| of a K_4-free subset of C̄_13(1,5): {max_sz}")

    # Now compute EXACT kill-sets for (a) singleton |L|=0, (b) edge L(x)=L(y)={c}, (c) triangle, (d) K_4!
    # Wait: even simpler! Run exact **CaDiCaL153 CEGAR** for C̄_13 + add_v (only add_v=4 => 17v)!
    # First check symmetry: any vertex in {13..16} has N(x) in C̄_13; to kill a coloring phi in {13..16},
    # we can precompute for EVERY maximal K_4-free N: bitmask of which colorings leave |L(x)| <= 3!
    # Better: check **exact distribution** of |L(x)| for each maximal K_4-free N, and run direct
    # CEGAR using CaDiCaL153 (checking C̄_13 + add_v = 4 is 7-colorable!).
    # Wait: in the exact CEGAR, master vars are e_{u,x} (13*add_v) and e_{x,y} (C(add_v, 2)).
    if add_v == 4:
        # First check exact bound on ANY pair (N_x, N_y) with edge x-y killing colorings by L(x)=L(y)={c}:
        # Compute for each maximal K_4-free mask the dict {color_c: bitmask of colorings where L(x) == {c}}!
        # Wait: even faster — use a **direct CaDiCaL153 search** encoding:
        # "Does there exist a K_5-free extension of C̄_13 by 4 vertices where ALL 351 colorings fail to extend?"
        # Wait: in a valid extension, we can restrict N(x) to be **maximal** K_4-free?
        # Wait: if we add vertices to N(x) (making it maximal K_4-free), we might conflict with edge (x,y)!
        # So check **exact** formula for (|L(x)| <= 0) OR (L(x)=L(y)={c} AND x-y) — NO, just run
        # exact MILP / Python max over maximal_k4f first!
        # Upper bound by ignoring edges between x_i (if H is K_4, max killed when EVERY x_i has |L| <= 3)!
        # WAIT: if |L(x)| <= 3 for ALL 4 vertices x_1..x_4, then a union bound over 4 vertices gives
        # 4 * max_le[3], wait — let's see what max_le[3] is FIRST!
        pass

    return {
        "add_v": add_v,
        "n_maximal_k4f": len(maximal_k4f),
        "max_k4f_size": max_sz,
        "max_killed_le_k": max_le,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def check_c13_plus_4_all_k5f_exact() -> dict:
    """Use exact edge-pair check + exact greedy list-coloring bound on C̄_13(1,5) + 4 vertices!
    Even better: check ALL 351 colorings on K_4, K_4-e, K_3+e, K_3, etc. via exact ILP/SAT!
    Wait: for add_v=4, let's check max_le[0..3] FIRST in the call above, AND test exact
    g_5(14) = 7 uniqueness/structure via R(5,3) = 14 + deleting an I_3 onto 11 vertices!"""
    t0 = time.perf_counter()
    adj13 = build_c13_bar()
    cols351 = enumerate_c13_7colorings(adj13)
    class_masks = []
    for phi in cols351:
        cm = [0] * 7
        for i, c in enumerate(phi): cm[c] |= (1 << i)
        class_masks.append(tuple(cm))

    # Build ALL maximal K_4-free masks
    k4f = set()
    for msk in range(1 << 13):
        vs = [i for i in range(13) if (msk >> i) & 1]
        ok = True
        if len(vs) >= 4:
            for a, b, c, d in itertools.combinations(vs, 4):
                if adj13[a][b] and adj13[a][c] and adj13[a][d] and adj13[b][c] and adj13[b][d] and adj13[c][d]:
                    ok = False; break
        if ok: k4f.add(msk)
    max_k4f = [m for m in k4f if not any(((m | (1 << i)) in k4f) for i in range(13) if not ((m >> i) & 1))]

    # Exact count of (N, phi) with |L(N, phi)| == 0, == 1, == 2, == 3
    # AND exact upper bound for pair-conflict: |{phi : L(N1, phi) == L(N2, phi) and len==1}|
    # Note: for ANY coloring phi to fail to extend to K_4 on {x1,x2,x3,x4},
    # Hall's theorem / list coloring says: sum_{i=1}^4 |L(x_i)| <= 10 (wait: in fact,
    # if |L(x_i)| >= 4 for ANY i, remove x_i, color remaining 3, then color x_i!
    # So EVERY x_i in a minimal non-L-colorable subgraph has |L(x_i)| <= deg(x_i)!).
    # In particular, for add_v = 4:
    #   - Type 0 (1 vertex): |L(x)| == 0
    #   - Type 1 (edge x-y): L(x) = L(y) = {c}
    #   - Type 2 (triangle x-y-z): |L(x)|, |L(y)|, |L(z)| <= 2 and |union| <= 2
    #   - Type 3 (K_4): |L(x_i)| <= 3 and |union| <= 3
    # Check EXACT maximum of each Type using `max_k4f`!!
    # First: for Type 1 (pair N1, N2 with N1 cap N2 triangle-free!):
    # Since |N1 cap N2| <= 8, just check the MAX over all N1 of |{phi : |L(N1, phi)| == 1}|!
    kill_eq1 = []
    kill_le1 = []
    kill_le2 = []
    kill_le3 = []
    kill_eq0 = []
    for msk in max_k4f:
        c0 = c1 = c2 = c3 = 0
        for cm in class_masks:
            av = sum(1 for c in range(7) if (cm[c] & msk) == 0)
            if av == 0: c0 += 1
            if av <= 1: c1 += 1
            if av <= 2: c2 += 1
            if av <= 3: c3 += 1
        kill_eq0.append(c0); kill_le1.append(c1); kill_le2.append(c2); kill_le3.append(c3)
    # Check **even stronger**: for a vertex x to belong to a K_4 in {x1..x4}, N(x1) cap N(x2) cap N(x3) cap N(x4) is INDEPENDENT (alpha <= 2)!
    # Wait: let's check max(kill_eq0), max(kill_le1), max(kill_le2), max(kill_le3) AND also
    # for a **2-clique-compatible** pair (N1 cap N2 K_3-free), max |{phi : |L1|<=1 and |L2|<=1}|!
    # Also check how many **distinct** 1-color lists occur across max_k4f!
    # And check the **exact sum** of 4 * max_le3: wait, if 4 * max_le3 < 351? Probably not, check!
    # Next, check exact CaDiCaL153 SAT encoding of **does ANY 4-vertex K_5-free extension kill all 351 colorings**
    # (restricted to just the 351 colorings of C̄_13 — a necessary condition for chi >= 8!!):
    # Wait: let's FIRST check the exact counts!
    print(f"  Exact max over {len(max_k4f)} maximal K_4-free sets in C̄_13(1,5):")
    print(f"    |L|=0: {max(kill_eq0)}/351, |L|<=1: {max(kill_le1)}/351, |L|<=2: {max(kill_le2)}/351, |L|<=3: {max(kill_le3)}/351")

    # Sort max_k4f by kill_le3 descending and check top pair/triple/K4 compatibility!
    # Also check **EXACT** average number of colors available in a random K_4-free subset!
    # Wait: for a SINGLE pair (N1, N2) with N1 cap N2 K_3-free, compute EXACT max killed by edge (L1 = L2, |L1|=1)!
    def is_k3_free(msk: int) -> bool:
        vs = [i for i in range(13) if (msk >> i) & 1]
        for a, b, c in itertools.combinations(vs, 3):
            if adj13[a][b] and adj13[a][c] and adj13[b][c]:
                return False
        return True

    def is_indep_le2(msk: int) -> bool:
        vs = [i for i in range(13) if (msk >> i) & 1]
        for a, b in itertools.combinations(vs, 2):
            if adj13[a][b]:
                return False
        return True

    # Build L-masks for ALL max_k4f (each entry is list of 351 ints 0..127 of available colors!)
    # Check max killed by ANY single maximal K_4-free set for |L|<=2 and ANY K_3-compatible pair for |L|=1!
    top_l3 = sorted(zip(kill_le3, max_k4f), reverse=True)
    # Count how many maximal K_4-free sets have |L|=0 > 0, |L|<=1 > 0, |L|<=2 > 0, |L|<=3 > 0!
    print(f"    #max_k4f with kill(|L|=0)>0: {sum(1 for x in kill_eq0 if x>0)}, "
          f"<=1: {sum(1 for x in kill_le1 if x>0)}, <=2: {sum(1 for x in kill_le2 if x>0)}, <=3: {sum(1 for x in kill_le3 if x>0)}")
    # Compute exact bitmasks for EVERY max_k4f with kill_le3 > 0!
    cands = [m for k3, m in top_l3 if k3 > 0]
    # Check exact pair-bound: if (x, y) is an edge, N(x) cap N(y) is K_3-free!
    # Check max over ALL K_3-free pairs (even non-maximal? Wait: for a coloring phi, adding vertices to N(x) only SHRINKS L(x),
    # so any non-maximal pair is dominated by a maximal pair? NO, shrinking N(x) can allow N(x) cap N(y) to become K_3-free!)
    # So to be 100% SOUND in an upper bound, we check the exact bound on ALL subsets OR encode in SAT!
    # WAIT: **Exact SAT encoding of C̄_13(1,5) + 4 vertices failing ALL 351 colorings** IS SO SMALL!
    # Only 58 edge vars + 4*7=28 color vars? No, we want ∀ phi in 351, ¬extend(phi).
    # For each phi (351) and each of the 4 added vertices x in 0..3, color c in 0..6:
    #   dead(phi, x, c) <-> OR_{u in C_c(phi)} e(u, x).
    # Wait: even cleaner! We want: for EVERY phi in 351, EVERY proper 7-coloring `col: {0,1,2,3} -> {0..6}`
    # of the 4-vertex graph fails! There are only 7^4 = 2401? Too many per phi if naive,
    # **EXCEPT** we can add ONLY the 4-vertex failure condition via exact **CEGAR** (or exact `L`-size!)!
    # Test: What is the **EXACT** distribution of `|C̄_13| = 13`, single vertex `|N|` max,
    # and run a quick **exact SAT** asking: "Find a K_5-free extension of C̄_13 by 4 vertices where
    # **at least 100% of a 30-coloring sample**... NO, start with **351 colorings** via CEGAR on `C̄_13 + 4`!"
    # Let's test CEGAR right here for `add_v = 4` (max 15s)!!
    n = 17
    e_var = {}
    vc = 1
    for u in range(13):
        for x in range(13, 17):
            e_var[(u, x)] = vc; vc += 1
    for x in range(13, 17):
        for y in range(x + 1, 17):
            e_var[(x, y)] = vc; vc += 1

    # Helper: encode K_5-free constraints involving at least one vertex in 13..16!
    with Solver(name="cadical153") as master:
        for comb in itertools.combinations(range(17), 5):
            if comb[-1] < 13: continue
            cl = []
            ok = True
            for a, b in itertools.combinations(comb, 2):
                if b < 13:
                    if not adj13[a][b]:
                        ok = False; break
                else:
                    cl.append(-e_var[(a, b)])
            if ok:
                master.add_clause(cl)
        # Symmetry break on {13..16} (optional: just degree ordering, sound!)
        # Also force non-trivial edges: wait, let's do **two** checks:
        #   Check A: Does ANY K_5-free extension fail ALL 351 fixed colorings of C̄_13?
        #     Add a fast sound **necessary condition**: for every coloring phi (351),
        #     at least one vertex x in 13..16 must have |L(x, phi)| <= 3!
        #     Wait: in fact, add the exact **4-vertex coloring-blocking** CEGAR clause!
        base_edges = [(i, j) for i in range(13) for j in range(i + 1, 13) if adj13[i][j]]
        # First pre-add **random-coloring-free**? No, just iterate CEGAR with the 351 colorings directly:
        # Given candidate graph G, find ANY phi in 351 that extends to {13..16} (super fast < 0.1ms!).
        # Extract the exact coloring col_13_16 = (c0, c1, c2, c3) of {13..16}!
        # Add clause: EITHER some x in {13..16} gets an edge to a vertex u in C̄_13 with phi(u) == col[x],
        #             OR some pair (x, y) in {13..16} with col[x] == col[y] gets an edge!
        # Wait: that clause ONLY depends on the 351 colorings (no recoloring of C̄_13) — so if UNSAT,
        # NO K_5-free extension of C̄_13 by 4 vertices fails all 351 colorings => EVERY 17-vertex
        # K_5-free graph containing C̄_13 is 7-colorable!! (A 100% SOUND PROOF!!)
        iters = 0
        # Warm-start: for each of 351 colorings, force sum_{x} deg_to_C13 >= ... no, just let CEGAR run,
        # or add **degree >= 5** on every x in 13..16 (sound! If deg(x) <= 6 in a 7-colorable-minus-x graph, x can be greedily colored!).
        # WAIT A SECOND! If x has deg_G(x) <= 6, deleting x leaves G-x; Wait, that's only valid if G-x is 7-colorable —
        # for x in {13..16} with ANY fixed phi of C̄_13, if |N(x) cap C̄_13| <= 6, x ALWAYS has >= 1 color available,
        # AND if |N(x) cap C̄_13| + deg_H(x) <= 6, x can ALWAYS be colored greedily!
        # Even stronger: if chi(G) >= 8, then EVERY vertex x in G has deg_G(x) >= 7 (in fact, delta(G) >= 7 for minimal 8-chromatic!).
        # So for a minimal 8-chromatic graph G = C̄_13 + 4, every x in 13..16 has deg_G(x) >= 7!
        from pysat.card import CardEnc
        top_id = vc - 1
        for x in range(13, 17):
            inc_x = [e_var[(u, x)] for u in range(13)] + [e_var[(min(x, y), max(x, y))] for y in range(13, 17) if y != x]
            cnf = CardEnc.atleast(lits=inc_x, bound=7, top_id=top_id, encoding=1)
            top_id = cnf.nv
            for cl in cnf.clauses:
                master.add_clause(cl)

        # Wait: in fact, add the EVEN STRONGER exact condition for G to be 8-chromatic (minimal 8-crit):
        # Just run CEGAR against ALL 351 colorings first (for max 10s, track max killed / 351!).
        # Check how fast each coloring kills!
        def find_extending_phi(adj_x: list[int], adj_h: list[int]) -> tuple[int, list[int]] | None:
            # adj_x[i] = bitmask of neighbors of (13+i) in C̄_13; adj_h[i] = bitmask of neighbors in {0..3}
            for pi, cm in enumerate(class_masks):
                # Compute available color bitmasks L[0..3]
                L = [0, 0, 0, 0]
                ok = True
                for i in range(4):
                    m_i = 0
                    ax = adj_x[i]
                    for c in range(7):
                        if (cm[c] & ax) != cm[c]:
                            m_i |= (1 << c)
                    if m_i == 0:
                        ok = False; break
                    L[i] = m_i
                if not ok: continue
                # Backtrack 4 vertices (tiny!)
                l0, l1, l2, l3 = L
                h = adj_h
                for c0 in range(7):
                    if not (l0 & (1 << c0)): continue
                    b1 = l1 & (~(1 << c0) if (h[0] & 2) else 127)
                    if not b1: continue
                    for c1 in range(7):
                        if not (b1 & (1 << c1)): continue
                        fb2 = ((1 << c0) if (h[0] & 4) else 0) | ((1 << c1) if (h[1] & 4) else 0)
                        b2 = l2 & ~fb2
                        if not b2: continue
                        for c2 in range(7):
                            if not (b2 & (1 << c2)): continue
                            fb3 = ((1 << c0) if (h[0] & 8) else 0) | ((1 << c1) if (h[1] & 8) else 0) | ((1 << c2) if (h[2] & 8) else 0)
                            b3 = l3 & ~fb3
                            if b3:
                                c3 = (b3 & -b3).bit_length() - 1
                                return pi, [c0, c1, c2, c3]
            return None

        best_killed = 0
        # Even better: use a **Max-Kill** greedy / SA check first? No, test exact CEGAR directly!
        status = "TIMEOUT"
        while time.perf_counter() - t0 < 12.0:
            if not master.solve():
                status = "UNSAT_PROVED"
                break
            m = master.get_model()
            adj_x = [0, 0, 0, 0]
            adj_h = [0, 0, 0, 0]
            for i in range(4):
                x = 13 + i
                for u in range(13):
                    if m[e_var[(u, x)] - 1] > 0:
                        adj_x[i] |= (1 << u)
                for j in range(i + 1, 4):
                    if m[e_var[(13 + i, 13 + j)] - 1] > 0:
                        adj_h[i] |= (1 << j); adj_h[j] |= (1 << i)
            ext = find_extending_phi(adj_x, adj_h)
            if ext is None:
                # Found a graph killing ALL 351 colorings of C̄_13!! Check if FULL 7-coloring exists!
                es = list(base_edges)
                for i in range(4):
                    for u in range(13):
                        if (adj_x[i] >> u) & 1: es.append((u, 13 + i))
                    for j in range(i + 1, 4):
                        if (adj_h[i] >> j) & 1: es.append((13 + i, 13 + j))
                sat7, col7 = is_kcol_sat(17, es, 7)
                if not sat7:
                    status = "FOUND_CHI8_ON_17"
                    print(f"  !!! HOLY GRAIL FOUND: chi(G) >= 8 on n=17 !!! edges={es}")
                    break
                # Block this full 7-coloring!
                cl = []
                for a in range(17):
                    for b in range(a + 1, 17):
                        if b >= 13 and col7[a] == col7[b]:
                            cl.append(e_var[(a, b)])
                master.add_clause(cl)
                iters += 1
                continue
            pi, c4 = ext
            cm = class_masks[pi]
            cl = []
            for i in range(4):
                ci = c4[i]
                msk = cm[ci]
                while msk:
                    lsb = msk & -msk; u = lsb.bit_length() - 1; msk ^= lsb
                    cl.append(e_var[(u, 13 + i)])
                for j in range(i + 1, 4):
                    if c4[i] == c4[j]:
                        cl.append(e_var[(13 + i, 13 + j)])
            master.add_clause(cl)
            iters += 1
            if iters % 2000 == 0:
                print(f"    CEGAR iter {iters} ({time.perf_counter()-t0:.1f}s)...", flush=True)

    # ALSO run a 5-second **direct SA / hill-climb** maximizing the exact number of killed colorings (out of 351!)
    # on C̄_13 + 4 vertices (with arbitrary K_5-free edges!) to see the TRUE maximum (compare to 120/351)!
    import random
    rng = random.Random(42)
    def count_killed(adj_x: list[int], adj_h: list[int]) -> int:
        killed = 0
        for cm in class_masks:
            L = [0, 0, 0, 0]
            ok = True
            for i in range(4):
                mi = 0; ax = adj_x[i]
                for c in range(7):
                    if (cm[c] & ax) == 0: mi |= (1 << c)
                if mi == 0: ok = False; break
                L[i] = mi
            if not ok:
                killed += 1; continue
            l0, l1, l2, l3 = L; h = adj_h; ext = False
            for c0 in range(7):
                if not (l0 & (1 << c0)): continue
                b1 = l1 & (~(1 << c0) if (h[0] & 2) else 127)
                if not b1: continue
                for c1 in range(7):
                    if not (b1 & (1 << c1)): continue
                    b2 = l2 & ~(((1 << c0) if (h[0] & 4) else 0) | ((1 << c1) if (h[1] & 4) else 0))
                    if not b2: continue
                    for c2 in range(7):
                        if not (b2 & (1 << c2)): continue
                        b3 = l3 & ~(((1 << c0) if (h[0] & 8) else 0) | ((1 << c1) if (h[1] & 8) else 0) | ((1 << c2) if (h[2] & 8) else 0))
                        if b3: ext = True; break
                    if ext: break
                if ext: break
            if not ext: killed += 1
        return killed

    def graph_k5_free(adj_x: list[int], adj_h: list[int]) -> bool:
        # Build 17x17 adjacency bitmasks
        g = [0] * 17
        for i in range(13):
            for j in range(13):
                if adj13[i][j]: g[i] |= (1 << j)
        for i in range(4):
            g[13 + i] = adj_x[i] | (adj_h[i] << 13)
            for u in range(13):
                if (adj_x[i] >> u) & 1: g[u] |= (1 << (13 + i))
        for x in range(13, 17):
            nx_m = g[x]
            vs = [u for u in range(17) if u < x and ((nx_m >> u) & 1)] + [u for u in range(x + 1, 17) if ((nx_m >> u) & 1)]
            for a, b, c, d in itertools.combinations(vs, 4):
                if ((g[a] >> b) & 1) and ((g[a] >> c) & 1) and ((g[a] >> d) & 1) and ((g[b] >> c) & 1) and ((g[b] >> d) & 1) and ((g[c] >> d) & 1):
                    return False
        return True

    best_sa = 0
    for r in range(8):
        # Random maximal K_5-free extension seeded with a K_4 on {13..16} (or random edge order)
        ax = [0, 0, 0, 0]; ah = [0, 0, 0, 0]
        if r < 4:
            # Start with H = K_4!
            for i in range(4): ah[i] = 15 ^ (1 << i)
        # Greedily add random edges
        all_p = [(u, i) for i in range(4) for u in range(13)] + [(100 + i, j) for i in range(4) for j in range(i + 1, 4)]
        rng.shuffle(all_p)
        for a, b in all_p:
            if a >= 100:
                i, j = a - 100, b
                if (ah[i] >> j) & 1: continue
                ah[i] |= (1 << j); ah[j] |= (1 << i)
                if not graph_k5_free(ax, ah):
                    ah[i] ^= (1 << j); ah[j] ^= (1 << i)
            else:
                if (ax[b] >> a) & 1: continue
                ax[b] |= (1 << a)
                if not graph_k5_free(ax, ah):
                    ax[b] ^= (1 << a)
        cur = count_killed(ax, ah)
        for step in range(400):
            # Flip 1 or 2 edges randomly, keep K_5-free
            tax = list(ax); tah = list(ah)
            a, b = rng.choice(all_p)
            if a >= 100:
                i, j = a - 100, b
                tah[i] ^= (1 << j); tah[j] ^= (1 << i)
            else:
                tax[b] ^= (1 << a)
            if not graph_k5_free(tax, tah): continue
            # Also greedily fill a few
            for _ in range(4):
                pa, pb = rng.choice(all_p)
                if pa >= 100:
                    i, j = pa - 100, pb
                    if not ((tah[i] >> j) & 1):
                        tah[i] |= (1 << j); tah[j] |= (1 << i)
                        if not graph_k5_free(tax, tah): tah[i] ^= (1 << j); tah[j] ^= (1 << i)
                else:
                    if not ((tax[pb] >> pa) & 1):
                        tax[pb] |= (1 << pa)
                        if not graph_k5_free(tax, tah): tax[pb] ^= (1 << pa)
            nk = count_killed(tax, tah)
            if nk >= cur or rng.random() < 0.05:
                ax, ah, cur = tax, tah, nk
                if cur > best_sa: best_sa = cur
    print(f"  CEGAR status={status} ({iters} iters); SA max killed (full interacting K_5-free H on 4v) = {best_sa}/351 ({time.perf_counter()-t0:.2f}s)")
    return {
        "n_max_k4f": len(max_k4f),
        "max_killed_le_k": {0: max(kill_eq0), 1: max(kill_le1), 2: max(kill_le2), 3: max(kill_le3)},
        "cegar_status": status, "cegar_iters": iters, "sa_max_killed_of_351": best_sa,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main() -> None:
    print("=== Target 2B: Exact g_5(17) / C̄_13(1,5) + 4 Interacting Vertices Probe ===")
    res = check_c13_plus_4_all_k5f_exact()
    out_p = HERE / "probe8_g5_17_summary.json"
    out_p.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"Saved -> {out_p}")


if __name__ == "__main__":
    main()
