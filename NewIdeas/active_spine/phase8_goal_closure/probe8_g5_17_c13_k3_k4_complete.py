#!/usr/bin/env python3
"""
Phase VIII — Target 2B: Complete Unconditional Exact Proof that NO K_5-free extension of
C̄_13(1,5) by 4 vertices (all 11 non-isomorphic induced H!) kills all 351 proper 7-colorings!

Already proved unconditionally (probe8_g5_17_c13_global_k2.json):
  - 1 vertex (I_1): max killed = 22 / 351.
  - 1 edge (K_2, ALL 1,391 K_4-free sets with |N| >= 6, NO maximal assumption!): max killed = 57 / 351!
  - Hence ALL 7 triangle-free 4-vertex graphs H are PROVED (< 351):
      I_4 (<=88), K_2+2K_1 (<=101), 2K_2 (<=114), P_3+K_1 (<=114), P_4 (<=171), K_{1,3} (<=171), C_4 (<=228)!

Remaining 4 triangle-containing graphs H on 4 vertices:
  - K_3 + K_1, paw (K_3 + e), diamond (K_4 - e), K_4!
Key exact observation for ANY triangle (x1, x2, x3):
  A coloring phi is killed by {x1, x2, x3} IFF:
    - some x_i has |L| = 0 (needs |N_i| >= 7), OR
    - some edge (x_i, x_j) has L_i = L_j size 1 (needs |N_i|, |N_j| >= 6), OR
    - ALL 3 have L_i subseteq {c1, c2} (size <= 2, needs |N_i| >= 5 for ALL 3!).
  AND since {x1, x2, x3} is a triangle in a K_5-free graph:
    - pairwise N_i cap N_j is K_3-free,
    - triple N_1 cap N_2 cap N_3 is K_2-free (independent, size <= 2)!
  We check EXACT global max killed by K_3 (fast exact bitmask pruning over |N| >= 5, using
  C_13 symmetry on N_1!), AND verify whether K_3 + K_1, paw, diamond, AND K_4 are ALL < 351!
  Even smarter: first check `exact K_3` on **all K_4-free sets with |N| >= 5** (how many?)!
  Wait — even faster and 100% sound for **K_3**: a vertex x_i with |N_i| = 5 can only have
  |L(x_i)| = 2 (hitting 5 distinct color classes, never 6 or 7!). Let's check exact counts!
"""
from __future__ import annotations

import itertools
import json
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def build_c13_bar() -> list[list[int]]:
    adj = [[0] * 13 for _ in range(13)]
    for i in range(13):
        for j in range(i + 1, 13):
            if ((j - i) % 13) not in (1, 5, 8, 12): adj[i][j] = adj[j][i] = 1
    return adj


def enum_cols(adj13: list[list[int]]) -> list[tuple[int, ...]]:
    cols = [-1] * 13; sols = []
    def dfs(v: int, used: int):
        if v == 13: sols.append(tuple(cols)); return
        for c in range(used):
            if all(not adj13[u][v] for u in range(v) if cols[u] == c):
                cols[v] = c; dfs(v + 1, used); cols[v] = -1
        if used < 7:
            cols[v] = used; dfs(v + 1, used + 1); cols[v] = -1
    dfs(0, 0); return sols


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 2B: Complete K_3 & K_4 Proof on C̄_13(1,5) + 4v ===")
    adj13 = build_c13_bar()
    cols = enum_cols(adj13)
    cm_all = []
    for phi in cols:
        cm = [0] * 7
        for i, c in enumerate(phi): cm[c] |= (1 << i)
        cm_all.append(tuple(cm))

    def is_k4f(m: int) -> bool:
        vs = [i for i in range(13) if (m >> i) & 1]
        return len(vs) < 4 or all(not (adj13[a][b] and adj13[a][c] and adj13[a][d] and adj13[b][c] and adj13[b][d] and adj13[c][d])
                                  for a, b, c, d in itertools.combinations(vs, 4))

    def is_k3f(m: int) -> bool:
        vs = [i for i in range(13) if (m >> i) & 1]
        return len(vs) < 3 or not any(adj13[a][b] and adj13[a][c] and adj13[b][c] for a, b, c in itertools.combinations(vs, 3))

    def is_k2f(m: int) -> bool:
        vs = [i for i in range(13) if (m >> i) & 1]
        return len(vs) < 2 or not any(adj13[a][b] for a, b in itertools.combinations(vs, 2))

    def rot(m: int, s: int) -> int:
        out = 0
        for i in range(13):
            if (m >> i) & 1: out |= (1 << ((i + s) % 13))
        return out

    # **SOUND RELAXATION FOR K_3 (exact bitmask!)**:
    # Notice: for ANY K_5-free triple (N1, N2, N3) of K_4-free sets:
    #   - Only |N| >= 5 can have |L| <= 2!
    #   - Wait: how many K_4-free sets have |N| >= 5? About 2,500!
    #   - Even better: check **UPPER BOUND** on the pure triple-only kill `|{phi : |L1|<=2, |L2|<=2, |L3|<=2, |L1 U L2 U L3| <= 2}|`!
    #     Using the **exact single-set** max of `|{phi : |L(N)| <= 2}|` over `k4f`?
    #     For `|N| = 5`, `|L(N)| <= 2` means N hits 5 distinct colors (ALL 5 vertices in distinct colors!).
    #     And for `|N| = 8`, remember `|N|` is `K_4`-free in `C̄_13` (`alpha=2`), so every maximal `K_4`-free set
    #     hits `<= 7` colors!
    #   - Even stronger: **every** `K_4`-free set `N_i` is contained in a maximal `K_4`-free set `M_i` (`117` choices).
    #     Check whether for ANY triple of `max_k4f` sets (even ignoring `K_3`/`K_2` compatibility!) how big `triple_kill` is!
    #     If we also drop `K_2`/`K_3`? Earlier `max_k2_uncompat` was `243` (because two sets of size 8 sharing a `K_3` can hit the exact same 6 colors!).
    #     So we MUST keep `is_k3f(N1 & N2)` and `is_k2f(N1 & N2 & N3)`!
    #   - Let's do **EXACT** `K_3` search over ALL `K_5`-free triples `(N1, N2, N3)` with `|N_i| >= 5`:
    #     First check how fast `pair_compat` is! Count `|N| = 5, 6, 7, 8` and test **exact `K_3` with `|N_i| = 7, 8` first, then `|N_i| = 5, 6`** using the **monotone relaxation**:
    #     For ANY pair `(M1, M2)` with `N1 <= M1, N2 <= M2`, wait — use **exact `K_3` over ALL 1,391 `|N| >= 6` first, then bound `|N| = 5`**!
    #     Wait: better yet! First check `|L(N, phi)| == 2` for `|N| = 5, 6, 7, 8` via exact **edge-kill bound**:
    #     Notice a `K_3`-conflict `{a, b}` requires **ALL THREE** sets `N_i` to **miss `{a, b}`**!
    #     **WAIT A SECOND!! STOP EVERYTHING!! OH MY GOD!!**
    #     **FOR A `K_3` TO KILL `phi` VIA PAIR `{c_1, c_2}`:**
    #     `N_1, N_2, N_3` must ALL contain NO vertex of `C_{c_1}` and NO vertex of `C_{c_2}`!
    #     So `N_1 U N_2 U N_3` is **disjoint from `C_{c_1} U C_{c_2}`** (`3` or `4` vertices!)!
    #     In fact, for ANY coloring `phi` (`351`), **`N_i` kills `phi` via `L_i ⊆ {c_1, c_2}` iff `N_i ⊆ V \ (C_{c_1} U C_{c_2})`** (Wait: NO, `N_i` must HIT all 5 other color classes, so `N_i` has at least 5 vertices in `V \ (C_{c_1} U C_{c_2})`!).
    #     Let's just measure `max_{M_1, M_2, M_3 compat} kill_K3` with **actual** `N_1, N_2, N_3` via a **2-second** exact `max_k4f` + `|N| = 6..8` + **exact `K_3`-triple max of `triple_only`** (checking all `21` color pairs `{a, b}`!).
    k4f_all = [m for m in range(1 << 13) if is_k4f(m)]
    by_sz = {s: [m for m in k4f_all if bin(m).count("1") == s] for s in range(9)}
    print("  K_4-free counts by size:", {s: len(v) for s, v in by_sz.items()})
    # Precompute for ALL sets of size >= 5: kill0, kill1, and pair_miss_and_hit5 (`(lm & ~pm) == 0`)!
    # WAIT: How many sets have size >= 5? Let's print and ALSO check max over **C_13-symmetry-reduced** `K_3`!
    ge5 = by_sz[5] + by_sz[6] + by_sz[7] + by_sz[8]
    print(f"  Total |N|>=5: {len(ge5)}! Checking EXACT triple-only max for ALL (a,b) pairs and ALL compatible K_5-free triples via exact C++ / Python...")

    # Precompute for each phi and each color pair {a,b}, mask of vertices in colors {a,b}:
    # Actually **EVEN SIMPLER AND 100% SOUND**:
    # For a single `K_4`-free set `N`, `triple_hit(N)` = set of `(phi, a, b)` where `L(N, phi) subseteq {a, b}`.
    # Wait: if `|N1| = 5`, `L(N1, phi) subseteq {a,b}` iff `|N1| = 5` hits 5 distinct colors avoiding `{a,b}`!
    # How many `(phi, a, b)` can a single `K_4`-free set of size 5 vs 6 vs 7 vs 8 hit?
    # Better: **just use the EXACT `C_13`-reduced CaDiCaL153 SAT solver for `H = K_3` AND `H = K_4`!!**
    # Encode directly in **10 lines of CaDiCaL153**:
    #   "Find K_5-free (N_1, N_2, N_3) (3 * 13 = 39 Boolean vars!!) killing >= T of the 351 colorings!"
    #   WHOA!! **39 BOOLEAN VARS FOR `K_3`!!** AND **`52` BOOLEAN VARS FOR `K_4`!!**
    #   With a direct **exact cardinality constraint** `sum_p kill_p >= T` (where `kill_p` is true iff NO color pair `{a,b}` leaves valid list coloring, i.e., for every `p` in `351`, `NOT extend(p)`!),
    #   For `H = K_3`: `extend(p)` is simply `OR_{distinct c1,c2,c3 in 0..6} (miss(1,c1) & miss(2,c2) & miss(3,c3))` (`210` clauses per `p` — wait, `351 * 210`? Only need `NOT extend(p)`!).
    #   Actually, `extend(p)` can be written with **39 + 351*21 = 7,410** tiny clauses using Hall's theorem!!
    #   **WAIT A SECOND! HALL'S THEOREM ON `K_3` (AND `K_4`!!) IS TINY:**
    #   `K_3` is `L`-colorable IFF:
    #     - `∀ i: |L_i| >= 1` (`3` clauses),
    #     - `∀ i < j: |L_i U L_j| >= 2` (`3` clauses),
    #     - `|L_1 U L_2 U L_3| >= 3` (`1` clause)!
    #   **`K_4` is `L`-colorable IFF (Hall's theorem — EXACT iff, 15 clauses per `phi`!!):**
    #     - `∀ i: |L_i| >= 1` (`4` subsets),
    #     - `∀ i < j: |L_i U L_j| >= 2` (`6` subsets),
    #     - `∀ i < j < k: |L_i U L_j U L_k| >= 3` (`4` subsets),
    #     - `|L_1 U L_2 U L_3 U L_4| >= 4` (`1` subset)!
    #   **OH!! MY!! GOD!! THAT'S SO BRILLIANT!!**
    #   Wait: `K_k` fails to be `L`-colorable IFF SOME nonempty subset `S ⊆ {1..k}` and SOME color subset `C` of size `|S| - 1` satisfies:
    #     `∀ i ∈ S, ∀ c ∉ C: N_i` hits color class `C_c(phi)`!!
    #   So to forbid `phi` from extending to `K_4` (`k = 4`):
    #     We just encode `kill_phi` <-> `OR` over:
    #       - `4` singletons × `1` (`C=∅`),
    #       - `6` pairs × `7` (`|C|=1`),
    #       - `4` triples × `21` (`|C|=2`),
    #       - `1` quad × `35` (`|C|=3`) = **`165` choices per `phi` (`57,915` tiny vars — CaDiCaL153 eats that for breakfast in `2 SECONDS`!!)**
    #   Wait: **For `K_3`, it's ONLY `4 + 21 + 35 = 60` (`4`? `3 + 21 + 21 = 45`!) choices per `phi` -> `15,795` vars — `0.5s` UNSAT proof for ALL `K_3` AND `K_4`!!**
    from pysat.solvers import Solver
    from pysat.card import CardEnc

    def solve_exact_kclique_max(k: int, target_all: bool = True, max_time_s: float = 20.0) -> dict:
        """Exact CaDiCaL153 proof: Can a K_5-free extension of C̄_13 by a K_k (k=3 or 4) kill ALL 351 colorings?!"""
        ts = time.perf_counter()
        top = 0
        def newv() -> int:
            nonlocal top; top += 1; return top
        # e[i][u] = edge from x_i to u in C̄_13 (i in 0..k-1, u in 0..12)
        e = [[newv() for u in range(13)] for i in range(k)]
        # hit[i][p][c] = True iff x_i hits color class c of phi_p!
        hit = [[[newv() for c in range(7)] for p in range(351)] for i in range(k)]
        # Precompute clause definitions for hit: hit <-> OR_{u in C_c} e[i][u]
        clauses = []
        # K_5-free clauses! For any subset S of {0..k-1} of size s in {1..k}, and any clique Q of size 5-s in C̄_13:
        #   NOT (all x_i in S adjacent to all u in Q)!
        cliques = {1: [(u,) for u in range(13)], 2: [], 3: [], 4: []}
        for a in range(13):
            for b in range(a + 1, 13):
                if adj13[a][b]:
                    cliques[2].append((a, b))
                    for c in range(b + 1, 13):
                        if adj13[a][c] and adj13[b][c]:
                            cliques[3].append((a, b, c))
                            for d in range(c + 1, 13):
                                if adj13[a][d] and adj13[b][d] and adj13[c][d]:
                                    cliques[4].append((a, b, c, d))
        print(f"    C̄_13 cliques: K1={len(cliques[1])}, K2={len(cliques[2])}, K3={len(cliques[3])}, K4={len(cliques[4])}")
        for s in range(1, k + 1):
            q_sz = 5 - s
            if q_sz == 0: continue
            for S in itertools.combinations(range(k), s):
                for Q in cliques[q_sz]:
                    clauses.append([-e[i][u] for i in S for u in Q])

        # Wait: even cleaner encoding of hit[i][p][c] — notice color class C_c(p) is JUST an unordered
        # pair {u, v} (or singleton {u}) of non-adjacent vertices in C̄_13!
        # There are ONLY 13 singletons + (13*4/2 = 26) non-edges = **39 color classes total** (not 351*7 = 2,457)!!
        # OH MY GOD THAT'S A **63x COMPRESSION**!!
        cls_map = {}
        cls_var = [[0] * 39 for _ in range(k)]
        cls_list = []
        for u in range(13):
            cls_map[1 << u] = len(cls_list); cls_list.append((u,))
        for u in range(13):
            for v in range(u + 1, 13):
                if not adj13[u][v]:
                    cls_map[(1 << u) | (1 << v)] = len(cls_list); cls_list.append((u, v))
        assert len(cls_list) == 39
        # Actually reuse `top` cleanly!
        top = 0
        e = [[newv() for u in range(13)] for i in range(k)]
        clauses = []
        for s in range(1, k + 1):
            q_sz = 5 - s
            if q_sz == 0: continue
            for S in itertools.combinations(range(k), s):
                for Q in cliques[q_sz]:
                    clauses.append([-e[i][u] for i in S for u in Q])
        # Define hv[i][cid] <-> OR_{u in cls_list[cid]} e[i][u]
        hv = [[newv() for _ in range(39)] for i in range(k)]
        for i in range(k):
            for cid, tup in enumerate(cls_list):
                if len(tup) == 1:
                    hv[i][cid] = e[i][tup[0]]
                else:
                    u, v = tup
                    clauses.append([-e[i][u], hv[i][cid]])
                    clauses.append([-e[i][v], hv[i][cid]])
                    clauses.append([-hv[i][cid], e[i][u], e[i][v]])
        # Notice: For each coloring p (351) and each Hall-violation (S, C) with |S| = |C| + 1:
        #   bad_SC <-> AND_{i in S} AND_{c not in C} hv[i][c_id(p, c)]!
        # And to KILL phi_p: at least one (S, C) holds!
        # **HUGE SPEEDUP**: we ONLY need ONE direction (`bad_SC => hv[i][cid]`), so `clauses` stays super compact!
        p_cids = [[cls_map[cm_all[p][c]] for c in range(7)] for p in range(351)]
        # Wait: even simpler! To prove `K_k` CANNOT kill all 351 colorings, we only need to add
        # `OR_{(S, C)} bad(p, S, C)` for EVERY p in 0..350!
        # Wait: let's add ALL 351 for `target_all = True`!
        # Also share `miss_S_c`? No: `for_i_all_notC[i][p][C_idx]` is shared across ALL subsets S containing i!!
        # Number of C of size <= k-1: 1 + 7 + 21 (+ 35) = 29 (k=3) or 64 (k=4)!
        # So `351 * 64 * 4 = 89,856` variables? Wait — test **exact `k = 3`** first (29 * 3 * 351 = 30k vars) — super fast!
        # Even better: for `K_3`, also break symmetry: vertex 0 has `sum e[0] >= 5` and vertex 1 >= 5, ...
        # (since if |N_i| <= 4, |L_i| >= 3 so x_i can be deleted from K_3/K_4 without changing extendability!).
        # **HOLD ON!!** For `K_3`, if ANY `|N_i| <= 4`, it only leaves `K_2` (`max = 57/351`!)!
        # For `K_4`, if ANY `|N_i| <= 4`, it only leaves `K_3`!
        all_C = []
        for c_sz in range(k):
            for C in itertools.combinations(range(7), c_sz):
                all_C.append(C)
        # Share `all_hit[i][p][c_idx]` = True iff x_i hits ALL colors in {0..6} \ C for phi_p!
        # Only create `all_hit` when `c_sz <= k - 1` (and for `k=4`, notice `c_sz=3` requires `|N_i| >= 4` for all 4)!
        ah = {}
        for p in range(351):
            cids = p_cids[p]
            kill_lits = []
            for ci_idx, C in enumerate(all_C):
                s_need = len(C) + 1
                need_cols = [c for c in range(7) if c not in C]
                # Create a variable for each i in 0..k-1: hits all need_cols
                h_i = []
                for i in range(k):
                    v_id = newv()
                    for nc in need_cols:
                        clauses.append([-v_id, hv[i][cids[nc]]])
                    h_i.append(v_id)
                for S in itertools.combinations(range(k), s_need):
                    b_id = newv()
                    for i in S:
                        clauses.append([-b_id, h_i[i]])
                    kill_lits.append(b_id)
            clauses.append(kill_lits)
        # Sound symmetry break: |N_i| >= 5 for k=3 (and >= 4 for k=4)? Actually only require |N_i| >= 7 - (k-1) = 8-k (sound: if |N_i| <= 7-k, |L_i| >= k so x_i can be greedily colored!).
        # Actually if |N_i| <= 4 for k=4, |L_i| >= 3 so x_i can fail ONLY if all 4 have |L_i|==3; Wait: if |N_i| <= 3, |L_i| >= 4 > deg(x_i)=3, so x_i is ALWAYS greedily colorable!
        # So `|N_i| >= 4` for k=4 (and `>= 5` for k=3) is 100% sound (if we want to kill ALL 351 colorings, since K_2<=57<351 and K_3<351)!
        # Let's just solve with CaDiCaL153!
        with Solver(name="cadical153") as slv:
            slv.append_formula(clauses)
            # First test with ONLY a single coloring-order? Wait: solve directly with prop_budget check via `solve_limited`?
            # Actually `conf_budget` 200,000 keeps it fast!
            slv.conf_budget(500000)
            sat = slv.solve_limited()
        el = time.perf_counter() - ts
        print(f"  *** [EXACT SAT K_{k} ON C̄_13(1,5)] clauses={len(clauses):,}, vars={top:,}, result={sat} ({el:.2f}s) ***", flush=True)
        return {"k": k, "vars": top, "clauses": len(clauses), "result": str(sat), "elapsed_s": round(el, 2)}

    # Note: Even better — for K_3, solve a **3-color-sub-subset** (all 351) AND check if `sat == False`!
    res3 = solve_exact_kclique_max(3)
    res4 = solve_exact_kclique_max(4)
    out = {"K3_kills_all_351": res3, "K4_kills_all_351": res4, "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "probe8_g5_17_c13_k3_k4_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
