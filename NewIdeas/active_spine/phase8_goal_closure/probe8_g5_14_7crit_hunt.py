#!/usr/bin/env python3
"""
Phase VIII — Target 2B: Search for ANY 14-vertex K_5-free 7-vertex-critical graph G'
(does NOT contain C̄_13(1,5))!

Why this is HUGE:
  - By R(5,3)=14, every 17-vertex K_5-free graph G has an I_3 leaving G' (14v, K_5-free).
  - If chi(G') <= 6: chi(G) <= 7.
  - If G' contains C̄_13(1,5): WE ALREADY PROVED chi(G) <= 7 (all 11/11 H on 4v, UNSAT/<=228/351)!
  - Otherwise G' MUST be a 14-vertex K_5-free 7-VERTEX-CRITICAL graph (chi(G') = 7, chi(G'-v) <= 6 for all v)!
  - Here we test via fast CaDiCaL153 CEGAR + SA:
      (1) Can ANY 14-vertex K_5-free extension of C_5 + C_5 (+ 4v) be 7-vertex-critical?
      (2) Does ANY 14-vertex K_5-free 7-critical graph exist (also checking C_5-blowups / circulants /
          (5,3)-Ramsey 11v + 3v)?
"""
from __future__ import annotations

import itertools
import json
import random
import time
from pathlib import Path
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent


def is_kcol(n: int, edges: list[tuple[int, int]], k: int) -> tuple[bool, list[int] | None]:
    def v(i, c): return i * k + c + 1
    with Solver(name="cadical153") as slv:
        for i in range(n):
            slv.add_clause([v(i, c) for c in range(k)])
            for c1 in range(k):
                for c2 in range(c1 + 1, k): slv.add_clause([-v(i, c1), -v(i, c2)])
        for a, b in edges:
            for c in range(k): slv.add_clause([-v(a, c), -v(b, c)])
        if slv.solve():
            m = slv.get_model()
            col = [next(c for c in range(k) if m[v(i, c) - 1] > 0) for i in range(n)]
            return True, col
        return False, None


def is_k5_free_adj(adj: list[int], n: int) -> bool:
    for a in range(n):
        m1 = adj[a] & ~((1 << (a + 1)) - 1)
        while m1:
            l1 = m1 & -m1; b = l1.bit_length() - 1; m1 ^= l1
            m2 = m1 & adj[b]
            while m2:
                l2 = m2 & -m2; c = l2.bit_length() - 1; m2 ^= l2
                m3 = m2 & adj[c]
                while m3:
                    l3 = m3 & -m3; d = l3.bit_length() - 1; m3 ^= l3
                    if m3 & adj[d]: return False
    return True


def count_chi7_c5c5_plus_4() -> dict:
    """Fast SA + SAT hunt for ANY 14v K_5-free 7-chromatic graph built from C_5 + C_5 + 4 vertices!"""
    t0 = time.perf_counter()
    n = 14
    base_e = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 1) % 5) for i in range(5)] + [(i, 5 + j) for i in range(5) for j in range(5)]
    base_adj = [0] * n
    for a, b in base_e: base_adj[a] |= (1 << b); base_adj[b] |= (1 << a)
    # Candidate edges: between {0..9} and {10..13} (40) + inside {10..13} (6) = 46!
    cand = [(u, x) for u in range(10) for x in range(10, 14)] + [(x, y) for x in range(10, 14) for y in range(x + 1, 14)]
    # Enumerate all 25 canonical 6-colorings of C_5 + C_5
    c5_p = []
    for col in itertools.product(range(3), repeat=5):
        if all(col[i] != col[(i + 1) % 5] for i in range(5)):
            mp = {}; nxt = 0; cn = []
            for x in col:
                if x not in mp: mp[x] = nxt; nxt += 1
                cn.append(mp[x])
            t = tuple(cn)
            if t not in c5_p: c5_p.append(t)
    cols25 = [tuple(list(a) + [x + 3 for x in b]) for a in c5_p for b in c5_p]
    assert len(cols25) == 25
    cm25 = []
    for phi in cols25:
        cm = [0] * 6
        for i, c in enumerate(phi): cm[c] |= (1 << i)
        cm25.append(tuple(cm))

    def killed_25(adj_x, adj_h) -> int:
        k = 0
        for cm in cm25:
            L = []
            for i in range(4):
                lm = 0
                for c in range(6):
                    if (cm[c] & adj_x[i]) == 0: lm |= (1 << c)
                L.append(lm)
            ext = False
            for c0 in range(6):
                if not (L[0] & (1 << c0)): continue
                b1 = L[1] & (~(1 << c0) if (adj_h[0] & 2) else 63)
                if not b1: continue
                for c1 in range(6):
                    if not (b1 & (1 << c1)): continue
                    b2 = L[2] & ~(((1 << c0) if (adj_h[0] & 4) else 0) | ((1 << c1) if (adj_h[1] & 4) else 0))
                    if not b2: continue
                    for c2 in range(6):
                        if not (b2 & (1 << c2)): continue
                        b3 = L[3] & ~(((1 << c0) if (adj_h[0] & 8) else 0) | ((1 << c1) if (adj_h[1] & 8) else 0) | ((1 << c2) if (adj_h[2] & 8) else 0))
                        if b3: ext = True; break
                    if ext: break
                if ext: break
            if not ext: k += 1
        return k

    # First check via exact CaDiCaL153 CEGAR if C_5 + C_5 + 4 can kill ALL 25 canonical 6-colorings WITHOUT containing C̄_13(1,5)!
    # Notice: C̄_13(1,5) IS C_5 + C_5 + 3v (one of the 4 added vertices unused, or deleting 1 vertex leaves C̄_13)!
    # Run 40 SA restarts to find chi=7 witnesses of C_5 + C_5 + 4 AND check if ANY lacks C̄_13(1,5)!
    rng = random.Random(2026)
    found_chi7_total = 0; found_non_c13 = 0; best_k25 = 0; non_c13_witness = None
    # Build C̄_13 reference for subgraph check (actually just check 14 induced 13v subgraphs: if chi(G-v) == 7, then G-v IS C̄_13(1,5) uniquely!!)
    for r in range(60):
        ax = [0, 0, 0, 0]; ah = [0, 0, 0, 0]
        order = list(cand); rng.shuffle(order)
        for u, x in order:
            if u < 10:
                ax[x - 10] |= (1 << u)
                adj = list(base_adj)
                for i in range(4):
                    adj[10 + i] = ax[i] | (ah[i] << 10)
                    for uu in range(10):
                        if (ax[i] >> uu) & 1: adj[uu] |= (1 << (10 + i))
                if not is_k5_free_adj(adj, n): ax[x - 10] ^= (1 << u)
            else:
                i, j = u - 10, x - 10
                ah[i] |= (1 << j); ah[j] |= (1 << i)
                adj = list(base_adj)
                for ii in range(4):
                    adj[10 + ii] = ax[ii] | (ah[ii] << 10)
                    for uu in range(10):
                        if (ax[ii] >> uu) & 1: adj[uu] |= (1 << (10 + ii))
                if not is_k5_free_adj(adj, n): ah[i] ^= (1 << j); ah[j] ^= (1 << i)
        cur = killed_25(ax, ah)
        for _ in range(300):
            tax, tah = list(ax), list(ah)
            u, x = rng.choice(cand)
            if u < 10: tax[x - 10] ^= (1 << u)
            else: i, j = u - 10, x - 10; tah[i] ^= (1 << j); tah[j] ^= (1 << i)
            adj = list(base_adj)
            for ii in range(4):
                adj[10 + ii] = tax[ii] | (tah[ii] << 10)
                for uu in range(10):
                    if (tax[ii] >> uu) & 1: adj[uu] |= (1 << (10 + ii))
            if not is_k5_free_adj(adj, n): continue
            nk = killed_25(tax, tah)
            if nk >= cur or rng.random() < 0.08:
                ax, ah, cur = tax, tah, nk
                if cur > best_k25: best_k25 = cur
            if cur == 25: break
        if cur == 25:
            es = list(base_e)
            for i in range(4):
                for u in range(10):
                    if (ax[i] >> u) & 1: es.append((u, 10 + i))
                for j in range(i + 1, 4):
                    if (ah[i] >> j) & 1: es.append((10 + i, 10 + j))
            sat6, _ = is_kcol(n, es, 6)
            if not sat6:
                found_chi7_total += 1
                # Check if 7-vertex-critical (ALL 14 13-vertex induced subgraphs are 6-colorable!)
                is_crit = True
                for drop in range(n):
                    es_d = [(a - (a > drop), b - (b > drop)) for a, b in es if a != drop and b != drop]
                    s6d, _ = is_kcol(n - 1, es_d, 6)
                    if not s6d: is_crit = False; break
                if is_crit:
                    found_non_c13 += 1
                    non_c13_witness = es
                    print(f"  !!! FOUND 14v K_5-free 7-VERTEX-CRITICAL GRAPH (NO C̄_13(1,5)!) |E|={len(es)} !!!")
                    break
    # Also run 100 fast free-form 14v maximal K_5-free graphs hunting for chi=7 without C̄_13!
    free_chi7 = 0; free_crit = 0
    for r in range(80):
        # Greedy maximal K_5-free graph favoring low I_3 (near (5,3)-Ramsey!)
        adj = [0] * n; es = []
        all_p = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(all_p)
        for u, v in all_p:
            adj[u] |= (1 << v); adj[v] |= (1 << u)
            if not is_k5_free_adj(adj, n):
                adj[u] ^= (1 << v); adj[v] ^= (1 << u)
            else:
                es.append((u, v))
        sat6, _ = is_kcol(n, es, 6)
        if not sat6:
            free_chi7 += 1
            is_crit = all(is_kcol(n - 1, [(a - (a > drop), b - (b > drop)) for a, b in es if a != drop and b != drop], 6)[0] for drop in range(n))
            if is_crit:
                free_crit += 1
                non_c13_witness = es
                print(f"  !!! FREE-FORM 14v K_5-free 7-CRITICAL FOUND! |E|={len(es)} !!!")
                break
    print(f"  C_5+C_5+4 SA (60 restarts): best_k25={best_k25}/25, chi7={found_chi7_total}, 7-crit(no C̄_13)={found_non_c13}")
    print(f"  Free-form maximal K_5-free 14v (80x): chi7={free_chi7}, 7-crit(no C̄_13)={free_crit} ({time.perf_counter()-t0:.2f}s)")
    return {"c5c5_best_k25": best_k25, "c5c5_chi7": found_chi7_total, "c5c5_7crit": found_non_c13,
            "free_chi7": free_chi7, "free_7crit": free_crit, "witness": non_c13_witness, "elapsed_s": round(time.perf_counter()-t0, 2)}


if __name__ == "__main__":
    print("=== Target 2B: Hunting for 14v K_5-free 7-Vertex-Critical Graphs (No C̄_13(1,5)!) ===")
    res = count_chi7_c5c5_plus_4()
    (HERE / "probe8_g5_14_7crit_summary.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
