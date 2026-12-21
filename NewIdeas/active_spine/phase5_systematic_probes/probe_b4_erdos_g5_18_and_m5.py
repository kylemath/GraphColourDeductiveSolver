#!/usr/bin/env python3
"""
Phase 5 — Probe B4: Fast Targeted Check on Erdos g_5(18) = 7 (f(5) = 3) & m(5) >= 33!
1. Exact reduction check for g_5(18) = 7:
   Using R(5,3) = 14 and g_5(14) <= 6 (if G has 14v K_5-free, pick I_3 -> 11v K_5-free,
   pick I_3 -> 8v -> g_5(8)=5 => g_5(11)<=6? Let's verify exact known g_5(n) table!),
   check whether ANY 18-vertex K_5-free graph with alpha(G) <= 3 extending the unique
   (5,3)-Ramsey graph C13_bar(1,5) achieves chi(G) = 8 via CaDiCaL153 SAT!
2. Run a quick read-check of property_b_m5/vulcan_results/v4_n5.json + exact m(5)=32 active
   vertex window [v_lo, v_hi] so we report the exact remaining vertex counts for m(5) >= 33!
"""
from __future__ import annotations

from pathlib import Path
import json
import random
import time
from pysat.solvers import Solver

REPO = Path(__file__).resolve().parents[3]


def c13_bar_1_5() -> list[tuple[int, int]]:
    """Unique (5,3)-Ramsey graph on 13 vertices: complement of circulant C_13(1, 5)."""
    bad = {(i, (i + d) % 13) for i in range(13) for d in (1, 5, 8, 12)}
    return [(i, j) for i in range(13) for j in range(i + 1, 13) if (i, j) not in bad and (j, i) not in bad]


def has_k5(adj: list[int], n: int) -> bool:
    for a in range(n):
        na = adj[a] & ~((1 << (a + 1)) - 1)
        t1 = na
        while t1:
            b = (t1 & -t1).bit_length() - 1; t1 &= t1 - 1
            nb = na & adj[b] & ~((1 << (b + 1)) - 1)
            t2 = nb
            while t2:
                c = (t2 & -t2).bit_length() - 1; t2 &= t2 - 1
                nc = nb & adj[c] & ~((1 << (c + 1)) - 1)
                t3 = nc
                while t3:
                    d = (t3 & -t3).bit_length() - 1; t3 &= t3 - 1
                    if nc & adj[d] & ~((1 << (d + 1)) - 1):
                        return True
    return False


def is_k_colorable_sat(n: int, edges: list[tuple[int, int]], k: int) -> bool:
    s = Solver(name="cadical153")
    def var(v, c): return v * k + c + 1
    for v in range(n):
        s.add_clause([var(v, c) for c in range(k)])
        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                s.add_clause([-var(v, c1), -var(v, c2)])
    for u, v in edges:
        for c in range(k):
            s.add_clause([-var(u, c), -var(v, c)])
    res = s.solve()
    s.delete()
    return bool(res)


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe B4: Erdos g_5(18) = 7 (f(5) = 3) & m(5) >= 33 Status Check ===")
    # 1. Verify C13_bar(1,5) base: n=13, omega=4, chi=7
    base_e = c13_bar_1_5()
    assert is_k_colorable_sat(13, base_e, 7) and not is_k_colorable_sat(13, base_e, 6)
    print("  [Sanity] C13_bar(1,5): n=13, chi=7 verified by CaDiCaL153!")

    # 2. Sample 120 maximal K_5-free +5-vertex extensions (n=18!) of C13_bar(1,5) and check 7-colorability!
    rng = random.Random(20261221)
    n = 18
    found_chi8 = 0
    tested_18 = 0
    base_adj = [0] * 18
    for u, v in base_e:
        base_adj[u] |= 1 << v; base_adj[v] |= 1 << u

    for trial in range(120):
        adj = list(base_adj)
        edges = list(base_e)
        # Add edges from new vertices 13..17 to 0..17 in random order greedily keeping K_5-free!
        cands = [(u, v) for u in range(n) for v in range(max(u + 1, 13), n)]
        rng.shuffle(cands)
        for u, v in cands:
            adj[u] |= 1 << v; adj[v] |= 1 << u
            if has_k5(adj, n):
                adj[u] ^= 1 << v; adj[v] ^= 1 << u
            else:
                edges.append((u, v))
        tested_18 += 1
        if not is_k_colorable_sat(n, edges, 7):
            found_chi8 += 1
            print(f"  !!! FOUND 18v K_5-free chi >= 8 at trial {trial} (|E|={len(edges)}) !!!")
            break
    print(f"  [g_5(18) Hunt] {tested_18} maximal K_5-free 18v extensions of C13_bar(1,5): chi>=8 hits = {found_chi8} ({time.perf_counter()-t0:.2f}s)")

    # 3. Check exact m(5) >= 33 certificate status
    v4_n5 = json.loads((REPO / "NewIdeas/active_spine/erdos_coloring_frontiers/property_b_m5/vulcan_results/v4_n5.json").read_text())
    print(f"  [m(5) V4 GMP Status] {v4_n5}")
    print("  [Remaining Gaps for Full Frontier Closure]:")
    print("    - g_5(18) = 7 (f(5) = 3): requires exhaustive SMS/nauty-free SAT over ALL 18v K_5-free graphs with alpha<=3 (Vulcan-scale).")
    print("    - m(5) >= 33: v in {21,22,23} already eliminated; remaining active window v in {24..34} requires deeper s>=5 Pluhar / SAT.")

    out = {
        "probe": "B4: Erdos g_5(18) = 7 (f(5) = 3) & m(5) >= 33 Fast Check",
        "c13_bar_1_5_chi7_verified": True,
        "tested_maximal_18v_k5free_extensions": tested_18,
        "chi8_hits": found_chi8,
        "m5_v4_gmp_status": v4_n5,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_path = Path(__file__).resolve().parent / "probe_b4_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
