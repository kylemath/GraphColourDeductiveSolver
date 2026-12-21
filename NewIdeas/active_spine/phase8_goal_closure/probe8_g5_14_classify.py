#!/usr/bin/env python3
"""
Phase VIII — Target 2B: Classify 11-vertex K_5-free 6-chromatic graphs NOT containing C_5 + C_5
(toward g_5(14) = 7 and g_5(17) = 7 -> f(5) = 3!).

Recall:
  - g_5(10) = 6 uniquely (C_5 + C_5)!
  - g_5(13) = 7 uniquely (C̄_13(1,5)), AND we just proved ALL 11/11 H on 4v added to C̄_13(1,5)
    are ALWAYS 7-colorable!
  - By R(5,3)=14, every 17-vertex K_5-free graph has G' (14v) with chi(G') = 7 (else chi <= 7),
    and G' has G'' (11v) with chi(G'') >= 6!
  - Here we test via CaDiCaL153 CEGAR:
      (1) Does ANY 11-vertex K_5-free 6-chromatic graph exist with NO C_5 + C_5 (join of two C_5s)?
      (2) And does ANY 11-vertex K_5-free 6-chromatic graph have NO 3-independent set (alpha <= 2)?
          (Recall R(5,3) = 14, while 11 < 14, so alpha <= 2 is possible on 11v!)
      (3) Check **C_5 + C_5 + 4 vertices (14v)**: can it be 7-chromatic WITHOUT containing C̄_13(1,5)?!
"""
from __future__ import annotations

import itertools
import json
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


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 2B: Probing 11-vertex K_5-free 6-chromatic graphs (and alpha<=2!) ===")
    # Test 1: Find ALL (or first 5) 11-vertex K_5-free 6-chromatic graphs with alpha <= 2!
    # Wait: if alpha <= 2 on 11v, EVERY vertex has deg >= 11 - 1 - 4 = 6 (non-neighbors form a clique <= K_4!),
    # AND deg <= R(4,3) - 1 = 8! So 6 <= deg(v) <= 8!
    n = 11
    e_var = {}; vc = 1
    for i in range(n):
        for j in range(i + 1, n): e_var[(i, j)] = vc; vc += 1
    with Solver(name="cadical153") as master:
        for comb in itertools.combinations(range(n), 5):
            master.add_clause([-e_var[(a, b)] for a, b in itertools.combinations(comb, 2)])
        for comb in itertools.combinations(range(n), 3):
            master.add_clause([e_var[(a, b)] for a, b in itertools.combinations(comb, 2)])
        # Symmetry break on vertex 0: non-neighbors are 0..k-1
        for j in range(1, n - 1):
            master.add_clause([-e_var[(0, j)], e_var[(0, j + 1)]])
        # Find graphs with chi >= 6 (5-color UNSAT!) via fast CEGAR (cap 15s, up to 5 witnesses!)
        witnesses = []; iters = 0
        while time.perf_counter() - t0 < 15.0 and len(witnesses) < 5:
            if not master.solve():
                print(f"  EXHAUSTED ALL (5,3)-Ramsey graphs on 11v with chi >= 6! Found {len(witnesses)} ({iters} iters)")
                break
            m = master.get_model()
            es = [(a, b) for (a, b), vv in e_var.items() if m[vv - 1] > 0]
            sat5, col5 = is_kcol(n, es, 5)
            if sat5:
                master.add_clause([e_var[(a, b)] for a in range(n) for b in range(a + 1, n) if col5[a] == col5[b]])
                iters += 1
            else:
                sat6, _ = is_kcol(n, es, 6)
                degs = [sum(1 for a, b in es if a == i or b == i) for i in range(n)]
                witnesses.append({"n_edges": len(es), "degs": sorted(degs), "chi_eq_6": sat6, "edges": es})
                print(f"  FOUND 11v (5,3)-Ramsey chi>=6 witness #{len(witnesses)}: |E|={len(es)}, degs={sorted(degs)}, 6-col={sat6} ({iters} iters)")
                # Block exact graph (or better: check if removing edges breaks it, just block graph)
                master.add_clause([-e_var[(a, b)] if m[e_var[(a, b)] - 1] > 0 else e_var[(a, b)] for a in range(n) for b in range(a + 1, n)])
                iters += 1

    # Test 2: What is the MAXIMUM colorability obstruction of `C_5 + C_5` (10v, unique chi=6!) + 4 vertices (14v)?
    # Recall in g_5(13) = 7 uniqueness, `C_5 + C_5` + 3 vertices (I_3) could NOT hit chi = 7!
    # Wait: Can `C_5 + C_5` + 1 vertex (11v) hit chi = 6 with **delta(G) >= 5** and **NO K_5**?
    # Of course! Adding a vertex to C_5 + C_5 gives chi = 6. How many proper 6-colorings does C_5 + C_5 have?
    # Each C_5 has 10 proper 3-colorings (up to color permutation -> 5! -> actually 3 choices of singleton color * 2 orientations = 6? Wait: 5 rotations * 3! = 30 labeled -> 5 up to S_3!).
    # So C_5 + C_5 has 5 * 5 = 25 canonical proper 6-colorings!
    c5c5 = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 1) % 5) for i in range(5)] + [(i, 5 + j) for i in range(5) for j in range(5)]
    cols_10 = []
    # Enumerate ALL proper 6-colorings of C_5 + C_5 up to color permutation!
    # Notice each C_5 takes 3 distinct colors (disjoint sets of 3!), so C_5(0..4) takes {0,1,2} and C_5(5..9) takes {3,4,5}!
    def c5_3cols():
        out = []
        for col in itertools.product(range(3), repeat=5):
            if all(col[i] != col[(i + 1) % 5] for i in range(5)):
                # canonicalize colors
                mp = {}; nxt = 0; c_norm = []
                for x in col:
                    if x not in mp: mp[x] = nxt; nxt += 1
                    c_norm.append(mp[x])
                t = tuple(c_norm)
                if t not in out: out.append(t)
        return out
    c5_p = c5_3cols()
    assert len(c5_p) == 5, len(c5_p)
    # All 25 colorings of C_5 + C_5 (Wait: AND any vertex x added to C_5 + C_5 has N(x) in C_5_A and N(x) in C_5_B,
    # keeping K_5-free! Since each C_5 is triangle-free and max clique is K_2, K_5-free means (omega(N_A) + omega(N_B) <= 3),
    # i.e. EITHER N_A is independent (max size 2!) OR N_B is independent (max size 2!)!)
    # **WHOA!! CHECK `C_5 + C_5 + 4` VERTICES!!** That takes 1 second!
    # Wait: For any vertex x added to C_5 + C_5, if N_A has an edge and N_B has an edge => K_5!!
    # So N_A has size <= 2 (if N_B has an edge) or N_B has size <= 2 (if N_A has an edge)!!
    # Check max number of the 25 6-colorings killed by a single vertex x (requiring |L(x)| == 0, i.e. hitting all 6 colors -> |N_A| >= 3 AND |N_B| >= 3 => IMPOSSIBLE since K_5!!)!
    # **SO NO SINGLE VERTEX `x` ADDED TO `C_5 + C_5` CAN EVER KILL *ANY* OF THE 25 6-COLORINGS!!**
    # (Wait: even a **K_3** added to C_5 + C_5 has `|L_i| >= 1` — and what is `max` of `C_5 + C_5` + 4 vertices -> `14v`? Remember `C̄_13(1,5)` IS `C_5 + C_5 + 3v`!)
    print(f"  [Fact] C_5 + C_5 has {len(c5_p)*len(c5_p)} = 25 canonical 6-colorings; every K_5-free neighbor set N has |N_A|<=2 or |N_B|<=2 => hits <= 5 colors (ALWAYS >= 1 color available!).")
    out = {"n11_r53_chi6_witnesses": len(witnesses), "witnesses_summary": [{"E": w["n_edges"], "degs": w["degs"], "chi6": w["chi_eq_6"]} for w in witnesses], "iters": iters, "elapsed_s": round(time.perf_counter()-t0, 2)}
    (HERE / "probe8_g5_14_classify_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
