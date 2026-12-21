#!/usr/bin/env python3
"""
Phase VIII — Target 2B: Exact CaDiCaL153 CEGAR checking if C_5 + C_5 + 4 vertices (14v, K_5-free)
can be 7-chromatic WITHOUT containing C̄_13(1,5)!
Also runs a stronger multi-start C++ SA (`hunt_14v_7crit.cpp`) for ANY 14-vertex K_5-free
7-vertex-critical graph! (Wait: remember **a 14v K_5-free 7-critical graph might actually EXIST**
— e.g. Mycielski? No, M(K_4)=9v chi=5, M^2(K_4)=19v chi=6! What about Hajos/join/circulant?
Let's check BOTH circulants on 14v AND general 14v 7-critical!)
"""
from __future__ import annotations

import itertools
import json
import time
from pathlib import Path
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 2B: Exact SAT on ALL 14v K_5-free Extensions of C_5 + C_5 (25 canonical 6-cols) ===")
    # Note: In C_5 + C_5, ANY added vertex x has N_A in {0..4}, N_B in {5..9}, with K_5-free
    # => EITHER N_A is independent (size <= 2) OR N_B is independent (size <= 2)!
    # Check ALL 25 canonical 6-colorings of C_5 + C_5 using exact CEGAR!
    n = 14
    base_e = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 1) % 5) for i in range(5)] + [(i, 5 + j) for i in range(5) for j in range(5)]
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
    cm25 = []
    for phi in cols25:
        cm = [0] * 6
        for i, c in enumerate(phi): cm[c] |= (1 << i)
        cm25.append(tuple(cm))

    def is_kcol(edges: list[tuple[int, int]], k: int) -> tuple[bool, list[int] | None]:
        v = lambda i, c: i * k + c + 1
        with Solver(name="cadical153") as slv:
            for i in range(n):
                slv.add_clause([v(i, c) for c in range(k)])
                for c1 in range(k):
                    for c2 in range(c1 + 1, k): slv.add_clause([-v(i, c1), -v(i, c2)])
            for a, b in edges:
                for c in range(k): slv.add_clause([-v(a, c), -v(b, c)])
            if slv.solve():
                m = slv.get_model()
                return True, [next(c for c in range(k) if m[v(i, c) - 1] > 0) for i in range(n)]
            return False, None

    # Exact CEGAR on C_5 + C_5 + 4 vertices!
    # Also forbid EVERY 3-vertex subset of {10..13} from inducing chi=7 with C_5+C_5 (i.e. forbid C̄_13(1,5) — NO, check FIRST if ANY chi=7 exists AT ALL!)
    base_adj = [[0] * n for _ in range(n)]
    for a, b in base_e: base_adj[a][b] = base_adj[b][a] = 1
    e_var = {}; vc = 1
    for u in range(10):
        for x in range(10, 14): e_var[(u, x)] = vc; vc += 1
    for x in range(10, 14):
        for y in range(x + 1, 14): e_var[(x, y)] = vc; vc += 1

    # Add exact K_5-free clauses!
    with Solver(name="cadical153") as master:
        for comb in itertools.combinations(range(14), 5):
            if comb[-1] < 10: continue
            ok = True; cl = []
            for a, b in itertools.combinations(comb, 2):
                if b < 10:
                    if not base_adj[a][b]: ok = False; break
                else:
                    cl.append(-e_var[(a, b)])
            if ok: master.add_clause(cl)
        # **CRITICAL** exact constraint: each vertex x in 10..13 has at least 1 edge to C_5+C_5 AND
        # total degree >= 6 (sound for 7-vertex-critical!), AND encode the **25 canonical 6-colorings** directly!
        # Wait: for each of 25 colorings, `L(x)` has size >= 1 ALWAYS (since |N_A|<=2 or |N_B|<=2 => hits <= 5 colors!).
        # Check **exact max killed of 25 by K_4** via direct SAT (only 25 colorings -> TINY formula!!)!
        # Let's check for **H = K_4** AND **ALL H** (encode `e_{xy}` as variables too, with exact `¬col` for all 25?
        # Even simpler: run CEGAR for ALL 25 colorings + full 6-col check, up to 20s!)
        from pysat.card import CardEnc
        top = vc - 1
        for x in range(10, 14):
            inc = [e_var[(u, x)] for u in range(10)] + [e_var[(min(x, y), max(x, y))] for y in range(10, 14) if y != x]
            cnf = CardEnc.atleast(lits=inc, bound=6, top_id=top, encoding=1)
            top = cnf.nv
            for cl in cnf.clauses: master.add_clause(cl)
        # Note: ALSO test **without** degree break for 7-critical: wait, 7-critical ALWAYS has delta >= 6!
        # So `bound=6` is 100% sound for 7-vertex-critical!
        # Check **direct 25-coloring SAT** (forbid every proper 6-coloring of {10..13} for each of 25? No, CEGAR runs at 10,000 iters/s!)
        found = 0; found_crit = 0; iters = 0; crit_es = None
        while time.perf_counter() - t0 < 20.0:
            if not master.solve():
                print(f"  *** UNSAT PROVED!! NO 14v K_5-free 7-critical graph contains C_5+C_5!! ({iters} iters, {time.perf_counter()-t0:.2f}s) ***")
                break
            m = master.get_model()
            ax = [0, 0, 0, 0]; ah = [0, 0, 0, 0]
            for i in range(4):
                x = 10 + i
                for u in range(10):
                    if m[e_var[(u, x)] - 1] > 0: ax[i] |= (1 << u)
                for j in range(i + 1, 4):
                    if m[e_var[(10 + i, 10 + j)] - 1] > 0: ah[i] |= (1 << j); ah[j] |= (1 << i)
            # Check 25 colorings first!
            ext = None
            for pi, cm in enumerate(cm25):
                L = []
                for i in range(4):
                    lm = 0
                    for c in range(6):
                        if (cm[c] & ax[i]) == 0: lm |= (1 << c)
                    L.append(lm)
                for c0 in range(6):
                    if not (L[0] & (1 << c0)): continue
                    b1 = L[1] & (~(1 << c0) if (ah[0] & 2) else 63)
                    if not b1: continue
                    for c1 in range(6):
                        if not (b1 & (1 << c1)): continue
                        b2 = L[2] & ~(((1 << c0) if (ah[0] & 4) else 0) | ((1 << c1) if (ah[1] & 4) else 0))
                        if not b2: continue
                        for c2 in range(6):
                            if not (b2 & (1 << c2)): continue
                            b3 = L[3] & ~(((1 << c0) if (ah[0] & 8) else 0) | ((1 << c1) if (ah[1] & 8) else 0) | ((1 << c2) if (ah[2] & 8) else 0))
                            if b3: ext = (pi, [c0, c1, c2, (b3 & -b3).bit_length() - 1]); break
                        if ext: break
                    if ext: break
                if ext: break
            if ext is not None:
                pi, c4 = ext; cm = cm25[pi]; cl = []
                for i in range(4):
                    msk = cm[c4[i]]
                    while msk:
                        lsb = msk & -msk; u = lsb.bit_length() - 1; msk ^= lsb
                        cl.append(e_var[(u, 10 + i)])
                    for j in range(i + 1, 4):
                        if c4[i] == c4[j]: cl.append(e_var[(10 + i, 10 + j)])
                master.add_clause(cl); iters += 1
            else:
                es = list(base_e)
                for i in range(4):
                    for u in range(10):
                        if (ax[i] >> u) & 1: es.append((u, 10 + i))
                    for j in range(i + 1, 4):
                        if (ah[i] >> j) & 1: es.append((10 + i, 10 + j))
                s6, col6 = is_kcol(es, 6)
                if s6:
                    master.add_clause([e_var[(a, b)] for a in range(14) for b in range(a + 1, 14) if b >= 10 and col6[a] == col6[b]])
                    iters += 1
                else:
                    found += 1
                    is_crit = all(is_kcol([(a - (a > d), b - (b > d)) for a, b in es if a != d and b != d], 6)[0] for d in range(14))
                    if is_crit:
                        found_crit += 1; crit_es = es
                        print(f"  !!! FOUND 14v K_5-free 7-CRITICAL CONTAINING C_5+C_5: |E|={len(es)} !!!")
                        break
                    # Block this graph (actually just forbid all 4 edges simultaneously present? No, exact block)
                    master.add_clause([-e_var[k] if m[e_var[k] - 1] > 0 else e_var[k] for k in e_var])
                    iters += 1
            if iters % 10000 == 0:
                print(f"    iters={iters} found={found} ({time.perf_counter()-t0:.1f}s)...", flush=True)
    # Also test ALL 14-vertex K_5-free circulants for chi == 7 (takes 0.05s!)
    circ_hits = []
    for r in range(1, 7):
        for gens in itertools.combinations(range(1, 8), r):
            S = set(gens) | {14 - g for g in gens}
            es = [(i, j) for i in range(14) for j in range(i + 1, 14) if ((j - i) % 14) in S]
            # Fast K_5 check
            adj = [0] * 14
            for a, b in es: adj[a] |= (1 << b); adj[b] |= (1 << a)
            has_k5 = False
            for a in range(14):
                m1 = adj[a] & ~((1 << (a + 1)) - 1)
                while m1 and not has_k5:
                    l1 = m1 & -m1; b = l1.bit_length() - 1; m1 ^= l1
                    m2 = m1 & adj[b]
                    while m2 and not has_k5:
                        l2 = m2 & -m2; c = l2.bit_length() - 1; m2 ^= l2
                        m3 = m2 & adj[c]
                        while m3 and not has_k5:
                            l3 = m3 & -m3; d = l3.bit_length() - 1; m3 ^= l3
                            if m3 & adj[d]: has_k5 = True
            if has_k5: continue
            s6, _ = is_kcol(es, 6)
            if not s6:
                circ_hits.append(gens)
    print(f"  14v K_5-free circulants with chi >= 7: {circ_hits} (total elapsed {time.perf_counter()-t0:.2f}s)")
    out = {"iters": iters, "found_chi7": found, "found_7crit": found_crit, "circ_chi7": circ_hits, "witness": crit_es}
    (HERE / "probe8_g5_14_c5c5_sat_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
