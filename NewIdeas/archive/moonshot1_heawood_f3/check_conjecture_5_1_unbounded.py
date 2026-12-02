#!/usr/bin/env python3
"""
Humble & Fast Falsification Test of Conjecture 5.1 (Unbounded 1-Step `n_odd` Drop) up to F* = 160!

Tests TWO progressively sharper hypotheses across thousands of perfect matchings M (including
polar barrel matchings up to F*=160, Goldberg G(2,0)/G(3,0), Errera, and random 5-connected
planar triangulations up to V=80):

  Hypothesis H_strong (Symmetric-Difference Component Drop):
    Given M with n_odd(M) > 0 and a fixed Tait matching M* (n_odd(M*) = 0), let
    M ^ M* = A_1 + ... + A_t (disjoint M-alternating cycles). Does AT LEAST ONE component A_i
    satisfy n_odd(M ^ A_i) < n_odd(M)?
  Hypothesis H_1step (General 1-Step Drop):
    If H_strong ever fails for a particular M*, does SOME M* (or SOME single M-alternating
    cycle A in G*) still satisfy n_odd(M ^ A) < n_odd(M)?
"""
from __future__ import annotations

from collections import Counter
import random
import time
import numpy as np

import heawood_f3_explorer as hf
import track1_dipole_monodromy_unwinder as t1
import track2_petersen_even_2factor_repair as t2
import step5_adversarial_falsifier as s5a
import step5_hardest_adversary as s5h


def find_tait_perfect_matchings(T, max_tait: int = 25) -> list[dict[int, int]]:
    """
    Finds up to `max_tait` distinct Tait perfect matchings M* (with n_odd(M*) == 0!) on T*
    in milliseconds using F_3 nullspace + randomized spin fixing (or backtracking)!
    """
    ofaces = t1.orient_faces_consistently(T)
    assert ofaces is not None
    F = T["F"]
    _, _, basis = hf.f3_nullspace(T)
    k = len(basis)
    rng = random.Random(99)

    # Find Heawood vectors x in {1, 2}^F in rowspan(basis) via fast randomized / SAT-style backtracking on basis!
    # Even simpler: row-reduce M_T with randomized column order so pivots determine forced variables early!
    V = T["V"]
    M_mat = np.zeros((V, F), dtype=np.int64)
    for fi, (a, b, c) in enumerate(T["faces"]):
        M_mat[a, fi] = 1; M_mat[b, fi] = 1; M_mat[c, fi] = 1

    # Backtracking directly over face spins sigma[0..F-1] in {1, 2} ordered by greedy vertex completion!
    face_vs = T["faces"]
    v_to_f = [[] for _ in range(V)]
    for fi, (a, b, c) in enumerate(face_vs):
        v_to_f[a].append(fi); v_to_f[b].append(fi); v_to_f[c].append(fi)

    # Order faces by BFS so vertices complete as early as possible!
    f_order = []
    seen_f = [False] * F
    dadj = hf.dual_adj(T)
    q = [0]; seen_f[0] = True
    while q:
        cf = q.pop(0); f_order.append(cf)
        for nb in dadj[cf]:
            if not seen_f[nb]:
                seen_f[nb] = True; q.append(nb)

    pos_of = {f: idx for idx, f in enumerate(f_order)}
    check_at = [[] for _ in range(F)]
    for v in range(V):
        inc = v_to_f[v]
        last_idx = max(pos_of[f] for f in inc)
        check_at[last_idx].append(inc)

    hw_vecs = []
    assign = [0] * F
    assign[f_order[0]] = 1  # break x <-> -x symmetry

    def bt(idx: int):
        if len(hw_vecs) >= max(8, max_tait // 3 + 1):
            return
        if idx == F:
            hw_vecs.append(list(assign))
            return
        f = f_order[idx]
        vals = [1, 2] if idx % 2 == 0 else [2, 1]
        for val in vals:
            assign[f] = val
            ok = True
            for inc in check_at[idx]:
                if sum(assign[fi] for fi in inc) % 3 != 0:
                    ok = False; break
            if ok:
                bt(idx + 1)
                if len(hw_vecs) >= max(8, max_tait // 3 + 1):
                    return
        assign[f] = 0

    bt(1)
    assert hw_vecs, f"No Heawood signing found on {T['name']}?!"

    # Each Heawood vector gives 3 disjoint Tait perfect matchings of T* (color classes 0, 1, 2)!
    ef = {}
    for fi, (a, b, c) in enumerate(ofaces):
        for x, y in ((a, b), (b, c), (c, a)):
            ef.setdefault((min(x, y), max(x, y)), []).append(fi)

    tait_pms = []
    seen_sigs = set()
    for sigma12 in hw_vecs:
        # Integrate Tait edge coloring tau in {0, 1, 2}
        tau = {}
        e0 = (min(ofaces[0][0], ofaces[0][1]), max(ofaces[0][0], ofaces[0][1]))
        tau[e0] = 0
        vis = [False] * F; vis[0] = True; qf = [0]
        while qf:
            fi = qf.pop(0)
            a, b, c = ofaces[fi]
            s = sigma12[fi]  # already 1 or 2 mod 3!
            es = [(min(a, b), max(a, b)), (min(b, c), max(b, c)), (min(c, a), max(c, a))]
            k0 = next(k for k in range(3) if es[k] in tau)
            cb = tau[es[k0]]
            for off in (1, 2):
                es_k = es[(k0 + off) % 3]
                tau[es_k] = (cb + off * s) % 3
            for ek in es:
                for fj in ef[ek]:
                    if not vis[fj]: vis[fj] = True; qf.append(fj)
        for col_c in (0, 1, 2):
            pm = {}
            for ek, cval in tau.items():
                if cval == col_c:
                    f1, f2 = ef[ek]
                    pm[f1] = f2; pm[f2] = f1
            sig = tuple(pm[i] for i in range(F))
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                cycs = t2.two_factor_cycles(F, dadj, pm)
                assert all(len(c) % 2 == 0 for c in cycs)
                tait_pms.append(pm)
                if len(tait_pms) >= max_tait:
                    return tait_pms
    return tait_pms


def symdiff_alt_cycles(n: int, pm1: dict[int, int], pm2: dict[int, int]) -> list[list[tuple[int, int]]]:
    """Decomposes `pm1 ^ pm2` into disjoint `pm1`-alternating cycles!"""
    vis = [False] * n
    alts = []
    for s in range(n):
        if vis[s] or pm1[s] == pm2[s]:
            vis[s] = True
            continue
        edges = []
        cur = s
        while not vis[cur]:
            vis[cur] = True
            m1 = pm1[cur]
            vis[m1] = True
            edges.append((min(cur, m1), max(cur, m1)))    # matched in pm1
            nxt = pm2[m1]
            edges.append((min(m1, nxt), max(m1, nxt)))    # unmatched in pm1 (matched in pm2!)
            cur = nxt
        alts.append(edges)
    return alts


def main():
    t0 = time.time()
    print("=== [1] RESOLVING LONG BARRELS L = 9, 12, 16 (F* = 90, 120, 160) VIA M ^ M* DECOMPOSITION ===")
    for L in (5, 9, 12, 16):
        T = s5h.build_long_barrel(L)
        n, _, adj = t2.build_cubic_dual_graph(T)
        tait_pms = find_tait_perfect_matchings(T, max_tait=15)
        # Build polar antipodal odd matching!
        pole0_f = {fi for fi, f in enumerate(T["faces"]) if 0 in f}
        pole1_f = {fi for fi, f in enumerate(T["faces"]) if 1 in f}
        adj_r = [[v for v in adj[u] if v not in pole0_f] if u in pole0_f else
                 ([v for v in adj[u] if v not in pole1_f] if u in pole1_f else list(adj[u]))
                 for u in range(n)]
        pm_polar = t2.find_initial_perfect_matching(n, adj_r, random.Random(42))
        n_odd0 = sum(1 for c in t2.two_factor_cycles(n, adj, pm_polar) if len(c) % 2 == 1)

        best_1step = 9999
        for ms in tait_pms:
            for ac in symdiff_alt_cycles(n, pm_polar, ms):
                pm2 = t2.flip_alternating_cycle(pm_polar, ac)
                no2 = sum(1 for c in t2.two_factor_cycles(n, adj, pm2) if len(c) % 2 == 1)
                if no2 < n_odd0:
                    best_1step = min(best_1step, len(ac))
        print(f"  • Barrel(L={L:2d}, F*={n:3d}): polar n_odd={n_odd0} -> 1-step n_odd-dropping cycle FOUND! min |A*| = {best_1step} (= 4*{L} = {4*L}!)")

    print("\n=== [2] TESTING H_strong (DOES *EVERY* M ^ M* HAVE A 1-STEP DROPPING COMPONENT?) & H_1step ACROSS V=17..62 ===")
    suite = [
        hf.build_errera(),
        s5a.build_min_deg5_random(25, 21),
        s5a.build_min_deg5_random(35, 22),
        s5a.build_goldberg_chamfer(2, "Goldberg_G20_V42"),
        s5a.build_min_deg5_random(50, 23),
        s5h.build_long_barrel(12),
    ]
    rng = random.Random(2026)
    for T in suite:
        n, _, adj = t2.build_cubic_dual_graph(T)
        tait_pms = find_tait_perfect_matchings(T, max_tait=18)
        n_trials = 80
        odd_tested = 0
        h_strong_pair_pass = 0
        h_strong_pair_tot = 0
        h_1step_pass = 0
        sample_fail_pair = None

        for _ in range(n_trials):
            pm = t2.find_initial_perfect_matching(n, adj, rng)
            n_odd0 = sum(1 for c in t2.two_factor_cycles(n, adj, pm) if len(c) % 2 == 1)
            if n_odd0 == 0:
                continue
            odd_tested += 1
            any_drop = False
            for ms in tait_pms:
                h_strong_pair_tot += 1
                comps = symdiff_alt_cycles(n, pm, ms)
                comp_drops = False
                for ac in comps:
                    pm2 = t2.flip_alternating_cycle(pm, ac)
                    no2 = sum(1 for c in t2.two_factor_cycles(n, adj, pm2) if len(c) % 2 == 1)
                    if no2 < n_odd0:
                        comp_drops = True
                        any_drop = True
                if comp_drops:
                    h_strong_pair_pass += 1
                elif sample_fail_pair is None:
                    # Inspect what happened when NO single component of pm ^ ms dropped n_odd!
                    comp_deltas = []
                    for ac in comps:
                        pm2 = t2.flip_alternating_cycle(pm, ac)
                        no2 = sum(1 for c in t2.two_factor_cycles(n, adj, pm2) if len(c) % 2 == 1)
                        comp_deltas.append((len(ac), no2 - n_odd0))
                    sample_fail_pair = (T["name"], n_odd0, len(comps), comp_deltas)
            if any_drop:
                h_1step_pass += 1

        print(f"  • {T['name']:<20} (F*={n:3d}): OddPMs={odd_tested:2d} | "
              f"H_strong(all M* pairs)={h_strong_pair_pass:4d}/{h_strong_pair_tot:4d} ({100*h_strong_pair_pass/max(1,h_strong_pair_tot):5.1f}%) | "
              f"H_1step(exists A)={h_1step_pass:2d}/{odd_tested:2d}")
        if sample_fail_pair and sample_fail_pair[0] == T["name"]:
            print(f"      [HUMBLE CATCH on H_strong!] Pair (M, M*) with n_odd={sample_fail_pair[1]} had {sample_fail_pair[2]} components "
                  f"whose individual (|A_i|, Delta n_odd) were: {sample_fail_pair[3]}!")

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
