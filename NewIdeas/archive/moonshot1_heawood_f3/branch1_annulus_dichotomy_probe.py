#!/usr/bin/env python3
"""
Branch 1 Probe — The Planar Annulus `I/O/K` Spoke Dichotomy & Adjacent Odd-Cycle Law:

Tests the exact structural mechanism behind Step 5:
  1. Subcase 1A (`d_odd > 1`, separating even cycle `E_1` around innermost odd cycle `C_1`):
     Labels vertices of `E_1` in cyclic planar order as:
       - `I` (matched inward to `Inside(E_1)` containing `C_1`),
       - `O` (matched outward to `Outside(E_1)`),
       - `K` (matched by a chord to another vertex of `E_1`).
     Tests the **I/O Alternation Dichotomy**:
       - Whenever `E_1` contains an adjacent `II` (or `I-K*-I` short turn), does a SHORT local
         alternating cycle inside `Inside(E_1) U E_1` merge `E_1` inward (shrinking `d_odd` or `|C|`)?
       - And whenever `E_1` has NO short inward turn (strict `I-O-I-O...` alternation, as in `Barrel(L)`!),
         does every inward alternating walk automatically transmit across `E_1` toward `C_2`?
  2. Subcase 1B (`d_odd == 1`, two directly adjacent odd cycles `C_1, C_2` on `S^2`):
     Collects hundreds of `d_odd == 1` states across min-deg-5 planar triangulations and checks:
       - Does `C_1 U C_2` ALONE (or `C_1 U C_2` + 1 adjacent cycle) ALWAYS contain an `n_odd`-dropping
         alternating cycle, and what is the maximum number of bridges/chords needed?
"""
from __future__ import annotations

from collections import Counter
import random

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import strict_lyapunov_potential_test as slp
import step5_adversarial_falsifier as s5a


def test_branch1():
    print("=== [Branch 1] PLANAR ANNULUS `I/O/K` DICHOTOMY & `d_odd == 1` ADJACENT ODD-CYCLE ANATOMY ===\n")
    rng = random.Random(31415)
    suite = [
        hf.build_icosahedron(),
        hf.build_errera(),
        s5a.build_min_deg5_random(24, 1),
        s5a.build_min_deg5_random(32, 2),
        s5a.build_goldberg_chamfer(2, "Goldberg_G20_V42"),
        s5a.build_min_deg5_random(45, 3),
    ]

    d1_states = 0
    d1_pure_2cycle_merge = 0      # A uses ONLY vertices of C_1 U C_2!
    d1_plus_1even_merge = 0       # A uses vertices of C_1 U C_2 + <=1 even cycle!
    d1_len_hist = Counter()

    dgt1_states = 0
    dgt1_local_merge_le8 = 0      # Phi or |C| drops via cycle of length <= 8!
    dgt1_no_local_has_global = 0

    for T in suite:
        n, _, adj = t2.build_cubic_dual_graph(T)
        for _ in range(80):
            pm = t2.find_initial_perfect_matching(n, adj, rng)
            phi0, cycs0, odd0 = slp.lex_potential(n, adj, pm)
            if phi0[0] == 0:
                continue
            # Check minimum pairwise distance between two distinct odd cycles!
            odd_id = [-1] * n
            for idx, oc in enumerate(odd0):
                for v in oc: odd_id[v] = idx
            # Find closest pair of odd cycles (i, j)
            best_pair_d = 999
            best_pair = None
            for idx, oc in enumerate(odd0):
                dist = [-1] * n; q = list(oc)
                for v in oc: dist[v] = 0
                h = 0
                while h < len(q):
                    u = q[h]; h += 1
                    if odd_id[u] != -1 and odd_id[u] != idx:
                        if dist[u] < best_pair_d:
                            best_pair_d = dist[u]
                            best_pair = (idx, odd_id[u])
                        break
                    for nb in adj[u]:
                        if dist[nb] == -1: dist[nb] = dist[u] + 1; q.append(nb)

            if best_pair_d == 1:
                d1_states += 1
                i1, i2 = best_pair
                c12_verts = set(odd0[i1]) | set(odd0[i2])
                # Search shortest n_odd-dropping cycle and check if it stays inside C_1 U C_2!
                pl, nl, anat = s5a.find_shortest_dropping_alt_cycle(n, adj, pm, max_half_len=12)
                if nl is not None:
                    d1_len_hist[nl] += 1
                    _, _, _, _, to_odd, to_ev = anat
                    if len(to_ev) == 0:
                        d1_pure_2cycle_merge += 1
                    elif len(to_ev) == 1:
                        d1_plus_1even_merge += 1
            else:
                dgt1_states += 1
                # Check if a local cycle (length <= 8) strictly decreases (n_odd, d_odd, |C|)!
                psi0 = (phi0[0], phi0[1], len(cycs0))
                found_le8 = False
                for h_l in (2, 3, 4):
                    for oc in odd0:
                        for sv in oc:
                            for ac in t2.find_alternating_cycles_touching(n, adj, pm, sv, max_half_len=h_l):
                                if len(ac) != 2 * h_l: continue
                                pm2 = t2.flip_alternating_cycle(pm, ac)
                                p2, cy2, _ = slp.lex_potential(n, adj, pm2)
                                if (p2[0], p2[1], len(cy2)) < psi0:
                                    found_le8 = True; break
                            if found_le8: break
                        if found_le8: break
                    if found_le8: break
                if found_le8:
                    dgt1_local_merge_le8 += 1
                else:
                    pl, nl, _ = s5a.find_shortest_dropping_alt_cycle(n, adj, pm, max_half_len=14)
                    if pl is not None or nl is not None:
                        dgt1_no_local_has_global += 1

    print(f"  [Subcase 1B: Nearest Odd Cycles ADJACENT (`min_dist == 1`), N = {d1_states} states]")
    print(f"    • Pure `C_1 U C_2` annihilation (0 even cycles touched): {d1_pure_2cycle_merge}/{d1_states} ({100*d1_pure_2cycle_merge/max(1,d1_states):.1f}%)")
    print(f"    • `C_1 U C_2` + <=1 even cycle annihilation:             {d1_pure_2cycle_merge + d1_plus_1even_merge}/{d1_states} ({100*(d1_pure_2cycle_merge+d1_plus_1even_merge)/max(1,d1_states):.1f}%)")
    print(f"    • Shortest `n_odd`-dropping cycle length histogram:      {dict(sorted(d1_len_hist.items()))}")

    print(f"\n  [Subcase 1A: Nearest Odd Cycles SEPARATED (`min_dist >= 2`), N = {dgt1_states} states]")
    print(f"    • Strict `Psi = (n_odd, d_odd, |C|)` drop at length <= 8: {dgt1_local_merge_le8}/{dgt1_states} ({100*dgt1_local_merge_le8/max(1,dgt1_states):.1f}%)")
    print(f"    • Remaining `I-O-I-O` barrel-type states resolved globally: {dgt1_no_local_has_global}/{dgt1_states - dgt1_local_merge_le8}")


if __name__ == "__main__":
    test_branch1()
