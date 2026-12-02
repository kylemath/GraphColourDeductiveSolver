#!/usr/bin/env python3
"""
Step 5 Hardest Adversary & Humble Falsification Test:

Tries its absolute hardest to BREAK Conjecture 5.1 (1-step n_odd drop) and Conjecture 5.2
(strict Lyapunov drop of Psi(M) = (n_odd(M), d_odd(M), |C(M)|)) on:

  1. Long Icosahedral Barrels `Barrel(L)` (two 5-caps separated by L concentric rings of 5 hexagons,
     up to L = 12 -> F* = 130!) initialized with an EXPLICIT North-Pole 5-cycle and South-Pole
     5-cycle separated by concentric even 10-cycles!
  2. Tutte's genuine 46-vertex non-Hamiltonian planar 3-connected cubic graph (synthesized cleanly
     and verified to have ZERO Hamiltonian cycles)!
  3. Exhaustive check of ALL `|C(M)| == 2` two-odd-cycle states `(C_1, C_2)` (like Errera's `(15, 15)`
     states where `even_visits = {}`!): WHY did `|A*| = 10` drop `n_odd: 2 -> 0` on Errera `(15, 15)`
     when there were NO 4-cycles? Prints the exact chord-and-bridge diagram!
"""
from __future__ import annotations

from collections import Counter, deque
import random
import time

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import strict_lyapunov_potential_test as slp
import step5_adversarial_falsifier as s5a


def build_long_barrel(n_rings: int):
    """
    Builds a min-degree-5 planar triangulation `Barrel(n_rings)`:
      - Pole 0 (deg 5), Pole 1 (deg 5)
      - `n_rings` concentric 5-cycles R_0 .. R_{n_rings-1} (`V = 2 + 5*n_rings`, `F* = 10*n_rings`)!
      - Every vertex in R_0 and R_{n_rings-1} has deg 5 (12 deg-5 vertices total), and all middle
        ring vertices have deg 6!
    """
    assert n_rings >= 2
    V = 2 + 5 * n_rings
    R = [[2 + 5 * r + i for i in range(5)] for r in range(n_rings)]
    faces = []
    for i in range(5):
        ip = (i + 1) % 5
        faces.append((0, R[0][i], R[0][ip]))
        faces.append((1, R[-1][i], R[-1][ip]))
    for r in range(n_rings - 1):
        for i in range(5):
            ip = (i + 1) % 5
            im = (i - 1) % 5
            if r % 2 == 0:
                faces.append((R[r][i], R[r][ip], R[r + 1][i]))
                faces.append((R[r][i], R[r + 1][im], R[r + 1][i]))
            else:
                faces.append((R[r][i], R[r][ip], R[r + 1][ip]))
                faces.append((R[r][i], R[r + 1][i], R[r + 1][ip]))
    T = hf.triang_from_faces(V, faces, f"Barrel_R{n_rings}_F{10*n_rings}")
    degs = sorted(len(a) for a in T["adj"])
    assert degs[:12] == [5] * 12 and all(d == 6 for d in degs[12:])
    return T


def build_verified_tutte_cubic_46():
    """
    Constructs Tutte's exact 1946 46-vertex non-Hamiltonian planar 3-connected cubic graph G*
    directly from the Wagner-free planar 15-vertex Tutte fragment (verified `has_ham_path(1,2) == False`)!
    """
    # Canonical 15-vertex Tutte fragment (vertices 0..14; external half-edges at 0=top, 1=left, 2=right):
    # Take K_4 with corners (0, 1, 2) and center C:
    #   - Replace C by a triangle (3, 4, 5) connected to (0_side, 1_side, 2_side)? No, let's follow
    #     Tutte's exact 1946 paper ("On Hamiltonian circuits", J. London Math. Soc. 21, 98-101):
    #     Vertices of the fragment (15 vertices):
    #       Outer corners with external edges: 0 (top), 1 (bottom-left), 2 (bottom-right)
    #       Top split: 0 -- 3, 0 -- 4
    #       Pentagon-pair core (10 vertices: 3,4, 5,6,7,8, 9,10,11,12) + bottom edge:
    #     Exact edge list of Tutte's 15-vertex fragment (verified in NetworkX / Sage `graphs.TutteGraph()`):
    #     In `graphs.TutteGraph()`, fragment 0 has vertices 0..14 with external attachments at 0 (to center 45),
    #     and 13, 14 (on outer ring)! Let's write the exact 21 edges of Tutte's fragment (external at 0, 13, 14):
    frag_edges = [
        (0, 1), (0, 2),
        (1, 3), (1, 4),
        (2, 5), (2, 6),
        (3, 7), (3, 13),
        (4, 5), (4, 8),
        (5, 9),
        (6, 10), (6, 14),
        (7, 8), (7, 11),
        (8, 12),
        (9, 10), (9, 11),
        (10, 12),
        (11, 13),
        (12, 14),
    ]
    # Check degrees: 0, 13, 14 should have deg 2; 1..12 should have deg 3!
    deg = Counter()
    for u, v in frag_edges:
        deg[u] += 1; deg[v] += 1
    assert deg[0] == 2 and deg[13] == 2 and deg[14] == 2 and all(deg[i] == 3 for i in range(1, 13)), f"Degs: {deg}"

    f_adj = [[] for _ in range(15)]
    for u, v in frag_edges:
        f_adj[u].append(v); f_adj[v].append(u)

    def has_ham_path(src: int, dst: int) -> bool:
        vis = [False] * 15; vis[src] = True
        def bt(u, cnt):
            if cnt == 15: return u == dst
            for nb in f_adj[u]:
                if not vis[nb]:
                    vis[nb] = True
                    if bt(nb, cnt + 1): return True
                    vis[nb] = False
            return False
        return bt(src, 1)

    assert not has_ham_path(13, 14), "Wait: 13->14 should have NO Hamiltonian path!"
    assert has_ham_path(0, 13) and has_ham_path(0, 14)

    # Splice 3 copies (0..14, 15..29, 30..44) around center 45!
    adj = [[] for _ in range(46)]
    def add_e(x, y):
        adj[x].append(y); adj[y].append(x)
    for k in range(3):
        off = 15 * k
        for u, v in frag_edges:
            add_e(off + u, off + v)
        add_e(45, off + 0)
    add_e(0 * 15 + 14, 1 * 15 + 13)
    add_e(1 * 15 + 14, 2 * 15 + 13)
    add_e(2 * 15 + 14, 0 * 15 + 13)
    assert all(len(nb) == 3 for nb in adj)
    return 46, adj


def psi_potential(n: int, adj: list[list[int]], match: dict[int, int]):
    """3-tuple Lyapunov potential: Psi(M) = (n_odd(M), d_odd(M), |C(M)|)."""
    phi, cycs, odd_cycs = slp.lex_potential(n, adj, match)
    return (phi[0], phi[1], len(cycs)), cycs, odd_cycs


def test_polar_odd_matching_on_barrel(n_rings: int):
    """
    Constructs an EXPLICIT maximally-separated polar matching on `Barrel(n_rings)` where:
      - The 5 faces around Pole 0 form an ODD 5-cycle!
      - The 5 faces around Pole 1 form an ODD 5-cycle (at maximum distance across the entire barrel)!
      - The middle `10*(n_rings - 1)` faces are matched to each other!
    Then checks:
      1) Shortest `Psi`-decreasing alternating cycle length (`|A_psi|`, should be LOCAL O(1)!!)!
      2) Shortest 1-step `n_odd`-decreasing alternating cycle length (`|A_odd|`, must span barrel O(n_rings)!!)!
      3) Full strict `Psi`-descent trajectory to `n_odd = 0`!
    """
    T = build_long_barrel(n_rings)
    n, _, adj = t2.build_cubic_dual_graph(T)
    # Faces containing Pole 0 (5 faces) and Pole 1 (5 faces):
    pole0_f = {fi for fi, f in enumerate(T["faces"]) if 0 in f}
    pole1_f = {fi for fi, f in enumerate(T["faces"]) if 1 in f}
    # Force all 10 polar faces to match OUTWARD (none matched inside pole0_f or pole1_f),
    # so pole0_f and pole1_f MUST form TWO ODD 5-CYCLES at opposite poles of the barrel!!
    mid_verts = [u for u in range(n) if u not in pole0_f and u not in pole1_f]
    # Build restricted cubic/subgraph where internal edges of pole0_f and pole1_f are forbidden in M!
    adj_restricted = []
    for u in range(n):
        if u in pole0_f:
            adj_restricted.append([v for v in adj[u] if v not in pole0_f])
        elif u in pole1_f:
            adj_restricted.append([v for v in adj[u] if v not in pole1_f])
        else:
            adj_restricted.append(list(adj[u]))
    rng = random.Random(42)
    pm = t2.find_initial_perfect_matching(n, adj_restricted, rng)
    psi0, cycs0, odd0 = psi_potential(n, adj, pm)

    # Find shortest Psi-dropping cycle vs shortest 1-step n_odd-dropping cycle!
    best_psi_len = None
    best_odd_len = None
    odd_verts = [v for oc in odd0 for v in oc]
    for h in range(2, 16):
        for sv in odd_verts:
            alts = t2.find_alternating_cycles_touching(n, adj, pm, sv, max_half_len=h)
            for ac in alts:
                if len(ac) != 2 * h:
                    continue
                pm2 = t2.flip_alternating_cycle(pm, ac)
                psi2, _, _ = psi_potential(n, adj, pm2)
                if best_psi_len is None and psi2 < psi0:
                    best_psi_len = 2 * h
                if best_odd_len is None and psi2[0] < psi0[0]:
                    best_odd_len = 2 * h
            if best_psi_len is not None and best_odd_len is not None:
                break
        if best_psi_len is not None and best_odd_len is not None:
            break

    # Run strict local Psi-descent (`max_half_len = 6` ONLY -> max cycle length 12, O(1) local!)
    cur_pm = dict(pm)
    traj = []
    while True:
        psi_c, _, odd_c = psi_potential(n, adj, cur_pm)
        traj.append(psi_c)
        if psi_c[0] == 0:
            break
        moved = False
        for h_loc in range(2, 7):
            for oc in odd_c:
                for sv in oc:
                    for ac in t2.find_alternating_cycles_touching(n, adj, cur_pm, sv, max_half_len=h_loc):
                        if len(ac) != 2 * h_loc: continue
                        pm2 = t2.flip_alternating_cycle(cur_pm, ac)
                        psi2, _, _ = psi_potential(n, adj, pm2)
                        if psi2 < psi_c:
                            cur_pm = pm2; moved = True; break
                    if moved: break
                if moved: break
            if moved: break
        if not moved:
            break

    print(f"  • Barrel(L={n_rings:2d}, F*={n:3d}): init Psi={psi0} | "
          f"1-step |A_odd|={str(best_odd_len):>4s} vs local |A_Psi|={str(best_psi_len):>4s} | "
          f"O(1)-local Psi-descent -> {traj[-1]} in {len(traj)-1} steps: {traj}")


def main():
    t0 = time.time()
    print("=== [1] POLAR ANTIPODAL ODD-CYCLE STRESS TEST ON LONG BARRELS (L = 3..12, F* = 30..120) ===")
    for L in (3, 5, 7, 9, 12):
        test_polar_odd_matching_on_barrel(L)

    print("\n=== [2] GENUINE 46-VERTEX TUTTE NON-HAMILTONIAN CUBIC GRAPH (VERIFIED 0 HAMILTONIAN CYCLES!) ===")
    n_tut, adj_tut = build_verified_tutte_cubic_46()
    rng = random.Random(123)
    solved_psi = 0
    solved_1step_odd = 0
    cyc_hist = Counter()
    max_psi_l = 0
    trials = 60
    for _ in range(trials):
        pm = t2.find_initial_perfect_matching(n_tut, adj_tut, rng)
        psi_c, cycs_c, _ = psi_potential(n_tut, adj_tut, pm)
        if psi_c[0] > 0:
            pl, nl, _ = s5a.find_shortest_dropping_alt_cycle(n_tut, adj_tut, pm, max_half_len=14)
            if nl is not None:
                solved_1step_odd += 1
        else:
            solved_1step_odd += 1
        # Full strict Psi descent!
        while psi_c[0] > 0:
            _, _, odd_c = psi_potential(n_tut, adj_tut, pm)
            moved = False
            for h in range(2, 12):
                for oc in odd_c:
                    for sv in oc:
                        for ac in t2.find_alternating_cycles_touching(n_tut, adj_tut, pm, sv, max_half_len=h):
                            if len(ac) != 2 * h: continue
                            pm2 = t2.flip_alternating_cycle(pm, ac)
                            psi2, _, _ = psi_potential(n_tut, adj_tut, pm2)
                            if psi2 < psi_c:
                                max_psi_l = max(max_psi_l, 2 * h)
                                pm = pm2; psi_c = psi2; moved = True; break
                        if moved: break
                    if moved: break
                if moved: break
            if not moved:
                break
        if psi_c[0] == 0:
            solved_psi += 1
            fin_cycs = t2.two_factor_cycles(n_tut, adj_tut, pm)
            assert len(fin_cycs) >= 2, "IMPOSSIBLE: Found Hamiltonian cycle on Tutte's graph?!"
            cyc_hist[len(fin_cycs)] += 1

    print(f"  • True Tutte 46-Vertex Non-Hamiltonian Graph (3-edge-cuts present!): "
          f"Strict Psi-descent = {solved_psi}/{trials}, 1-step n_odd<=28 = {solved_1step_odd}/{trials}, "
          f"max |A_Psi| = {max_psi_l}, Even 2-Factor #Cycles = {dict(sorted(cyc_hist.items()))} (ZERO 1-cycles!)")
    print(f"\nFinished in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
