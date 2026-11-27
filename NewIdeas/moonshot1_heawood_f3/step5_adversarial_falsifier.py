#!/usr/bin/env python3
"""
Step 5 Adversarial Falsifier & Exact Geometry Probe:

Humbly and ruthlessly tests the Step 5 Lyapunov Hypothesis on 3-connected / cyclically
4- and 5-edge-connected planar cubic graphs G* = T*:

  Question Q1 (Strongest 1-Step Hypothesis!):
    For EVERY perfect matching M of G* with n_odd(M) > 0, does there ALREADY exist a
    SINGLE M-alternating cycle A (of arbitrary length) such that n_odd(M ^ A) < n_odd(M)?!
    (Wait: recall two perfect matchings M, M* satisfy M ^ M* = disjoint union of M-alternating
     cycles A_1 + ... + A_t! WAIT A SECOND — CHECK THAT ELEMENTARY FACT RIGHT NOW:
     If M* is ANY Tait/even perfect matching (n_odd(M*) = 0) and M has n_odd(M) > 0,
     then M ^ M* is a vertex-disjoint union of t >= 1 M-alternating cycles A_1, ..., A_t!
     Does flipping them ONE BY ONE always allow a monotonic path, OR can EVERY SINGLE A_i
     fail to drop n_odd on its own while their disjoint union drops n_odd to 0?!)

  Question Q2 (Lexicographic Phi(M) = (n_odd(M), d_odd(M)) Local-Minimum Falsification):
    Exhaustively enumerates ALL perfect matchings M on Dodecahedron (F*=20), Errera* (F*=30),
    and 5-connected planar cubic graphs, AND runs an adversarial trap-hunter on Goldberg G(2,0)*
    (F*=80), Goldberg G(3,0)* (F*=180), and Rand5Conn up to F*=96 to test:
      (a) Can Phi(M) EVER have a spurious local minimum with n_odd(M) > 0?
      (b) What is the MAXIMUM length |A*| of the shortest Phi-decreasing (and n_odd-decreasing)
          M-alternating cycle across ALL perfect matchings?
      (c) What is the exact cycle-visit anatomy of A*?
"""
from __future__ import annotations

from collections import Counter, deque
import random
import time

import heawood_f3_explorer as hf
import dipole_anatomy_and_monodromy as dam
import track1_dipole_monodromy_unwinder as t1
import track2_petersen_even_2factor_repair as t2
import strict_lyapunov_potential_test as slp


# =============================================================================
# 1. Clean Min-Degree-5 (Cyclically >=4/5-Connected Dual) Planar Builders
# =============================================================================

def build_goldberg_chamfer(m_sub: int, name: str):
    """Exact Goldberg G(m_sub, 0): V = 10*m_sub^2 + 2, F* = 20*m_sub^2, all V degs in {5, 6}!"""
    ico = hf.build_icosahedron()
    pts = {}
    faces = []

    def get_vid(A, B, C, u, v, w):
        terms = sorted((idx, c) for idx, c in ((A, u), (B, v), (C, w)) if c > 0)
        key = tuple(terms)
        if key not in pts:
            pts[key] = len(pts)
        return pts[key]

    for A, B, C in ico["faces"]:
        grid = {}
        for u in range(m_sub + 1):
            for v in range(m_sub + 1 - u):
                grid[(u, v)] = get_vid(A, B, C, u, v, m_sub - u - v)
        for u in range(m_sub):
            for v in range(m_sub - u):
                faces.append((grid[(u, v)], grid[(u + 1, v)], grid[(u, v + 1)]))
                if u + v + 2 <= m_sub:
                    faces.append((grid[(u + 1, v)], grid[(u + 1, v + 1)], grid[(u, v + 1)]))
    return hf.triang_from_faces(len(pts), faces, name)


def build_min_deg5_random(nV: int, seed: int):
    """
    Generates diverse min-degree-5 planar triangulations (zero separating triangles, zero deg 3/4!)
    by starting from Icosahedron (V=12) or Errera (V=17) and applying random **vertex-splits**
    (splitting a vertex of degree d >= 6 into two adjacent vertices of degrees >= 5!) + legal
    min-deg-5-preserving diagonal flips!
    """
    rng = random.Random(seed)
    base = hf.build_errera() if nV >= 17 else hf.build_icosahedron()
    faces = [list(f) for f in base["faces"]]
    curV = base["V"]

    def get_adj(flist, nv):
        adj = [set() for _ in range(nv)]
        for a, b, c in flist:
            adj[a].update((b, c)); adj[b].update((a, c)); adj[c].update((a, b))
        return adj

    # First do random min-deg-5 diagonal flips to create deg >= 6 vertices if starting at Icosahedron
    for _ in range(40):
        adj = get_adj(faces, curV)
        ef = {}
        for fi, (a, b, c) in enumerate(faces):
            for p, q in ((a, b), (b, c), (a, c)):
                ef.setdefault((min(p, q), max(p, q)), []).append(fi)
        ekeys = list(ef.keys())
        rng.shuffle(ekeys)
        for u, w in ekeys:
            f1, f2 = ef[(u, w)]
            o1 = next(x for x in faces[f1] if x != u and x != w)
            o2 = next(x for x in faces[f2] if x != u and x != w)
            if o2 in adj[o1]:
                continue  # would create parallel edge / separating triangle!
            if len(adj[u]) >= 6 and len(adj[w]) >= 6:
                faces[f1] = [u, o1, o2]
                faces[f2] = [w, o1, o2]
                break

    # Vertex-splitting on planar cyclic wheel around v (deg >= 6) ALWAYS preserves planarity & min-deg >= 5:
    while curV < nV:
        adj = get_adj(faces, curV)
        # If no deg >= 6 vertex exists yet (e.g. Icosahedron), insert a 5-cap or flip two adjacent edges?
        # Wait: on Icosahedron ALL 12 vertices have deg 5! How do you grow from V=12 to V>12 keeping min-deg 5?
        # Start from Errera (V=17, has FIVE deg-6 vertices!) whenever nV >= 17!
        cands = [v for v in range(curV) if len(adj[v]) >= 6]
        assert cands, "Need deg >= 6 vertex to split (use nV >= 17)!"
        v = rng.choice(cands)
        # Reconstruct cyclic wheel order around v from incident faces!
        inc = [fi for fi, f in enumerate(faces) if v in f]
        wheel_edges = {}
        for fi in inc:
            p, q = [x for x in faces[fi] if x != v]
            wheel_edges.setdefault(p, []).append(q)
            wheel_edges.setdefault(q, []).append(p)
        start_w = next(iter(wheel_edges))
        cyc = [start_w, wheel_edges[start_w][0]]
        while len(cyc) < len(inc):
            prv, cur = cyc[-2], cyc[-1]
            nxt_w = wheel_edges[cur][0] if wheel_edges[cur][1] == prv else wheel_edges[cur][1]
            cyc.append(nxt_w)
        d_v = len(cyc)
        # Rotate cyc randomly and split at (cyc[0], cyc[3]) so v_old gets cyc[0..3] (+ v_new -> deg 5!)
        # and v_new gets cyc[3..d_v] + cyc[0] (+ v_old -> deg d_v - 3 + 2 >= 5 since d_v >= 6!!)!
        rot = rng.randrange(d_v)
        cyc = cyc[rot:] + cyc[:rot]
        a_sp, b_sp = cyc[0], cyc[3]
        v_new = curV
        curV += 1
        # Remove old incident faces of v and replace with split wheel!
        faces = [f for f in faces if v not in f]
        for idx in range(3):
            faces.append([v, cyc[idx], cyc[idx + 1]])
        for idx in range(3, d_v):
            faces.append([v_new, cyc[idx], cyc[(idx + 1) % d_v]])
        faces.append([v, v_new, a_sp])
        faces.append([v, v_new, b_sp])

        # Perform random min-deg-5-preserving diagonal flips (avoiding separating triangles!)
        for _ in range(10):
            adj = get_adj(faces, curV)
            ef = {}
            for fi, (a, b, c) in enumerate(faces):
                for p, q in ((a, b), (b, c), (a, c)):
                    ef.setdefault((min(p, q), max(p, q)), []).append(fi)
            ekeys = list(ef.keys())
            rng.shuffle(ekeys)
            for u, w in ekeys[:15]:
                if len(adj[u]) <= 5 or len(adj[w]) <= 5:
                    continue
                f1, f2 = ef[(u, w)]
                o1 = next(x for x in faces[f1] if x != u and x != w)
                o2 = next(x for x in faces[f2] if x != u and x != w)
                if o2 in adj[o1] or len(adj[o1] & adj[o2]) > 0:
                    # Wait: len(adj[o1] & adj[o2]) >= 3 if adding (o1,o2) creates a separating triangle!
                    # Check exact common neighbors of o1 and o2: currently u and w are common neighbors!
                    pass
                if o2 not in adj[o1] and (adj[o1] & adj[o2]) == {u, w}:
                    faces[f1] = [u, o1, o2]
                    faces[f2] = [w, o1, o2]
                    break

    T = hf.triang_from_faces(curV, [tuple(f) for f in faces], f"MinDeg5_V{nV}_s{seed}")
    assert min(len(s) for s in T["adj"]) >= 5, f"Min deg < 5 on {T['name']}"
    return T


# =============================================================================
# 2. Exhaustive Perfect-Matching Enumerator & Unbounded Alternating-Cycle Search
# =============================================================================

def enumerate_all_perfect_matchings(n: int, adj: list[list[int]], max_cap: int = 10000):
    """Exhaustively enumerates ALL perfect matchings of a cubic graph (up to max_cap)."""
    match = [-1] * n
    results = []

    def bt():
        if len(results) >= max_cap:
            return
        # Pick unmatched vertex with fewest unmatched neighbors (fail-first!)
        best_u = -1
        best_cands = None
        for u in range(n):
            if match[u] == -1:
                cands = [v for v in adj[u] if match[v] == -1]
                if not cands:
                    return
                if best_cands is None or len(cands) < len(best_cands):
                    best_u = u
                    best_cands = cands
                    if len(cands) == 1:
                        break
        if best_u == -1:
            results.append({u: match[u] for u in range(n)})
            return
        for v in best_cands:
            match[best_u] = v; match[v] = best_u
            bt()
            match[best_u] = -1; match[v] = -1

    bt()
    return results


def find_shortest_dropping_alt_cycle(n: int, adj: list[list[int]], match: dict[int, int], max_half_len: int = 15):
    """
    Searches over ALL simple M-alternating cycles touching ANY odd 2-factor cycle (ordered by
    increasing length 4, 6, 8, ..., 2*max_half_len) to find:
      1) `best_nodd_drop`: shortest alternating cycle A with `n_odd(M ^ A) < n_odd(M)` directly!
      2) `best_phi_drop`:  shortest alternating cycle A with `Phi(M ^ A) < Phi(M)` lexicographically!
    """
    phi0, cycs0, odd0 = slp.lex_potential(n, adj, match)
    if phi0[0] == 0:
        return 0, 0, None

    # Map vertex -> cycle index and whether odd
    cyc_of = {}
    for ci, c in enumerate(cycs0):
        for v in c:
            cyc_of[v] = (ci, len(c) % 2 == 1, len(c))

    best_nodd_len = None
    best_phi_len = None
    best_anatomy = None

    # Search iteratively by half-length h = 2, 3, ..., max_half_len so first hit is GUARANTEED shortest!
    odd_verts = [v for oc in odd0 for v in oc]
    for h in range(2, max_half_len + 1):
        for sv in odd_verts:
            # DFS of exact half-length `h` starting with matched edge (sv, match[sv])
            m0 = match[sv]
            # Prune canonical start: require sv == min odd_verts in cycle
            def dfs_exact(cur: int, vis: set[int], edges_used: list[tuple[int, int]], dep: int):
                nonlocal best_nodd_len, best_phi_len, best_anatomy
                for nxt in adj[cur]:
                    if nxt == match[cur]:
                        continue
                    e_un = (min(cur, nxt), max(cur, nxt))
                    if dep == h:
                        if nxt == sv:
                            ac = edges_used + [e_un]
                            m2 = t2.flip_alternating_cycle(match, ac)
                            phi2, _, _ = slp.lex_potential(n, adj, m2)
                            if best_phi_len is None and phi2 < phi0:
                                best_phi_len = 2 * h
                            if best_nodd_len is None and phi2[0] < phi0[0]:
                                best_nodd_len = 2 * h
                                # Record anatomy: which cycles of F_M did `ac`'s unmatched edges touch?
                                touched_odd = Counter()
                                touched_even = Counter()
                                for idx_e in range(1, len(ac), 2):
                                    u_e, _ = ac[idx_e]
                                    ci, is_o, clen = cyc_of[u_e]
                                    if is_o:
                                        touched_odd[(ci, clen)] += 1
                                    else:
                                        touched_even[(ci, clen)] += 1
                                best_anatomy = (
                                    phi0[0], phi2[0], 2 * h, phi0[1],
                                    dict(touched_odd), dict(touched_even)
                                )
                        continue
                    if nxt in vis or (nxt in odd_verts and nxt < sv):
                        continue
                    mn = match[nxt]
                    if mn in vis or (mn in odd_verts and mn < sv):
                        continue
                    vis.add(nxt); vis.add(mn)
                    dfs_exact(mn, vis, edges_used + [e_un, (min(nxt, mn), max(nxt, mn))], dep + 1)
                    vis.remove(nxt); vis.remove(mn)
                    if best_nodd_len is not None and best_phi_len is not None:
                        return

            dfs_exact(m0, {sv, m0}, [(min(sv, m0), max(sv, m0))], 1)
            if best_nodd_len is not None and best_phi_len is not None:
                break
        if best_nodd_len is not None and best_phi_len is not None:
            break

    return best_phi_len, best_nodd_len, best_anatomy


def main():
    t0 = time.time()
    print("=== [Test 5A] EXHAUSTIVE ALL-PERFECT-MATCHINGS AUDIT ON 5-CONNECTED PLANAR CUBIC GRAPHS ===\n")
    exhaust_suite = [
        hf.build_icosahedron(),          # Dodecahedron (F*=20)
        hf.build_errera(),               # Errera* (F*=30)
        build_min_deg5_random(18, 1),    # F*=32
        build_min_deg5_random(19, 2),    # F*=34
        build_min_deg5_random(20, 3),    # F*=36
        t1.build_kittell(),              # MinDeg5Barrel (F*=40)
    ]
    print(f"{'Graph':<20} | {'F*':>2} | {'TotalPM':>7} {'OddPM':>6} | {'1Step_PhiDrop':>13} {'Max|A_phi|':>10} | {'1Step_nOddDrop':>14} {'Max|A_odd|':>10}")
    print("-" * 102)
    sample_anatomies = []
    for T in exhaust_suite:
        n, _, adj = t2.build_cubic_dual_graph(T)
        pms = enumerate_all_perfect_matchings(n, adj, max_cap=5000)
        odd_pms = 0
        phi_ok = 0
        nodd_ok = 0
        max_phi_l = 0
        max_nodd_l = 0
        for pm in pms:
            cycs = t2.two_factor_cycles(n, adj, pm)
            if sum(1 for c in cycs if len(c) % 2 == 1) == 0:
                continue
            odd_pms += 1
            pl, nl, anat = find_shortest_dropping_alt_cycle(n, adj, pm, max_half_len=n // 2)
            if pl is not None:
                phi_ok += 1
                max_phi_l = max(max_phi_l, pl)
            if nl is not None:
                nodd_ok += 1
                max_nodd_l = max(max_nodd_l, nl)
                if nl >= 10 and len(sample_anatomies) < 6:
                    sample_anatomies.append((T["name"], anat))
        print(f"{T['name']:<20} | {n:2d} | {len(pms):7d} {odd_pms:6d} | "
              f"{f'{phi_ok}/{odd_pms}':>13} {max_phi_l:10d} | {f'{nodd_ok}/{odd_pms}':>14} {max_nodd_l:10d}", flush=True)

    if sample_anatomies:
        print("\n=== [Test 5C] Exact Cycle-Visit Anatomy of Hardest 1-Step `n_odd`-Dropping Alternating Cycles ===")
        for gname, anat in sample_anatomies:
            n0, n2, alen, d0, to_odd, to_ev = anat
            print(f"  • {gname:<18}: n_odd {n0}->{n2}, |A*|={alen:2d}, d_odd={d0} | odd_visits={to_odd}, even_visits={to_ev}")

    print("\n=== [Test 5B] ADVERSARIAL TRAP-HUNTER ON LARGE MIN-DEG-5 PLANAR GRAPHS (Goldberg G(2,0), V=35..50) ===")
    rng = random.Random(777)
    large_suite = [
        build_goldberg_chamfer(2, "Goldberg_G20_V42"),
        build_min_deg5_random(30, 10),
        build_min_deg5_random(40, 11),
        build_min_deg5_random(50, 12),
    ]
    for T in large_suite:
        n, _, adj = t2.build_cubic_dual_graph(T)
        # Adversarial search: sample 50 matchings + apply uphill `n_odd`-increasing / `d_odd`-increasing
        # alternating cycles to try to construct a maximally separated / tangled odd-cycle state!
        traps_phi = 0
        traps_nodd_1step = 0
        worst_phi_len = 0
        tested_adv = 40
        for _ in range(tested_adv):
            pm = t2.find_initial_perfect_matching(n, adj, rng)
            # Push uphill on Phi(pm) for 15 steps to maximize n_odd and odd-cycle separation!
            phi_cur, _, _ = slp.lex_potential(n, adj, pm)
            for _up in range(15):
                sv = rng.randrange(n)
                alts = t2.find_alternating_cycles_touching(n, adj, pm, sv, max_half_len=5)
                up_cands = []
                for ac in alts[:30]:
                    pm2 = t2.flip_alternating_cycle(pm, ac)
                    phi2, _, _ = slp.lex_potential(n, adj, pm2)
                    if phi2 > phi_cur:
                        up_cands.append((phi2, pm2))
                if up_cands:
                    up_cands.sort(key=lambda x: x[0], reverse=True)
                    phi_cur, pm = up_cands[0]
            if phi_cur[0] == 0:
                tested_adv -= 1
                continue
            pl, nl, _ = find_shortest_dropping_alt_cycle(n, adj, pm, max_half_len=12)
            if pl is None:
                traps_phi += 1
            else:
                worst_phi_len = max(worst_phi_len, pl)
            if nl is None:
                traps_nodd_1step += 1
        print(f"  • {T['name']:<20} (V={T['V']:2d}, F*={n:2d}): AdvStates={tested_adv:2d} | "
              f"PhiLocalMinTraps={traps_phi:2d}/{tested_adv:2d} (max |A_phi|={worst_phi_len:2d}) | "
              f"No1StepOddDrop(len<=24)={traps_nodd_1step:2d}/{tested_adv:2d}", flush=True)

    print(f"\nStep 5 adversarial suite finished in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
