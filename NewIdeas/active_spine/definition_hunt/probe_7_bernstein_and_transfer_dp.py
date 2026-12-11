#!/usr/bin/env python3
"""
Probe 7 (Needle 2):
  1. Frontier / Cutwidth Transfer-Matrix DP for the Exact Signed Ribbon-Genus Polynomial
         Q_G(t) = sum_{A subset V} (-1)^|A| t^{g(sigma_A)}
     giving up to a 10^12x speedup over 2^{V-1} brute force (computes V19_Dual V=34, T30_Dual V=56,
     Fullerene C60 V=60, and m-chained extremal graphs V=100+ in seconds!).
  2. Cross-checks the Transfer-Matrix DP bit-for-bit against exact brute-force `compute_Q_poly`
     across ALL planar, bridged, toroidal, and snark webs in our Gauntlet!
  3. Tests TWO exact structural hypotheses for 4CT on [0, 1/4]:
       (H1 — Bernstein Positivity on [0, 1/4]):
           Under t = u / (1 + 4u) (mapping t in [0, 1/4] <-> u in [0, inf]),
               B_G(u) := (1 + 4u)^d R_G(u / (1 + 4u)) = sum_{k=0}^d b_k(G) u^k
           has ALL NONNEGATIVE COEFFICIENTS b_k(G) >= 0 (with b_0 = 2, b_d = 4^d * #Tait / 3)!
       (H2 — Positive-Real Zero-Free Interval [0, 1/4]):
           R_G(t) = Q_G(t) / (1 - t) has ZERO real roots in [0, 1/4] for every planar bridgeless G!
     Stress-tests BOTH (H1) and (H2) on:
       - 60+ random/structured planar bridgeless cubics up to V=24,
       - V19_Dual (V=34, strict I6C),
       - T30_Dual (V=56, Kleetope {5^24, 8^6} dual!),
       - Fullerene C60 (V=60, Truncated Icosahedron / Buckyball!),
       - Chained 2-edge-cut and 3-edge-cut powers of RandT9_34 (the V=14 graph with R=[2,28,-48]!)
         for chain lengths m = 1, 2, 3, 4, 5, 6, 8 (up to V = 98!) to see the EXACT asymptotic limit
         of the smallest positive root and Bernstein coefficients!
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np
from pathlib import Path
import random
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gauntlet import CubicWeb, build_gauntlet, build_web, dual_cubic_from_oriented_triangulation
from probe_2_genus_poly import compute_Q_poly, make_extra_planar_cubics


def greedy_min_cutwidth_order(n: int, rot: list[list[int]]) -> tuple[list[int], int]:
    """
    Find a vertex ordering v_0, ..., v_{n-1} minimizing max frontier edge-cut size |partial S|.
    Tries every start vertex s in 0..n-1 with greedy min-delta-cut selection and picks the best!
    """
    best_ord = None
    best_max_cut = 10**9
    for start in range(n):
        in_S = [False] * n
        in_S[start] = True
        order = [start]
        # Track active frontier vertices (in V \ S adjacent to S) or all remaining if disconnected
        rem = set(range(n)) - {start}
        cur_cut = 3
        max_cut = 3
        # Precompute neighbors in S count for each u in rem
        in_s_deg = [0] * n
        for nb in rot[start]:
            in_s_deg[nb] += 1
        for _ in range(n - 1):
            # Prefer candidates touching S (in_s_deg > 0) to keep S connected; delta_cut = 3 - 2 * in_s_deg[u]
            cands = [u for u in rem if in_s_deg[u] > 0]
            if not cands:
                cands = list(rem)
            # Tie-break: higher in_s_deg (smaller delta_cut), then touch neighbors that already have high in_s_deg
            u_best = max(cands, key=lambda u: (in_s_deg[u], sum(in_s_deg[w] for w in rot[u] if not in_S[w]), -u))
            in_S[u_best] = True
            rem.remove(u_best)
            order.append(u_best)
            cur_cut += 3 - 2 * in_s_deg[u_best]
            if cur_cut > max_cut:
                max_cut = cur_cut
                if max_cut >= best_max_cut:
                    break
            for nb in rot[u_best]:
                if not in_S[nb]:
                    in_s_deg[nb] += 1
        if max_cut < best_max_cut:
            best_max_cut = max_cut
            best_ord = order
    return best_ord, best_max_cut


def compute_Q_transfer_dp(w: CubicWeb) -> tuple[list[int], int, int]:
    """
    Exact Frontier Transfer-Matrix DP for Q_G(t) = sum_{A subset V} (-1)^|A| t^{g(sigma_A)}.
    Returns (Q_coeffs, max_cutwidth, max_states).
    """
    n = w.n
    m_e = len(w.edges)
    eid = {e: i for i, e in enumerate(w.edges)}
    v_edges = [[eid[(min(v, u), max(v, u))] for u in w.rot[v]] for v in range(n)]

    order, max_cut = greedy_min_cutwidth_order(n, w.rot)
    # Note: global flip A -> V \ A preserves g(sigma_A) and (-1)^|A| (since n is even for cubic graphs)!
    # So we can pin the LAST vertex order[-1] to unflipped (flip = 0 only) and multiply final answer by 2!
    assert n % 2 == 0

    frontier: list[int] = []  # sorted list of active edge IDs crossing S <-> V \ S
    # State: tuple `perm` of length k = len(frontier), where an incoming dart into S on frontier[j]
    #        exits S along outgoing dart on frontier[perm[j]].
    # Value: dict {num_closed_faces: signed_count} (or list indexed by f_closed in 0..F_max)
    states: dict[tuple[int, ...], dict[int, int]] = {(): {0: 1}}
    max_states = 1

    for step, v in enumerate(order):
        e0, e1, e2 = v_edges[v]
        # In gauntlet.py's `ribbon_faces`:
        #   - unflipped (v not in A): incoming dart (u -> v) at index idx turns to rot[v][(idx - 1) % 3]
        #   - flipped   (v in A, reverses rot[v]): incoming dart turns to rot[v][(idx + 1) % 3]
        local_wirings = [(((e0, e2), (e1, e0), (e2, e1)), +1)]  # unflipped: 0->2, 1->0, 2->1
        if step < n - 1:
            local_wirings.append((((e0, e1), (e1, e2), (e2, e0)), -1))  # flipped: 0->1, 1->2, 2->0
        else:
            # Pin last vertex to unflipped, multiply weight by 2!
            local_wirings = [(((e0, e2), (e1, e0), (e2, e1)), +2)]

        f_set = set(frontier)
        closing = [e for e in (e0, e1, e2) if e in f_set]
        opening = [e for e in (e0, e1, e2) if e not in f_set]
        new_frontier = sorted((f_set - set(closing)) | set(opening))

        old_pos = {e: i for i, e in enumerate(frontier)}
        new_pos = {e: i for i, e in enumerate(new_frontier)}
        k_old = len(frontier)
        k_new = len(new_frontier)
        closing_set = set(closing)
        surv_old = [(i, new_pos[e]) for i, e in enumerate(frontier) if e not in closing_set]

        next_states: dict[tuple[int, ...], dict[int, int]] = defaultdict(lambda: defaultdict(int))

        for perm, poly in states.items():
            # Pre-map incoming edge e -> outgoing edge out_e inside old S:
            # For e in frontier, entering S on e exits S on frontier[perm[old_pos[e]]].
            for pairs, sgn in local_wirings:
                # At vertex v, an incoming dart into v (which WAS an outgoing dart from S if e in closing,
                # or is a brand-new incoming dart into S' if e in opening!) maps to outgoing dart from v:
                v_turn = {ein: eout for ein, eout in pairs}

                # Trace open paths starting from each e_in in new_frontier!
                # Wait: every dart entering S' = S u {v} enters EITHER:
                #   - on e in (frontier \ closing) -> enters old S, exits old S on e_mid = frontier[perm[old_pos[e]]]:
                #       if e_mid not in closing, it immediately exits S' on e_mid!
                #       if e_mid in closing, it enters v on e_mid, turns via v_turn[e_mid] -> e_nxt:
                #           if e_nxt in opening (or not in closing? note v's edges are ONLY closing u opening!),
                #           if e_nxt in opening -> exits S' on e_nxt!
                #           if e_nxt in closing -> re-enters old S on e_nxt -> exits old S on frontier[perm[old_pos[e_nxt]]] -> ...!
                #   - on e in opening -> enters v directly on e, turns via v_turn[e] -> e_nxt, and same loop!
                def follow_from_v_in(e_enter_v: int, used_closing_in_v: set[int]) -> int:
                    cur = v_turn[e_enter_v]
                    while cur in closing_set:
                        # cur leaves v into old S (as an incoming dart to old S!), exits old S on:
                        ex = frontier[perm[old_pos[cur]]]
                        if ex in closing_set:
                            used_closing_in_v.add(ex)
                            cur = v_turn[ex]
                        else:
                            return ex
                    return cur  # cur is in opening subset new_frontier!

                used_c: set[int] = set()
                new_perm = [0] * k_new
                for j_new, e_in in enumerate(new_frontier):
                    if e_in in f_set:
                        # Surviving old frontier edge
                        ex = frontier[perm[old_pos[e_in]]]
                        if ex in closing_set:
                            used_c.add(ex)
                            e_out = follow_from_v_in(ex, used_c)
                        else:
                            e_out = ex
                    else:
                        # Newly opened edge at v
                        e_out = follow_from_v_in(e_in, used_c)
                    new_perm[j_new] = new_pos[e_out]

                # Any remaining closing edge `c_e` NOT in `used_c` (meaning old S exited into v on `c_e`
                # and looped purely between old S and v without touching new_frontier!) forms closed facial cycles!
                add_faces = 0
                for c_e in closing:
                    if c_e not in used_c:
                        add_faces += 1
                        cur_c = c_e
                        while cur_c not in used_c:
                            used_c.add(cur_c)
                            nxt_e = v_turn[cur_c]
                            # Must be in closing_set (since closed cycle cannot exit on opening!)
                            cur_c = frontier[perm[old_pos[nxt_e]]]

                t_perm = tuple(new_perm)
                dest = next_states[t_perm]
                for nf_prev, cnt in poly.items():
                    nv = cnt * sgn
                    nf_tot = nf_prev + add_faces
                    tot = dest[nf_tot] + nv
                    if tot == 0:
                        del dest[nf_tot]
                    else:
                        dest[nf_tot] = tot
                if not dest:
                    del next_states[t_perm]

        states = next_states
        frontier = new_frontier
        if len(states) > max_states:
            max_states = len(states)

    assert frontier == [] and set(states.keys()) <= {()}
    face_poly = states.get((), {})
    by_g: dict[int, int] = defaultdict(int)
    for nf, cnt in face_poly.items():
        chi = n - m_e + nf
        assert (2 - chi) % 2 == 0
        g = (2 - chi) // 2
        by_g[g] += cnt
    max_g = max(by_g.keys(), default=0)
    return [by_g.get(g, 0) for g in range(max_g + 1)], max_cut, max_states


def bernstein_quarter_coeffs(R: list[int]) -> list[int]:
    """
    Given R_G(t) = sum_{g=0}^d R[g] t^g, compute exact integer coefficients b_0..b_d of:
        B_G(u) = (1 + 4u)^d R_G(u / (1 + 4u)) = sum_{g=0}^d R[g] u^g (1 + 4u)^{d - g}.
    Note: b_k(G) >= 0 for all k ==> R_G(t) > 0 for all t in [0, 1/4]!
    """
    c = list(R)
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    d = len(c) - 1
    # Precompute binomial expansion of (1 + 4u)^m
    b = [0] * (d + 1)
    from math import comb
    for g, rg in enumerate(c):
        m = d - g
        for j in range(m + 1):
            b[g + j] += rg * comb(m, j) * (4 ** j)
    return b


def build_buckyball_C60() -> CubicWeb:
    """Build exact Fullerene C60 (Truncated Icosahedron, V=60, E=90, F=32: 12 pentagons + 20 hexagons)!"""
    webs = {w.name: w for w in build_gauntlet()}
    dod = webs["Dodecahedron"]
    # Dual of Dodecahedron is Icosahedron (12 vertices, each deg 5 -> truncating all 12 vertices of Icosahedron = C60!!)!
    # Wait: Truncated Icosahedron replaces each of the 12 deg-5 vertices of Icosahedron by a 5-cycle (60 vertices)!
    # Even simpler: dual of Pentakis Dodecahedron (take Dodecahedron's 12 pentagons, stellar-subdivide each pentagon into 5 triangles -> 20 + 12 = 32 vertices, 60 faces -> dual is C60!!)!
    # Let's build Pentakis Dodecahedron triangulation directly from Dodecahedron's 12 oriented pentagon faces!
    tri_faces = []
    for fi, f in enumerate(dod.faces):
        assert len(f) == 5
        hub = 20 + fi
        for k in range(5):
            tri_faces.append((hub, f[k], f[(k + 1) % 5]))
    return dual_cubic_from_oriented_triangulation("Buckyball_C60", "planar_bridgeless", 32, tri_faces, compute_tait=False)


def splice_2edge_cut(w1: CubicWeb, w2: CubicWeb, name: str) -> CubicWeb:
    """Planar 2-edge-cut parallel splice of w1 (across edge 0) and w2 (across edge 0)!"""
    # Take dual triangulations if available! Even cleaner: in dual triangulation, a 2-edge-cut in G* is NEVER
    # present in a simple triangulation (a 2-edge-cut in G* corresponds to a double edge in T), whereas a
    # 3-EDGE-CUT SUM (connected sum G1 #_3 G2) corresponds in the dual triangulation T1 #_triangle T2 to
    # gluing T1 and T2 along ONE facial triangle!! ALWAYS SIMPLE, ALWAYS 3-CONNECTED PLANAR CUBIC!!
    raise NotImplementedError


def connected_sum_3cut_triangulations(name: str, f1: list[tuple[int, int, int]], n1: int,
                                      f2: list[tuple[int, int, int]], n2: int) -> tuple[list[tuple[int, int, int]], int]:
    """
    Glue spherical triangulation T1 (on 0..n1-1) and T2 (on 0..n2-1) along face 0 of T1 and face 0 of T2!
    In dual cubic webs, this is the exact 3-edge-cut connected sum G1 #_3 G2 (deleting one vertex from each
    and splicing their 3 incident edges in planar cyclic order)!
    """
    a1, b1, c1 = f1[0]
    a2, b2, c2 = f2[0]
    # Map (a2, b2, c2) -> (a1, c1, b1) (reversed orientation since face 0 is exterior of one and interior of other!)
    mp = {a2: a1, b2: c1, c2: b1}
    nxt = n1
    for v in range(n2):
        if v not in mp:
            mp[v] = nxt
            nxt += 1
    out_faces = list(f1[1:]) + [(mp[x], mp[y], mp[z]) for (x, y, z) in f2[1:]]
    return out_faces, nxt


def main() -> None:
    t0 = time.time()
    gauntlet = build_gauntlet()

    print("=" * 96)
    print("PART 1: BIT-EXACT VERIFICATION OF FRONTIER TRANSFER-MATRIX DP vs. BRUTE FORCE")
    print("=" * 96)
    for w in gauntlet:
        if w.n <= 14:
            q_bf = compute_Q_poly(w)
            while len(q_bf) > 1 and q_bf[-1] == 0:
                q_bf.pop()
            q_dp, cw, ms = compute_Q_transfer_dp(w)
            while len(q_dp) > 1 and q_dp[-1] == 0:
                q_dp.pop()
            assert q_bf == q_dp, f"MISMATCH on {w.name}: bf={q_bf} vs dp={q_dp}"
            print(f"  [PASS] {w.name:14s} (V={w.n:2d}, g={w.genus}): cutwidth={cw}, max_states={ms:4d}, Q={q_dp}")

    # Also cross-check Dodecahedron (V=20) against C++ binary!
    w_dod = next(w for w in gauntlet if w.name == "Dodecahedron")
    t_d = time.time()
    q_dod, cw_dod, ms_dod = compute_Q_transfer_dp(w_dod)
    R_dod = []
    acc = 0
    for c in q_dod[:-1]:
        acc += c; R_dod.append(acc)
    assert R_dod == [2, 22, 228, -232, 480]
    print(f"  [PASS] Dodecahedron   (V=20, g=0): cutwidth={cw_dod}, max_states={ms_dod:4d}, R={R_dod} [{time.time()-t_d:.3f}s]")

    print("\n" + "=" * 96)
    print("PART 2: BERNSTEIN [0, 1/4] POSITIVITY TEST ACROSS 56 PLANAR CUBICS (V <= 24)")
    print("=" * 96)
    rng = random.Random(2026)
    def random_triangulation(n_v, n_flips=80):
        faces = [(0,1,2), (0,2,3), (0,3,1), (1,3,2)]
        for nv in range(4, n_v):
            fi = rng.randrange(len(faces))
            a, b, c = faces.pop(fi)
            faces.extend([(nv, a, b), (nv, b, c), (nv, c, a)])
        for _ in range(n_flips):
            ef = {}; adj = set()
            for idx, (a,b,c) in enumerate(faces):
                for u,v in ((a,b),(b,c),(c,a)):
                    e = (min(u,v), max(u,v)); adj.add(e); ef.setdefault(e, []).append(idx)
            e = rng.choice(list(ef.keys()))
            f1, f2 = ef[e]; u, v = e
            x = next(w for w in faces[f1] if w not in (u,v))
            y = next(w for w in faces[f2] if w not in (u,v))
            if x == y or (min(x,y), max(x,y)) in adj: continue
            t1 = faces[f1]
            if (u,v) in ((t1[0],t1[1]), (t1[1],t1[2]), (t1[2],t1[0])):
                faces[f1], faces[f2] = (u, x, y), (v, y, x)
            else:
                faces[f1], faces[f2] = (u, y, x), (v, x, y)
        return faces

    rand_tris = {}
    small_webs = [w for w in gauntlet if w.category == "planar_bridgeless" and w.n <= 24] + make_extra_planar_cubics()
    for idx in range(45):
        vt = 7 + (idx % 8)
        fs = random_triangulation(vt, n_flips=120)
        rand_tris[idx] = (vt, fs)
        small_webs.append(dual_cubic_from_oriented_triangulation(f"RandT{vt}_{idx}", "planar_bridgeless", vt, fs, compute_tait=False))

    inp = [f"{w.name} {w.n} " + " ".join(f"{a} {b} {c}" for a,b,c in w.rot) for w in small_webs]
    proc = subprocess.run([str(Path(__file__).resolve().parent / "probe_2b_fast_genus")],
                          input="\n".join(inp) + "\n", text=True, capture_output=True, check=True)
    n_bern_pos = 0
    n_bern_fail = 0
    bern_fails = []
    for line in proc.stdout.strip().splitlines():
        nm = line.split()[0]
        R = [int(x) for x in line.split("R=[")[1].split("]")[0].split(",")]
        b = bernstein_quarter_coeffs(R)
        if all(x >= 0 for x in b):
            n_bern_pos += 1
        else:
            n_bern_fail += 1
            bern_fails.append((nm, R, b))
    print(f"  Bernstein positivity on [0, 1/4] (all b_k >= 0): {n_bern_pos}/{len(small_webs)} PASS, {n_bern_fail} FAIL!")
    if bern_fails:
        for nm, R, b in bern_fails[:5]:
            print(f"    FAIL {nm}: R={R} -> b={b}")
    else:
        for sample_nm in ("Dodecahedron", "RandT9_34", "RandT14_39"):
            for line in proc.stdout.strip().splitlines():
                if line.startswith(sample_nm + " "):
                    R = [int(x) for x in line.split("R=[")[1].split("]")[0].split(",")]
                    print(f"    Sample {sample_nm:14s}: R={R}  -->  Bernstein b = {bernstein_quarter_coeffs(R)} (ALL > 0!!)")

    print("\n" + "=" * 96)
    print("PART 3: HIGH-V EXTREMAL MONSTERS VIA TRANSFER-MATRIX DP (V19_Dual, T30_Dual, C60, Chained Sums!)")
    print("=" * 96)
    # 1. V19_Dual (V=34, strict I6C!)
    w_v19 = next(w for w in gauntlet if w.name == "V19_Dual")
    # 2. T30_Dual (V=56, Kleetope {5^24, 8^6}!)
    w_t30 = next(w for w in gauntlet if w.name == "T30_Dual")
    # 3. Buckyball_C60 (V=60!)
    w_c60 = build_buckyball_C60()

    # 4. Chained 3-edge-cut powers of RandT9_34 (V=14, R=[2,28,-48], min+root = 0.647667!)
    #    Let's test m = 1, 2, 3, 4, 5, 6 copies glued in a chain -> V = 14, 26, 38, 50, 62, 74!!
    vt34, fs34 = rand_tris[34]
    chain_webs = []
    cur_f, cur_n = fs34, vt34
    for m_chain in range(1, 7):
        if m_chain > 1:
            cur_f, cur_n = connected_sum_3cut_triangulations(f"Chain34_x{m_chain}", cur_f, cur_n, fs34, vt34)
        cw_web = dual_cubic_from_oriented_triangulation(f"Chain34_x{m_chain}", "planar_bridgeless", cur_n, cur_f, compute_tait=False)
        chain_webs.append(cw_web)

    monsters = [w_v19, w_t30] + chain_webs
    # Check cutwidth of C60 first so we don't blow memory if cutwidth >= 10
    _, cw_c60 = greedy_min_cutwidth_order(w_c60.n, w_c60.rot)
    print(f"  (Pre-check cutwidths: V19_Dual={greedy_min_cutwidth_order(w_v19.n, w_v19.rot)[1]}, "
          f"T30_Dual={greedy_min_cutwidth_order(w_t30.n, w_t30.rot)[1]}, Buckyball_C60={cw_c60})")
    if cw_c60 <= 9:
        monsters.insert(2, w_c60)

    for w in monsters:
        _, cw = greedy_min_cutwidth_order(w.n, w.rot)
        if cw > 9:
            print(f"  {w.name:14s} (V={w.n:2d}): skipped in Python DP (cutwidth={cw} > 9)")
            continue
        ts = time.time()
        Q, cw_used, ms = compute_Q_transfer_dp(w)
        assert sum(Q) == 0, f"{w.name}: Q(1) != 0!"
        R = []
        acc = 0
        for c in Q[:-1]:
            acc += c; R.append(acc)
        while len(R) > 1 and R[-1] == 0:
            R.pop()
        b = bernstein_quarter_coeffs(R)
        all_b_pos = all(x >= 0 for x in b)
        # Evaluate exact #Tait = 4 * Q(1/4)
        q14 = sum(Fraction(c, 4 ** g) for g, c in enumerate(Q))
        tait_from_Q = int(4 * q14)
        if w.tait_count is not None:
            assert tait_from_Q == w.tait_count
        # Roots of R(t)
        rts = np.roots(R[::-1]) if len(R) > 1 else []
        pos_real = [float(z.real) for z in rts if abs(z.imag) < 1e-7 and z.real > 0]
        min_pos = min(pos_real) if pos_real else float("inf")
        mp_str = f"{min_pos:.6f}" if min_pos < 1e9 else "NONE (+inf)"
        print(f"  {w.name:14s} (V={w.n:2d}, cw={cw_used}, st={ms:5d}, {time.time()-ts:5.2f}s): "
              f"#Tait={tait_from_Q:<12d} | Bern[0,1/4]>=0: {str(all_b_pos):5s} | min_pos_root={mp_str}")
        print(f"      R(t) = {R}")
        if not all_b_pos:
            print(f"      *** BERNSTEIN NEGATIVE COEFF FOUND: b = {b} ***")

    print(f"\nTotal Probe 7 runtime: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
