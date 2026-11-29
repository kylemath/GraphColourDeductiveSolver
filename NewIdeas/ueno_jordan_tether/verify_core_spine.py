#!/usr/bin/env python3
"""
Fast, zero-legacy-dependency regression verifier for the active Moonshot 1 Lemma 3 core spine
(`CORE_SPINE_AND_BARRIERS.md` + `THEOREM_22_JORDAN_TETHER.md` + `ueno_core.py`).

Independently verifies:
  1. All 7 deterministic benchmark topologies (Errera, HB_L5, certified I6C V71_I6C, T67, T77,
     CLEAN_I6C Ring_d7_5r, and genus-1 5-chromatic Fisk_Torus with 0/236 Ueno separations,
     32/236 spin-quotient non-trees, and 236/236 Jordan P_2 non-separations).
  2. Theorem 11 exact trajectory complex X_5 & X_10 Z/Z_2 homology obstruction (<w_2, beta_10>=10).
  3. Core active Theorems 5, 6, 10a-b, 15A-B, 16A-D, 17A-C, 18A-B, 19A-C (all 4 descent subcases),
     20A-C (incl. arbitrary non-bipartite Boolean spin fields), and Corollaries 10d & 13B across
     full C_1(Errera) and closed TRUE Ueno 20-cycles on Errera, HB_L5, and V71_I6C.
  4. Bridge Lemmas L1-3, FSE-2, P-EO, FSE-1, Eye != empty, and zero-depth L3(a)/L3(b) exact SAT UNSAT
     calibration under ZERO-TRUNCATION C1-POCKET (zero Dvar, zero MD cap!) on Errera & HB_L5.
  5. Theorem 22A-E (Unified Spin-Component Tree, One-Step Cross-Tether Surgery & Directed Flip-Balance,
     2-Step Frozen-Star Conjugation, Diagonal-Edge Propagation & Collar P_3-Tether Reciprocity, Exact
     12->13 Lock-Wall Transport & Pentagram Wall-Crossing `0110110` Law, and Exact Zero-Depth T67
     C1-STRONG vs C1-POCKET Contrast incl. L1-3 & FSE-2) across all 6 planar benchmarks.
  6. Watershed V71_I6C Deep-Chain Audit (`V71_DEEP25_RAW0`, `max_dist_in_Et = 25 > 18`): deterministic
     0.02s verification that deep connected `E_t` chains refute legacy `L1`, `L4`, `P-EO`, `FSE-1`, and
     `L3(b)` on I6C planar `V71_I6C`, while satisfying all of Theorems 5-20C, Theorems 22A-D, and all
     surviving closing targets (`L1-3`, `FSE-2`, `L2`, `L3(a)`, `F23`, `K4`, `K_frozen = [1]`, `Eye = [1]`).
"""
from __future__ import annotations
import time
from collections import deque
from pysat.solvers import Solver

import ueno_core as uc


def verify_benchmarks_and_fisk():
    print("=== [1] BENCHMARK ZOO TOPOLOGY & GENUS-1 FISK TORUS NON-SEPARATION ===")
    err = uc.build_errera()
    hb5 = uc.build_hb_l5()
    T71 = uc.build_v71_i6c()
    T67 = uc.build_t67()
    T77 = uc.build_t77()
    T5r = uc.build_ring_d7_5r()
    Tf, v0_f = uc.build_fisk_torus()

    assert err["V"] == 17 and err["F"] == 30 and uc.is_kappa5(err)
    assert hb5["V"] == 27 and hb5["F"] == 50
    assert T71["V"] == 71 and T71["F"] == 138 and uc.is_kappa5(T71) and len(uc.find_nontrivial_5cuts(T71)) == 0
    assert T67["V"] == 67 and T77["V"] == 77
    assert T5r["V"] == 87 and T5r["F"] == 170 and uc.is_kappa5(T5r) and len(uc.find_nontrivial_5cuts(T5r)) == 0
    assert Tf["V"] == 33 and Tf["F"] == 66 and Tf["V"] - Tf["E"] + Tf["F"] == 0  # genus 1 torus!

    # Fisk torus exact census: chi(Tf) == 5, 0/236 Ueno sep, 32/236 spin-quotient non-tree, 236/236 P_2 non-sep!
    cyc_f = uc.get_vertex_cycle(Tf, v0_f)
    Vf = Tf["V"]
    adj_f = Tf["adj"]
    with Solver(name="cadical195") as s:
        def vf(v, c): return v * 4 + c + 1
        for v in range(Vf):
            s.add_clause([vf(v, c) for c in range(4)])
            for a in range(4):
                for b in range(a + 1, 4):
                    s.add_clause([-vf(v, a), -vf(v, b)])
        for u, w in Tf["edges"]:
            for c in range(4):
                s.add_clause([-vf(u, c), -vf(w, c)])
        assert not s.solve()

    rot_counts = []
    ueno_ok = 0
    jordan_viol = 0
    non_tree_22a = 0
    p2_breach_22d = 0
    for r in range(5):
        u5 = uc.cr_for_rot(cyc_f, r)
        cnt = 0
        with Solver(name="cadical195") as s:
            def vf(v, c): return v * 4 + c + 1
            for v in range(Vf):
                if v == v0_f:
                    continue
                s.add_clause([vf(v, c) for c in range(4)])
                for a in range(4):
                    for b in range(a + 1, 4):
                        s.add_clause([-vf(v, a), -vf(v, b)])
            for u, w in Tf["edges"]:
                if u != v0_f and w != v0_f:
                    for c in range(4):
                        s.add_clause([-vf(u, c), -vf(w, c)])
            for u, c in zip(u5, (0, 1, 0, 2, 3)):
                s.add_clause([vf(u, c)])
            while s.solve():
                m = set(s.get_model())
                col = [-1 if v == v0_f else next(c for c in range(4) if vf(v, c) in m) for v in range(Vf)]
                cnt += 1
                E0 = uc.kempe_comp(adj_f, v0_f, col, u5[2], (0, 3))
                if u5[0] not in E0 and u5[4] not in E0:
                    ueno_ok += 1
                elif u5[3] in uc.kempe_comp(adj_f, v0_f, col, u5[1], (1, 2)):
                    jordan_viol += 1
                if not uc.spin_tree_22a(Tf, v0_f, u5, col)["is_tree"]:
                    non_tree_22a += 1
                W12 = uc.kempe_comp(adj_f, v0_f, col, [u5[1], u5[3]], (1, 2))
                P2 = {u5[2]}
                q = deque([u5[2]])
                while q:
                    x = q.popleft()
                    for y in adj_f[x]:
                        if y != v0_f and y not in W12 and y not in P2:
                            P2.add(y)
                            q.append(y)
                if u5[0] in P2 or u5[4] in P2:
                    p2_breach_22d += 1
                s.add_clause([-vf(v, col[v]) for v in range(Vf) if v != v0_f and v not in u5])
        rot_counts.append(cnt)
    assert sum(rot_counts) == 236 and sorted(rot_counts) == [0, 0, 0, 0, 236]
    assert ueno_ok == 0 and jordan_viol == 236 and non_tree_22a == 32 and p2_breach_22d == 236
    print(
        f"  All 7 benchmarks certified (V71_I6C & Ring_d7_5r I6C; Fisk_Torus g=1 chi=5: "
        f"Ueno-sep=0/236, Jordan-viol=236/236, non-tree=32/236, P2-breach=236/236) [PASS]"
    )
    return err, hb5, T71, T67, T77, T5r


def verify_theorem_11_homology():
    print("=== [2] THEOREM 11: X_5 & X_10 HOMOLOGY OBSTRUCTION (Z & Z_2 COCYCLES) ===")
    def build_X(L: int):
        m = L // 5
        bcols, swaps = uc.ueno_schedule(L)
        seq = [0, 3, 1, 2]
        spow = lambda c: seq[(seq.index(c) + m) % 4]
        verts = []
        def dfs(t, path):
            if t == L:
                if path[-1] == spow(path[0]):
                    verts.append(tuple(path[:-1]))
                return
            c = path[-1]
            ac, bc = swaps[t][5], swaps[t][6]
            dfs(t + 1, path + [c])
            if c == ac:
                dfs(t + 1, path + [bc])
            elif c == bc:
                dfs(t + 1, path + [ac])
        for c0 in range(4):
            dfs(0, [c0])
        flips = [[(g[t + 1] if t + 1 < L else spow(g[0])) != g[t] for t in range(L)] for g in verts]
        n = len(verts)
        adj = [set() for _ in range(n)]
        edges = []
        for i in range(n):
            for j in range(i + 1, n):
                ok = True
                for t in range(L):
                    ci, cj = verts[i][t], verts[j][t]
                    if ci == cj:
                        ok = False
                        break
                    ac, bc = swaps[t][5], swaps[t][6]
                    if {ci, cj} == {ac, bc} and flips[i][t] != flips[j][t]:
                        ok = False
                        break
                if ok:
                    adj[i].add(j)
                    adj[j].add(i)
                    edges.append((i, j))
        tris = [(i, j, k) for i, j in edges for k in adj[i] & adj[j] if k > j]
        bverts = [verts.index(tuple(bcols[t][k] for t in range(L))) for k in range(5)]
        return verts, edges, tris, adj, bverts

    v5, e5, t5, _, _ = build_X(5)
    assert (len(v5), len(e5), len(t5)) == (6, 5, 0)
    v10, e10, t10, _, b10 = build_X(10)
    assert (len(v10), len(e10), len(t10)) == (46, 195, 200)
    e_idx = {e: i for i, e in enumerate(e10)}
    basis = {}
    for a, b, c in t10:
        vec = (1 << e_idx[(a, b)]) | (1 << e_idx[(b, c)]) | (1 << e_idx[(a, c)])
        while vec:
            msb = vec.bit_length() - 1
            if msb in basis:
                vec ^= basis[msb]
            else:
                basis[msb] = vec
                break
    bmask = 0
    for k in range(5):
        a, b = b10[k], b10[(k + 1) % 5]
        bmask ^= 1 << e_idx[(a, b) if a < b else (b, a)]
    rem = bmask
    while rem:
        msb = rem.bit_length() - 1
        if msb in basis:
            rem ^= basis[msb]
        else:
            break
    assert rem != 0
    print("  X_5 (6v,5e,0f) & X_10 (46v,195e,200f): [beta_5]!=0, [beta_10]!=0 in H_1(X_L; Z_2) [PASS]")


def verify_core_theorems_and_corollaries(err: dict, hb5: dict, T71: dict) -> dict[str, tuple[dict, list[int], list[list[int]]]]:
    print("=== [3] ACTIVE CORE THEOREMS 5, 6, 10, 15–20 & COROLLARIES 10D, 13B ===")
    cyc_e = uc.get_vertex_cycle(err, 0)
    Ve, adje = err["V"], err["adj"]
    col_cur = [-1] * Ve
    for u, c in zip(cyc_e, (0, 1, 0, 2, 3)):
        col_cur[u] = c
    rem_vs = [v for v in range(1, Ve) if v not in cyc_e]
    all_ext = []
    def bt(idx):
        if idx == len(rem_vs):
            all_ext.append(list(col_cur))
            return
        v = rem_vs[idx]
        used = {col_cur[w] for w in adje[v] if col_cur[w] != -1}
        for c in range(4):
            if c not in used:
                col_cur[v] = c
                bt(idx + 1)
        col_cur[v] = -1
    bt(0)
    assert len(all_ext) == 12
    u5e = tuple(cyc_e)
    for col in all_ext:
        hp = uc.hemisphere_and_pockets(err, 0, u5e, col)
        assert not any(y in hp["R"] for x in hp["AL"] for y in adje[x])
        assert not any(y in hp["W0"] for x in hp["BR"] for y in adje[x])
        if hp["AL"]:
            assert hp["BL"]
        if hp["BR"]:
            assert hp["AR"]
        s_vec = [-1 if v == 0 else (1 if col[v] in (2, 3) else 0) for v in range(Ve)]
        fib = [c2 for c2 in all_ext if all(v == 0 or (1 if c2[v] in (2, 3) else 0) == s_vec[v] for v in range(Ve))]
        assert len(fib) == (1 << len(hp["comps"]))
        ok_a, _ = uc.steiner_anchored_spin_cert(err, 0, cyc_e, col)
        assert ok_a == all(uc.is_in_X1(err, 0, u5e, c2) for c2 in fib)
        c0_k01 = {0}
        q = deque([0])
        while q:
            x = q.popleft()
            for y in adje[x]:
                if y not in hp["K01"] and y not in c0_k01:
                    c0_k01.add(y)
                    q.append(y)
        assert c0_k01 == ({0} | hp["R"])
        if not hp["AR"]:
            assert len(hp["W0"]) >= (Ve + 8 + 2) // 3
        if not hp["BL"]:
            assert len(hp["W0"]) <= (2 * Ve - 4) // 3
        ws = [next(x for x in adje[u5e[i]] if x in adje[u5e[(i + 1) % 5]] and x != 0) for i in range(5)]
        assert ws[3] in (hp["K01"] | hp["AR"]) and ws[0] in (hp["K23"] | hp["BL"]) and ws[1] in (hp["K23"] | hp["BL"])
        if len(hp["W0"]) == 4:
            assert ws[3] in hp["AR"] and (len(adje[u5e[0]]) + len(adje[u5e[1]]) + len(adje[u5e[2]])) % 2 == 1
        SK01 = hp["K01"] | {y for x in hp["K01"] for y in adje[x] if y != 0}
        SK23 = hp["K23"] | {y for x in hp["K23"] for y in adje[x] if y != 0}
        for wall in (SK01, SK23):
            sp = [s_vec[v] if (v == 0 or v in u5e or v in wall) else ((v * 11 + len(hp["W0"])) & 1) for v in range(Ve)]
            k23_s = {u5e[3]}
            q = deque([u5e[3]])
            while q:
                x = q.popleft()
                for y in adje[x]:
                    if y != 0 and y not in k23_s and sp[y] == 1:
                        k23_s.add(y)
                        q.append(y)
            w0_s = {0}
            q = deque([0])
            while q:
                x = q.popleft()
                for y in adje[x]:
                    if y not in k23_s and y not in w0_s:
                        w0_s.add(y)
                        q.append(y)
            assert w0_s == hp["W0"]

    cached_orbits: dict[str, tuple[dict, list[int], list[list[int]]]] = {}
    seen_19cb = set()
    for nm, Tx in (("Errera", err), ("HB_L5", hb5), ("V71_I6C", T71)):
        cyc_raw = uc.get_vertex_cycle(Tx, 0)
        orb, cyc = None, None
        for r_try in range(5):
            cand_cyc = list(uc.cr_for_rot(cyc_raw, r_try))
            orb = uc.find_one_closed_true_ueno_20(Tx, 0, cand_cyc, MD=18)
            if orb is not None:
                cyc = cand_cyc
                break
        assert orb is not None and cyc is not None, f"No closed 20-cycle on {nm}!"
        cached_orbits[nm] = (Tx, cyc, orb)
        Vo, adjo = Tx["V"], Tx["adj"]
        for t in range(20):
            nxt = uc.ueno_step_plus_raw(Tx, 0, cyc, orb[t])
            assert nxt == orb[(t + 1) % 20]
        cans, Ets = [], []
        for t in range(20):
            _, rt, cant, _ = uc.classify_boundary_sector(Tx, 0, cyc, orb[t])
            u5t = uc.cr_for_rot(cyc, rt)
            cans.append(cant)
            Et = uc.kempe_comp(adjo, 0, cant, u5t[2], (0, 3))
            assert len(Et) >= 2
            Ets.append(Et)
        kv = [0] * Vo
        for v in range(1, Vo):
            qs = [cans[t][v] & 1 for t in range(20)]
            for t in range(20):
                st, qt = (1 if cans[t][v] in (2, 3) else 0), qs[t]
                snt, qnt, qn2 = (1 if cans[(t + 1) % 20][v] in (2, 3) else 0), qs[(t + 1) % 20], qs[(t + 2) % 20]
                in_e = 1 if v in Ets[t] else 0
                assert snt == (st ^ 1 ^ in_e) and qnt == (qt ^ st) and in_e == (1 ^ qt ^ qn2)
                assert (qt, qnt, qn2) not in ((0, 1, 0), (1, 1, 1))
            kv[v] = sum(1 for t in range(20) if qs[t] == 1 and qs[(t + 1) % 20] == 1)
            assert 1 <= kv[v] <= 6
            for c in (1, 2, 3):
                assert sum(1 for t in range(20) if cans[t][v] == c) == kv[v]
            assert sum(1 for t in range(20) if cans[t][v] == 0) == 20 - 3 * kv[v]
            dth = sum(((uc.POS_C4[orb[(t + 1) % 20][v]] - uc.POS_C4[orb[t][v]] + 1) % 4) - 1 for t in range(20))
            assert dth == 20 - 4 * kv[v]
        for fa, fb, fc in Tx["faces"]:
            if 0 in (fa, fb, fc):
                continue
            Kf = kv[fa] + kv[fb] + kv[fc]
            assert 14 <= Kf <= 20
            for c in (1, 2, 3):
                assert sum(1 for t in range(20) if c not in (cans[t][fa], cans[t][fb], cans[t][fc])) == 20 - Kf
            assert sum(1 for t in range(20) if 0 not in (cans[t][fa], cans[t][fb], cans[t][fc])) == 3 * Kf - 40
        kf = {v for v in range(1, Vo) if v not in cyc and len({orb[t][v] for t in range(20)}) == 1}
        assert len(kf) >= 1 and not (kf & {y for u in cyc for y in adjo[u]})
        for z in kf:
            for b in adjo[z]:
                assert kv[b] == 5
        for t in range(20):
            _, rt, cant, _ = uc.classify_boundary_sector(Tx, 0, cyc, orb[t])
            u5t = uc.cr_for_rot(cyc, rt)
            hp = uc.hemisphere_and_pockets(Tx, 0, u5t, cant)
            t5 = (t + 5) % 20
            for v in range(1, Vo):
                st, qt = (1 if cant[v] in (2, 3) else 0), cant[v] & 1
                st5, qt5 = (1 if cans[t5][v] in (2, 3) else 0), cans[t5][v] & 1
                xor5 = sum(1 for j in range(5) if v in Ets[(t + j) % 20]) & 1
                assert st5 == (1 ^ st ^ xor5)
                assert qt5 == (qt ^ st ^ (1 if v in Ets[(t + 1) % 20] else 0) ^ (1 if v in Ets[(t + 3) % 20] else 0))
            ws_t = [next(x for x in adjo[u5t[i]] if x in adjo[u5t[(i + 1) % 5]] and x != 0) for i in range(5)]
            for i in range(5):
                assert (sum(1 for j in range(5) if ws_t[i] in Ets[(t + j) % 20]) & 1) == (1 if i in (0, 1, 3) else 0)
            for xf in hp["F01"] - {u5t[0], u5t[1], u5t[2]}:
                cands = [(1, 2, hp["K23"]), (1, 3, hp["K23"])] if cant[xf] == 1 else [(0, 3, hp["K23"] | {u5t[2]}), (0, 2, hp["K23"] | {u5t[0]})]
                for ca, cb, fb in cands:
                    H = uc.kempe_comp(adjo, 0, cant, xf, (ca, cb))
                    if not (H & fb):
                        psi = [-1 if v == 0 else ((cb if cant[v] == ca else ca) if v in H else cant[v]) for v in range(Vo)]
                        assert len(uc.hemisphere_and_pockets(Tx, 0, u5t, psi)["W0"]) <= len(hp["W0"]) - 1
                        seen_19cb.add((ca, cb))
            ok_a, _ = uc.steiner_anchored_spin_cert(Tx, 0, cyc, orb[t])
            if ok_a:
                # Holds on shallow MD=18 sample orbits; Section [6] verifies the dist=25 V71_I6C counterexample!
                assert all(cant[z] in (0, 1) for z in kf) and len(hp["L"]) > len(hp["R"])
        print(f"  {nm:8s}: closed TRUE Ueno 20-cycle certified (|K_frozen|={len(kf)}, Thms 5-20C PASS)")
    assert len(seen_19cb) == 4

    # Corollary 10d (Birkhoff diamond pure-R_+ <= 12 steps across all 5 rotations)
    bcols, swaps = uc.ueno_schedule(20)
    def hsign(a, b, w):
        m = 6 - a - b - w
        p = [a, b, w, m]
        return 1 if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0 else -1
    w_traj = {}
    for i in range(5):
        for sg in (+1, -1):
            c0 = next(c for c in range(4) if c not in (bcols[0][i], bcols[0][(i + 1) % 5]) and hsign(bcols[0][i], bcols[0][(i + 1) % 5], c) == sg)
            seq, fl = [c0], []
            for t in range(20):
                i2, ac, bc = swaps[t][2], swaps[t][5], swaps[t][6]
                c = seq[-1]
                if c not in (ac, bc):
                    fl.append(False); seq.append(c)
                else:
                    do_fl = [u == i2 for u in (i, (i + 1) % 5) if bcols[t][u] in (ac, bc) and bcols[t][u] != c][0]
                    fl.append(do_fl); seq.append((bc if c == ac else ac) if do_fl else c)
            w_traj[(i, sg)] = (seq[:-1], fl)
    max_by_a = {}
    for a in range(5):
        pL, pR = (1 if a == 1 else -1), (1 if (a + 1) % 5 == 1 else -1)
        best = 0
        for sm in (+1, -1):
            wL, wM, wR = w_traj[((a - 1) % 5, pL * sm)], w_traj[(a, sm)], w_traj[((a + 1) % 5, pR * sm)]
            def mlen(t, c):
                if t == 20 or c in (wL[0][t], wM[0][t], wR[0][t]):
                    return t
                ac, bc = swaps[t][5], swaps[t][6]
                afl = {False, True} if c in (ac, bc) else {False}
                oc = (bc if c == ac else ac) if c in (ac, bc) else -1
                for nc, nf in ((wL[0][t], wL[1][t]), (wM[0][t], wM[1][t]), (wR[0][t], wR[1][t])):
                    if nc == oc:
                        afl &= {nf}
                return t if not afl else max(mlen(t + 1, oc if f else c) for f in afl)
            best = max(best, max(mlen(0, c0) for c0 in range(4)))
        max_by_a[a] = best
    assert max_by_a == {0: 12, 1: 10, 2: 8, 3: 11, 4: 9}
    print(f"  Corollary 10d (Birkhoff diamond pure-R_+ bounds {max_by_a}) & all 4 19C(b) subcases [PASS]")
    return cached_orbits


def verify_bridge_lemmas_sat_calibration(err: dict, hb5: dict):
    print("=== [4] ZERO-TRUNCATION C1-POCKET BRIDGE LEMMAS P-EO, FSE, EYE!=EMPTY, & L3(a)/L3(b) ===")
    bcols20, swaps20 = uc.ueno_schedule(20)
    for nm, Tx in (("Errera", err), ("HB_L5", hb5)):
        cyc = uc.get_vertex_cycle(Tx, 0)
        cyc_s = set(cyc)
        V = Tx["V"]
        VD = V - 1
        # Use Theorem 22E zero-Dvar, zero-MD-cap C1-POCKET solver (stronger than TRUE_Ueno for UNSAT!)
        s, Cvar, Fvar, Svar, Pocket, top_id, add_cuts = uc.make_closed_c1_pocket_20_solver(Tx, 0, cyc)
        Pvar = [top_id + 1 + t for t in range(20)]
        A_peo = top_id + 21
        A_l3a = top_id + 22
        A_l3b = top_id + 23
        NoFrozen = top_id + 24
        A_no_eye = top_id + 25
        s.add_clause([-A_peo] + [Pvar[2 * k] for k in range(10)])
        s.add_clause([-A_peo] + [Pvar[2 * k + 1] for k in range(10)])
        s.add_clause([-A_l3b, Pvar[0]])
        for v in range(1, V):
            if v not in cyc_s:
                s.add_clause([-NoFrozen] + [Fvar(t, v) for t in range(20)])

        def solve_unsat(extra_assumps, check_l3a=False, check_l3b=False, check_eye=False):
            assumps = list(Pocket) + list(extra_assumps)
            for _ in range(400):
                if not s.solve(assumptions=assumps):
                    return True
                m = set(s.get_model())
                cols = [[(-1 if v == 0 else next(c for c in range(4) if Cvar(t, v, c) in m)) for v in range(V)] for t in range(20)]
                flips = [[(False if v == 0 else (Fvar(t, v) in m)) for v in range(V)] for t in range(20)]
                cuts = add_cuts(cols, flips, m)
                if cuts == 0:
                    for tp in range(20):
                        if Pvar[tp] in m:
                            ok_f, S_cert = uc.steiner_anchored_spin_cert(Tx, 0, cyc, cols[tp])
                            if not ok_f:
                                # Note: Svar(tp, v) encodes raw_tp(v) in {2,3}, so matching cols[tp][v] in (2,3) pins raw spin (hence canonical spin)!
                                s.add_clause([-Pvar[tp]] + [(-Svar(tp, v) if cols[tp][v] in (2, 3) else Svar(tp, v)) for v in S_cert if v not in cyc_s])
                                cuts += 1
                    if cuts == 0 and check_l3a:
                        for tp in range(20):
                            L_sz, _, Sw = uc.spin_wall_20c(Tx, 0, cyc, cols[tp])
                            if 2 * L_sz < VD:
                                s.add_clause([-A_l3a] + [(-Svar(tp, v) if cols[tp][v] in (2, 3) else Svar(tp, v)) for v in Sw if v not in cyc_s])
                                cuts += 1
                    if cuts == 0 and check_l3b:
                        L_sz, R_sz, Sw = uc.spin_wall_20c(Tx, 0, cyc, cols[0])
                        if L_sz > R_sz:
                            s.add_clause([-A_l3b] + [(-Svar(0, v) if cols[0][v] in (2, 3) else Svar(0, v)) for v in Sw if v not in cyc_s])
                            cuts += 1
                    if cuts == 0 and check_eye:
                        P2s, lits = [], [-A_no_eye]
                        for tp in range(20):
                            _, P2, Wc = uc.pocket_lock_wall_22d(Tx, 0, cyc, cols[tp], swaps20[tp], bcols20[tp])
                            P2s.append(P2)
                            a_t, b_t = swaps20[tp][5], swaps20[tp][6]
                            for w in Wc:
                                if w not in cyc_s:
                                    lits.append(Cvar(tp, w, a_t))
                                    lits.append(Cvar(tp, w, b_t))
                        if any(all(v not in P2s[tp] for tp in range(20)) for v in range(1, V) if v not in cyc_s):
                            s.add_clause(sorted(set(lits)))
                            cuts += 1
                if cuts == 0:
                    return False
            return False

        assert solve_unsat([NoFrozen])
        assert solve_unsat([A_no_eye], check_eye=True)
        assert solve_unsat([Pvar[0], Pvar[1], Pvar[2]])  # L1-3
        assert solve_unsat([A_peo])
        assert solve_unsat([A_l3a], check_l3a=True)
        assert solve_unsat([A_l3b], check_l3b=True)
        s.delete()
        print(f"  {nm:8s}: Zero-Depth C1-POCKET K_frozen!=0, Eye!=0, L1-3, P-EO, L3(a), & L3(b) EXACT UNSAT [PASS]")


def verify_theorem_22_jordan_tether(
    cached_orbits: dict[str, tuple[dict, list[int], list[list[int]]]], T67: dict, T77: dict, T5r: dict
):
    print("=== [5] THEOREM 22A–E: SPIN-TREE, P3-COLLAR TETHER, PENTAGRAM CROSSING, & T67 CONTRAST ===")
    bcols20, swaps20 = uc.ueno_schedule(20)
    extra_benches = [("T67", T67), ("T77", T77), ("Ring_d7_5r", T5r)]
    all_orbits = dict(cached_orbits)
    for nm, Tx in extra_benches:
        cyc_raw = uc.get_vertex_cycle(Tx, 0)
        for r_try in range(5):
            cand = list(uc.cr_for_rot(cyc_raw, r_try))
            orb = uc.find_one_closed_true_ueno_20(Tx, 0, cand, MD=22)
            if orb is not None:
                all_orbits[nm] = (Tx, cand, orb)
                break
        assert nm in all_orbits

    def apply_sig_inv_pow(c: int, k: int) -> int:
        for _ in range(k % 4):
            c = {0: 2, 2: 1, 1: 3, 3: 0}[c]
        return c

    untouched_persisted = 0
    for nm in ("Errera", "HB_L5", "V71_I6C", "T67", "T77", "Ring_d7_5r"):
        Tx, cyc, orb = all_orbits[nm]
        V, adj = Tx["V"], Tx["adj"]
        cans, u5s, Ets, Ems, st22s, P2s, W12s, W13s, S12s, S13s = [], [], [], [], [], [], [], [], [], []
        for t in range(20):
            _, rt, can, _ = uc.classify_boundary_sector(Tx, 0, cyc, orb[t])
            u5 = uc.cr_for_rot(cyc, rt)
            cans.append(can)
            u5s.append(u5)
            Ets.append(uc.kempe_comp(adj, 0, can, u5[2], (0, 3)))
            Ems.append(uc.kempe_comp(adj, 0, can, u5[0], (0, 2)))
            st = uc.spin_tree_22a(Tx, 0, u5, can)
            assert st["is_tree"]  # Theorem 22A(1)
            st22s.append(st)
            W12, P2, Wc = uc.pocket_lock_wall_22d(Tx, 0, cyc, orb[t], swaps20[t], bcols20[t])
            iw = uc.innermost_lock_wall_22d(Tx, 0, u5, can, dual=False)
            iwd = uc.innermost_lock_wall_22d(Tx, 0, u5, can, dual=True)
            assert iw["Pi"] == P2 and iw["S"] == Wc and {u5[1], u5[3]} <= iw["S"]  # Theorem 22D(0) innermost wall!
            assert u5[0] not in P2 and u5[4] not in P2 and Ets[-1] <= P2
            W12s.append(W12)
            P2s.append(P2)
            W13s.append(uc.kempe_comp(adj, 0, can, u5[1], (1, 3)))
            S12s.append(iw["S"])
            S13s.append(iwd["S"])

        # Theorem 22B(1) & 22B(3): pi_t == sigma^{-t}, E_{t-1} == E_t^-, e_0 - e_3 == 20 - 4*k(v), & w_i k==6!
        for t in range(20):
            assert Ets[(t - 1) % 20] == Ems[t]
            for v in range(1, V):
                assert cans[t][v] == apply_sig_inv_pow(orb[t][v], t)
        kvs = {}
        for v in range(1, V):
            kv = sum(1 for t in range(20) if cans[t][v] == 1)
            kvs[v] = kv
            e0 = sum(1 for t in range(20) if v in Ets[t] and cans[t][v] == 0)
            e3 = sum(1 for t in range(20) if v in Ets[t] and cans[t][v] == 3)
            assert e0 - e3 == 20 - 4 * kv
        ws_0 = [next(x for x in adj[cyc[i]] if x in adj[cyc[(i + 1) % 5]] and x != 0) for i in range(5)]
        assert all(kvs[w] == 6 for w in ws_0)
        # Orbit hemisphere-difference identity: sum(|L|-|R|) == sum_v dth(v) + 2*sum(|B_L|-|A_R|)
        lhs_lr = sum(len(st22s[t]["hp"]["L"]) - len(st22s[t]["hp"]["R"]) for t in range(20))
        rhs_lr = sum(20 - 4 * kvs[v] for v in range(1, V)) + 2 * sum(
            len(st22s[t]["hp"]["BL"]) - len(st22s[t]["hp"]["AR"]) for t in range(20)
        )
        assert lhs_lr == rhs_lr

        # Theorem 22A(2)-(3), 22B(2), & 22D(1)-(3):
        for t in range(20):
            nt = (t + 1) % 20
            nt2 = (t + 2) % 20
            st, stn = st22s[t], st22s[nt]
            v2n, nodes, par, t_adj = st["v2n"], st["nodes"], st["par"], st["adj"]
            Et = Ets[t]
            act = {v2n[x] for x in Et}
            act_e = [e for e in st["edges"] if e[0] in act and e[1] in act]
            assert 0 in act and len(act_e) == len(act) - 1  # Rooted subtree S^+(E_t)!
            for x in Et:
                for y in adj[x]:
                    if y in Et:
                        assert v2n[x] != v2n[y]  # Zero intra-node edges in E_t!
                if cans[t][x] == 0:
                    assert cans[nt][x] == 0
                    assert {w for w in adj[x] if w != 0 and cans[nt][w] in (0, 1)} == {
                        w for w in adj[x] if w != 0 and cans[t][w] == 2
                    }
                else:
                    assert cans[t][x] == 3 and cans[nt][x] == 2
                    assert {w for w in adj[x] if w != 0 and cans[nt][w] in (2, 3)} == {
                        w for w in adj[x] if w != 0 and cans[t][w] == 1
                    }
            Nd_Et = {w for x in Et for w in adj[x] if w != 0}
            for idx in range(2, len(nodes)):
                Cm = nodes[idx]
                N_out = {w for x in Cm for w in adj[x] if w in nodes[par[idx]]}
                lhs_c = len(Cm & (Et | Nd_Et)) == 0
                rhs_c = len(Et & (Cm | N_out)) == 0
                assert lhs_c == rhs_c
                if rhs_c:
                    untouched_persisted += 1
                    dq = [idx]
                    for dx in dq:
                        for dy in t_adj[dx]:
                            if par.get(dy) == dx:
                                dq.append(dy)
                    for dy in dq:
                        assert len(Et & nodes[dy]) == 0 and nodes[dy] in stn["hp"]["comps"]

            # 22D(1)-(2): Exact Wall Transport W_{13}(t+1) == W_{12}(t) & Pentagram Crossing 0110110!
            assert {v for v in range(1, V) if cans[t][v] in (1, 2)} == {
                v for v in range(1, V) if cans[nt][v] in (1, 3)
            }
            assert W12s[t] == W13s[nt]
            cross = W12s[t] & W12s[nt2]
            assert len(cross) >= 1 and not (cross & set(cyc))
            for h in cross:
                assert h in Ets[nt] and cans[nt][h] == 3
                assert [(cans[(t - 1 + j) % 20][h] & 1) for j in range(7)] == [0, 1, 1, 0, 1, 1, 0]
            # Theorem 23B: Unconditional V_int^(gamma)(t) == V_int^(beta)(t+1) identity!
            u5_t, u5_nt = u5s[t], u5s[nt]
            bg_t = (
                W12s[t]
                | Ets[t]
                | uc.kempe_comp(adj, 0, cans[t], [u5_t[0], u5_t[4]], (0, 3))
            )
            bb_nt = (
                W13s[nt]
                | Ems[nt]
                | uc.kempe_comp(adj, 0, cans[nt], [u5_nt[2], u5_nt[3]], (0, 2))
            )
            assert (set(range(1, V)) - bg_t) == (set(range(1, V)) - bb_nt)

        # Theorem 22C(1)-(4): 2-step frozen-star conjugation, diagonal-edge propagation, collar P_3 balance, & Eye != empty!
        kf = sorted(v for v in range(1, V) if v not in cyc and len({orb[t][v] for t in range(20)}) == 1)
        kf_s = set(kf)
        eye = [v for v in range(1, V) if v not in cyc and all(v not in P2s[t] for t in range(20))]
        assert len(eye) == 1 and set(eye) <= kf_s
        z_hub = eye[0]
        for t in range(20):
            assert S12s[t] == S13s[(t + 1) % 20]
            assert (z_hub in S12s[t]) == (cans[t][z_hub] in (1, 2))
            assert (z_hub in S13s[t]) == (cans[t][z_hub] in (1, 3))
        for z in kf:
            star_z = {z} | (adj[z] - {0})
            for t3 in range(20):
                if cans[t3][z] == 3:
                    t0_step, t1_step = (t3 + 1) % 20, (t3 + 2) % 20
                    assert not (star_z & Ets[t3]) and not (star_z & Ets[t0_step])
                    for w in star_z:
                        assert cans[t1_step][w] == (cans[t3][w] ^ 1)
            for z2 in adj[z] & kf_s:
                if (orb[0][z] in (2, 3)) == (orb[0][z2] in (2, 3)):
                    apices = [w for w in (adj[z] & adj[z2]) if w != 0]
                    assert all(w in kf_s and (orb[0][w] in (2, 3)) != (orb[0][z] in (2, 3)) for w in apices)
            for b in adj[z] - kf_s:
                m1_0 = sum(1 for t in range(20) if cans[t][z] == 2 and b in Ets[t] and cans[t][b] == 0)
                m1_3 = sum(1 for t in range(20) if cans[t][z] == 2 and b in Ets[t] and cans[t][b] == 3)
                m2_0 = sum(1 for t in range(20) if cans[t][z] == 1 and b in Ets[t] and cans[t][b] == 0)
                m2_3 = sum(1 for t in range(20) if cans[t][z] == 1 and b in Ets[t] and cans[t][b] == 3)
                assert m1_0 == m1_3 and m2_0 == m2_3 and (m1_0 + m2_0) >= 1

    print(f"  All 6 planar benchmarks passed Theorems 22A–D (untouched-pocket persistence={untouched_persisted}) [PASS]")

    # Theorem 22E: Exact Zero-Depth T67 Contrast (C1-STRONG SAT vs C1-POCKET UNSAT)!
    Tx67, cyc67, _ = all_orbits["T67"]
    V67 = Tx67["V"]
    cyc67_s = set(cyc67)
    s, Cvar, Fvar, Svar, Pocket, top_id, add_cuts = uc.make_closed_c1_pocket_20_solver(Tx67, 0, cyc67)
    Safe = [top_id + 1 + t for t in range(20)]
    NoFrozen = top_id + 21
    Frozen56 = top_id + 22
    for v in range(1, V67):
        if v not in cyc67_s:
            s.add_clause([-NoFrozen] + [Fvar(t, v) for t in range(20)])
    for t in range(20):
        s.add_clause([-Frozen56, -Fvar(t, 56)])

    def solve_t67(assumps):
        while True:
            if not s.solve(assumptions=assumps):
                return False
            m = set(s.get_model())
            cols = [[(-1 if v == 0 else next(c for c in range(4) if Cvar(t, v, c) in m)) for v in range(V67)] for t in range(20)]
            flips = [[(False if v == 0 else (Fvar(t, v) in m)) for v in range(V67)] for t in range(20)]
            if add_cuts(cols, flips, m) > 0:
                continue
            cuts = 0
            for t in range(20):
                if Safe[t] in m:
                    ok_f, S_cert = uc.steiner_anchored_spin_cert(Tx67, 0, cyc67, cols[t])
                    if not ok_f:
                        s.add_clause([-Safe[t]] + [(-Svar(t, v) if cols[t][v] in (2, 3) else Svar(t, v)) for v in S_cert if v not in cyc67_s])
                        cuts += 1
            if cuts == 0:
                return True

    assert solve_t67(Pocket) is True  # warmup
    assert solve_t67([NoFrozen]) is True and solve_t67(Pocket + [NoFrozen]) is False
    assert solve_t67([Safe[0], Safe[1]]) is True and solve_t67([Pocket[18], Safe[0], Safe[1]]) is False
    assert solve_t67([Safe[0], Safe[1], Safe[2]]) is False  # L1-3 is ALREADY UNSAT under C1-STRONG on T67!
    assert solve_t67([Frozen56, Svar(0, 56), Safe[0], Safe[2]]) is True
    assert solve_t67(Pocket + [Frozen56, Svar(0, 56), Safe[0], Safe[2]]) is False
    assert solve_t67([Pocket[0], Pocket[1], Frozen56, Svar(0, 56), Safe[0]]) is True
    assert solve_t67([Pocket[0], Pocket[2], Frozen56, Svar(0, 56), Safe[0]]) is False
    s.delete()
    print(
        "  T67 Zero-Depth Contrast: C1-STRONG L1-3 UNSAT; C1-STRONG SAT -> C1-POCKET UNSAT certified "
        "(NoFrozen, FSE-2, singleton Pocket[18] on L1, & [Pocket[0,1]] SAT vs [Pocket[0,2]] UNSAT) [PASS]"
    )


def verify_v71_deep25_and_survivors(T71: dict):
    print("=== [6] WATERSHED V71_I6C DEEP-CHAIN AUDIT (max_dist_in_Et = 25 > 18) ===")
    V, adj = T71["V"], T71["adj"]
    cyc = list(uc.V71_DEEP25_CYC)
    bcols20, swaps20 = uc.ueno_schedule(20)
    orb = [list(uc.V71_DEEP25_RAW0)]
    for _ in range(20):
        nxt = uc.ueno_step_plus_raw(T71, 0, cyc, orb[-1])
        assert nxt is not None
        orb.append(nxt)
    assert orb[20] == orb[0]
    orb = orb[:20]

    cans, u5s, Ets, hps, P2s, W12s, W13s = [], [], [], [], [], [], []
    max_ecc = 0
    safe_phases, all3_safe, f23_wins, k4_wins = [], [], 0, 0
    for t in range(20):
        _, rt, can, _ = uc.classify_boundary_sector(T71, 0, cyc, orb[t])
        u5 = uc.cr_for_rot(cyc, rt)
        cans.append(can)
        u5s.append(u5)
        Et = uc.kempe_comp(adj, 0, can, u5[2], (0, 3))
        Ets.append(Et)
        # Exact BFS distance inside D[E_t] from u_2(t)
        dist = {u5[2]: 0}
        q = deque([u5[2]])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y in Et and y not in dist:
                    dist[y] = dist[x] + 1
                    q.append(y)
        assert set(dist) == Et
        max_ecc = max(max_ecc, max(dist.values()))
        assert uc.spin_tree_22a(T71, 0, u5, can)["is_tree"]
        hp = uc.hemisphere_and_pockets(T71, 0, u5, can)
        hps.append(hp)
        W12, P2, _ = uc.pocket_lock_wall_22d(T71, 0, cyc, orb[t], swaps20[t], bcols20[t])
        assert Et <= P2 and u5[0] not in P2 and u5[4] not in P2
        P2s.append(P2)
        W12s.append(W12)
        W13s.append(uc.kempe_comp(adj, 0, can, u5[1], (1, 3)))
        ok_a, _ = uc.steiner_anchored_spin_cert(T71, 0, cyc, orb[t])
        # Independent whole-fiber brute-force cross-check (2^{loops_alpha} <= 128, zero solver needed!):
        bf_ok = True
        for mask in range(1 << len(hp["comps"])):
            psi = list(can)
            for k_idx, Ck in enumerate(hp["comps"]):
                if (mask >> k_idx) & 1:
                    for vx in Ck:
                        psi[vx] ^= 1
            if not uc.is_in_X1(T71, 0, u5, psi):
                bf_ok = False
                break
        assert bf_ok == ok_a
        if bf_ok:
            safe_phases.append(t)
        # Theorem 23A: Cross-check beta/gamma Steiner certs against whole-fiber brute force!
        ok_b, _ = uc.steiner_cert_beta_gamma(T71, 0, cyc, orb[t], "beta")
        ok_g, _ = uc.steiner_cert_beta_gamma(T71, 0, cyc, orb[t], "gamma")
        for mode_ok, pA, pB, sw_m, r_seeds in (
            (ok_b, (0, 2), (1, 3), {0: 2, 2: 0, 1: 3, 3: 1}, [([u5[1], u5[4]], (1, 3)), ([u5[0]], (0, 2)), ([u5[2], u5[3]], (0, 2))]),
            (ok_g, (0, 3), (1, 2), {0: 3, 3: 0, 1: 2, 2: 1}, [([u5[1], u5[3]], (1, 2)), ([u5[2]], (0, 3)), ([u5[0], u5[4]], (0, 3))]),
        ):
            bnd_m = set().union(*(uc.kempe_comp(adj, 0, can, sds, pr) for sds, pr in r_seeds))
            rem_m = set(range(1, V)) - bnd_m
            comps_m, seen_m = [], set()
            for vx in sorted(rem_m):
                if vx not in seen_m:
                    Cm = uc.kempe_comp(adj, 0, can, [vx], pA if can[vx] in pA else pB)
                    seen_m |= Cm
                    comps_m.append(Cm)
            bf_m = True
            for mask in range(1 << len(comps_m)):
                psi = list(can)
                for k_idx, Cm in enumerate(comps_m):
                    if (mask >> k_idx) & 1:
                        for vx in Cm:
                            psi[vx] = sw_m[psi[vx]]
                if not uc.is_in_X1(T71, 0, u5, psi):
                    bf_m = False
                    break
            assert bf_m == mode_ok
        if ok_a and ok_b and ok_g:
            all3_safe.append(t)
        def flip_s(S):
            return [-1 if v == 0 else (can[v] ^ 1 if v in S else can[v]) for v in range(V)]
        ia_w = not uc.is_in_X1(T71, 0, u5, flip_s(hp["AR"] | hp["BL"]))
        s01_w = not uc.is_in_X1(T71, 0, u5, flip_s(hp["AL"] | hp["AR"]))
        s23_w = not uc.is_in_X1(T71, 0, u5, flip_s(hp["BL"] | hp["BR"]))
        f23_wins += int(ia_w)
        k4_wins += int(s01_w or s23_w)

    # 1. Exact deep-chain eccentricity & frozen/eye core
    assert max_ecc == 25  # Exceeds legacy MD = 18 cap!
    kf = [v for v in range(1, V) if v not in cyc and len({orb[t][v] for t in range(20)}) == 1]
    eye = [v for v in range(1, V) if v not in cyc and all(v not in P2s[t] for t in range(20))]
    assert kf == [1] and eye == [1] and orb[0][1] == 3

    # 2. Exact refutation of all 5 legacy conjectures on I6C planar V71_I6C:
    assert safe_phases == [1, 2, 9, 15, 17, 19]
    assert 1 in safe_phases and 2 in safe_phases  # Refutes L1 ([1,2]) and P-EO (2 even, 1 odd)!
    assert 17 in safe_phases and (17 + 5) % 20 == 2  # Refutes L4 ([17,2])!
    assert cans[2][1] == 2 and ({1} | (adj[1] - {0})) <= (hps[2]["K01"] | hps[2]["K23"])  # Refutes FSE-1 via F_23!
    assert len(hps[1]["L"]) == 28 and len(hps[1]["R"]) == 42  # Refutes L3(b) (|L|=28 < 42=|R| at safe t=1)!

    # 3. Exact survival of Theorem 22A-D & all MD=66 surviving closing targets:
    for t in range(20):
        assert W12s[t] == W13s[(t + 1) % 20]
        assert not all(((t + j) % 20) in safe_phases for j in range(3))  # L1-3 holds!
    for t in range(0, 20, 2):
        assert not (t in safe_phases and ((t + 2) % 20) in safe_phases)  # FSE-2 holds across all s_t(1)=1 pairs!
    min_w0 = min(len(hp["W0"]) for hp in hps)
    argmin_w0 = [t for t in range(20) if len(hps[t]["W0"]) == min_w0]
    assert min_w0 == 4 and argmin_w0 == [4, 8, 10, 14] and not (set(argmin_w0) & set(safe_phases))  # L2 holds!
    assert min(len(hp["L"]) for hp in hps) == 3 < (V - 1) // 2  # L3(a) holds!
    assert all3_safe == [2, 9, 15, 17, 19]
    assert not any(t in all3_safe and ((t + 1) % 20) in all3_safe for t in range(20))  # L1^(3) holds!
    assert all(len(hps[t]["L"]) > len(hps[t]["R"]) for t in all3_safe)  # L3(b)^(3) holds!
    assert f23_wins == 10 and k4_wins == 12  # F23 and K4 hold!
    print(
        f"  V71_DEEP25_RAW0 certified: max_dist_in_Et={max_ecc}>18; refutes alpha-only L1/L4/P-EO/FSE-1/L3(b); "
        f"satisfies Thms 22-23, L1-3, FSE-2, L1^(3), L3(b)^(3) (ALL3={all3_safe}), L2, L3(a), F23({f23_wins}/20), K4({k4_wins}/20) [PASS]"
    )


if __name__ == "__main__":
    t0 = time.time()
    err, hb5, T71, T67, T77, T5r = verify_benchmarks_and_fisk()
    verify_theorem_11_homology()
    cached_orbits = verify_core_theorems_and_corollaries(err, hb5, T71)
    verify_bridge_lemmas_sat_calibration(err, hb5)
    verify_theorem_22_jordan_tether(cached_orbits, T67, T77, T5r)
    verify_v71_deep25_and_survivors(T71)
    print(f"\nALL ACTIVE CORE SPINE, THEOREM 22A–E, & DEEP-CHAIN BARRIER ASSERTIONS PASSED in {time.time() - t0:.2f}s!")
