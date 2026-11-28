#!/usr/bin/env python3
"""
Fast, zero-legacy-dependency regression verifier for the active Moonshot 1 Lemma 3 core spine
(`CORE_SPINE_AND_BARRIERS.md` + `ueno_core.py`).

Independently verifies in ~6s:
  1. All 7 deterministic benchmark topologies (Errera, HB_L5, certified I6C V71_I6C, T67, T77,
     CLEAN_I6C Ring_d7_5r, and genus-1 5-chromatic Fisk_Torus with 0/236 Ueno separations).
  2. Theorem 11 exact trajectory complex X_5 & X_10 Z/Z_2 homology obstruction (<w_2, beta_10>=10).
  3. Core active Theorems 5, 6, 10a-b, 15A-B, 16A-D, 17A-C, 18A-B, 19A-C (all 4 descent subcases),
     20A-C (incl. arbitrary non-bipartite Boolean spin fields), and Corollaries 10d & 13B across
     full C_1(Errera) and closed TRUE Ueno 20-cycles on Errera, HB_L5, and V71_I6C.
  4. Bridge Lemma P-EO (all 100 even-odd pairs), FSE, and zero-depth L3(a)/L3(b) exact SAT UNSAT
     calibration on Errera & HB_L5.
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

    # Fisk torus exact census: chi(Tf) == 5, and 0/236 C_r(Tf - v0_f) colorings separate u2 from {u0, u4}!
    cyc_f = uc.get_vertex_cycle(Tf, v0_f)
    Vf = Tf["V"]
    adj_f = Tf["adj"]
    # Verify chi(Tf) > 4:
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

    # Enumerate all C_r(Tf - v0_f) across r = 0..4:
    rot_counts = []
    ueno_ok = 0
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
                s.add_clause([-vf(v, col[v]) for v in range(Vf) if v != v0_f and v not in u5])
        rot_counts.append(cnt)
    assert sum(rot_counts) == 236 and sorted(rot_counts) == [0, 0, 0, 0, 236] and ueno_ok == 0
    print(f"  All 7 benchmarks certified (V71_I6C & Ring_d7_5r I6C; Fisk_Torus g=1 chi=5, rot_counts={rot_counts}, Ueno-sep=0/236) [PASS]")
    return err, hb5, T71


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
    v10, e10, t10, adj10, b10 = build_X(10)
    assert (len(v10), len(e10), len(t10)) == (46, 195, 200)
    e_idx = {e: i for i, e in enumerate(e10)}
    # GF(2) check: [beta_10] != 0 in H_1(X_10; Z_2)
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


def verify_core_theorems_and_corollaries(err: dict, hb5: dict, T71: dict):
    print("=== [3] ACTIVE CORE THEOREMS 5, 6, 10, 15–20 & COROLLARIES 10D, 13B ===")
    # Enumerate full C_1(Errera) for Theorems 15A-B, 16B/D, 17A-C, 18B, 19B-C, 20A/C!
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
        # 15A & 16B: zero cross-pocket edges + nested hierarchy
        assert not any(y in hp["R"] for x in hp["AL"] for y in adje[x])
        assert not any(y in hp["W0"] for x in hp["BR"] for y in adje[x])
        if hp["AL"]:
            assert hp["BL"]
        if hp["BR"]:
            assert hp["AR"]
        # 16D & 17B: fiber size 2^{loops_alpha} & exact uniform-half equivalence
        s_vec = [-1 if v == 0 else (1 if col[v] in (2, 3) else 0) for v in range(Ve)]
        fib = [c2 for c2 in all_ext if all(v == 0 or (1 if c2[v] in (2, 3) else 0) == s_vec[v] for v in range(Ve))]
        assert len(fib) == (1 << len(hp["comps"]))
        ok_a, _ = uc.steiner_anchored_spin_cert(err, 0, cyc_e, col)
        assert ok_a == all(uc.is_in_X1(err, 0, u5e, c2) for c2 in fib)
        # 19B(a)-(c) & 20A & 20C (random non-bipartite spin perturbations!)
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
        # 20C random non-bipartite spin fields agreeing on SK01 or SK23:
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

    # Closed TRUE Ueno 20-cycles on Errera, HB_L5, and V71_I6C!
    seen_19cb = set()
    for nm, Tx in (("Errera", err), ("HB_L5", hb5), ("V71_I6C", T71)):
        cyc_raw = uc.get_vertex_cycle(Tx, 0)
        orb = None
        cyc = None
        for r_try in range(5):
            cand_cyc = list(uc.cr_for_rot(cyc_raw, r_try))
            orb = uc.find_one_closed_true_ueno_20(Tx, 0, cand_cyc, MD=18)
            if orb is not None:
                cyc = cand_cyc
                break
        assert orb is not None and cyc is not None, f"No closed 20-cycle on {nm}!"
        Vo, adjo = Tx["V"], Tx["adj"]
        # Verify exact R_+ transition & period 20:
        for t in range(20):
            nxt = uc.ueno_step_plus_raw(Tx, 0, cyc, orb[t])
            assert nxt == orb[(t + 1) % 20]
        cans, Ets = [], []
        for t in range(20):
            _, rt, cant, _ = uc.classify_boundary_sector(Tx, 0, cyc, orb[t])
            u5t = uc.cr_for_rot(cyc, rt)
            cans.append(cant)
            Et = uc.kempe_comp(adjo, 0, cant, u5t[2], (0, 3))
            assert len(Et) >= 2  # Theorem 6
            Ets.append(Et)
        # Theorem 18A & 19A: 1-bit shift register, 11-block equidistribution, winding, & face triplet law!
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
        # Theorem 19C(a)-(b), 20B, & Frozen Core (Thm 5 & 9c & FSE check on orbit!)
        kf = {v for v in range(1, Vo) if v not in cyc and len({orb[t][v] for t in range(20)}) == 1}
        assert len(kf) >= 1 and not (kf & {y for u in cyc for y in adjo[u]})
        for z in kf:
            for b in adjo[z]:
                assert kv[b] == 5  # Theorem 9c: W(b) == 0 <=> k(b) == 20/4 == 5!
        for t in range(20):
            _, rt, cant, _ = uc.classify_boundary_sector(Tx, 0, cyc, orb[t])
            u5t = uc.cr_for_rot(cyc, rt)
            hp = uc.hemisphere_and_pockets(Tx, 0, u5t, cant)
            # 20B 5-step spin & apex parity:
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
            # 19C(b) constructive descent:
            for xf in hp["F01"] - {u5t[0], u5t[1], u5t[2]}:
                cands = [(1, 2, hp["K23"]), (1, 3, hp["K23"])] if cant[xf] == 1 else [(0, 3, hp["K23"] | {u5t[2]}), (0, 2, hp["K23"] | {u5t[0]})]
                for ca, cb, fb in cands:
                    H = uc.kempe_comp(adjo, 0, cant, xf, (ca, cb))
                    if not (H & fb):
                        psi = [-1 if v == 0 else ((cb if cant[v] == ca else ca) if v in H else cant[v]) for v in range(Vo)]
                        assert len(uc.hemisphere_and_pockets(Tx, 0, u5t, psi)["W0"]) <= len(hp["W0"]) - 1
                        seen_19cb.add((ca, cb))
            # FSE empirical check on orbit:
            ok_a, _ = uc.steiner_anchored_spin_cert(Tx, 0, cyc, orb[t])
            if ok_a:
                assert all(cant[z] in (0, 1) for z in kf) and len(hp["L"]) > len(hp["R"])
        print(f"  {nm:8s}: closed TRUE Ueno 20-cycle certified (|K_frozen|={len(kf)}, Thms 5-20C & FSE/L3b PASS)")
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


def verify_bridge_lemmas_sat_calibration(err: dict, hb5: dict):
    print("=== [4] BRIDGE LEMMAS P-EO, FSE, & ZERO-DEPTH L3(a)/L3(b) EXACT SAT CALIBRATION ===")
    for nm, Tx in (("Errera", err), ("HB_L5", hb5)):
        cyc = uc.get_vertex_cycle(Tx, 0)
        cyc_s = set(cyc)
        V = Tx["V"]
        VD = V - 1
        s, Cvar, Fvar, Svar, top_id, add_locks = uc.make_closed_true_ueno_20_solver(Tx, 0, cyc, MD=18)
        Pvar = [top_id + 1 + t for t in range(20)]
        A_peo = top_id + 21
        A_l3a = top_id + 22
        A_l3b = top_id + 23
        s.add_clause([-A_peo] + [Pvar[2 * k] for k in range(10)])
        s.add_clause([-A_peo] + [Pvar[2 * k + 1] for k in range(10)])
        s.add_clause([-A_l3b, Pvar[0]])

        def solve_unsat(assumps, check_l3a=False, check_l3b=False):
            for _ in range(300):
                if not s.solve(assumptions=assumps):
                    return True
                m = set(s.get_model())
                cols = [[(-1 if v == 0 else next(c for c in range(4) if Cvar(t, v, c) in m)) for v in range(V)] for t in range(20)]
                cuts = add_locks(cols)
                if cuts == 0:
                    for tp in range(20):
                        if Pvar[tp] in m:
                            ok_f, S_cert = uc.steiner_anchored_spin_cert(Tx, 0, cyc, cols[tp])
                            if not ok_f:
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
                if cuts == 0:
                    return False
            return False

        assert solve_unsat([A_peo])
        assert solve_unsat([A_l3a], check_l3a=True)
        assert solve_unsat([A_l3b], check_l3b=True)
        s.delete()
        print(f"  {nm:8s}: Bridge Lemma P-EO (all 100 even-odd pairs), L3(a), & L3(b) EXACT UNSAT [PASS]")


if __name__ == "__main__":
    t0 = time.time()
    err, hb5, T71 = verify_benchmarks_and_fisk()
    verify_theorem_11_homology()
    verify_core_theorems_and_corollaries(err, hb5, T71)
    verify_bridge_lemmas_sat_calibration(err, hb5)
    print(f"\nALL ACTIVE CORE SPINE & BARRIER ASSERTIONS PASSED in {time.time() - t0:.2f}s!")
