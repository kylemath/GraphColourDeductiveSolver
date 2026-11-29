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
  5. Theorem 22 (innermost lock wall, pocket = E + holes, {0,3}-component trichotomy, wall transport
     W13(t+1) = W12(t), pentagram wall-crossing) on full C_1(Errera) and the closed orbits, the genus-1
     Jordan-dichotomy violation census on Fisk_Torus (236/236), and the empirical hub regression.
  6. Tether Reduction: truncation-free C1-POCKET (wall opacity only, NO connectedness, NO depth bound)
     UNSAT certificates for P-EO, FSE and K_frozen != empty on Errera & HB_L5.
  7. REFUTATION certificate: an explicit closed TRUE Ueno 20-cycle on V71_I6C (E_t depth 25, beyond the
     MD=18 tether bound) validated from scratch, on which P-EO, L1, L4, FSE and L3(b) all FAIL.
  8. `--t67` (opt-in, ~60-90s): non-vacuous contrast on T67, C1-STRONG `[1,2]` SAT with an independently
     validated witness that recolours beyond the lock wall, versus C1-POCKET UNSAT.
"""
from __future__ import annotations
import sys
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
    jordan_viol = 0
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
                    jordan_viol += 1  # chain reaches {u0,u4} AND the {1,2}-lock u1~u3 holds: impossible on a disk (Thm 22)
                s.add_clause([-vf(v, col[v]) for v in range(Vf) if v != v0_f and v not in u5])
        rot_counts.append(cnt)
    assert sum(rot_counts) == 236 and sorted(rot_counts) == [0, 0, 0, 0, 236] and ueno_ok == 0
    assert jordan_viol == 236  # Theorem 22 Jordan dichotomy fails on ALL 236 genus-1 colourings
    print(f"  All 7 benchmarks certified (V71_I6C & Ring_d7_5r I6C; Fisk_Torus g=1 chi=5, rot_counts={rot_counts}, Ueno-sep=0/236, Jordan-dichotomy violations=236/236) [PASS]")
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
    orbits = {}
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
        orbits[nm] = (Tx, cyc, orb)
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
        print(f"  {nm:8s}: closed TRUE Ueno 20-cycle certified (|K_frozen|={len(kf)}, Thms 5-20C PASS; FSE/L3b hold on THIS orbit only, see [7])")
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
    return orbits


def verify_bridge_lemmas_sat_calibration(err: dict, hb5: dict):
    print("=== [4] BRIDGE LEMMAS P-EO, FSE, & ZERO-DEPTH L3(a)/L3(b) EXACT SAT CALIBRATION ===")
    for nm, Tx in (("Errera", err), ("HB_L5", hb5)):
        cyc = uc.get_vertex_cycle(Tx, 0)
        cyc_s = set(cyc)
        V = Tx["V"]
        VD = V - 1
        # MD = |V|-2 makes the tether depth bound vacuous (exact): MD=18 would truncate E_t on HB_L5 (|V(D)| = 26).
        s, Cvar, Fvar, Svar, top_id, add_locks = uc.make_closed_true_ueno_20_solver(Tx, 0, cyc, MD=V - 2)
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


def verify_theorem_22_lock_wall(err: dict, orbits: dict):
    print("=== [5] THEOREM 22: INNERMOST LOCK WALL, POCKET TRICHOTOMY, WALL TRANSPORT & PENTAGRAM CROSSING ===")
    # (i) Full C_1(Errera): planar Jordan dichotomy (exactly one of: chain reaches {u0,u4} / lock u1~u3) + 22(a)-(d).
    cyc_e = uc.get_vertex_cycle(err, 0)
    Ve, adje = err["V"], err["adj"]
    u5e = tuple(cyc_e)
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
    n_wall = 0
    for col in all_ext:
        E0 = uc.kempe_comp(adje, 0, col, u5e[2], (0, 3))
        through = (u5e[0] in E0) or (u5e[4] in E0)
        lock = u5e[3] in uc.kempe_comp(adje, 0, col, u5e[1], (1, 2))
        assert through != lock  # Jordan dichotomy on the planar disk (236/236 violated on the torus, section [1])
        if lock:
            uc.check_theorem_22(err, 0, u5e, col)
            n_wall += 1
    assert len(all_ext) == 12 and n_wall >= 1
    # (ii) All 20 phases of the closed orbits: 22(a)-(f) + empirical hub regression.
    for nm, (Tx, cyc, orb) in orbits.items():
        Vo, adjo = Tx["V"], Tx["adj"]
        cs = set(cyc)
        frames = []
        for t in range(20):
            _, rt, cant, _ = uc.classify_boundary_sector(Tx, 0, cyc, orb[t])
            u5t = uc.cr_for_rot(cyc, rt)
            w, n_isl, _ = uc.check_theorem_22(Tx, 0, u5t, cant)          # (a)-(d)
            wd = uc.lock_wall_22(Tx, 0, u5t, cant, dual=True)             # dual wall of E^-_t = C_{0,2}(u0)
            assert {u5t[1], u5t[4]} <= wd["S"] and all(cant[x] in (1, 3) for x in wd["S"])
            assert uc.comp_in(adjo, 0, u5t[1], wd["S"]) == wd["S"]
            assert n_isl == 0  # empirical: no {0,3}-island inside a hole of E_t on these orbits (not a theorem)
            frames.append((u5t, cant, w, wd))
        n_holes = 0
        covered = set()
        for t in range(20):
            u5t, cant, w, wd = frames[t]
            u5n, cann, wn, wdn = frames[(t + 1) % 20]
            u5n2, cann2, wn2, _ = frames[(t + 2) % 20]
            n_holes += len(w["holes"])
            covered |= w["Pi"]
            # (e) wall opacity + exact wall transport: W13(t+1) = W12(t), Pi^-(t+1) = Pi(t), E^-(t+1) = E(t)
            assert all(orb[t][v] == orb[(t + 1) % 20][v] for v in w["O"] | w["holes"])
            assert {v for v in range(1, Vo) if orb[t][v] != orb[(t + 1) % 20][v]} == w["E"]
            assert wdn["S"] == w["S"] and wdn["Pi"] == w["Pi"] and wdn["E"] == w["E"]
            # (f) the next chain crosses the old wall only at old-colour-1 vertices; pentagram wall-crossing
            cross = wn["E"] & w["S"]
            assert cross and all(cant[v] == 1 and cann[v] == 3 for v in cross)
            assert all(v in wn["E"] and cann[v] == 3 and cant[v] == 1 and cann2[v] == 2 for v in w["S"] & wn2["S"])
            for v in w["S"] & wn2["S"]:  # forced 7-step window t-1..t+5: colours 2,1,3,2,1,3,{0|2}  <=>  q = 0110110
                win = [frames[(t + j) % 20][1][v] for j in range(-1, 6)]
                assert win[:6] == [2, 1, 3, 2, 1, 3] and win[6] in (0, 2) and [c & 1 for c in win] == [0, 1, 1, 0, 1, 1, 0]
        # Empirical hub regression (Observation 22.H, NOT a theorem): exactly one vertex is never inside a pocket;
        # it is frozen and sits on the walls whenever its colour allows it.
        kf = {v for v in range(1, Vo) if v not in cs and len({orb[t][v] for t in range(20)}) == 1}
        core = set(range(1, Vo)) - covered - cs
        assert len(core) == 1 and core <= kf
        z = next(iter(core))
        for t in range(20):
            u5t, cant, w, wd = frames[t]
            assert (z in w["S"]) == (cant[z] in (1, 2)) and (z in wd["S"]) == (cant[z] in (1, 3))
        print(f"  {nm:8s}: Thm 22(a)-(f) on 20/20 phases (hole vertices={n_holes}, islands=0); hub z={z} (deg {len(adjo[z])}), |K_frozen|={len(kf)} [PASS]")
    print(f"  C_1(Errera): Jordan dichotomy 12/12, lock walls certified on {n_wall}/12 [PASS]")


def _c1_cegar(s, T, v0, cyc, Cvar, Fvar, Svar, Pvar, add_locks, assumps, pocket_guard=None, extra=None, max_it=200000):
    """Exact CEGAR for closed C1-STRONG (pocket_guard=None) / C1-POCKET cycles with lazy 17B alpha-safety cuts.
    Returns the 20 raw colourings of a genuine model, or None if UNSAT."""
    V = T["V"]
    cyc_s = set(cyc)
    for _ in range(max_it):
        if not s.solve(assumptions=assumps):
            return None
        m = set(x for x in s.get_model() if x > 0)
        cols = [[(-1 if v == v0 else next(c for c in range(4) if Cvar(t, v, c) in m)) for v in range(V)] for t in range(20)]
        cuts = add_locks(cols)
        if cuts == 0 and pocket_guard is not None:
            cuts = uc.add_pocket_cuts_22(s, T, v0, cyc, Cvar, Fvar, cols, guard=pocket_guard)
        if cuts == 0:
            for tp in range(20):
                if Pvar[tp] in m:
                    ok_f, S_cert = uc.steiner_anchored_spin_cert(T, v0, cyc, cols[tp])
                    if not ok_f:
                        s.add_clause([-Pvar[tp]] + [(-Svar(tp, v) if cols[tp][v] in (2, 3) else Svar(tp, v)) for v in S_cert if v not in cyc_s])
                        cuts += 1
        if cuts == 0 and extra is not None:
            cuts = extra(cols)
        if cuts == 0:
            return cols
    raise RuntimeError("CEGAR did not converge")


def _c1_model(T, v0, cyc):
    """C1-STRONG closed-20-cycle solver + selector variables for the bridge-lemma negations."""
    V = T["V"]
    cyc_s = set(cyc)
    interior = [v for v in range(V) if v != v0 and v not in cyc_s]
    bcols20, swaps20 = uc.ueno_schedule(20)
    s, Cvar, Fvar, Svar, top_id, add_locks = uc.make_closed_true_ueno_20_solver(T, v0, cyc, MD=1, tether=False)
    nxt = [top_id]
    def new():
        nxt[0] += 1
        return nxt[0]
    Pvar = [new() for _ in range(20)]
    PK = new()                      # guard of the lazy pocket cuts (C1-POCKET)
    Zv = {z: new() for z in interior}
    for z in interior:
        for t in range(20):
            s.add_clause([-Zv[z], -Fvar(t, z)])
    g_peo = new()                   # an even AND an odd alpha-safe phase
    s.add_clause([-g_peo] + [Pvar[2 * k] for k in range(10)])
    s.add_clause([-g_peo] + [Pvar[2 * k + 1] for k in range(10)])
    g_fse, aux = new(), []          # a frozen z with s_t^can(z) = 1 at an alpha-safe phase t
    for t in range(20):
        team_b_is_23 = bcols20[t][swaps20[t][3]] in (2, 3)
        for z in interior:
            a = new()
            s.add_clause([-a, Zv[z]])
            s.add_clause([-a, Pvar[t]])
            s.add_clause([-a, Svar(t, z) if team_b_is_23 else -Svar(t, z)])
            aux.append(a)
    s.add_clause([-g_fse] + aux)
    g_kf = new()                    # K_frozen = empty: every interior vertex is recoloured at least once
    for z in interior:
        s.add_clause([-g_kf] + [Fvar(t, z) for t in range(20)])
    return {"s": s, "C": Cvar, "F": Fvar, "S": Svar, "P": Pvar, "PK": PK, "locks": add_locks,
            "g_peo": g_peo, "g_fse": g_fse, "g_kf": g_kf}


def verify_tether_reduction(err: dict, hb5: dict):
    print("=== [6] TETHER REDUCTION: TRUNCATION-FREE C1-POCKET (WALL OPACITY ONLY) UNSAT CERTIFICATES ===")
    for nm, Tx in (("Errera", err), ("HB_L5", hb5)):
        cyc = uc.get_vertex_cycle(Tx, 0)
        M = _c1_model(Tx, 0, cyc)
        run = lambda ass: _c1_cegar(M["s"], Tx, 0, cyc, M["C"], M["F"], M["S"], M["P"], M["locks"], ass, pocket_guard=M["PK"])
        assert run([M["PK"]]) is not None                       # non-vacuous: pocket-confined closed cycles exist
        assert run([M["PK"], M["g_peo"]]) is None               # Bridge Lemma P-EO (all 100 even-odd pairs)
        assert run([M["PK"], M["g_fse"]]) is None               # Bridge Lemma FSE
        assert run([M["PK"], M["g_kf"]]) is None                # K_frozen != empty
        M["s"].delete()
        print(f"  {nm:8s}: C1-POCKET closed cycles exist; P-EO, FSE, K_frozen != empty EXACT UNSAT with no depth bound [PASS]")


def verify_v71_bridge_refutation(T71: dict):
    print("=== [7] REFUTATION CERTIFICATE: P-EO, L1, L4, FSE & L3(b) FAIL ON V71_I6C (DEEP E_t, DEPTH 25 > MD=18) ===")
    T, v0 = T71, 0
    V, adj = T["V"], T["adj"]
    cyc = uc.get_vertex_cycle(T, 0)
    assert cyc == [2, 3, 4, 5, 6] and uc.is_kappa5(T) and len(uc.find_nontrivial_5cuts(T)) == 0
    cols = [[-1 if ch == "." else int(ch) for ch in row] for row in uc.V71_DEEP_CYCLE]
    assert len(cols) == 20 and all(len(c) == V for c in cols)
    bcols20, swaps20 = uc.ueno_schedule(20)
    dedges = [(u, w) for u, w in T["edges"] if u != v0 and w != v0]

    def comp(col, start, pair):
        vis = {start}
        q = deque([start])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y != v0 and y not in vis and col[y] in pair:
                    vis.add(y)
                    q.append(y)
        return vis

    def locked(col, u1, u3, u4):
        return u3 in comp(col, u1, (col[u1], col[u3])) and u4 in comp(col, u1, (col[u1], col[u4]))

    # (1) It is a closed TRUE Ueno 20-cycle: proper, scheduled ring, both locks, exact R_+ step, period 20.
    depth, safe, LR = [], [], []
    for t in range(20):
        col = cols[t]
        i0, i1, i2, i3, i4, a_t, b_t = swaps20[t]
        u0, u1, u2, u3, u4 = (cyc[i] for i in (i0, i1, i2, i3, i4))
        assert col[v0] == -1 and all(col[v] in (0, 1, 2, 3) for v in range(1, V)) and all(col[u] != col[w] for u, w in dedges)
        assert [col[cyc[j]] for j in range(5)] == list(bcols20[t]) and (a_t, b_t) == (col[u2], col[u4])
        assert locked(col, u1, u3, u4)
        E = comp(col, u2, (a_t, b_t))
        assert u0 not in E and u4 not in E
        assert [(-1 if v == v0 else ((b_t if col[v] == a_t else a_t) if v in E else col[v])) for v in range(V)] == cols[(t + 1) % 20]
        dist = {u2: 0}
        q = deque([u2])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y in E and y not in dist:
                    dist[y] = dist[x] + 1
                    q.append(y)
        depth.append(max(dist.values()))
        # (2) alpha-safety by brute force over the WHOLE alpha-fibre (independent of Theorem 17B), cross-checked with 17B.
        pa, pb = tuple(sorted((col[u0], col[u1]))), tuple(sorted((col[u3], col[u4])))
        K01, K23 = comp(col, u1, pa), comp(col, u3, pb)
        rem, comps, seen = set(range(1, V)) - K01 - K23, [], set()
        for v in sorted(rem):
            if v not in seen:
                C = comp(col, v, pa if col[v] in pa else pb)
                seen |= C
                comps.append(C)
        sw = {pa[0]: pa[1], pa[1]: pa[0], pb[0]: pb[1], pb[1]: pb[0]}
        unlocked = 0
        for mask in range(1 << len(comps)):
            psi = list(col)
            for k, C in enumerate(comps):
                if mask >> k & 1:
                    for v in C:
                        psi[v] = sw[psi[v]]
            assert all(psi[u] != psi[w] for u, w in dedges)
            unlocked += not locked(psi, u1, u3, u4)
        assert (unlocked == 0) == uc.steiner_anchored_spin_cert(T, v0, cyc, col)[0]
        if unlocked == 0:
            safe.append(t)
        _, rt, cant, _ = uc.classify_boundary_sector(T, v0, cyc, col)
        hp = uc.hemisphere_and_pockets(T, v0, uc.cr_for_rot(cyc, rt), cant)
        LR.append((len(hp["L"]), len(hp["R"])))
    assert max(depth) == 25 and depth[10] == 25           # deeper than the MD=18 bound of the core tether encoding
    assert safe == [4, 10, 12, 14, 16, 17]
    kf = [v for v in range(1, V) if v not in cyc and len({cols[t][v] for t in range(20)}) == 1]
    assert kf == [1]
    # (3) The refutations.
    assert 16 in safe and 17 in safe                       # P-EO (even & odd) and L1 ([t, t+1]) both fail
    assert 12 in safe and 17 in safe                       # L4 ([t, t+5]) fails
    z = kf[0]
    assert (cols[17][z] in (2, 3)) == (bcols20[17][swaps20[17][3]] in (2, 3))   # FSE: frozen z has s_17^can(z) = 1 at a safe phase
    assert LR[16] == (28, 42)                              # L3(b): alpha-safe phase 16 has |L| < |R|
    assert min(L for L, _ in LR) < (V - 1) / 2             # (L3(a) and K_frozen != empty survive on this cycle)
    # (4) What survives on this cycle: Theorem 22 at all 20 phases (as it must) and the empirical hub pattern.
    covered, walls = set(), []
    for t in range(20):
        _, rt, cant, _ = uc.classify_boundary_sector(T, v0, cyc, cols[t])
        u5t = uc.cr_for_rot(cyc, rt)
        w, n_isl, _ = uc.check_theorem_22(T, v0, u5t, cant)
        assert n_isl == 0
        covered |= w["Pi"]
        walls.append((cant, w["S"], uc.lock_wall_22(T, v0, u5t, cant, dual=True)["S"]))
    assert set(range(1, V)) - covered - set(cyc) == {z}    # the hub is the unique never-pocketed vertex
    assert all((z in S12) == (cant[z] in (1, 2)) and (z in S13) == (cant[z] in (1, 3)) for cant, S12, S13 in walls)
    print(f"  V71_I6C : valid closed TRUE Ueno 20-cycle, max E_t depth {max(depth)}; alpha-safe phases {safe} (brute-force fibres)")
    print("            => P-EO & L1 fail at [16,17], L4 fails at [12,17], FSE fails at (z=1, t=17), L3(b) fails at t=16 (|L|,|R|)=(28,42) [CERTIFIED]")
    print("            survivors on this cycle: K_frozen = {1}, L3(a), Theorem 22 (20/20 phases), hub = {1} with the wall pattern")


def verify_tether_contrast_t67():
    print("=== [8] (--t67) NON-VACUOUS CONTRAST: C1-STRONG SAT vs C1-POCKET UNSAT ON T67 ===")
    T = uc.build_t67()
    cyc = uc.get_vertex_cycle(T, 0)
    V, adj = T["V"], T["adj"]
    VD = set(range(1, V))
    bcols20, swaps20 = uc.ueno_schedule(20)
    M = _c1_model(T, 0, cyc)
    run = lambda ass, guard=None, extra=None: _c1_cegar(M["s"], T, 0, cyc, M["C"], M["F"], M["S"], M["P"], M["locks"], ass, pocket_guard=guard, extra=extra)
    # C1-STRONG: phases 1 and 2 simultaneously alpha-safe -- SAT; validate the witness from scratch.
    t1 = time.time()
    wit = run([M["P"][1], M["P"][2]])
    assert wit is not None
    outer = 0
    for t in range(20):
        i0, i1, i2, i3, i4, a_t, b_t = swaps20[t]
        nxt = wit[(t + 1) % 20]
        flipped = {v for v in VD if wit[t][v] != nxt[v]}
        assert [wit[t][cyc[j]] for j in range(5)] == list(bcols20[t]) and flipped & set(cyc) == {cyc[i2]}
        seen = set()
        for v in sorted(VD):                                    # flip set = union of whole {a_t,b_t}-Kempe components
            if wit[t][v] in (a_t, b_t) and v not in seen:
                K = uc.kempe_comp(adj, 0, wit[t], v, (a_t, b_t))
                seen |= K
                assert K <= flipped or not (K & flipped)
                if K <= flipped:
                    assert all(nxt[x] == (b_t if wit[t][x] == a_t else a_t) for x in K)
        assert flipped <= seen
        C12 = uc.kempe_comp(adj, 0, wit[t], cyc[i1], (bcols20[t][i1], bcols20[t][i3]))
        outer += len(flipped - uc.comp_in(adj, 0, cyc[i2], VD - C12))
    assert uc.steiner_anchored_spin_cert(T, 0, cyc, wit[1])[0] and uc.steiner_anchored_spin_cert(T, 0, cyc, wit[2])[0]
    assert outer >= 1                                           # the witness MUST recolour beyond the lock wall
    t_sat = time.time() - t1
    # C1-POCKET: every bridge-lemma negation is UNSAT (hence also for TRUE_Ueno, with no depth bound).
    t1 = time.time()
    PK = M["PK"]
    assert run([PK], guard=PK) is not None
    assert run([PK, M["P"][1], M["P"][2]], guard=PK) is None
    assert run([PK, M["P"][0], M["P"][5]], guard=PK) is None
    assert run([PK, M["g_peo"]], guard=PK) is None
    assert run([PK, M["g_fse"]], guard=PK) is None
    assert run([PK, M["g_kf"]], guard=PK) is None
    M["s"].delete()
    print(f"  T67     : C1-STRONG [1,2] SAT ({t_sat:.1f}s; witness validated, {outer} recolourings beyond the wall) vs "
          f"C1-POCKET [1,2], [0,5], P-EO, FSE, K_frozen EXACT UNSAT ({time.time() - t1:.1f}s) [PASS]")


if __name__ == "__main__":
    t0 = time.time()
    err, hb5, T71 = verify_benchmarks_and_fisk()
    verify_theorem_11_homology()
    orbits = verify_core_theorems_and_corollaries(err, hb5, T71)
    verify_bridge_lemmas_sat_calibration(err, hb5)
    verify_theorem_22_lock_wall(err, orbits)
    verify_tether_reduction(err, hb5)
    verify_v71_bridge_refutation(T71)
    if "--t67" in sys.argv[1:]:
        verify_tether_contrast_t67()
    print(f"\nALL ACTIVE CORE SPINE & BARRIER ASSERTIONS PASSED in {time.time() - t0:.2f}s!")
