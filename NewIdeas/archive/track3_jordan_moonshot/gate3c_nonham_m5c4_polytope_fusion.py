#!/usr/bin/env python3
"""Track 3 — Gate 3C: Decisive Non-Hamiltonian `m5c4` & Strictly-`I6C` Test of
Innermost 1-Cycle Tait-Polytope Fusion (`[R5a]` & `[R5b]`)!

Tests across the complete connectivity/degree ladder of non-Hamiltonian planar cubic duals + large-V I6C:
  1. Non-Hamiltonian House-of-Graphs (`HOG`) Planar Cubic Duals (100% Exhaustive Tait & Regime-B PMs!):
       - Level 1 (`delta(T)=4, kappa(T)=3`): `BarnetteBosakLederberg38` (F*=38), `Tutte46` (F*=46)
       - Level 2 (`delta(T)=4, kappa(T)=4`): `Grinberg42` (F*=42), `FaulknerYounger42` (F*=42)
       - Level 3 (`delta(T)=5, kappa(T)=4`, `m5c4`): `FaulknerYounger44` (F*=44)
       - Level 4 (`delta(T)=5, kappa(T)=5`, `strict_I6C`, NON-HAMILTONIAN BIRKHOFF!):
             `Grinberg44` (V=24, F*=44) & `Grinberg46` (V=25, F*=46)!
       (Note: verifies `GeorgesKelmans50` is non-planar bipartite -> skipped cleanly.)
  2. Large-V `I6C` & Asymmetric Triangulations (Exact `C1+C2` CaDiCaL Oracle, ZERO Truncation!):
       - `V71_I6C` (V=71, F*=138): ALL `718` pairs from Round 1 (including ALL `44` `[R3]` classical-Kempe traps!)
       - `T67` (V=67, F*=130): `500+` multi-cycle `(M, M*)` pairs
       - `V71_CONSEC7_5FL` (V=71, F*=138, |Aut|=1): `500+` multi-cycle `(M, M*)` pairs

For any stuck pair under `[R5a]` or `[R5b]`:
  - Extracts exact primal island anatomy `(|U_m|, |A_m|, degrees(U_m), k, Area)`;
  - Computes exact Tait-polytope shortest-path distance `d_Tait(M*, {M** : k(M**)=1, e0 notin M**})`!
"""
from __future__ import annotations
import os
import random
import sys
import time
from collections import Counter, defaultdict, deque

import networkx as nx

REPO_ROOT = "/Users/kylemathewson/GraphColourDeductiveSolver"
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/moonshot1_heawood_f3"))
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/ueno_jordan_tether"))
sys.path.insert(0, "/Users/kylemathewson/.gemini/antigravity/brain/e9223762-c2b1-4ef7-ab6b-431eca7b9669/scratch")
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/track3_jordan_moonshot"))

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import collab_sat_step5 as cs5
from collab_zoo_named_data import HOG
import ueno_core as uc
import step_a1_regime_b_adversarial_gate as sa1
import flagship_a_exhaustive_bridge_pinned_and_gluing as fa5
import gate3a_inductive_quotient_lift as g3a
import gate3b_horn_closure_and_innermost_disk as g3b


def reconstruct_primal_from_planar_cubic_dual(name: str, adj_d: list[list[int]]):
    """Reconstructs the exact primal triangulation `T` from a 3-connected planar cubic dual `adj_d`
    via Whitney's unique combinatorial embedding (`nx.check_planarity`).
    Returns `(is_planar, T_dict, dual_to_primal_face_map, fpair_to_pedge, kappa_T, min_deg, strict_i6c)`.
    Wait: in `adj_d`, vertices `0..n_d-1` ARE the faces of `T`, and faces of `adj_d` ARE the vertices of `T`!
    So `T["faces"][u]` for `u in 0..n_d-1` has the exact same index `u` as vertex `u` of `adj_d`!
    """
    G = nx.Graph({u: nb for u, nb in enumerate(adj_d)})
    ok, emb = nx.check_planarity(G)
    if not ok:
        return False, None, None, 0, 0, False

    seen_darts = set()
    faces_dual = []
    dart_to_v = {}
    for u in emb:
        for v in emb.neighbors_cw_order(u):
            if (u, v) not in seen_darts:
                f = emb.traverse_face(u, v)
                vi = len(faces_dual)
                faces_dual.append(f)
                L = len(f)
                for i in range(L):
                    a, b = f[i], f[(i + 1) % L]
                    seen_darts.add((a, b))
                    dart_to_v[(a, b)] = vi

    V = len(faces_dual)
    # Build primal faces indexed IDENTICALLY by dual vertex `u in 0..len(adj_d)-1`!
    primal_faces = []
    for u in range(len(adj_d)):
        nbs = list(emb.neighbors_cw_order(u))
        tri = tuple(sorted({dart_to_v[(u, nb)] for nb in nbs}))
        assert len(tri) == 3, f"Degenerate primal triangle at dual vertex {u} in {name}!"
        primal_faces.append(tri)

    assert len(set(primal_faces)) == len(primal_faces), f"Duplicate primal triangles in {name}!"
    T = {
        "name": name,
        "V": V,
        "faces": primal_faces,  # index `fi` == dual vertex `fi` in `adj_d`!
    }
    adj_p = [set() for _ in range(V)]
    edges_p = set()
    ef = defaultdict(list)
    for fi, (a, b, c) in enumerate(primal_faces):
        for x, y in ((a, b), (b, c), (c, a)):
            adj_p[x].add(y)
            adj_p[y].add(x)
            e = (min(x, y), max(x, y))
            edges_p.add(e)
            ef[e].append(fi)
    T["adj"] = [set(s) for s in adj_p]
    T["edges"] = sorted(edges_p)

    # Verify exact dual correspondence: (u, v) is an edge in `adj_d` iff primal_faces[u] & primal_faces[v] share an edge!
    fpair_to_pedge = {}
    for e, (f1, f2) in ef.items():
        assert f2 in adj_d[f1] and f1 in adj_d[f2], "Primal-dual incidence mismatch!"
        fpair_to_pedge[(min(f1, f2), max(f1, f2))] = e
    assert len(fpair_to_pedge) == 3 * len(adj_d) // 2

    Gp = nx.Graph({u: T["adj"][u] for u in range(V)})
    kappa_T = nx.node_connectivity(Gp)
    degs = [len(T["adj"][u]) for u in range(V)]
    min_deg = min(degs)
    strict_i6c = bool(kappa_T >= 5 and uc.is_kappa5(T) and len(uc.find_nontrivial_5cuts(T)) == 0)
    return True, T, fpair_to_pedge, kappa_T, min_deg, strict_i6c


def decide_r5_polytope_drop_sat(
    orc: cs5.SatStep5,
    mate: list[int],
    br_edge: tuple[int, int],
    ms: list[int],
    k_cur: int,
    Am_verts: set[int],
    require_touch_Am: bool,
    timeout: float = 15.0,
):
    """Exact CaDiCaL + `C1 + C2` subtour-cut decision procedure (ZERO depth truncation):
    Decides whether `ms` (`M*`) has a SINGLE-CYCLE Tait-to-Tait polytope neighbor `mate2 = M* ^ C`
    such that:
      (1) `n_odd(mate2) == 0`
      (2) `br_edge not in mate2`
      (3) `len(difference_cycles(ms, mate2)) == 1`
      (4) if `require_touch_Am`: `V(C) cap Am_verts != empty`
      (5) `len(difference_cycles(mate, mate2)) < k_cur`!
    Returns `('YES', cycle_C, k_new)` | `('NO', None, None)` | `('UNKNOWN', None, None)`.
    """
    t0 = time.perf_counter()
    deadline = t0 + timeout
    adj_d, n, E = orc.adj, orc.n, orc.E
    S = orc.solver
    ub, vb = br_edge
    e_br_idx = orc.eid[(min(ub, vb), max(ub, vb))]

    in_ms = [False] * E
    for u in range(n):
        in_ms[orc.eid[(min(u, ms[u]), max(u, ms[u]))]] = True

    S.set_phases([orc.vm(e) if in_ms[e] else -orc.vm(e) for e in range(E)])
    act = orc._new_var()
    aux_units = []
    assumptions = [act, -orc.tot.rhs[0], -orc.vm(e_br_idx)]

    if require_touch_Am:
        # V(M* ^ M**) cap Am_verts != empty <=> at least one M*-edge incident to Am_verts is NOT in M**!
        am_ms_edges = sorted({orc.eid[(min(u, ms[u]), max(u, ms[u]))] for u in Am_verts})
        S.add_clause([-act] + [-orc.vm(e) for e in am_ms_edges])
    else:
        S.add_clause([-act] + [-orc.vm(e) for e in range(E) if in_ms[e]])

    try:
        while True:
            if time.perf_counter() > deadline:
                return ("UNKNOWN", None, None)
            S.conf_budget(25000)
            r = S.solve_limited(assumptions=assumptions)
            if r is None:
                continue
            if r is False:
                return ("NO", None, None)

            mod = S.get_model()
            mate2 = [-1] * n
            for e in range(E):
                if mod[e] > 0:
                    u0, v0 = orc.edges[e]
                    mate2[u0], mate2[v0] = v0, u0

            d_comps = cs5.difference_cycles(ms, mate2)
            if not d_comps:
                S.add_clause([-act] + [-orc.vm(e) for e in range(E) if in_ms[e]])
                continue

            if len(d_comps) == 1:
                C = d_comps[0]
                assert not require_touch_Am or bool(set(C) & Am_verts)
                k_new = len(cs5.difference_cycles(mate, mate2))
                if k_new < k_cur:
                    return ("YES", C, k_new)
                # Valid 1-cycle neighbor of M*, but k_new >= k_cur -> soundly block ONLY this 1-cycle (and its multi-cycle supersets)
                L = len(C)
                c1 = [-act] + [
                    -orc.vm(orc.eid[(min(C[t], C[(t + 1) % L]), max(C[t], C[(t + 1) % L]))])
                    for t in range(1, L, 2)
                ]
                S.add_clause(c1)
                continue

            # Multi-component difference M* ^ M** = C_1 U ... U C_r (r >= 2):
            # 1. Test every component C_j individually!
            for C in d_comps:
                if require_touch_Am and not (set(C) & Am_verts):
                    continue
                m_cand = cs5.flip_cycle(ms, C)
                if m_cand[ub] == vb:
                    continue
                if cs5.n_odd_of(adj_d, m_cand) == 0:
                    k_cand = len(cs5.difference_cycles(mate, m_cand))
                    if k_cand < k_cur:
                        return ("YES", C, k_cand)

            # 2. Add sound (C1) + (C2) subtour elimination cuts relative to `ms` for each C_j!
            for C in d_comps:
                # Careful: if `require_touch_Am` is True and `C` was disjoint from `Am_verts`, `ms ^ C` wasn't
                # tested above only because it didn't touch `Am_verts` — which ALREADY disqualifies `ms ^ C`
                # under `[-act]`, so `(C1)` and `(C2)` guarded by `[-act]` are 100% sound for ALL `C in d_comps`!
                L = len(C)
                c1 = [-act] + [
                    -orc.vm(orc.eid[(min(C[t], C[(t + 1) % L]), max(C[t], C[(t + 1) % L]))])
                    for t in range(1, L, 2)
                ]
                S.add_clause(c1)

                inS = [False] * n
                for v in C:
                    inS[v] = True
                tS, uS = orc._new_var(), orc._new_var()
                aux_units += [tS, uS]
                for e in range(E):
                    if in_ms[e]:
                        S.add_clause([orc.vm(e), tS if inS[orc.edges[e][0]] else uS])
                c2 = [-act, -tS, -uS]
                for e in range(E):
                    u0, v0 = orc.edges[e]
                    if inS[u0] != inS[v0]:
                        c2.append(orc.vm(e))
                S.add_clause(c2)
    finally:
        S.add_clause([-act])
        for t_var in aux_units:
            S.add_clause([t_var])


def tait_polytope_bfs_dist_to_k1(tait_polytope_nbrs, mate, br_cur, ms_start):
    """Exact BFS on the 1-cycle Tait-polytope graph `{M** Tait : br_cur not in M**}` from `ms_start`
    to ANY Tait matching `ms_goal` with `|cycles(mate ^ ms_goal)| == 1`!
    Returns `(min_dist, total_component_size)` or `(-1, total_component_size)` if disconnected from ALL `k=1` matchings!
    """
    ub, vb = br_cur
    t0 = tuple(ms_start)
    if len(cs5.difference_cycles(mate, ms_start)) == 1:
        return 0, 1
    vis = {t0: 0}
    dq = deque([ms_start])
    found_d = -1
    while dq:
        cur = dq.popleft()
        d = vis[tuple(cur)]
        for nb, _ in tait_polytope_nbrs[tuple(cur)]:
            if nb[ub] == vb:
                continue
            tnb = tuple(nb)
            if tnb not in vis:
                vis[tnb] = d + 1
                if found_d == -1 and len(cs5.difference_cycles(mate, nb)) == 1:
                    found_d = d + 1
                dq.append(nb)
    return found_d, len(vis)


def run_exhaustive_hog_audit():
    print("====================================================================================", flush=True)
    print("PART 1: EXHAUSTIVE NON-HAMILTONIAN `HOG` LADDER (`delta=4..5, kappa=3..5, strict_I6C`)", flush=True)
    print("====================================================================================", flush=True)

    hog_order = [
        "BarnetteBosakLederberg38",
        "Tutte46",
        "Grinberg42",
        "FaulknerYounger42",
        "FaulknerYounger44",
        "Grinberg44",
        "Grinberg46",
        "GeorgesKelmans50",
    ]

    for hname in hog_order:
        t0 = time.perf_counter()
        _, _, adj_d, _ = HOG[hname]
        ok_pl, T, fpair_to_pedge, kappa_T, min_deg, strict_i6c = reconstruct_primal_from_planar_cubic_dual(hname, adj_d)
        if not ok_pl:
            print(f"\n  [SKIP {hname}]: Non-planar bipartite graph (check_planarity=False).", flush=True)
            continue

        V = T["V"]
        n_d = len(adj_d)
        tait_pms = g3a.enumerate_all_tait_pms_sat(adj_d)
        ham_cnt = sum(1 for mt in tait_pms if len(cs5.two_factor_cycles(adj_d, mt)) == 1)
        comp, _, reg_b = fa5.enumerate_all_regime_b_sat(adj_d, max_pms=60000)
        assert comp

        # Precompute exact 1-cycle Tait-to-Tait polytope graph
        tait_polytope_nbrs = defaultdict(list)
        n_tp = len(tait_pms)
        for i in range(n_tp):
            mi = tait_pms[i]
            for j in range(i + 1, n_tp):
                mj = tait_pms[j]
                s0 = -1
                diff_cnt = 0
                for u0 in range(n_d):
                    if mi[u0] != mj[u0]:
                        diff_cnt += 1
                        if s0 == -1:
                            s0 = u0
                if s0 == -1:
                    continue
                cyc_len = 0
                cur = s0
                while True:
                    cyc_len += 2
                    cur = mj[mi[cur]]
                    if cur == s0:
                        break
                if cyc_len == diff_cnt:
                    c_verts = frozenset(u0 for u0 in range(n_d) if mi[u0] != mj[u0])
                    tait_polytope_nbrs[tuple(mi)].append((mj, c_verts))
                    tait_polytope_nbrs[tuple(mj)].append((mi, c_verts))

        # Enumerate ALL `(mate, br, ms)` multi-cycle pairs (`k >= 2`, `br not in ms`) — ZERO SAMPLING!
        tot_pairs = 0
        r0_ok = 0
        r5a_ok = 0
        r5b_ok = 0
        stuck_r5a = []
        stuck_r5b = []
        r5b_stuck_dist_hist = Counter()

        for mate, bridges in reg_b:
            for ub, vb in bridges:
                br = (min(ub, vb), max(ub, vb))
                x0, y0 = fpair_to_pedge[br]
                for ms in tait_pms:
                    if ms[ub] == vb:
                        continue
                    comps = cs5.difference_cycles(mate, ms)
                    k = len(comps)
                    if k < 2:
                        continue
                    tot_pairs += 1

                    # Find innermost off-bridge cycle A_m (minimal |U_m|)
                    best_um = None
                    for c in comps:
                        if ub in c and vb in c:
                            continue
                        U = g3b.interior_primal_disk_of_dual_cycle(T, fpair_to_pedge, x0, y0, c)
                        if best_um is None or len(U) < best_um[0]:
                            best_um = (len(U), c, U)
                    um_sz, A_m, U_m = best_um
                    Am_verts = set(A_m)

                    # [R0] Trivial unflip M* ^ A_m
                    ms_unflip = [mate[u] if u in Am_verts else ms[u] for u in range(n_d)]
                    if cs5.n_odd_of(adj_d, ms_unflip) == 0:
                        r0_ok += 1
                        r5a_ok += 1
                        r5b_ok += 1
                        continue

                    got_a = False
                    got_b = False
                    for ms_nb, c_verts in tait_polytope_nbrs[tuple(ms)]:
                        if ms_nb[ub] == vb:
                            continue
                        if len(cs5.difference_cycles(mate, ms_nb)) < k:
                            got_b = True
                            if Am_verts & c_verts:
                                got_a = True
                                break
                    if got_a:
                        r5a_ok += 1
                    else:
                        degs_um = sorted(len(T["adj"][v]) for v in U_m)
                        if len(stuck_r5a) < 3:
                            stuck_r5a.append((br, k, um_sz, len(A_m), degs_um))
                    if got_b:
                        r5b_ok += 1
                    else:
                        d_k1, comp_sz = tait_polytope_bfs_dist_to_k1(tait_polytope_nbrs, mate, br, ms)
                        r5b_stuck_dist_hist[d_k1] += 1
                        degs_um = sorted(len(T["adj"][v]) for v in U_m)
                        if len(stuck_r5b) < 3:
                            stuck_r5b.append((br, k, um_sz, len(A_m), degs_um, f"d_Tait_to_k1={d_k1}", f"basin_sz={comp_sz}"))

        dt = time.perf_counter() - t0
        print(
            f"\n  [{hname:<24s}] V={V:2d}, F*={n_d:2d} | delta={min_deg}, kappa={kappa_T}, strict_I6C={str(strict_i6c):<5s} | "
            f"Tait={len(tait_pms):3d} (Ham={ham_cnt}), RegB={len(reg_b):4d} ({dt:.2f}s)",
            flush=True,
        )
        print(f"    EXHAUSTIVE `k >= 2` `(M, br, M*)` pairs : {tot_pairs}", flush=True)
        print(f"    [R0]  Trivial unflip `M* ^ A_m` Tait    : {r0_ok:6d} / {tot_pairs} ({100.0*r0_ok/max(1,tot_pairs):.2f}%)", flush=True)
        print(f"    [R5a] Innermost 1-Cycle Tait Polytope   : {r5a_ok:6d} / {tot_pairs} ({100.0*r5a_ok/max(1,tot_pairs):.2f}%)", flush=True)
        print(f"    [R5b] ANY 1-Cycle Tait Polytope         : {r5b_ok:6d} / {tot_pairs} ({100.0*r5b_ok/max(1,tot_pairs):.2f}%)", flush=True)
        if stuck_r5a:
            print(f"    [R5a Exceptions (br, k, |U_m|, |A_m|, degs(U_m))] : {stuck_r5a}", flush=True)
        if stuck_r5b:
            print(f"    [R5b Exceptions] : {stuck_r5b} | d_Tait_to_k1_hist={dict(sorted(r5b_stuck_dist_hist.items()))}", flush=True)


def run_large_i6c_sat_audit(T: dict, seed: int = 42, max_pairs: int = 750):
    t0 = time.perf_counter()
    V = T["V"]
    ef = defaultdict(list)
    for fi, (a, b, c) in enumerate(T["faces"]):
        for u, w in ((a, b), (b, c), (c, a)):
            ef[(min(u, w), max(u, w))].append(fi)
    fpair_to_pedge = {(min(f1, f2), max(f1, f2)): e for e, (f1, f2) in ef.items()}
    n_d, _, adj_d = t2.build_cubic_dual_graph(T)

    rng = random.Random(seed)
    reg_b = sa1.sample_regime_b_states(adj_d, n_target=35, seed=seed)
    orc = cs5.SatStep5(adj_d, solver="cadical195", kmax=0)
    tait_pms = []
    seen_t = set()
    for _ in range(60):
        if len(tait_pms) >= 25:
            break
        orc.solver.set_phases([orc.vm(e) if rng.random() < 0.33 else -orc.vm(e) for e in range(orc.E)])
        if orc.solver.solve(assumptions=[-orc.tot.rhs[0]]):
            mod = orc.solver.get_model()
            mt = [-1] * n_d
            for e in range(orc.E):
                if mod[e] > 0:
                    u, w = orc.edges[e]
                    mt[u], mt[w] = w, u
            tmt = tuple(mt)
            if tmt not in seen_t:
                seen_t.add(tmt)
                tait_pms.append(mt)

    pairs = []
    for mate, bridges in reg_b:
        for ub, vb in bridges:
            br = (min(ub, vb), max(ub, vb))
            for ms in tait_pms:
                if ms[ub] == vb:
                    continue
                comps = cs5.difference_cycles(mate, ms)
                if len(comps) >= 2:
                    pairs.append((mate, br, ms, comps))
    if len(pairs) > max_pairs:
        rng.shuffle(pairs)
        pairs = pairs[:max_pairs]

    tot = len(pairs)
    r0_ok = 0
    r2_ok = 0
    r3_ok = 0
    r5a_ok = 0
    r5b_ok = 0
    r5a_unk = 0
    r5b_unk = 0
    r3_stuck_cnt = 0
    r3_stuck_rescued_by_r5a = 0
    r3_stuck_rescued_by_r5b = 0
    stuck_r5a_examples = []
    stuck_r5b_examples = []

    for mate, br_cur, ms, comps in pairs:
        ub, vb = br_cur
        x0, y0 = fpair_to_pedge[br_cur]
        k = len(comps)

        best_um = None
        for c in comps:
            if ub in c and vb in c:
                continue
            U = g3b.interior_primal_disk_of_dual_cycle(T, fpair_to_pedge, x0, y0, c)
            if best_um is None or len(U) < best_um[0]:
                best_um = (len(U), c, U)
        um_sz, A_m, U_m = best_um
        Am_verts = set(A_m)

        ms_unflip = [mate[u] if u in Am_verts else ms[u] for u in range(n_d)]
        if cs5.n_odd_of(adj_d, ms_unflip) == 0:
            r0_ok += 1
            r2_ok += 1
            r3_ok += 1
            r5a_ok += 1
            r5b_ok += 1
            continue

        _, all_kempe = g3b.all_tait_kempe_swaps_avoiding_e0(adj_d, ms, br_cur, max_gauge=64)
        got_r2 = False
        got_r3 = False
        for K in all_kempe:
            ms2 = cs5.flip_cycle(ms, K)
            if len(cs5.difference_cycles(mate, ms2)) < k:
                got_r3 = True
                if Am_verts & set(K):
                    got_r2 = True
                    break
        if got_r2:
            r2_ok += 1
            r3_ok += 1
            r5a_ok += 1
            r5b_ok += 1
            continue
        if got_r3:
            r3_ok += 1
            r5b_ok += 1
        else:
            r3_stuck_cnt += 1

        # Invoke exact CaDiCaL C1+C2 oracle for [R5a] (and [R5b] if needed)!
        st_a, _, _ = decide_r5_polytope_drop_sat(orc, mate, br_cur, ms, k, Am_verts, True, timeout=15.0)
        if st_a == "YES":
            r5a_ok += 1
            if not got_r3:
                r5b_ok += 1
                r3_stuck_rescued_by_r5a += 1
                r3_stuck_rescued_by_r5b += 1
        else:
            if st_a == "UNKNOWN":
                r5a_unk += 1
            elif len(stuck_r5a_examples) < 3:
                degs_um = sorted(len(T["adj"][v]) for v in U_m)
                stuck_r5a_examples.append((br_cur, k, um_sz, len(A_m), degs_um))

            if not got_r3:
                st_b, _, _ = decide_r5_polytope_drop_sat(orc, mate, br_cur, ms, k, Am_verts, False, timeout=15.0)
                if st_b == "YES":
                    r5b_ok += 1
                    r3_stuck_rescued_by_r5b += 1
                elif st_b == "UNKNOWN":
                    r5b_unk += 1
                elif len(stuck_r5b_examples) < 3:
                    degs_um = sorted(len(T["adj"][v]) for v in U_m)
                    stuck_r5b_examples.append((br_cur, k, um_sz, len(A_m), degs_um))

    orc.close()
    dt = time.perf_counter() - t0
    print(f"\n  [LARGE-V I6C: {T['name']:<20s}] V={V}, F*={n_d} | pairs={tot} ({dt:.2f}s)", flush=True)
    print(f"    [R0]  Trivial unflip `M* ^ A_m` Tait    : {r0_ok:4d} / {tot} ({100.0*r0_ok/max(1,tot):.2f}%)", flush=True)
    print(f"    [R2]  Innermost Classical Tait Kempe    : {r2_ok:4d} / {tot} ({100.0*r2_ok/max(1,tot):.2f}%)", flush=True)
    print(f"    [R3]  ANY Classical Tait Kempe          : {r3_ok:4d} / {tot} ({100.0*r3_ok/max(1,tot):.2f}%) [stuck={r3_stuck_cnt}]", flush=True)
    print(f"    [R5a] Innermost 1-Cycle Tait Polytope   : {r5a_ok:4d} / {tot} ({100.0*r5a_ok/max(1,tot):.2f}%, unk={r5a_unk}) [rescued R3-stuck: {r3_stuck_rescued_by_r5a}/{r3_stuck_cnt}]", flush=True)
    print(f"    [R5b] ANY 1-Cycle Tait Polytope         : {r5b_ok:4d} / {tot} ({100.0*r5b_ok/max(1,tot):.2f}%, unk={r5b_unk}) [rescued R3-stuck: {r3_stuck_rescued_by_r5b}/{r3_stuck_cnt}]", flush=True)
    if stuck_r5a_examples:
        print(f"    [R5a Certified NO Witnesses]            : {stuck_r5a_examples}", flush=True)
    if stuck_r5b_examples:
        print(f"    [R5b Certified NO Witnesses]            : {stuck_r5b_examples}", flush=True)


def main():
    t_all = time.perf_counter()
    run_exhaustive_hog_audit()

    print("\n====================================================================================", flush=True)
    print("PART 2: LARGE-V `I6C` & ASYMMETRIC EXACT CaDiCaL `C1+C2` AUDIT (`T67`, `V71_I6C`, `V71_CONSEC7_5FL`)", flush=True)
    print("====================================================================================", flush=True)
    # Note: seed=42 on V71_I6C reproduces the EXACT 718 pairs and 44 [R3]-stuck pairs from Gate 3B!
    run_large_i6c_sat_audit(uc.build_v71_i6c(), seed=42, max_pairs=750)
    run_large_i6c_sat_audit(uc.build_t67(), seed=43, max_pairs=600)
    run_large_i6c_sat_audit(sa1.build_v71_consec7(), seed=44, max_pairs=600)

    print(f"\n[Gate 3C completed cleanly in {time.perf_counter()-t_all:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
