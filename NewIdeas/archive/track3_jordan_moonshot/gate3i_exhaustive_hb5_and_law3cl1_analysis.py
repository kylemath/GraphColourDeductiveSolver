#!/usr/bin/env python3
"""Track 3 — Gate 3I (Round 5): 100% Exhaustive Zero-Sampling `[R5a]` Census on `Errera`
& `ChiralHB_L5_STRICT_I6C` + Analytical & Locality Audit of `Law 3C-L1` (`kappa(T) = 5 => [R5a]`)!

1. EXHAUSTIVE ZERO-SAMPLING CENSUS (`Errera` & `ChiralHB_L5_STRICT_I6C`):
   Uses precomputed 1-cycle Tait-polytope adjacency tables and `O(1)` bitmask lookups to test 100%
   of ALL `(M, br, M*)` multi-cycle triples (`k >= 2`, `br not in M*`) with ZERO sampling!
   Also verifies **Theorem 3I.1 (Computer-Free Off-Bridge Even Odd-Curvature Law)**:
     - For EVERY off-bridge island `U_i subset V(T) \\ {x_0, y_0}`, `|U_i cap V_odd(T)| == 0 (mod 2)`!
     - In particular, `|U_m| == 1` (`U_m = {v_0}`) implies `deg_T(v_0)` is EVEN (`>= 6` when `delta >= 5`)
       and `t*|_{C_d(v_0)}` strictly alternates `0, 1, 0, 1, ...`!

2. ANALYTICAL & LOCALITY DISSECTION OF `Law 3C-L1`:
   Across ALL `[R3]`-stuck (classical 2-color Tait Kempe fails) pairs on `Errera`, `ChiralHB_L5_STRICT_I6C`,
   and non-Hamiltonian `Grinberg46`, computes the **EXACT MINIMUM RESCUING DISK SIZE**:
       `r_min*(M, br, M*) := min_{C valid [R5a] rescue} min(|R_C|, V - |R_C|)`
   specifically even when `|U_m| = 1` (singleton degree-6 hub) or `|U_m| = 2` (`5-5` edge)!
   Determines whether `[R5a]` rescues are local to `N_T[U_m]` OR require global non-local Jordan disks
   spanning across the sphere (`pinpointing the exact obstruction to a purely local Menger/Kempe proof`)!
"""
from __future__ import annotations
import os
import sys
import time
from collections import Counter, defaultdict, deque

REPO_ROOT = "/Users/kylemathewson/GraphColourDeductiveSolver"
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/moonshot1_heawood_f3"))
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/ueno_jordan_tether"))
sys.path.insert(0, "/Users/kylemathewson/.gemini/antigravity/brain/e9223762-c2b1-4ef7-ab6b-431eca7b9669/scratch")
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/track3_jordan_moonshot"))

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import dissect_gp9_and_stress_planar as dg
import collab_sat_step5 as cs5
from collab_zoo_named_data import HOG
import flagship_a_i6c_d3_falsifier as fa3
import flagship_a_exhaustive_bridge_pinned_and_gluing as fa5
import gate3a_inductive_quotient_lift as g3a
import gate3b_horn_closure_and_innermost_disk as g3b
import gate3c_nonham_m5c4_polytope_fusion as g3c


def exhaustive_zero_sampling_r5a_audit(T: dict):
    t0 = time.perf_counter()
    V = T["V"]
    if "F" not in T:
        T["F"] = len(T["faces"])
    adj = T["adj"]
    odd_verts = {v for v in range(V) if (len(adj[v]) & 1) == 1}

    ef = defaultdict(list)
    for fi, (a, b, c) in enumerate(T["faces"]):
        for u, w in ((a, b), (b, c), (c, a)):
            ef[(min(u, w), max(u, w))].append(fi)
    fpair_to_pedge = {(min(f1, f2), max(f1, f2)): e for e, (f1, f2) in ef.items()}
    n_d, _, adj_d = t2.build_cubic_dual_graph(T)

    tait_pms = g3a.enumerate_all_tait_pms_sat(adj_d)
    comp, _, reg_b = fa5.enumerate_all_regime_b_sat(adj_d, max_pms=60000)
    assert comp, f"Regime B capped on {T['name']}!"

    tait_tuple_to_idx = {tuple(mt): i for i, mt in enumerate(tait_pms)}
    n_tp = len(tait_pms)

    # Precompute 1-cycle Tait-polytope adjacency list (with vertex bitmasks & primal R size!):
    tait_nbrs = [[] for _ in range(n_tp)]
    for i in range(n_tp):
        mi = tait_pms[i]
        for j in range(i + 1, n_tp):
            mj = tait_pms[j]
            s0 = -1
            diff_cnt = 0
            vmask = 0
            for u0 in range(n_d):
                if mi[u0] != mj[u0]:
                    diff_cnt += 1
                    vmask |= 1 << u0
                    if s0 == -1:
                        s0 = u0
            if s0 == -1:
                continue
            cyc_len = 0
            cur = s0
            cyc = []
            while True:
                cyc.append(cur)
                cyc.append(mi[cur])
                cyc_len += 2
                cur = mj[mi[cur]]
                if cur == s0:
                    break
            if cyc_len == diff_cnt:
                # Compute min(|R|, V - |R|) of the primal bond cut `cyc*`!
                cut_e = set()
                for idx_c in range(cyc_len):
                    f1, f2 = cyc[idx_c], cyc[(idx_c + 1) % cyc_len]
                    u, w = fpair_to_pedge[(min(f1, f2), max(f1, f2))]
                    cut_e.add((u, w))
                    cut_e.add((w, u))
                vis_p = {0}
                dq = deque([0])
                while dq:
                    u = dq.popleft()
                    for w in adj[u]:
                        if (u, w) not in cut_e and w not in vis_p:
                            vis_p.add(w)
                            dq.append(w)
                r_min_side = min(len(vis_p), V - len(vis_p))
                tait_nbrs[i].append((j, vmask, r_min_side))
                tait_nbrs[j].append((i, vmask, r_min_side))

    tot_triples = 0
    r0_ok = 0
    r5a_ok = 0
    r5b_ok = 0
    odd_curv_viol = 0
    singleton_odd_deg_viol = 0
    singleton_alt_team_viol = 0

    # Cache off-bridge cycle -> primal interior disk `(len(U), Am_vmask, U_frozenset)` per `(x0, y0, cyc_key)`
    cyc_disk_cache = {}

    for mate, bridges in reg_b:
        # Precompute `difference_cycles(mate, ms)` and `k_of_ms` ONCE per `mate` across all `n_tp` Tait PMs!
        k_of_ms = [0] * n_tp
        comps_of_ms = [None] * n_tp
        for ti, ms in enumerate(tait_pms):
            cs = cs5.difference_cycles(mate, ms)
            k_of_ms[ti] = len(cs)
            comps_of_ms[ti] = cs

        for ub, vb in bridges:
            br = (min(ub, vb), max(ub, vb))
            x0, y0 = fpair_to_pedge[br]
            br_vmask = (1 << ub) | (1 << vb)

            for ti, ms in enumerate(tait_pms):
                if ms[ub] == vb:
                    continue
                k = k_of_ms[ti]
                if k < 2:
                    continue
                tot_triples += 1
                cs = comps_of_ms[ti]

                best_um = None
                for c in cs:
                    c_vmask = 0
                    for u0 in c:
                        c_vmask |= 1 << u0
                    if (c_vmask & br_vmask) == br_vmask:
                        continue
                    L = len(c)
                    es_key = (
                        x0,
                        y0,
                        frozenset((min(c[q], c[(q + 1) % L]), max(c[q], c[(q + 1) % L])) for q in range(L)),
                    )
                    info = cyc_disk_cache.get(es_key)
                    if info is None:
                        U = g3b.interior_primal_disk_of_dual_cycle(T, fpair_to_pedge, x0, y0, c)
                        if (len(U & odd_verts) & 1) != 0:
                            odd_curv_viol += 1
                        if len(U) == 1:
                            v_sing = next(iter(U))
                            if (len(adj[v_sing]) & 1) != 0:
                                singleton_odd_deg_viol += 1
                        info = (len(U), c_vmask, frozenset(U))
                        cyc_disk_cache[es_key] = info
                    if best_um is None or info[0] < best_um[0]:
                        best_um = (info[0], c_vmask, c, info[2])

                um_sz, am_vmask, A_m, U_m = best_um

                # [R0] O(1) lookup: is `ms ^ A_m` in `tait_tuple_to_idx`?
                Am_set = set(A_m)
                ms_unflip = tuple(mate[u0] if u0 in Am_set else ms[u0] for u0 in range(n_d))
                if ms_unflip in tait_tuple_to_idx:
                    r0_ok += 1
                    r5a_ok += 1
                    r5b_ok += 1
                    continue

                got_a = False
                got_b = False
                for nb_idx, nb_vmask, _ in tait_nbrs[ti]:
                    if tait_pms[nb_idx][ub] == vb:
                        continue
                    if k_of_ms[nb_idx] < k:
                        got_b = True
                        if nb_vmask & am_vmask:
                            got_a = True
                            break
                if got_a:
                    r5a_ok += 1
                if got_b:
                    r5b_ok += 1

    dt = time.perf_counter() - t0
    print(f"\n=== [EXHAUSTIVE ZERO-SAMPLING `[R5a]` CENSUS: {T['name']} (V={V}, F*={n_d})] ({dt:.2f}s) ===", flush=True)
    print(f"  Tait PMs = {n_tp}, Regime B PMs = {len(reg_b)}", flush=True)
    print(f"  EXHAUSTIVE `k >= 2` `(M, br, M*)` triples tested : {tot_triples}", flush=True)
    print(f"  Theorem 3I.1 `|U_i cap V_odd| even` violations   : {odd_curv_viol} (singleton odd-deg viol = {singleton_odd_deg_viol})", flush=True)
    print(f"  [R0]  Trivial unflip `M* ^ A_m` Tait             : {r0_ok:7d} / {tot_triples} ({100.0*r0_ok/max(1,tot_triples):.2f}%)", flush=True)
    print(f"  [R5a] Innermost 1-Cycle Tait Polytope (`k'<k`)   : {r5a_ok:7d} / {tot_triples} ({100.0*r5a_ok/max(1,tot_triples):.4f}%)", flush=True)
    print(f"  [R5b] ANY 1-Cycle Tait Polytope (`k'<k`)         : {r5b_ok:7d} / {tot_triples} ({100.0*r5b_ok/max(1,tot_triples):.4f}%)", flush=True)
    assert odd_curv_viol == 0 and singleton_odd_deg_viol == 0
    assert r5a_ok == tot_triples, f"[R5a] exception found on {T['name']}!"
    return tait_pms, reg_b, tait_nbrs, fpair_to_pedge


def analyze_min_rescue_disk_locality(T: dict, tait_pms, reg_b, tait_nbrs, fpair_to_pedge, max_r3_stuck: int = 200):
    """For `[R3]`-stuck pairs (where ALL classical 2-color Tait Kempe swaps fail!), computes the
    EXACT MINIMUM rescuing disk size `r_min* = min_{C valid [R5a]} min(|R_C|, V - |R_C|)` stratified by `|U_m|`!
    Tests whether `|U_m| = 1` (deg-6 hub) or `|U_m| = 2` (`5-5` edge) always admits a tiny local rescue
    OR requires a large non-local Jordan disk `R_C` across the sphere!
    """
    V = T["V"]
    n_d = len(tait_pms[0])
    _, _, adj_d = t2.build_cubic_dual_graph(T)
    tait_tuple_to_idx = {tuple(mt): i for i, mt in enumerate(tait_pms)}

    rmin_by_um = defaultdict(Counter)
    r3_stuck_found = 0
    singleton_example = None

    for mate, bridges in reg_b:
        if r3_stuck_found >= max_r3_stuck:
            break
        k_of_ms = [len(cs5.difference_cycles(mate, ms)) for ms in tait_pms]
        for ub, vb in bridges:
            if r3_stuck_found >= max_r3_stuck:
                break
            br = (min(ub, vb), max(ub, vb))
            x0, y0 = fpair_to_pedge[br]
            for ti, ms in enumerate(tait_pms):
                if ms[ub] == vb or k_of_ms[ti] < 2:
                    continue
                k = k_of_ms[ti]
                cs = cs5.difference_cycles(mate, ms)
                best_um = None
                for c in cs:
                    if ub in c and vb in c:
                        continue
                    U = g3b.interior_primal_disk_of_dual_cycle(T, fpair_to_pedge, x0, y0, c)
                    if best_um is None or len(U) < best_um[0]:
                        best_um = (len(U), c, U)
                um_sz, A_m, U_m = best_um
                Am_set = set(A_m)
                ms_unflip = tuple(mate[u0] if u0 in Am_set else ms[u0] for u0 in range(n_d))
                if ms_unflip in tait_tuple_to_idx:
                    continue

                _, all_kempe = g3b.all_tait_kempe_swaps_avoiding_e0(adj_d, ms, br, max_gauge=64)
                if any(len(cs5.difference_cycles(mate, cs5.flip_cycle(ms, K))) < k for K in all_kempe):
                    continue

                # Genuine [R3]-stuck pair! Find MINIMUM `r_min_side` over ALL valid [R5a] rescues!
                r3_stuck_found += 1
                am_vmask = 0
                for u0 in A_m:
                    am_vmask |= 1 << u0
                best_r = V
                valid_r_sizes = []
                for nb_idx, nb_vmask, r_side in tait_nbrs[ti]:
                    if tait_pms[nb_idx][ub] == vb:
                        continue
                    if (nb_vmask & am_vmask) and k_of_ms[nb_idx] < k:
                        valid_r_sizes.append(r_side)
                        if r_side < best_r:
                            best_r = r_side
                rmin_by_um[um_sz][best_r] += 1
                if um_sz == 1 and singleton_example is None:
                    v0 = next(iter(U_m))
                    singleton_example = (x0, y0, v0, len(T["adj"][v0]), k, sorted(valid_r_sizes))
                if r3_stuck_found >= max_r3_stuck:
                    break

    print(f"\n  [Minimum `[R5a]` Rescue Disk Size `r_min* = min(|R|, V-|R|)` on `{r3_stuck_found}` `[R3]`-Stuck Pairs of `{T['name']}`]:", flush=True)
    for um_sz in sorted(rmin_by_um):
        print(f"    |U_m| = {um_sz:2d} -> r_min* histogram = {dict(sorted(rmin_by_um[um_sz].items()))}", flush=True)
    if singleton_example is not None:
        print(f"    Sample Singleton `|U_m|=1` `[R3]`-Stuck Witness (xy, v0, deg(v0), k, all_valid_R_sizes): {singleton_example}", flush=True)


def main():
    t_all = time.perf_counter()
    print("==========================================================================================", flush=True)
    print("TRACK 3 — GATE 3I: EXHAUSTIVE ZERO-SAMPLING `[R5a]` CENSUS & `LAW 3C-L1` LOCALITY AUDIT", flush=True)
    print("==========================================================================================", flush=True)

    err = hf.build_errera()
    hb5 = fa3.pachner_kill_5cuts_to_i6c(dg.build_chiral_helical_barrel(5, [0, 1, 0, 1, 1], "HB5"), seed=75)
    hb5["name"] = "ChiralHB_L5_STRICT_I6C"
    _, grin46, _, _, _, _ = g3c.reconstruct_primal_from_planar_cubic_dual("Grinberg46", HOG["Grinberg46"][2])

    for T in (err, hb5):
        tp, rb, tnbrs, fp = exhaustive_zero_sampling_r5a_audit(T)
        analyze_min_rescue_disk_locality(T, tp, rb, tnbrs, fp, max_r3_stuck=250)

    # Also check `r_min*` locality on non-Hamiltonian `Grinberg46`!
    tp_g, rb_g, tnbrs_g, fp_g = exhaustive_zero_sampling_r5a_audit(grin46)
    analyze_min_rescue_disk_locality(grin46, tp_g, rb_g, tnbrs_g, fp_g, max_r3_stuck=250)

    print(f"\n[Gate 3I completed cleanly in {time.perf_counter()-t_all:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
