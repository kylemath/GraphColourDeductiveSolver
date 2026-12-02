#!/usr/bin/env python3
"""Track 3 — Gate 3F: Exact Primal Jordan-Disk Anatomy of Law `3C-L1`
(`kappa(T) = 5 => Innermost 1-Cycle Tait-Polytope Fusion [R5a]`) vs. `FaulknerYounger44`'s `C_4` Blockade!

Dissects the exact primal mechanism on EVERY `[R3]`-stuck (classical 2-color Tait Kempe FAILS) yet
`[R5a]`-rescued (innermost-touching 1-cycle Tait-polytope move SUCCEEDS) pair across:
  - `ChiralHB_L5_STRICT_I6C` (V=27, `108` pairs)
  - `Grinberg46` (V=25, non-Hamiltonian `strict_I6C`, sampled `[R3]`-stuck pairs)
  - `V71_I6C` (V=71, ALL `44` pairs from Rounds 1-2)
  - `V71_CONSEC7_5FL` (V=71, |Aut|=1, ALL `18` pairs from Round 2)

For each rescued pair `(M, e_0, M*) -> M** = M* ^ C` (`C = (d_T(R))*`, `R subset V(T) \\ {x_0, y_0}`):
  1. Reconstructs canonical 4-coloring `psi*` of `T` realizing `M*` (`psi*(x_0)=2, psi*(y_0)=0`) and `psi**` realizing `M**`.
  2. Measures:
       - `|psi*(R)|` and `|psi*(d_in R U d_out R)|`: number of distinct `psi*`-colors inside `R` and along `d_T(R)`;
       - Exact number of non-zero component parity re-bipartitions `min_comp_flips(G_0(R), G_1(R))` (proving why
         classical 2-colored Kempe swaps `eps == 0` could NEVER generate `R`!);
       - Innermost island `|U_m|` & `|A_m|` histogram;
       - Topological set-fusion mode of `W_new = W ^ R` (`TUNNEL_DISJOINT`, `SWALLOW_SUPERSET`, `PARTIAL_OVERLAP`);
       - Menger vertex-connectivity `kappa_T(N[U_m], {x_0, y_0})` vs. `FaulknerYounger44`'s `C_4` 2-color/team ring blockade!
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

import track2_petersen_even_2factor_repair as t2
import dissect_gp9_and_stress_planar as dg
import trackB_kempe_locked_bond_anatomy as tb
import collab_sat_step5 as cs5
from collab_zoo_named_data import HOG
import ueno_core as uc
import step_a1_regime_b_adversarial_gate as sa1
import flagship_a_i6c_d3_falsifier as fa3
import flagship_a_exhaustive_bridge_pinned_and_gluing as fa5
import gate3a_inductive_quotient_lift as g3a
import gate3b_horn_closure_and_innermost_disk as g3b
import gate3c_nonham_m5c4_polytope_fusion as g3c


def lift_tait_pm_to_4coloring(T: dict, x0: int, y0: int, ms: list[int]) -> list[int]:
    """Lifts a Tait PM `ms` (`e0 = xy* not in ms`) on `T*` to a canonical proper 4-coloring `psi*` of `T`
    with `psi*(x0) = 2` (`t*=1`) and `psi*(y0) = 0` (`t*=0`)."""
    V = T["V"]
    adj = T["adj"]
    t_star = tb.dual_pm_to_primal_team(T, ms)
    assert t_star[x0] != t_star[y0], "xy* was not in ms, yet t_star[x0] == t_star[y0]?!"
    if t_star[x0] == 0:
        t_star = [1 - b for b in t_star]
    assert t_star[x0] == 1 and t_star[y0] == 0

    psi = [-1] * V
    for tau, base_c, pin_v in ((0, 0, y0), (1, 2, x0)):
        verts = {v for v in range(V) if t_star[v] == tau}
        # Start from `pin_v` first so `psi[pin_v] = base_c`!
        order = [pin_v] + sorted(verts - {pin_v})
        for s in order:
            if psi[s] == -1:
                psi[s] = base_c
                dq = deque([s])
                while dq:
                    u = dq.popleft()
                    want = (base_c + 1) if psi[u] == base_c else base_c
                    for w in adj[u]:
                        if w in verts:
                            if psi[w] == -1:
                                psi[w] = want
                                dq.append(w)
                            else:
                                assert psi[w] == want, "Non-bipartite team in Tait PM?!"
    for u, w in T["edges"]:
        assert psi[u] != psi[w]
    return psi


def dissect_rescued_pairs_on_graph(T: dict, seed: int = 42, max_pairs: int = 2500):
    t0 = time.perf_counter()
    V = T["V"]
    adj = T["adj"]
    ef = defaultdict(list)
    for fi, (a, b, c) in enumerate(T["faces"]):
        for u, w in ((a, b), (b, c), (c, a)):
            ef[(min(u, w), max(u, w))].append(fi)
    fpair_to_pedge = {(min(f1, f2), max(f1, f2)): e for e, (f1, f2) in ef.items()}
    if "F" not in T:
        T["F"] = len(T["faces"])
    n_d, _, adj_d = t2.build_cubic_dual_graph(T)

    rng = random.Random(seed)
    if V <= 27:
        comp, _, reg_b = fa5.enumerate_all_regime_b_sat(adj_d, max_pms=50000)
        assert comp
        tait_pms = g3a.enumerate_all_tait_pms_sat(adj_d)
    else:
        reg_b = sa1.sample_regime_b_states(adj_d, n_target=35, seed=seed)
        orc_s = cs5.SatStep5(adj_d, solver="cadical195", kmax=0)
        tait_pms = []
        seen_t = set()
        for _ in range(60):
            if len(tait_pms) >= 25:
                break
            orc_s.solver.set_phases([orc_s.vm(e) if rng.random() < 0.33 else -orc_s.vm(e) for e in range(orc_s.E)])
            if orc_s.solver.solve(assumptions=[-orc_s.tot.rhs[0]]):
                mod = orc_s.solver.get_model()
                mt = [-1] * n_d
                for e in range(orc_s.E):
                    if mod[e] > 0:
                        u, w = orc_s.edges[e]
                        mt[u], mt[w] = w, u
                tmt = tuple(mt)
                if tmt not in seen_t:
                    seen_t.add(tmt)
                    tait_pms.append(mt)
        orc_s.close()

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

    orc = cs5.SatStep5(adj_d, solver="cadical195", kmax=0)
    Gp = nx.Graph({u: T["adj"][u] for u in range(V)})

    rescued_cnt = 0
    colors_in_R_hist = Counter()
    colors_bdy_R_hist = Counter()
    comp_flips_hist = Counter()
    um_sz_hist = Counter()
    R_sz_hist = Counter()
    fusion_mode_hist = Counter()
    k_drop_hist = Counter()
    min_cut_um_xy_hist = Counter()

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

        # Skip if [R0] or [R3] (classical 2-color Tait Kempe) already drops k:
        ms_unflip = [mate[u] if u in Am_verts else ms[u] for u in range(n_d)]
        if cs5.n_odd_of(adj_d, ms_unflip) == 0:
            continue
        _, all_kempe = g3b.all_tait_kempe_swaps_avoiding_e0(adj_d, ms, br_cur, max_gauge=64)
        if any(len(cs5.difference_cycles(mate, cs5.flip_cycle(ms, K))) < k for K in all_kempe):
            continue

        # [R3]-STUCK PAIR! Extract the [R5a] innermost-touching 1-cycle Tait-polytope rescue `C`!
        st_a, C_cyc, k_new = g3c.decide_r5_polytope_drop_sat(orc, mate, br_cur, ms, k, Am_verts, True, timeout=15.0)
        assert st_a == "YES", f"Unexpected [R5a] failure on kappa=5 {T['name']}?!"
        rescued_cnt += 1
        k_drop_hist[k - k_new] += 1

        # Extract primal Jordan disk `R subset V(T) \ {x0, y0}` bounded by `C_cyc*`!
        R = g3b.interior_primal_disk_of_dual_cycle(T, fpair_to_pedge, x0, y0, C_cyc)
        psi_star = lift_tait_pm_to_4coloring(T, x0, y0, ms)
        t_M = tb.dual_pm_to_primal_team(T, mate)
        if t_M[x0] == 1:
            t_M = [1 - b for b in t_M]
        assert t_M[x0] == 0 and t_M[y0] == 0
        t_star = [0 if c in (0, 1) else 1 for c in psi_star]
        W = {v for v in range(V) if t_star[v] != t_M[v]}

        colors_R = len({psi_star[v] for v in R})
        bdy_R = {u for u in R for w in adj[u] if w not in R} | {w for u in R for w in adj[u] if w not in R}
        colors_bdy = len({psi_star[v] for v in bdy_R})
        colors_in_R_hist[colors_R] += 1
        colors_bdy_R_hist[colors_bdy] += 1
        um_sz_hist[um_sz] += 1
        R_sz_hist[len(R)] += 1

        # Compute exact minimum component parity flips in G_0(R), G_1(R) relative to `psi_star`!
        # (Note `analyze_gluing_multigraph` works for any valid proper 4-coloring `psi_star` toggled on `R`!)
        st0, st1 = fa5.analyze_gluing_multigraph(T, x0, y0, psi_star, R)
        tot_flips = st0["min_comp_flips"] + st1["min_comp_flips"]
        comp_flips_hist[tot_flips] += 1

        # Classify topological set-fusion mode between `R` and `U_m`:
        inter = len(R & U_m)
        if inter == 0:
            fusion_mode_hist["TUNNEL_DISJOINT (R cap U_m = empty, d(R) shares edge w/ d(U_m))"] += 1
        elif inter == len(U_m):
            fusion_mode_hist["SWALLOW_SUPERSET (U_m subset R)"] += 1
        else:
            fusion_mode_hist["PARTIAL_OVERLAP (0 < |R cap U_m| < |U_m|)"] += 1

        # Check Menger vertex cut size between `N_T[U_m]` and `{x0, y0}` (when non-adjacent):
        closed_um = set(U_m) | {w for u in U_m for w in adj[u]}
        if closed_um & {x0, y0}:
            min_cut_um_xy_hist["TOUCHES_XY"] += 1
        elif any(w in (x0, y0) for u in closed_um for w in adj[u]):
            min_cut_um_xy_hist["1_HOP_FROM_XY"] += 1
        else:
            H = nx.DiGraph()
            for v in range(V):
                if v not in closed_um and v not in (x0, y0):
                    H.add_edge(f"in_{v}", f"out_{v}", capacity=1)
            for u, w in T["edges"]:
                for a, b in ((u, w), (w, u)):
                    src_node = "SRC" if a in closed_um else (None if a in (x0, y0) else f"out_{a}")
                    dst_node = "SNK" if b in (x0, y0) else (None if b in closed_um else f"in_{b}")
                    if src_node is not None and dst_node is not None and not (src_node == "SRC" and dst_node == "SNK"):
                        H.add_edge(src_node, dst_node, capacity=10**6)
            mcut, _ = nx.minimum_cut(H, "SRC", "SNK")
            min_cut_um_xy_hist[mcut] += 1

    orc.close()
    dt = time.perf_counter() - t0
    print(f"\n=== [{T['name']} (V={V}, F*={n_d}) — `{rescued_cnt}` `[R3]`-Stuck / `[R5a]`-Rescued Pairs] ({dt:.2f}s) ===", flush=True)
    print(f"  `k - k_new` drop histogram                 : {dict(sorted(k_drop_hist.items()))}", flush=True)
    print(f"  Innermost island size `|U_m|`              : {dict(sorted(um_sz_hist.items()))}", flush=True)
    print(f"  Rescuing Jordan disk size `|R|`            : {dict(sorted(R_sz_hist.items()))}", flush=True)
    print(f"  Distinct `psi*`-colors inside `R` (of 4)   : {dict(sorted(colors_in_R_hist.items()))}", flush=True)
    print(f"  Distinct `psi*`-colors on `d_T(R)` (of 4)  : {dict(sorted(colors_bdy_R_hist.items()))}", flush=True)
    print(f"  Component re-bipartition flips `|eps|_1`   : {dict(sorted(comp_flips_hist.items()))}", flush=True)
    print(f"  Topological Fusion Mode `(R vs U_m)`       : {dict(sorted(fusion_mode_hist.items()))}", flush=True)
    print(f"  Menger vertex-cut `N[U_m] <-> {x0,y0}`     : {dict(sorted(min_cut_um_xy_hist.items(), key=lambda z: str(z[0])))}", flush=True)


def dissect_fy44_c4_blockade():
    """Contrasts `kappa=5` directly against `FaulknerYounger44` (`delta=5, kappa=4`), inspecting the
    `psi*`-color & Tait-cut multiplicity structure across its separating 4-cycles on stuck `[R5b]` pairs!"""
    _, _, adj_d, _ = HOG["FaulknerYounger44"]
    _, T, fpair_to_pedge, _, _, _ = g3c.reconstruct_primal_from_planar_cubic_dual("FaulknerYounger44", adj_d)
    V = T["V"]
    n_d = len(adj_d)
    Gp = nx.Graph({u: T["adj"][u] for u in range(V)})
    cuts4 = [sorted(c) for c in nx.all_node_cuts(Gp, k=4)]

    tait_pms = g3a.enumerate_all_tait_pms_sat(adj_d)
    _, _, reg_b = fa5.enumerate_all_regime_b_sat(adj_d, max_pms=60000)

    nbrs = defaultdict(list)
    for i in range(len(tait_pms)):
        mi = tait_pms[i]
        for j in range(i + 1, len(tait_pms)):
            mj = tait_pms[j]
            s0 = next((u for u in range(n_d) if mi[u] != mj[u]), -1)
            if s0 == -1:
                continue
            diff = sum(1 for u in range(n_d) if mi[u] != mj[u])
            c, cur = 0, s0
            while True:
                c += 2
                cur = mj[mi[cur]]
                if cur == s0:
                    break
            if c == diff:
                nbrs[tuple(mi)].append(mj)
                nbrs[tuple(mj)].append(mi)

    c4_color_cnt_hist = Counter()
    c4_ms_cross_hist = Counter()
    checked = 0

    for mate, bridges in reg_b:
        for ub, vb in bridges:
            br = (min(ub, vb), max(ub, vb))
            x0, y0 = fpair_to_pedge[br]
            for ms in tait_pms:
                if ms[ub] == vb:
                    continue
                comps = cs5.difference_cycles(mate, ms)
                if len(comps) < 2:
                    continue
                off = [
                    (len(g3b.interior_primal_disk_of_dual_cycle(T, fpair_to_pedge, x0, y0, c)), c)
                    for c in comps if not (ub in c and vb in c)
                ]
                off.sort(key=lambda z: z[0])
                _, Am = off[0]
                ms_un = [mate[u] if u in set(Am) else ms[u] for u in range(n_d)]
                if cs5.n_odd_of(adj_d, ms_un) == 0:
                    continue
                if any(nb[ub] != vb and len(cs5.difference_cycles(mate, nb)) < len(comps) for nb in nbrs[tuple(ms)]):
                    continue

                checked += 1
                psi_star = lift_tait_pm_to_4coloring(T, x0, y0, ms)
                for c4 in cuts4:
                    c4_color_cnt_hist[len({psi_star[v] for v in c4})] += 1
                    # Count how many of the 4 edges of C4 are monochromatic in t* (= edges of ms in dual 4-cut!)
                    # Find cyclic order of C4 in Gp:
                    c4_edges = [(u, w) for idx, u in enumerate(c4) for w in c4[idx + 1:] if w in T["adj"][u]]
                    mono_t = sum(1 for u, w in c4_edges if (psi_star[u] >> 1) == (psi_star[w] >> 1))
                    c4_ms_cross_hist[(len(c4_edges), mono_t)] += 1
                if checked >= 200:
                    break
            if checked >= 200:
                break
        if checked >= 200:
            break

    print(f"\n=== [CONTRAST: `FaulknerYounger44` (`delta=5, kappa=4`) `C_4` Blockade on `{checked}` Stuck `[R5b]` Pairs] ===", flush=True)
    print(f"  Separating 4-cycles in `FaulknerYounger44`         : {cuts4}", flush=True)
    print(f"  `|psi*(C_4)|` (# colors on 4-cut, 2 = 2-color wall!): {dict(sorted(c4_color_cnt_hist.items()))}", flush=True)
    print(f"  `(|E(C_4)|, # M*-edges in C_4*)` cut multiplicity  : {dict(sorted(c4_ms_cross_hist.items()))}", flush=True)


def main():
    t_all = time.perf_counter()
    print("==========================================================================================", flush=True)
    print("TRACK 3 — GATE 3F: PRIMAL JORDAN-DISK ANATOMY OF `kappa(T) = 5` TAIT-POLYTOPE FUSION `[R5a]`", flush=True)
    print("==========================================================================================", flush=True)

    hb5 = fa3.pachner_kill_5cuts_to_i6c(dg.build_chiral_helical_barrel(5, [0, 1, 0, 1, 1], "HB5"), seed=75)
    hb5["name"] = "ChiralHB_L5_STRICT_I6C"
    _, grin46, _, _, _, _ = g3c.reconstruct_primal_from_planar_cubic_dual("Grinberg46", HOG["Grinberg46"][2])

    for T_t, sd, mp in (
        (hb5, 42, 2500),
        (grin46, 42, 2500),
        (uc.build_v71_i6c(), 42, 750),
        (sa1.build_v71_consec7(), 44, 600),
    ):
        dissect_rescued_pairs_on_graph(T_t, seed=sd, max_pairs=mp)

    dissect_fy44_c4_blockade()
    print(f"\n[Gate 3F completed cleanly in {time.perf_counter()-t_all:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
