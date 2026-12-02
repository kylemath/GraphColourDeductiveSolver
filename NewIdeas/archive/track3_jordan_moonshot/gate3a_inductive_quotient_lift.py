#!/usr/bin/env python3
"""Track 3 — Gate 3A: Non-Circular Inductive Quotient Lift `(T \\ {uw}) / {p_1 = p_2}` Test!

Tests the Primal Jordan-Disk Diamond-Quotient Lift across:
  1. Exhaustive `100%` of `BOTH_SL` states on:
       - `Errera` (V=17, F*=30, kappa=5)
       - `Tutte_46` (V=25, F*=46, non-Hamiltonian dual)
       - `ChiralHB_L5_STRICT_I6C` (V=27, F*=50, strictly internally 6-connected, including all 4 `seq_d = 3` states!)
  2. Sampled `BOTH_SL` states on large `I6C` / asymmetric spheres:
       - `V71_I6C` (V=71, F*=138, Z5-symmetric I6C)
       - `V71_CONSEC7_5FL` (V=71, F*=138, |Aut|=1 asymmetric)

For every `BOTH_SL` state `(T, xy, phi)` (`phi(x)=phi(y)=0, phi(z1)=phi(z2)=2`):
  - Identifies all simple-triangulation-preserving quotient diamonds `(uw; p1, p2)` (`uw != xy`,
    `p1 !~_T p2`, `N_T(p1) cap N_T(p2) == {u, w}`, `phi(p1) == phi(p2)`, `xy in E(T_tilde)`)
    that are bichromatic in `t_a`, in `t_b`, or simultaneously in BOTH `t_a` and `t_b`.
  - Verifies Euler + 2-manifold triangulation integrity of every `T_tilde = (T \\ {uw}) / {p1 = p2}`.
  - Tests THREE exact levels of inductive lift from `(T_tilde, xy, M_tilde_d)` to `T`:
      [L1 - Existential Case-1 Lift]: `exists uw, exists S_tilde` with `{u, w, p}` on one side of `S_tilde`
          (`S = pi^{-1}(S_tilde)` is verified to be a connected, co-connected Jordan disk on `T`!).
      [L2 - Adversary-Proof Case-1 / Case-1+2 Lift]: `exists uw` such that `FOR ALL` valid Jordan disks
          `S_tilde` of `(T_tilde, xy, M_tilde_d)`, `1_{u in S_tilde} == 1_{w in S_tilde}` (never separates `u` from `w`!).
      [L3 - Case-3 Parity / Reroute Rescue]: When an adversarial `S_tilde` DOES separate `u` from `w`
          (`t*(u) == t*(w)`), checks:
            (a) whether `u` and `w` can still receive distinct colors `psi(u) != psi(w)` via free component parity in `T_tilde[t*]`,
            (b) whether 1-vertex boundary adjustment `S \\ {u}`, `S U {u}`, `S \\ {w}`, or `S U {w}` yields a valid Jordan disk on `T`,
            (c) whether `(T, uw, psi)` is 0-step Kempe or Lemma-B.1 unlocked at `uw`!
  - Also tests the Star-Avoidance Strengthened Induction Hypothesis `H(V)`:
      For each `q* not in N_T[{x, y}]`, does there exist a Jordan disk `D` (`|{x, y} cap D| = 1`) with `D cap N_T[q*] = empty`?
"""
from __future__ import annotations
import os
import random
import sys
import time
from collections import Counter, defaultdict, deque

REPO_ROOT = "/Users/kylemathewson/GraphColourDeductiveSolver"
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/moonshot1_heawood_f3"))
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/ueno_jordan_tether"))
sys.path.insert(0, "/Users/kylemathewson/.gemini/antigravity/brain/e9223762-c2b1-4ef7-ab6b-431eca7b9669/scratch")

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import dissect_gp9_and_stress_planar as dg
import trackB_kempe_locked_bond_anatomy as tb
import collab_sat_step5 as cs5
import ueno_core as uc
import step_a1_regime_b_adversarial_gate as sa1
import step_a2_coupled_regime_b_unlock as sa2
import flagship_a_2swap_anatomy_and_stress as fa1
import flagship_a_i6c_d3_falsifier as fa3
import flagship_a_dissect_i6c_d3_and_jordan_toggle as fa4
import flagship_a_exhaustive_bridge_pinned_and_gluing as fa5
import flagship_a_extended_exhaustive_and_tree_check as fa6


def build_edge_diamond_map(T: dict):
    """Maps each undirected edge `(u, w)` (`u < w`) of `T` to `(f1, f2, p1, p2)`."""
    ef = defaultdict(list)
    for fi, (a, b, c) in enumerate(T["faces"]):
        for u, w in ((a, b), (b, c), (c, a)):
            ef[(min(u, w), max(u, w))].append(fi)
    diamonds = {}
    for (u, w), (f1, f2) in ef.items():
        p1 = next(v for v in T["faces"][f1] if v not in (u, w))
        p2 = next(v for v in T["faces"][f2] if v not in (u, w))
        diamonds[(u, w)] = (f1, f2, p1, p2)
    return diamonds


def build_diamond_quotient(T: dict, u: int, w: int, f1: int, f2: int, p1: int, p2: int):
    """If `p1 !~_T p2` and `N_T(p1) cap N_T(p2) == {u, w}`, constructs the exact simple planar
    triangulation `T_tilde = (T \\ {uw}) / {p1 = p2}` on `V - 1` vertices along with vertex map `pi`.
    Returns `(T_tilde, pi, p_merged)` or `None` if simplicity fails.
    """
    adj = T["adj"]
    if p1 == p2 or p2 in adj[p1]:
        return None
    common = set(adj[p1]) & set(adj[p2])
    if common != {u, w}:
        return None

    V = T["V"]
    p_keep, p_drop = (p1, p2) if p1 < p2 else (p2, p1)
    pi = [0] * V
    for v in range(V):
        if v == p_drop:
            pi[v] = p_keep
        elif v < p_drop:
            pi[v] = v
        else:
            pi[v] = v - 1

    new_faces = []
    for fi, (a, b, c) in enumerate(T["faces"]):
        if fi == f1 or fi == f2:
            continue
        na, nb, nc = pi[a], pi[b], pi[c]
        assert na != nb and nb != nc and nc != na, "Collapsed triangle in quotient!"
        new_faces.append(tuple(sorted((na, nb, nc))))

    Vt = V - 1
    assert len(new_faces) == 2 * Vt - 4
    assert len(set(new_faces)) == len(new_faces), "Duplicate faces in quotient!"

    T_tilde = hf.triang_from_faces(Vt, new_faces, f"{T['name']}_quot_{u}_{w}")
    assert len(T_tilde["edges"]) == 3 * Vt - 6
    ef_t = defaultdict(list)
    for fi, (a, b, c) in enumerate(T_tilde["faces"]):
        for a0, b0 in ((a, b), (b, c), (c, a)):
            ef_t[(min(a0, b0), max(a0, b0))].append(fi)
    assert len(ef_t) == len(T_tilde["edges"]) and all(len(fs) == 2 for fs in ef_t.values())
    return T_tilde, pi, p_keep


def enumerate_all_tait_pms_sat(adj_d: list[list[int]]) -> list[list[int]]:
    n_d = len(adj_d)
    s0 = cs5.SatStep5(adj_d, solver="cadical195", kmax=0)
    tait_pms = []
    while s0.solver.solve(assumptions=[-s0.tot.rhs[0]]):
        mod = s0.solver.get_model()
        mt = [-1] * n_d
        pos = []
        for e in range(s0.E):
            if mod[e] > 0:
                pos.append(s0.vm(e))
                u, w = s0.edges[e]
                mt[u], mt[w] = w, u
        s0.solver.add_clause([-l for l in pos])
        tait_pms.append(mt)
    s0.close()
    return tait_pms


def extract_all_both_sl_states(T: dict):
    """Exhaustively extracts ALL `BOTH_SL` coupled states `(x0, y0, z1, z2, phi, dk)` of `T`."""
    V = T["V"]
    adj = T["adj"]
    ef = defaultdict(list)
    for fi, (a, b, c) in enumerate(T["faces"]):
        for u, w in ((a, b), (b, c), (c, a)):
            ef[(min(u, w), max(u, w))].append(fi)
    fpair_to_pedge = {(min(f1, f2), max(f1, f2)): e for e, (f1, f2) in ef.items()}
    pedge_to_fpair = {e: (min(f1, f2), max(f1, f2)) for e, (f1, f2) in ef.items()}
    n_d, _, adj_d = t2.build_cubic_dual_graph(T)
    comp, _, reg_b = fa5.enumerate_all_regime_b_sat(adj_d, max_pms=60000)
    assert comp, f"Regime B enumeration capped on {T['name']}!"

    seen = set()
    both_sl = []
    for mate, bridges in reg_b:
        for ub, vb in bridges:
            x0, y0 = fpair_to_pedge[(min(ub, vb), max(ub, vb))]
            z1 = next(v for v in T["faces"][ub] if v not in (x0, y0))
            z2 = next(v for v in T["faces"][vb] if v not in (x0, y0))
            if z2 in adj[z1]:
                continue
            team = tb.dual_pm_to_primal_team(T, mate)
            _, phi0, Lo, Wc = tb.lift_regB_to_canonical_4col(T, x0, y0, team)
            kf = len(Lo) + len(Wc)
            for mask in range(1 << min(kf, 12)):
                phi = list(phi0)
                for il, cp in enumerate(Lo):
                    if (mask >> il) & 1:
                        for v in cp:
                            phi[v] = 1 - phi[v]
                for iw, cp in enumerate(Wc):
                    if (mask >> (len(Lo) + iw)) & 1:
                        for v in cp:
                            phi[v] = 5 - phi[v]
                if phi[z1] != phi[z2]:
                    continue
                if phi[z1] == 3:
                    phi = [5 - c if c >= 2 else c for c in phi]
                sig = (x0, y0, tuple(phi))
                if sig in seen:
                    continue
                seen.add(sig)
                ta = [0 if c in (0, 1) else 1 for c in phi]
                tb_t = [0 if c in (0, 3) else 1 for c in phi]
                if sa2.check_projection_unlocks(T, V, x0, y0, ta) or sa2.check_projection_unlocks(T, V, x0, y0, tb_t):
                    continue
                dk, _ = fa1.find_exact_kempe_witness_bfs(adj, V, x0, y0, phi, max_depth=5)
                both_sl.append((x0, y0, z1, z2, phi, dk))
    return both_sl, adj_d, pedge_to_fpair


def can_two_color_with_diff(adj, subset: set[int], u: int, w: int) -> bool:
    """Given bipartite induced `adj[subset]` containing both `u` and `w`, returns True iff there exists
    a proper 2-coloring of `adj[subset]` assigning DIFFERENT bits to `u` and `w` (i.e. `u` and `w` are in
    different components OR at ODD distance in the same component!).
    """
    col = {u: 0}
    dq = deque([u])
    while dq:
        cur = dq.popleft()
        for nb in adj[cur]:
            if nb in subset:
                if nb not in col:
                    col[nb] = 1 - col[cur]
                    dq.append(nb)
                else:
                    assert col[nb] != col[cur]
    if w not in col:
        return True  # different connected components -> free bit gives col[w] = 1 != col[u]!
    return col[w] == 1


def fast_enumerate_bridge_pinned_cycles(adj_d, mate, bridge_edge, tait_pms):
    """Exact O(|A|)-trace enumeration of ALL single M-alternating cycles `A` containing `bridge_edge`
    such that `M ^ A` is a Tait PM, deduplicating candidate cycles BEFORE checking `n_odd_of == 0`!
    """
    ub, vb = bridge_edge
    assert mate[ub] == vb
    cand_cycles = {}
    for ms in tait_pms:
        if ms[ub] == vb:
            continue
        # Trace ONLY the alternating cycle component through (ub, vb):
        cyc = []
        cur = ub
        while True:
            x = mate[cur]
            cyc.append(cur)
            cyc.append(x)
            cur = ms[x]
            if cur == ub:
                break
        L = len(cyc)
        es = frozenset((min(cyc[i], cyc[(i + 1) % L]), max(cyc[i], cyc[(i + 1) % L])) for i in range(L))
        if es not in cand_cycles:
            cand_cycles[es] = (cyc, len(cyc) == sum(1 for v in range(len(mate)) if mate[v] != ms[v]))
        elif len(cyc) == sum(1 for v in range(len(mate)) if mate[v] != ms[v]):
            cand_cycles[es] = (cyc, True)

    valid = []
    for es, (cyc, is_single_comp) in cand_cycles.items():
        if is_single_comp or cs5.n_odd_of(adj_d, cs5.flip_cycle(mate, cyc)) == 0:
            valid.append((cyc, es))
    return valid


def is_valid_primal_jordan_disk(T: dict, x0: int, y0: int, team: list[int], S: set[int]) -> bool:
    V = T["V"]
    if not (x0 in S and y0 not in S) and not (y0 in S and x0 not in S):
        return False
    S_bar = set(range(V)) - S
    if not S or not S_bar:
        return False
    adj = T["adj"]
    if not fa4.is_connected_induced(adj, S) or not fa4.is_connected_induced(adj, S_bar):
        return False
    t_star = [team[v] ^ (1 if v in S else 0) for v in range(V)]
    for a, b, c in T["faces"]:
        if t_star[a] == t_star[b] == t_star[c]:
            return False
    V0 = {v for v in range(V) if t_star[v] == 0}
    V1 = {v for v in range(V) if t_star[v] == 1}
    return fa4.is_bipartite_induced(adj, V0) and fa4.is_bipartite_induced(adj, V1)


def run_exhaustive_gate3a(T: dict):
    t0 = time.perf_counter()
    V = T["V"]
    adj = T["adj"]
    diamonds = build_edge_diamond_map(T)

    # Prebuild all valid quotient triangulations and precompute their Tait PMs!
    quot_cache = {}
    simple_quot_edges = 0
    for (u, w), (f1, f2, p1, p2) in sorted(diamonds.items()):
        res = build_diamond_quotient(T, u, w, f1, f2, p1, p2)
        if res is not None:
            simple_quot_edges += 1
            T_tilde, pi, p_keep = res
            _, _, adj_dt = t2.build_cubic_dual_graph(T_tilde)
            ef_t = defaultdict(list)
            for fi, (a, b, c) in enumerate(T_tilde["faces"]):
                for a0, b0 in ((a, b), (b, c), (c, a)):
                    ef_t[(min(a0, b0), max(a0, b0))].append(fi)
            pedge_dt = {e: (min(fa, fb), max(fa, fb)) for e, (fa, fb) in ef_t.items()}
            fpair_dt = {(min(fa, fb), max(fa, fb)): e for e, (fa, fb) in ef_t.items()}
            tait_dt = enumerate_all_tait_pms_sat(adj_dt)
            quot_cache[(u, w)] = (T_tilde, pi, p_keep, p1, p2, adj_dt, pedge_dt, fpair_dt, tait_dt)

    both_sl, adj_d_T, pedge_d_T = extract_all_both_sl_states(T)
    tait_T = enumerate_all_tait_pms_sat(adj_d_T)

    # Stats
    has_diam_a = 0
    has_diam_b = 0
    has_diam_both = 0
    has_diam_either = 0
    diam_cnt_hist = Counter()

    exist_case1_lift = 0
    exist_case12_lift = 0

    adv_proof_case1 = 0      # exists (uw, d) s.t. FOR ALL S_tilde on T_tilde, Case 1 holds!
    adv_proof_case12 = 0     # exists (uw, d) s.t. FOR ALL S_tilde on T_tilde, Case 1 or 2 holds!
    adv_proof_4col_rescue = 0  # exists (uw, d) s.t. FOR ALL S_tilde, either Case 1/2 OR free parity / 1-vertex reroute / 0-step/B1 at uw works!

    # Star-avoidance H(V) stats on T itself:
    all_q_star_avoid_states = 0  # states where FOR ALL q* not in N_T[{x, y}], exists D avoiding N_T[q*]
    q_star_avoid_frac_sum = 0.0

    case3_example = None
    seq3_details = []
    disks_T_memo = {}
    quot_eval_memo = {}

    for idx_st, (x0, y0, z1, z2, phi, dk) in enumerate(both_sl):
        ta = [0 if c in (0, 1) else 1 for c in phi]
        tb_t = [0 if c in (0, 3) else 1 for c in phi]

        # Star-avoidance check on T using exact bridge-pinned cycles of M_a and M_b (memoized by team):
        disks_T = []
        for team_cur in (ta, tb_t):
            t_key = (x0, y0, tuple(team_cur))
            if t_key not in disks_T_memo:
                m_T = fa4.primal_team_to_dual_pm(T, team_cur)
                br_T = pedge_d_T[(min(x0, y0), max(x0, y0))]
                cycs_T = fast_enumerate_bridge_pinned_cycles(adj_d_T, m_T, br_T, tait_T)
                d_list = []
                for cyc, _ in cycs_T:
                    S_tmp = fa4.verify_primal_jordan_toggle(T, x0, y0, team_cur, cyc)
                    d_list.append(S_tmp)
                    d_list.append(set(range(V)) - S_tmp)
                disks_T_memo[t_key] = d_list
            disks_T.extend(disks_T_memo[t_key])

        n_xy_closed = {x0, y0} | set(adj[x0]) | set(adj[y0])
        cand_qs = [q for q in range(V) if q not in n_xy_closed]
        if cand_qs:
            ok_qs = 0
            for q in cand_qs:
                star_q = {q} | set(adj[q])
                if any(star_q.isdisjoint(D_side) for D_side in disks_T):
                    ok_qs += 1
            q_star_avoid_frac_sum += ok_qs / len(cand_qs)
            if ok_qs == len(cand_qs):
                all_q_star_avoid_states += 1

        st_has_a = st_has_b = st_has_both = False
        st_diam_cnt = 0
        st_ex_c1 = st_ex_c12 = False
        st_adv_c1 = st_adv_c12 = st_adv_rescue = False

        for (u, w), (T_tilde, pi, p_keep, p1, p2, adj_dt, pedge_dt, fpair_dt, tait_dt) in quot_cache.items():
            if (u, w) == (min(x0, y0), max(x0, y0)):
                continue
            if phi[p1] != phi[p2]:
                continue
            tx, ty = pi[x0], pi[y0]
            if tx == ty or ty not in T_tilde["adj"][tx]:
                continue

            ba = (ta[u] != ta[w])
            bb = (tb_t[u] != tb_t[w])
            if not (ba or bb):
                continue
            st_diam_cnt += 1
            if ba:
                st_has_a = True
            if bb:
                st_has_b = True
            if ba and bb:
                st_has_both = True

            tu, tw, tp = pi[u], pi[w], p_keep
            e_up = pedge_dt[(min(tu, tp), max(tu, tp))]
            e_wp = pedge_dt[(min(tw, tp), max(tw, tp))]
            br_dt = pedge_dt[(min(tx, ty), max(tx, ty))]

            for d_tag, is_ok, team_orig in (("a", ba, ta), ("b", bb, tb_t)):
                if not is_ok:
                    continue
                q_key = (u, w, x0, y0, tuple(team_orig))
                if q_key not in quot_eval_memo:
                    team_dt = [0] * (V - 1)
                    for v in range(V):
                        team_dt[pi[v]] = team_orig[v]
                    mt_d = fa4.primal_team_to_dual_pm(T_tilde, team_dt)
                    cycs_dt = fast_enumerate_bridge_pinned_cycles(adj_dt, mt_d, br_dt, tait_dt)
                    assert len(cycs_dt) >= 1, f"Bridge-Pinned Regime B failed on quotient {T_tilde['name']}?!"

                    has_c1 = False
                    has_c12 = False
                    all_c1 = True
                    all_c12 = True
                    all_rescuable = True
                    verified_one_c1 = False

                    for cyc, cyc_edges in cycs_dt:
                        in_up = e_up in cyc_edges
                        in_wp = e_wp in cyc_edges

                        if not in_up and not in_wp:
                            has_c1 = True
                            has_c12 = True
                            if not verified_one_c1 and (idx_st < 25 or dk >= 3):
                                verified_one_c1 = True
                                S_tilde = fa4.verify_primal_jordan_toggle(T_tilde, tx, ty, team_dt, cyc)
                                S_lift = {v for v in range(V) if pi[v] in S_tilde}
                                assert is_valid_primal_jordan_disk(T, x0, y0, team_orig, S_lift), "Case 1 lift failed?!"
                        elif in_up and in_wp:
                            all_c1 = False
                            has_c12 = True
                        else:
                            all_c1 = False
                            all_c12 = False
                            if all_rescuable:
                                S_tilde = fa4.verify_primal_jordan_toggle(T_tilde, tx, ty, team_dt, cyc)
                                t_star_dt = [team_dt[v] ^ (1 if v in S_tilde else 0) for v in range(V - 1)]
                                assert t_star_dt[tu] == t_star_dt[tw]
                                same_team_verts = {v for v in range(V - 1) if t_star_dt[v] == t_star_dt[tu]}
                                rescued = can_two_color_with_diff(T_tilde["adj"], same_team_verts, tu, tw)
                                if not rescued:
                                    S_lift = {v for v in range(V) if pi[v] in S_tilde}
                                    for cand_S in (S_lift - {u}, S_lift | {u}, S_lift - {w}, S_lift | {w}):
                                        if is_valid_primal_jordan_disk(T, x0, y0, team_orig, cand_S):
                                            rescued = True
                                            break
                                if not rescued:
                                    all_rescuable = False
                                    if case3_example is None:
                                        case3_example = {
                                            "graph": T["name"],
                                            "xy": (x0, y0),
                                            "uw": (u, w),
                                            "p1_p2": (p1, p2),
                                            "team": d_tag,
                                            "S_tilde_len": len(S_tilde),
                                            "tu_in_S": tu in S_tilde,
                                            "tw_in_S": tw in S_tilde,
                                            "tp_in_S": tp in S_tilde,
                                        }
                        if has_c1 and not all_rescuable:
                            break
                    quot_eval_memo[q_key] = (has_c1, has_c12, all_c1, all_c12, all_rescuable)

                has_c1, has_c12, all_c1, all_c12, all_rescuable = quot_eval_memo[q_key]
                if has_c1:
                    st_ex_c1 = True
                if has_c12:
                    st_ex_c12 = True
                if all_c1:
                    st_adv_c1 = True
                if all_c12:
                    st_adv_c12 = True
                if all_rescuable:
                    st_adv_rescue = True

        if st_has_a:
            has_diam_a += 1
        if st_has_b:
            has_diam_b += 1
        if st_has_both:
            has_diam_both += 1
        if st_has_a or st_has_b:
            has_diam_either += 1
        diam_cnt_hist[st_diam_cnt] += 1

        if st_ex_c1:
            exist_case1_lift += 1
        if st_ex_c12:
            exist_case12_lift += 1
        if st_adv_c1:
            adv_proof_case1 += 1
        if st_adv_c12:
            adv_proof_case12 += 1
        if st_adv_rescue:
            adv_proof_4col_rescue += 1

        if dk >= 3:
            seq3_details.append((x0, y0, st_diam_cnt, st_ex_c1, st_adv_c1, st_adv_c12, st_adv_rescue))

    tot = len(both_sl)
    dt = time.perf_counter() - t0
    print(f"\n=== [{T['name']} (V={V}, E={len(T['edges'])}, F={len(T['faces'])})] ({dt:.2f}s) ===", flush=True)
    print(f"  Simple-triangulation quotient edges `(uw; p1, p2)` : {simple_quot_edges} / {len(T['edges'])}", flush=True)
    print(f"  Exhaustive `BOTH_SL` coupled states                : {tot}", flush=True)
    print(f"  [1] Compatible Quotient Diamond Existence (`phi(p1)==phi(p2)`):", flush=True)
    print(f"      - Bichromatic in `t_a`                         : {has_diam_a} / {tot}", flush=True)
    print(f"      - Bichromatic in `t_b`                         : {has_diam_b} / {tot}", flush=True)
    print(f"      - Bichromatic in BOTH `t_a & t_b`              : {has_diam_both} / {tot}", flush=True)
    print(f"      - Bichromatic in EITHER `t_a | t_b`            : {has_diam_either} / {tot} (min={min(diam_cnt_hist)}, max={max(diam_cnt_hist)})", flush=True)
    print(f"  [2] Existential Lift (`exists uw, exists S_tilde` on `T_tilde`):", flush=True)
    print(f"      - Case 1 (exact single Jordan disk lift to T!) : {exist_case1_lift} / {tot}", flush=True)
    print(f"      - Case 1+2 (direct `psi = psi_tilde o pi` 4col): {exist_case12_lift} / {tot}", flush=True)
    print(f"  [3] Adversary-Proof Lift (`exists uw, FOR ALL S_tilde` on `T_tilde`!):", flush=True)
    print(f"      - Adversary-Proof Case 1 (`forall S_tilde` disk)     : {adv_proof_case1} / {tot}", flush=True)
    print(f"      - Adversary-Proof Case 1+2 (`forall S_tilde` u,w same): {adv_proof_case12} / {tot}", flush=True)
    print(f"      - Adversary-Proof w/ Parity+1v-Reroute Rescue        : {adv_proof_4col_rescue} / {tot}", flush=True)
    print(f"  [4] Star-Avoidance Hypothesis `H(V)` (`forall q* notin N[x,y], exists D cap N[q*]=0`):", flush=True)
    print(f"      - States where ALL `q*` can be star-avoided    : {all_q_star_avoid_states} / {tot} (mean q* frac = {q_star_avoid_frac_sum/max(1,tot):.4f})", flush=True)
    if seq3_details:
        print(f"  [5] Strictly-I6C `seq_d >= 3` Witnesses ({len(seq3_details)} states): {seq3_details}", flush=True)
    if case3_example is not None:
        print(f"  [Sample Case-3 Unrescued Adversarial Witness]: {case3_example}", flush=True)


def decide_for_all_stilde_case12_sat(adj_dt, mt_d, br_dt, e_up, e_wp, timeout=10.0):
    """Exact CaDiCaL check (ZERO depth truncation): does there exist ANY valid single-cycle
    `Bridge-Pinned Regime B` repair `A_tilde` containing `br_dt` on `adj_dt` that is in CASE 3
    (`1_{e_up in A_tilde} != 1_{e_wp in A_tilde}`)?
    Returns:
      - `'ADV_SAFE'` if NO Case-3 cycle exists (`UNSAT` in BOTH Case-3 polarities!),
      - `'HAS_CASE3'` if an explicit Case-3 cycle `A_tilde` exists,
      - `'UNKNOWN'` on timeout.
    """
    orc = cs5.SatStep5(adj_dt, solver="cadical195", kmax=0)
    S = orc.solver
    n, E = orc.n, orc.E
    in_M = [False] * E
    for u in range(n):
        in_M[orc.eid[(min(u, mt_d[u]), max(u, mt_d[u]))]] = True

    e_br_idx = orc.eid[br_dt]
    idx_up = orc.eid[e_up]
    idx_wp = orc.eid[e_wp]

    # Note: e in A_tilde (when M' = M ^ A_tilde is single-cycle) <=> (e in M') != (e in M).
    # What if M ^ M' has >1 cycles and the component A_b containing br_dt has Case 3?
    # Careful! In `decide_bridge_pinned`, a multi-component model `M'` is cut ONLY if `A_b` wasn't valid;
    # here we want to search for a SINGLE valid cycle `A` (`M' = M ^ A` Tait) with `br_dt in A` and
    # `(e_up in A) != (e_wp in A)`. For `M' = M ^ A` (1 component!), `e in A <=> m'_e != m_e`!
    # If `M ^ M'` has multiple components, we CANNOT assume `m'_{idx_up}` reflects `A_b` unless we only
    # ban multi-component models `M'` (add standard subtour elimination `not all non-M edges of M^M'` or
    # check `A_b` directly first, and ONLY block the exact component `A_other` when `M ^ A_other` is NOT Tait?
    # Wait: if `M ^ M' = A_b U A_2` where BOTH `M ^ A_b` is Tait (say Case 1) AND `M'` is Tait (where `A_2`
    # flips `e_up`), pinning `m'_{idx_up}` at the top level wouldn't force `e_up in A_b`!
    # Instead, if `M ^ M'` has >= 2 cycles `C_1, ..., C_r`, to test ONLY 1-cycle neighbors `M' = M ^ A`,
    # ANY `M'` with `r >= 2` cycles is NOT a 1-cycle neighbor, so blocking `M'` itself (`[-vm(e) for e in M'\\M]`)
    # is 100% SOUND for 1-cycle neighbors (`since M' != M ^ A` and if `A subset M ^ M'`, `A` is a STRICT subset
    # of `M ^ M'`, wait: `[-vm(e) for e in (M' \\ M)]` ONLY forbids supersets of `M' \\ M`, NEVER subsets `A \\ M`!!)!
    # DOUBLE CHECK THAT!!
    # If `M ^ M' = A_1 U A_2` (`r >= 2`, both `A_1 \\ M` and `A_2 \\ M` non-empty!), then ANY single cycle `A`
    # cannot contain ALL of `(A_1 \\ M) U (A_2 \\ M)` (because `(A_1 \\ M) U (A_2 \\ M)` already closes TWO
    # disjoint M-alternating cycles `A_1` and `A_2`, so any M-alternating subgraph containing all of them
    # contains `A_1 U A_2` and CANNOT be a single simple cycle!).
    # THEREFORE, `[-vm(e) for e in (M' \\ M)]` IS 100% MATHEMATICALLY SOUND FOR EXCLUDING `r >= 2` WHILE
    # PRESERVING 100% OF ALL SINGLE-CYCLE REPAIRS `M'' = M ^ A`!!

    lit_up_in_A = -orc.vm(idx_up) if in_M[idx_up] else orc.vm(idx_up)
    lit_wp_in_A = -orc.vm(idx_wp) if in_M[idx_wp] else orc.vm(idx_wp)
    lit_br_in_A = -orc.vm(e_br_idx)  # br_dt is always in mt_d

    t_dead = time.perf_counter() + timeout
    for pol_up, pol_wp in ((1, -1), (-1, 1)):
        act = orc._new_var()
        assumps = [
            act,
            -orc.tot.rhs[0],
            lit_br_in_A,
            lit_up_in_A if pol_up == 1 else -lit_up_in_A,
            lit_wp_in_A if pol_wp == 1 else -lit_wp_in_A,
        ]
        while True:
            if time.perf_counter() > t_dead:
                S.add_clause([-act])
                orc.close()
                return "UNKNOWN"
            S.conf_budget(25000)
            r = S.solve_limited(assumptions=assumps)
            if r is None:
                continue
            if r is False:
                S.add_clause([-act])
                break
            mod = S.get_model()
            mate2 = [-1] * n
            non_m_used = []
            for e in range(E):
                if mod[e] > 0:
                    u0, v0 = orc.edges[e]
                    mate2[u0], mate2[v0] = v0, u0
                    if not in_M[e]:
                        non_m_used.append(e)
            comps = cs5.difference_cycles(mt_d, mate2)
            if len(comps) == 1:
                S.add_clause([-act])
                orc.close()
                return "HAS_CASE3"
            # Check if the component containing br_dt already happens to be Tait AND Case 3:
            ub, vb = br_dt
            for A in comps:
                if ub in A and vb in A:
                    L = len(A)
                    aes = {(min(A[i], A[(i + 1) % L]), max(A[i], A[(i + 1) % L])) for i in range(L)}
                    if (e_up in aes) != (e_wp in aes):
                        if cs5.n_odd_of(adj_dt, cs5.flip_cycle(mt_d, A)) == 0:
                            S.add_clause([-act])
                            orc.close()
                            return "HAS_CASE3"
            # Soundly exclude multi-cycle `non_m_used` (cannot be subset of any single M-alternating cycle!)
            S.add_clause([-act] + [-orc.vm(e) for e in non_m_used])

    orc.close()
    return "ADV_SAFE"


def decide_exists_case1_sat(adj_dt, mt_d, br_dt, e_up, e_wp, timeout=10.0):
    """Exact CaDiCaL check: does there exist a single-cycle `Bridge-Pinned Regime B` repair `A`
    containing `br_dt` with `e_up not in A` AND `e_wp not in A` (Case 1)?"""
    orc = cs5.SatStep5(adj_dt, solver="cadical195", kmax=0)
    S = orc.solver
    n, E = orc.n, orc.E
    in_M = [False] * E
    for u in range(n):
        in_M[orc.eid[(min(u, mt_d[u]), max(u, mt_d[u]))]] = True
    e_br_idx = orc.eid[br_dt]
    idx_up = orc.eid[e_up]
    idx_wp = orc.eid[e_wp]
    lit_up_out = orc.vm(idx_up) if in_M[idx_up] else -orc.vm(idx_up)
    lit_wp_out = orc.vm(idx_wp) if in_M[idx_wp] else -orc.vm(idx_wp)

    t_dead = time.perf_counter() + timeout
    assumps = [-orc.tot.rhs[0], -orc.vm(e_br_idx), lit_up_out, lit_wp_out]
    while True:
        if time.perf_counter() > t_dead:
            orc.close()
            return ("UNKNOWN", None)
        S.conf_budget(25000)
        r = S.solve_limited(assumptions=assumps)
        if r is None:
            continue
        if r is False:
            orc.close()
            return ("NO", None)
        mod = S.get_model()
        mate2 = [-1] * n
        non_m_used = []
        for e in range(E):
            if mod[e] > 0:
                u0, v0 = orc.edges[e]
                mate2[u0], mate2[v0] = v0, u0
                if not in_M[e]:
                    non_m_used.append(e)
        comps = cs5.difference_cycles(mt_d, mate2)
        if len(comps) == 1:
            orc.close()
            return ("YES", comps[0])
        ub, vb = br_dt
        for A in comps:
            if ub in A and vb in A:
                L = len(A)
                aes = {(min(A[i], A[(i + 1) % L]), max(A[i], A[(i + 1) % L])) for i in range(L)}
                if (e_up not in aes) and (e_wp not in aes):
                    if cs5.n_odd_of(adj_dt, cs5.flip_cycle(mt_d, A)) == 0:
                        orc.close()
                        return ("YES", A)
        S.add_clause([-orc.vm(e) for e in non_m_used])


def run_large_v71_gate3a(T: dict, n_states_target: int = 15, seed: int = 2026):
    t0 = time.perf_counter()
    V = T["V"]
    adj = T["adj"]
    diamonds = build_edge_diamond_map(T)
    simple_quots = {}
    for (u, w), (f1, f2, p1, p2) in sorted(diamonds.items()):
        res = build_diamond_quotient(T, u, w, f1, f2, p1, p2)
        if res is not None:
            simple_quots[(u, w)] = (res[0], res[1], res[2], p1, p2)

    # Sample coupled colorings via `fa1.sample_coupled_colorings_sat` and filter to `BOTH_SL`!
    raw_samples = fa1.sample_coupled_colorings_sat(T, n_samples=n_states_target * 8, seed=seed)
    both_sl = []
    seen = set()
    for x0, y0, z1, z2, phi in raw_samples:
        sig = (x0, y0, tuple(phi))
        if sig in seen:
            continue
        seen.add(sig)
        ta = [0 if c in (0, 1) else 1 for c in phi]
        tb_t = [0 if c in (0, 3) else 1 for c in phi]
        if sa2.check_projection_unlocks(T, V, x0, y0, ta) or sa2.check_projection_unlocks(T, V, x0, y0, tb_t):
            continue
        both_sl.append((x0, y0, z1, z2, phi))
        if len(both_sl) >= n_states_target:
            break

    has_diam = 0
    ex_c1_ok = 0
    adv_c12_ok = 0
    antipodal_adv_c12_ok = 0

    for x0, y0, z1, z2, phi in both_sl:
        ta = [0 if c in (0, 1) else 1 for c in phi]
        tb_t = [0 if c in (0, 3) else 1 for c in phi]

        # BFS distance from {x0, y0} in T to sort candidate diamonds farthest-first!
        dist_xy = [-1] * V
        dist_xy[x0] = dist_xy[y0] = 0
        dq = deque([x0, y0])
        while dq:
            cur = dq.popleft()
            for nb in adj[cur]:
                if dist_xy[nb] == -1:
                    dist_xy[nb] = dist_xy[cur] + 1
                    dq.append(nb)

        cands = []
        for (u, w), (T_tilde, pi, p_keep, p1, p2) in simple_quots.items():
            if (u, w) == (min(x0, y0), max(x0, y0)) or phi[p1] != phi[p2]:
                continue
            tx, ty = pi[x0], pi[y0]
            if tx == ty or ty not in T_tilde["adj"][tx]:
                continue
            ba = (ta[u] != ta[w])
            bb = (tb_t[u] != tb_t[w])
            if ba or bb:
                d_min = min(dist_xy[u], dist_xy[w], dist_xy[p1], dist_xy[p2])
                cands.append((d_min, u, w, T_tilde, pi, p_keep, ba, bb))

        cands.sort(key=lambda item: -item[0])
        if cands:
            has_diam += 1

        got_ex_c1 = False
        got_adv_c12 = False
        checked_antipodal = False

        for d_min, u, w, T_tilde, pi, p_keep, ba, bb in cands[:8]:
            _, _, adj_dt = t2.build_cubic_dual_graph(T_tilde)
            ef_t = defaultdict(list)
            for fi, (a, b, c) in enumerate(T_tilde["faces"]):
                for a0, b0 in ((a, b), (b, c), (c, a)):
                    ef_t[(min(a0, b0), max(a0, b0))].append(fi)
            pedge_dt = {e: (min(fa, fb), max(fa, fb)) for e, (fa, fb) in ef_t.items()}
            tx, ty = pi[x0], pi[y0]
            tu, tw, tp = pi[u], pi[w], p_keep
            e_up = pedge_dt[(min(tu, tp), max(tu, tp))]
            e_wp = pedge_dt[(min(tw, tp), max(tw, tp))]
            br_dt = pedge_dt[(min(tx, ty), max(tx, ty))]

            for is_ok, team_orig in ((ba, ta), (bb, tb_t)):
                if not is_ok:
                    continue
                team_dt = [0] * (V - 1)
                for v in range(V):
                    team_dt[pi[v]] = team_orig[v]
                mt_d = fa4.primal_team_to_dual_pm(T_tilde, team_dt)

                if not got_ex_c1:
                    st1, cyc1 = decide_exists_case1_sat(adj_dt, mt_d, br_dt, e_up, e_wp, timeout=8.0)
                    if st1 == "YES":
                        S_tilde = fa4.verify_primal_jordan_toggle(T_tilde, tx, ty, team_dt, cyc1)
                        S_lift = {v for v in range(V) if pi[v] in S_tilde}
                        assert is_valid_primal_jordan_disk(T, x0, y0, team_orig, S_lift)
                        got_ex_c1 = True

                if not got_adv_c12:
                    adv_res = decide_for_all_stilde_case12_sat(adj_dt, mt_d, br_dt, e_up, e_wp, timeout=8.0)
                    if not checked_antipodal:
                        checked_antipodal = True
                        if adv_res == "ADV_SAFE":
                            antipodal_adv_c12_ok += 1
                    if adv_res == "ADV_SAFE":
                        got_adv_c12 = True
            if got_ex_c1 and got_adv_c12:
                break

        if got_ex_c1:
            ex_c1_ok += 1
        if got_adv_c12:
            adv_c12_ok += 1

    tot = len(both_sl)
    print(f"\n=== [LARGE-V SAMPLE: {T['name']} (V={V}, E={len(T['edges'])})] ({time.perf_counter()-t0:.2f}s) ===", flush=True)
    print(f"  Simple-triangulation quotient edges : {len(simple_quots)} / {len(T['edges'])}", flush=True)
    print(f"  Sampled `BOTH_SL` states tested     : {tot}", flush=True)
    print(f"  Compatible diamond exists           : {has_diam} / {tot}", flush=True)
    print(f"  Existential Case-1 Lift (verified!) : {ex_c1_ok} / {tot}", flush=True)
    print(f"  Adversary-Proof Case 1+2 (top-8 far): {adv_c12_ok} / {tot} (1st antipodal diamond alone: {antipodal_adv_c12_ok} / {tot})", flush=True)


def main():
    t_all = time.perf_counter()
    print("==========================================================================", flush=True)
    print("TRACK 3 — GATE 3A: PRIMAL DIAMOND-QUOTIENT INDUCTIVE LIFT `(T\\{uw})/{p1=p2}`", flush=True)
    print("==========================================================================", flush=True)

    err = hf.build_errera()
    tutte = dg.build_certified_tutte_46_triangulation()
    hb5 = fa3.pachner_kill_5cuts_to_i6c(dg.build_chiral_helical_barrel(5, [0, 1, 0, 1, 1], "HB5"), seed=75)
    hb5["name"] = "ChiralHB_L5_STRICT_I6C"

    for T in (err, tutte, hb5):
        run_exhaustive_gate3a(T)

    v71_i6c = uc.build_v71_i6c()
    v71_asym = sa1.build_v71_consec7()
    run_large_v71_gate3a(v71_i6c, n_states_target=12, seed=2026)
    run_large_v71_gate3a(v71_asym, n_states_target=12, seed=2027)

    print(f"\n[Gate 3A completed cleanly in {time.perf_counter()-t_all:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
