#!/usr/bin/env python3
"""Track 3 — Gate 3B: Local Boundary-NMT Horn/3-SAT Closure (`s_a + s_b >= s_c`)
& Innermost Off-Bridge Cycle Kempe-Fusion Lemma (`4CT <=> Bridge-Pinned Regime B`)!

Investigates TWO core pillars of Track 3:
  PART 1 — Exact Local Boundary-NMT Clause Anatomy & Unit Propagation (`Theorem 35M(3)(ii)-(iii)`):
    1. Verifies across all 8 truth assignments `(s_a, s_b, s_c) in {0,1}^3` that for any triangle
       `(a, b, c)` with `t_d(a) = t_d(b) != t_d(c)` (`c` = apex, `ab` = base), `not(t*(a)==t*(b)==t*(c))`
       is 100% equivalent to the two 3-clauses:
           `(s_a v s_b v -s_c)` [Dual-Horn: `s_a + s_b >= s_c`]
           `(-s_a v -s_b v s_c)` [Pure-Horn: `s_a + s_b - s_c <= 1`]
    2. Across `100%` of `BOTH_SL` states on `Errera` (290), `Tutte_46` (1,440), `ChiralHB_L5_STRICT_I6C` (1,640),
       and sampled `BOTH_SL` states on `V71_I6C` (V=71), measures:
         - Vertices forced by pure NMT unit propagation (`BCP`) from `(s_x = 1, s_y = 0)` alone;
         - Branch refutation & forced-vertex counts across `(s_{z1}, s_{z2}) in {(0,0), (0,1), (1,0), (1,1)}`;
         - Additional forcing from **Local 5-Cycle Odd-Holonomy Gluing Clauses** (forbidding 5-cycles in
           `T[t*=0]` and `T[t*=1]` formed by 1-in + 3-out or 2-in + 2-out across `d_T(S)`) + 1-bit failed-literal BCP!
         - Exact anatomy of the true minimal-`|S|` Jordan disk on `BOTH_SL` (and all 4 `seq_d = 3` states).

  PART 2 — Innermost Off-Bridge Cycle Kempe-Fusion Lemma (`4CT => Bridge-Pinned Regime B`):
    Tests across `Errera`, non-Hamiltonian `Tutte_46`, strictly-`I6C` `ChiralHB_L5_STRICT_I6C`, and `V71_I6C`:
    For multi-cycle pairs `(M, M*)` (`M` in Regime B with bridge `e_0`, `M*` Tait with `e_0 not in M*`,
    `M ^ M* = A_0 U A_1 U ... U A_{k-1}`, `k >= 2`, `e_0 in A_0`):
      - Extracts the exact laminar interior primal vertex disks `U_i subset V(T) \\ {x, y}` (`i >= 1`)
        and picks an **innermost off-bridge cycle** `A_m` (`U_m` inclusion-minimal).
      - Tests nested 1-step Tait Kempe reduction rules:
          [R0] Trivial unflip: `M* ^ A_m` is already Tait (`k -> k - 1`, `Area` drops by `|U_m|`).
          [R1] Fixed-coloring `(tau_1, tau_3)`-Kempe cycle `K*` (`e_0 not in K*` automatic!) touching `A_m`
               strictly drops `k' < k`.
          [R2] Innermost-touching Tait Kempe cycle `K*` (with `tau_2/tau_3` even-cycle gauge, `e_0 not in K*`)
               strictly drops `k' < k`.
          [R3] ANY 1-step Tait Kempe cycle `K*` avoiding `e_0` strictly drops `k' < k`.
          [R4] Innermost-touching Tait Kempe cycle `K*` strictly drops lexicographic `(k, Area)` OR `(Area, k)`
               where `Area(M*) = sum_{i >= 1} |U_i|`.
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

sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/track3_jordan_moonshot"))
import gate3a_inductive_quotient_lift as g3a


def verify_nmt_clause_truth_table():
    """Computer-free algebraic sanity check of the exact NMT 2x3-CNF truth table."""
    for tau in (0, 1):
        ta_a, ta_b, ta_c = tau, tau, 1 - tau
        for sa in (0, 1):
            for sb in (0, 1):
                for sc in (0, 1):
                    ts_a = ta_a ^ sa
                    ts_b = ta_b ^ sb
                    ts_c = ta_c ^ sc
                    nmt_ok = not (ts_a == ts_b == ts_c)
                    c1 = bool(sa or sb or (not sc))          # sa + sb >= sc
                    c2 = bool((not sa) or (not sb) or sc)    # sa + sb - sc <= 1
                    assert nmt_ok == (c1 and c2), f"Truth table mismatch at {(tau, sa, sb, sc)}!"


def build_nmt_clauses(T: dict, x0: int, y0: int, team: list[int]) -> list[tuple[int, ...]]:
    """Returns list of clauses over variables `1..V` (`+v` means `s_{v-1}=1`, `-v` means `s_{v-1}=0`)."""
    clauses = []
    xy_set = {x0, y0}
    for f in T["faces"]:
        if xy_set.issubset(f):
            continue  # automatically non-monochromatic under s_x=1, s_y=0!
        a, b, c = f
        if team[a] == team[b] != team[c]:
            base1, base2, apex = a, b, c
        elif team[a] == team[c] != team[b]:
            base1, base2, apex = a, c, b
        elif team[b] == team[c] != team[a]:
            base1, base2, apex = b, c, a
        else:
            raise AssertionError(f"Monochromatic team triangle {f}!")
        va, vb, vc = base1 + 1, base2 + 1, apex + 1
        clauses.append((va, vb, -vc))
        clauses.append((-va, -vb, vc))
    return clauses


def precompute_graph_5cycles(T: dict) -> list[tuple[int, int, int, int, int]]:
    V = T["V"]
    adj = [set(nb) for nb in T["adj"]]
    five_cycles = set()
    for v0 in range(V):
        n0 = [u for u in adj[v0] if u > v0]
        for v1 in n0:
            for v4 in n0:
                if v4 <= v1:
                    continue
                for v2 in adj[v1]:
                    if v2 <= v0 or v2 == v4:
                        continue
                    for v3 in (adj[v2] & adj[v4]):
                        if v3 <= v0 or v3 == v1:
                            continue
                        five_cycles.add(tuple(sorted((v0, v1, v2, v3, v4))))
    return sorted(five_cycles)


def build_local_odd5_clauses(five_cycles: list[tuple[int, int, int, int, int]], team: list[int]) -> list[tuple[int, ...]]:
    """Sound local odd-5-cycle exclusion clauses on `t* = team ^ s`."""
    clauses = []
    for cyc in five_cycles:
        clauses.append(tuple((v + 1) if team[v] == 0 else -(v + 1) for v in cyc))
        clauses.append(tuple(-(v + 1) if team[v] == 0 else (v + 1) for v in cyc))
    return clauses


def compile_clause_db(V: int, clauses: list[tuple[int, ...]]):
    """Precompiles occurrence lists for O(1)-queue unit propagation."""
    # falsified_occ[2*v + val] = list of clause indices where setting s_v = val falsifies a literal in cl
    falsified_occ = [[] for _ in range(2 * V)]
    cl_lits = []
    for ci, cl in enumerate(clauses):
        parsed = tuple((abs(lit) - 1, 1 if lit > 0 else 0) for lit in cl)
        cl_lits.append(parsed)
        for v, want in parsed:
            falsified_occ[2 * v + (1 - want)].append(ci)
    return cl_lits, falsified_occ


def run_bcp_compiled(V: int, db, init_assign: dict[int, int]):
    cl_lits, falsified_occ = db
    val = [-1] * V
    dq = deque()
    for v, b in init_assign.items():
        if val[v] == -1:
            val[v] = b
            dq.append(v)
        elif val[v] != b:
            return False, {}
    rem = [len(cl) for cl in cl_lits]
    sat = [False] * len(cl_lits)
    while dq:
        u = dq.popleft()
        bu = val[u]
        for ci in falsified_occ[2 * u + bu]:
            if sat[ci]:
                continue
            rem[ci] -= 1
            if rem[ci] == 0:
                return False, {}
            if rem[ci] == 1:
                # Check if already satisfied or find the unique unassigned literal
                u_var = -1
                u_want = -1
                for w, want in cl_lits[ci]:
                    vw = val[w]
                    if vw == want:
                        sat[ci] = True
                        u_var = -2
                        break
                    if vw == -1:
                        u_var = w
                        u_want = want
                if u_var >= 0:
                    val[u_var] = u_want
                    sat[ci] = True
                    dq.append(u_var)
    return True, {v: val[v] for v in range(V) if val[v] != -1}


def run_bcp(V: int, clauses: list[tuple[int, ...]], init_assign: dict[int, int]):
    return run_bcp_compiled(V, compile_clause_db(V, clauses), init_assign)


def run_flbcp(V: int, clauses: list[tuple[int, ...]], init_assign: dict[int, int]):
    """1-bit Failed-Literal BCP (Singleton Arc Consistency) using compiled occurrence lists."""
    db = compile_clause_db(V, clauses)
    ok, assign = run_bcp_compiled(V, db, init_assign)
    if not ok:
        return False, assign
    progress = True
    while progress:
        progress = False
        for v in range(V):
            if v in assign:
                continue
            ok0, a0 = run_bcp_compiled(V, db, {**assign, v: 0})
            if not ok0:
                ok1, a1 = run_bcp_compiled(V, db, {**assign, v: 1})
                if not ok1:
                    return False, assign
                assign = a1
                progress = True
                continue
            ok1, a1 = run_bcp_compiled(V, db, {**assign, v: 1})
            if not ok1:
                assign = a0
                progress = True
    return True, assign


def analyze_part1_horn_closure(T: dict, both_sl_list=None, tait_T=None, adj_d_T=None, pedge_d_T=None):
    t0 = time.perf_counter()
    V = T["V"]
    if both_sl_list is None:
        both_sl_list, adj_d_T, pedge_d_T = g3a.extract_all_both_sl_states(T)
    if tait_T is None and V <= 30:
        tait_T = g3a.enumerate_all_tait_pms_sat(adj_d_T)
    five_cycles = precompute_graph_5cycles(T)

    bcp_base_forced = []
    bcp_z_dead_branches_hist = Counter()
    bcp_true_z_forced = []
    odd5_true_z_forced = []
    flbcp_odd5_true_z_forced = []
    s_min_determined_completely = 0
    z_true_pattern_hist = Counter()

    for x0, y0, z1, z2, phi, dk in both_sl_list:
        ta = [0 if c in (0, 1) else 1 for c in phi]
        nmt_cls = build_nmt_clauses(T, x0, y0, ta)
        odd5_cls = nmt_cls + build_local_odd5_clauses(five_cycles, ta)

        ok_base, asg_base = run_bcp(V, nmt_cls, {x0: 1, y0: 0})
        assert ok_base
        bcp_base_forced.append(len(asg_base))

        dead_br = 0
        for b1 in (0, 1):
            for b2 in (0, 1):
                ok_b, _ = run_bcp(V, nmt_cls, {x0: 1, y0: 0, z1: b1, z2: b2})
                if not ok_b:
                    dead_br += 1
        bcp_z_dead_branches_hist[dead_br] += 1

        # Find true minimum-|S| (or minimum min(|S|, |V\S|)) Jordan disk S_a on Team A:
        ma = fa4.primal_team_to_dual_pm(T, ta)
        br = pedge_d_T[(min(x0, y0), max(x0, y0))]
        if tait_T is not None:
            cycs = fa6.enumerate_all_bridge_pinned_cycles(adj_d_T, ma, br, tait_T)
        else:
            orc = cs5.SatStep5(adj_d_T, solver="cadical195", kmax=0)
            st, cyc1, _ = sa1.decide_bridge_pinned(orc, ma, br, timeout=10.0)
            orc.close()
            assert st == "YES"
            cycs = [cyc1]

        best_S = None
        for cyc in cycs:
            S_cand = fa4.verify_primal_jordan_toggle(T, x0, y0, ta, cyc)
            if best_S is None or min(len(S_cand), V - len(S_cand)) < min(len(best_S), V - len(best_S)):
                best_S = S_cand

        bz1 = 1 if z1 in best_S else 0
        bz2 = 1 if z2 in best_S else 0
        z_true_pattern_hist[(bz1, bz2)] += 1

        init_z = {x0: 1, y0: 0, z1: bz1, z2: bz2}
        ok1, a_nmt = run_bcp(V, nmt_cls, init_z)
        ok2, a_o5 = run_bcp(V, odd5_cls, init_z)
        ok3, a_fl = run_flbcp(V, odd5_cls, init_z)
        assert ok1 and ok2 and ok3, "Soundness violation on true Jordan disk?!"
        # Soundness check: every forced variable must agree with AT LEAST ONE valid Jordan disk matching (bz1, bz2)!
        # (Wait: if there are MULTIPLE valid Jordan disks with the same `(bz1, bz2)`, forced variables can ONLY
        # force the intersection/backbone of all valid disks in that `(bz1, bz2)` branch — so EVERY forced
        # bit MUST agree with `best_S` AND every other valid `S` in that branch!)
        for v_f, val_f in a_fl.items():
            assert val_f == (1 if v_f in best_S else 0), f"Unsound force at v={v_f}!"

        bcp_true_z_forced.append(len(a_nmt))
        odd5_true_z_forced.append(len(a_o5))
        flbcp_odd5_true_z_forced.append(len(a_fl))
        if len(a_fl) == V:
            s_min_determined_completely += 1

    n = len(both_sl_list)
    print(f"\n=== [PART 1 — HORN/NMT & ODD-5 CLOSURE: {T['name']} (V={V}, n_BOTH_SL={n})] ({time.perf_counter()-t0:.2f}s) ===", flush=True)
    print(f"  NMT-BCP forced from `(s_x=1, s_y=0)` alone         : mean={sum(bcp_base_forced)/n:.2f} / {V} (max={max(bcp_base_forced)})", flush=True)
    print(f"  Dead `(s_z1, s_z2)` branches under NMT-BCP (of 4)  : {dict(sorted(bcp_z_dead_branches_hist.items()))}", flush=True)
    print(f"  True `(z1 in S_a, z2 in S_a)` pattern on min-disk  : {dict(sorted(z_true_pattern_hist.items()))}", flush=True)
    print(f"  Forced bits on true `(s_z1, s_z2)` branch (of {V}):", flush=True)
    print(f"    - Pure NMT-BCP (`2(F-2)` 3-clauses)              : mean={sum(bcp_true_z_forced)/n:.2f}, max={max(bcp_true_z_forced)}", flush=True)
    print(f"    - `NMT + 5-Cycle-Bipartite` BCP                  : mean={sum(odd5_true_z_forced)/n:.2f}, max={max(odd5_true_z_forced)}", flush=True)
    print(f"    - `NMT + 5-Cycle-Bipartite` + 1-Bit `FLBCP`      : mean={sum(flbcp_odd5_true_z_forced)/n:.2f}, max={max(flbcp_odd5_true_z_forced)} (full V={V} solved: {s_min_determined_completely}/{n})", flush=True)


def interior_primal_disk_of_dual_cycle(T: dict, fpair_to_pedge: dict, x0: int, y0: int, cyc: list[int]) -> set[int]:
    """Given an off-bridge dual cycle `cyc` (`xy*` NOT in `cyc`), returns the unique primal interior
    disk `U subset V(T) \\ {x0, y0}` bounded by `cyc*` (the side NOT containing `{x0, y0}`)."""
    V = T["V"]
    adj = T["adj"]
    cut_edges = set()
    L = len(cyc)
    for i in range(L):
        f1, f2 = cyc[i], cyc[(i + 1) % L]
        u, w = fpair_to_pedge[(min(f1, f2), max(f1, f2))]
        cut_edges.add((u, w))
        cut_edges.add((w, u))
    assert (x0, y0) not in cut_edges, "Off-bridge cycle crossed xy?!"
    ext = {x0}
    dq = deque([x0])
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if (u, w) not in cut_edges and w not in ext:
                ext.add(w)
                dq.append(w)
    assert y0 in ext
    U = set(range(V)) - ext
    assert len(U) >= 1
    return U


def all_tait_kempe_swaps_avoiding_e0(adj_d: list[list[int]], ms: list[int], br_edge: tuple[int, int], max_gauge: int = 64):
    """Given a Tait PM `ms` on `adj_d` with `br_edge not in ms`, enumerates the 2-factor cycles of
    `adj_d \\ ms`, assigns `tau_2 / tau_3` across up to `max_gauge` parity choices (fixing `br_edge in tau_2`),
    and extracts ALL single Tait-to-Tait Kempe cycles `K*` (both `(tau_1, tau_3)`-cycles AND `(tau_1, tau_2)`-cycles
    that do not contain `br_edge`).
    Returns `(first_coloring_tau13_cycles, all_gauge_kempe_cycles)` where each cycle is a vertex list.
    """
    ub, vb = br_edge
    assert ms[ub] != vb
    f_cycs = cs5.two_factor_cycles(adj_d, ms)
    assert all((len(c) % 2 == 0) for c in f_cycs), "ms is not Tait?!"

    # Locate which 2-factor cycle contains `br_edge`
    br_cyc_idx = -1
    br_pos_parity = 0
    cyc_edge_lists = []
    for idx, c in enumerate(f_cycs):
        L = len(c)
        es = []
        for i in range(L):
            a, b = c[i], c[(i + 1) % L]
            e = (min(a, b), max(a, b))
            es.append(e)
            if e == (min(ub, vb), max(ub, vb)):
                br_cyc_idx = idx
                br_pos_parity = i & 1
        cyc_edge_lists.append(es)
    assert br_cyc_idx != -1

    other_idxs = [i for i in range(len(f_cycs)) if i != br_cyc_idx]
    n_masks = min(1 << min(len(other_idxs), 10), max_gauge)

    first_tau13 = []
    uniq_all = {}

    for m_idx in range(n_masks):
        tau2_edges = set()
        tau3_edges = set()
        for idx, es in enumerate(cyc_edge_lists):
            if idx == br_cyc_idx:
                flip = br_pos_parity  # ensures br_edge gets color tau2!
            else:
                pos_bit = other_idxs.index(idx)
                flip = (m_idx >> pos_bit) & 1 if pos_bit < 10 else 0
            for i, e in enumerate(es):
                if (i & 1) == flip:
                    tau2_edges.add(e)
                else:
                    tau3_edges.add(e)
        assert (min(ub, vb), max(ub, vb)) in tau2_edges

        # Extract cycles of (ms U tau3_edges) AND cycles of (ms U tau2_edges) avoiding br_edge!
        for is_t3, col_edges in ((True, tau3_edges), (False, tau2_edges)):
            col_mate = [-1] * len(adj_d)
            for a, b in col_edges:
                col_mate[a] = b
                col_mate[b] = a
            vis = [False] * len(adj_d)
            for s in range(len(adj_d)):
                if not vis[s]:
                    cyc = []
                    cur = s
                    while not vis[cur]:
                        vis[cur] = True
                        cyc.append(cur)
                        m_nb = ms[cur]
                        vis[m_nb] = True
                        cyc.append(m_nb)
                        cur = col_mate[m_nb]
                    if not is_t3:
                        # Check if br_edge is in this (tau1, tau2)-cycle
                        L = len(cyc)
                        has_br = any(
                            (min(cyc[i], cyc[(i + 1) % L]), max(cyc[i], cyc[(i + 1) % L])) == (min(ub, vb), max(ub, vb))
                            for i in range(1, L, 2)
                        )
                        if has_br:
                            continue
                    es_key = frozenset(
                        (min(cyc[i], cyc[(i + 1) % len(cyc)]), max(cyc[i], cyc[(i + 1) % len(cyc)]))
                        for i in range(len(cyc))
                    )
                    if m_idx == 0 and is_t3:
                        first_tau13.append(cyc)
                    uniq_all[es_key] = cyc

    return first_tau13, list(uniq_all.values())


def analyze_part2_innermost_kempe_fusion(T: dict, max_pairs: int = 2500, seed: int = 42):
    t0 = time.perf_counter()
    V = T["V"]
    ef = defaultdict(list)
    for fi, (a, b, c) in enumerate(T["faces"]):
        for u, w in ((a, b), (b, c), (c, a)):
            ef[(min(u, w), max(u, w))].append(fi)
    fpair_to_pedge = {(min(f1, f2), max(f1, f2)): e for e, (f1, f2) in ef.items()}
    n_d, _, adj_d = t2.build_cubic_dual_graph(T)

    rng = random.Random(seed)
    if V <= 27:
        comp, _, reg_b = fa5.enumerate_all_regime_b_sat(adj_d, max_pms=50000)
        assert comp
        tait_pms = g3a.enumerate_all_tait_pms_sat(adj_d)
    else:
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
        orc.close()

    # Collect multi-cycle `(mate, br, ms)` pairs (`k >= 2`, `br not in ms`)
    pairs_to_test = []
    for mate, bridges in reg_b:
        for ub, vb in bridges:
            br = (min(ub, vb), max(ub, vb))
            for ms in tait_pms:
                if ms[ub] == vb:
                    continue
                comps = cs5.difference_cycles(mate, ms)
                if len(comps) >= 2:
                    pairs_to_test.append((mate, br, ms, comps))
    if len(pairs_to_test) > max_pairs:
        rng.shuffle(pairs_to_test)
        pairs_to_test = pairs_to_test[:max_pairs]

    # Precompute general 1-cycle Tait-to-Tait polytope neighbors (non-Kempe Jordan moves included!) when V <= 27
    tait_polytope_nbrs = None
    if V <= 27:
        tait_polytope_nbrs = defaultdict(list)
        n_tp = len(tait_pms)
        for i in range(n_tp):
            mi = tait_pms[i]
            for j in range(i + 1, n_tp):
                mj = tait_pms[j]
                # Check if mi ^ mj is a SINGLE cycle:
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

    tot_k_ge2 = len(pairs_to_test)
    k_hist = Counter()
    r0_ok = 0   # M* ^ A_m is already Tait
    r1_ok = 0   # R0 OR fixed-coloring (tau1, tau3) cycle touching A_m drops k' < k
    r2_ok = 0   # R0 OR gauge-Tait Kempe cycle touching A_m drops k' < k
    r3_ok = 0   # R0 OR ANY Tait Kempe cycle avoiding e0 drops k' < k
    r4_k_area_ok = 0  # R0 OR innermost-touching K* drops lexicographic (k, Area)
    r4_area_k_ok = 0  # R0 OR innermost-touching K* drops lexicographic (Area, k)
    r5_inner_polytope_ok = 0  # R0 OR innermost-touching general 1-cycle Tait-to-Tait polytope move drops k' < k
    r5_global_polytope_ok = 0  # R0 OR ANY general 1-cycle Tait-to-Tait polytope move avoiding e0 drops k' < k
    stuck_r2_examples = []
    stuck_r3_examples = []
    stuck_r5_examples = []

    def k_and_area(mate_cur, ms_cur, x0, y0):
        cs = cs5.difference_cycles(mate_cur, ms_cur)
        ub0, vb0 = br_cur
        area = 0
        for c in cs:
            if ub0 in c and vb0 in c:
                continue
            U = interior_primal_disk_of_dual_cycle(T, fpair_to_pedge, x0, y0, c)
            area += len(U)
        return len(cs), area

    for mate, br_cur, ms, comps in pairs_to_test:
        ub, vb = br_cur
        x0, y0 = fpair_to_pedge[br_cur]
        k = len(comps)
        k_hist[k] += 1

        off_cycs = []
        for c in comps:
            if ub in c and vb in c:
                continue
            U = interior_primal_disk_of_dual_cycle(T, fpair_to_pedge, x0, y0, c)
            off_cycs.append((len(U), c, U))
        assert len(off_cycs) == k - 1
        off_cycs.sort(key=lambda item: item[0])
        area_init = sum(item[0] for item in off_cycs)

        # Pick an innermost off-bridge cycle A_m (minimal |U_m|)
        um_sz, A_m, U_m = off_cycs[0]
        Am_verts = set(A_m)

        # [R0] Check if M* ^ A_m is already Tait!
        # Note: A_m from difference_cycles(mate, ms) has mate-edges at even steps, so M* ^ A_m uses mate[u] on Am_verts!
        ms_unflip = [mate[u] if u in Am_verts else ms[u] for u in range(n_d)]
        assert cs5.is_perfect_matching(adj_d, ms_unflip)
        assert len(cs5.difference_cycles(mate, ms_unflip)) == k - 1
        if cs5.n_odd_of(adj_d, ms_unflip) == 0:
            r0_ok += 1
            r1_ok += 1
            r2_ok += 1
            r3_ok += 1
            r4_k_area_ok += 1
            r4_area_k_ok += 1
            r5_inner_polytope_ok += 1
            r5_global_polytope_ok += 1
            continue

        # Enumerate Tait Kempe cycles avoiding e0:
        tau13_first, all_kempe = all_tait_kempe_swaps_avoiding_e0(adj_d, ms, br_cur, max_gauge=64)

        # [R1] Fixed-coloring (tau_1, tau_3) cycles touching A_m:
        got_r1 = False
        for K in tau13_first:
            if Am_verts & set(K):
                ms2 = cs5.flip_cycle(ms, K)
                if len(cs5.difference_cycles(mate, ms2)) < k:
                    got_r1 = True
                    break
        if got_r1:
            r1_ok += 1

        # [R2 & R4] Gauge Tait Kempe cycles touching A_m, and [R3] ANY Tait Kempe cycle avoiding e0:
        got_r2 = got_r1
        got_r3 = got_r1
        got_r4_ka = got_r1
        got_r4_ak = got_r1

        for K in all_kempe:
            touches_Am = bool(Am_verts & set(K))
            ms2 = cs5.flip_cycle(ms, K)
            assert ms2[ub] != vb
            k2, area2 = k_and_area(mate, ms2, x0, y0)
            if k2 < k:
                got_r3 = True
                if touches_Am:
                    got_r2 = True
                    got_r4_ka = True
            if touches_Am:
                if (k2, area2) < (k, area_init):
                    got_r4_ka = True
                if (area2, k2) < (area_init, k):
                    got_r4_ak = True

        if got_r2:
            r2_ok += 1
        elif len(stuck_r2_examples) < 3:
            stuck_r2_examples.append((br_cur, k, area_init, um_sz, len(A_m)))

        if got_r3:
            r3_ok += 1
        elif len(stuck_r3_examples) < 3:
            stuck_r3_examples.append((br_cur, k, area_init, um_sz, len(A_m)))

        if got_r4_ka:
            r4_k_area_ok += 1
        if got_r4_ak:
            r4_area_k_ok += 1

        if tait_polytope_nbrs is not None:
            got_r5_in = got_r2
            got_r5_gl = got_r3
            if not (got_r5_in and got_r5_gl):
                for ms_nb, c_verts in tait_polytope_nbrs[tuple(ms)]:
                    if ms_nb[ub] == vb:
                        continue
                    if len(cs5.difference_cycles(mate, ms_nb)) < k:
                        got_r5_gl = True
                        if Am_verts & c_verts:
                            got_r5_in = True
                            break
            if got_r5_in:
                r5_inner_polytope_ok += 1
            if got_r5_gl:
                r5_global_polytope_ok += 1
            elif len(stuck_r5_examples) < 3:
                stuck_r5_examples.append((br_cur, k, area_init, um_sz, len(A_m)))

    print(f"\n=== [PART 2 — INNERMOST OFF-BRIDGE KEMPE-FUSION: {T['name']} (V={V}, F*={n_d})] ({time.perf_counter()-t0:.2f}s) ===", flush=True)
    print(f"  Multi-cycle `(M, M*)` pairs tested (`k >= 2`, `e0 notin M*`) : {tot_k_ge2} (k_hist={dict(sorted(k_hist.items()))})", flush=True)
    print(f"  [R0] Trivial unflip `M* ^ A_m` is already Tait (`k -> k-1`) : {r0_ok} / {tot_k_ge2} ({100.0*r0_ok/max(1,tot_k_ge2):.2f}%)", flush=True)
    print(f"  [R1] Fixed `(tau1, tau3)` Kempe touching `A_m` drops `k`    : {r1_ok} / {tot_k_ge2} ({100.0*r1_ok/max(1,tot_k_ge2):.2f}%)", flush=True)
    print(f"  [R2] Gauge Kempe touching innermost `A_m` drops `k`         : {r2_ok} / {tot_k_ge2} ({100.0*r2_ok/max(1,tot_k_ge2):.2f}%)", flush=True)
    print(f"  [R3] ANY 1-step CLASSICAL Tait Kempe avoiding `e0` drops `k`: {r3_ok} / {tot_k_ge2} ({100.0*r3_ok/max(1,tot_k_ge2):.2f}%)", flush=True)
    print(f"  [R4a] Innermost-touching Kempe drops lex `(k, Area)`        : {r4_k_area_ok} / {tot_k_ge2} ({100.0*r4_k_area_ok/max(1,tot_k_ge2):.2f}%)", flush=True)
    print(f"  [R4b] Innermost-touching Kempe drops lex `(Area, k)`        : {r4_area_k_ok} / {tot_k_ge2} ({100.0*r4_area_k_ok/max(1,tot_k_ge2):.2f}%)", flush=True)
    if tait_polytope_nbrs is not None:
        print(f"  [R5a] Innermost-touching 1-Cycle TAIT POLYTOPE move drops `k`: {r5_inner_polytope_ok} / {tot_k_ge2} ({100.0*r5_inner_polytope_ok/max(1,tot_k_ge2):.2f}%)", flush=True)
        print(f"  [R5b] ANY 1-Cycle TAIT POLYTOPE move avoiding `e0` drops `k` : {r5_global_polytope_ok} / {tot_k_ge2} ({100.0*r5_global_polytope_ok/max(1,tot_k_ge2):.2f}%)", flush=True)
    if stuck_r2_examples:
        print(f"  [R2 Innermost-Only Classical Kempe Exceptions (sample)]     : {stuck_r2_examples}", flush=True)
    if stuck_r3_examples:
        print(f"  [R3 Global Classical Kempe Exceptions (sample)]             : {stuck_r3_examples}", flush=True)
    if stuck_r5_examples:
        print(f"  [R5b Global 1-Cycle Tait Polytope Exceptions (sample)]      : {stuck_r5_examples}", flush=True)


def main():
    t_all = time.perf_counter()
    print("==========================================================================", flush=True)
    print("TRACK 3 — GATE 3B: HORN/NMT CLOSURE & INNERMOST-DISK KEMPE-FUSION AUDIT", flush=True)
    print("==========================================================================", flush=True)

    verify_nmt_clause_truth_table()
    print("[Verified] Exact NMT 2x3-CNF truth table (`sa+sb >= sc` & `sa+sb-sc <= 1`) holds 8/8!", flush=True)

    err = hf.build_errera()
    tutte = dg.build_certified_tutte_46_triangulation()
    hb5 = fa3.pachner_kill_5cuts_to_i6c(dg.build_chiral_helical_barrel(5, [0, 1, 0, 1, 1], "HB5"), seed=75)
    hb5["name"] = "ChiralHB_L5_STRICT_I6C"
    v71 = uc.build_v71_i6c()

    for T in (err, tutte, hb5):
        analyze_part1_horn_closure(T)

    # Sampled V71_I6C Part 1 check:
    raw_v71 = fa1.sample_coupled_colorings_sat(v71, n_samples=120, seed=2026)
    sl_v71 = []
    seen71 = set()
    for x0, y0, z1, z2, phi in raw_v71:
        sig = (x0, y0, tuple(phi))
        if sig in seen71:
            continue
        seen71.add(sig)
        ta = [0 if c in (0, 1) else 1 for c in phi]
        tb_t = [0 if c in (0, 3) else 1 for c in phi]
        if sa2.check_projection_unlocks(v71, v71["V"], x0, y0, ta) or sa2.check_projection_unlocks(v71, v71["V"], x0, y0, tb_t):
            continue
        sl_v71.append((x0, y0, z1, z2, phi, 2))
        if len(sl_v71) >= 20:
            break
    _, _, adj_d71 = t2.build_cubic_dual_graph(v71)
    ef71 = defaultdict(list)
    for fi, (a, b, c) in enumerate(v71["faces"]):
        for u, w in ((a, b), (b, c), (c, a)):
            ef71[(min(u, w), max(u, w))].append(fi)
    pedge71 = {e: (min(fa, fb), max(fa, fb)) for e, (fa, fb) in ef71.items()}
    analyze_part1_horn_closure(v71, sl_v71, None, adj_d71, pedge71)

    for T in (err, tutte, hb5, v71):
        analyze_part2_innermost_kempe_fusion(T, max_pairs=2500, seed=42)

    print(f"\n[Gate 3B completed cleanly in {time.perf_counter()-t_all:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
