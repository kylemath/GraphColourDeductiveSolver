#!/usr/bin/env python3
"""Track 3 — Gate 3D: Constructive Coupled `(s_v, eps_v)` Coboundary SAC & Exact
Minimum-Jordan-Disk Scaling Audit (`V = 17 .. 87`)!

Investigates TWO pivotal Round 2 questions on `BOTH_SL` coupled states:
  OBJECTIVE 3D(i) — Exact Minimum Jordan Disk Size `m*(T, xy, phi) = min_{d in {a,b}, S Jordan} min(|S|, |V\\S|)`:
    Uses an exact 2V-variable `(s_v, q*_v)` CaDiCaL + `ITotalizer` + lazy primal Steiner connectivity-cut
    solver (verified 100% against exhaustive enumeration on `Errera`!) to compute the EXACT global minimum
    Jordan disk size `m*` (zero approximation, `UNSAT` certified at `m* - 1`!) across:
      - Exhaustive `BOTH_SL`: `Errera` (V=17, 290), `Tutte_46` (V=25, 1,440), `ChiralHB_L5_STRICT_I6C` (V=27, 1,640)
      - Long strictly-`I6C` barrels: `ChiralHB_L9_STRICT_I6C` (V=47), `ChiralHB_L12_STRICT_I6C` (V=62)
      - Large `I6C` / asymmetric spheres (`60+` sampled `BOTH_SL` states):
          `T67` (V=67), `V71_I6C` (V=71), `V71_CONSEC7_5FL` (V=71), and `Ring_d7_5r` (V=87)!

  OBJECTIVE 3D(ii) — Coupled `(s_v, eps_v)` Coboundary BCP, `SAC`, & Pruned Connected-Disk Search:
    Encodes `phi*(v) = (phi(v) ^ 2*s_v) ^ eps_v` (`(s_v, eps_v) in F_2^2`) with exact WLOG symmetry gauge
    `(s_x = 1, eps_x = 0, s_y = 0, eps_y = 0)` — which immediately forces `eps_{z1} = eps_{z2} = 1` at depth 0!
    Measures:
      1. Forced variables `(s_v, eps_v)` under pure BCP from `(x, y)` gauge + true `(s_{z1}, s_{z2})`;
      2. Dead `(s_{z1}, s_{z2})` branches and forced variables under 1-literal Singleton Arc Consistency (`SAC`);
      3. Exact search-node count of **Coboundary-Pruned Local Connected-Disk Search** growing `D ni x` (or `D ni y`)
         on `V71_I6C`, `V71_CONSEC7_5FL`, and `Ring_d7_5r` (`V = 87`) without touching the global `2^V` space!
"""
from __future__ import annotations
import os
import sys
import time
from collections import Counter, defaultdict, deque

from pysat.card import ITotalizer
from pysat.solvers import Solver

REPO_ROOT = "/Users/kylemathewson/GraphColourDeductiveSolver"
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/moonshot1_heawood_f3"))
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/ueno_jordan_tether"))
sys.path.insert(0, "/Users/kylemathewson/.gemini/antigravity/brain/e9223762-c2b1-4ef7-ab6b-431eca7b9669/scratch")
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/track3_jordan_moonshot"))

import heawood_f3_explorer as hf
import dissect_gp9_and_stress_planar as dg
import ueno_core as uc
import step_a1_regime_b_adversarial_gate as sa1
import step_a2_coupled_regime_b_unlock as sa2
import flagship_a_2swap_anatomy_and_stress as fa1
import flagship_a_i6c_d3_falsifier as fa3
import flagship_a_dissect_i6c_d3_and_jordan_toggle as fa4
import gate3a_inductive_quotient_lift as g3a
import gate3b_horn_closure_and_innermost_disk as g3b


def build_s_eps_clauses(T: dict, x0: int, y0: int, phi: list[int]) -> list[tuple[int, ...]]:
    """Builds exact 4-coloring coboundary clauses over `2V` variables:
      - `var_s(v) = v + 1` (`1..V`): `s_v in {0, 1}`
      - `var_e(v) = V + v + 1` (`V+1..2V`): `eps_v in {0, 1}`
    where `phi*(v) = (phi(v) ^ (2 * s_v)) ^ eps_v`.
    For every edge `(u, w)` in `T` (INCLUDING `(x0, y0)`!):
      `phi*(u) != phi*(w)` forbids the 4 combinations `(su, eu, sw, ew)` where `phi*(u) == phi*(w)`.
    Notice that for fixed `(su, sw)` where `tu*(su) == tw*(sw)`, those two 4-clauses resolve/unit-propagate
    directly to the exact F_2 XOR equation `eps_u ^ eps_w = 1 ^ (phi(u)&1) ^ (phi(w)&1)`!
    Also includes the redundant 3-literal triangle NMT clauses on `s` so `s`-only unit propagation fires immediately!
    """
    V = T["V"]
    ta = [0 if c in (0, 1) else 1 for c in phi]
    clauses = list(g3b.build_nmt_clauses(T, x0, y0, ta))

    for u, w in T["edges"]:
        cu, cw = phi[u], phi[w]
        su_var, sw_var = u + 1, w + 1
        eu_var, ew_var = V + u + 1, V + w + 1
        for su in (0, 1):
            for sw in (0, 1):
                # Check if top bits (team bits) match:
                if ((cu >> 1) ^ su) != ((cw >> 1) ^ sw):
                    continue
                for eu in (0, 1):
                    c_star_u = (cu ^ (2 * su)) ^ eu
                    # Unique ew in {0, 1} that makes c_star_w == c_star_u:
                    ew_bad = (c_star_u ^ (cw ^ (2 * sw))) & 1
                    assert ((cw ^ (2 * sw)) ^ ew_bad) == c_star_u
                    # Forbid (s_u == su & s_w == sw & eps_u == eu & eps_w == ew_bad):
                    clauses.append((
                        -su_var if su else su_var,
                        -sw_var if sw else sw_var,
                        -eu_var if eu else eu_var,
                        -ew_var if ew_bad else ew_var,
                    ))
    return clauses


def connected_components_of_subset(adj, subset: set[int]) -> list[set[int]]:
    vis = set()
    comps = []
    for s in subset:
        if s not in vis:
            c = {s}
            vis.add(s)
            dq = deque([s])
            while dq:
                u = dq.popleft()
                for w in adj[u]:
                    if w in subset and w not in vis:
                        vis.add(w)
                        c.add(w)
                        dq.append(w)
            comps.append(c)
    return comps


def find_exact_min_jordan_disk_one_side(T: dict, x_in: int, y_out: int, phi: list[int], ub_max: int) -> tuple[int, set[int] | None]:
    """Exact CaDiCaL + `ITotalizer` + lazy primal Steiner connectivity solver!
    Finds the MINIMUM `|D| <= ub_max` such that:
      - `x_in in D`, `y_out not in D`,
      - `T[D]` and `T[V \\ D]` are BOTH connected,
      - `t* = t_a ^ 1_D` extends to a proper 4-coloring `phi*` of `T`!
    Returns `(min_size, D_set)` or `(ub_max + 1, None)` if provably `UNSAT` for `|D| <= ub_max`!
    """
    V = T["V"]
    adj = T["adj"]
    # Note: whether we put x_in in D (`s_{x_in}=1, s_{y_out}=0`) when x_in=y0, y_out=x0:
    # `build_s_eps_clauses` only depends on undirected `{x0, y0}`!
    cls = build_s_eps_clauses(T, min(x_in, y_out), max(x_in, y_out), phi)
    # Pin WLOG gauge: s_{x_in} = 1 (in {2,3}), eps_{x_in} = 0; s_{y_out} = 0 (in {0,1}), eps_{y_out} = 0!
    cls.append((x_in + 1,))
    cls.append((-(V + x_in + 1),))
    cls.append((-(y_out + 1),))
    cls.append((-(V + y_out + 1),))

    s_lits = [v + 1 for v in range(V)]
    tot = ITotalizer(lits=s_lits, ubound=ub_max, top_id=2 * V)
    cls.extend(tot.cnf.clauses)

    solver = Solver(name="cadical195", bootstrap_with=cls)
    best_D = None
    best_sz = ub_max + 1

    try:
        # Linear / binary downward tightening from `ub_max` (or upward from 1! Upward from 2 stops at FIRST hit == exact min!)
        # WAIT: Upward `bound = 1, 2, ..., ub_max` is EVEN FASTER when `min |D|` is small (2..8), because small bounds
        # are tiny cardinality cubes (`UNSAT` in <0.1ms) and the VERY FIRST `SAT` is guaranteed to be the global minimum!
        for b in range(1, ub_max + 1):
            # rhs[b] is True when sum(s_lits) >= b + 1, so `-tot.rhs[b]` enforces `sum(s_lits) <= b`!
            assump = [-tot.rhs[b]] if b < len(tot.rhs) else []
            while solver.solve(assumptions=assump):
                mod = set(solver.get_model())
                D = {v for v in range(V) if (v + 1) in mod}
                D_bar = set(range(V)) - D
                assert len(D) <= b and x_in in D and y_out in D_bar

                comps_in = connected_components_of_subset(adj, D)
                comps_out = connected_components_of_subset(adj, D_bar)
                if len(comps_in) == 1 and len(comps_out) == 1:
                    # Double-verify proper 4-coloring & Jordan disk!
                    ta = [0 if c in (0, 1) else 1 for c in phi]
                    assert g3a.is_valid_primal_jordan_disk(T, min(x_in, y_out), max(x_in, y_out), ta, D)
                    return len(D), D

                # Add 100%-sound primal Steiner connectivity cuts (independent of `b`, valid globally!):
                for c_in in comps_in:
                    if x_in not in c_in:
                        ext_nb = {w for u in c_in for w in adj[u] if w not in c_in}
                        assert x_in not in ext_nb
                        solver.add_clause([-(v + 1) for v in c_in] + [w + 1 for w in ext_nb])
                for c_out in comps_out:
                    if y_out not in c_out:
                        ext_nb = {w for u in c_out for w in adj[u] if w not in c_out}
                        assert y_out not in ext_nb
                        solver.add_clause([v + 1 for v in c_out] + [-(w + 1) for w in ext_nb])
        return best_sz, best_D
    finally:
        solver.delete()
        tot.delete()


def exact_min_jordan_disk_both_teams(T: dict, x0: int, y0: int, phi: list[int]) -> tuple[int, set[int], str]:
    """Computes exact `m*(T, xy, phi) = min_{d in {a, b}, side in {x0, y0}} |D|`!"""
    V = T["V"]
    half = V // 2
    phi_b = [3 if c == 1 else (1 if c == 3 else c) for c in phi]

    best_sz = half + 1
    best_D = None
    best_tag = ""

    for tag, p_cur in (("a", phi), ("b", phi_b)):
        ub = min(half, best_sz - 1)
        if ub < 1:
            break
        for side_name, xin, yout in (("x", x0, y0), ("y", y0, x0)):
            ub = min(half, best_sz - 1)
            if ub < 1:
                break
            sz, D = find_exact_min_jordan_disk_one_side(T, xin, yout, p_cur, ub)
            if D is not None and sz < best_sz:
                best_sz = sz
                best_D = D
                best_tag = f"{tag}_{side_name}"
    assert best_D is not None, f"No Jordan disk of size <= V//2 found on {T['name']} xy=({x0},{y0})?!"
    return best_sz, best_D, best_tag


def coboundary_pruned_local_disk_search(
    T: dict, x_in: int, y_out: int, phi: list[int], max_sz: int, max_nodes: int = 12000
) -> tuple[str, int, set[int] | None]:
    """Constructive local connected-disk search WITHOUT enumerating global colorings:
    Grows a connected primal vertex set `D` starting from `{x_in}` (`|D| <= max_sz`, `y_out not in D`),
    maintaining `(s_v, eps_v)` unit propagation at each step!
    Returns `('FOUND'|'UNSAT'|'CAPPED', nodes_visited, D_found)`.
    """
    V = T["V"]
    adj = T["adj"]
    cls = build_s_eps_clauses(T, min(x_in, y_out), max(x_in, y_out), phi)
    db = g3b.compile_clause_db(2 * V, cls)
    ta = [0 if c in (0, 1) else 1 for c in phi]

    dist = [[-1] * V for _ in range(V)]
    for s in range(V):
        dist[s][s] = 0
        dq = deque([s])
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if dist[s][w] == -1:
                    dist[s][w] = dist[s][u] + 1
                    dq.append(w)

    nodes = 0
    capped = False

    def dfs(D: frozenset[int], forbidden_out: frozenset[int], assign: dict[int, int]):
        nonlocal nodes, capped
        if nodes >= max_nodes:
            capped = True
            return None
        nodes += 1
        rem_budget = max_sz - len(D)

        # Distance-budget pruning: every vertex w with min_{u in D} dist[u][w] > rem_budget MUST have s_w = 0!
        aug = dict(assign)
        for w in range(V):
            if w in aug:
                continue
            if min(dist[u][w] for u in D) > rem_budget:
                aug[w] = 0

        ok, prop = g3b.run_bcp_compiled(2 * V, db, aug)
        if not ok:
            return None

        # Check if any newly forced `s_w == 1` (`w < V`) is already in `forbidden_out`:
        # Also if `s_w == 1` is forced for a neighbor `w in N(D)`, we MUST add `w` to `D` automatically!
        changed_D = True
        D_cur = set(D)
        forb_cur = set(forbidden_out)
        while changed_D:
            changed_D = False
            if len(D_cur) > max_sz:
                return None
            for w in range(V):
                if w in prop:
                    if prop[w] == 1 and w not in D_cur:
                        if w in forb_cur:
                            return None
                        # If `w` is adjacent to `D_cur`, absorb it immediately into `D_cur`!
                        if any(nb in D_cur for nb in adj[w]):
                            D_cur.add(w)
                            changed_D = True
                    elif prop[w] == 0 and w not in forb_cur:
                        if w in D_cur:
                            return None
                        forb_cur.add(w)

        if len(D_cur) > max_sz:
            return None

        # Check if setting ALL remaining undecided `s_w = 0` (`D_final = D_cur`) already yields a valid Jordan disk!
        D_bar = set(range(V)) - D_cur
        if all(prop.get(w, 0) == 0 for w in D_bar):
            if fa4.is_connected_induced(adj, D_bar):
                test_asg = {**prop, **{w: 0 for w in D_bar}}
                ok_fin, _ = g3b.run_bcp_compiled(2 * V, db, test_asg)
                if ok_fin and g3a.is_valid_primal_jordan_disk(T, min(x_in, y_out), max(x_in, y_out), ta, D_cur):
                    return D_cur

        if len(D_cur) == max_sz:
            return None

        # Pick a frontier neighbor `w in N(D_cur) \\ (D_cur U forb_cur)`:
        # Prioritize any neighbor whose `s_w` is forced to `1` in `prop` (already absorbed above), else min-index neighbor
        frontier = sorted({nb for u in D_cur for nb in adj[u] if nb not in D_cur and nb not in forb_cur})
        if not frontier:
            return None
        w_pick = frontier[0]

        # Branch 1: include `w_pick` in `D` (`s_{w_pick} = 1`)
        res1 = dfs(frozenset(D_cur | {w_pick}), frozenset(forb_cur), {**prop, w_pick: 1})
        if res1 is not None:
            return res1
        # Branch 2: exclude `w_pick` from `D` (`s_{w_pick} = 0`)
        return dfs(frozenset(D_cur), frozenset(forb_cur | {w_pick}), {**prop, w_pick: 0})

    init_asg = {x_in: 1, V + x_in: 0, y_out: 0, V + y_out: 0}
    ans = dfs(frozenset({x_in}), frozenset({y_out}), init_asg)
    if ans is not None:
        return "FOUND", nodes, ans
    return ("CAPPED" if capped else "UNSAT"), nodes, None


def sample_both_sl_large(T: dict, target_n: int, seed: int):
    V = T["V"]
    raw = fa1.sample_coupled_colorings_sat(T, n_samples=target_n * 9, seed=seed)
    out = []
    seen = set()
    for x0, y0, z1, z2, phi in raw:
        sig = (x0, y0, tuple(phi))
        if sig in seen:
            continue
        seen.add(sig)
        ta = [0 if c in (0, 1) else 1 for c in phi]
        tb_t = [0 if c in (0, 3) else 1 for c in phi]
        if sa2.check_projection_unlocks(T, V, x0, y0, ta) or sa2.check_projection_unlocks(T, V, x0, y0, tb_t):
            continue
        out.append((x0, y0, z1, z2, phi, 2))
        if len(out) >= target_n:
            break
    return out


def audit_graph_gate3d(T: dict, states: list, tag: str, max_sac_samples: int = 80):
    t0 = time.perf_counter()
    V = T["V"]
    m_star_hist = Counter()
    sac_s_forced = []
    sac_tot_forced = []
    dead_z_sac_hist = Counter()
    local_nodes_list = []

    for idx, (x0, y0, z1, z2, phi, dk) in enumerate(states):
        msz, best_D, best_tag = exact_min_jordan_disk_both_teams(T, x0, y0, phi)
        m_star_hist[msz] += 1

        # Evaluate coupled `(s_v, eps_v)` SAC & local coboundary-pruned disk search on up to `max_sac_samples` states
        if idx < max_sac_samples:
            cls = build_s_eps_clauses(T, x0, y0, phi)
            # Check how many `(s_{z1}, s_{z2})` branches die under `(s_v, eps_v)` SAC!
            dead_z = 0
            best_sac_s = 0
            best_sac_tot = 0
            for b1 in (0, 1):
                for b2 in (0, 1):
                    init = {x0: 1, V + x0: 0, y0: 0, V + y0: 0, z1: b1, z2: b2}
                    # Verify eps_{z1} = eps_{z2} = 1 is forced immediately by pure BCP!
                    ok_bcp, asg_bcp = g3b.run_bcp(2 * V, cls, init)
                    if ok_bcp:
                        assert asg_bcp.get(V + z1) == 1 and asg_bcp.get(V + z2) == 1
                    ok_sac, asg_sac = g3b.run_flbcp(2 * V, cls, init)
                    if not ok_sac:
                        dead_z += 1
                    else:
                        s_cnt = sum(1 for v in range(V) if v in asg_sac)
                        best_sac_s = max(best_sac_s, s_cnt)
                        best_sac_tot = max(best_sac_tot, len(asg_sac))
            dead_z_sac_hist[dead_z] += 1
            sac_s_forced.append(best_sac_s)
            sac_tot_forced.append(best_sac_tot)

            # Run constructive local connected-disk search up to `msz` (with clean node cap):
            phi_b = [3 if c == 1 else (1 if c == 3 else c) for c in phi]
            tot_nodes = 0
            found_any = False
            hit_cap = False
            for b_cap in range(2, msz + 1):
                for p_cur in (phi, phi_b):
                    for xin, yout in ((x0, y0), (y0, x0)):
                        st_d, nds, _ = coboundary_pruned_local_disk_search(T, xin, yout, p_cur, b_cap, max_nodes=12000)
                        tot_nodes += nds
                        if st_d == "CAPPED":
                            hit_cap = True
                        elif st_d == "FOUND":
                            found_any = True
                            break
                    if found_any or hit_cap:
                        break
                if found_any or hit_cap:
                    break
            assert found_any or hit_cap, "Constructive local disk search missed optimal m* disk without hitting cap?!"
            local_nodes_list.append((found_any, tot_nodes))

    dt = time.perf_counter() - t0
    n = len(states)
    ns = len(sac_s_forced)
    print(f"\n=== [{tag}: {T['name']} (V={V}, BOTH_SL_tested={n})] ({dt:.2f}s) ===", flush=True)
    print(f"  [3D-i]  Exact `m* = min(|S|, |V\\S|)` histogram : {dict(sorted(m_star_hist.items()))} (max={max(m_star_hist)})", flush=True)
    print(f"  [3D-ii] `(s_v, eps_v)` SAC (`n={ns}`):", flush=True)
    print(f"          - Dead `(s_z1, s_z2)` branches (of 4)  : {dict(sorted(dead_z_sac_hist.items()))}", flush=True)
    print(f"          - Forced `s`-vars (of {V}) / total (of {2*V}): mean_s={sum(sac_s_forced)/ns:.2f} (max={max(sac_s_forced)}), mean_tot={sum(sac_tot_forced)/ns:.2f} (max={max(sac_tot_forced)})", flush=True)
    solved_loc = sum(1 for ok, _ in local_nodes_list if ok)
    nds_vals = [nds for _, nds in local_nodes_list]
    print(f"          - Local Connected-Disk Search (cap 12k): solved={solved_loc}/{ns}, mean_nodes={sum(nds_vals)/ns:.1f}, max_nodes={max(nds_vals)} (vs 2^{V}!)", flush=True)


def audit_planted_equatorial_disks(T: dict, n_target: int = 8, seed: int = 2026):
    """Adversarial Planted-Equatorial-Disk Stress Test:
    Uses CaDiCaL + `ITotalizer` to jointly synthesize genuine `BOTH_SL` states `(T, xy, phi)` generated
    by toggling an EQUATORIAL Jordan disk `D_planted` of size `|D_planted| = V // 2` (`Theta(V)`) on a
    Tait 4-coloring `psi*`, and then computes the TRUE global minimum `m*(T, xy, phi)`!
    Tests whether planting a `Theta(V)` Jordan disk forces `m* = Theta(V)` OR collapses to an `O(1)` shortcut!
    """
    import random
    V = T["V"]
    adj = T["adj"]
    half = V // 2
    ef = defaultdict(list)
    for fi, (a, b, c) in enumerate(T["faces"]):
        for u, w in ((a, b), (b, c), (c, a)):
            ef[(min(u, w), max(u, w))].append(fi)

    rng = random.Random(seed)
    edges = list(T["edges"])
    rng.shuffle(edges)
    results = []

    for x0, y0 in edges:
        if len(results) >= n_target:
            break
        f1, f2 = ef[(min(x0, y0), max(x0, y0))]
        z1 = next(v for v in T["faces"][f1] if v not in (x0, y0))
        z2 = next(v for v in T["faces"][f2] if v not in (x0, y0))
        if z2 in adj[z1]:
            continue

        cls = []
        for u, w in T["edges"]:
            if {u, w} != {x0, y0}:
                for b0 in (0, 1):
                    for b1 in (0, 1):
                        cls.append([
                            -(2 * u + 1) if b0 else (2 * u + 1),
                            -(2 * w + 1) if b0 else (2 * w + 1),
                            -(2 * u + 2) if b1 else (2 * u + 2),
                            -(2 * w + 2) if b1 else (2 * w + 2),
                        ])
            for b0 in (0, 1):
                for b1 in (0, 1):
                    cls.append([
                        -(2 * V + 2 * u + 1) if b0 else (2 * V + 2 * u + 1),
                        -(2 * V + 2 * w + 1) if b0 else (2 * V + 2 * w + 1),
                        -(2 * V + 2 * u + 2) if b1 else (2 * V + 2 * u + 2),
                        -(2 * V + 2 * w + 2) if b1 else (2 * V + 2 * w + 2),
                    ])
        for v in range(V):
            p1, q1, sv = 2 * v + 2, 2 * V + 2 * v + 2, 4 * V + v + 1
            cls += [[-p1, -q1, -sv], [p1, q1, -sv], [-p1, q1, sv], [p1, -q1, sv]]
        for v0 in (x0, y0):
            cls += [[-(2 * v0 + 1)], [-(2 * v0 + 2)]]
        for z in (z1, z2):
            cls += [[-(2 * z + 1)], [2 * z + 2]]
        cls += [[4 * V + x0 + 1], [-(4 * V + y0 + 1)]]

        s_lits = [4 * V + v + 1 for v in range(V)]
        tot = ITotalizer(lits=s_lits, ubound=half, top_id=5 * V + 2)
        tot_neg = ITotalizer(lits=[-l for l in s_lits], ubound=V - half, top_id=max(5 * V + 2, tot.top_id) + 2)
        cls.extend(tot.cnf.clauses)
        cls.extend(tot_neg.cnf.clauses)
        sol = Solver(name="cadical195", bootstrap_with=cls)
        # Exact cardinality |D_planted| == half (`<= half` via -tot.rhs[half] AND `>= half` via -tot_neg.rhs[V - half]):
        assumps = [-tot.rhs[half], -tot_neg.rhs[V - half]]

        for _ in range(30):
            if not sol.solve(assumptions=assumps):
                break
            md = set(sol.get_model())
            D = {v for v in range(V) if (4 * V + v + 1) in md}
            Dbar = set(range(V)) - D
            assert len(D) == half
            cin = connected_components_of_subset(adj, D)
            cout = connected_components_of_subset(adj, Dbar)
            if len(cin) == 1 and len(cout) == 1:
                phi = [(1 if (2 * v + 1) in md else 0) + (2 if (2 * v + 2) in md else 0) for v in range(V)]
                ta = [0 if c in (0, 1) else 1 for c in phi]
                tb_t = [0 if c in (0, 3) else 1 for c in phi]
                if not sa2.check_projection_unlocks(T, V, x0, y0, ta) and not sa2.check_projection_unlocks(T, V, x0, y0, tb_t):
                    msz, _, _ = exact_min_jordan_disk_both_teams(T, x0, y0, phi)
                    results.append((len(D), msz))
                sol.add_clause(
                    [-(2 * v + 1) if (2 * v + 1) in md else (2 * v + 1) for v in range(V)]
                    + [-(2 * v + 2) if (2 * v + 2) in md else (2 * v + 2) for v in range(V)]
                )
                if len(results) >= n_target:
                    break
                continue
            for c_in in cin:
                if x0 not in c_in:
                    ext = {w for u in c_in for w in adj[u] if w not in c_in}
                    sol.add_clause([-(4 * V + v + 1) for v in c_in] + [4 * V + w + 1 for w in ext])
            for c_out in cout:
                if y0 not in c_out:
                    ext = {w for u in c_out for w in adj[u] if w not in c_out}
                    sol.add_clause([4 * V + v + 1 for v in c_out] + [-(4 * V + w + 1) for w in ext])
        sol.delete()
        tot.delete()
        tot_neg.delete()

    print(f"  [PLANTED EQUATORIAL |D|={half:2d} on {T['name']:<24s} (V={V:2d})]: (planted_sz, TRUE_min_m*) = {results}", flush=True)


def main():
    t_all = time.perf_counter()
    print("====================================================================================", flush=True)
    print("TRACK 3 — GATE 3D: COUPLED `(s_v, eps_v)` SAC & EXACT `min(|S|, |V\\S|)` SCALING AUDIT", flush=True)
    print("====================================================================================", flush=True)

    err = hf.build_errera()
    tutte = dg.build_certified_tutte_46_triangulation()
    hb5 = fa3.pachner_kill_5cuts_to_i6c(dg.build_chiral_helical_barrel(5, [0, 1, 0, 1, 1], "HB5"), seed=75)
    hb5["name"] = "ChiralHB_L5_STRICT_I6C"

    # Cross-check exact `m*` histogram on Errera/Tutte/HB5 (exhaustive BOTH_SL!)
    for T in (err, tutte, hb5):
        sl, _, _ = g3a.extract_all_both_sl_states(T)
        audit_graph_gate3d(T, sl, "EXHAUSTIVE", max_sac_samples=60)

    # Long strictly-I6C barrels (polar length test!)
    hb_list = []
    for L_hb in (9, 12):
        pat = [0, 1] * (L_hb // 2) + ([1] if L_hb % 2 else [])
        hb_raw = dg.build_chiral_helical_barrel(L_hb, pat, f"ChiralHB_L{L_hb}")
        hb_i6c = fa3.pachner_kill_5cuts_to_i6c(hb_raw, seed=70 + L_hb)
        hb_i6c["name"] = f"ChiralHB_L{L_hb}_STRICT_I6C"
        assert fa4.certify_strict_i6c(hb_i6c)["strict_I6C"]
        hb_list.append(hb_i6c)
        sl_hb = sample_both_sl_large(hb_i6c, target_n=25, seed=300 + L_hb)
        audit_graph_gate3d(hb_i6c, sl_hb, "LONG-BARREL-I6C", max_sac_samples=25)

    # Large-V I6C, Goldberg, & Asymmetric spheres (V = 67, 71, 72, 87; > 100 BOTH_SL states total!)
    for T_lg, n_targ, sd in (
        (uc.build_t67(), 25, 401),
        (uc.build_v71_i6c(), 35, 402),
        (sa1.build_v71_consec7(), 35, 403),
        (uc.build_goldberg(2, 1), 25, 405),
        (uc.build_ring_d7_5r(), 25, 404),
    ):
        sl_lg = sample_both_sl_large(T_lg, target_n=n_targ, seed=sd)
        audit_graph_gate3d(T_lg, sl_lg, "LARGE-V", max_sac_samples=25)

    print("\n=== [ADVERSARIAL PLANTED-EQUATORIAL-DISK (`|D_planted| == V // 2`) SHORTCUT COLLAPSE TEST] ===", flush=True)
    for T_eq in (hb_list[1], uc.build_v71_i6c(), sa1.build_v71_consec7(), uc.build_goldberg(2, 1), uc.build_ring_d7_5r()):
        audit_planted_equatorial_disks(T_eq, n_target=8, seed=2026)

    print(f"\n[Gate 3D completed cleanly in {time.perf_counter()-t_all:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
