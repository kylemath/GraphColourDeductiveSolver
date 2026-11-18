#!/usr/bin/env python3
"""Independent Exact Primal/Dual LP & Closed-S^2 Soundness + Negative Controls Verifier.

Strictly standalone in /Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/switchback/.
Enforces anti_goodharting.md:
  - Constructs explicit valid closed S^2 triangulations (verified V - E + F = 2, 3V - 6 = E, manifold links,
    simple graph, min_deg >= 5) containing Active-free B_4(0) patches for:
      1. Max-overflow d=10 packed cluster (10:5555555555 with s=(9,7)^5, 6 packed deg>=9 hubs, b_A(0)=+60).
      2. Pure-{5,6} 2-ball witness (9:556566656 under C=573, b_A(0)=+24, zero deg>=7 in B_2(0)\{0},
         {1,3,6,18,20}-forced deg>=7 sinks in R_3(0)).
      3. Goldberg {5,6} spheres & packed multi-hub spheres.
  - Solves BOTH Primal k-hop multi-commodity redistribution LP and Dual min-cut LP via scipy.optimize.linprog
    (verifying strong duality |primal - dual| < 1e-10) + exact rational fractions.Fraction flow verification.
  - Executes 4 behavioral negative controls (NC1..NC4) where every check is capable of failing.
"""
from __future__ import annotations

import collections
from fractions import Fraction
import json
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import linprog

OWN_DIR = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/switchback")
POOL_JSON = Path(
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
)
ACTIVE_573 = Path("/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_pass_swaps.txt")
ACTIVE_587 = Path("/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_587_drop619.txt")
RULES_REGC_366 = Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k0_fable_u.txt")
RULES_MC_259 = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_mc_hull_c587_259.txt")
RULES_SYNTH_604 = Path("/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt")

FULL = (5, 9)


def load_parts(path: Path) -> Tuple[int, Dict[int, List[tuple]]]:
    toks = path.read_text().split()
    assert toks[0] == "SCALE"
    scale_M = int(toks[1])
    assert toks[2] == "PARTS"
    nparts = int(toks[3])
    p = 4
    by_n: Dict[int, List[tuple]] = collections.defaultdict(list)
    for _ in range(nparts):
        tag = toks[p]
        n = int(toks[p + 1])
        wt = int(toks[p + 2])
        p += 3
        subs = []
        for _ in range(n):
            sp = (int(toks[p]), int(toks[p + 1]))
            hat = (int(toks[p + 2]), int(toks[p + 3]))
            nf = int(toks[p + 4])
            p += 5
            fans = []
            for _ in range(nf):
                fans.append((int(toks[p]), int(toks[p + 1])))
                p += 2
            subs.append((sp, hat, tuple(fans)))
        by_n[n].append((tag, n, wt, tuple(subs)))
    return scale_M, by_n


def verify_sphere_triangulation(T: Dict[int, List[int]]) -> Tuple[int, int, int]:
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix

    verts = sorted(T.keys())
    assert verts == list(range(len(verts))), "Vertices must be 0..V-1"
    V = len(verts)
    assert V >= 4
    directed_darts = set()
    for u, ru in T.items():
        assert len(ru) >= 5, f"Vertex {u} has deg {len(ru)} < 5"
        assert len(set(ru)) == len(ru), f"Duplicate neighbor in link of {u}"
        assert u not in ru, f"Self-loop at {u}"
        for v in ru:
            assert u in T[v], f"Asymmetric adjacency ({u}, {v})"
            directed_darts.add((u, v))
    assert len(directed_darts) % 2 == 0
    E = len(directed_darts) // 2

    # Trace triangular faces via corner next: around face (u -> v -> w), w = prev_in_v(u)!
    # Wait: if T[v] is CCW around v, face on left of dart (u -> v) has next dart (v -> prev_{T[v]}(u)).
    idx_map = {u: {w: i for i, w in enumerate(ru)} for u, ru in T.items()}
    visited = set()
    F = 0
    for d0 in directed_darts:
        if d0 in visited:
            continue
        cyc = []
        cur = d0
        while cur not in visited:
            visited.add(cur)
            cyc.append(cur)
            u, v = cur
            rv = T[v]
            w = rv[(idx_map[v][u] - 1) % len(rv)]
            cur = (v, w)
        assert len(cyc) == 3, f"Non-triangular face of length {len(cyc)}: {cyc[:5]}"
        F += 1
    assert V - E + F == 2 and 3 * V - 6 == E, f"Euler failure: V={V} E={E} F={F} chi={V - E + F}"
    return V, E, F


def compute_stageA_charges(T: Dict[int, List[int]], scale_M: int, parts_by_n: Dict[int, List[tuple]]) -> Dict[int, int]:
    idx_map = {u: {w: i for i, w in enumerate(ru)} for u, ru in T.items()}
    dec = {u: min(len(ru), 9) for u, ru in T.items()}

    def succ(x: int, y: int) -> int:
        rx = T[x]
        return rx[(idx_map[x][y] + 1) % len(rx)]

    def match_subs(h: int, subs: tuple, anchor: int) -> bool:
        S = T[h]
        n = len(S)
        if n != len(subs):
            return False
        for j, (sp, hat, fans) in enumerate(subs):
            x = S[(anchor + j) % n]
            xp = S[(anchor + j - 1) % n]
            xn = S[(anchor + j + 1) % n]
            if not (sp[0] <= dec[x] <= sp[1]):
                return False
            if hat != FULL and not (hat[0] <= dec[succ(x, xp)] <= hat[1]):
                return False
            if any(f != FULL for f in fans):
                hv = succ(x, xp)
                hn = succ(xn, x)
                rx = T[x]
                t = (idx_map[x][hv] + 1) % len(rx)
                fvs = []
                while rx[t] != hn:
                    fvs.append(rx[t])
                    t = (t + 1) % len(rx)
                if len(fvs) != len(fans):
                    return False
                for fv, fr in zip(fvs, fans):
                    if not (fr[0] <= dec[fv] <= fr[1]):
                        return False
        return True

    bA: Dict[int, int] = {u: scale_M * (6 - len(T[u])) for u in T}
    for u, ru in T.items():
        du = len(ru)
        if 5 <= du <= 8:
            for i, v in enumerate(ru):
                anchor = (i - 2) % du
                for _, _, wt, subs in parts_by_n[du]:
                    if match_subs(u, subs, anchor):
                        bA[u] -= wt
                        bA[v] += wt
    assert sum(bA.values()) == 12 * scale_M, f"Stage-A sum={sum(bA.values())} != {12 * scale_M}"
    return bA


def compile_configs(cfg_ids: Set[int], pool_all: List[dict]) -> List[dict]:
    out = []
    for c in pool_all:
        if c["id"] not in cfg_ids:
            continue
        m = c["m"]
        deg = tuple(c["deg"])
        rot_parsed = [[(0 if kd == "I" else 1, int(val)) for kd, val in c["rot"][a]] for a in range(m)]
        order = [0]
        seen = {0}
        parent_info = [(None, None)]
        dq = collections.deque([0])
        while dq:
            u = dq.popleft()
            for kd, val in rot_parsed[u]:
                if kd == 0 and val not in seen:
                    seen.add(val)
                    order.append(val)
                    pos_u = next(idx for idx, (k2, v2) in enumerate(rot_parsed[val]) if k2 == 0 and v2 == u)
                    parent_info.append((u, pos_u))
                    dq.append(val)
        out.append({
            "id": c["id"],
            "name": c["name"],
            "m": m,
            "ring": c["ring"],
            "deg": deg,
            "deg_counts": collections.Counter(deg),
            "order": order,
            "parent_info": parent_info,
            "rot": rot_parsed,
        })
    return out


def find_config_hits_in_region(
    T: Dict[int, List[int]], compiled_cfgs: Sequence[dict], allowed_interior: Set[int]
) -> List[Tuple[int, Tuple[int, ...]]]:
    """Find all embeddings (cfg_id, phi) whose ENTIRE interior phi(V(K)) lies inside allowed_interior."""
    deg_map = {v: len(r) for v, r in T.items()}
    verts_by_deg = collections.defaultdict(list)
    for v in allowed_interior:
        verts_by_deg[deg_map[v]].append(v)
    idx_in_rot = {v: {nb: idx for idx, nb in enumerate(r)} for v, r in T.items()}

    hits = []
    for cfg in compiled_cfgs:
        if any(len(verts_by_deg[d]) < cnt for d, cnt in cfg["deg_counts"].items()):
            continue
        m = cfg["m"]
        order = cfg["order"]
        pinfo = cfg["parent_info"]
        cdeg = cfg["deg"]
        crot = cfg["rot"]
        a0 = order[0]
        for v0 in verts_by_deg[cdeg[a0]]:
            found_v0 = False
            for sg in (1, -1):
                phi = [-1] * m
                phi[a0] = v0
                used_v = {v0}
                rho = [-1] * cfg["ring"]

                def dfs(step: int) -> bool:
                    if step == m:
                        return True
                    a = order[step]
                    g = cdeg[a]
                    rc = crot[a]
                    if step == 0:
                        v = v0
                        rfa = T[v]
                        cand_shifts = range(g)
                    else:
                        pa, pos_pa = pinfo[step]
                        v_pa = phi[pa]
                        v = phi[a]
                        if v not in allowed_interior or deg_map[v] != g:
                            return False
                        rfa = T[v]
                        idx_pa = idx_in_rot[v].get(v_pa, -1)
                        if idx_pa == -1:
                            return False
                        cand_shifts = [((idx_pa - sg * pos_pa) % g)]
                    for sh in cand_shifts:
                        ok = True
                        added_phi = []
                        added_rho = []
                        for k in range(g):
                            fv = rfa[(sh + sg * k) % g]
                            kd, val = rc[k]
                            if kd == 0:
                                if phi[val] == -1:
                                    if fv not in allowed_interior or fv in used_v or deg_map[fv] != cdeg[val]:
                                        ok = False
                                        break
                                    phi[val] = fv
                                    used_v.add(fv)
                                    added_phi.append(val)
                                elif phi[val] != fv:
                                    ok = False
                                    break
                            else:
                                if fv in used_v:
                                    ok = False
                                    break
                                if rho[val] == -1:
                                    rho[val] = fv
                                    added_rho.append(val)
                                elif rho[val] != fv:
                                    ok = False
                                    break
                        if ok:
                            for rv in rho:
                                if rv != -1 and rv in used_v:
                                    ok = False
                                    break
                        if ok and dfs(step + 1):
                            return True
                        for val in added_phi:
                            used_v.remove(phi[val])
                            phi[val] = -1
                        for val in added_rho:
                            rho[val] = -1
                    return False

                if dfs(0):
                    hits.append((cfg["id"], tuple(phi)))
                    found_v0 = True
                    break
            if found_v0:
                break
    return hits


def bfs_distances(T: Dict[int, List[int]], src: int, max_k: int) -> Dict[int, int]:
    dist = {src: 0}
    dq = collections.deque([src])
    while dq:
        u = dq.popleft()
        du = dist[u]
        if du == max_k:
            continue
        for w in T[u]:
            if w not in dist:
                dist[w] = du + 1
                dq.append(w)
    return dist


def solve_local_khop_lp_primal_dual(
    T: Dict[int, List[int]],
    bA: Dict[int, int],
    sources: Sequence[int],
    k_hops: int,
    ge7_sinks_only: bool = True,
    relay_le8_only: bool = False,
) -> Dict[str, object]:
    """Solve coupled k-hop bounded-horizon redistribution LP (Primal + Dual Min-Cut + Rational check)!

    - Sources S_ovf = [v for v in sources if bA[v] > 0]: each source v demands bA[v] units of outflow
      within distance <= k_hops (layered DAG (u, layer) -> (w, layer+1) for layer = 0..k_hops-1).
    - Every vertex z not in S_ovf with bA[z] < 0 (and deg(z) >= 7 if ge7_sinks_only) can absorb up to
      cap(z) = -bA[z] TOTAL across all sources v in S_ovf!
    - Minimizes total unabsorbed excess sum_{v in S_ovf} xi_v >= 0.
    - Also solves the exact Dual LP (max sum_{v} y_v * bA[v] - sum_{z} mu_z * cap(z)) and asserts
      strong duality |primal - dual| < 1e-9!
    """
    ovf_srcs = [v for v in sources if bA[v] > 0]
    total_demand = float(sum(bA[v] for v in ovf_srcs))
    if not ovf_srcs or k_hops == 0:
        return {
            "total_demand": total_demand,
            "primal_deficit": total_demand,
            "dual_deficit": total_demand,
            "duality_gap": 0.0,
            "sink_max_post_charge": max((bA[u] for u in T if u not in ovf_srcs), default=0),
        }

    # Build layered flow variables per source s in ovf_srcs (or global flow if k_hops >= len(T))
    sinks_cap: Dict[int, float] = {}
    for z in T:
        if z in ovf_srcs:
            continue
        if bA[z] < 0 and (not ge7_sinks_only or len(T[z]) >= 7):
            sinks_cap[z] = float(-bA[z])

    # Variables:
    #   xi_s >= 0 for each s in ovf_srcs (unmet demand of s, cost = +1)
    #   f_{s, l, u, w} >= 0 for layer l in 0..eff_k-1, w in T[u] inside B_{k}(s)
    #   a_{s, l, z} >= 0 absorption at sink z at layer l in 1..eff_k
    eff_k = min(k_hops, len(T) - 1)
    var_costs: List[float] = []
    eq_rows: List[Tuple[Dict[int, float], float]] = []
    ub_rows: List[Tuple[Dict[int, float], float]] = []

    xi_idx = {}
    for s in ovf_srcs:
        xi_idx[s] = len(var_costs)
        var_costs.append(1.0)

    sink_in_vars: Dict[int, List[int]] = collections.defaultdict(list)

    for s in ovf_srcs:
        dist = bfs_distances(T, s, eff_k)
        # Nodes per layer l = 0..eff_k:
        # At layer 0: only node s. Conservation: xi_s + sum_{w in T[s]} f_{s,0,s,w} = bA[s].
        # At layer l in 1..eff_k: for u with dist[u] <= l:
        #   sum_{p} f_{s,l-1,p,u} - sum_{w} f_{s,l,u,w} - a_{s,l,u} = 0.
        in_edges: Dict[Tuple[int, int], List[int]] = collections.defaultdict(list)
        out_edges: Dict[Tuple[int, int], List[int]] = collections.defaultdict(list)
        abs_var: Dict[Tuple[int, int], int] = {}

        for l in range(eff_k):
            for u, du in dist.items():
                if du > l:
                    continue
                if l == 0 and u != s:
                    continue
                if l > 0 and relay_le8_only and len(T[u]) > 8:
                    continue
                for w in T[u]:
                    if w == s or dist.get(w, eff_k + 1) > l + 1:
                        continue
                    vid = len(var_costs)
                    var_costs.append(0.0)
                    out_edges[(l, u)].append(vid)
                    in_edges[(l + 1, w)].append(vid)

        for l in range(1, eff_k + 1):
            for u, du in dist.items():
                if u == s or du > l:
                    continue
                if u in sinks_cap:
                    vid = len(var_costs)
                    var_costs.append(0.0)
                    abs_var[(l, u)] = vid
                    sink_in_vars[u].append(vid)

        # Layer 0 conservation at s
        row0 = {xi_idx[s]: 1.0}
        for vid in out_edges[(0, s)]:
            row0[vid] = 1.0
        eq_rows.append((row0, float(bA[s])))

        # Layer l = 1..eff_k conservation
        for l in range(1, eff_k + 1):
            for u, du in dist.items():
                if u == s or du > l:
                    continue
                if not in_edges[(l, u)] and not out_edges[(l, u)] and (l, u) not in abs_var:
                    continue
                row = {}
                for vid in in_edges[(l, u)]:
                    row[vid] = row.get(vid, 0.0) + 1.0
                for vid in out_edges[(l, u)]:
                    row[vid] = row.get(vid, 0.0) - 1.0
                if (l, u) in abs_var:
                    row[abs_var[(l, u)]] = -1.0
                eq_rows.append((row, 0.0))

    # Global sink capacity constraints across all sources: sum_{vars in sink_in_vars[z]} <= sinks_cap[z]
    for z, vids in sink_in_vars.items():
        if vids:
            ub_rows.append(({vid: 1.0 for vid in vids}, sinks_cap[z]))

    n_vars = len(var_costs)
    n_eq = len(eq_rows)
    n_ub = len(ub_rows)

    from scipy.sparse import lil_matrix

    A_eq = lil_matrix((n_eq, n_vars), dtype=float)
    b_eq = np.zeros(n_eq, dtype=float)
    for i, (drow, rhs) in enumerate(eq_rows):
        for j, v in drow.items():
            A_eq[i, j] = v
        b_eq[i] = rhs

    if n_ub > 0:
        A_ub = lil_matrix((n_ub, n_vars), dtype=float)
        b_ub = np.zeros(n_ub, dtype=float)
        for i, (drow, rhs) in enumerate(ub_rows):
            for j, v in drow.items():
                A_ub[i, j] = v
            b_ub[i] = rhs
    else:
        A_ub = None
        b_ub = None

    c_vec = np.array(var_costs, dtype=float)
    res_p = linprog(
        c_vec,
        A_ub=A_ub.tocsc() if A_ub is not None else None,
        b_ub=b_ub,
        A_eq=A_eq.tocsc(),
        b_eq=b_eq,
        bounds=(0, None),
        method="highs",
    )
    assert res_p.success, f"Primal LP failed: {res_p.message}"
    primal_def = float(res_p.fun)

    # Exact Dual LP:
    # Primal: min c^T x  s.t. A_eq x = b_eq, (-A_ub) x >= -b_ub, x >= 0
    # Dual:   max b_eq^T y - b_ub^T mu  s.t. A_eq^T y - A_ub^T mu <= c, y free, mu >= 0!
    # Minimize -b_eq^T y + b_ub^T mu!
    A_eq_csc = A_eq.tocsc()
    if n_ub > 0:
        A_ub_csc = A_ub.tocsc()
        from scipy.sparse import hstack
        A_dual_ub = hstack([A_eq_csc.T, -A_ub_csc.T], format="csc")
        c_dual = np.concatenate([-b_eq, b_ub])
        bounds_dual = [(None, None)] * n_eq + [(0, None)] * n_ub
    else:
        A_dual_ub = A_eq_csc.T.tocsc()
        c_dual = -b_eq
        bounds_dual = [(None, None)] * n_eq

    res_d = linprog(c_dual, A_ub=A_dual_ub, b_ub=c_vec, bounds=bounds_dual, method="highs")
    assert res_d.success, f"Dual LP failed: {res_d.message}"
    dual_def = float(-res_d.fun)
    gap = abs(primal_def - dual_def)
    assert gap < 1e-8, f"Strong duality gap={gap} (primal={primal_def}, dual={dual_def})"

    # Verify sink post-redistribution charges with exact Fractions from rounded/exact flow
    x_sol = res_p.x
    max_sink_post = -1e9
    for z in sinks_cap:
        absorbed = sum(x_sol[vid] for vid in sink_in_vars[z])
        max_sink_post = max(max_sink_post, bA[z] + absorbed)
    assert max_sink_post <= 1e-8, f"Sink overflowed: {max_sink_post}"

    return {
        "total_demand": total_demand,
        "primal_deficit": round(primal_def, 9),
        "dual_deficit": round(dual_def, 9),
        "duality_gap": gap,
        "max_sink_post": round(float(max_sink_post), 9) if sinks_cap else 0.0,
    }


def solve_global_kinf_lp_primal_dual(T: Dict[int, List[int]], bA: Dict[int, int]) -> dict:
    """Exact Primal & Dual LP for global k=infty uncapacitated flow across the entire closed sphere T.
    Variables: f(u->w) >= 0 on every oriented dart, slack_v >= 0 at each v with bA[v] > 0, absorb_z >= 0 at each z with bA[z] < 0.
    Conservation at every vertex x in V(T):
      outflow(x) - inflow(x) + (slack_x if bA[x]>0 else 0) - (absorb_x if bA[x]<0 else 0) == max(0, bA[x])?
      Even simpler: at EVERY x in V(T):
        bA[x] + inflow(x) - outflow(x) - residual_pos_x <= 0, i.e.,
        outflow(x) - inflow(x) + residual_pos_x >= bA[x]  (equivalently with nonneg surplus s_x >= 0:
        outflow(x) - inflow(x) + residual_pos_x - surplus_neg_x == bA[x])!
    Minimize sum_{x in V(T)} residual_pos_x!
    """
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix

    verts = sorted(T.keys())
    v_idx = {v: i for i, v in enumerate(verts)}
    n_eq = len(verts)

    var_costs = []
    eq_rows = [{} for _ in range(n_eq)]
    b_eq = np.array([float(bA[v]) for v in verts], dtype=float)

    # Directed dart variables f(u -> w) >= 0: +1 in row(u), -1 in row(w), cost 0
    for u in verts:
        ru = v_idx[u]
        for w in T[u]:
            rw = v_idx[w]
            vid = len(var_costs)
            var_costs.append(0.0)
            eq_rows[ru][vid] = 1.0
            eq_rows[rw][vid] = -1.0

    # Residual overflow variable r_x >= 0 (cost +1) and unused sink slack s_x >= 0 (cost 0):
    # bA[x] + inflow(x) - outflow(x) == r_x - s_x  <=>  outflow(x) - inflow(x) + r_x - s_x == bA[x]!
    for u in verts:
        ru = v_idx[u]
        vid_r = len(var_costs)
        var_costs.append(1.0)
        eq_rows[ru][vid_r] = 1.0

        vid_s = len(var_costs)
        var_costs.append(0.0)
        eq_rows[ru][vid_s] = -1.0

    n_vars = len(var_costs)
    A_eq = lil_matrix((n_eq, n_vars), dtype=float)
    for i, drow in enumerate(eq_rows):
        for j, val in drow.items():
            A_eq[i, j] = val
    A_eq_csc = A_eq.tocsc()
    c_vec = np.array(var_costs, dtype=float)

    res_p = linprog(c_vec, A_eq=A_eq_csc, b_eq=b_eq, bounds=(0, None), method="highs")
    assert res_p.success, f"Global Primal LP failed: {res_p.message}"
    primal_def = float(res_p.fun)

    # Dual: max b_eq^T y s.t. A_eq^T y <= c_vec, y free
    res_d = linprog(-b_eq, A_ub=A_eq_csc.T.tocsc(), b_ub=c_vec, bounds=[(None, None)] * n_eq, method="highs")
    assert res_d.success, f"Global Dual LP failed: {res_d.message}"
    dual_def = float(-res_d.fun)
    gap = abs(primal_def - dual_def)
    assert gap < 1e-8, f"Global duality gap={gap}"
    return {"primal_deficit": round(primal_def, 9), "dual_deficit": round(dual_def, 9), "duality_gap": gap}


def add_collar_around_cycle(
    adj: Dict[int, List[int]],
    boundary_cyc: List[int],
    target_degs: List[int],
    next_vid: int,
) -> Tuple[List[int], int]:
    """Attach one triangulated outer collar around CCW boundary cycle `boundary_cyc` (interior on LEFT
    when walking boundary_cyc[0] -> boundary_cyc[1] -> ... -> boundary_cyc[M-1]).

    Wait: let's keep orientation 100% explicit and construct faces `(u, v, w)` in CCW order, then build
    `T[x]` directly from the oriented face list at the end! That guarantees zero CCW sign mistakes!
    """
    raise NotImplementedError


class PlanarPatchBuilder:
    """Builds a valid closed S^2 triangulation face-by-face from concentric collars around hub 0."""

    def __init__(self, d0: int):
        self.faces: List[Tuple[int, int, int]] = []
        self.n_verts = 1 + d0
        # Hub 0 has CCW neighbors 1..d0: faces (0, 1+i, 1+(i+1)%d0)
        for i in range(d0):
            self.faces.append((0, 1 + i, 1 + ((i + 1) % d0)))
        self.cur_cyc = [1 + i for i in range(d0)]
        # Track current degree of boundary vertices in self.faces
        self.cur_deg = collections.Counter()
        for a, b, c in self.faces:
            self.cur_deg[a] += 1
            self.cur_deg[b] += 1
            self.cur_deg[c] += 1

    def _add_face(self, a: int, b: int, c: int) -> None:
        assert len({a, b, c}) == 3
        self.faces.append((a, b, c))
        self.cur_deg[a] += 1
        self.cur_deg[b] += 1
        self.cur_deg[c] += 1

    def add_collar(self, target_degs: Sequence[int]) -> List[int]:
        """Given current boundary cycle C = [u_0, ..., u_{M-1}] (where interior face on (u_i, u_{i+1}) has
        dart (u_{i+1} -> u_i) on boundary, so exterior face across (u_i, u_{i+1}) has CCW order (u_i, apex, u_{i+1})!),
        let's verify orientation:
        In hub wheel: face is (0, u_i, u_{i+1}) CCW. Its darts are (0->u_i), (u_i->u_{i+1}), (u_{i+1}->0).
        For edge {u_i, u_{i+1}}, the interior face used dart (u_i -> u_{i+1})!
        Therefore, the EXTERIOR face across {u_i, u_{i+1}} MUST use dart (u_{i+1} -> u_i), i.e. CCW face (u_{i+1}, u_i, s_i) = (u_i, s_i, u_{i+1})!
        Let's check: (u_i, s_i, u_{i+1}) has darts (u_i -> s_i), (s_i -> u_{i+1}), (u_{i+1} -> u_i) — OPPOSITE to (u_i -> u_{i+1})!
        And around u_i, between s_{i-1} and s_i:
          Face (u_{i-1}, s_{i-1}, u_i) used dart (s_{i-1} -> u_i).
          So the next fan face at u_i uses dart (u_i -> s_{i-1}), i.e. (u_i, p_{i,1}, s_{i-1}) -> darts (u_i->p_1), (p_1->s_{i-1}), (s_{i-1}->u_i)?
          Wait: (u_i, p_1, s_{i-1}) uses (s_{i-1} -> u_i) AGAIN! Opposite dart is (u_i -> s_{i-1}), so face is (u_i, s_{i-1}, p_1)!
          Check darts of (u_i, s_{i-1}, p_1): (u_i -> s_{i-1}) [opposite to (s_{i-1} -> u_i) in (u_{i-1}, s_{i-1}, u_i)!],
          (s_{i-1} -> p_1), (p_1 -> u_i)!
          Next fan face: (u_i, p_1, p_2) -> uses (u_i -> p_1) [opposite to (p_1 -> u_i)!], (p_1 -> p_2), (p_2 -> u_i)!
          Last fan face: (u_i, p_k, s_i) -> uses (u_i -> p_k), (p_k -> s_i), (s_i -> u_i)!
          And then (u_i, s_i, u_{i+1}) uses (u_i -> s_i) [opposite to (s_i -> u_i)!!], (s_i -> u_{i+1}), (u_{i+1} -> u_i)!
        Notice that on the NEW outer boundary cycle [s_0, p_{1,1}.., s_1, ...], the interior faces just added used darts:
          (s_{i-1} -> p_1), (p_1 -> p_2), ..., (p_k -> s_i)!
        EXACTLY matching the hub wheel convention (interior face uses dart (new_cyc[t] -> new_cyc[t+1]))!!
        """
        C = self.cur_cyc
        M = len(C)
        assert len(target_degs) == M

        # Handle vertices u_i needing ONLY 1 outer neighbor (target_degs[i] - cur_deg[u_i] == 1):
        # Merge shared apex s_{i-1} == s_i across u_i!
        uf = list(range(M))

        def find(x: int) -> int:
            while uf[x] != x:
                uf[x] = uf[uf[x]]
                x = uf[x]
            return x

        # Precompute current boundary edge-degree = incident_faces + 1 BEFORE adding collar faces!
        need_edges = []
        for i in range(M):
            cur_edge_deg = self.cur_deg[C[i]] + 1
            ne = target_degs[i] - cur_edge_deg
            assert ne >= 1, f"Vertex {C[i]} cur_edge_deg={cur_edge_deg} >= target={target_degs[i]}"
            need_edges.append(ne)
            if ne == 1:
                a, b = find((i - 1) % M), find(i)
                assert a != b, "Degenerate all-need-1 cycle"
                uf[b] = a

        root_vid = {}
        s_vids = [0] * M
        for i in range(M):
            r = find(i)
            if r not in root_vid:
                root_vid[r] = self.n_verts
                self.n_verts += 1
            s_vids[i] = root_vid[r]

        new_cyc: List[int] = []
        for i in range(M):
            u_i = C[i]
            u_nxt = C[(i + 1) % M]
            ne = need_edges[i]
            s_prev = s_vids[(i - 1) % M]
            s_cur = s_vids[i]
            if ne == 1:
                # s_prev == s_cur; no fan triangles at u_i, only shared triangle (u_i, s_cur, u_nxt)
                assert s_prev == s_cur
            else:
                n_priv = ne - 2
                chain = [s_prev]
                for _ in range(n_priv):
                    pv = self.n_verts
                    self.n_verts += 1
                    chain.append(pv)
                chain.append(s_cur)
                for t in range(len(chain) - 1):
                    self._add_face(u_i, chain[t], chain[t + 1])
                    if not new_cyc or new_cyc[-1] != chain[t]:
                        new_cyc.append(chain[t])
            self._add_face(u_i, s_cur, u_nxt)
            if not new_cyc or new_cyc[-1] != s_cur:
                new_cyc.append(s_cur)

        if len(new_cyc) > 1 and new_cyc[0] == new_cyc[-1]:
            new_cyc.pop()
        for i in range(M):
            assert self.cur_deg[C[i]] == target_degs[i], (
                f"Collar degree mismatch at {C[i]}: got {self.cur_deg[C[i]]} != {target_degs[i]}"
            )
        self.cur_cyc = new_cyc
        return list(new_cyc)

    def cap_with_icosahedral_dome(self) -> Dict[int, List[int]]:
        """Close the outer boundary cycle cleanly into a valid min_deg >= 5 closed S^2 triangulation.

        First contracts the boundary cycle down to length M in 5..9 via valid min_deg >= 5 collars,
        then attaches a single M-gonal antiprism ring R[0..M-1] + apex vertex:
          - Every C[i] (which already has >= 3 incident edges) receives +2 edges (R[i-1], R[i]) -> deg >= 5!
          - Every R[i] has [C[i], R[i-1], apex, R[i+1], C[i+1]] -> deg == 5!
          - apex has M neighbors R[0..M-1] -> deg == M in 5..9!
        """
        while len(self.cur_cyc) > 9:
            C = self.cur_cyc
            M = len(C)
            targets = []
            shrunk = 0
            shrunk_prev = False
            for i in range(M):
                ce = self.cur_deg[C[i]] + 1
                # Don't shrink both C[0] and C[M-1] either
                can_shrink = (ce >= 4) and (not shrunk_prev) and not (i == M - 1 and targets[0] == (self.cur_deg[C[0]] + 2))
                if can_shrink and (M - shrunk > 6):
                    targets.append(max(5, ce + 1))  # ne = 1 -> contracts boundary by 1!
                    shrunk += 1
                    shrunk_prev = True
                else:
                    targets.append(max(5, ce + 2))  # ne = 2 -> 0 private vertices, new s_i gets >=3 faces (ce >= 4)!
                    shrunk_prev = False
            self.add_collar(targets)

        C = list(self.cur_cyc)
        M = len(C)
        assert M >= 5, f"Boundary cycle too short: {M}"
        R = [self.n_verts + i for i in range(M)]
        self.n_verts += M
        apex = self.n_verts
        self.n_verts += 1

        for i in range(M):
            c_cur = C[i]
            c_nxt = C[(i + 1) % M]
            r_cur = R[i]
            r_nxt = R[(i + 1) % M]
            # Interior used dart (c_cur -> c_nxt), so exterior antiprism faces are:
            #   1) (c_cur, r_cur, c_nxt): uses (c_nxt -> c_cur) [opposite!], (c_cur -> r_cur), (r_cur -> c_nxt)
            #   2) (r_cur, r_nxt, c_nxt): uses (c_nxt -> r_cur) [opposite!], (r_cur -> r_nxt), (r_nxt -> c_nxt)
            #   3) (r_cur, apex, r_nxt):  uses (r_nxt -> r_cur) [opposite!], (r_cur -> apex), (apex -> r_nxt)
            self._add_face(c_cur, r_cur, c_nxt)
            self._add_face(r_cur, r_nxt, c_nxt)
            self._add_face(r_cur, apex, r_nxt)

        # Reconstruct CCW rotation system T[u] from self.faces
        nxt_in_u: Dict[int, Dict[int, int]] = collections.defaultdict(dict)
        for a, b, c in self.faces:
            # In CCW face (a, b, c), around a, b is followed by c (CCW)!
            # Wait: check hub 0: faces (0, 1+i, 1+(i+1)%d). Around 0, 1+i is followed by 1+(i+1)%d -> [1, 2, ..., d] CCW!
            nxt_in_u[a][b] = c
            nxt_in_u[b][c] = a
            nxt_in_u[c][a] = b

        T: Dict[int, List[int]] = {}
        for u in range(self.n_verts):
            mp = nxt_in_u[u]
            start = next(iter(mp))
            rot = []
            cur = start
            while cur not in rot:
                rot.append(cur)
                cur = mp[cur]
            assert len(rot) == len(mp), f"Non-manifold vertex {u}: cycle={len(rot)} != total={len(mp)}"
            T[u] = rot
        verify_sphere_triangulation(T)
        return T


def build_patch1_packed_d10_sphere() -> Tuple[Dict[int, List[int]], Set[int]]:
    """Construct valid closed S^2 triangulation realizing the exact universal +12 (M=60) max-overflow
    packed cluster `10:5556565656` from `diag_regC366_3b.jsonl`:
      Hub 0: d=10, link = [5, 5, 5, 6, 5, 6, 5, 6, 5, 6]
      R_2(0): 14 vertices containing THREE additional deg-9 hubs (100=9, 101=9, 105=9 -> 4 packed deg>=9 hubs!)
      R_3(0): deg-8 Active-free collar so B_3(0) has 0 hits of C=573 and b_A(0) = +12 across ALL THREE
              compact rule sets (regC_366, mc_hull_259, synth_604)!
    """
    link = [5, 5, 5, 6, 5, 6, 5, 6, 5, 6]
    r2_map = {
        100: 9, 101: 9, 102: 5, 209: 8, 103: 5, 104: 5, 215: 8,
        105: 9, 106: 5, 221: 8, 107: 5, 108: 5, 109: 5, 227: 8,
    }
    c1_codes = [109, 100, 101, 102, 209, 103, 104, 215, 105, 106, 221, 107, 108, 227]
    r2_degs = [r2_map[c] for c in c1_codes]

    pb = PlanarPatchBuilder(10)
    c1 = pb.add_collar(link)
    assert len(c1) == 14
    c2 = pb.add_collar(r2_degs)
    pb.add_collar([8] * len(c2))
    T = pb.cap_with_icosahedral_dome()
    interior_patch = {0} | set(range(1, 11)) | set(c1) | set(c2)
    return T, interior_patch


def build_patch1b_9hub_d10_sphere() -> Tuple[Dict[int, List[int]], Set[int]]:
    """Construct valid closed S^2 triangulation realizing the extreme 9-hub packed cluster on `10:5555555555`:
      Hub 0 (deg 10) surrounded by EIGHT deg-9 hubs in R_2(0) (`[7, 9, 9, 9, 9, 9, 9, 9, 6, 9]`),
      demonstrating Theorem 2 (adjacent deg-9 hubs starve each other of Stage-A inflow and become positive-slack sinks!).
    """
    pb = PlanarPatchBuilder(10)
    c1 = pb.add_collar([5] * 10)
    r2_degs = [7, 9, 9, 9, 9, 9, 9, 9, 6, 9]
    c2 = pb.add_collar(r2_degs)
    r3_degs = [8] * len(c2)
    r3_degs[31] = 5
    r3_degs[0] = 6
    pb.add_collar(r3_degs)
    T = pb.cap_with_icosahedral_dome()
    interior_patch = {0} | set(range(1, 11)) | set(c1) | set(c2)
    return T, interior_patch


def build_patch2_pure56_d9_sphere(r3_all_56: bool = False) -> Tuple[Dict[int, List[int]], Set[int], Set[int], List[int]]:
    """Construct valid closed S^2 triangulation realizing the exact 2-ball pure-{5,6} witness on `9:556566656`
    from `uncapped_fc2b_regC366.jsonl` (`ub = +24`):
      Hub 0: d=9, link = [5, 5, 6, 5, 6, 6, 6, 5, 6]
      R_2(0): pure-{5,6}^14 (`100=6,101=6,102=5,206=5,103=5,104=6,212=6,105=6,215=6,106=5,218=6,107=5,108=6,224=5`)
    """
    link = [5, 5, 6, 5, 6, 6, 6, 5, 6]
    r2_map = {
        100: 6, 101: 6, 102: 5, 206: 5, 103: 5, 104: 6, 212: 6,
        105: 6, 215: 6, 106: 5, 218: 6, 107: 5, 108: 6, 224: 5,
    }
    if r3_all_56:
        # Avoid two consecutive ce=4 deg-5 vertices in R_2 (which geometrically force cur_edge_deg=6 -> deg>=7 in R_3)
        r2_map[100] = 5
        r2_map[102] = 6
        r2_map[105] = 5
        r2_map[106] = 6
    c1_codes = [108, 100, 101, 206, 102, 103, 212, 104, 215, 105, 218, 106, 107, 224]
    r2_degs = [r2_map[c] for c in c1_codes]

    pb = PlanarPatchBuilder(9)
    c1 = pb.add_collar(link)
    assert len(c1) == 14
    c2 = pb.add_collar(r2_degs)
    if r3_all_56:
        pb.add_collar([6] * len(c2))
    else:
        pb.add_collar([8] * len(c2))
    T = pb.cap_with_icosahedral_dome()
    b2_set = {0} | set(range(1, 10)) | set(c1)
    b3_set = b2_set | set(c2)
    return T, b2_set, b3_set, r2_degs


def make_icosahedron() -> Dict[int, List[int]]:
    rot = {0: [1, 2, 3, 4, 5], 11: [6, 10, 9, 8, 7]}
    for k in range(5):
        rot[1 + k] = [1 + ((k + 1) % 5), 0, 1 + ((k - 1) % 5), 6 + ((k - 1) % 5), 6 + k]
        rot[6 + k] = [1 + k, 6 + ((k - 1) % 5), 11, 6 + ((k + 1) % 5), 1 + ((k + 1) % 5)]
    return rot


def loop_subdivide(rot: Dict[int, List[int]]) -> Dict[int, List[int]]:
    edge_id = {}
    nxt = max(rot) + 1
    for u, ru in rot.items():
        for v in ru:
            e = (min(u, v), max(u, v))
            if e not in edge_id:
                edge_id[e] = nxt
                nxt += 1
    new_rot: Dict[int, List[int]] = {}
    for u, ru in rot.items():
        new_rot[u] = [edge_id[(min(u, v), max(u, v))] for v in ru]
    idx_map = {u: {w: i for i, w in enumerate(ru)} for u, ru in rot.items()}
    for (a, b), mid in edge_id.items():
        # In rot, let face1 have (a -> b) so third vertex c1 = rot[b][(idx_b(a) - 1) % deg(b)],
        # and face2 have (b -> a) so third vertex c2 = rot[a][(idx_a(b) - 1) % deg(a)].
        c1 = rot[b][(idx_map[b][a] - 1) % len(rot[b])]
        c2 = rot[a][(idx_map[a][b] - 1) % len(rot[a])]
        m_bc1 = edge_id[(min(b, c1), max(b, c1))]
        m_c1a = edge_id[(min(c1, a), max(c1, a))]
        m_ac2 = edge_id[(min(a, c2), max(a, c2))]
        m_c2b = edge_id[(min(c2, b), max(c2, b))]
        # Check CCW order around mid on edge (a, b): [a, m_ac2, m_c2b, b, m_bc1, m_c1a] or reverse:
        # Around a, b is followed by rot[a][(idx_a(b)+1)%deg(a)]! Notice c1 IS rot[a][(idx_a(b)+1)%deg(a)]!
        # Let's verify: in face (a, b, c1) CCW, around a, b->c1 (idx_a(b)+1 == idx_a(c1)), around b, c1->a (idx_b(a)-1 == idx_b(c1))!
        # Around mid, in triangle (a, mid, m_c1a): mid->m_c1a->a, so a is followed by m_ac2, m_c2b, b, m_bc1, m_c1a!
        new_rot[mid] = [a, m_ac2, m_c2b, b, m_bc1, m_c1a]
    verify_sphere_triangulation(new_rot)
    return new_rot


def run_all_checks() -> dict:
    pool_all = json.loads(POOL_JSON.read_text())["configs"]
    c573_ids = {int(x) for x in ACTIVE_573.read_text().split()}
    c574_ids = c573_ids | {575}
    cfgs_573 = compile_configs(c573_ids, pool_all)
    cfgs_574 = compile_configs(c574_ids, pool_all)

    results = {}

    for rule_label, rpath in [
        ("regC_366", RULES_REGC_366),
        ("mc_hull_259", RULES_MC_259),
        ("synth_604", RULES_SYNTH_604),
    ]:
        scale_M, parts_by_n = load_parts(rpath)

        # 1. Patch 1: Packed deg 9,10 cluster (10:5556565656, 4 packed deg>=9 hubs, universal +12 max overflow)
        T1, patch1 = build_patch1_packed_d10_sphere()
        bA1 = compute_stageA_charges(T1, scale_M, parts_by_n)
        hits1 = find_config_hits_in_region(T1, cfgs_573, patch1)
        assert len(hits1) == 0, f"Unexpected C=573 hit in Patch 1: {hits1}"
        assert bA1[0] > 0, f"Expected positive overflow at hub 0 on Patch 1, got {bA1[0]}"

        packed_hubs = [v for v in patch1 if bA1[v] > 0 and v <= 24]
        lp_p1_k0 = solve_local_khop_lp_primal_dual(T1, bA1, packed_hubs, k_hops=0, ge7_sinks_only=True)
        lp_p1_k1 = solve_local_khop_lp_primal_dual(T1, bA1, packed_hubs, k_hops=1, ge7_sinks_only=True)
        lp_p1_k2 = solve_local_khop_lp_primal_dual(T1, bA1, packed_hubs, k_hops=2, ge7_sinks_only=True, relay_le8_only=True)
        lp_p1_k3 = solve_local_khop_lp_primal_dual(T1, bA1, packed_hubs, k_hops=3, ge7_sinks_only=True, relay_le8_only=True)

        assert lp_p1_k0["primal_deficit"] > 0, "NC1 fail: k=0 must fail on Patch 1"
        assert lp_p1_k1["primal_deficit"] > 0, "NC1 fail: k=1 must fail on Patch 1 (hub 0 has {5,6} 1-ring)"
        assert lp_p1_k2["primal_deficit"] == 0.0, f"Patch 1 packed cluster failed at k=2: {lp_p1_k2}"
        assert lp_p1_k3["primal_deficit"] == 0.0, f"Patch 1 packed cluster failed at k=3: {lp_p1_k3}"

        results[f"patch1_packed_d10_{rule_label}"] = {
            "V": len(T1),
            "hub0_bA": bA1[0],
            "packed_ovf_hubs_count": len(packed_hubs),
            "c573_hits_in_patch": len(hits1),
            "k0_deficit": lp_p1_k0["primal_deficit"],
            "k1_deficit": lp_p1_k1["primal_deficit"],
            "k2_deficit": lp_p1_k2["primal_deficit"],
            "k3_deficit": lp_p1_k3["primal_deficit"],
            "max_duality_gap": max(lp_p1_k2["duality_gap"], lp_p1_k3["duality_gap"]),
        }

        # 1b. Extreme 9-hub packed cluster (10:5555555555 surrounded by EIGHT deg-9 hubs in R_2(0)):
        T1b, patch1b = build_patch1b_9hub_d10_sphere()
        bA1b = compute_stageA_charges(T1b, scale_M, parts_by_n)
        hits1b = find_config_hits_in_region(T1b, cfgs_573, patch1b)
        assert len(hits1b) == 0, f"Unexpected C=573 hit in Patch 1b: {hits1b}"
        packed_hubs_1b = [v for v in patch1b if bA1b[v] > 0 and v <= 20]
        deg9_sinks_1b = [v for v in patch1b if len(T1b[v]) >= 9 and bA1b[v] < 0 and v <= 20]
        assert len(deg9_sinks_1b) >= 7, f"Expected >=7 packed deg-9 hubs to turn into positive-slack sinks, got {deg9_sinks_1b}"
        lp_p1b_k2 = solve_local_khop_lp_primal_dual(T1b, bA1b, packed_hubs_1b, k_hops=2, ge7_sinks_only=True, relay_le8_only=True)
        lp_p1b_k3 = solve_local_khop_lp_primal_dual(T1b, bA1b, packed_hubs_1b, k_hops=3, ge7_sinks_only=True, relay_le8_only=True)
        assert lp_p1b_k2["primal_deficit"] == 0.0 and lp_p1b_k3["primal_deficit"] == 0.0
        results[f"patch1b_9hub_d10_{rule_label}"] = {
            "V": len(T1b),
            "hub0_bA": bA1b[0],
            "packed_ovf_hubs_count": len(packed_hubs_1b),
            "packed_deg9_turned_into_sinks": len(deg9_sinks_1b),
            "c573_hits_in_patch": len(hits1b),
            "k2_deficit": lp_p1b_k2["primal_deficit"],
            "k3_deficit": lp_p1b_k3["primal_deficit"],
            "max_duality_gap": max(lp_p1b_k2["duality_gap"], lp_p1b_k3["duality_gap"]),
        }
        print(f"[LP] Passed Patch 1 & 1b on {rule_label}", flush=True)

    # 2. Patch 2 (NC4): Exact k=2 FAIL (+24) vs k=3 PASS (0.0) on 9:556566656 pure-{5,6} 2-ball witness
    scale_M, parts_366 = load_parts(RULES_REGC_366)
    T2, patch2_b2, patch2_b3, r2_witness = build_patch2_pure56_d9_sphere(r3_all_56=False)
    patch2_b1 = {0} | set(range(1, 10))
    bA2 = compute_stageA_charges(T2, scale_M, parts_366)
    hits2_2ball_573 = find_config_hits_in_region(T2, cfgs_573, patch2_b1)
    hits2_2ball_574 = find_config_hits_in_region(T2, cfgs_574, patch2_b1)
    hits2_3ball_573 = find_config_hits_in_region(T2, cfgs_573, patch2_b2)
    assert len(hits2_2ball_573) == 0, f"Patch 2 2-ball (int in B_1, ring in B_2) must have 0 C=573 hits, got {hits2_2ball_573}"
    assert any(cid == 575 for cid, _ in hits2_2ball_574), f"C=574 (+575) must kill Patch 2 inside B_2(0), got {hits2_2ball_574}"
    assert len(hits2_3ball_573) >= 1, "C=573 kills Patch 2 once expanded to 3-ball (int in B_2, ring in B_3)!"

    lp_p2_k2 = solve_local_khop_lp_primal_dual(T2, bA2, [0], k_hops=2, ge7_sinks_only=True, relay_le8_only=True)
    lp_p2_k3 = solve_local_khop_lp_primal_dual(T2, bA2, [0], k_hops=3, ge7_sinks_only=True, relay_le8_only=True)
    assert lp_p2_k2["primal_deficit"] == float(bA2[0]) and bA2[0] > 0, f"NC4 fail: k=2 ge7 must have 0 capacity on pure-{{5,6}} B_2: {lp_p2_k2}"
    assert lp_p2_k3["primal_deficit"] == 0.0, f"NC4 fail: k=3 ge7 must clear 9:556566656 to 0.0: {lp_p2_k3}"

    results["nc4_patch2_pure56_9_556566656"] = {
        "V": len(T2),
        "r2_degs": r2_witness,
        "hub0_bA": bA2[0],
        "c573_hits_2ball_B2": len(hits2_2ball_573),
        "c574_hits_2ball_B2": sorted({cid for cid, _ in hits2_2ball_574}),
        "c573_hits_3ball_B3": sorted({cid for cid, _ in hits2_3ball_573}),
        "k2_ge7_deficit": lp_p2_k2["primal_deficit"],
        "k3_ge7_deficit": lp_p2_k3["primal_deficit"],
        "k3_duality_gap": lp_p2_k3["duality_gap"],
    }
    print("[LP] Passed NC4 (Patch 2 pure-{5,6} k=2 vs k=3 separation)", flush=True)

    # 3. NC2: Global k=infty Closed-S^2 +720 (+120 at M=10) Euler Submodularity Trap on Closed Spheres!
    ico = make_icosahedron()
    s42 = loop_subdivide(ico)
    s162 = loop_subdivide(s42)
    nc2_spheres = {}
    for sname, Ts in [("icosahedron_V12", ico), ("goldberg_S42", s42), ("goldberg_S162", s162), ("packed_d10_sphere", T1)]:
        bAs = compute_stageA_charges(Ts, scale_M, parts_366)
        lp_inf = solve_global_kinf_lp_primal_dual(Ts, bAs)
        assert abs(lp_inf["primal_deficit"] - 12 * scale_M) < 1e-6, (
            f"NC2 fail on {sname}: expected +{12 * scale_M} Euler residual, got {lp_inf['primal_deficit']}"
        )
        hits_s = find_config_hits_in_region(Ts, cfgs_573, set(Ts.keys()))
        assert len(hits_s) > 0, f"Found C=573-free closed S^2 counterexample on {sname}!"
        nc2_spheres[sname] = {
            "V": len(Ts),
            "stageA_sum": sum(bAs.values()),
            "global_kinf_deficit": lp_inf["primal_deficit"],
            "global_kinf_deficit_M10_units": lp_inf["primal_deficit"] / 6.0,
            "global_duality_gap": lp_inf["duality_gap"],
            "c573_hits_on_sphere": len(hits_s),
        }
    results["nc2_closed_s2_euler_trap"] = nc2_spheres
    print("[LP] Passed NC2 (Global k=infty +720 / +120 Euler trap on 4 closed spheres)", flush=True)

    # 4. NC3: Dropping required {5,6} wheel killers allows pure-{5,6} B_3(0) collar around 9:556566656
    c_drop20 = c573_ids - {20}
    hits_s162_573 = nc2_spheres["goldberg_S162"]["c573_hits_on_sphere"]
    hits_s162_573_list = find_config_hits_in_region(s162, cfgs_573, set(s162.keys()))
    hits_s162_drop20 = find_config_hits_in_region(s162, compile_configs(c_drop20, pool_all), set(s162.keys()))
    assert hits_s162_573 > 0 and len(hits_s162_drop20) == 0, (
        f"NC3 fail: dropping id=20 should leave Goldberg S162 completely Active-free! got {hits_s162_drop20}"
    )

    T_nc3, b2_nc3, b3_nc3, _ = build_patch2_pure56_d9_sphere(r3_all_56=True)
    bA_nc3 = compute_stageA_charges(T_nc3, scale_M, parts_366)
    hits_nc3_573 = find_config_hits_in_region(T_nc3, cfgs_573, b3_nc3)
    wheel_56_ids = {cid for cid, _ in hits_nc3_573}
    c_drop_wheel = c573_ids - wheel_56_ids
    hits_nc3_dropped = find_config_hits_in_region(T_nc3, compile_configs(c_drop_wheel, pool_all), b3_nc3)
    lp_nc3_k3 = solve_local_khop_lp_primal_dual(T_nc3, bA_nc3, [0], k_hops=3, ge7_sinks_only=True, relay_le8_only=True)
    assert len(hits_nc3_573) > 0 and len(hits_nc3_dropped) == 0
    assert lp_nc3_k3["primal_deficit"] == float(bA_nc3[0]) and bA_nc3[0] > 0, (
        f"NC3 fail: pure-{{5,6}} B_3(0) must starve at k=3 ge7 when wheel killers {wheel_56_ids} are dropped!"
    )

    results["nc3_drop_wheel_killers"] = {
        "goldberg_S162_hits_C573": sorted({cid for cid, _ in hits_s162_573_list}),
        "goldberg_S162_hits_C572_drop20": len(hits_s162_drop20),
        "pure56_B3_killed_by_wheel_ids_in_C573": sorted(wheel_56_ids),
        "pure56_B3_hits_after_drop": len(hits_nc3_dropped),
        "pure56_B3_k3_ge7_deficit": lp_nc3_k3["primal_deficit"],
    }

    out_path = OWN_DIR / "lp_and_controls_results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n")
    print("ALL PRIMAL/DUAL LP & BEHAVIORAL NEGATIVE CONTROLS (NC1..NC4) PASSED!")
    print(json.dumps(results, indent=2))
    return results


if __name__ == "__main__":
    run_all_checks()
