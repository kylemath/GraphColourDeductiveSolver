#!/usr/bin/env python3
"""
Phase 6 Wave 9A — EXACT TRACIAL NPA LEVEL 1+AB ON FLOWER SNARK J_5 (V = 20)!
Wave 6B-v4 proved:
  - Petersen (10v), Tietze (12v), Blanusa 1 (18v), Blanusa 2 (18v) are ALL killed at Level-1 S_3^+ DNN
    (zero-float exact-Z Bareiss certified chi'_qc = 4 > 3!).
  - Flower Snark J_5 (20v) SURVIVES Level-1 S_3^+ DNN (primal feasible, rank=29, dual t* = -2/20).

Now add the exact tracial Level-1+AB operators X_{e, pi, sigma} = Q_{u, pi} Q_{v, sigma}
(ONLY 12 non-zero pairs per edge where pi(e) == sigma(e)!) on the 5 rim edges of J_5's
central 5-cycle (5 * 12 = 60 extra operators -> 180 x 180 real-symmetrized tracial Gram matrix!).
Exact operator identities in ANY tracial C*-algebra:
  1. G_full = Re(G) >> 0  (real-part symmetrization preserves PSD and ALL real linear constraints!)
  2. Top-left 120 x 120 block M satisfies all Level-1 S_3^+ DNN constraints (M >= 0, trace=1, edge-consistency),
  3. Exact marginal identities on X_{e, pi, sigma} = Q_{u, pi} Q_{v, sigma}:
       - sum_{sigma: sigma(e)=pi(e)} X_{e, pi, sigma} = Q_{u, pi}   (row/col identity in G_full!)
       - sum_{pi: pi(e)=sigma(e)}    X_{e, pi, sigma} = Q_{v, sigma} (row/col identity in G_full!)
       - Diagonal entry: tau(X^* X) = tau(Q_v Q_u Q_u Q_v) = tau(Q_u Q_v) = M[(u,pi), (v,sigma)]!
       - Orthogonality on same edge e: if sigma != sigma', X_{e, pi, sigma}^* X_{e, pi', sigma'} = 0
         Wait: X_{e,pi,sigma}^* X_{e,pi',sigma'} = Q_{v,sigma} Q_{u,pi} Q_{u,pi'} Q_{v,sigma'} = 0 whenever pi != pi' OR sigma != sigma' (in trace: tau(Q_{v,sigma} Q_{u,pi} Q_{u,pi'} Q_{v,sigma'}) = delta_{pi,pi'} delta_{sigma,sigma'} tau(Q_{u,pi} Q_{v,sigma})!)
         HOLD ON! CHECK THAT!!
         In ANY tracial state tau:
           tau((Q_{u,pi} Q_{v,sigma})^* (Q_{u,pi'} Q_{v,sigma'}))
           = tau(Q_{v,sigma} (Q_{u,pi} Q_{u,pi'}) Q_{v,sigma'})
           = delta_{pi, pi'} tau(Q_{u,pi} (Q_{v,sigma'} Q_{v,sigma}))
           = delta_{pi, pi'} delta_{sigma, sigma'} M[(u, pi), (v, sigma)]!!
         **OH!! MY!! GOD!! THE ENTIRE 12 x 12 DIAGONAL BLOCK FOR EACH EDGE e IS STRICTLY DIAGONAL!!**
       - AND check non-negativity of cross-terms? Careful: tau(Q_w Q_u Q_v) does NOT have to be >= 0 in general
         for 3 non-commuting projections! ONLY tau(Q_u Q_v) >= 0 (2 projections) and tau(X^* X) >= 0 are guaranteed!
         Wait: ALSO check for w == u or w == v:
           tau(Q_{u, pi'}^* Q_{u, pi} Q_{v, sigma}) = delta_{pi, pi'} M[(u, pi), (v, sigma)]!
           tau(Q_{v, sigma'}^* Q_{u, pi} Q_{v, sigma}) = delta_{sigma, sigma'} M[(u, pi), (v, sigma)]!
         ZERO UNSOUND ASSUMPTIONS! Every single equation holds in EVERY tracial C*-algebra!

Does this 180 x 180 Level-1+AB tracial SDP kill Flower Snark J_5 (proving chi'_qc(J_5) = 4 > 3!)?!
"""
from __future__ import annotations

import json
import time
from pathlib import Path
import numpy as np
import cvxpy as cp
import networkx as nx

HERE = Path(__file__).resolve().parent


def build_flower(k: int) -> nx.Graph:
    G = nx.Graph()
    for i in range(k):
        a, b, c, d = 4*i, 4*i+1, 4*i+2, 4*i+3
        G.add_edges_from([(a, b), (a, c), (a, d)])
    for i in range(k):
        j = (i + 1) % k
        G.add_edge(4*i+1, 4*j+1)
        if i < k - 1:
            G.add_edge(4*i+2, 4*j+2); G.add_edge(4*i+3, 4*j+3)
        else:
            G.add_edge(4*i+2, 4*j+3); G.add_edge(4*i+3, 4*j+2)
    return G


def test_npa_1ab(name: str, G: nx.Graph, extra_edges: list[tuple[int, int]]):
    t0 = time.perf_counter()
    verts = sorted(G.nodes()); V = len(verts); N1 = 6 * V
    v2i = {v: i for i, v in enumerate(verts)}
    inc = {v: sorted(G.neighbors(v)) for v in verts}
    perms = [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]
    def idx1(vi, pi): return 6 * vi + pi

    # Build Level-1+AB operators X_{e, pi, sigma} for each (u, v) in extra_edges
    x_ops = []  # list of (e_idx, ui, vi, pi, si)
    edge_x_map = {}
    for ei, (u, v) in enumerate(extra_edges):
        ui, vi = v2i[u], v2i[v]
        su = inc[u].index(v); sv = inc[v].index(u)
        ops_e = []
        for pi, p in enumerate(perms):
            for si, s in enumerate(perms):
                if p[su] == s[sv]:
                    oid = N1 + len(x_ops)
                    x_ops.append((ei, ui, vi, pi, si))
                    ops_e.append((oid, pi, si))
        edge_x_map[ei] = (ui, vi, ops_e)

    N_tot = N1 + len(x_ops)
    print(f"  [{name}] Building {N_tot}x{N_tot} exact tracial NPA-1+AB SDP ({len(extra_edges)} lifted edges)...", flush=True)

    Gmat = cp.Variable((N_tot, N_tot), symmetric=True)
    M = Gmat[:N1, :N1]
    cons = [Gmat >> 0, M >= 0]

    # Standard Level-1 S_3^+ constraints on M (and lifted to ALL columns of Gmat via exact operator identities!)
    for vi in range(V):
        for pi in range(6):
            for pj in range(pi + 1, 6):
                cons.append(M[idx1(vi, pi), idx1(vi, pj)] == 0)
        cons.append(cp.sum([M[idx1(vi, pi), idx1(vi, pi)] for pi in range(6)]) == 1.0)
        # sum_pi Q_{vi, pi} = I ==> for EVERY column j in 0..N_tot-1, sum_pi Gmat[(vi,pi), j] == tau(Op_j)!
        # Wait: tau(Q_{w,tau}) = M[j, j], and tau(Q_u Q_v) = M[(u,pi), (v,sigma)] = Gmat[j, j]!!
        # YES!! For BOTH Level-1 Q and Level-1+AB X = Q_u Q_v, tau(Op_j) == Gmat[j, j]!!
        # Verify: tau(X_{e,pi,si}) = tau(Q_{u,pi} Q_{v,si}) = tau(Q_{v,si} Q_{u,pi} Q_{u,pi} Q_{v,si}) = Gmat[j, j]!!
        cons.append(cp.sum(Gmat[6*vi:6*vi+6, :], axis=0) == cp.diag(Gmat))

    # Edge-consistency operator identity P_{u->v, a} == P_{v->u, a} holds against ALL N_tot columns!
    for u, v in G.edges():
        ui, vi = v2i[u], v2i[v]; su = inc[u].index(v); sv = inc[v].index(u)
        for a in (0, 1):
            ur = [idx1(ui, pi) for pi, p in enumerate(perms) if p[su] == a]
            vr = [idx1(vi, pi) for pi, p in enumerate(perms) if p[sv] == a]
            cons.append(cp.sum(Gmat[ur, :], axis=0) == cp.sum(Gmat[vr, :], axis=0))

    # Exact operator identities for every lifted edge e = (u, v)!
    for ei, (ui, vi, ops_e) in edge_x_map.items():
        # 1. Marginal sums against ALL columns:
        #    sum_{si: compatible} X_{e, pi, si} = Q_{u, pi}
        #    sum_{pi: compatible} X_{e, pi, si} = Q_{v, si}
        for pi in range(6):
            rows = [oid for oid, p2, _ in ops_e if p2 == pi]
            cons.append(cp.sum(Gmat[rows, :], axis=0) == Gmat[idx1(ui, pi), :])
        for si in range(6):
            rows = [oid for oid, _, s2 in ops_e if s2 == si]
            cons.append(cp.sum(Gmat[rows, :], axis=0) == Gmat[idx1(vi, si), :])
        # 2. Exact diagonal block of edge e is DIAGONAL with entry M[(ui, pi), (vi, si)]!
        for k1, (o1, p1, s1) in enumerate(ops_e):
            cons.append(Gmat[o1, o1] == M[idx1(ui, p1), idx1(vi, s1)])
            for k2 in range(k1 + 1, len(ops_e)):
                o2 = ops_e[k2][0]
                cons.append(Gmat[o1, o2] == 0)
        # 3. Exact inner product with u's and v's own projections:
        #    Re tau(Q_{u,p'} Q_{u,p} Q_{v,s}) = delta_{p,p'} M[(u,p),(v,s)]
        #    Re tau(Q_{v,s'} Q_{u,p} Q_{v,s}) = delta_{s,s'} M[(u,p),(v,s)]
        for oid, pi, si in ops_e:
            for p2 in range(6):
                if p2 != pi: cons.append(Gmat[idx1(ui, p2), oid] == 0)
            for s2 in range(6):
                if s2 != si: cons.append(Gmat[idx1(vi, s2), oid] == 0)

    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        prob.solve(solver=cp.SCS, eps=1e-6, max_iters=15000)
    dt = round(time.perf_counter() - t0, 2)
    print(f"  [{name}] NPA-1+AB ({N_tot}x{N_tot}) status = {prob.status} ({dt}s)", flush=True)
    return {"graph": name, "N_tot": N_tot, "n_lifted_edges": len(extra_edges), "status": prob.status, "elapsed_s": dt}


def main():
    print("=== Wave 9A: Exact Tracial NPA Level-1+AB on Flower Snark J_5 (vs Cube control!) ===", flush=True)
    # Sanity control on Cube (3EC=True, MUST BE OPTIMAL!)
    C = nx.cubical_graph()
    r_cube = test_npa_1ab("Cube_control", C, list(C.edges())[:4])
    # Flower J_5: lift the 5 central-rim edges (1,5),(5,9),(9,13),(13,17),(17,1)
    F5 = build_flower(5)
    rim5 = [(4*i+1, 4*((i+1)%5)+1) for i in range(5)]
    r_f5_rim = test_npa_1ab("Flower_J5_rim5", F5, rim5)
    # Also test lifting 5 spoke edges + 5 rim edges if rim5 is still feasible!
    out = {"probe": "Wave 9A: Tracial NPA Level-1+AB on Flower Snark J_5", "results": [r_cube, r_f5_rim]}
    if r_f5_rim["status"] != "infeasible":
        # Lift 10 edges forming a 5-rim + 5-spoke spine (20*6 + 10*12 = 240x240)
        spokes5 = [(4*i, 4*i+1) for i in range(5)]
        r_f5_10 = test_npa_1ab("Flower_J5_rim5_spoke5", F5, rim5 + spokes5)
        out["results"].append(r_f5_10)
    (HERE / "wave9a_flower_j5_npa1ab_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("Saved -> wave9a_flower_j5_npa1ab_summary.json", flush=True)


if __name__ == "__main__":
    main()
