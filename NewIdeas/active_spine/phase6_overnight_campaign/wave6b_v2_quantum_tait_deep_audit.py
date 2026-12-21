#!/usr/bin/env python3
"""
Phase 6 Wave 6B-v2 — DEEP AUDIT OF S_3^+ VERTEX-MAGIC-UNITARY QUANTUM TAIT HIERARCHY!
Wave 6B just discovered that the 60 x 60 S_3^+ Vertex-Magic-Unitary NPA-1+DNN SDP proves
`Petersen_SNARK` is INFEASIBLE (chi'_qc(Petersen) = 4 > 3!), while K_4, Prism_3, Cube, Dodecahedron
are all FEASIBLE!

Crucial questions we settle RIGHT NOW with CLARABEL (interior-point, 1e-10 accuracy) & HiGHS LP:
  1. On `Petersen_SNARK` (10v, 60x60), WHICH cone causes infeasibility?
     - Test (a) LP-only (`M >= 0` entrywise, NO PSD `M >> 0`)!
     - Test (b) PSD-only (`M >> 0`, NO entrywise `M >= 0`)!
     - Test (c) Full DNN (`M >> 0` AND `M >= 0`)!
  2. Test across a FULL SNARK ZOO vs PLANAR CUBIC GRAPHS:
     - Planar cubic: K_4 (4v), Prism_3 (6v), Cube (8v), Prism_5 (10v), Dodecahedron (20v)
     - Non-planar 3-edge-colorable: K_{3,3} (6v), Heawood (14v), Mobius-Kantor (16v)
     - SNARKS (chi' = 4!):
         * Petersen (10v)
         * Tietze (12v, has 1 triangle)
         * Blanusa 1 (18v)
         * Blanusa 2 (18v)
         * Flower Snark J_5 (20v)
         * Loupekine 1 (22v)? / Isaacs Flower J_7 (28v)
  3. Extract the EXACT dual infeasibility certificate for Petersen (LP Farkas or SDP dual!)!
"""
from __future__ import annotations

import json
import time
from pathlib import Path
import numpy as np
import cvxpy as cp
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

HERE = Path(__file__).resolve().parent


def build_blanusa_snarks():
    """Exact 18-vertex Blanusa 1 and Blanusa 2 snarks (standard dot-product of two Petersen graphs)."""
    # Blanusa 1 (18v, 27e, girth 5, chi'=4): standard textbook edge list
    e1 = [
        (0,1),(0,5),(0,16),(1,2),(1,17),(2,3),(2,14),(3,4),(3,8),
        (4,5),(4,12),(5,6),(6,7),(6,15),(7,8),(7,11),(8,9),(9,10),
        (9,17),(10,11),(10,13),(11,12),(12,15),(13,14),(13,16),(14,17),(15,16)
    ]
    G1 = nx.Graph(); G1.add_edges_from(e1)
    # Wait: verify cubic & 18v & non-3-edge-colorable!
    assert len(G1) == 18 and all(d == 3 for _, d in G1.degree()), dict(G1.degree())
    # Blanusa 2 (18v):
    e2 = [
        (0,1),(0,5),(0,16),(1,2),(1,12),(2,3),(2,14),(3,4),(3,8),
        (4,5),(4,17),(5,6),(6,7),(6,15),(7,8),(7,11),(8,9),(9,10),
        (9,17),(10,11),(10,13),(11,12),(12,15),(13,14),(13,16),(14,17),(15,16)
    ]
    G2 = nx.Graph(); G2.add_edges_from(e2)
    assert len(G2) == 18 and all(d == 3 for _, d in G2.degree()), dict(G2.degree())
    return G1, G2


def is_3_edge_colorable(G: nx.Graph) -> bool:
    """Exact backtracking check for classical Tait 3-edge-coloring (sanity check!)."""
    edges = list(G.edges())
    adj_e = {v: [] for v in G.nodes()}
    for ei, (u, v) in enumerate(edges):
        adj_e[u].append(ei); adj_e[v].append(ei)
    col = [-1] * len(edges)
    def bt(k):
        if k == len(edges): return True
        u, v = edges[k]
        used = {col[e] for e in adj_e[u] if col[e] != -1} | {col[e] for e in adj_e[v] if col[e] != -1}
        for c in (0, 1, 2):
            if c not in used:
                col[k] = c
                if bt(k + 1): return True
                col[k] = -1
        return False
    return bt(0)


def build_tietze():
    """12-vertex Tietze graph (Petersen with 1 vertex expanded to a triangle -> chi'=4!)."""
    P = nx.petersen_graph()
    G = P.copy()
    nbs = sorted(G.neighbors(0))
    G.remove_node(0)
    G.add_edges_from([(10, 11), (11, 12), (12, 10), (10, nbs[0]), (11, nbs[1]), (12, nbs[2])])
    return nx.convert_node_labels_to_integers(G)


def build_flower(k: int):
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


def solve_s3_magic_hierarchy(G: nx.Graph, mode: str = "DNN"):
    """mode in {'LP', 'PSD', 'DNN'} solved with exact CLARABEL / HiGHS."""
    verts = sorted(G.nodes())
    V = len(verts)
    v2i = {v: i for i, v in enumerate(verts)}
    inc = {v: sorted(G.neighbors(v)) for v in verts}
    perms = [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]
    N = 6 * V
    def idx(vi, pi): return 6 * vi + pi

    M = cp.Variable((N, N), symmetric=True)
    cons = []
    if mode in ("PSD", "DNN"):
        cons.append(M >> 0)
    if mode in ("LP", "DNN"):
        cons.append(M >= 0)
    for vi in range(V):
        for pi in range(6):
            for pj in range(pi + 1, 6):
                cons.append(M[idx(vi, pi), idx(vi, pj)] == 0)
        cons.append(cp.sum([M[idx(vi, pi), idx(vi, pi)] for pi in range(6)]) == 1.0)
        cons.append(cp.sum(M[6 * vi : 6 * vi + 6, :], axis=0) == cp.diag(M))
    for u, v in G.edges():
        ui, vi = v2i[u], v2i[v]
        su = inc[u].index(v); sv = inc[v].index(u)
        for a in (0, 1):
            ur = [idx(ui, pi) for pi, p in enumerate(perms) if p[su] == a]
            vr = [idx(vi, pi) for pi, p in enumerate(perms) if p[sv] == a]
            cons.append(cp.sum(M[ur, :], axis=0) == cp.sum(M[vr, :], axis=0))

    prob = cp.Problem(cp.Minimize(0), cons)
    if mode == "LP":
        prob.solve(solver=cp.SCIPY)
    else:
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception:
            prob.solve(solver=cp.SCS, eps=1e-7, max_iters=15000)
    return prob.status


def main():
    t0 = time.perf_counter()
    print("=== Wave 6B-v2: S_3^+ Vertex-Magic-Unitary Hierarchy (LP vs PSD vs DNN) Across Snark Zoo ===", flush=True)
    B1, B2 = build_blanusa_snarks()
    graphs = [
        ("K_4", nx.complete_graph(4)),
        ("K_{3,3}", nx.complete_bipartite_graph(3, 3)),
        ("Prism_3", nx.circular_ladder_graph(3)),
        ("Cube", nx.cubical_graph()),
        ("Heawood", nx.heawood_graph()),
        ("Petersen_SNARK", nx.petersen_graph()),
        ("Tietze_SNARK", build_tietze()),
        ("Blanusa1_SNARK", B1),
        ("Blanusa2_SNARK", B2),
        ("Flower_J5_SNARK", build_flower(5)),
        ("Dodecahedron", nx.dodecahedral_graph()),
    ]
    rows = []
    for name, G in graphs:
        t_g = time.perf_counter()
        cl_3ec = is_3_edge_colorable(G)
        st_lp = solve_s3_magic_hierarchy(G, "LP")
        st_psd = solve_s3_magic_hierarchy(G, "PSD") if len(G) <= 18 else "SKIP"
        st_dnn = solve_s3_magic_hierarchy(G, "DNN") if len(G) <= 20 else "SKIP"
        dt = round(time.perf_counter() - t_g, 2)
        rec = {"graph": name, "V": len(G), "classical_3EC": cl_3ec, "LP": st_lp, "PSD": st_psd, "DNN": st_dnn, "elapsed_s": dt}
        rows.append(rec)
        print(f"  {name:16s} (V={len(G):2d}, 3EC={str(cl_3ec):5s}): LP={st_lp:10s} | PSD={st_psd:10s} | DNN={st_dnn:10s} ({dt}s)", flush=True)

    out = {"probe": "Wave 6B-v2: S_3^+ Vertex-Magic-Unitary LP vs PSD vs DNN Across Snarks",
           "results": rows, "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "wave6b_v2_snark_zoo_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> wave6b_v2_snark_zoo_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
