#!/usr/bin/env python3
"""
Phase 6 Wave 6B-v4 — TRUE VERIFIED SNARKS (3EC == False!) IN S_3^+ VERTEX-MAGIC-UNITARY DNN HIERARCHY!
Constructs TRUE snarks via Isaacs' exact dot-product (Blanusa 1 & 2, 18v) + Flower Snark J_5 (20v)
+ Loupekine / Double-Star? Assert EVERY snark has `is_3_edge_colorable(G) == False` (zero typos!),
then tests BOTH Primal DNN feasibility AND Exact Dual interior margin t* via CLARABEL!
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path
import numpy as np
import cvxpy as cp
import networkx as nx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import wave6b_v2_quantum_tait_deep_audit as w6b2  # noqa: E402
import wave6b_v3_certify_petersen_dnn_dual as w6b3  # noqa: E402


def dot_product_snark(G1: nx.Graph, e1_a, e1_b, G2: nx.Graph, u2, v2, twist: bool = False) -> nx.Graph:
    """
    Isaacs' exact snark dot-product G1 . G2 (always yields a TRUE snark when G1, G2 are snarks!):
      - In G1, remove TWO non-adjacent edges e1_a = (a, b) and e1_b = (c, d).
      - In G2, remove TWO adjacent vertices u2, v2 (sharing edge (u2, v2)), leaving 2 free half-edges
        from u2's other neighbors (x1, x2) and 2 free half-edges from v2's other neighbors (y1, y2).
      - Connect (a, x1), (b, x2), (c, y1), (d, y2) (or twisted (a, x1), (b, y1), (c, x2), (d, y2))!
    For G1 = G2 = Petersen (10v): |V| = 10 + 10 - 2 = 18v -> EXACT Blanusa 1 & Blanusa 2 snarks!
    """
    H1 = nx.convert_node_labels_to_integers(G1)
    H2 = nx.convert_node_labels_to_integers(G2)
    off = len(H1)
    G = nx.Graph()
    for u, v in H1.edges():
        if {u, v} == set(e1_a) or {u, v} == set(e1_b):
            continue
        G.add_edge(u, v)
    nbs_u2 = [w for w in H2.neighbors(u2) if w != v2]
    nbs_v2 = [w for w in H2.neighbors(v2) if w != u2]
    assert len(nbs_u2) == 2 and len(nbs_v2) == 2
    for u, v in H2.edges():
        if u in (u2, v2) or v in (u2, v2):
            continue
        G.add_edge(off + u, off + v)
    a, b = e1_a; c, d = e1_b
    x1, x2 = off + nbs_u2[0], off + nbs_u2[1]
    y1, y2 = off + nbs_v2[0], off + nbs_v2[1]
    if not twist:
        G.add_edges_from([(a, x1), (b, x2), (c, y1), (d, y2)])
    else:
        G.add_edges_from([(a, x1), (b, y1), (c, x2), (d, y2)])
    G = nx.convert_node_labels_to_integers(G)
    assert all(deg == 3 for _, deg in G.degree())
    return G


def main():
    t0 = time.perf_counter()
    print("=== Wave 6B-v4: TRUE VERIFIED SNARKS (3EC == False!) in S_3^+ Vertex-Magic-Unitary DNN ===", flush=True)
    P = nx.petersen_graph()
    # Find two non-adjacent edges at distance 1 vs distance 2 in Petersen -> gives BOTH Blanusa 1 and Blanusa 2!
    # In Petersen, outer 5-cycle 0-1-2-3-4-0, spokes (i, i+5), inner star 5-7-9-6-8-5:
    #   - Distance-1 non-adjacent edges: (0, 1) and (2, 3) -> Blanusa 2 (or 1)
    #   - Antipodal / non-adjacent edges: (0, 1) and (7, 9) -> Blanusa 1 (or 2)
    B_type1 = dot_product_snark(P, (0, 1), (2, 3), P, 0, 1, twist=False)
    B_type2 = dot_product_snark(P, (0, 1), (7, 9), P, 0, 1, twist=False)
    F5 = w6b2.build_flower(5)
    # Verify ALL THREE are TRUE snarks (3EC == False!) and non-isomorphic!
    for nm, G in [("True_Blanusa_A", B_type1), ("True_Blanusa_B", B_type2), ("Flower_J5_SNARK", F5)]:
        c3 = w6b2.is_3_edge_colorable(G)
        girth = min(len(c) for c in nx.minimum_cycle_basis(G))
        print(f"  Verified {nm:16s}: V={len(G)}, E={G.number_of_edges()}, 3EC={c3} (MUST BE False!), girth={girth}", flush=True)
        assert not c3, f"{nm} is 3-edge-colorable!!"
    print(f"  Blanusa A ~= B? {nx.is_isomorphic(B_type1, B_type2)}", flush=True)

    # Test LP feasibility AND Dual DNN infeasibility (t* > 0 => DNN INFEASIBLE; t* <= 0 => DNN FEASIBLE!)
    results = []
    for nm, G in [("True_Blanusa_A", B_type1), ("True_Blanusa_B", B_type2), ("Flower_J5_SNARK", F5)]:
        st_lp = w6b2.solve_s3_magic_hierarchy(G, "LP")
        # Run dual test (much faster & directly gives exact-Z Bareiss cert if infeasible!)
        r_dual = w6b3.certify_dnn_infeasible_exact_z(nm, G)
        r_dual["LP_status"] = st_lp
        results.append(r_dual)
        print(f"  ==> {nm:16s}: LP={st_lp}, dual_t*={r_dual.get('t_star', r_dual.get('t_val'))}, certified_exact_Z={r_dual['certified_exact_Z']}", flush=True)

    out = {"probe": "Wave 6B-v4: True Blanusa 1/2 & Flower J_5 Snarks in S_3^+ DNN Hierarchy",
           "results": results, "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "wave6b_v4_true_snarks_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> wave6b_v4_true_snarks_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
