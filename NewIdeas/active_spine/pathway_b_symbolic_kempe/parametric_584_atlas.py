#!/usr/bin/env python3
"""
Parametric Two-Cone (w_3 = 0) Atlas & Contraction-Law Discovery for Pure-RSST N = 584
=====================================================================================
Decomposes ALL 584 verified Pure-RSST configurations (226 D + 358 C) into:
  1. Exact Dual-Tree Topology of all 455 zero-buried (outerplanar) configurations (77.9%).
  2. Exact Unlabeled Ear-Peeling Core Topology of all 129 buried-vertex configurations (22.1%)
     (separating pure wheels W_5, W_6, W_7, double-wheels, etc.).
  3. Exact Graph-Theoretic Law of all 358 C-reducer contractions (especially the 245 single-edge
     interior contractions `|X| = 1, merges = []` and 53 `(2,2)` contractions).
  4. Exact verification of how few human-readable parametric families cover 100% of Main584.
"""
from __future__ import annotations

import collections
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

import networkx as nx

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
SUB584_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "sub584_bundle"
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(HERE))

import pure_tangle_kempe_exact as pt  # noqa: E402
import compress_584_twocone_schemas as cs  # noqa: E402


def interior_dual_tree_stats(cf: pt.Conf) -> Dict[str, Any]:
    """Build exact dual graph of interior triangles (edges = shared interior edges)."""
    m = cf.m
    adj = [set(cf.int_adj[a]) for a in range(m)]
    tris = []
    for a in range(m):
        for b in adj[a]:
            if b <= a:
                continue
            for c in adj[a] & adj[b]:
                if c > b:
                    tris.append((a, b, c))
    DT = nx.Graph()
    for i in range(len(tris)):
        DT.add_node(i)
    for i in range(len(tris)):
        s_i = set(tris[i])
        for j in range(i + 1, len(tris)):
            if len(s_i & set(tris[j])) == 2:
                DT.add_edge(i, j)
    n_comp = nx.number_connected_components(DT) if len(tris) > 0 else 0
    degs = sorted((d for _, d in DT.degree()), reverse=True)
    n_branch = sum(1 for d in degs if d >= 3)
    max_d = degs[0] if degs else 0
    is_tree = (n_comp == 1 and DT.number_of_edges() == len(tris) - 1)
    # Classify dual tree shape:
    if len(tris) == 0:
        shape = "NoIntTri(Path/Tree)"
    elif n_comp > 1:
        shape = f"Articulated({n_comp}_blocks,maxB={n_branch})"
    elif not is_tree:
        shape = "NonTree(HasCycle)"
    elif n_branch == 0:
        shape = "PathStrip(0-branch)"
    elif n_branch == 1:
        shape = "Y-Tree(1-branch)"
    elif n_branch == 2:
        shape = "H-Tree(2-branch)"
    else:
        shape = f"MultiBranch({n_branch}-branch)"
    # Count how many vertices have degree >= 6 (hubs) and their induced subgraph
    vdegs = [len(cf.ring_adj[a]) + len(cf.int_adj[a]) for a in range(m)]
    hubs = [a for a in range(m) if vdegs[a] >= 6]
    hub_degs = tuple(sorted((vdegs[a] for a in hubs), reverse=True))
    G_int = cs.build_int_graph(cf)
    hub_G = G_int.subgraph(hubs)
    hub_comps = nx.number_connected_components(hub_G) if hubs else 0
    return {
        "n_tris": len(tris),
        "n_comp": n_comp,
        "is_tree": is_tree,
        "n_branch": n_branch,
        "max_dual_deg": max_d,
        "shape": shape,
        "n_hubs": len(hubs),
        "hub_degs": hub_degs,
        "hub_comps": hub_comps,
        "n_deg5": sum(1 for d in vdegs if d == 5),
    }


def classify_unlabeled_buried_core(core_G: nx.Graph, cf: pt.Conf) -> str:
    """Classify the ear-peeled core graph of a buried-vertex configuration."""
    n = core_G.number_of_nodes()
    e = core_G.number_of_edges()
    buried = [a for a in core_G.nodes() if len(cf.ring_adj[a]) == 0]
    b_degs = tuple(sorted((len(cf.int_adj[a]) for a in buried), reverse=True))
    # Check if core_G is literally a wheel W_k (1 vertex of core-deg n-1, rest core-deg 3)
    cdegs = sorted((d for _, d in core_G.degree()), reverse=True)
    if n >= 5 and cdegs[0] == n - 1 and all(d == 3 for d in cdegs[1:]):
        return f"PureWheel_W{n-1}(buried={b_degs})"
    # Check if core_G is two fused wheels (2 buried vertices adjacent, sharing 2 common neighbors)
    if len(buried) == 2:
        u, v = buried
        adj_uv = core_G.has_edge(u, v)
        return f"TwoBuried_{'Adj' if adj_uv else 'Disj'}(n={n},e={e},b={b_degs})"
    if len(buried) == 1:
        return f"OneBuried_Ext(n={n},e={e},b={b_degs})"
    return f"MultiBuried_{len(buried)}(n={n},e={e},b={b_degs})"


def analyze_c_contraction_geometry(cf: pt.Conf, eq_r: List[Tuple[int, int]], eq_i: List[Tuple[int, int]]) -> Dict[str, Any]:
    """Analyze the exact local geometry of contracted edges X in a C-reducer."""
    m = cf.m
    vdegs = [len(cf.ring_adj[a]) + len(cf.int_adj[a]) for a in range(m)]
    int_sets = [set(cf.int_adj[a]) for a in range(m)]
    ring_sets = [set(cf.ring_adj[a]) for a in range(m)]

    n_eq_r = len(eq_r)
    n_eq_i = len(eq_i)
    abs_X = n_eq_r + n_eq_i

    # Check if each eq_i pair is an ACTUAL interior edge of cf, or a non-edge identification!
    int_pair_types = []
    for a, b in eq_i:
        is_edge = (b in int_sets[a])
        common_int = sorted(int_sets[a] & int_sets[b])
        common_ring = sorted(ring_sets[a] & ring_sets[b])
        da, db = sorted((vdegs[a], vdegs[b]), reverse=True)
        # Distance between a and b in G_int
        G = cs.build_int_graph(cf)
        dist_ab = nx.shortest_path_length(G, a, b) if nx.has_path(G, a, b) else -1
        c_int_degs = tuple(sorted((vdegs[w] for w in common_int), reverse=True))
        int_pair_types.append({
            "is_edge": is_edge,
            "dist_int": dist_ab,
            "degs": (da, db),
            "n_common_int": len(common_int),
            "common_int_degs": c_int_degs,
            "n_common_ring": len(common_ring),
            "a_buried": len(cf.ring_adj[a]) == 0,
            "b_buried": len(cf.ring_adj[b]) == 0,
        })

    ring_pair_types = []
    for t, a in eq_r:
        is_edge = (t in ring_sets[a])
        ring_pair_types.append({"is_edge": is_edge, "a_deg": vdegs[a], "a_buried": len(cf.ring_adj[a]) == 0})

    return {
        "abs_X": abs_X,
        "n_eq_r": n_eq_r,
        "n_eq_i": n_eq_i,
        "int_pairs": int_pair_types,
        "ring_pairs": ring_pair_types,
    }


def main() -> int:
    t0 = time.time()
    print("=" * 92)
    print("PARAMETRIC TWO-CONE (w_3 = 0) ATLAS & CONTRACTION-LAW DISCOVERY FOR MAIN584")
    print("=" * 92)

    act584 = [int(x) for x in (cs.SUB584_DIR / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split()]
    pool_confs = pt.load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())
    cspecs = {
        int(k): ([(int(t), int(a)) for t, a in v[0]], [(int(a), int(b)) for a, b in v[1]])
        for k, v in raw_cspecs.items()
    }
    assert len(act584) == 584

    # 1. Outerplanar (0-buried, 455 configs) exact dual-tree & hub-skeleton taxonomy
    op_shapes = collections.Counter()
    op_shapes_d = collections.Counter()
    op_shapes_c = collections.Counter()
    op_hub_degs = collections.Counter()
    op_hub_counts = collections.Counter()
    op_hub_comps = collections.Counter()

    # 2. Buried (129 configs) exact unlabeled ear-peeling core taxonomy
    bur_core_classes = collections.Counter()
    bur_core_d = collections.Counter()
    bur_core_c = collections.Counter()
    bur_unlabeled_wl = collections.Counter()

    # 3. Unified minimal human-readable family assignment (100% partition of 584!)
    unified_family = collections.Counter()
    unified_family_dc = collections.defaultdict(lambda: [0, 0])  # [D, C]

    for u in act584:
        _, cf = pool_confs[u]
        is_c = u in cspecs
        n_buried = sum(1 for a in range(cf.m) if len(cf.ring_adj[a]) == 0)
        G = cs.build_int_graph(cf)
        core_G, n_peel, _ = cs.ear_peel_core(G)

        if n_buried == 0:
            st = interior_dual_tree_stats(cf)
            op_shapes[st["shape"]] += 1
            (op_shapes_c if is_c else op_shapes_d)[st["shape"]] += 1
            op_hub_degs[st["hub_degs"]] += 1
            op_hub_counts[st["n_hubs"]] += 1
            op_hub_comps[st["hub_comps"]] += 1

            # Assign clean parametric family
            if st["n_hubs"] == 0:
                fam = "F1_AllDeg5_Diamond/Strip"
            elif st["n_hubs"] == 1:
                fam = "F2_SingleHub_OuterFan"
            elif st["n_hubs"] == 2 and st["hub_comps"] == 1 and st["shape"] == "PathStrip(0-branch)":
                fam = "F3_DoubleHub_PathStrip"
            elif st["n_hubs"] == 2 and st["hub_comps"] == 1:
                fam = "F4_DoubleHub_Branched/Artic"
            elif st["n_hubs"] >= 3 and st["shape"] == "PathStrip(0-branch)":
                fam = "F5_MultiHub_PathStrip"
            elif st["shape"] == "Y-Tree(1-branch)":
                fam = "F6_Outerplanar_YTree"
            elif st["shape"].startswith("Articulated"):
                fam = "F7_Outerplanar_Articulated"
            else:
                fam = "F8_Outerplanar_MultiBranch"
        else:
            bcls = classify_unlabeled_buried_core(core_G, cf)
            bur_core_classes[bcls] += 1
            (bur_core_c if is_c else bur_core_d)[bcls] += 1
            bur_unlabeled_wl[nx.weisfeiler_lehman_graph_hash(core_G)] += 1
            if bcls.startswith("PureWheel_W5"):
                fam = "F9_Buried_W5_WheelExt"
            elif bcls.startswith("PureWheel_W6") or bcls.startswith("PureWheel_W7"):
                fam = "F10_Buried_W6_W7_WheelExt"
            else:
                fam = "F11_Buried_DoubleOrMultiCore"

        unified_family[fam] += 1
        unified_family_dc[fam][1 if is_c else 0] += 1

    print("\n[1] 455 ZERO-BURIED (OUTERPLANAR) CONFIGURATIONS (77.9% OF MAIN584):")
    print("  Dual-tree shapes (ALL 455):", dict(op_shapes.most_common()))
    print("  Dual-tree shapes (D):      ", dict(op_shapes_d.most_common()))
    print("  Dual-tree shapes (C):      ", dict(op_shapes_c.most_common()))
    print("  Number of hubs (deg>=6):   ", dict(sorted(op_hub_counts.items())))
    print("  Top 12 hub degree tuples:  ", op_hub_degs.most_common(12))

    print("\n[2] 129 BURIED-VERTEX CONFIGURATIONS (22.1% OF MAIN584):")
    print(f"  Distinct UNLABELED ear-peeling core graphs: {len(bur_unlabeled_wl)} / 129!")
    for k, cnt in bur_core_classes.most_common():
        print(f"    {cnt:3d}  {k:36s} (D={bur_core_d[k]:2d}, C={bur_core_c[k]:2d})")

    print("\n[3] 11-FAMILY COMPLETE PARTITION OF ALL 584 PURE-RSST CONFIGURATIONS (100% COVERAGE):")
    cum = 0
    for fam, cnt in unified_family.most_common():
        cum += cnt
        dc = unified_family_dc[fam]
        print(f"    {fam:32s}: {cnt:3d} ({100*cnt/584:5.1f}%, cum={100*cum/584:5.1f}%)  [D={dc[0]:3d}, C={dc[1]:3d}]")

    # 4. Exact Contraction Law of ALL 358 C-Reducers!
    c_mode = collections.Counter()
    single_int_is_edge = collections.Counter()
    single_int_dist = collections.Counter()
    single_int_degs = collections.Counter()
    single_int_common_degs = collections.Counter()
    single_int_buried = collections.Counter()
    all_int_edge_vs_nonedge = collections.Counter()
    all_ring_edge_vs_nonedge = collections.Counter()

    for u in sorted(u for u in act584 if u in cspecs):
        _, cf = pool_confs[u]
        eq_r, eq_i = cspecs[u]
        geo = analyze_c_contraction_geometry(cf, eq_r, eq_i)
        c_mode[(geo["n_eq_r"], geo["n_eq_i"])] += 1
        for p in geo["int_pairs"]:
            all_int_edge_vs_nonedge[(p["is_edge"], p["dist_int"])] += 1
        for p in geo["ring_pairs"]:
            all_ring_edge_vs_nonedge[p["is_edge"]] += 1
        if geo["n_eq_r"] == 0 and geo["n_eq_i"] == 1:
            p = geo["int_pairs"][0]
            single_int_is_edge[p["is_edge"]] += 1
            single_int_dist[p["dist_int"]] += 1
            single_int_degs[(p["is_edge"], p["dist_int"], p["degs"])] += 1
            single_int_common_degs[(p["is_edge"], p["n_common_int"], p["common_int_degs"], p["n_common_ring"])] += 1
            single_int_buried[(p["a_buried"], p["b_buried"])] += 1

    print("\n[4] EXACT CONTRACTION-LAW ANATOMY OF ALL 358 ACTIVE C-REDUCERS:")
    print("  (n_eq_r, n_eq_i) counts:", dict(c_mode.most_common()))
    print("  ALL int-pair identifications (is_edge, dist_in_Gint):", dict(all_int_edge_vs_nonedge.most_common()))
    print("  ALL ring-int identifications (is_edge):              ", dict(all_ring_edge_vs_nonedge.most_common()))
    print(f"\n  DOMINANT CLASS — 245 SINGLE INTERIOR PAIR (`n_eq_r=0, n_eq_i=1`, {100*c_mode[(0,1)]/358:.1f}% of ALL 358 C!):")
    print("    is_edge:", dict(single_int_is_edge), "| dist_in_Gint:", dict(single_int_dist))
    print("    buried endpoints:", dict(single_int_buried))
    print("    Top 12 (is_edge, dist, (deg_a, deg_b)):")
    for k, cnt in single_int_degs.most_common(12):
        print(f"      {cnt:3d}  {k}")
    print("    Top 10 (is_edge, n_common_int, common_int_degs, n_common_ring):")
    for k, cnt in single_int_common_degs.most_common(10):
        print(f"      {cnt:3d}  {k}")

    out = {
        "total_584": 584,
        "outerplanar_455": {
            "dual_shapes": dict(op_shapes.most_common()),
            "dual_shapes_D": dict(op_shapes_d.most_common()),
            "dual_shapes_C": dict(op_shapes_c.most_common()),
            "hub_counts": {str(k): v for k, v in sorted(op_hub_counts.items())},
            "top_15_hub_degs": [(list(k), v) for k, v in op_hub_degs.most_common(15)],
        },
        "buried_129": {
            "distinct_unlabeled_cores": len(bur_unlabeled_wl),
            "core_classes": {k: {"total": cnt, "D": bur_core_d[k], "C": bur_core_c[k]} for k, cnt in bur_core_classes.most_common()},
        },
        "unified_11_families": {
            fam: {"total": cnt, "pct": round(100.0 * cnt / 584, 2), "D": unified_family_dc[fam][0], "C": unified_family_dc[fam][1]}
            for fam, cnt in unified_family.most_common()
        },
        "c358_contraction_anatomy": {
            "n_eq_r_n_eq_i_counts": {str(k): v for k, v in c_mode.most_common()},
            "all_int_pairs_is_edge_dist": {str(k): v for k, v in all_int_edge_vs_nonedge.most_common()},
            "all_ring_pairs_is_edge": {str(k): v for k, v in all_ring_edge_vs_nonedge.most_common()},
            "single_int_245_is_edge": {str(k): v for k, v in single_int_is_edge.items()},
            "single_int_245_dist": {str(k): v for k, v in single_int_dist.items()},
            "single_int_245_top12_degs": [(str(k), v) for k, v in single_int_degs.most_common(12)],
            "single_int_245_top10_common": [(str(k), v) for k, v in single_int_common_degs.most_common(10)],
        },
        "elapsed_s": round(time.time() - t0, 2),
    }
    out_p = HERE / "parametric_584_atlas_summary.json"
    out_p.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== SAVED {out_p} ({time.time()-t0:.2f}s, EXIT 0) ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
