#!/usr/bin/env python3
"""
Probe B1: Symbolic Kempe Witness Factoring & Structural Taxonomy of the
226 Active RSST D-Configs (and all 249 RSST D-Configs + 358 Active C-Configs)
in the Verified Main584.lean Proof.

Read-only inputs (from NewIdeas/active_spine/route2_sub586_extremal/):
  - unified_pool_r14_dc.txt
  - rsst_c_specs_384.json
  - sub584_bundle/bonus_pureRSST_active_C584_pureRSST_drop315.txt
  - pure_tangle_kempe_exact.py (exact bit-parallel K3Prog & Catalan Kempe engine)

Outputs (strictly inside NewIdeas/active_spine/pathway_b_symbolic_kempe/):
  - factor_rsst_226_d_summary.json
"""

from __future__ import annotations

import collections
import json
import multiprocessing as mp
import os
import sys
import time
from functools import lru_cache
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import networkx as nx
from networkx.algorithms import isomorphism
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack

# Enforce single-threaded BLAS/OMP inside every process
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
sys.path.insert(0, str(ROUTE2_DIR))

import pure_tangle_kempe_exact as pt  # noqa: E402


def popc(x: int) -> int:
    """Fast exact popcount compatible with Python 3.9+."""
    return bin(x).count("1")


# ============================================================================
# 1. Exact Kempe Depth Worker (3-Cone Classical & 2-Cone Lean Kernel)
# ============================================================================

def _kempe_worker_group(args: Tuple[int, List[Tuple[int, pt.Conf, bool]]]) -> List[Dict[str, Any]]:
    """Process a batch of D-configs of a single ring size r in one worker (caches FastCtx)."""
    r, items = args
    fctx = pt.build_fast_ctx(r)
    all_norm = popc(fctx.prop)
    # Verify exact closed form: |All(r)| / 4 = (3^r + 3 * (-1)^r) / 4
    expected_all_norm = (3 ** r + 3 * ((-1) ** r)) // 4
    assert all_norm == expected_all_norm, f"Ring r={r}: {all_norm} != {expected_all_norm}"

    results: List[Dict[str, Any]] = []
    for cid, cf, run_2cone in items:
        dprog = pt.synth_d_prog(cf)
        assert pt.check_d_prog(cf, dprog), f"cid={cid} failed check_d_prog!"
        g0 = pt.eval_k3_prog_mask(fctx, dprog)
        u0 = fctx.prop & (fctx.prop ^ g0)
        s0_norm = popc(g0)
        u0_norm = popc(u0)
        assert s0_norm + u0_norm == all_norm

        # Verify S_3 symmetry of U_0 (swap_213 and swap_321 leave U_0 invariant),
        # which guarantees one_theta_fast(swap_321(U_t)) == one_theta_fast(U_t) at every 3-cone step.
        assert pt.comb_swap_213(fctx.swap_steps, u0) == u0, f"cid={cid} U_0 not swap_213 invariant!"
        assert pt.comb_swap_321(fctx.swap_steps, u0) == u0, f"cid={cid} U_0 not swap_321 invariant!"

        # Classical 3-cone Kempe elimination (theta in {1, 2, 3})
        cur3 = u0
        seq3: List[int] = [u0_norm]
        r1_1cone_rem: Optional[int] = None
        r1_2cone_rem: Optional[int] = None
        while cur3:
            s1 = pt.one_theta_fast(fctx, cur3)
            s2 = pt.comb_swap_213(fctx.swap_steps, s1)
            if r1_1cone_rem is None:
                r1_1cone_rem = popc(cur3 & s1)
                r1_2cone_rem = popc(cur3 & s1 & s2)
            s3 = pt.comb_swap_321(fctx.swap_steps, s1)
            nxt3 = cur3 & s1 & s2 & s3
            if r <= 9 and len(seq3) == 1:
                # Cross-check exact equality against full kempe_step_3cone on small rings
                assert nxt3 == pt.kempe_step_3cone(fctx, cur3)
            assert nxt3 != cur3, f"cid={cid} stalled in 3-cone Kempe at round {len(seq3)}!"
            cur3 = nxt3
            seq3.append(popc(cur3))
        if r1_1cone_rem is None:
            r1_1cone_rem = 0
            r1_2cone_rem = 0
        L3 = len(seq3) - 1

        # Exact 2-cone Kempe elimination (theta in {1, 2}, w_3 = 0, used in Main584.lean)
        seq2: Optional[List[int]] = None
        L2: Optional[int] = None
        if run_2cone:
            cur2 = u0
            seq2 = [u0_norm]
            while cur2:
                nxt2 = pt.kempe_step_fast(fctx, cur2)
                assert nxt2 != cur2, f"cid={cid} stalled in 2-cone Kempe at round {len(seq2)}!"
                cur2 = nxt2
                seq2.append(popc(cur2))
            L2 = len(seq2) - 1

        elim_diffs3 = [seq3[i] - seq3[i + 1] for i in range(L3)]
        peak_round3 = (1 + max(range(L3), key=lambda i: elim_diffs3[i])) if L3 > 0 else 0

        results.append({
            "cid": cid,
            "name": cf.name,
            "r": r,
            "m": cf.m,
            "all_r_norm": all_norm,
            "all_r_full": 4 * all_norm,
            "s0_norm": s0_norm,
            "u0_norm": u0_norm,
            "coverage": s0_norm / all_norm,
            "L3": L3,
            "L2": L2,
            "delta_L2_minus_L3": (L2 - L3) if L2 is not None else None,
            "seq3_norm": seq3,
            "seq2_norm": seq2,
            "r1_1cone_elim_frac": (u0_norm - r1_1cone_rem) / u0_norm if u0_norm else 1.0,
            "r1_2cone_elim_frac": (u0_norm - r1_2cone_rem) / u0_norm if u0_norm else 1.0,
            "r1_3cone_elim_frac": (u0_norm - seq3[1]) / u0_norm if L3 > 0 else 1.0,
            "peak_elim_round_3cone": peak_round3,
            "tail_before_zero_3cone": seq3[-2] if L3 > 0 else 0,
            "tail_before_zero_2cone": (seq2[-2] if (seq2 is not None and L2 and L2 > 0) else None),
            "g0_bitmask_r_le_10": g0 if r <= 10 else None,
        })
    return results


# ============================================================================
# 2. Exact Zero-Kempe (`PlanarSpanFarkas`) LP Census for r = 6..10
# ============================================================================

def canonical_ring_colorings(r: int) -> List[Tuple[int, ...]]:
    cols: List[Tuple[int, ...]] = []
    cur = [0] * r
    cur[0] = 0
    cur[1] = 1

    def bt(pos: int, mx: int) -> None:
        if pos == r:
            if cur[r - 1] != 0:
                cols.append(tuple(cur))
            return
        prev = cur[pos - 1]
        lim = min(3, mx + 1)
        for c in range(lim + 1):
            if c != prev:
                cur[pos] = c
                bt(pos + 1, max(mx, c))

    bt(2, 1)
    return cols


def col_to_fctx_bit(col: Sequence[int]) -> int:
    idx = 0
    w = 1
    for t in range(1, len(col)):
        idx += ((col[t] ^ col[t - 1]) - 1) * w
        w *= 3
    return idx


def proper_nc_partitions(r: int) -> List[Tuple[int, ...]]:
    @lru_cache(maxsize=None)
    def gen_sub(a: int, b: int) -> List[Dict[int, int]]:
        if a > b:
            return [{}]
        out: List[Dict[int, int]] = []
        max_j = b if a != 0 else min(b, r - 2)

        def choose(start: int, members: List[int]) -> None:
            pts = [a] + members + [b + 1]
            lists = [gen_sub(pts[k] + 1, pts[k + 1] - 1) for k in range(len(pts) - 1)]
            cur = [{x: a for x in [a] + members}]
            for lst in lists:
                nxt = []
                for d1 in cur:
                    for d2 in lst:
                        nd = dict(d1)
                        nd.update(d2)
                        nxt.append(nd)
                cur = nxt
            out.extend(cur)
            for j in range(start, max_j + 1):
                choose(j + 2, members + [j])

        choose(a + 2, [])
        return out

    return [tuple(d[i] for i in range(r)) for d in gen_sub(0, r - 1)]


def run_zero_kempe_r_le_10(kempe_by_cid: Dict[int, Dict[str, Any]]) -> Dict[int, Dict[str, Any]]:
    """Exact HiGHS Primal LP for PlanarSpanFarkas (P_r^T w = 0, w_{U0} >= 1) on all r <= 10 D-configs."""
    zk_out: Dict[int, Dict[str, Any]] = {}
    for r in range(6, 11):
        cids_r = sorted(cid for cid, rec in kempe_by_cid.items() if rec["r"] == r)
        if not cids_r:
            continue
        cols = canonical_ring_colorings(r)
        parts = proper_nc_partitions(r)
        col_arr = np.array(cols, dtype=np.uint8)
        rows_l: List[int] = []
        cols_l: List[int] = []
        for j, part in enumerate(parts):
            mask = np.ones(len(cols), dtype=bool)
            for i in range(r):
                if part[i] != i:
                    mask &= (col_arr[:, i] == col_arr[:, part[i]])
            idxs = np.nonzero(mask)[0]
            rows_l.extend([j] * len(idxs))
            cols_l.extend(idxs.tolist())
        PT = csc_matrix((np.ones(len(rows_l), dtype=np.float64), (rows_l, cols_l)), shape=(len(parts), len(cols)))
        P = PT.T.tocsc()
        bit_idxs = [col_to_fctx_bit(c) for c in cols]

        for cid in cids_r:
            g0 = kempe_by_cid[cid]["g0_bitmask_r_le_10"]
            assert g0 is not None
            s0_flags = [bool((g0 >> b) & 1) for b in bit_idxs]
            bounds = [(None, None) if good else (1.0, None) for good in s0_flags]
            res = linprog(
                np.zeros(len(cols)),
                A_eq=PT,
                b_eq=np.zeros(len(parts)),
                bounds=bounds,
                method="highs",
            )
            is_zk = False
            cert_kind = ""
            cert_residual = 0.0
            if res.status == 0:
                w = res.x
                max_res = float(np.max(np.abs(PT @ w)))
                min_bad = float(np.min([w[i] for i, good in enumerate(s0_flags) if not good]))
                assert max_res < 1e-5 and min_bad >= 1.0 - 1e-5, (
                    f"Numerical inaccuracy on ZK cid={cid}: max_res={max_res}, min_bad={min_bad}"
                )
                is_zk = True
                cert_kind = "primal_farkas_w"
                cert_residual = max_res
            else:
                # Explicitly construct & verify dual nonnegative planar-span ghost g = P y:
                # g[S_0] = 0, g[U_0] >= 0, sum(g[U_0]) = 1
                s0_idx = np.array([i for i, good in enumerate(s0_flags) if good], dtype=int)
                u0_idx = np.array([i for i, good in enumerate(s0_flags) if not good], dtype=int)
                sum_row = csc_matrix(P[u0_idx, :].sum(axis=0))
                A_eq_d = vstack([P[s0_idx, :], sum_row])
                b_eq_d = np.zeros(len(s0_idx) + 1)
                b_eq_d[-1] = 1.0
                res_d = linprog(
                    np.zeros(len(parts)),
                    A_ub=-P[u0_idx, :],
                    b_ub=np.zeros(len(u0_idx)),
                    A_eq=A_eq_d,
                    b_eq=b_eq_d,
                    bounds=(None, None),
                    method="highs",
                )
                assert res_d.status == 0, f"Neither primal nor dual ghost certified on cid={cid}: {res.status}/{res_d.status}"
                g = P @ res_d.x
                max_s0 = float(np.max(np.abs(g[s0_idx]))) if len(s0_idx) else 0.0
                min_u0 = float(np.min(g[u0_idx]))
                sum_u0 = float(np.sum(g[u0_idx]))
                assert max_s0 < 1e-5 and min_u0 >= -1e-5 and abs(sum_u0 - 1.0) < 1e-5, (
                    f"Ghost verification failed on cid={cid}: max_s0={max_s0}, min_u0={min_u0}, sum_u0={sum_u0}"
                )
                is_zk = False
                cert_kind = "dual_planar_ghost_g"
                cert_residual = max(max_s0, max(0.0, -min_u0), abs(sum_u0 - 1.0))

            zk_out[cid] = {
                "zero_kempe_farkas": is_zk,
                "cert_kind": cert_kind,
                "cert_max_residual": cert_residual,
                "s4_orbits_total": len(cols),
                "s4_orbits_s0": sum(s0_flags),
                "riordan_nc_dim": len(parts),
            }
    return zk_out


# ============================================================================
# 3. Interior-Core Structural & Isomorphism Taxonomy
# ============================================================================

def build_interior_graph(meta: Dict[str, Any], cf: pt.Conf) -> nx.Graph:
    G = nx.Graph()
    for u in range(cf.m):
        deg_full = len(meta["rot"][u])
        rdeg = len(cf.ring_adj[u])
        ideg = len(cf.int_adj[u])
        assert deg_full == rdeg + ideg, f"cid={meta['id']} u={u}: {deg_full} != {rdeg}+{ideg}"
        G.add_node(u, deg=deg_full, rdeg=rdeg, ideg=ideg)
    for u in range(cf.m):
        for v in cf.int_adj[u]:
            if u < v:
                G.add_edge(u, v)
    return G


def classify_archetype(G: nx.Graph, n_strict_int: int) -> str:
    m = G.number_of_nodes()
    e = G.number_of_edges()
    if not nx.is_connected(G):
        return "disconnected"
    cyc_rank = e - m + 1
    if cyc_rank == 0:
        degs = sorted(d for _, d in G.degree())
        if max(degs, default=0) <= 2:
            return "tree_path"
        if degs.count(1) == m - 1:
            return "tree_star"
        # Caterpillar: removing leaves leaves a path (or empty)
        non_leaves = [u for u, d in G.degree() if d > 1]
        H = G.subgraph(non_leaves)
        if all(d <= 2 for _, d in H.degree()):
            return "tree_caterpillar"
        return "tree_branching"
    if cyc_rank == 1:
        if nx.is_biconnected(G):
            return "single_cycle_biconn"
        return "unicyclic_with_tails"
    is_bi = nx.is_biconnected(G)
    if is_bi:
        return "biconnected_with_hub" if n_strict_int >= 1 else "biconnected_outerplanar"
    return "articulated_with_hub" if n_strict_int >= 1 else "articulated_outerplanar"


def extract_motifs(G: nx.Graph) -> Dict[str, Any]:
    degs = {u: G.nodes[u]["deg"] for u in G.nodes()}
    rdegs = {u: G.nodes[u]["rdeg"] for u in G.nodes()}
    deg_multiset = tuple(sorted(degs.values()))
    int_deg_seq = tuple(sorted(d for _, d in G.degree()))
    strict_int_nodes = [u for u in G.nodes() if rdegs[u] == 0]
    strict_int_degs = tuple(sorted(degs[u] for u in strict_int_nodes))

    # Triangles
    has_555_tri = False
    has_556_tri = False
    has_555_edge_shared_diamond = False
    tri_list: List[Tuple[int, int, int]] = []
    nodes = sorted(G.nodes())
    for i, u in enumerate(nodes):
        nu = set(G.neighbors(u))
        for j in range(i + 1, len(nodes)):
            v = nodes[j]
            if v not in nu:
                continue
            common = nu & set(G.neighbors(v))
            for w in common:
                if w > v:
                    tri_list.append((u, v, w))
                    td = tuple(sorted((degs[u], degs[v], degs[w])))
                    if td == (5, 5, 5):
                        has_555_tri = True
                    elif td == (5, 5, 6):
                        has_556_tri = True
            # Birkhoff diamond K_4 - e on (5,5,5,5): edge (u,v) of (5,5) with 2 common deg-5 neighbors
            if degs[u] == 5 and degs[v] == 5:
                c5 = [w for w in common if degs[w] == 5]
                if len(c5) >= 2:
                    has_555_edge_shared_diamond = True

    has_55_edge = any(degs[u] == 5 and degs[v] == 5 for u, v in G.edges())
    has_565_path = any(
        degs[u] == 6 and sum(1 for v in G.neighbors(u) if degs[v] == 5) >= 2
        for u in G.nodes()
    )

    # Full wheel & crown [d; 5^k] analysis
    has_wheel_any = len(strict_int_nodes) >= 1
    has_wheel_full_5 = any(
        degs[u] >= 6 and all(degs[v] == 5 for v in G.neighbors(u))
        for u in strict_int_nodes
    )
    best_crown_k = 0
    best_crown_d = 0
    crowns_ge3: List[Tuple[int, int]] = []
    for u in G.nodes():
        if degs[u] >= 6:
            k5 = sum(1 for v in G.neighbors(u) if degs[v] == 5)
            if k5 >= 3:
                crowns_ge3.append((degs[u], k5))
            if (k5, degs[u]) > (best_crown_k, best_crown_d):
                best_crown_k = k5
                best_crown_d = degs[u]

    # Articulation points and 2-connected blocks
    arts = list(nx.articulation_points(G)) if nx.is_connected(G) else []
    art_degs = tuple(sorted(degs[u] for u in arts))
    blocks = [sorted(b) for b in nx.biconnected_components(G)]
    block_sizes = tuple(sorted((len(b) for b in blocks), reverse=True))

    # Largest deg-5 connected component in G[I]
    deg5_nodes = [u for u in G.nodes() if degs[u] == 5]
    if deg5_nodes:
        max_deg5_comp = max(len(c) for c in nx.connected_components(G.subgraph(deg5_nodes)))
    else:
        max_deg5_comp = 0

    n_strict_int = len(strict_int_nodes)
    archetype = classify_archetype(G, n_strict_int)

    return {
        "e_int": G.number_of_edges(),
        "cycle_rank": G.number_of_edges() - G.number_of_nodes() + 1,
        "deg_multiset": list(deg_multiset),
        "int_deg_seq": list(int_deg_seq),
        "n_5": deg_multiset.count(5),
        "n_6": deg_multiset.count(6),
        "n_7": deg_multiset.count(7),
        "n_8p": sum(1 for d in deg_multiset if d >= 8),
        "max_deg": max(deg_multiset),
        "min_deg": min(deg_multiset),
        "n_strict_int": n_strict_int,
        "strict_int_degs": list(strict_int_degs),
        "n_triangles": len(tri_list),
        "is_biconnected": nx.is_biconnected(G),
        "is_chordal": nx.is_chordal(G),
        "n_articulations": len(arts),
        "art_degs": list(art_degs),
        "block_sizes": list(block_sizes),
        "archetype": archetype,
        "has_55_edge": has_55_edge,
        "has_555_tri": has_555_tri,
        "has_birkhoff_diamond": has_555_edge_shared_diamond,
        "has_556_tri": has_556_tri,
        "has_565_path": has_565_path,
        "has_wheel_any": has_wheel_any,
        "has_wheel_full_5": has_wheel_full_5,
        "has_crown_d_5k3": len(crowns_ge3) > 0,
        "best_crown_d_k": [best_crown_d, best_crown_k],
        "has_deg5_art": 5 in art_degs,
        "has_deg6_art": 6 in art_degs,
        "has_deg7p_art": any(d >= 7 for d in art_degs),
        "max_deg5_comp": max_deg5_comp,
    }


def assign_exact_iso_classes(
    graphs_by_key: Dict[int, nx.Graph],
    labeled: bool = False,
) -> Tuple[Dict[int, int], Dict[int, nx.Graph]]:
    """
    Partition graphs into exact isomorphism classes (zero hash-collision risk).
    Returns (key -> class_id, class_id -> representative_graph).
    """
    node_match = (lambda a, b: a["deg"] == b["deg"]) if labeled else None
    buckets: Dict[Tuple[Any, ...], List[Tuple[int, nx.Graph]]] = collections.defaultdict(list)
    for k, G in graphs_by_key.items():
        if labeled:
            sig = (
                G.number_of_nodes(),
                G.number_of_edges(),
                tuple(sorted((G.degree(u), G.nodes[u]["deg"]) for u in G.nodes())),
            )
        else:
            sig = (
                G.number_of_nodes(),
                G.number_of_edges(),
                tuple(sorted(d for _, d in G.degree())),
            )
        buckets[sig].append((k, G))

    key_to_cls: Dict[int, int] = {}
    cls_reps: Dict[int, nx.Graph] = {}
    cls_id = 0
    for sig in sorted(buckets.keys()):
        reps: List[Tuple[int, nx.Graph]] = []
        for k, G in sorted(buckets[sig], key=lambda x: x[0]):
            matched = None
            for cid_rep, G_rep in reps:
                if nx.is_isomorphic(G, G_rep, node_match=node_match):
                    matched = cid_rep
                    break
            if matched is None:
                matched = cls_id
                reps.append((cls_id, G))
                cls_reps[cls_id] = G
                cls_id += 1
            key_to_cls[k] = matched
    return key_to_cls, cls_reps


def compute_subgraph_containment_poset(
    cls_reps: Dict[int, nx.Graph],
    active_cids_by_cls: Dict[int, List[int]],
    labeled: bool = False,
) -> Dict[str, Any]:
    """
    For active D-config isomorphism classes, compute exact subgraph containment:
    which classes are minimal (no strictly smaller active class is a subgraph),
    and which active classes contain smaller classes.
    """
    node_match = (lambda a, b: a["deg"] == b["deg"]) if labeled else None
    active_classes = sorted(active_cids_by_cls.keys())
    # Sort by (m, e) so only smaller classes can be subgraphs of larger ones
    ordered = sorted(
        active_classes,
        key=lambda c: (cls_reps[c].number_of_nodes(), cls_reps[c].number_of_edges(), c),
    )
    parents: Dict[int, List[int]] = {c: [] for c in ordered}  # smaller subgraphs contained in c
    for i, c_big in enumerate(ordered):
        G_big = cls_reps[c_big]
        mb, eb = G_big.number_of_nodes(), G_big.number_of_edges()
        for j in range(i):
            c_small = ordered[j]
            G_small = cls_reps[c_small]
            ms, es = G_small.number_of_nodes(), G_small.number_of_edges()
            if ms > mb or es > eb:
                continue
            if ms == mb and es == eb:
                continue
            gm = isomorphism.GraphMatcher(G_big, G_small, node_match=node_match)
            if gm.subgraph_is_isomorphic():
                parents[c_big].append(c_small)

    minimal_classes = [c for c in ordered if not parents[c]]
    non_minimal_classes = [c for c in ordered if parents[c]]
    return {
        "total_active_classes": len(ordered),
        "minimal_class_count": len(minimal_classes),
        "non_minimal_class_count": len(non_minimal_classes),
        "minimal_classes": [
            {
                "cls_id": c,
                "m": cls_reps[c].number_of_nodes(),
                "e": cls_reps[c].number_of_edges(),
                "n_active_configs": len(active_cids_by_cls[c]),
                "sample_cids": active_cids_by_cls[c][:5],
                "deg_multiset": sorted(cls_reps[c].nodes[u]["deg"] for u in cls_reps[c].nodes()) if labeled else None,
            }
            for c in minimal_classes
        ],
        "configs_covered_by_minimal_classes_as_subgraphs": sum(
            len(active_cids_by_cls[c]) for c in ordered
        ),
        "configs_strictly_containing_smaller_active_class": sum(
            len(active_cids_by_cls[c]) for c in non_minimal_classes
        ),
    }


def extract_2conn_block_dictionary(
    graphs: Dict[int, nx.Graph],
    labeled: bool = False,
) -> Dict[str, Any]:
    """Extract all 2-connected blocks of size >= 3 and classify them up to isomorphism."""
    block_graphs: Dict[int, nx.Graph] = {}
    block_origin: List[Tuple[int, int]] = []  # (bid, cid)
    bid = 0
    for cid, G in sorted(graphs.items()):
        for comp in nx.biconnected_components(G):
            if len(comp) >= 3:
                block_graphs[bid] = G.subgraph(comp).copy()
                block_origin.append((bid, cid))
                bid += 1
    if not block_graphs:
        return {"total_blocks_ge3": 0, "distinct_iso_classes": 0, "top_classes": []}
    b2c, reps = assign_exact_iso_classes(block_graphs, labeled=labeled)
    cls_counts = collections.Counter(b2c.values())
    cls_cids: Dict[int, set] = collections.defaultdict(set)
    for b_id, cid in block_origin:
        cls_cids[b2c[b_id]].add(cid)
    top = []
    for c_id, cnt in cls_counts.most_common(12):
        G_rep = reps[c_id]
        top.append({
            "block_cls_id": c_id,
            "m_block": G_rep.number_of_nodes(),
            "e_block": G_rep.number_of_edges(),
            "occurrences": cnt,
            "distinct_configs": len(cls_cids[c_id]),
            "deg_seq_block": sorted(d for _, d in G_rep.degree()),
            "tri_degs": sorted(G_rep.nodes[u]["deg"] for u in G_rep.nodes()) if labeled else None,
        })
    return {
        "total_blocks_ge3": len(block_graphs),
        "distinct_iso_classes": len(reps),
        "top_classes": top,
    }


# ============================================================================
# 4. Main Orchestration & Report Generation
# ============================================================================

def main() -> None:
    t0 = time.time()
    pool_p = ROUTE2_DIR / "unified_pool_r14_dc.txt"
    cspecs_p = ROUTE2_DIR / "rsst_c_specs_384.json"
    act584_p = ROUTE2_DIR / "sub584_bundle" / "bonus_pureRSST_active_C584_pureRSST_drop315.txt"

    pool_confs = pt.load_pool_confs(pool_p)
    cspecs_raw = json.loads(cspecs_p.read_text())
    cspecs: Dict[int, Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]] = {
        int(k): ([(int(t), int(a)) for t, a in v[0]], [(int(a), int(b)) for a, b in v[1]])
        for k, v in cspecs_raw.items()
    }
    ids_584 = sorted(int(x) for x in act584_p.read_text().split())
    set_584 = set(ids_584)
    c_all = set(cspecs.keys())
    d_all = sorted(u for u in range(633) if u not in c_all)
    d_584 = [u for u in d_all if u in set_584]
    d_dropped = [u for u in d_all if u not in set_584]
    c_584 = sorted(u for u in ids_584 if u in c_all)

    assert len(ids_584) == 584
    assert len(d_all) == 249 and len(c_all) == 384
    assert len(d_584) == 226 and len(d_dropped) == 23 and len(c_584) == 358

    print(
        f"[Load] RSST 633 = 249 D + 384 C | Main584 = 226 D + 358 C "
        f"(dropped: 23 D + 26 C = 49) ({time.time() - t0:.2f}s)",
        flush=True,
    )

    # ------------------------------------------------------------------------
    # Stage 1: Exact Kempe Depth Census on ALL 249 RSST D-Configs (2 workers)
    # (3-cone exact on ALL 249; 2-cone exact on ALL 226 active in Main584 + r<=12 dropped)
    # ------------------------------------------------------------------------
    t1 = time.time()
    by_r: Dict[int, List[Tuple[int, pt.Conf, bool]]] = collections.defaultdict(list)
    for u in d_all:
        cf = pool_confs[u][1]
        run_2cone = (u in set_584) or (cf.r <= 12)
        by_r[cf.r].append((u, cf, run_2cone))
    # Fine-grained chunking on r=14 and r=13 for balanced 2-core scheduling
    tasks: List[Tuple[int, List[Tuple[int, pt.Conf, bool]]]] = []
    for r in sorted(by_r.keys(), reverse=True):
        lst = by_r[r]
        if r == 14:
            for i in range(0, len(lst), 4):
                tasks.append((r, lst[i : i + 4]))
        elif r == 13:
            for i in range(0, len(lst), 8):
                tasks.append((r, lst[i : i + 8]))
        else:
            tasks.append((r, lst))

    kempe_by_cid: Dict[int, Dict[str, Any]] = {}
    with mp.Pool(processes=2) as pool:
        for batch_res in pool.imap_unordered(_kempe_worker_group, tasks):
            for rec in batch_res:
                kempe_by_cid[rec["cid"]] = rec
    assert len(kempe_by_cid) == 249
    dt1 = time.time() - t1
    print(f"[Stage 1] Exact 3-cone & 2-cone Kempe depth computed for ALL 249/249 RSST D-configs ({dt1:.2f}s)", flush=True)

    # ------------------------------------------------------------------------
    # Stage 2: Exact Zero-Kempe (PlanarSpanFarkas) Census for r = 6..10
    # ------------------------------------------------------------------------
    t2 = time.time()
    zk_r_le_10 = run_zero_kempe_r_le_10(kempe_by_cid)
    # Remove large integer bitmask before JSON serialization
    for rec in kempe_by_cid.values():
        rec.pop("g0_bitmask_r_le_10", None)
    dt2 = time.time() - t2
    zk_hits_10 = sorted(cid for cid, info in zk_r_le_10.items() if info["zero_kempe_farkas"])
    print(
        f"[Stage 2] Exact Zero-Kempe Farkas LP on all {len(zk_r_le_10)} r<=10 RSST D-configs: "
        f"{len(zk_hits_10)}/{len(zk_r_le_10)} Zero-Kempe {zk_hits_10} ({dt2:.2f}s)",
        flush=True,
    )

    # ------------------------------------------------------------------------
    # Stage 3: Structural & Isomorphism Taxonomy across 249 D + 358 C
    # ------------------------------------------------------------------------
    t3 = time.time()
    all_target_cids = sorted(set(d_all) | set(c_584))  # 249 D + 358 C = 607 configs
    graphs_all: Dict[int, nx.Graph] = {}
    motifs_all: Dict[int, Dict[str, Any]] = {}
    for u in all_target_cids:
        meta, cf = pool_confs[u]
        G = build_interior_graph(meta, cf)
        graphs_all[u] = G
        motifs_all[u] = extract_motifs(G)

    # Joint exact isomorphism classification across all 607 (249 D + 358 C)
    uncol_cls_all, uncol_reps_all = assign_exact_iso_classes(graphs_all, labeled=False)
    deglab_cls_all, deglab_reps_all = assign_exact_iso_classes(graphs_all, labeled=True)

    # Separate subset counts
    d226_uncol_classes = {uncol_cls_all[u] for u in d_584}
    d226_deglab_classes = {deglab_cls_all[u] for u in d_584}
    d226_uncol_degmulti_pairs = {(uncol_cls_all[u], tuple(motifs_all[u]["deg_multiset"])) for u in d_584}
    d249_uncol_classes = {uncol_cls_all[u] for u in d_all}
    d249_deglab_classes = {deglab_cls_all[u] for u in d_all}
    c358_uncol_classes = {uncol_cls_all[u] for u in c_584}
    c358_deglab_classes = {deglab_cls_all[u] for u in c_584}

    shared_dc_uncol = d226_uncol_classes & c358_uncol_classes
    shared_dc_deglab = d226_deglab_classes & c358_deglab_classes

    # Subgraph containment poset among the 226 active D-configs
    d226_by_uncol: Dict[int, List[int]] = collections.defaultdict(list)
    d226_by_deglab: Dict[int, List[int]] = collections.defaultdict(list)
    for u in d_584:
        d226_by_uncol[uncol_cls_all[u]].append(u)
        d226_by_deglab[deglab_cls_all[u]].append(u)

    poset_uncol = compute_subgraph_containment_poset(uncol_reps_all, d226_by_uncol, labeled=False)
    poset_deglab = compute_subgraph_containment_poset(deglab_reps_all, d226_by_deglab, labeled=True)

    # 2-connected block dictionary for 226 active D-configs
    d226_graphs = {u: graphs_all[u] for u in d_584}
    block_dict_uncol = extract_2conn_block_dictionary(d226_graphs, labeled=False)
    block_dict_deglab = extract_2conn_block_dictionary(d226_graphs, labeled=True)

    # Assemble per-config records for all 249 RSST D-configs
    d_records: List[Dict[str, Any]] = []
    for u in d_all:
        rec = dict(kempe_by_cid[u])
        rec["in_584"] = u in set_584
        rec["zero_kempe_r_le_10"] = zk_r_le_10[u]["zero_kempe_farkas"] if u in zk_r_le_10 else None
        rec["iso_uncolored_cls"] = uncol_cls_all[u]
        rec["iso_deglabeled_cls"] = deglab_cls_all[u]
        rec.update(motifs_all[u])
        d_records.append(rec)

    d226_recs = [x for x in d_records if x["in_584"]]
    d23_recs = [x for x in d_records if not x["in_584"]]

    # Helper for summary stats
    def counter_str(vals: Sequence[Any]) -> Dict[str, int]:
        c = collections.Counter(vals)
        return {str(k): v for k, v in sorted(c.items(), key=lambda kv: kv[0])}

    def summarize_d_set(recs: List[Dict[str, Any]]) -> Dict[str, Any]:
        l3_vals = [x["L3"] for x in recs]
        l2_vals = [x["L2"] for x in recs if x["L2"] is not None]
        dl_vals = [x["delta_L2_minus_L3"] for x in recs if x["delta_L2_minus_L3"] is not None]
        cov_vals = [x["coverage"] for x in recs]
        return {
            "count": len(recs),
            "ring_dist": counter_str([x["r"] for x in recs]),
            "m_dist": counter_str([x["m"] for x in recs]),
            "max_deg_dist": counter_str([x["max_deg"] for x in recs]),
            "n_strict_int_dist": counter_str([x["n_strict_int"] for x in recs]),
            "L3_dist": counter_str(l3_vals),
            "L2_computed_count": len(l2_vals),
            "L2_dist": counter_str(l2_vals),
            "delta_L2_minus_L3_dist": counter_str(dl_vals),
            "L3_min": min(l3_vals),
            "L3_median": float(np.median(l3_vals)),
            "L3_mean": round(float(np.mean(l3_vals)), 3),
            "L3_max": max(l3_vals),
            "L2_min": min(l2_vals) if l2_vals else None,
            "L2_median": float(np.median(l2_vals)) if l2_vals else None,
            "L2_mean": round(float(np.mean(l2_vals)), 3) if l2_vals else None,
            "L2_max": max(l2_vals) if l2_vals else None,
            "coverage_min": round(min(cov_vals), 6),
            "coverage_median": round(float(np.median(cov_vals)), 6),
            "coverage_mean": round(float(np.mean(cov_vals)), 6),
            "coverage_max": round(max(cov_vals), 6),
            "r1_3cone_elim_mean": round(float(np.mean([x["r1_3cone_elim_frac"] for x in recs])), 4),
            "r1_2cone_elim_mean": round(float(np.mean([x["r1_2cone_elim_frac"] for x in recs])), 4),
            "r1_1cone_elim_mean": round(float(np.mean([x["r1_1cone_elim_frac"] for x in recs])), 4),
            "archetype_dist": dict(collections.Counter(x["archetype"] for x in recs).most_common()),
            "strict_int_degs_dist": dict(
                collections.Counter(str(tuple(x["strict_int_degs"])) for x in recs).most_common()
            ),
            "motif_counts": {
                "has_55_edge": sum(x["has_55_edge"] for x in recs),
                "has_555_tri": sum(x["has_555_tri"] for x in recs),
                "has_birkhoff_diamond": sum(x["has_birkhoff_diamond"] for x in recs),
                "has_556_tri": sum(x["has_556_tri"] for x in recs),
                "has_565_path": sum(x["has_565_path"] for x in recs),
                "has_wheel_any": sum(x["has_wheel_any"] for x in recs),
                "has_wheel_full_5": sum(x["has_wheel_full_5"] for x in recs),
                "has_crown_d_5k3": sum(x["has_crown_d_5k3"] for x in recs),
                "has_deg5_art": sum(x["has_deg5_art"] for x in recs),
                "has_deg6_art": sum(x["has_deg6_art"] for x in recs),
                "has_deg7p_art": sum(x["has_deg7p_art"] for x in recs),
                "is_biconnected": sum(x["is_biconnected"] for x in recs),
                "is_chordal": sum(x["is_chordal"] for x in recs),
            },
        }

    # Cross-tab: (r -> L3 stats & coverage stats) for 226 active D
    by_r_stats: Dict[str, Any] = {}
    for r in sorted({x["r"] for x in d226_recs}):
        sub = [x for x in d226_recs if x["r"] == r]
        by_r_stats[str(r)] = {
            "count": len(sub),
            "m_range": [min(x["m"] for x in sub), max(x["m"] for x in sub)],
            "L3_range": [min(x["L3"] for x in sub), max(x["L3"] for x in sub)],
            "L3_mean": round(float(np.mean([x["L3"] for x in sub])), 2),
            "L2_range": [min(x["L2"] for x in sub), max(x["L2"] for x in sub)],
            "coverage_range": [round(min(x["coverage"] for x in sub), 5), round(max(x["coverage"] for x in sub), 5)],
            "zero_kempe_count": sum(1 for x in sub if x["zero_kempe_r_le_10"] is True) if r <= 10 else None,
        }

    # Cross-tab: (archetype -> count, L3_range, L3_mean, r_range, sample_cids)
    by_arch_stats: Dict[str, Any] = {}
    for arch, cnt in collections.Counter(x["archetype"] for x in d226_recs).most_common():
        sub = [x for x in d226_recs if x["archetype"] == arch]
        by_arch_stats[arch] = {
            "count": cnt,
            "r_range": [min(x["r"] for x in sub), max(x["r"] for x in sub)],
            "m_range": [min(x["m"] for x in sub), max(x["m"] for x in sub)],
            "L3_range": [min(x["L3"] for x in sub), max(x["L3"] for x in sub)],
            "L3_mean": round(float(np.mean([x["L3"] for x in sub])), 2),
            "L2_mean": round(float(np.mean([x["L2"] for x in sub])), 2),
            "coverage_mean": round(float(np.mean([x["coverage"] for x in sub])), 4),
            "sample_cids": [x["cid"] for x in sorted(sub, key=lambda z: (z["L3"], z["r"], z["cid"]))[:6]],
        }

    # Cross-tab: (L3 -> count, r_dist, archetype_dist, sample_cids)
    by_L3_stats: Dict[str, Any] = {}
    for L3 in sorted({x["L3"] for x in d226_recs}):
        sub = [x for x in d226_recs if x["L3"] == L3]
        by_L3_stats[str(L3)] = {
            "count": len(sub),
            "r_dist": counter_str([x["r"] for x in sub]),
            "archetype_dist": dict(collections.Counter(x["archetype"] for x in sub).most_common()),
            "coverage_range": [round(min(x["coverage"] for x in sub), 5), round(max(x["coverage"] for x in sub), 5)],
            "cids": [x["cid"] for x in sorted(sub, key=lambda z: (z["r"], z["cid"]))],
        }

    # Top uncolored & degree-labeled G[I] families among 226 active D
    top_uncol_d226 = []
    for cls_id, cids in sorted(d226_by_uncol.items(), key=lambda kv: (-len(kv[1]), kv[0]))[:15]:
        G_rep = uncol_reps_all[cls_id]
        sub = [kempe_by_cid[u] for u in cids]
        top_uncol_d226.append({
            "iso_uncolored_cls": cls_id,
            "count": len(cids),
            "m": G_rep.number_of_nodes(),
            "e_int": G_rep.number_of_edges(),
            "int_deg_seq": sorted(d for _, d in G_rep.degree()),
            "archetypes": sorted({motifs_all[u]["archetype"] for u in cids}),
            "r_range": [min(x["r"] for x in sub), max(x["r"] for x in sub)],
            "L3_range": [min(x["L3"] for x in sub), max(x["L3"] for x in sub)],
            "sample_cids": sorted(cids)[:8],
        })

    top_deglab_d226 = []
    for cls_id, cids in sorted(d226_by_deglab.items(), key=lambda kv: (-len(kv[1]), kv[0]))[:15]:
        G_rep = deglab_reps_all[cls_id]
        sub = [kempe_by_cid[u] for u in cids]
        top_deglab_d226.append({
            "iso_deglabeled_cls": cls_id,
            "count": len(cids),
            "m": G_rep.number_of_nodes(),
            "e_int": G_rep.number_of_edges(),
            "deg_multiset": sorted(G_rep.nodes[v]["deg"] for v in G_rep.nodes()),
            "r_values": sorted({x["r"] for x in sub}),
            "L3_range": [min(x["L3"] for x in sub), max(x["L3"] for x in sub)],
            "cids": sorted(cids),
        })

    # Hardest sporadic vs cleanest low-depth active D-configs
    def brief_rec(x: Dict[str, Any]) -> Dict[str, Any]:
        return {
            "cid": x["cid"],
            "name": x["name"],
            "r": x["r"],
            "m": x["m"],
            "L3": x["L3"],
            "L2": x["L2"],
            "coverage": round(x["coverage"], 5),
            "zero_kempe_r_le_10": x["zero_kempe_r_le_10"],
            "deg_multiset": x["deg_multiset"],
            "strict_int_degs": x["strict_int_degs"],
            "archetype": x["archetype"],
            "r1_3cone_elim_frac": round(x["r1_3cone_elim_frac"], 4),
            "tail_before_zero_3cone": x["tail_before_zero_3cone"],
        }

    hardest_by_L3 = [brief_rec(x) for x in sorted(d226_recs, key=lambda z: (-z["L3"], -z["L2"], z["coverage"], -z["r"]))[:15]]
    hardest_by_low_cov = [brief_rec(x) for x in sorted(d226_recs, key=lambda z: (z["coverage"], -z["L3"]))[:12]]
    easiest_by_L3 = [brief_rec(x) for x in sorted(d226_recs, key=lambda z: (z["L3"], -z["coverage"], z["r"]))[:15]]
    largest_delta_L2_L3 = [brief_rec(x) for x in sorted(d226_recs, key=lambda z: (-z["delta_L2_minus_L3"], -z["L2"], z["cid"]))[:10]]
    zk_r10_details = [brief_rec(x) for x in sorted(d226_recs, key=lambda z: (z["r"], z["L3"], z["cid"])) if x["zero_kempe_r_le_10"] is True]

    # ------------------------------------------------------------------------
    # Stage 4: Structural Profile of the 358 Active C-Configs (Metadata Only)
    # ------------------------------------------------------------------------
    c358_recs = []
    for u in c_584:
        meta, cf = pool_confs[u]
        eq_r, eq_i = cspecs[u]
        mot = motifs_all[u]
        c358_recs.append({
            "cid": u,
            "name": cf.name,
            "r": cf.r,
            "m": cf.m,
            "abs_X": len(eq_r) + len(eq_i),
            "len_eq_r": len(eq_r),
            "len_eq_i": len(eq_i),
            "iso_uncolored_cls": uncol_cls_all[u],
            "iso_deglabeled_cls": deglab_cls_all[u],
            **mot,
        })

    c358_summary = {
        "count": len(c358_recs),
        "ring_dist": counter_str([x["r"] for x in c358_recs]),
        "m_dist": counter_str([x["m"] for x in c358_recs]),
        "max_deg_dist": counter_str([x["max_deg"] for x in c358_recs]),
        "n_strict_int_dist": counter_str([x["n_strict_int"] for x in c358_recs]),
        "abs_X_dist": counter_str([x["abs_X"] for x in c358_recs]),
        "eq_r_eq_i_joint_dist": dict(
            collections.Counter(f"({x['len_eq_r']},{x['len_eq_i']})" for x in c358_recs).most_common()
        ),
        "archetype_dist": dict(collections.Counter(x["archetype"] for x in c358_recs).most_common()),
        "strict_int_degs_dist": dict(
            collections.Counter(str(tuple(x["strict_int_degs"])) for x in c358_recs).most_common(15)
        ),
        "distinct_uncolored_GI_classes": len(c358_uncol_classes),
        "distinct_deglabeled_GI_classes": len(c358_deglab_classes),
        "shared_uncolored_GI_classes_with_226D": len(shared_dc_uncol),
        "shared_deglabeled_GI_classes_with_226D": len(shared_dc_deglab),
        "mean_r": round(float(np.mean([x["r"] for x in c358_recs])), 3),
        "mean_m": round(float(np.mean([x["m"] for x in c358_recs])), 3),
        "mean_n5": round(float(np.mean([x["n_5"] for x in c358_recs])), 3),
        "mean_max_deg": round(float(np.mean([x["max_deg"] for x in c358_recs])), 3),
        "motif_counts": {
            "has_55_edge": sum(x["has_55_edge"] for x in c358_recs),
            "has_555_tri": sum(x["has_555_tri"] for x in c358_recs),
            "has_birkhoff_diamond": sum(x["has_birkhoff_diamond"] for x in c358_recs),
            "has_556_tri": sum(x["has_556_tri"] for x in c358_recs),
            "has_565_path": sum(x["has_565_path"] for x in c358_recs),
            "has_wheel_any": sum(x["has_wheel_any"] for x in c358_recs),
            "has_wheel_full_5": sum(x["has_wheel_full_5"] for x in c358_recs),
            "has_crown_d_5k3": sum(x["has_crown_d_5k3"] for x in c358_recs),
            "has_deg6_art": sum(x["has_deg6_art"] for x in c358_recs),
            "is_biconnected": sum(x["is_biconnected"] for x in c358_recs),
        },
    }

    dt3 = time.time() - t3
    elapsed_total = time.time() - t0

    summary: Dict[str, Any] = {
        "metadata": {
            "script": "NewIdeas/active_spine/pathway_b_symbolic_kempe/factor_rsst_226_d_kempe.py",
            "total_rsst": 633,
            "total_rsst_D": 249,
            "total_rsst_C": 384,
            "active_584_D": 226,
            "dropped_rsst_D": 23,
            "dropped_rsst_D_cids": d_dropped,
            "active_584_C": 358,
            "timings_s": {
                "kempe_249_d": round(dt1, 2),
                "zero_kempe_r_le_10": round(dt2, 2),
                "taxonomy_and_c_profile": round(dt3, 2),
                "total": round(elapsed_total, 2),
            },
        },
        "active_226_D_summary": summarize_d_set(d226_recs),
        "all_249_D_summary": summarize_d_set(d_records),
        "dropped_23_D_summary": summarize_d_set(d23_recs),
        "active_226_D_by_ring": by_r_stats,
        "active_226_D_by_L3": by_L3_stats,
        "active_226_D_by_archetype": by_arch_stats,
        "zero_kempe_r_le_10": {
            "tested_count": len(zk_r_le_10),
            "all_tested_in_584": all(cid in set_584 for cid in zk_r_le_10),
            "zero_kempe_count": len(zk_hits_10),
            "zero_kempe_cids": zk_hits_10,
            "zero_kempe_details": zk_r10_details,
            "non_zk_r_le_10_L3_range": [
                min(kempe_by_cid[c]["L3"] for c in zk_r_le_10 if not zk_r_le_10[c]["zero_kempe_farkas"]),
                max(kempe_by_cid[c]["L3"] for c in zk_r_le_10 if not zk_r_le_10[c]["zero_kempe_farkas"]),
            ],
            "zk_r_le_10_L3_range": [
                min(kempe_by_cid[c]["L3"] for c in zk_hits_10),
                max(kempe_by_cid[c]["L3"] for c in zk_hits_10),
            ] if zk_hits_10 else [],
            "per_cid": {str(k): v for k, v in sorted(zk_r_le_10.items())},
        },
        "schema_compression_taxonomy_226_D": {
            "distinct_uncolored_GI_classes_226D": len(d226_uncol_classes),
            "distinct_deglabeled_GI_classes_226D": len(d226_deglab_classes),
            "distinct_uncol_GI_plus_degmultiset_pairs_226D": len(d226_uncol_degmulti_pairs),
            "distinct_deg_multisets_226D": len({tuple(x["deg_multiset"]) for x in d226_recs}),
            "distinct_uncolored_GI_classes_249D": len(d249_uncol_classes),
            "distinct_deglabeled_GI_classes_249D": len(d249_deglab_classes),
            "multi_config_deglabeled_GI_classes_226D": sum(1 for v in d226_by_deglab.values() if len(v) > 1),
            "top_uncolored_GI_classes_226D": top_uncol_d226,
            "top_deglabeled_GI_classes_226D": top_deglab_d226,
            "subgraph_poset_uncolored_226D": poset_uncol,
            "subgraph_poset_deglabeled_226D": poset_deglab,
            "biconnected_blocks_uncolored_226D": block_dict_uncol,
            "biconnected_blocks_deglabeled_226D": block_dict_deglab,
        },
        "extremes_and_families_226_D": {
            "hardest_by_L3": hardest_by_L3,
            "hardest_by_low_coverage": hardest_by_low_cov,
            "easiest_by_L3": easiest_by_L3,
            "largest_2cone_vs_3cone_depth_gap": largest_delta_L2_L3,
        },
        "active_358_C_summary": c358_summary,
        "contrast_226D_vs_358C": {
            "mean_r": [round(float(np.mean([x["r"] for x in d226_recs])), 3), c358_summary["mean_r"]],
            "mean_m": [round(float(np.mean([x["m"] for x in d226_recs])), 3), c358_summary["mean_m"]],
            "mean_n5": [round(float(np.mean([x["n_5"] for x in d226_recs])), 3), c358_summary["mean_n5"]],
            "mean_max_deg": [round(float(np.mean([x["max_deg"] for x in d226_recs])), 3), c358_summary["mean_max_deg"]],
            "uncolored_GI_classes": [len(d226_uncol_classes), len(c358_uncol_classes)],
            "deglabeled_GI_classes": [len(d226_deglab_classes), len(c358_deglab_classes)],
            "shared_uncolored_GI_classes": len(shared_dc_uncol),
            "shared_deglabeled_GI_classes": len(shared_dc_deglab),
        },
        "all_249_D_records": d_records,
    }

    out_path = HERE / "factor_rsst_226_d_summary.json"
    out_path.write_text(json.dumps(summary, indent=2))

    # Print crisp quantitative report to stdout
    s226 = summary["active_226_D_summary"]
    s249 = summary["all_249_D_summary"]
    sc = summary["schema_compression_taxonomy_226_D"]
    print("\n" + "=" * 78)
    print(f"PROBE B1 COMPLETE in {elapsed_total:.2f}s -> {out_path.name}")
    print("=" * 78)
    print(f"1. KEMPE DEPTH CENSUS (226 Active D in Main584 | all 249 RSST D):")
    print(f"   3-Cone L3 (226): min={s226['L3_min']}, med={s226['L3_median']}, mean={s226['L3_mean']}, max={s226['L3_max']}")
    print(f"   3-Cone L3 dist (226): {s226['L3_dist']}")
    print(f"   3-Cone L3 dist (249): {s249['L3_dist']}")
    print(f"   2-Cone L2 (226): min={s226['L2_min']}, med={s226['L2_median']}, mean={s226['L2_mean']}, max={s226['L2_max']}")
    print(f"   Delta (L2 - L3) (226): {s226['delta_L2_minus_L3_dist']}")
    print(f"   Coverage |S0|/|All(r)| (226): min={s226['coverage_min']:.5f}, med={s226['coverage_median']:.5f}, max={s226['coverage_max']:.5f}")
    print(f"   Round-1 elim frac (226): 1-cone={s226['r1_1cone_elim_mean']:.4f}, 2-cone={s226['r1_2cone_elim_mean']:.4f}, 3-cone={s226['r1_3cone_elim_mean']:.4f}")
    print(f"   Zero-Kempe (r<=10, all 34 active): {len(zk_hits_10)}/34 = {zk_hits_10}, ZK L3 range={summary['zero_kempe_r_le_10']['zk_r_le_10_L3_range']} vs non-ZK L3 range={summary['zero_kempe_r_le_10']['non_zk_r_le_10_L3_range']}")
    print(f"\n2. INTERIOR-CORE SCHEMA COUNT (226 Active D):")
    print(f"   Distinct uncolored G[I] iso classes:        {sc['distinct_uncolored_GI_classes_226D']} / 226 (249D: {sc['distinct_uncolored_GI_classes_249D']})")
    print(f"   Distinct degree-labeled G[I] iso classes:   {sc['distinct_deglabeled_GI_classes_226D']} / 226 (249D: {sc['distinct_deglabeled_GI_classes_249D']})")
    print(f"   Distinct (uncolored G[I], deg_multiset):    {sc['distinct_uncol_GI_plus_degmultiset_pairs_226D']} / 226")
    print(f"   Distinct interior deg multisets:            {sc['distinct_deg_multisets_226D']} / 226")
    print(f"   Subgraph poset (uncolored): {poset_uncol['minimal_class_count']} minimal / {poset_uncol['total_active_classes']} classes")
    print(f"   Subgraph poset (deg-labeled): {poset_deglab['minimal_class_count']} minimal / {poset_deglab['total_active_classes']} classes")
    print(f"   2-conn blocks (>=3): {block_dict_uncol['total_blocks_ge3']} occurrences -> {block_dict_uncol['distinct_iso_classes']} uncol / {block_dict_deglab['distinct_iso_classes']} deg-labeled iso classes")
    print(f"   Archetypes (226D): {s226['archetype_dist']}")
    print(f"   Strict-int hubs (226D): {s226['strict_int_degs_dist']}")
    print(f"   Motifs (226D): {s226['motif_counts']}")
    print(f"\n3. CONTRAST 226 Active D vs 358 Active C:")
    ct = summary["contrast_226D_vs_358C"]
    print(f"   mean r:       D={ct['mean_r'][0]} vs C={ct['mean_r'][1]}")
    print(f"   mean m:       D={ct['mean_m'][0]} vs C={ct['mean_m'][1]}")
    print(f"   mean n_5:     D={ct['mean_n5'][0]} vs C={ct['mean_n5'][1]}")
    print(f"   mean max_deg: D={ct['mean_max_deg'][0]} vs C={ct['mean_max_deg'][1]}")
    print(f"   uncol G[I]:   D={ct['uncolored_GI_classes'][0]} vs C={ct['uncolored_GI_classes'][1]} (shared={ct['shared_uncolored_GI_classes']})")
    print(f"   deglab G[I]:  D={ct['deglabeled_GI_classes'][0]} vs C={ct['deglabeled_GI_classes'][1]} (shared={ct['shared_deglabeled_GI_classes']})")
    print(f"   C |X| dist:   {c358_summary['abs_X_dist']} | (|eq_r|,|eq_i|): {c358_summary['eq_r_eq_i_joint_dist']}")
    print(f"   C archetypes: {c358_summary['archetype_dist']}")
    print("\n4. TOP 5 EASIEST (LOWEST L3) & TOP 5 HARDEST (HIGHEST L3) ACTIVE 226 D:")
    for tag, lst in [("EASIEST", easiest_by_L3[:5]), ("HARDEST", hardest_by_L3[:5])]:
        print(f"   [{tag}]")
        for x in lst:
            print(f"     cid={x['cid']:3d} ({x['name']:10s}) r={x['r']:2d} m={x['m']:2d} L3={x['L3']:2d} L2={x['L2']:2d} cov={x['coverage']:.5f} zk={x['zero_kempe_r_le_10']} arch={x['archetype']} degs={x['deg_multiset']}")


if __name__ == "__main__":
    main()
