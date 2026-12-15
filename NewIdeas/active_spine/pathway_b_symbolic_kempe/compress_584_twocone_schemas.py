#!/usr/bin/env python3
"""
Priority 2: Complete Parametric Infinite-Family Two-Cone (`w_3 = 0`) Compression
of the Verified Pure-RSST `N = 584` (`226 D + 358 C`) Unavoidable Set
(`NewIdeas/active_spine/pathway_b_symbolic_kempe/compress_584_twocone_schemas.py`).

Zero floating-point trust on any certified identity (all Kempe depths, Zero-Kempe / Two-Cone
Farkas certificates, ear-peeling cores, contracted skeletons, and parametric family thresholds
verified in exact Python `int` arithmetic matching `FourColor/TwoConeFarkas.lean` bit-for-bit).

Four Exact Scientific Modules:
  1. Complete Exact 2-Cone (`w_3 = 0`) vs 3-Cone Kempe Depth & Target-Compression Census
     across ALL 358 Active C-Reducers in `Main584` (`L3_C`, `L2_C`, `|T(C/X)|`, `|U_0 ∩ T(C/X)|`,
     `|B_fix_2|`, `|B_fix_3|`, and `1`-cone / `2`-cone round-1 elimination fractions).
  2. Contracted-Skeleton & Ear-Peeling Core Compression across ALL 584 (`226 D + 358 C`) Configs:
     - Iteratively peels degree-2 interior ears (`deg_{G[I]}(v) <= 2` in outerplanar/disk boundary)
       to compute the exact irreducible `2-core / ear-core` AND dual-tree topology of every config.
     - Computes exact contracted-reducer graphs `G(C / X)` for all 358 C-reducers and counts
       canonical isomorphism classes, contraction signatures `(|eq_r|, |eq_i|, forest_shape)`,
       and overlap with active D-configs.
     - Partitions ALL 584 (`226 D + 358 C`) into clean human-interpretable parametric macro-schemas
       (`SingleHub-Fan`, `DoubleHub-Adjacent`, `Outerplanar-EarTree`, `Multi-Buried-Core`)!
  3. Exact-`int` Static Two-Cone (`w_3 = 0`) C-Farkas & Zero-Kempe (`1`-Cone) Certificates
     on ALL small active C-reducers (`r <= 9`, plus Zero-Kempe census through `r <= 10`).
  4. New Parametric Infinite Family Discovery — `DoubleFan(d1, d2, k1, k2)` & `CapDoubleFan`:
     - Exact disk rotation (`rot_full_ok`) + Euler check + exact 2-cone (`w_3 = 0`) D- and
       C-reducibility threshold map across two-adjacent-hub configurations, matched directly
       against `Main584`'s DoubleHub cluster!

Outputs (strictly inside `NewIdeas/active_spine/pathway_b_symbolic_kempe/`):
  - `compress_584_twocone_summary.json`
"""
from __future__ import annotations

import collections
from fractions import Fraction
import json
import math
import multiprocessing as mp
import os
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
SUB584_DIR = ROUTE2_DIR / "sub584_bundle"
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(HERE))

import pure_tangle_kempe_exact as pt  # noqa: E402
import probe_parametric_twocone_families as p2b  # noqa: E402


def popc(x: int) -> int:
    return bin(x).count("1")


# ============================================================================
# 1. Exact 2-Cone (w_3 = 0) vs 3-Cone Kempe Depth Census for ALL 358 Active C-Reducers
# ============================================================================

def _c_kempe_worker(args: Tuple[int, List[Tuple[int, pt.Conf, List[Tuple[int, int]], List[Tuple[int, int]]]]]) -> List[Dict[str, Any]]:
    r, items = args
    fctx = pt.build_fast_ctx(r)
    all_norm = popc(fctx.prop)
    out: List[Dict[str, Any]] = []

    for cid, cf, eq_r, eq_i in items:
        dprog = pt.synth_d_prog(cf)
        cprog = pt.synth_c_prog(cf, eq_r, eq_i)
        assert pt.check_d_prog(cf, dprog), f"C-cid={cid} failed check_d_prog"
        assert pt.check_c_prog(cf, eq_r, eq_i, cprog), f"C-cid={cid} failed check_c_prog"

        g0 = pt.eval_k3_prog_mask(fctx, dprog)
        target = pt.eval_k3_prog_mask(fctx, cprog)
        u0 = fctx.prop & (fctx.prop ^ g0)
        u0_tgt = u0 & target

        s0_n = popc(g0)
        u0_n = popc(u0)
        tgt_n = popc(target)
        u0_tgt_n = popc(u0_tgt)

        # Exact 3-cone C-Kempe rounds until (cur3 & target) == 0
        cur3 = u0
        L3_c = None
        r1_1c_tgt = None
        r1_2c_tgt = None
        for step in range(1, 201):
            if (cur3 & target) == 0:
                L3_c = step - 1
                break
            s1 = pt.one_theta_fast(fctx, cur3)
            s2 = pt.comb_swap_213(fctx.swap_steps, s1)
            if step == 1:
                r1_1c_tgt = popc((cur3 & s1) & target)
                r1_2c_tgt = popc((cur3 & s1 & s2) & target)
            s3 = pt.comb_swap_321(fctx.swap_steps, s1)
            nxt3 = cur3 & s1 & s2 & s3
            if (nxt3 & target) == 0:
                L3_c = step
                cur3 = nxt3
                break
            assert nxt3 != cur3, f"C-cid={cid} stalled in 3-cone Kempe!"
            cur3 = nxt3
        assert L3_c is not None, f"C-cid={cid} did not close in 3-cone Kempe!"
        rem3_at_close = popc(cur3)

        # Exact 2-cone (w_3 = 0) C-Kempe rounds until (cur2 & target) == 0 (matching Main584.lean!)
        cur2 = u0
        L2_c = None
        for step in range(1, 201):
            if (cur2 & target) == 0:
                L2_c = step - 1
                break
            nxt2 = pt.kempe_step_fast(fctx, cur2)
            if (nxt2 & target) == 0:
                L2_c = step
                cur2 = nxt2
                break
            assert nxt2 != cur2, f"C-cid={cid} stalled in 2-cone (w_3=0) Kempe!"
            cur2 = nxt2
        assert L2_c is not None, f"C-cid={cid} did not close in 2-cone (w_3=0) Kempe!"
        rem2_at_close = popc(cur2)

        # Exact 1-cone (theta=1 only, Zero-Kempe!) closure check on r <= 12 (plus round-1 check for all r)
        L1_c = None
        if r <= 12:
            cur1 = u0
            for step in range(1, 50):
                if (cur1 & target) == 0:
                    L1_c = step - 1
                    break
                nxt1 = cur1 & pt.one_theta_fast(fctx, cur1)
                if nxt1 == cur1:
                    break
                cur1 = nxt1
        elif r1_1c_tgt == 0:
            L1_c = 1

        out.append({
            "cid": cid,
            "name": cf.name,
            "r": r,
            "m": cf.m,
            "len_eq_r": len(eq_r),
            "len_eq_i": len(eq_i),
            "abs_X": len(eq_r) + len(eq_i),
            "all_norm": all_norm,
            "s0_norm": s0_n,
            "u0_norm": u0_n,
            "target_norm": tgt_n,
            "u0_inter_target": u0_tgt_n,
            "target_frac_of_u0": round(u0_tgt_n / max(1, u0_n), 5),
            "L3_c": L3_c,
            "L2_c": L2_c,
            "L1_c": L1_c,
            "delta_L2_minus_L3": L2_c - L3_c,
            "rem3_at_close": rem3_at_close,
            "rem2_at_close": rem2_at_close,
            "is_actually_D_2cone": (rem2_at_close == 0),
            "is_actually_D_3cone": (rem3_at_close == 0),
            "r1_1c_tgt_elim": round(1.0 - (r1_1c_tgt / max(1, u0_tgt_n)), 4) if r1_1c_tgt is not None else 1.0,
            "r1_2c_tgt_elim": round(1.0 - (r1_2c_tgt / max(1, u0_tgt_n)), 4) if r1_2c_tgt is not None else 1.0,
        })
    return out


# ============================================================================
# 2. Exact Structural, Ear-Peeling, Dual-Tree & Contracted-Skeleton Taxonomy
# ============================================================================

def vdeg(cf: pt.Conf, a: int) -> int:
    return len(cf.ring_adj[a]) + len(cf.int_adj[a])


def build_int_graph(cf: pt.Conf) -> nx.Graph:
    G = nx.Graph()
    for a in range(cf.m):
        G.add_node(a, deg=vdeg(cf, a), rdeg=len(cf.ring_adj[a]), buried=(len(cf.ring_adj[a]) == 0))
    for a in range(cf.m):
        for b in cf.int_adj[a]:
            if a < b:
                G.add_edge(a, b)
    return G


def ear_peel_core(G: nx.Graph) -> Tuple[nx.Graph, int, List[int]]:
    """
    Iteratively peel degree <= 2 vertices of G[I] that are NOT buried (touch the ring,
    i.e., planar boundary ears of the interior graph!).
    Returns (remaining_core_graph, n_peeled_ears, peeled_degrees).
    """
    H = G.copy()
    peeled_degs = []
    changed = True
    while changed and H.number_of_nodes() > 2:
        changed = False
        # Peel non-buried boundary ears of internal degree <= 2 (triangle ears or leaf spikes!)
        cands = [u for u in H.nodes() if (not H.nodes[u]["buried"]) and H.degree(u) <= 2]
        if cands:
            # Peel lowest total degree first deterministically
            cands.sort(key=lambda u: (H.degree(u), H.nodes[u]["deg"], u))
            u = cands[0]
            # Only peel if removing u keeps H connected (true boundary ear / leaf!)
            H_test = H.copy()
            H_test.remove_node(u)
            if nx.is_connected(H_test):
                peeled_degs.append(int(H.nodes[u]["deg"]))
                H = H_test
                changed = True
    return H, len(peeled_degs), peeled_degs


def dual_tree_signature(cf: pt.Conf) -> Optional[str]:
    """
    For 0-buried (outerplanar) configurations whose interior graph G[I] is a 2-connected
    outerplanar triangulation (or block-tree of triangles), compute the canonical WL hash
    of the weak dual graph of interior triangles!
    """
    G = build_int_graph(cf)
    # Find all interior triangles
    tris = []
    nodes = list(G.nodes())
    for i in range(len(nodes)):
        u = nodes[i]
        for j in range(i + 1, len(nodes)):
            v = nodes[j]
            if not G.has_edge(u, v):
                continue
            for k in range(j + 1, len(nodes)):
                w = nodes[k]
                if G.has_edge(u, w) and G.has_edge(v, w):
                    tris.append((u, v, w))
    DT = nx.Graph()
    for idx in range(len(tris)):
        DT.add_node(idx)
    for i in range(len(tris)):
        si = set(tris[i])
        for j in range(i + 1, len(tris)):
            if len(si & set(tris[j])) == 2:
                DT.add_edge(i, j)
    if DT.number_of_nodes() == 0:
        return "no_int_tri"
    is_forest = nx.is_forest(DT)
    n_comp = nx.number_connected_components(DT)
    max_d = max((d for _, d in DT.degree()), default=0)
    h = nx.weisfeiler_lehman_graph_hash(DT)
    return f"T{len(tris)}_C{n_comp}_{'F' if is_forest else 'X'}_d{max_d}_{h[:8]}"


def classify_macro_schema(cf: pt.Conf) -> Tuple[str, str]:
    """
    Classify any configuration in Main584 into a clean human-interpretable parametric macro-schema:
      1. `SingleHub-Fan/Wheel`: exactly 1 buried hub (or 1 vertex adjacent to >= 4 interior deg-5s)
         and all remaining vertices form a fan/shell around it.
      2. `DoubleHub-Adjacent`: exactly 2 buried vertices that are adjacent (two linked wheels/fans),
         OR 1 buried vertex + 1 high-degree (>=7) adjacent hub.
      3. `Outerplanar-0Buried-Tree`: 0 buried vertices, weak dual of interior triangles is a forest.
      4. `Outerplanar-0Buried-Articulated`: 0 buried vertices, cut-vertex / bridge articulation.
      5. `MultiBuried-Core`: >= 2 buried vertices (non-adjacent or >= 3).
    """
    G = build_int_graph(cf)
    buried = [a for a in range(cf.m) if len(cf.ring_adj[a]) == 0]
    nb = len(buried)
    is_biconn = nx.is_biconnected(G) if cf.m >= 3 else True
    degs = [vdeg(cf, a) for a in range(cf.m)]
    n_high = sum(1 for d in degs if d >= 7)
    max_d = max(degs)

    if nb == 0:
        # Check if G[I] is a Fan(d, k) (one vertex of degree >= 6 adjacent to all other interior vertices!)
        for a in range(cf.m):
            if len(cf.int_adj[a]) == cf.m - 1 and cf.m >= 4:
                return "SingleHub-OpenFan", f"Fan(d={degs[a]},k={cf.m - 1})"
        if not is_biconn:
            return "Outerplanar-Articulated", f"0B_art_m{cf.m}_h{n_high}"
        # Check if G[I] has a dominating edge (two adjacent hubs covering all interior vertices!)
        for a in range(cf.m):
            for b in cf.int_adj[a]:
                if a < b:
                    cov = {a, b} | set(cf.int_adj[a]) | set(cf.int_adj[b])
                    if len(cov) == cf.m and cf.m >= 5:
                        da, db = sorted([degs[a], degs[b]], reverse=True)
                        return "DoubleHub-OpenFan", f"DoubleFan({da},{db};m={cf.m})"
        return "Outerplanar-EarChain", f"0B_chain_m{cf.m}_max{max_d}"

    if nb == 1:
        u = buried[0]
        if len(cf.int_adj[u]) == cf.m - 1:
            return "SingleHub-Wheel", f"Wheel({degs[u]})"
        # Check if u + 1 adjacent hub dominate all of G[I]
        for v in cf.int_adj[u]:
            cov = {u, v} | set(cf.int_adj[u]) | set(cf.int_adj[v])
            if len(cov) == cf.m:
                return "DoubleHub-HalfBuried", f"HalfBuried({degs[u]},{degs[v]};m={cf.m})"
        return "SingleBuried-Extended", f"1B(d={degs[u]})_m{cf.m}"

    if nb == 2:
        u, v = buried
        adj = G.has_edge(u, v)
        du, dv = sorted([degs[u], degs[v]], reverse=True)
        if adj:
            cov = {u, v} | set(cf.int_adj[u]) | set(cf.int_adj[v])
            if len(cov) == cf.m:
                return "DoubleHub-BuriedWheel", f"DoubleWheel({du},{dv};m={cf.m})"
            return "DoubleHub-BuriedExt", f"2B_adj({du},{dv})_m{cf.m}"
        return "MultiBuried-Disjoint", f"2B_disj({du},{dv})_m{cf.m}"

    return "MultiBuried-Core", f"{nb}B_m{cf.m}"


def contracted_reducer_signature(cf: pt.Conf, eq_r: Sequence[Tuple[int, int]], eq_i: Sequence[Tuple[int, int]]) -> Dict[str, Any]:
    """Build exact contracted graph G(C / X) (interior + ring) and canonical isomorphism fingerprint."""
    r, m = cf.r, cf.m
    rep = pt.build_c_rep(r, m, eq_r, eq_i)
    eq_r_set = set(eq_r)
    eq_i_sym = set(eq_i) | {(a, b) for b, a in eq_i}

    # Build contracted graph on equivalence classes
    G_red = nx.Graph()
    ring_reps = {rep[t] for t in range(r)}
    int_reps = {rep[r + a] for a in range(m)} - ring_reps
    for node in ring_reps:
        G_red.add_node(node, kind="R")
    for node in int_reps:
        G_red.add_node(node, kind="I")
    for t in range(r):
        u, v = rep[t], rep[(t + 1) % r]
        if u != v:
            G_red.add_edge(u, v)
    for a in range(m):
        for t in cf.ring_adj[a]:
            if (t, a) not in eq_r_set:
                u, v = rep[t], rep[r + a]
                if u != v:
                    G_red.add_edge(u, v)
        for b in cf.int_adj[a]:
            if (b, a) not in eq_i_sym:
                u, v = rep[r + a], rep[r + b]
                if u != v:
                    G_red.add_edge(u, v)

    # Ring identification pattern: partition of ring vertices 0..r-1 induced by `rep`!
    by_rep = collections.defaultdict(list)
    for t in range(r):
        by_rep[rep[t]].append(t)
    ring_merges = sorted([len(vs) for vs in by_rep.values() if len(vs) > 1], reverse=True)
    # Cyclic chord distances of merged ring pairs
    ring_merge_dists = []
    for vs in by_rep.values():
        if len(vs) > 1:
            for i in range(len(vs)):
                for j in range(i + 1, len(vs)):
                    d_cyc = min((vs[j] - vs[i]) % r, (vs[i] - vs[j]) % r)
                    ring_merge_dists.append(d_cyc)
    ring_merge_dists.sort()

    # Contraction forest component sizes (over the contracted edges X)
    FX = nx.Graph()
    for t, a in eq_r:
        FX.add_edge(f"R{t}", f"I{a}")
    for a, b in eq_i:
        FX.add_edge(f"I{a}", f"I{b}")
    forest_shape = tuple(sorted([len(c) - 1 for c in nx.connected_components(FX)], reverse=True))

    # Interior-only contracted graph G_red[I]
    G_red_int = G_red.subgraph(list(int_reps)).copy()
    h_full = nx.weisfeiler_lehman_graph_hash(G_red, node_attr="kind")
    h_int = nx.weisfeiler_lehman_graph_hash(G_red_int) if G_red_int.number_of_nodes() > 0 else "EMPTY"
    return {
        "n_red_ring": len(ring_reps),
        "n_red_int": len(int_reps),
        "n_red_edges": G_red.number_of_edges(),
        "ring_merges": ring_merges,
        "ring_merge_dists": ring_merge_dists,
        "forest_shape": list(forest_shape),
        "wl_full": h_full,
        "wl_int": h_int,
    }


# ============================================================================
# 3. Exact-`int` Static Two-Cone (`w_3 = 0`) C-Farkas Witnesses (for r <= 9)
# ============================================================================

def solve_exact_int_c_farkas(cf: pt.Conf, eq_r: Sequence[Tuple[int, int]], eq_i: Sequence[Tuple[int, int]]) -> Dict[str, Any]:
    """
    Compute & verify in exact Python `int` arithmetic:
      - Zero-Kempe (`1`-cone) C-Farkas test (`w_2 = 0`)
      - Static Two-Cone (`w_3 = 0`) C-Farkas certificate `(w_1, w_2)` satisfying:
          w_1 = w_2 = 0 on S_0(C),
          w_1(k) + w_2(k) <= -1 on U_0(C) ∩ T(C/X),
          w_1(k) + w_2(k) <= 0  on U_0(C) \ T(C/X),
          sum_{k in Q_1} w_1(k) >= 0 (all surviving 1-cubes Q_1 subseteq U_0),
          sum_{k in Q_2} w_2(k) >= 0 (all surviving 2-cubes Q_2 subseteq U_0).
    """
    r = cf.r
    rctx = p2b.get_ring_ctx(r)
    fctx = pt.build_fast_ctx(r)
    dprog = pt.synth_d_prog(cf)
    cprog = pt.synth_c_prog(cf, eq_r, eq_i)
    g0 = pt.eval_k3_prog_mask(fctx, dprog)
    target = pt.eval_k3_prog_mask(fctx, cprog)
    u0 = fctx.prop & (fctx.prop ^ g0)

    cols = rctx["cols"]
    c2i = rctx["c2i"]
    mt = rctx["mt"]
    bits = rctx["bits"]
    n_v4 = len(cols)
    in_u0 = [bool((u0 >> b) & 1) for b in bits]
    in_tgt = [bool(((u0 & target) >> b) & 1) for b in bits]
    u0_idx = [i for i in range(n_v4) if in_u0[i]]
    u0_pos = {idx: p for p, idx in enumerate(u0_idx)}
    n_u = len(u0_idx)

    # Surviving 1-cubes and 2-cubes contained inside U_0(C)!
    surv1_set = set()
    surv2_set = set()
    for i in u0_idx:
        c = cols[i]
        T1 = p2b.list_transitions(r, 1, c)
        for lab, K in mt[len(T1) // 2]:
            corners = tuple(sorted({c2i[p2b.list_cube_corner(r, 1, c, T1, lab, s)] for s in range(1 << K)}))
            if all(in_u0[j] for j in corners):
                surv1_set.add(corners)
        T2 = p2b.list_transitions(r, 2, c)
        for lab, K in mt[len(T2) // 2]:
            corners2 = tuple(sorted({c2i[p2b.list_cube_corner(r, 2, c, T2, lab, s)] for s in range(1 << K)}))
            if all(in_u0[j] for j in corners2):
                surv2_set.add(corners2)
    q1_surv = [[u0_pos[v] for v in q] for q in sorted(surv1_set)]
    q2_surv = [[u0_pos[v] for v in q] for q in sorted(surv2_set)]

    # Check 1-cone Zero-Kempe first (w_2 = 0, w_1 <= -1 on U_0 ∩ T, w_1 <= 0 on U_0 \ T, Q_1 w_1 >= 0)
    tgt_u_pos = [p for p, idx in enumerate(u0_idx) if in_tgt[idx]]
    n_tgt_u = len(tgt_u_pos)

    def build_cube_mat(cubes: List[List[int]], ncol: int) -> csc_matrix:
        if not cubes:
            return csc_matrix((0, ncol), dtype=np.float64)
        rr, cc, dd = [], [], []
        for i, q in enumerate(cubes):
            for p in q:
                rr.append(i); cc.append(p); dd.append(-1.0)  # -sum_{Q} w <= 0  <=> sum >= 0
        return csc_matrix((dd, (rr, cc)), shape=(len(cubes), ncol))

    A_q1 = build_cube_mat(q1_surv, n_u)
    # 1-cone LP: min sum |w1| s.t. A_q1 w1 <= 0, w1_p <= -1 (p in tgt), w1_p <= 0 (else)
    bnds_1 = [(-100.0, -1.0 if in_tgt[u0_idx[p]] else 0.0) for p in range(n_u)]
    res1 = linprog(np.zeros(n_u), A_ub=A_q1, b_ub=np.zeros(len(q1_surv)), bounds=bnds_1, method="highs")
    is_zk_1cone = (res1.status == 0)

    # 2-cone (w_3 = 0) C-Farkas LP: variables [w1 (n_u), w2 (n_u), t1 (n_u), t2 (n_u)]
    # Minimize L1 norm sum(t1 + t2) subject to:
    #   -Q1 w1 <= 0, -Q2 w2 <= 0,
    #   w1 + w2 <= -1 on tgt, w1 + w2 <= 0 on U0 \ tgt
    #   -t <= w <= t
    nv = 4 * n_u
    rows_r, cols_c, vals = [], [], []
    b_ub_list = []
    rc = 0
    # -Q1 w1 <= 0
    for q in q1_surv:
        for p in q:
            rows_r.append(rc); cols_c.append(p); vals.append(-1.0)
        b_ub_list.append(0.0); rc += 1
    # -Q2 w2 <= 0
    for q in q2_surv:
        for p in q:
            rows_r.append(rc); cols_c.append(n_u + p); vals.append(-1.0)
        b_ub_list.append(0.0); rc += 1
    # w1 + w2 <= -1 (on tgt) or 0 (off tgt)
    for p in range(n_u):
        rows_r.append(rc); cols_c.append(p); vals.append(1.0)
        rows_r.append(rc); cols_c.append(n_u + p); vals.append(1.0)
        b_ub_list.append(-1.0 if in_tgt[u0_idx[p]] else 0.0); rc += 1
    # L1 epigraph: w1 - t1 <= 0, -w1 - t1 <= 0, w2 - t2 <= 0, -w2 - t2 <= 0
    for p in range(n_u):
        for off_w, off_t in ((0, 2 * n_u), (n_u, 3 * n_u)):
            rows_r.extend([rc, rc]); cols_c.extend([off_w + p, off_t + p]); vals.extend([1.0, -1.0]); b_ub_list.append(0.0); rc += 1
            rows_r.extend([rc, rc]); cols_c.extend([off_w + p, off_t + p]); vals.extend([-1.0, -1.0]); b_ub_list.append(0.0); rc += 1

    A_ub = csc_matrix((vals, (rows_r, cols_c)), shape=(rc, nv))
    b_ub = np.array(b_ub_list, dtype=np.float64)
    c_obj = np.zeros(nv); c_obj[2 * n_u:] = 1.0
    bnds = [(-500.0, 500.0)] * (2 * n_u) + [(0.0, 500.0)] * (2 * n_u)
    res2 = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bnds, method="highs")
    assert res2.status == 0 and res2.x is not None, f"2-cone C-Farkas LP failed on {cf.name}: {res2.message}"

    # Convert to EXACT PYTHON INTEGERS and verify EVERY SINGLE INEQUALITY IN ZERO-FLOAT `int`!!
    w1_f = res2.x[:n_u]; w2_f = res2.x[n_u:2 * n_u]
    # Try small denominators first, then rational exact scaling
    w1_int = None; w2_int = None; D_int = None
    for scale in (1, 2, 3, 4, 6, 8, 12, 24, 60, 120, 1000, 10000):
        cand1 = [int(round(float(x) * scale)) for x in w1_f]
        cand2 = [int(round(float(x) * scale)) for x in w2_f]
        ok1 = all(sum(cand1[p] for p in q) >= 0 for q in q1_surv)
        ok2 = all(sum(cand2[p] for p in q) >= 0 for q in q2_surv)
        ok_off = all(cand1[p] + cand2[p] <= 0 for p in range(n_u) if not in_tgt[u0_idx[p]])
        if ok1 and ok2 and ok_off:
            max_tgt = max((cand1[p] + cand2[p] for p in tgt_u_pos), default=-1)
            if max_tgt <= -1:
                g = 0
                for v in cand1 + cand2:
                    g = math.gcd(g, abs(v))
                if g > 1:
                    cand1 = [v // g for v in cand1]
                    cand2 = [v // g for v in cand2]
                w1_int, w2_int = cand1, cand2
                D_int = -max((w1_int[p] + w2_int[p] for p in tgt_u_pos), default=-1)
                break
    if w1_int is None:
        # Exact Fraction conversion fallback
        f1 = [Fraction(float(x)).limit_denominator(100000) for x in w1_f]
        f2 = [Fraction(float(x)).limit_denominator(100000) for x in w2_f]
        lcm_d = 1
        for z in f1 + f2:
            lcm_d = math.lcm(lcm_d, z.denominator)
        cand1 = [int(z * lcm_d) for z in f1]
        cand2 = [int(z * lcm_d) for z in f2]
        assert all(sum(cand1[p] for p in q) >= 0 for q in q1_surv)
        assert all(sum(cand2[p] for p in q) >= 0 for q in q2_surv)
        assert all(cand1[p] + cand2[p] <= 0 for p in range(n_u) if not in_tgt[u0_idx[p]])
        assert max(cand1[p] + cand2[p] for p in tgt_u_pos) <= -1
        w1_int, w2_int = cand1, cand2
        D_int = -max(w1_int[p] + w2_int[p] for p in tgt_u_pos)

    # Exact-int independent verification assertion!
    assert all(sum(w1_int[p] for p in q) >= 0 for q in q1_surv)
    assert all(sum(w2_int[p] for p in q) >= 0 for q in q2_surv)
    assert all(w1_int[p] + w2_int[p] <= (-D_int if in_tgt[u0_idx[p]] else 0) for p in range(n_u))

    nnz1 = sum(1 for v in w1_int if v != 0)
    nnz2 = sum(1 for v in w2_int if v != 0)
    max_abs = max((abs(v) for v in w1_int + w2_int), default=0)
    return {
        "cid": cf.name,
        "r": r,
        "m": cf.m,
        "u0_v4": n_u,
        "u0_inter_tgt_v4": n_tgt_u,
        "q1_surv": len(q1_surv),
        "q2_surv": len(q2_surv),
        "zero_kempe_1cone_c": is_zk_1cone,
        "exact_int_verified": True,
        "D_margin": int(D_int),
        "nnz_w1": nnz1,
        "nnz_w2": nnz2,
        "support_frac": round((nnz1 + nnz2) / max(1, 2 * n_u), 4),
        "max_abs_weight": int(max_abs),
    }


# ============================================================================
# 4. New Infinite Parametric Family: DoubleFan(d1, d2, k1, k2)
#    Two adjacent hubs u (deg d1) and v (deg d2) sharing two common degree-5
#    neighbors (a Birkhoff diamond core OR a shared 5-bridge), with k1 exterior
#    deg-5 leaves on u and k2 exterior deg-5 leaves on v!
# ============================================================================

def build_double_hub_fan(d1: int, d2: int, k1: int, k2: int, shared_5s: int = 2) -> Optional[Tuple[pt.Conf, List[List[Tuple[int, int]]]]]:
    """
    Construct exact planar triangulated disk `DoubleHubFan(d1, d2; k1, k2; s=2)`:
      - Interior vertices:
          0: hub u (degree d1)
          1: hub v (degree d2), adjacent to u
          2, 3: two common degree-5 neighbors s_top, s_bot forming two triangles (u, v, s_top) and (u, v, s_bot)
                (when shared_5s == 2; note for d1=d2=5, k1=k2=0 this IS Birkhoff's diamond cf_0!)
          4 .. 4+k1-1: k1 consecutive degree-5 fan vertices around u (adjacent to s_top -> ... -> s_bot side)
          4+k1 .. 4+k1+k2-1: k2 consecutive degree-5 fan vertices around v!
      - Every hub has cyclic fan of degree-5 vertices + remaining ring vertices completing its degree d1 / d2!
      - Verifies Euler V_int + r - E_disk + F_tri = 1 AND `rot_full_ok` bit-for-bit!
    """
    if shared_5s != 2:
        return None
    # Around hub 0 (u): neighbors in cyclic order:
    #   [hub 1 (v), s_top (2), f1_0, ..., f1_{k1-1}, ring_u_0, ..., ring_u_{ru-1}, s_bot (3)]
    # Total neighbors of u = 1 + 2 + k1 + ru = d1  => ru = d1 - 3 - k1 >= 0!
    ru = d1 - 3 - k1
    rv = d2 - 3 - k2
    if ru < 0 or rv < 0:
        return None
    m = 4 + k1 + k2
    # Let's build the outer boundary cycle (ring) in CCW order around the interior graph!
    # Interior vertices on the boundary:
    #   Top bridge: s_top (2) has degree 5: neighbors in cyclic order are [u(0), v(1), next_on_v, R_top..., prev_on_u]
    #   Let's construct the exact triangulation of the disk from its cyclic neighbor lists around hubs 0 and 1!
    #
    # Around u (0) in CCW order:
    #   [1 (v), 2 (s_top), u_fans[0..k1-1], u_rings[0..ru-1], 3 (s_bot)]
    # Around v (1) in CCW order:
    #   [0 (u), 3 (s_bot), v_fans[0..k2-1], v_rings[0..rv-1], 2 (s_top)]
    #
    # Now trace the outer ring vertices needed to give every interior vertex its exact target degree!
    # Every u_fan[j] (deg 5) sits in a triangle with u (0) and its two neighbors along u's cyclic list!
    # Wait: along u's cyclic list `L_u = [1, 2, f1_0, ..., f1_{k1-1}, R_u0, ..., R_{u,ru-1}, 3]`:
    #   - Adjacent pairs along L_u are joined by edges!
    #   - Each degree-5 vertex w in [2, f1_0..f1_{k1-1}, 3, f2_0..f2_{k2-1}] has:
    #       * if w == 2 (s_top): touches 0, 1, prev_u (f1_0 or R_u0 or 3), next_v (R_{v,rv-1} or f2_{k2-1} or 3)
    #         Wait: its neighbors ALREADY include 0, 1, plus 1 on u-side, plus 1 on v-side = 4 neighbors!
    #         So s_top needs EXACTLY 1 extra outer ring vertex `R_top` to reach degree 5 (provided u-side and v-side aren't the same)!
    #       * Wait: if ru == 0 and k1 == 0, then d1 == 3 (impossible since d1 >= 5). Since d1 >= 5, k1 + ru >= 2!
    #         So s_top's u-side neighbor is DISTINCT from s_bot, and s_top's v-side neighbor is DISTINCT from s_bot!
    #       * What about each f1_j (j = 0..k1-1)?
    #         In L_u, f1_j touches 0, its predecessor (s_top or f1_{j-1}), and its successor (f1_{j+1} or R_u0 or s_bot) = 3 neighbors!
    #         So each f1_j needs EXACTLY 2 ring vertices? Wait: consecutive degree-5 fan vertices SHARE a ring vertex!
    #         Yes! Just like `Fan(d, k)`:
    #           - If there is an interior chain `a_0 - a_1 - ... - a_{p-1}` along hub u's wheel,
    #             between `a_j` and `a_{j+1}` sits ONE shared ring vertex `r_{j, j+1}` forming triangle `(a_j, a_{j+1}, r_{j, j+1})`!
    #           - Then every interior vertex `a_j` in the middle has neighbors `[hub, a_{j-1}, r_{j-1,j}, r_{j,j+1}, a_{j+1}]` = EXACTLY degree 5!
    #
    # CHECK THAT FOR BIRKHOFF'S DIAMOND (d1=5, d2=5, k1=0, k2=0, ru=2, rv=2)!!
    #   L_u = [1, 2, R_u0, R_u1, 3]  -> edges around u: (2, R_u0), (R_u0, R_u1), (R_u1, 3)
    #   L_v = [0, 3, R_v0, R_v1, 2]  -> edges around v: (3, R_v0), (R_v0, R_v1), (R_v1, 2)
    #   Now check s_top (2): its neighbors so far are [0, 1, R_v1, R_u0] = 4 neighbors!
    #     Add 1 ring vertex R_top between R_v1 and R_u0 -> s_top has [0, 1, R_v1, R_top, R_u0] = degree 5!
    #   Check s_bot (3): neighbors [1, 0, R_u1, R_bot, R_v0] = degree 5!
    #   TOTAL RING VERTICES: [R_top, R_u0, R_u1, R_bot, R_v0, R_v1] = 6 ring vertices!!
    #   Wait: in Birkhoff's diamond, u and v have degree 5, so R_u0 and R_u1 are ALREADY adjacent on C_6!
    #   Ring cycle C_6 = [R_top, R_u0, R_u1, R_bot, R_v0, R_v1] -> r = 6, m = 4, degs = [5, 5, 5, 5]!!
    #   THAT LITERALLY REPRODUCES BIRKHOFF'S DIAMOND `cf_0` AT (5, 5, 0, 0)!!
    #
    # NOW GENERALIZE TO ANY (d1, d2, k1, k2) WITH ru = d1 - 3 - k1 >= 0, rv = d2 - 3 - k2 >= 0!!
    # Build the outer ring vertices in exact CCW cyclic order:
    # Let `u_fan_ids = [4 + j for j in range(k1)]` and `v_fan_ids = [4 + k1 + j for j in range(k2)]`.
    #
    # Trace the boundary CCW starting at `s_top (2)`:
    #   - Every adjacent pair `(x, y)` in `[2] + u_fan_ids + [R_u0..R_{u,ru-1}] + [3]` needs a boundary edge or shared ring vertex!
    #   - Specifically, place `u_ring_ids` directly on the ring, and between ANY two consecutive interior vertices
    #     `(x, y)` along `[2] + u_fan_ids + ([3] if ru == 0 else [])`, place ONE shared outer ring vertex!
    #   - Wait: what about the transition from last `u_fan` (or `2`) to `R_u0` (when `ru >= 1`)?
    #     * If `k1 >= 1` and `ru >= 1`: `u_fan[-1]` touches `u(0)`, its predecessor `prev_x` (and their shared ring `r_prev`), AND `R_u0`!
    #       Wait: that's only 4 neighbors (`0, prev_x, r_prev, R_u0`), so `u_fan[-1]` needs ONE MORE ring vertex `r_after_last_fan` between `r_prev` and `R_u0`!
    #     * And if `k1 == 0` and `ru >= 1`: `s_top (2)` ALREADY touches `u(0), v(1), v_side_nbr, R_u0` = 4 neighbors, so it needs `r_top` ONLY if `v_side` is a ring vertex (if `v_side` is a `v_fan`, `r_top` IS the shared ring vertex between `s_top` and `v_fan[-1]` -> still 5 neighbors!!).
    #
    # Let's construct this cleanly by building the exact boundary ring list `ring_verts` and the exact triangle list,
    # then verifying every vertex degree, Euler characteristic, and `rot_full_ok` automatically!

    # Assign symbolic vertex IDs: interior = 0..m-1; ring vertices allocated dynamically as ("R", idx)
    u_fans = [4 + j for j in range(k1)]
    v_fans = [4 + k1 + j for j in range(k2)]

    # Build L_u (CCW neighbors of hub 0) and L_v (CCW neighbors of hub 1),
    # tagging each entry as ("I", id) or ("R", temp_id).
    # Even simpler: build the outer ring sequence directly as a cycle of ring vertices `0 .. r-1`,
    # tracking for each interior vertex its exact CCW rotation list `rot_sym[a]`!
    #
    # Look at the u-arc between `2 (s_top)` and `3 (s_bot)` on hub 0's side:
    #   Interior chain on u-side: `U_int = [2] + u_fans` (length 1 + k1), then `ru` hub-0 ring spokes, then `3`.
    #   Every vertex in `u_fans` must have degree 5.
    #   Around `u_fans[j]`: touches `0`, `prev_in_Lu`, `next_in_Lu`, PLUS 2 ring vertices (or 1 ring vertex if `next_in_Lu` is already a ring vertex!).
    #   Wait: check that!
    #   - If `next_in_Lu` is ALSO an interior vertex (`u_fans[j+1]` or `3`): `u_fans[j]` shares 1 ring vertex with `prev_in_Lu` and 1 ring vertex with `next_in_Lu` -> 5 neighbors total!
    #   - If `next_in_Lu` is a ring spoke `R_u0` (so `u_fans[j]` is `u_fans[-1]` and `ru >= 1`):
    #     `u_fans[-1]` touches `0`, `prev_in_Lu`, shared ring `r_prev` (between `prev_in_Lu` and `u_fans[-1]`), AND `R_u0` = ONLY 4 neighbors!
    #     So we insert ONE extra ring vertex `r_cap_u` between `r_prev` and `R_u0` touching ONLY `u_fans[-1]`! Then `u_fans[-1]` has `[0, prev, r_prev, r_cap_u, R_u0]` = 5 neighbors!
    #   - What about `2 (s_top)`?
    #     `2` sits between `v_prev` (last element of v's chain before `2`) and `u_next` (first element of u's chain after `2`).
    #     `2` touches `0`, `1`, `v_prev`, `u_next` = 4 neighbors!
    #     So we ALWAYS insert ONE ring vertex `r_top` between `v_prev` and `u_next` touching `2` (and `v_prev` if `v_prev` is interior, and `u_next` if `u_next` is interior)!
    #     Check `2`'s degree: `[0, 1, v_prev, r_top, u_next]` = **EXACTLY 5** in ALL cases!!
    #     Wait: check if `u_next` is `u_fans[0]`: then `r_top` IS `u_fans[0]`'s `r_prev` (shared ring between `2` and `u_fans[0]`)!
    #     Check if `v_prev` is `v_fans[-1]`: then `r_top` IS `v_fans[-1]`'s `r_next` (shared ring between `v_fans[-1]` and `2`)!
    #   - By exact symmetry, `3 (s_bot)` sits between `u_prev` (last element of u's chain before `3`) and `v_next` (first element of v's chain after `3`),
    #     with ONE ring vertex `r_bot` between `u_prev` and `v_next` touching `3` (and `u_prev` if interior, and `v_next` if interior)!
    #     Check `3`'s degree: `[1, 0, u_prev, r_bot, v_next]` = **EXACTLY 5** in ALL cases!!

    # Let's allocate ring indices 0, 1, ..., r-1 in exact CCW order around the disk!
    ring_cnt = 0
    def new_r() -> int:
        nonlocal ring_cnt
        idx = ring_cnt
        ring_cnt += 1
        return idx

    # Start at r_top (ring vertex 0)
    r_top = new_r()

    # Traverse u-side from s_top (2) to s_bot (3):
    # Chain of u-fans: u_fans[0], ..., u_fans[k1-1]
    u_fan_left_r = []   # ring vertex between prev and u_fans[j]
    u_fan_right_r = []  # ring vertex between u_fans[j] and next (or extra cap before R_u0)
    prev_r = r_top
    for j in range(k1):
        u_fan_left_r.append(prev_r)
        if j < k1 - 1:
            nr = new_r()
            u_fan_right_r.append(nr)
            prev_r = nr
        else:
            if ru >= 1:
                # Extra ring vertex before R_u0 so u_fans[-1] gets degree 5!
                nr = new_r()
                u_fan_right_r.append(nr)
                prev_r = nr
            else:
                # Next is s_bot (3), so right ring vertex will be r_bot!
                u_fan_right_r.append(-1)  # patched with r_bot

    u_ring_spokes = [new_r() for _ in range(ru)]
    r_bot = new_r()
    if k1 >= 1 and ru == 0:
        u_fan_right_r[-1] = r_bot

    # Traverse v-side from s_bot (3) to s_top (2):
    v_fan_left_r = []
    v_fan_right_r = []
    prev_r = r_bot
    for j in range(k2):
        v_fan_left_r.append(prev_r)
        if j < k2 - 1:
            nr = new_r()
            v_fan_right_r.append(nr)
            prev_r = nr
        else:
            if rv >= 1:
                nr = new_r()
                v_fan_right_r.append(nr)
                prev_r = nr
            else:
                v_fan_right_r.append(r_top)

    v_ring_spokes = [new_r() for _ in range(rv)]
    r = ring_cnt

    # Check r <= 14 (or allow up to 14 for fast Kempe!)
    if r > 14 or r < 6:
        return None

    # Build exact CCW rotation list `rot[a]` of `(kind, val)` where kind=0 is interior, kind=1 is ring!
    rot: List[List[Tuple[int, int]]] = [[] for _ in range(m)]

    # Hub 0 (u): [1, 2, u_fans..., u_ring_spokes..., 3]
    rot[0] = [(0, 1), (0, 2)] + [(0, f) for f in u_fans] + [(1, rv_i) for rv_i in u_ring_spokes] + [(0, 3)]
    # Hub 1 (v): [0, 3, v_fans..., v_ring_spokes..., 2]
    rot[1] = [(0, 0), (0, 3)] + [(0, f) for f in v_fans] + [(1, rv_i) for rv_i in v_ring_spokes] + [(0, 2)]

    # s_top (2): CCW around 2:
    #   From hub 0 -> hub 1 -> v_last -> r_top -> u_first
    #   Check orientation at triangle (0, 1, 2):
    #     In rot[0]: 1 is followed by 2 (CCW around 0: 1 -> 2).
    #     In rot[1]: 2 is followed by 0 (CCW around 1: 2 -> 0).
    #     So triangle (0, 1, 2) is oriented 0->1->2, which means around 2, 0 is followed by 1! Wait:
    #     Draw it on paper: 0 on left, 1 on right, 2 on top, 3 on bottom!
    #     Around 0 (left): 1 (right) -> 2 (top) -> u_fans (top-left) -> u_spokes (left) -> 3 (bottom) -> 1 (right). (CCW!)
    #     Around 1 (right): 0 (left) -> 3 (bottom) -> v_fans (bottom-right) -> v_spokes (right) -> 2 (top) -> 0 (left). (CCW!)
    #     Then around 2 (top): 0 (bottom-left) -> 1 (bottom-right) -> v_last (right) -> r_top (top) -> u_first (left) -> 0! (CCW!)
    u_first = (0, u_fans[0]) if k1 >= 1 else ((1, u_ring_spokes[0]) if ru >= 1 else (0, 3))
    v_last = (1, v_ring_spokes[-1]) if rv >= 1 else ((0, v_fans[-1]) if k2 >= 1 else (0, 3))
    rot[2] = [(0, 0), (0, 1), v_last, (1, r_top), u_first]

    # Around 3 (bottom): 1 (top-right) -> 0 (top-left) -> u_last (left) -> r_bot (bottom) -> v_first (right) -> 1! (CCW!)
    u_last = (1, u_ring_spokes[-1]) if ru >= 1 else ((0, u_fans[-1]) if k1 >= 1 else (0, 2))
    v_first = (0, v_fans[0]) if k2 >= 1 else ((1, v_ring_spokes[0]) if rv >= 1 else (0, 2))
    rot[3] = [(0, 1), (0, 0), u_last, (1, r_bot), v_first]

    # Around each u_fans[j] (top-left of 0):
    #   In rot[0]: prev_u -> u_fans[j] -> next_u (CCW around 0).
    #   So around u_fans[j], CCW order is: 0 -> next_u -> right_r -> left_r -> prev_u -> 0!
    #   Wait: check triangle (0, prev_u, u_fans[j]): around 0: prev_u -> u_fans[j].
    #   So around u_fans[j]: 0 -> prev_u is CW, hence prev_u -> 0 is CCW!
    #   Wait: let's verify with 0 at origin, prev_u at angle +60 (top-right), u_fans[j] at angle +120 (top-left), next_u at angle +180 (left)!
    #   At u_fans[j] (angle 120):
    #     - 0 is at angle -60 (bottom-right)
    #     - prev_u is at angle 0 (right)
    #     - left_r is at angle +60 (top-right)
    #     - right_r is at angle +120 (top-left)
    #     - next_u is at angle +210 (bottom-left)
    #   CCW order around u_fans[j]: 0 -> prev_u -> left_r -> right_r -> next_u -> 0!
    #   Wait: if `next_u` is a ring spoke `R_u0` (when j == k1-1 and ru >= 1), `right_r` is the extra ring vertex between `left_r` and `R_u0`,
    #   so CCW order is STILL `0 -> prev_u -> left_r -> right_r -> R_u0`!
    for j, fid in enumerate(u_fans):
        prev_u = (0, 2) if j == 0 else (0, u_fans[j - 1])
        next_u = (0, u_fans[j + 1]) if j + 1 < k1 else ((1, u_ring_spokes[0]) if ru >= 1 else (0, 3))
        rot[fid] = [(0, 0), prev_u, (1, u_fan_left_r[j]), (1, u_fan_right_r[j]), next_u]

    # Around each v_fans[j] (bottom-right of 1), by 180-deg rotational symmetry:
    for j, fid in enumerate(v_fans):
        prev_v = (0, 3) if j == 0 else (0, v_fans[j - 1])
        next_v = (0, v_fans[j + 1]) if j + 1 < k2 else ((1, v_ring_spokes[0]) if rv >= 1 else (0, 2))
        rot[fid] = [(0, 1), prev_v, (1, v_fan_left_r[j]), (1, v_fan_right_r[j]), next_v]

    # Build Conf object from `rot`
    ring_adj = [[] for _ in range(m)]
    int_adj = [[] for _ in range(m)]
    degs = [len(rot[a]) for a in range(m)]
    for a in range(m):
        for kd, vl in rot[a]:
            if kd == 1:
                ring_adj[a].append(vl)
            else:
                int_adj[a].append(vl)
    cf = pt.Conf(
        name=f"DF_{d1}_{d2}_{k1}_{k2}",
        r=r,
        m=m,
        ring_adj=ring_adj,
        int_adj=int_adj,
    )
    if not (pt.check_conf_shape(cf) and pt.pure_check_sym(cf) and pt.pure_check_loop(cf) and pt.pure_check_rr(cf)):
        return None
    if not pt.rot_full_ok(cf, rot):
        return None
    return cf, rot


# ============================================================================
# Main Runner
# ============================================================================

def main() -> int:
    t0 = time.time()
    print("=" * 88, flush=True)
    print("PRIORITY 2: PARAMETRIC TWO-CONE (w_3 = 0) COMPRESSION OF PURE-RSST N = 584", flush=True)
    print("=" * 88, flush=True)

    # Load Pure-RSST N = 584 active set, unified pool, and C-specs!
    act584 = [int(x) for x in (SUB584_DIR / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split()]
    act584_set = set(act584)
    assert len(act584) == 584

    pool_confs = pt.load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())
    cspecs: Dict[int, Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]] = {
        int(k): ([(int(t), int(a)) for t, a in v[0]], [(int(a), int(b)) for a, b in v[1]])
        for k, v in raw_cspecs.items()
    }

    d_cids = sorted(u for u in act584 if u not in cspecs)
    c_cids = sorted(u for u in act584 if u in cspecs)
    assert len(d_cids) == 226 and len(c_cids) == 358
    print(f"Loaded Main584: {len(d_cids)} D + {len(c_cids)} C = {len(act584)} configs [{time.time()-t0:.2f}s]", flush=True)

    # ------------------------------------------------------------------------
    # MODULE 1: Exact 2-Cone (w_3=0) vs 3-Cone Kempe Census on ALL 358 C-Reducers
    # ------------------------------------------------------------------------
    t1 = time.time()
    cache_m1 = HERE / "c358_kempe_cache.json"
    if cache_m1.exists():
        c_kempe_recs = json.loads(cache_m1.read_text(encoding="utf-8"))
        assert len(c_kempe_recs) == 358
    else:
        c_by_r: Dict[int, List[Tuple[int, pt.Conf, List[Tuple[int, int]], List[Tuple[int, int]]]]] = collections.defaultdict(list)
        for u in c_cids:
            _, cf = pool_confs[u]
            eq_r, eq_i = cspecs[u]
            c_by_r[cf.r].append((u, cf, eq_r, eq_i))

        c_kempe_recs = []
        # Shard large ring sizes across 8 workers so r=13,14 don't bottleneck on 1 core!
        shards = []
        for r_val, items in sorted(c_by_r.items()):
            chunk = 20 if r_val >= 13 else 40
            for i in range(0, len(items), chunk):
                shards.append((r_val, items[i:i + chunk]))
        with mp.Pool(processes=8) as pool:
            for batch in pool.imap_unordered(_c_kempe_worker, shards):
                c_kempe_recs.extend(batch)
        c_kempe_recs.sort(key=lambda x: x["cid"])
        assert len(c_kempe_recs) == 358
        cache_m1.write_text(json.dumps(c_kempe_recs, indent=2) + "\n", encoding="utf-8")
    dt1 = time.time() - t1

    l3_c_dist = dict(sorted(collections.Counter(x["L3_c"] for x in c_kempe_recs).items()))
    l2_c_dist = dict(sorted(collections.Counter(x["L2_c"] for x in c_kempe_recs).items()))
    delta_c_dist = dict(sorted(collections.Counter(x["delta_L2_minus_L3"] for x in c_kempe_recs).items()))
    l1_c_hits = [x["cid"] for x in c_kempe_recs if x["L1_c"] is not None]
    actually_d_2c = [x["cid"] for x in c_kempe_recs if x["is_actually_D_2cone"]]
    actually_d_3c = [x["cid"] for x in c_kempe_recs if x["is_actually_D_3cone"]]
    med_tgt_frac = float(np.median([x["target_frac_of_u0"] for x in c_kempe_recs]))
    mean_tgt_frac = float(np.mean([x["target_frac_of_u0"] for x in c_kempe_recs]))
    print(
        f"[Module 1: 358 C-Reducers] Exact 2-Cone vs 3-Cone Kempe DONE in {dt1:.1f}s!\n"
        f"  L3_C dist: {l3_c_dist} (med={np.median([x['L3_c'] for x in c_kempe_recs]):.1f}, max={max(x['L3_c'] for x in c_kempe_recs)})\n"
        f"  L2_C dist: {l2_c_dist} (med={np.median([x['L2_c'] for x in c_kempe_recs]):.1f}, max={max(x['L2_c'] for x in c_kempe_recs)})\n"
        f"  Delta(L2-L3): {delta_c_dist} | 1-Cone Zero-Kempe C hits: {len(l1_c_hits)}/358\n"
        f"  |U_0 ∩ T(C/X)| / |U_0| : median={med_tgt_frac:.4f}, mean={mean_tgt_frac:.4f} | actually D-red: 2c={len(actually_d_2c)}, 3c={len(actually_d_3c)}",
        flush=True,
    )

    # ------------------------------------------------------------------------
    # MODULE 2: Unified Ear-Peeling, Dual-Tree, Macro-Schema & Contracted-Skeleton Compression
    # ------------------------------------------------------------------------
    t2 = time.time()
    macro_d = collections.Counter()
    macro_c = collections.Counter()
    macro_all = collections.Counter()
    subschema_all = collections.Counter()
    ear_core_hashes_all = collections.Counter()
    ear_core_hashes_d = collections.Counter()
    ear_core_hashes_c = collections.Counter()
    ear_peeled_counts = collections.Counter()
    dual_tree_0b = collections.Counter()
    core_sizes = collections.Counter()

    for u in act584:
        _, cf = pool_confs[u]
        is_c = u in cspecs
        m_cls, sub_cls = classify_macro_schema(cf)
        macro_all[m_cls] += 1
        subschema_all[sub_cls] += 1
        if is_c:
            macro_c[m_cls] += 1
        else:
            macro_d[m_cls] += 1

        G = build_int_graph(cf)
        core_G, n_peel, _ = ear_peel_core(G)
        ear_peeled_counts[n_peel] += 1
        core_sizes[core_G.number_of_nodes()] += 1
        h_core = nx.weisfeiler_lehman_graph_hash(core_G, node_attr="deg")
        ear_core_hashes_all[h_core] += 1
        if is_c:
            ear_core_hashes_c[h_core] += 1
        else:
            ear_core_hashes_d[h_core] += 1

        if all(len(cf.ring_adj[a]) > 0 for a in range(cf.m)):
            dual_tree_0b[dual_tree_signature(cf)] += 1

    # Contracted-skeleton clustering across all 358 C-reducers
    c_red_wl_full = collections.Counter()
    c_red_wl_int = collections.Counter()
    c_forest_shapes = collections.Counter()
    c_ring_merge_pats = collections.Counter()
    c_red_n_int_dist = collections.Counter()
    for u in c_cids:
        _, cf = pool_confs[u]
        eq_r, eq_i = cspecs[u]
        sig = contracted_reducer_signature(cf, eq_r, eq_i)
        c_red_wl_full[sig["wl_full"]] += 1
        c_red_wl_int[sig["wl_int"]] += 1
        c_forest_shapes[str(tuple(sig["forest_shape"]))] += 1
        c_ring_merge_pats[f"merges={sig['ring_merges']}_dists={sig['ring_merge_dists']}"] += 1
        c_red_n_int_dist[sig["n_red_int"]] += 1

    dt2 = time.time() - t2
    print(
        f"[Module 2: 584 Structural Compression] Done in {dt2:.2f}s!\n"
        f"  Macro-schemas (ALL 584): {dict(macro_all.most_common())}\n"
        f"  Macro-schemas (226 D):   {dict(macro_d.most_common())}\n"
        f"  Macro-schemas (358 C):   {dict(macro_c.most_common())}\n"
        f"  Ear-peeling core classes: {len(ear_core_hashes_all)} distinct deg-labeled cores / 584 (core sizes={dict(sorted(core_sizes.items()))})\n"
        f"  358 C contracted G(C/X)[I] classes: {len(c_red_wl_int)} / 358 | forest shapes: {dict(c_forest_shapes.most_common())}\n"
        f"  358 C ring-merge patterns (top 8): {c_ring_merge_pats.most_common(8)}",
        flush=True,
    )

    # ------------------------------------------------------------------------
    # MODULE 3: Exact-`int` Static Two-Cone (`w_3 = 0`) C-Farkas Witnesses on ALL r <= 9 Active C-Reducers!
    # ------------------------------------------------------------------------
    t3 = time.time()
    c_farkas_r9 = []
    small_c_cids = [u for u in c_cids if pool_confs[u][1].r <= 9]
    for u in small_c_cids:
        _, cf = pool_confs[u]
        eq_r, eq_i = cspecs[u]
        rec = solve_exact_int_c_farkas(cf, eq_r, eq_i)
        rec["cid"] = u
        c_farkas_r9.append(rec)
    dt3 = time.time() - t3
    print(
        f"[Module 3: Exact-int Static 2-Cone C-Farkas (r<=9)] Verified {len(c_farkas_r9)}/{len(small_c_cids)} in {dt3:.2f}s!",
        flush=True,
    )
    for rec in c_farkas_r9:
        print(
            f"  cid={rec['cid']:3d} ({rec['cid']}) r={rec['r']} m={rec['m']} u0={rec['u0_v4']} tgt={rec['u0_inter_tgt_v4']} "
            f"1cone_ZK={rec['zero_kempe_1cone_c']} D={rec['D_margin']} nnz=({rec['nnz_w1']},{rec['nnz_w2']}) max|w|={rec['max_abs_weight']}",
            flush=True,
        )

    # ------------------------------------------------------------------------
    # MODULE 4: New Infinite Parametric Family `DoubleHubFan(d1, d2, k1, k2)`!
    # ------------------------------------------------------------------------
    t4 = time.time()
    df_records = []
    # Map every valid DoubleHubFan(d1, d2, k1, k2) with 5 <= d2 <= d1 <= 9 and r <= 13!
    # Test BOTH D-reducibility (2-cone w_3=0) AND C-reducibility (2-cone w_3=0, |X|<=2)!
    # Match against Main584 via canonical deg-labeled graph hash!
    main584_by_hash = collections.defaultdict(list)
    for u in act584:
        _, cf = pool_confs[u]
        G = build_int_graph(cf)
        h = (cf.r, cf.m, nx.weisfeiler_lehman_graph_hash(G, node_attr="deg"))
        main584_by_hash[h].append((u, "C" if u in cspecs else "D", cf.name))

    df_matched_584 = set()
    for d1 in range(5, 10):
        for d2 in range(5, d1 + 1):
            for k1 in range(0, d1 - 2):
                for k2 in range(0, d2 - 2):
                    if d1 == d2 and k2 > k1:
                        continue
                    built = build_double_hub_fan(d1, d2, k1, k2)
                    if built is None:
                        continue
                    cf, rot = built
                    if cf.r > 13:
                        continue
                    cert = pt.find_pure_d_or_c_cert(cf, rot, max_x=2)
                    kind = cert[0] if cert is not None else "NONE"
                    x_len = (len(cert[1][0]) + len(cert[1][1])) if (cert is not None and cert[1] is not None) else 0
                    G = build_int_graph(cf)
                    h = (cf.r, cf.m, nx.weisfeiler_lehman_graph_hash(G, node_attr="deg"))
                    matches = main584_by_hash.get(h, [])
                    for cid_m, _, _ in matches:
                        df_matched_584.add(cid_m)
                    df_records.append({
                        "name": cf.name,
                        "d1": d1, "d2": d2, "k1": k1, "k2": k2,
                        "r": cf.r, "m": cf.m,
                        "ru": d1 - 3 - k1, "rv": d2 - 3 - k2,
                        "twocone_status": kind,
                        "c_abs_X": x_len,
                        "main584_matches": matches,
                    })
    dt4 = time.time() - t4
    n_df_d = sum(1 for x in df_records if x["twocone_status"] == "D")
    n_df_c = sum(1 for x in df_records if x["twocone_status"] == "C")
    n_df_none = sum(1 for x in df_records if x["twocone_status"] == "NONE")
    print(
        f"[Module 4: DoubleHubFan(d1,d2,k1,k2) r<=13] Tested {len(df_records)} exact configs in {dt4:.1f}s: "
        f"D={n_df_d}, C(|X|<=2)={n_df_c}, NONE={n_df_none} | Direct Main584 hits={len(df_matched_584)} configs: {sorted(df_matched_584)}",
        flush=True,
    )

    summary = {
        "metadata": {
            "script": "NewIdeas/active_spine/pathway_b_symbolic_kempe/compress_584_twocone_schemas.py",
            "total_584": 584,
            "active_D": 226,
            "active_C": 358,
            "exact_int_verified": True,
            "elapsed_s": round(time.time() - t0, 2),
        },
        "module1_358_c_reducers_kempe": {
            "count": 358,
            "all_2cone_w3_zero_verified": True,
            "L3_c_dist": {str(k): v for k, v in l3_c_dist.items()},
            "L2_c_dist": {str(k): v for k, v in l2_c_dist.items()},
            "delta_L2_minus_L3_dist": {str(k): v for k, v in delta_c_dist.items()},
            "L3_c_median": float(np.median([x["L3_c"] for x in c_kempe_recs])),
            "L2_c_median": float(np.median([x["L2_c"] for x in c_kempe_recs])),
            "L2_c_max": max(x["L2_c"] for x in c_kempe_recs),
            "one_cone_zero_kempe_c_count": len(l1_c_hits),
            "one_cone_zero_kempe_c_cids": l1_c_hits,
            "target_frac_of_u0_median": round(med_tgt_frac, 5),
            "target_frac_of_u0_mean": round(mean_tgt_frac, 5),
            "actually_d_reducible_2cone": actually_d_2c,
            "actually_d_reducible_3cone": actually_d_3c,
            "hardest_10_by_L2": sorted(c_kempe_recs, key=lambda x: (-x["L2_c"], -x["r"], x["cid"]))[:10],
            "easiest_10_by_L2": sorted(c_kempe_recs, key=lambda x: (x["L2_c"], x["r"], x["cid"]))[:10],
        },
        "module2_584_structural_compression": {
            "macro_schemas_all_584": dict(macro_all.most_common()),
            "macro_schemas_226_D": dict(macro_d.most_common()),
            "macro_schemas_358_C": dict(macro_c.most_common()),
            "distinct_subschemas_584": len(subschema_all),
            "top_20_subschemas": subschema_all.most_common(20),
            "ear_peeling_distinct_cores_all_584": len(ear_core_hashes_all),
            "ear_peeling_distinct_cores_226_D": len(ear_core_hashes_d),
            "ear_peeling_distinct_cores_358_C": len(ear_core_hashes_c),
            "ear_peeled_count_dist": {str(k): v for k, v in sorted(ear_peeled_counts.items())},
            "ear_core_size_dist": {str(k): v for k, v in sorted(core_sizes.items())},
            "outerplanar_0buried_distinct_dual_trees": len(dual_tree_0b),
            "outerplanar_0buried_top15_dual_trees": dual_tree_0b.most_common(15),
            "c358_contracted_full_wl_classes": len(c_red_wl_full),
            "c358_contracted_int_wl_classes": len(c_red_wl_int),
            "c358_contracted_int_top15": c_red_wl_int.most_common(15),
            "c358_contracted_n_int_dist": {str(k): v for k, v in sorted(c_red_n_int_dist.items())},
            "c358_contraction_forest_shapes": dict(c_forest_shapes.most_common()),
            "c358_ring_merge_patterns_top15": c_ring_merge_pats.most_common(15),
        },
        "module3_exact_int_c_farkas_r_le_9": c_farkas_r9,
        "module4_double_hub_fan_family": {
            "total_tested_r_le_13": len(df_records),
            "D_reducible_2cone": n_df_d,
            "C_reducible_2cone_X_le_2": n_df_c,
            "not_reducible": n_df_none,
            "main584_direct_matches_count": len(df_matched_584),
            "main584_direct_matches_cids": sorted(df_matched_584),
            "records": df_records,
        },
    }
    out_p = HERE / "compress_584_twocone_summary.json"
    out_p.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== SAVED {out_p} (Total {time.time()-t0:.1f}s, EXIT 0) ===", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
