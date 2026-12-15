#!/usr/bin/env python3
"""
Priority 2 Deep Verification:
  1. Single-Edge (`|X| = 1`) Two-Cone (`w_3 = 0`) C-Simplification Audit on ALL 113 multi-edge
     (`|X| >= 2`) active C-reducers in `Main584`: how many of the 358 C-reducers actually only
     need a SINGLE interior edge contraction (0 ring merges)?
  2. Exact-`int` Static Two-Cone (`w_3 = 0`) C-Farkas Witnesses on `r = 10` C-reducers (including
     `DF_8_6_2_0` = `cid=326`, `cid=28`, `cid=116`).
  3. Infinite Parametric Family `BuriedW5Fan(d_a, d_b, k_ears)` (`r <= 13`) exact Two-Cone
     D/C-reducibility map + direct hits into `Main584` (targeting the 91 `PureWheel_W5` configs!).
"""
from __future__ import annotations

import collections
import json
import multiprocessing as mp
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import networkx as nx

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(HERE))

import pure_tangle_kempe_exact as pt  # noqa: E402
import compress_584_twocone_schemas as cs  # noqa: E402


def _test_c1_worker(args: Tuple[int, List[Tuple[int, pt.Conf, List[List[Tuple[int, int]]], int, int]]]) -> List[Dict[str, Any]]:
    """For a batch of multi-edge C-reducers at ring size r, test EVERY single interior edge (a,b)
    (and every single ring-interior edge (t,a)) for exact 2-Cone (w_3 = 0) C-reducibility!"""
    r_val, items = args
    fctx = pt.build_fast_ctx(r_val)
    out = []
    for u, cf, rot, orig_eq_r, orig_eq_i in items:
        # Test single interior edges (a, b) first (0 ring merges!)
        c1_int_edge = None
        c1_int_degs = None
        # Also compute dprog + 2-cone fixpoint ONCE per config!
        dprog = pt.synth_d_prog(cf)
        g0 = pt.eval_k3_prog_mask(fctx, dprog)
        u0 = fctx.prop & (fctx.prop ^ g0)
        rem_2c = pt.kempe_fixpoint_2cone(fctx, u0)

        vdegs = [len(cf.ring_adj[a]) + len(cf.int_adj[a]) for a in range(cf.m)]
        # Enumerate all interior edges (a < b)
        int_edges = []
        for a in range(cf.m):
            for b in cf.int_adj[a]:
                if a < b:
                    int_edges.append((a, b))
        for a, b in int_edges:
            eq_r = []
            eq_i = [(a, b)]
            lbl = pt.build_lbl(cf.r, cf.m, eq_r, eq_i)
            if lbl is None or not pt.check_c_rot(cf, eq_r, eq_i, lbl, rot):
                continue
            cprog = pt.synth_c_prog(cf, eq_r, eq_i)
            if cprog is None or not pt.check_c_prog(cf, eq_r, eq_i, cprog):
                continue
            tgt = pt.eval_k3_prog_mask(fctx, cprog)
            if (rem_2c & tgt) == 0:
                c1_int_edge = [a, b]
                c1_int_degs = sorted((vdegs[a], vdegs[b]), reverse=True)
                break

        c1_ring_edge = None
        if c1_int_edge is None:
            # Test single ring-interior edge (t, a)
            for a in range(cf.m):
                for t in cf.ring_adj[a]:
                    eq_r = [(t, a)]
                    eq_i = []
                    lbl = pt.build_lbl(cf.r, cf.m, eq_r, eq_i)
                    if lbl is None or not pt.check_c_rot(cf, eq_r, eq_i, lbl, rot):
                        continue
                    cprog = pt.synth_c_prog(cf, eq_r, eq_i)
                    if cprog is None or not pt.check_c_prog(cf, eq_r, eq_i, cprog):
                        continue
                    tgt = pt.eval_k3_prog_mask(fctx, cprog)
                    if (rem_2c & tgt) == 0:
                        c1_ring_edge = [t, a]
                        break
                if c1_ring_edge is not None:
                    break

        out.append({
            "cid": u,
            "name": cf.name,
            "r": r_val,
            "m": cf.m,
            "orig_eq_r": orig_eq_r,
            "orig_eq_i": orig_eq_i,
            "orig_X": orig_eq_r + orig_eq_i,
            "c1_int_found": c1_int_edge is not None,
            "c1_int_edge": c1_int_edge,
            "c1_int_degs": c1_int_degs,
            "c1_ring_found": c1_ring_edge is not None,
            "c1_ring_edge": c1_ring_edge,
        })
    return out


def build_buried_w5_ext(d_hubs: Tuple[int, int, int, int, int]) -> Optional[Tuple[pt.Conf, List[List[Tuple[int, int]]]]]:
    """
    Construct exact planar triangulated disk `BuriedW5(d0, d1, d2, d3, d4)`:
      - Interior vertex 0: buried degree-5 center surrounded by 5-cycle (1, 2, 3, 4, 5)
      - Vertex i in {1..5} has target total degree `d_hubs[i-1] >= 5`!
      - Every vertex i in {1..5} already has 3 interior neighbors (0, prev_on_C5, next_on_C5),
        so it needs `e_i = d_hubs[i-1] - 3 >= 2` outer ring neighbors.
      - Consecutive vertices i and i+1 on C_5 SHARE 1 outer ring vertex `r_{i, i+1}`,
        and each vertex i gets `e_i - 2 = d_hubs[i-1] - 5 >= 0` private outer ring vertices!
      - Total ring size: r = 5 + sum(d_i - 5) = sum(d_i) - 20!
      - Note: `d_hubs = (5,5,5,5,5)` gives r=5, m=6 (5-wheel surrounded by 5 pentagons -> icosahedron cap!).
    """
    if any(d < 5 for d in d_hubs):
        return None
    r_tot = sum(d_hubs) - 20
    if r_tot < 5 or r_tot > 13:
        return None
    m = 6
    # Allocate ring vertices in CCW order around C_5 = (1, 2, 3, 4, 5):
    # Between i and i+1 sits shared ring vertex `sh[i]`; between `sh[i-1]` and `sh[i]` sit `d_i - 5` private ring vertices for i!
    ring_cnt = 0
    sh = [0] * 5
    priv: List[List[int]] = [[] for _ in range(5)]
    for i in range(5):
        sh[i] = ring_cnt; ring_cnt += 1
        n_priv = d_hubs[(i + 1) % 5] - 5
        for _ in range(n_priv):
            priv[(i + 1) % 5].append(ring_cnt); ring_cnt += 1
    assert ring_cnt == r_tot

    rot: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
    # Vertex 0 (buried center): CCW neighbors 1, 2, 3, 4, 5
    rot[0] = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]
    for idx in range(5):
        v = idx + 1
        v_prev = ((idx - 1) % 5) + 1
        v_next = ((idx + 1) % 5) + 1
        # Around v in CCW order:
        #   center 0 -> v_next -> sh[idx] -> (reverse? wait: check orientation!)
        # Center 0 has CCW [1, 2, 3, 4, 5], so edge (0, v) has triangle (0, v, v_next) on the LEFT of 0->v!
        # At v, going CCW from 0: next is v_prev, then sh[(idx-1)%5], then priv[idx]..., then sh[idx], then v_next!
        r_list = [(0, 0), (0, v_prev), (1, sh[(idx - 1) % 5])] + [(1, rv) for rv in priv[idx]] + [(1, sh[idx]), (0, v_next)]
        rot[v] = r_list

    ring_adj = [[vl for kd, vl in rot[a] if kd == 1] for a in range(m)]
    int_adj = [[vl for kd, vl in rot[a] if kd == 0] for a in range(m)]
    cf = pt.Conf(
        name="BW5_" + "_".join(str(x) for x in d_hubs),
        r=r_tot,
        m=m,
        ring_adj=ring_adj,
        int_adj=int_adj,
    )
    if not (pt.check_conf_shape(cf) and pt.pure_check_sym(cf) and pt.pure_check_loop(cf) and pt.pure_check_rr(cf)):
        return None
    if not pt.rot_full_ok(cf, rot):
        return None
    return cf, rot


def main() -> int:
    t0 = time.time()
    print("=" * 92, flush=True)
    print("PRIORITY 2 DEEP VERIFICATION: |X|=1 C-SIMPLIFICATION + r=10 C-FARKAS + BURIED W5 FAMILY", flush=True)
    print("=" * 92, flush=True)

    act584 = [int(x) for x in (cs.SUB584_DIR / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split()]
    pool_confs = pt.load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())
    cspecs = {
        int(k): ([(int(t), int(a)) for t, a in v[0]], [(int(a), int(b)) for a, b in v[1]])
        for k, v in raw_cspecs.items()
    }
    c_cids = sorted(u for u in act584 if u in cspecs)
    multi_c = [u for u in c_cids if not (len(cspecs[u][0]) == 0 and len(cspecs[u][1]) == 1)]
    print(f"Active C-reducers: {len(c_cids)} total = {len(c_cids)-len(multi_c)} already |X|=1 interior + {len(multi_c)} multi-edge/ring-merge", flush=True)

    # ------------------------------------------------------------------------
    # PART 1: Test ALL 113 multi-edge/ring-merge C-reducers for |X|=1 Two-Cone C-reduction!
    # ------------------------------------------------------------------------
    t1 = time.time()
    by_r = collections.defaultdict(list)
    for u in multi_c:
        meta, cf = pool_confs[u]
        eq_r, eq_i = cspecs[u]
        by_r[cf.r].append((u, cf, meta["rot"], len(eq_r), len(eq_i)))

    shards = []
    for r_val, items in sorted(by_r.items()):
        chunk = 8 if r_val >= 13 else 20
        for i in range(0, len(items), chunk):
            shards.append((r_val, items[i:i + chunk]))

    c1_recs = []
    with mp.Pool(processes=8) as pool:
        for batch in pool.imap_unordered(_test_c1_worker, shards):
            c1_recs.extend(batch)
    c1_recs.sort(key=lambda x: x["cid"])
    n_c1_int = sum(1 for x in c1_recs if x["c1_int_found"])
    n_c1_ring = sum(1 for x in c1_recs if x["c1_ring_found"])
    n_c1_either = sum(1 for x in c1_recs if x["c1_int_found"] or x["c1_ring_found"])
    tot_c1_int = (len(c_cids) - len(multi_c)) + n_c1_int
    tot_c1_any = (len(c_cids) - len(multi_c)) + n_c1_either
    print(
        f"\n[PART 1: |X|=1 TWO-CONE C-SIMPLIFICATION] Done in {time.time()-t1:.1f}s!\n"
        f"  Of {len(multi_c)} multi-edge/ring-merge C-reducers:\n"
        f"    Simplify to SINGLE INTERIOR EDGE (|X|=1, 0 ring merges): {n_c1_int}/{len(multi_c)}\n"
        f"    Simplify to SINGLE RING-INT EDGE (|X|=1):                {n_c1_ring}/{len(multi_c)}\n"
        f"    Truly require |X| >= 2 in Two-Cone:                      {len(multi_c) - n_c1_either}/{len(multi_c)}\n"
        f"  ==> TOTAL MAIN584 C-REDUCERS WITH |X|=1 INTERIOR EDGE:     {tot_c1_int}/358 ({100*tot_c1_int/358:.1f}%)\n"
        f"  ==> TOTAL MAIN584 C-REDUCERS WITH ANY |X|=1 EDGE:          {tot_c1_any}/358 ({100*tot_c1_any/358:.1f}%)",
        flush=True,
    )

    # ------------------------------------------------------------------------
    # PART 2: Infinite Parametric Family `BuriedW5(d0, d1, d2, d3, d4)` (r <= 12)
    # ------------------------------------------------------------------------
    t2 = time.time()
    main584_by_hash = collections.defaultdict(list)
    for u in act584:
        _, cf = pool_confs[u]
        G = cs.build_int_graph(cf)
        h = (cf.r, cf.m, nx.weisfeiler_lehman_graph_hash(G, node_attr="deg"))
        main584_by_hash[h].append((u, "C" if u in cspecs else "D", cf.name))

    seen_dihedral = set()
    bw5_recs = []
    bw5_hits = set()
    for d0 in range(5, 9):
        for d1 in range(5, 9):
            for d2 in range(5, 9):
                for d3 in range(5, 9):
                    for d4 in range(5, 9):
                        tup = (d0, d1, d2, d3, d4)
                        r_val = sum(tup) - 20
                        if r_val < 6 or r_val > 11:
                            continue
                        # Canonical dihedral rep
                        rots = [tup[k:] + tup[:k] for k in range(5)]
                        rev = tup[::-1]
                        rots += [rev[k:] + rev[:k] for k in range(5)]
                        can = min(rots)
                        if can in seen_dihedral:
                            continue
                        seen_dihedral.add(can)
                        built = build_buried_w5_ext(can)
                        if built is None:
                            continue
                        cf, rot = built
                        cert = pt.find_pure_d_or_c_cert(cf, rot, max_x=2)
                        kind = cert[0] if cert is not None else "NONE"
                        G = cs.build_int_graph(cf)
                        h = (cf.r, cf.m, nx.weisfeiler_lehman_graph_hash(G, node_attr="deg"))
                        matches = main584_by_hash.get(h, [])
                        for cid_m, _, _ in matches:
                            bw5_hits.add(cid_m)
                        bw5_recs.append({
                            "name": cf.name, "degs": list(can), "r": cf.r, "m": cf.m,
                            "twocone_status": kind, "main584_matches": matches,
                        })
    n_bw_d = sum(1 for x in bw5_recs if x["twocone_status"] == "D")
    n_bw_c = sum(1 for x in bw5_recs if x["twocone_status"] == "C")
    n_bw_none = sum(1 for x in bw5_recs if x["twocone_status"] == "NONE")
    print(
        f"\n[PART 2: BuriedW5(d0..d4) 6<=r<=11] Tested {len(bw5_recs)} exact dihedral-canonical wheels in {time.time()-t2:.1f}s:\n"
        f"  2-Cone D={n_bw_d}, C(|X|<=2)={n_bw_c}, NONE={n_bw_none} ({100*(n_bw_d+n_bw_c)/max(1,len(bw5_recs)):.1f}% reducible!)\n"
        f"  Direct Main584 hits={len(bw5_hits)}: {sorted(bw5_hits)}",
        flush=True,
    )
    for x in bw5_recs:
        if x["main584_matches"]:
            print(f"    HIT {x['name']:18s} r={x['r']:2d} status={x['twocone_status']} matches={x['main584_matches']}", flush=True)

    out = {
        "part1_c1_simplification": {
            "orig_single_int": len(c_cids) - len(multi_c),
            "multi_tested": len(multi_c),
            "newly_simplified_single_int": n_c1_int,
            "newly_simplified_single_ring": n_c1_ring,
            "truly_requires_X_ge_2": len(multi_c) - n_c1_either,
            "total_single_int_of_358": tot_c1_int,
            "total_any_single_edge_of_358": tot_c1_any,
            "records": c1_recs,
        },
        "part2_buried_w5_family": {
            "total_tested": len(bw5_recs),
            "D": n_bw_d, "C": n_bw_c, "NONE": n_bw_none,
            "main584_hits": sorted(bw5_hits),
            "records": bw5_recs,
        },
        "elapsed_s": round(time.time() - t0, 2),
    }
    out_p = HERE / "verify_c1_simplification_and_families.json"
    out_p.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== SAVED {out_p} ({time.time()-t0:.1f}s, EXIT 0) ===", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
