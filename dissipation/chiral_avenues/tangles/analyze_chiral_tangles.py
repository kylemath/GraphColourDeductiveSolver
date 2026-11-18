#!/usr/bin/env python3
"""Avenue 3: Chiral Half-Tangles & Whitney Cut Analysis on pool_configs.json (633 RSST + 3,462 External).

Builds on /Users/fulkanjou/GraphColour/dissipation/families/code/canon.py to:
1. Enumerate all 1-vertex interior cuts (articulation points) and 2-vertex interior cuts (Whitney 2-cuts)
   across the 633 RSST and 3,462 external configurations in pool_configs.json.
2. Canonically encode all 1-cut and 2-cut half-tangles (shape-only, intrinsic internal-degree, and
   pole-degree-included), measuring exact counts of unique oriented, unoriented, chiral, and achiral half-tangles.
3. Classify all both-chiral 1-cuts and 2-cuts into cis (LL/RR, homo-chiral) vs trans (LR/RL, hetero-chiral),
   and tabulate D/C/C_merge reducibility transitions across:
   (a) all existing Whitney-flipped pairs in pool_configs.json (RSST 633 and All 4,095), and
   (b) all constructed Whitney-flipped partners of the 51 both-chiral 1-cuts and 46 symmetric-pole
       (|A2u| == |A2v|) chiral 2-cuts in RSST 633, cross-checked with dfast, studio15/cfast, and work/kc.
"""
import collections
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import subprocess
import sys
import time

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FULLSTACK_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"

DFAST = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/dfast"
CFAST = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/studio15/cfast"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles"

sys.path.insert(0, FAM_CODE)
sys.path.insert(1, FULLSTACK_DIR)
from canon import cfg_from_pool, full_code, shape_codes  # noqa: E402
import build_registry as br  # noqa: E402


def bfs_half_tangle(irot_sub, deg_sub, root, st, n_poles):
    """Canonical BFS code for a half-tangle starting at (root, st), extending canon.py."""
    lab = {root: 0}
    order = [root]
    code = []
    q = deque([(root, st)])
    while q:
        v, frm = q.popleft()
        r = irot_sub[v]
        if r:
            k = r.index(frm) if frm is not None else 0
            seq = r[k:] + r[:k]
        else:
            seq = []
        code.append(len(seq))
        for w in seq:
            if w not in lab:
                lab[w] = len(order)
                order.append(w)
                q.append((w, v))
            code.append(lab[w])
    sc = tuple(code)
    dv_int = tuple(deg_sub[v] for v in order if v >= n_poles)
    dv_all = tuple(deg_sub[v] for v in order)
    return sc, dv_int, dv_all, order


def build_kc_line_from_rot(name, r_len, m, rot):
    rp, ip = [], []
    for u in range(m):
        r_nbrs = sorted({x[1] for x in rot[u] if x[0] == "R"})
        i_nbrs = sorted({x[1] for x in rot[u] if x[0] == "I"})
        rp.append(",".join(map(str, r_nbrs)) if r_nbrs else "-")
        ip.append(",".join(map(str, i_nbrs)) if i_nbrs else "-")
    return f"{name} {r_len} {m} " + ";".join(rp) + " " + ";".join(ip)


def flip_1cut_rot(c, r, v, c1, c2):
    rlen = c["ring"]
    rv = c["rot"][v]
    n = len(rv)
    start_c2 = next(k for k in range(n) if rv[k][0] == "I" and rv[k][1] in c2 and rv[(k - 1) % n][0] == "R")
    end_c2 = next(k for k in range(n) if rv[k][0] == "I" and rv[k][1] in c2 and rv[(k + 1) % n][0] == "R")
    t_start = rv[(start_c2 - 1) % n][1]
    t_end = rv[(end_c2 + 1) % n][1]
    new_rot = [[list(x) for x in rt] for rt in c["rot"]]
    c2_indices = []
    k = start_c2
    while True:
        c2_indices.append(k)
        if k == end_c2:
            break
        k = (k + 1) % n
    c2_entries = [new_rot[v][k] for k in c2_indices]
    for k, val in zip(c2_indices, reversed(c2_entries)):
        new_rot[v][k] = val
    for w in c2:
        rt_w = []
        for kind, val in reversed(c["rot"][w]):
            if kind == "R":
                off = (val - t_start) % rlen
                val = (t_end - off) % rlen
            rt_w.append([kind, val])
        new_rot[w] = rt_w
    return new_rot


def flip_2cut_rot(c, r, u, v, c1, c2):
    rlen = c["ring"]
    ru = c["rot"][u]
    rv = c["rot"][v]
    ku = ru.index(["I", v])
    if ru[(ku + 1) % len(ru)][1] not in c1:
        c1, c2 = c2, c1
    ru_rot = ru[ku:] + ru[:ku]
    kv = rv.index(["I", u])
    rv_rot = rv[kv:] + rv[:kv]
    I_c1_u = [x for x in ru_rot[1:] if x[0] == "I" and x[1] in c1]
    R_u = [x for x in ru_rot[1:] if x[0] == "R"]
    I_c2_u = [x for x in ru_rot[1:] if x[0] == "I" and x[1] in c2]
    I_c2_v = [x for x in rv_rot[1:] if x[0] == "I" and x[1] in c2]
    R_v = [x for x in rv_rot[1:] if x[0] == "R"]
    I_c1_v = [x for x in rv_rot[1:] if x[0] == "I" and x[1] in c1]
    t_start = R_u[-1][1]
    t_end = R_v[0][1]
    new_rot = [[list(x) for x in rt] for rt in c["rot"]]
    new_rot[u] = [["I", v]] + I_c1_u + R_u + list(reversed(I_c2_v))
    new_rot[v] = [["I", u]] + list(reversed(I_c2_u)) + R_v + I_c1_v
    for w in c2:
        rt_w = []
        for kind, val in reversed(c["rot"][w]):
            if kind == "R":
                off = (val - t_start) % rlen
                val = (t_end - off) % rlen
            elif kind == "I":
                if val == u:
                    val = v
                elif val == v:
                    val = u
            rt_w.append([kind, val])
        new_rot[w] = rt_w
    return new_rot


def summarize_half_tangles(ht_list):
    sc_or = {h["sc_f"] for h in ht_list}
    sc_un = {min(h["sc_f"], h["sc_m"]) for h in ht_list}
    sc_chiral_or = {h["sc_f"] for h in ht_list if h["sc_f"] != h["sc_m"]}
    sc_chiral_un = {min(h["sc_f"], h["sc_m"]) for h in ht_list if h["sc_f"] != h["sc_m"]}
    sc_achiral = {h["sc_f"] for h in ht_list if h["sc_f"] == h["sc_m"]}

    int_or = {(h["sc_f"], h["dv_int_f"]) for h in ht_list}
    int_un = {min((h["sc_f"], h["dv_int_f"]), (h["sc_m"], h["dv_int_m"])) for h in ht_list}
    int_chiral_or = {(h["sc_f"], h["dv_int_f"]) for h in ht_list if (h["sc_f"], h["dv_int_f"]) != (h["sc_m"], h["dv_int_m"])}
    int_chiral_un = {min((h["sc_f"], h["dv_int_f"]), (h["sc_m"], h["dv_int_m"])) for h in ht_list if (h["sc_f"], h["dv_int_f"]) != (h["sc_m"], h["dv_int_m"])}
    int_achiral = {(h["sc_f"], h["dv_int_f"]) for h in ht_list if (h["sc_f"], h["dv_int_f"]) == (h["sc_m"], h["dv_int_m"])}

    all_or = {(h["sc_f"], h["dv_all_f"]) for h in ht_list}
    all_un = {min((h["sc_f"], h["dv_all_f"]), (h["sc_m"], h["dv_all_m"])) for h in ht_list}
    all_chiral_or = {(h["sc_f"], h["dv_all_f"]) for h in ht_list if (h["sc_f"], h["dv_all_f"]) != (h["sc_m"], h["dv_all_m"])}
    all_chiral_un = {min((h["sc_f"], h["dv_all_f"]), (h["sc_m"], h["dv_all_m"])) for h in ht_list if (h["sc_f"], h["dv_all_f"]) != (h["sc_m"], h["dv_all_m"])}
    all_achiral = {(h["sc_f"], h["dv_all_f"]) for h in ht_list if (h["sc_f"], h["dv_all_f"]) == (h["sc_m"], h["dv_all_m"])}

    return {
        "instances": len(ht_list),
        "shape": {
            "unique_oriented": len(sc_or),
            "unique_unoriented": len(sc_un),
            "chiral_oriented": len(sc_chiral_or),
            "chiral_unoriented_pairs": len(sc_chiral_un),
            "achiral": len(sc_achiral),
        },
        "intrinsic_deg": {
            "unique_oriented": len(int_or),
            "unique_unoriented": len(int_un),
            "chiral_oriented": len(int_chiral_or),
            "chiral_unoriented_pairs": len(int_chiral_un),
            "achiral": len(int_achiral),
        },
        "pole_included_deg": {
            "unique_oriented": len(all_or),
            "unique_unoriented": len(all_un),
            "chiral_oriented": len(all_chiral_or),
            "chiral_unoriented_pairs": len(all_chiral_un),
            "achiral": len(all_achiral),
        },
    }


def main():
    t0 = time.time()
    os.makedirs(OUT_DIR, exist_ok=True)
    data = json.load(open(POOL_JSON))
    cfgs = data["configs"]
    R = [cfg_from_pool(c) for c in cfgs]
    n_total = len(cfgs)
    assert n_total == 4095 and data["rsst_count"] == 633

    by_fc_un = collections.defaultdict(list)
    f_un_by_id = []
    for i, r in enumerate(R):
        f_un = min(full_code(r, False), full_code(r, True))
        f_un_by_id.append(f_un)
        by_fc_un[f_un].append(i)

    # 1. Extract all 1-cuts and 2-cuts across all 4,095 configurations
    cuts1_by_cfg = [[] for _ in range(n_total)]
    cuts2_min_by_cfg = [[] for _ in range(n_total)]
    cuts2_blk_count_by_cfg = [0] * n_total
    cuts2_all_edge_count_by_cfg = [0] * n_total

    for i, (c, r) in enumerate(zip(cfgs, R)):
        m = r["m"]
        adj = [set(x) for x in r["irot"]]
        # 1-cuts
        for v in range(m):
            rem = [w for w in range(m) if w != v]
            if len(rem) <= 1:
                continue
            seen = set()
            comps = []
            for s in rem:
                if s in seen:
                    continue
                q = [s]
                seen.add(s)
                comp = {s}
                while q:
                    x = q.pop()
                    for y in adj[x]:
                        if y != v and y not in seen:
                            seen.add(y)
                            q.append(y)
                            comp.add(y)
                comps.append(comp)
            if len(comps) >= 2:
                assert len(comps) == 2 and r["gaps"][v] == 2
                rv = c["rot"][v]
                r_idx = next(k for k, t in enumerate(rv) if t[0] == "R")
                rv_rot = rv[r_idx:] + rv[:r_idx]
                tangles = []
                for comp in comps:
                    arc = [t[1] for t in rv_rot if t[0] == "I" and t[1] in comp]
                    verts = [v] + sorted(comp)
                    vmap = {u_v: k for k, u_v in enumerate(verts)}
                    irot_f = [[] for _ in verts]
                    irot_f[0] = [vmap[w] for w in arc]
                    for u_v in comp:
                        irot_f[vmap[u_v]] = [vmap[w] for w in r["irot"][u_v] if w in vmap]
                    deg_sub = [r["deg"][u_v] for u_v in verts]
                    sc_f, dv_int_f, dv_all_f, _ = bfs_half_tangle(irot_f, deg_sub, 0, irot_f[0][0], 1)
                    irot_m = [list(reversed(x)) for x in irot_f]
                    sc_m, dv_int_m, dv_all_m, _ = bfs_half_tangle(irot_m, deg_sub, 0, irot_m[0][0], 1)
                    f_int = (sc_f, dv_int_f)
                    m_int = (sc_m, dv_int_m)
                    hand_int = 0 if f_int == m_int else (1 if f_int < m_int else -1)
                    hand_sc = 0 if sc_f == sc_m else (1 if sc_f < sc_m else -1)
                    tangles.append({
                        "v": v,
                        "comp": comp,
                        "sc_f": sc_f,
                        "sc_m": sc_m,
                        "dv_int_f": dv_int_f,
                        "dv_int_m": dv_int_m,
                        "dv_all_f": dv_all_f,
                        "dv_all_m": dv_all_m,
                        "hand_sc": hand_sc,
                        "hand_int": hand_int,
                    })
                cuts1_by_cfg[i].append((v, tangles[0], tangles[1]))

        # 2-cuts
        for u in range(m):
            for v in adj[u]:
                if v <= u:
                    continue
                rem = [w for w in range(m) if w != u and w != v]
                if len(rem) <= 1:
                    continue
                seen = set()
                comps = []
                for s in rem:
                    if s in seen:
                        continue
                    q = [s]
                    seen.add(s)
                    comp = {s}
                    while q:
                        x = q.pop()
                        for y in adj[x]:
                            if y != u and y != v and y not in seen:
                                seen.add(y)
                                q.append(y)
                                comp.add(y)
                    comps.append(comp)
                if len(comps) >= 2:
                    cuts2_all_edge_count_by_cfg[i] += 1
                    comps_both = [comp for comp in comps if any(x in adj[u] for x in comp) and any(x in adj[v] for x in comp)]
                    if len(comps_both) >= 2:
                        cuts2_blk_count_by_cfg[i] += 1
                    if len(comps) == 2 and len(comps_both) == 2:
                        iu = r["irot"][u]
                        after_v = iu[(iu.index(v) + 1) % len(iu)]
                        c1, c2 = (comps[0], comps[1]) if after_v in comps[0] else (comps[1], comps[0])
                        tangles = []
                        for comp, p0, p1 in [(c1, u, v), (c2, v, u)]:
                            verts = [p0, p1] + sorted(comp)
                            vmap = {w: k for k, w in enumerate(verts)}
                            irot_f = [[vmap[w] for w in r["irot"][x] if w in vmap] for x in verts]
                            deg_sub = [r["deg"][x] for x in verts]
                            sc_f, dv_int_f, dv_all_f, _ = bfs_half_tangle(irot_f, deg_sub, 0, 1, 2)
                            irot_m = [list(reversed(x)) for x in irot_f]
                            sc_m, dv_int_m, dv_all_m, _ = bfs_half_tangle(irot_m, deg_sub, 1, 0, 2)
                            f_int = (sc_f, dv_int_f)
                            m_int = (sc_m, dv_int_m)
                            f_all = (sc_f, dv_all_f)
                            m_all = (sc_m, dv_all_m)
                            hand_int = 0 if f_int == m_int else (1 if f_int < m_int else -1)
                            hand_all = 0 if f_all == m_all else (1 if f_all < m_all else -1)
                            hand_sc = 0 if sc_f == sc_m else (1 if sc_f < sc_m else -1)
                            tangles.append({
                                "p0": p0,
                                "p1": p1,
                                "comp": comp,
                                "sc_f": sc_f,
                                "sc_m": sc_m,
                                "dv_int_f": dv_int_f,
                                "dv_int_m": dv_int_m,
                                "dv_all_f": dv_all_f,
                                "dv_all_m": dv_all_m,
                                "hand_sc": hand_sc,
                                "hand_int": hand_int,
                                "hand_all": hand_all,
                            })
                        cuts2_min_by_cfg[i].append(((u, v), tangles[0], tangles[1]))

    # Summarize cut counts and half-tangle counts by subset (RSST 633, Ext 3462, All 4095)
    summary_by_set = {}
    for label, idxs in [("rsst_633", range(0, 633)), ("ext_3462", range(633, n_total)), ("all_4095", range(0, n_total))]:
        ht1 = [ht for i in idxs for _, h1, h2 in cuts1_by_cfg[i] for ht in (h1, h2)]
        ht2 = [ht for i in idxs for _, h1, h2 in cuts2_min_by_cfg[i] for ht in (h1, h2)]
        c1_both_int = [(h1, h2) for i in idxs for _, h1, h2 in cuts1_by_cfg[i] if h1["hand_int"] != 0 and h2["hand_int"] != 0]
        c2_both_int = [(h1, h2) for i in idxs for _, h1, h2 in cuts2_min_by_cfg[i] if h1["hand_int"] != 0 and h2["hand_int"] != 0]
        c2_both_sc = [(h1, h2) for i in idxs for _, h1, h2 in cuts2_min_by_cfg[i] if h1["hand_sc"] != 0 and h2["hand_sc"] != 0]
        summary_by_set[label] = {
            "n_configs": len(idxs),
            "cuts_1vertex": {
                "configs_with_cut": sum(1 for i in idxs if cuts1_by_cfg[i]),
                "total_cuts": sum(len(cuts1_by_cfg[i]) for i in idxs),
                "both_chiral_int_cuts": len(c1_both_int),
                "cis_LL_RR_int_cuts": sum(1 for h1, h2 in c1_both_int if h1["hand_int"] == h2["hand_int"]),
                "trans_LR_RL_int_cuts": sum(1 for h1, h2 in c1_both_int if h1["hand_int"] != h2["hand_int"]),
                "half_tangles": summarize_half_tangles(ht1),
            },
            "cuts_2vertex": {
                "minimal_biconnected_configs": sum(1 for i in idxs if cuts2_min_by_cfg[i]),
                "minimal_biconnected_cuts": sum(len(cuts2_min_by_cfg[i]) for i in idxs),
                "block_chord_configs": sum(1 for i in idxs if cuts2_blk_count_by_cfg[i] > 0),
                "block_chord_cuts": sum(cuts2_blk_count_by_cfg[i] for i in idxs),
                "all_disconnecting_edge_configs": sum(1 for i in idxs if cuts2_all_edge_count_by_cfg[i] > 0),
                "all_disconnecting_edge_cuts": sum(cuts2_all_edge_count_by_cfg[i] for i in idxs),
                "minimal_nonedge_cuts": 0,
                "both_chiral_sc_cuts": len(c2_both_sc),
                "cis_LL_RR_sc_cuts": sum(1 for h1, h2 in c2_both_sc if h1["hand_sc"] == h2["hand_sc"]),
                "trans_LR_RL_sc_cuts": sum(1 for h1, h2 in c2_both_sc if h1["hand_sc"] != h2["hand_sc"]),
                "both_chiral_int_cuts": len(c2_both_int),
                "cis_LL_RR_int_cuts": sum(1 for h1, h2 in c2_both_int if h1["hand_int"] == h2["hand_int"]),
                "trans_LR_RL_int_cuts": sum(1 for h1, h2 in c2_both_int if h1["hand_int"] != h2["hand_int"]),
                "half_tangles": summarize_half_tangles(ht2),
            },
        }

    # 2. Existing Whitney-flipped pairs in pool_configs.json (1-cuts and 2-cuts)
    flip1_pairs = set()
    flip2_gap_pairs = set()
    flip2_deg_pairs = set()
    flip2_both_pairs = set()
    sym_46_cuts_rsst = []

    for i, (c, r) in enumerate(zip(cfgs, R)):
        m = r["m"]
        f_un_orig = f_un_by_id[i]
        # 1-cuts
        for v, h1, h2 in cuts1_by_cfg[i]:
            c2 = h2["comp"]
            new_irot = [list(x) for x in r["irot"]]
            iv = new_irot[v]
            k0 = next(k for k, x in enumerate(iv) if x not in c2)
            iv_rot = iv[k0:] + iv[:k0]
            c2_pos = [k for k, x in enumerate(iv_rot) if x in c2]
            c2_vals = [iv_rot[k] for k in c2_pos]
            for k, val in zip(c2_pos, reversed(c2_vals)):
                iv_rot[k] = val
            new_irot[v] = iv_rot
            for w in c2:
                new_irot[w] = list(reversed(new_irot[w]))
            r_flip = {"m": m, "deg": list(r["deg"]), "irot": new_irot}
            f_un_flip = min(full_code(r_flip, False), full_code(r_flip, True))
            if f_un_flip != f_un_orig and f_un_flip in by_fc_un:
                for j in by_fc_un[f_un_flip]:
                    flip1_pairs.add((min(i, j), max(i, j)))

        # 2-cuts
        for (u, v), h1, h2 in cuts2_min_by_cfg[i]:
            c1, c2 = h1["comp"], h2["comp"]
            iu = r["irot"][u]
            iv = r["irot"][v]
            ku = iu.index(v)
            iu_rot = iu[ku:] + iu[:ku]
            kv = iv.index(u)
            iv_rot = iv[kv:] + iv[:kv]
            A1u = [w for w in iu_rot[1:] if w in c1]
            A2u = [w for w in iu_rot[1:] if w in c2]
            A2v = [w for w in iv_rot[1:] if w in c2]
            A1v = [w for w in iv_rot[1:] if w in c1]
            new_irot = [list(x) for x in r["irot"]]
            new_irot[u] = [v] + A1u + list(reversed(A2v))
            new_irot[v] = [u] + list(reversed(A2u)) + A1v
            for w in c2:
                new_irot[w] = [v if x == u else (u if x == v else x) for x in reversed(r["irot"][w])]
            deg_a = list(r["deg"])
            deg_a[u] = r["deg"][u] - len(A2u) + len(A2v)
            deg_a[v] = r["deg"][v] - len(A2v) + len(A2u)
            r_a = {"m": m, "deg": deg_a, "irot": new_irot}
            fa_un = min(full_code(r_a, False), full_code(r_a, True))
            if fa_un != f_un_orig:
                if i < 633 and len(A2u) == len(A2v):
                    sym_46_cuts_rsst.append((i, u, v, h1, h2))
                if fa_un in by_fc_un:
                    for j in by_fc_un[fa_un]:
                        pair = (min(i, j), max(i, j))
                        flip2_gap_pairs.add(pair)
                        if len(A2u) == len(A2v):
                            flip2_both_pairs.add(pair)
            if r["deg"][u] >= len(new_irot[u]) + 1 and r["deg"][v] >= len(new_irot[v]) + 1:
                r_b = {"m": m, "deg": list(r["deg"]), "irot": new_irot}
                fb_un = min(full_code(r_b, False), full_code(r_b, True))
                if fb_un != f_un_orig and fb_un in by_fc_un:
                    for j in by_fc_un[fb_un]:
                        flip2_deg_pairs.add((min(i, j), max(i, j)))

    def pair_stats(pset):
        rsst_p = [(a, b) for a, b in sorted(pset) if a < 633 and b < 633]
        all_p = sorted(pset)
        def count_kinds(pl):
            fine = collections.Counter("-".join(sorted([cfgs[a]["kind"], cfgs[b]["kind"]])) for a, b in pl)
            dc = collections.Counter(
                "-".join(sorted(["D" if cfgs[a]["kind"] == "D" else "C", "D" if cfgs[b]["kind"] == "D" else "C"]))
                for a, b in pl
            )
            return {"count": len(pl), "fine_kinds": dict(fine), "coarse_DC": dict(dc)}
        return {"rsst_633": count_kinds(rsst_p), "all_4095": count_kinds(all_p)}

    existing_pairs_summary = {
        "1cut_whitney_pairs": pair_stats(flip1_pairs),
        "2cut_gap_preserved_pairs": pair_stats(flip2_gap_pairs),
        "2cut_deg_preserved_pairs": pair_stats(flip2_deg_pairs),
        "2cut_both_preserved_pairs": pair_stats(flip2_both_pairs),
    }

    # 3. Run dfast + cfast + kc on all 51 both-chiral 1-cuts and all 46 symmetric-pole chiral 2-cuts in RSST 633
    cuts1_51 = []
    for i in range(633):
        c, r = cfgs[i], R[i]
        f_un_orig = f_un_by_id[i]
        for v, h1, h2 in cuts1_by_cfg[i]:
            nrot = flip_1cut_rot(c, r, v, h1["comp"], h2["comp"])
            kcl_o = build_kc_line_from_rot(f"orig1_{i}_{v}", c["ring"], c["m"], c["rot"])
            kcl_f = build_kc_line_from_rot(f"flip1_{i}_{v}", c["ring"], c["m"], nrot)
            e_f = br.kc_to_entry(kcl_f)
            e_f["kind"] = c["kind"]
            r_f = cfg_from_pool(e_f)
            if min(full_code(r_f, False), full_code(r_f, True)) != f_un_orig:
                cuts1_51.append((i, v, h1["hand_int"] == h2["hand_int"], kcl_o, kcl_f))
    assert len(cuts1_51) == 51

    cuts2_46 = []
    for i, u, v, h1, h2 in sym_46_cuts_rsst:
        c, r = cfgs[i], R[i]
        nrot = flip_2cut_rot(c, r, u, v, h1["comp"], h2["comp"])
        kcl_o = build_kc_line_from_rot(f"orig2_{i}_{u}_{v}", c["ring"], c["m"], c["rot"])
        kcl_f = build_kc_line_from_rot(f"flip2_{i}_{u}_{v}", c["ring"], c["m"], nrot)
        cuts2_46.append((i, u, v, h1["hand_all"] == h2["hand_all"], kcl_o, kcl_f))
    assert len(cuts2_46) == 46

    # Run dfast in parallel (8 chunks) and kc on all (51 + 46) * 2 = 194 configurations
    all_kc_lines = []
    for _, _, _, ko, kf in cuts1_51:
        all_kc_lines.extend([ko, kf])
    for _, _, _, _, ko, kf in cuts2_46:
        all_kc_lines.extend([ko, kf])

    def run_dfast_chunk(chunk_idx_lines):
        idx, lines = chunk_idx_lines
        fn = f"{OUT_DIR}/tmp_df_chunk_{idx}.in"
        with open(fn, "w") as f:
            f.write("\n".join(lines) + "\n")
        p = subprocess.run([DFAST, fn], capture_output=True, text=True, check=True)
        os.remove(fn)
        res = {}
        for line in p.stdout.splitlines():
            m = re.match(
                r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)\s+depth=(\d+)",
                line.strip(),
            )
            if m:
                res[m.group(1)] = {
                    "r": int(m.group(2)),
                    "m": int(m.group(3)),
                    "classes": int(m.group(4)),
                    "ext": int(m.group(5)),
                    "reached": int(m.group(6)),
                    "D": m.group(7) == "true",
                    "depth": int(m.group(8)),
                }
        return res

    chunks = [(k, all_kc_lines[k::8]) for k in range(8)]
    df_res = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        for part in ex.map(run_dfast_chunk, chunks):
            df_res.update(part)

    tmp_df_in = f"{OUT_DIR}/tmp_all_cuts.in"
    with open(tmp_df_in, "w") as f:
        f.write("\n".join(all_kc_lines) + "\n")

    p_kc = subprocess.run([KC_BIN, tmp_df_in], capture_output=True, text=True, check=True)
    kc_res = {}
    for line in p_kc.stdout.splitlines():
        m = re.match(
            r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)",
            line.strip(),
        )
        if m:
            nm = m.group(1)
            kc_res[nm] = {
                "classes": int(m.group(4)),
                "ext": int(m.group(5)),
                "reached": int(m.group(6)),
                "D": m.group(7) == "true",
            }
            assert kc_res[nm]["ext"] == df_res[nm]["ext"] and kc_res[nm]["reached"] == df_res[nm]["reached"] and kc_res[nm]["D"] == df_res[nm]["D"]

    # Run cfast --search in parallel on all non-D entries among the 194 configurations
    non_d_tasks = []
    for kcl in all_kc_lines:
        nm = kcl.split()[0]
        if not df_res[nm]["D"]:
            non_d_tasks.append((nm, kcl))

    def run_cfast_one(item):
        nm, kcl = item
        fn = f"{OUT_DIR}/tmp_cf_{nm}.in"
        with open(fn, "w") as f:
            f.write(kcl + "\n")
        kmax = "2" if nm.startswith(("orig1_", "flip1_")) else "4"
        p = subprocess.run([CFAST, fn, "--search", "--kmax", kmax, "--limit", "10"], capture_output=True, text=True, check=True)
        m = re.search(r"working X (\d+), best X=\{([^}]*)\} leftover (\d+)", p.stdout)
        if kmax == "2" and int(m.group(1)) == 0:
            p = subprocess.run([CFAST, fn, "--search", "--kmax", "4", "--limit", "10"], capture_output=True, text=True, check=True)
            m = re.search(r"working X (\d+), best X=\{([^}]*)\} leftover (\d+)", p.stdout)
        os.remove(fn)
        return nm, {
            "works": int(m.group(1)),
            "best_X": m.group(2),
            "best_leftover": int(m.group(3)),
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        cf_res = dict(ex.map(run_cfast_one, non_d_tasks))

    # Cross-check best_X of non-D configs on kc -x!
    tmp_kcx_in = f"{OUT_DIR}/tmp_kcx.in"
    tmp_kcx_x = f"{OUT_DIR}/tmp_kcx.x"
    with open(tmp_kcx_in, "w") as fi, open(tmp_kcx_x, "w") as fx:
        for nm, kcl in non_d_tasks:
            bx = cf_res[nm]["best_X"]
            if bx:
                fi.write(kcl + "\n")
                fx.write(f"{nm} {{{bx}}}\n")
    p_kcx = subprocess.run([KC_BIN, "-C2", "-x", tmp_kcx_x, tmp_kcx_in], capture_output=True, text=True, check=True)
    kcx_res = {}
    cur_nm = None
    for line in p_kcx.stdout.splitlines():
        m1 = re.match(r"^(\S+)\s+r=\d+\s+m=\d+", line.strip())
        if m1:
            cur_nm = m1.group(1)
        else:
            m2 = re.match(r"^\s*X=(\S+)\s+adm=(yes|no)(?:\s+leftover\s+(\d+))?", line)
            if m2 and cur_nm:
                kcx_res[cur_nm] = {
                    "adm": m2.group(2),
                    "leftover": int(m2.group(3)) if m2.group(3) is not None else -1,
                }
                assert kcx_res[cur_nm]["leftover"] == cf_res[cur_nm]["best_leftover"]

    os.remove(tmp_df_in)
    os.remove(tmp_kcx_in)
    os.remove(tmp_kcx_x)

    # Compile detailed records for the 51 1-cuts and 46 2-cuts
    records_1cut = []
    for i, v, is_cis, ko, kf in cuts1_51:
        nmo, nmf = ko.split()[0], kf.split()[0]
        dfo, dff = df_res[nmo], df_res[nmf]
        cfo = cf_res.get(nmo, {"works": -1, "best_X": "-", "best_leftover": 0})
        cff = cf_res.get(nmf, {"works": -1, "best_X": "-", "best_leftover": 0})
        records_1cut.append({
            "id": i,
            "name": cfgs[i]["name"],
            "cut_v": v,
            "orig_chirality": "cis_LL" if is_cis else "trans_LR",
            "rsst_kind": cfgs[i]["kind"],
            "orig": {**dfo, **cfo},
            "flip": {**dff, **cff},
        })

    records_2cut = []
    transitions_2cut = collections.Counter()
    for i, u, v, is_cis, ko, kf in cuts2_46:
        nmo, nmf = ko.split()[0], kf.split()[0]
        dfo, dff = df_res[nmo], df_res[nmf]
        cfo = cf_res.get(nmo, {"works": -1, "best_X": "-", "best_leftover": 0})
        cff = cf_res.get(nmf, {"works": -1, "best_X": "-", "best_leftover": 0})
        cat_o = "D" if dfo["D"] else ("C" if cfo["works"] > 0 else "IRRED")
        cat_f = "D" if dff["D"] else ("C" if cff["works"] > 0 else "IRRED")
        transitions_2cut[f"{cat_o}->{cat_f}"] += 1
        records_2cut.append({
            "id": i,
            "name": cfgs[i]["name"],
            "cut_uv": [u, v],
            "orig_chirality": "cis_LL" if is_cis else "trans_LR",
            "rsst_kind": cfgs[i]["kind"],
            "transition": f"{cat_o}->{cat_f}",
            "orig": {**dfo, **cfo},
            "flip": {**dff, **cff},
        })

    out_json = {
        "summary_by_set": summary_by_set,
        "existing_whitney_pairs_in_pool": existing_pairs_summary,
        "synthetic_1cut_51_summary": {
            "total": len(records_1cut),
            "D_diff": sum(1 for r in records_1cut if r["orig"]["D"] != r["flip"]["D"]),
            "ext_diff": sum(1 for r in records_1cut if r["orig"]["ext"] != r["flip"]["ext"]),
            "reached_diff": sum(1 for r in records_1cut if r["orig"]["reached"] != r["flip"]["reached"]),
            "depth_diff": sum(1 for r in records_1cut if r["orig"]["depth"] != r["flip"]["depth"]),
            "cfast_works_diff_on_nonD": sum(1 for r in records_1cut if not r["orig"]["D"] and r["orig"]["works"] != r["flip"]["works"]),
            "records": records_1cut,
        },
        "synthetic_2cut_46_summary": {
            "total": len(records_2cut),
            "transitions": dict(transitions_2cut),
            "D_diff": sum(1 for r in records_2cut if r["orig"]["D"] != r["flip"]["D"]),
            "ext_diff": sum(1 for r in records_2cut if r["orig"]["ext"] != r["flip"]["ext"]),
            "reached_diff": sum(1 for r in records_2cut if r["orig"]["reached"] != r["flip"]["reached"]),
            "depth_diff": sum(1 for r in records_2cut if r["orig"]["depth"] != r["flip"]["depth"]),
            "cfast_works_diff_on_nonD": sum(1 for r in records_2cut if (not r["orig"]["D"] or not r["flip"]["D"]) and r["orig"]["works"] != r["flip"]["works"]),
            "records": records_2cut,
        },
        "elapsed_secs": round(time.time() - t0, 2),
    }

    out_path = f"{OUT_DIR}/chiral_tangles_results.json"
    with open(out_path, "w") as f:
        json.dump(out_json, f, indent=2)
    print(f"Saved {out_path} in {time.time() - t0:.2f}s")
    print("1-cut 51 summary:", {k: v for k, v in out_json["synthetic_1cut_51_summary"].items() if k != "records"})
    print("2-cut 46 summary:", {k: v for k, v in out_json["synthetic_2cut_46_summary"].items() if k != "records"})


if __name__ == "__main__":
    main()
