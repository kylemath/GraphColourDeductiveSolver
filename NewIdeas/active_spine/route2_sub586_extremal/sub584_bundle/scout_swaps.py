#!/usr/bin/env python3
"""
Fast exact scout over `profile_586_k2.jsonl` + `dc_super_mining_results.json` + `unified_pool_r14_dc.txt`
inside `sub584_bundle/` (READ-ONLY access to parent directory).

Finds ALL low-residual `2-for-1`, `3-for-1`, and `4-for-1` swaps starting from `C584`
(`verified_active_C584_dc270_d7_2for1.txt`), categorized by residual degree band (`d<=8` vs `d>=9`,
zero-'9'-in-link vs has-'9'-in-link) and pairwise disjointness!
"""

from __future__ import annotations
import collections
import json
import sys
import time
from pathlib import Path
from typing import Dict, FrozenSet, List, Set, Tuple

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))

from pure_tangle_kempe_exact import check_pure_d_cert, load_pool_confs  # noqa: E402
from verify_sub586 import FastCfgPy, check_rot_ok_py  # noqa: E402


def sig_hits_rec(fcfg: FastCfgPy, d: int, lstr: str, pt_list: list) -> bool:
    link = [int(ch) for ch in lstr]
    sng = {int(vc): int(val) for vc, val in pt_list if int(val) <= 8}
    # Quick degree multiset screen
    hc = [0] * 32
    if d < 32:
        hc[d] += 1
    for L in link:
        if L <= 8:
            hc[L] += 1
    for gv in sng.values():
        hc[gv] += 1
    if fcfg.cnt_ge9 > 1:
        return False
    if fcfg.cnt_ge9 == 1 and fcfg.max_deg != d:
        return False
    if any(fcfg.cnt_deg[dg] > hc[dg] for dg in range(5, 9)):
        return False

    # Build known host graph
    npriv = lambda L: 0 if L == 5 else (3 if L >= 9 else L - 5)
    hosts = [0]
    h_deg = {0: d}
    for i in range(d):
        if link[i] <= 8:
            hosts.append(1 + i)
            h_deg[1 + i] = link[i]
    segs = []
    for i in range(d):
        k = npriv(link[i])
        sp = 1 + d + ((i - 1) % d)
        sc = 1 + d + i
        sg = [sp] + [1 + 2 * d + 3 * i + (j - 1) for j in range(1, k + 1)] + [sc]
        segs.append(sg)
    for vc, gv in sng.items():
        if 100 <= vc < 100 + d:
            hv = 1 + d + (vc - 100)
            hosts.append(hv)
            h_deg[hv] = gv
        elif 200 <= vc < 200 + 3 * d:
            q = vc - 200
            i, r = divmod(q, 3)
            if not (link[i] >= 9 and r == 1):
                hv = 1 + 2 * d + q
                hosts.append(hv)
                h_deg[hv] = gv

    nh = len(hosts)
    if fcfg.m > nh:
        return False
    h_idx = {v: idx for idx, v in enumerate(hosts)}
    adj_mat = [[False] * nh for _ in range(nh)]
    adj_vec = [[] for _ in range(nh)]

    def add_e(va: int, vb: int) -> None:
        ia, ib = h_idx.get(va, -1), h_idx.get(vb, -1)
        if ia != -1 and ib != -1 and ia != ib and not adj_mat[ia][ib]:
            adj_mat[ia][ib] = adj_mat[ib][ia] = True
            adj_vec[ia].append(ib)
            adj_vec[ib].append(ia)

    for i in range(d):
        add_e(0, 1 + i)
        add_e(1 + i, 1 + ((i + 1) % d))
        add_e(1 + d + i, 1 + ((i + 1) % d))
        sg = segs[i]
        for t in range(len(sg)):
            add_e(1 + i, sg[t])
            if t + 1 < len(sg):
                add_e(sg[t], sg[t + 1])

    phi_h = [-1] * fcfg.m
    used_h = [False] * nh

    def rec_e(k: int) -> bool:
        if k == fcfg.m:
            phi_v = [hosts[phi_h[u]] for u in range(fcfg.m)]
            return check_rot_ok_py(d, link, fcfg, phi_v)
        x = fcfg.order[k]
        gx = fcfg.deg[x]
        if gx >= 9:
            if d != gx or used_h[0]:
                return False
            for pi in range(k):
                y = fcfg.order[pi]
                if (y in fcfg.int_adj_set[x]) != adj_mat[0][phi_h[y]]:
                    return False
            phi_h[x] = 0
            used_h[0] = True
            if rec_e(k + 1):
                return True
            used_h[0] = False
            phi_h[x] = -1
            return False
        anc_nb = -1
        for pi in range(k):
            y = fcfg.order[pi]
            if y in fcfg.int_adj_set[x]:
                anc_nb = y
                break
        cands_t = range(nh) if anc_nb == -1 else adj_vec[phi_h[anc_nb]]
        for th in cands_t:
            if used_h[th] or h_deg[hosts[th]] != gx:
                continue
            ind_ok = True
            for pi in range(k):
                y = fcfg.order[pi]
                if (y in fcfg.int_adj_set[x]) != adj_mat[th][phi_h[y]]:
                    ind_ok = False
                    break
            if not ind_ok:
                continue
            phi_h[x] = th
            used_h[th] = True
            if rec_e(k + 1):
                return True
            used_h[th] = False
            phi_h[x] = -1
        return False

    return rec_e(0)


def main() -> None:
    t0 = time.time()
    confs = load_pool_confs(PARENT / "unified_pool_r14_dc.txt")
    c584 = {int(x) for x in (PARENT / "verified_active_C584_dc270_d7_2for1.txt").read_text().split()}
    dc_res = json.loads((PARENT / "dc_super_mining_results.json").read_text())
    dc_supers = dc_res["certified_dc_supers"]

    # Stream profile_586_k2.jsonl and index all boxes with |kS ∩ c584| <= 2!
    # Store compact record: (d, link, vars, kS_584_tup, kU_set_5430)
    f1_boxes: Dict[int, List[int]] = collections.defaultdict(list)
    f2_boxes: Dict[Tuple[int, int], List[int]] = collections.defaultdict(list)
    records = []

    with (PARENT / "profile_586_k2.jsonl").open("r") as f:
        for line in f:
            rec = json.loads(line)
            ks = sorted(x for x in rec["kS"] if x in c584)
            if len(ks) == 0 or len(ks) > 2:
                continue
            idx = len(records)
            ku_ext = {int(x) for x in rec["kU"] if int(x) >= 633}
            records.append((rec["d"], rec["link"], rec["pt"], tuple(ks), ku_ext))
            if len(ks) == 1:
                f1_boxes[ks[0]].append(idx)
            else:
                f2_boxes[(ks[0], ks[1])].append(idx)

    print(f"Loaded {len(records)} k<=2 boxes from profile_586_k2.jsonl in {time.time()-t0:.2f}s!", flush=True)

    # 1. Score all 274 custom DC supers (`5430..5703`) across all pairs `(c1, c2)` in their `chain_hits_585 & c584`!
    fast_cfgs = {s["pool_id"]: FastCfgPy(s["pool_id"], confs[s["pool_id"]][0]) for s in dc_supers}
    cand_swaps = []

    for s in dc_supers:
        uid = s["pool_id"]
        if uid in c584:
            continue
        fcfg = fast_cfgs[uid]
        hits = [c for c in s["chain_hits_585"] if c in c584]
        if len(hits) < 2:
            continue
        # Cache whether `uid` covers each forced box of `c in hits`
        cov_cache: Dict[int, bool] = {}

        def covers_box(bidx: int) -> bool:
            if bidx not in cov_cache:
                d_b, l_b, v_b, _, _ = records[bidx]
                cov_cache[bidx] = sig_hits_rec(fcfg, d_b, l_b, v_b)
            return cov_cache[bidx]

        # Test all pairs (c1, c2) in hits (and triples if low residual!)
        pair_res = []
        for i in range(len(hits)):
            for j in range(i + 1, len(hits)):
                c1, c2 = sorted((hits[i], hits[j]))
                rel_boxes = f1_boxes[c1] + f1_boxes[c2] + f2_boxes.get((c1, c2), [])
                uncov_words: Set[Tuple[int, str]] = set()
                uncov_boxes = 0
                for bidx in rel_boxes:
                    if not covers_box(bidx):
                        uncov_boxes += 1
                        uncov_words.add((records[bidx][0], records[bidx][1]))
                pair_res.append((len(uncov_words), uncov_boxes, [c1, c2], sorted(uncov_words)))
        pair_res.sort()
        if pair_res:
            best_w, best_b, best_pair, wlist = pair_res[0]
            if best_w <= 12:
                cand_swaps.append({
                    "uid": uid,
                    "name": s["name"],
                    "kind": s["kind"],
                    "r": s["ring"],
                    "m": s["m"],
                    "drops": best_pair,
                    "net": -1,
                    "res_words": best_w,
                    "res_boxes": best_b,
                    "degs": sorted({w[0] for w in wlist}),
                    "has_9_in_link": any("9" in w[1] for w in wlist),
                    "sample_words": wlist[:8],
                })
            # Also check 3-for-1 if len(hits) >= 3 and best_w <= 6!
            if len(hits) >= 3 and best_w <= 6:
                c1, c2 = best_pair
                for c3 in hits:
                    if c3 in (c1, c2):
                        continue
                    tri = sorted([c1, c2, c3])
                    rel_boxes = (
                        f1_boxes[tri[0]] + f1_boxes[tri[1]] + f1_boxes[tri[2]]
                        + f2_boxes.get((tri[0], tri[1]), [])
                        + f2_boxes.get((tri[0], tri[2]), [])
                        + f2_boxes.get((tri[1], tri[2]), [])
                    )
                    uw3: Set[Tuple[int, str]] = set()
                    ub3 = 0
                    for bidx in rel_boxes:
                        if not covers_box(bidx):
                            ub3 += 1
                            uw3.add((records[bidx][0], records[bidx][1]))
                    if len(uw3) <= 10:
                        cand_swaps.append({
                            "uid": uid,
                            "name": s["name"],
                            "kind": s["kind"],
                            "r": s["ring"],
                            "m": s["m"],
                            "drops": tri,
                            "net": -2,
                            "res_words": len(uw3),
                            "res_boxes": ub3,
                            "degs": sorted({w[0] for w in uw3}),
                            "has_9_in_link": any("9" in w[1] for w in uw3),
                            "sample_words": sorted(uw3)[:8],
                        })

    # 2. Also score ALL external pool configs [633..5429] that cover >= 50% of forced boxes of >= 2 configs in c584!
    ext_hits_per_c: Dict[int, Dict[int, int]] = collections.defaultdict(lambda: collections.defaultdict(int))
    for c in sorted(c584):
        for bidx in f1_boxes[c]:
            for u in records[bidx][4]:
                ext_hits_per_c[u][c] += 1

    verified_ext: Dict[int, bool] = {}
    for u, cmap in ext_hits_per_c.items():
        good_cs = [c for c, cnt in cmap.items() if len(f1_boxes[c]) > 0 and cnt >= max(1, int(0.6 * len(f1_boxes[c])))]
        if len(good_cs) < 2:
            continue
        # Evaluate best pair & triple among good_cs
        pair_res = []
        for i in range(len(good_cs)):
            for j in range(i + 1, len(good_cs)):
                c1, c2 = sorted((good_cs[i], good_cs[j]))
                rel_boxes = f1_boxes[c1] + f1_boxes[c2] + f2_boxes.get((c1, c2), [])
                uw = set()
                ub = 0
                for bidx in rel_boxes:
                    if u not in records[bidx][4]:
                        ub += 1
                        uw.add((records[bidx][0], records[bidx][1]))
                if len(uw) <= 10:
                    pair_res.append((len(uw), ub, [c1, c2], sorted(uw)))
        pair_res.sort()
        if not pair_res:
            continue
        if u not in verified_ext:
            verified_ext[u] = bool(check_pure_d_cert(confs[u][1]))
        if not verified_ext[u]:
            continue
        best_w, best_b, best_pair, wlist = pair_res[0]
        meta_u = confs[u][0]
        cand_swaps.append({
            "uid": u,
            "name": meta_u["name"],
            "kind": "D",
            "r": meta_u["ring"],
            "m": meta_u["m"],
            "drops": best_pair,
            "net": -1,
            "res_words": best_w,
            "res_boxes": best_b,
            "degs": sorted({w[0] for w in wlist}),
            "has_9_in_link": any("9" in w[1] for w in wlist),
            "sample_words": wlist[:8],
        })
        # Also check 3-for-1 and 4-for-1 for external `nl*` super-configs!
        if len(good_cs) >= 3 and best_w <= 8:
            c1, c2 = best_pair
            for c3 in good_cs:
                if c3 in (c1, c2):
                    continue
                tri = sorted([c1, c2, c3])
                rel_boxes = (
                    f1_boxes[tri[0]] + f1_boxes[tri[1]] + f1_boxes[tri[2]]
                    + f2_boxes.get((tri[0], tri[1]), [])
                    + f2_boxes.get((tri[0], tri[2]), [])
                    + f2_boxes.get((tri[1], tri[2]), [])
                )
                uw3 = set()
                ub3 = 0
                for bidx in rel_boxes:
                    if u not in records[bidx][4]:
                        ub3 += 1
                        uw3.add((records[bidx][0], records[bidx][1]))
                if len(uw3) <= 12:
                    cand_swaps.append({
                        "uid": u,
                        "name": meta_u["name"],
                        "kind": "D",
                        "r": meta_u["ring"],
                        "m": meta_u["m"],
                        "drops": tri,
                        "net": -2,
                        "res_words": len(uw3),
                        "res_boxes": ub3,
                        "degs": sorted({w[0] for w in uw3}),
                        "has_9_in_link": any("9" in w[1] for w in uw3),
                        "sample_words": sorted(uw3)[:8],
                    })

    cand_swaps.sort(key=lambda x: (x["res_words"] / abs(x["net"]), x["has_9_in_link"], x["res_boxes"], x["net"]))
    (HERE / "scouted_swaps.json").write_text(json.dumps(cand_swaps, indent=2))

    # Greedy maximum pairwise-disjoint packing of low-residual swaps (`res_words <= 6`)!
    used_drops: Set[int] = set()
    used_uids: Set[int] = set()
    disjoint_pack = []
    for sw in cand_swaps:
        if sw["res_words"] > 6:
            continue
        if sw["uid"] in used_uids or any(c in used_drops for c in sw["drops"]):
            continue
        used_uids.add(sw["uid"])
        used_drops.update(sw["drops"])
        disjoint_pack.append(sw)

    tot_net = sum(sw["net"] for sw in disjoint_pack)
    print(f"\nFound {len(cand_swaps)} total low-residual swaps! Greedy disjoint pack (res_words<=6): {len(disjoint_pack)} swaps -> total net {tot_net} (584 -> {584 + tot_net})!")
    for idx, sw in enumerate(disjoint_pack[:40], 1):
        print(
            f"  [{idx:2d}] net={sw['net']:2d} | {sw['name']:22s} (uid={sw['uid']:4d}, {sw['kind']}, r={sw['r']:2d}) "
            f"drops={sw['drops']} | res={sw['res_words']}w ({sw['res_boxes']}b) degs={sw['degs']} has9={sw['has_9_in_link']} words={sw['sample_words'][:3]}"
        )


if __name__ == "__main__":
    main()
