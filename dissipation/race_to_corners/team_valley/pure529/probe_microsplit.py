#!/usr/bin/env python3
"""Check exact micro-split spoke slack & config-kill slack across all (s_{i-1}, p_*, s_i)
completions for every violated B_2(0) box at d >= 9!"""
import collections
import itertools
import json
import sys

ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"
FRONTIER_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier"
SUB_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
BEAT_DATA = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data"

sys.path.insert(0, ENGINE_DIR)
import verify_3ball as v3b  # noqa: E402


def main():
    M, parts = v3b.load_rules_3b(f"{SUB_DIR}/base_rules_588_s420.txt")
    by_nu = collections.defaultdict(list)
    for p in parts:
        by_nu[p[1]].append(p)

    recs = [json.loads(l) for l in open(f"{FRONTIER_DIR}/nc3b_pass_swaps_d9_10.jsonl")]
    b2_boxes = {}
    for r in recs:
        b2_vars = tuple((vc, tuple(rng)) for vc, rng in r["vars"] if vc < 300)
        key = (r["d"], r["link"], b2_vars)
        if key not in b2_boxes or r["ub"] > b2_boxes[key]["ub"]:
            b2_boxes[key] = r

    print(f"Unique B_2(0) boxes in C=573 (nc3b): {len(b2_boxes)}")

    # For each spoke link (L, lw), compute exact raw maxsat ub at SCALE 420
    lw_ub = {}

    def get_lw_ub(L, lw):
        ck = (L, lw)
        if ck not in lw_ub:
            Ww = v3b.Window3Ball(L, list(lw))
            pt, mt = v3b.build_ub_terms_3b(Ww, by_nu)
            vset = {c for cs, _, _, _ in (pt + mt) for c, _, _ in cs}
            if len(vset) <= 7:
                ub = M * (6 - L) + v3b.maxsat_signed_3b(pt, mt)
            else:
                ub = M * (6 - L) + sum(wt for _, _, wt, _ in pt) - sum(wt for cs, _, wt, _ in mt if not cs)
            lw_ub[ck] = ub
        return lw_ub[ck]

    # Check if micro-splitting B_2(0) variables (100+i, 200+..) into EXACT values {5},{6},{7},{8},{9}
    # gives raw spare slack >= ub_need on how many concrete B_2(0) realizations!
    sample_zero = 0
    for idx, ((d, lstr, _), r) in enumerate(sorted(b2_boxes.items())[:15]):
        link = [int(c) for c in lstr]
        ub_need = r["ub"] * 7  # convert SCALE 60 -> SCALE 420
        box = {vc: sorted(rng) for vc, rng in r["vars"] if vc < 300}
        W = v3b.Window3Ball(d, link)
        # Check spoke 1, 2, 3 (the 5-run spokes!) across all (s_{i-1}, s_i) in box
        print(f"Box {idx}: d={d} link={lstr} ub_need={ub_need}")
        for i in range(d):
            L = link[i]
            if L > 8:
                continue
            rw = W.rot_w[i]
            doms = []
            for v in rw:
                k, val = W.deg_info(v)
                doms.append([val] if k == "dec" else box.get(val, [5, 6, 7, 8, 9]))
            ubs = {}
            for lw in itertools.product(*doms):
                ubs[lw] = get_lw_ub(L, lw)
            neg_cnt = sum(1 for v in ubs.values() if v < 0)
            pos_cnt = sum(1 for v in ubs.values() if v > 0)
            zero_cnt = sum(1 for v in ubs.values() if v == 0)
            if zero_cnt > 0 or neg_cnt > 0:
                z_lws = [lw for lw, v in ubs.items() if v == 0]
                print(f"  spoke i={i} (L={L}): total_lw={len(ubs)} neg(<0)={neg_cnt} zero(==0)={zero_cnt} pos(>0,config-killed!)={pos_cnt} zero_lws={z_lws[:6]}")


if __name__ == "__main__":
    main()
