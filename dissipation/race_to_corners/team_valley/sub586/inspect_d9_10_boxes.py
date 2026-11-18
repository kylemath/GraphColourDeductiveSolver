#!/usr/bin/env python3
"""Inspect d=9,10 violations on active_pass_swaps.txt (C=573) and individual swaps:
Measure exact spoke slacks ub(w_i) (both raw and config-killed!) across all spokes i=0..d-1.
"""
import collections
import itertools
import json
import sys

ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"
FRONTIER_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier"
sys.path.insert(0, ENGINE_DIR)
sys.path.insert(1, FRONTIER_DIR)
import verify_3ball as v3b  # noqa: E402


def extract_b2_subs(W, h, anchor, box):
    """Extract subs around hub h in Window3Ball W, keeping ONLY conditions in B_2(0) (vc < 300)!"""
    FULL = (5, 9)
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(S)

    def dom_b2(v):
        kind, val = W.deg_info(v)
        if kind == "dec":
            return (val, val)
        if kind == "open" or val >= 300:
            return FULL
        s = box.get(val)
        if not s:
            return FULL
        return (min(s), max(s))

    subs = []
    for j in range(n):
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        xn = S[(anchor + j + 1) % n]
        sp = dom_b2(x)
        hat = dom_b2(W.succ(x, xp))
        fans = ()
        if sp[0] == sp[1] and 6 <= sp[0] <= 8:
            nf = sp[0] - 5
            if x == 0 or (1 <= x <= W.d):
                hv = W.succ(x, xp)
                hn = W.succ(xn, x)
                rr = W.rot_u if x == 0 else W.rot_w[x - 1]
                t = (rr.index(hv) + 1) % len(rr)
                fvs = []
                while rr[t] != hn:
                    fvs.append(rr[t])
                    t = (t + 1) % len(rr)
                if len(fvs) == nf:
                    fr = tuple(dom_b2(fv) for fv in fvs)
                    if any(r != FULL for r in fr):
                        fans = fr
        subs.append((sp, hat, fans))
    return tuple(subs)


def main():
    M, parts = v3b.load_rules_3b("/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt")
    parts_by_nu = collections.defaultdict(list)
    for p in parts:
        parts_by_nu[p[1]].append(p)

    recs = [json.loads(l) for l in open(f"{FRONTIER_DIR}/nc3b_pass_swaps_d9_10.jsonl")]
    # Deduplicate by B_2(0) projection (d, link, vars < 300)
    b2_boxes = {}
    for r in recs:
        b2_vars = tuple((vc, tuple(rng)) for vc, rng in r["vars"] if vc < 300)
        key = (r["d"], r["link"], b2_vars)
        if key not in b2_boxes or r["ub"] > b2_boxes[key]["ub"]:
            b2_boxes[key] = r

    print(f"Total raw records: {len(recs)} -> unique B_2(0) boxes: {len(b2_boxes)}")

    ub_cache = {}
    total_slack_ge_ub = 0
    max_single_slack_ge_ub = 0
    zero_slack_boxes = []

    for (d, lstr, _), r in sorted(b2_boxes.items()):
        link = [int(c) for c in lstr]
        ub_need = r["ub"]
        box = {vc: set(rng) for vc, rng in r["vars"] if vc < 300}
        W = v3b.Window3Ball(d, link)

        spoke_slacks = []
        for i in range(d):
            L = link[i]
            if L > 8:
                continue
            # Check how much w_i sends to 0 in this B_2(0) box (worst-case over 300+)
            sent_i = 0
            for p in parts_by_nu[L]:
                if p[2] > 0 and p[2] != d:
                    continue
                res = v3b.fit_edge_rule_3b(W, 1 + i, L - 2, 0, i, p)
                if res is not None:
                    cs, _, wt = res
                    if wt > 0 and all(any(lo <= v <= hi for v in box.get(vc, {5, 6, 7, 8, 9})) for vc, lo, hi in cs):
                        sent_i += wt
                    elif wt < 0 and all(all(lo <= v <= hi for v in box.get(vc, {5, 6, 7, 8, 9})) for vc, lo, hi in cs):
                        sent_i += wt
            if sent_i <= 0:
                continue

            # Compute w_i's own raw maxsat ub across its link completions in box
            rw = W.rot_w[i]
            doms = []
            for v in rw:
                k, val = W.deg_info(v)
                if k == "dec":
                    doms.append([val])
                else:
                    doms.append(sorted(box.get(val, {5, 6, 7, 8, 9})))
            prod = 1
            for dl in doms:
                prod *= len(dl)
            if prod <= 256:
                mx = -10**9
                for lw in itertools.product(*doms):
                    ckey = (L, lw)
                    if ckey not in ub_cache:
                        Ww = v3b.Window3Ball(L, list(lw))
                        pt, mt = v3b.build_ub_terms_3b(Ww, parts_by_nu)
                        ub_cache[ckey] = M * (6 - L) + v3b.maxsat_signed_3b(pt, mt)
                    if ub_cache[ckey] > mx:
                        mx = ub_cache[ckey]
                # Raw spare slack of w_i (without even using active config kills on w_i!): max(0, -mx)
                spare = max(0, -mx)
            else:
                mx = 999
                spare = 0
            spoke_slacks.append((i, L, sent_i, mx, spare))

        max_sp = max((x[4] for x in spoke_slacks), default=0)
        sum_sp = sum(min(x[2], x[4]) for x in spoke_slacks)
        if max_sp >= ub_need:
            max_single_slack_ge_ub += 1
        if sum_sp >= ub_need:
            total_slack_ge_ub += 1
        else:
            zero_slack_boxes.append((d, lstr, ub_need, spoke_slacks))

    print(f"Boxes where >=1 SINGLE spoke has raw kill-free slack >= ub_need: {max_single_slack_ge_ub} / {len(b2_boxes)}")
    print(f"Boxes where SUM of spoke raw kill-free slacks >= ub_need:        {total_slack_ge_ub} / {len(b2_boxes)}")
    print(f"Remaining boxes needing config-kill slack or 2nd-hop reroute:    {len(zero_slack_boxes)} / {len(b2_boxes)}")
    for item in zero_slack_boxes[:10]:
        print("  rem:", item)


if __name__ == "__main__":
    main()
