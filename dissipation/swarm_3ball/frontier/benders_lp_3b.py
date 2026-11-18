#!/usr/bin/env python3
"""Exact Benders MILP / LP Synthesis for Window3Ball (PARTS3B) Rules.

Maintains a growing set of violating leaves L_all across Benders iterations.
In each iteration, solves a joint MILP over mirror-paired PARTS3B rules
(weights w_p in Z_>=0, active indicator z_p in {0,1}) so that EVERY leaf
in L_all satisfies ub_base(r) - out(r) + in(r) <= 0, minimizing rule count.
"""
import argparse
import collections
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix

ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"
FRONTIER_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier"
sys.path.insert(0, ENGINE_DIR)
sys.path.insert(1, FRONTIER_DIR)
import verify_3ball as v3b  # noqa: E402
import synth_3b as s3b  # noqa: E402

FULL = (5, 9)


def leaf_key(r):
    return (r["d"], r["link"], tuple((vc, tuple(rng)) for vc, rng in r["vars"]))


def eval_rule_pair_on_leaf(W, link_set, box, pair_parts):
    """Return (sure_out, alive_in) for a mirror-pair of rules on leaf (W, box)."""
    sure_out = 0
    alive_in = 0
    for p in pair_parts:
        _, n_u, n_v, sgn, subs_u, subs_v = p
        if W.d != n_u and n_u not in link_set:
            continue
        if n_v > 0 and W.d != n_v and n_v not in link_set:
            continue
        # 1) As outgoing from 0
        if sgn > 0 and W.d == n_u and (n_v == 0 or n_v in link_set):
            for i in range(W.d):
                if n_v > 0 and W.link[i] != n_v:
                    continue
                res = v3b.fit_edge_rule_3b(W, 0, (i - 2) % W.d, 1 + i, 0, p)
                if res is not None:
                    cs, _, _ = res
                    if all(all(lo <= v <= hi for v in box.get(vc, {5, 6, 7, 8, 9})) for vc, lo, hi in cs):
                        sure_out += 1
        # 2) As incoming to 0
        if n_u in link_set and (n_v == 0 or W.d == n_v):
            for i in range(W.d):
                L = W.link[i]
                if L == n_u and (n_v == 0 or W.d == n_v):
                    res = v3b.fit_edge_rule_3b(W, 1 + i, L - 2, 0, i, p)
                    if res is not None:
                        cs, _, _ = res
                        if sgn > 0:
                            if all(any(lo <= v <= hi for v in box.get(vc, {5, 6, 7, 8, 9})) for vc, lo, hi in cs):
                                alive_in += 1
                        else:
                            if all(all(lo <= v <= hi for v in box.get(vc, {5, 6, 7, 8, 9})) for vc, lo, hi in cs):
                                sure_out += 1
        # 3) Negative weight outgoing
        if sgn < 0 and W.d == n_u and (n_v == 0 or n_v in link_set):
            for i in range(W.d):
                if n_v > 0 and W.link[i] != n_v:
                    continue
                res = v3b.fit_edge_rule_3b(W, 0, (i - 2) % W.d, 1 + i, 0, p)
                if res is not None:
                    cs, _, _ = res
                    if all(any(lo <= v <= hi for v in box.get(vc, {5, 6, 7, 8, 9})) for vc, lo, hi in cs):
                        alive_in += 1
    return sure_out, alive_in


def extract_general_subs(W, h, anchor, box, keep_hats=False):
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(S)
    subs = []
    for j in range(n):
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        sp = s3b.dom_of(W, x, box)
        hat = s3b.dom_of(W, W.succ(x, xp), box) if keep_hats else FULL
        subs.append((sp, hat, ()))
    return tuple(subs)


def add_candidate_pairs_for_leaf(r, cand_pairs, pair_idx_by_key, allow_chiral=False, generalize=False):
    d = r["d"]
    link = [int(c) for c in r["link"]]
    box = {vc: set(rng) for vc, rng in r["vars"]}
    W = v3b.Window3Ball(d, link)
    added = 0
    for i in range(d):
        L = link[i]
        if L > 8:
            continue
        if d <= 8:
            n_u, n_v, sgn = d, L, 1
            if generalize:
                subs_u = extract_general_subs(W, 0, (i - 2) % d, box, keep_hats=False)
                subs_v = extract_general_subs(W, 1 + i, 0, box, keep_hats=False)
            else:
                subs_u = s3b.extract_subs_from_box(W, 0, (i - 2) % d, box)
                subs_v = s3b.extract_subs_from_box(W, 1 + i, 0, box)
        else:
            n_u, n_v, sgn = L, 0, -1
            if generalize:
                subs_u = extract_general_subs(W, 1 + i, (L - 2) % L, box, keep_hats=False)
            else:
                subs_u = s3b.extract_subs_from_box(W, 1 + i, (L - 2) % L, box)
            subs_v = ()
        k1 = (n_u, n_v, sgn, subs_u, subs_v)
        k2 = (n_u, n_v, sgn, v3b.mirror_subs_u(subs_u), v3b.mirror_subs_v(subs_v))
        canon = k1 if allow_chiral else min(k1, k2)
        if canon not in pair_idx_by_key:
            pid = len(cand_pairs)
            pair_idx_by_key[canon] = pid
            if allow_chiral or k1 == k2:
                parts = [(f"W3B_{pid+1}", n_u, n_v, sgn, subs_u, subs_v)]
            else:
                parts = [
                    (f"W3B_{pid+1}a", n_u, n_v, sgn, k1[3], k1[4]),
                    (f"W3B_{pid+1}b", n_u, n_v, sgn, k2[3], k2[4]),
                ]
            cand_pairs.append(parts)
            added += 1
    return added


def split_range(lo, hi):
    if lo == hi:
        return None
    if (lo, hi) == (5, 9):
        return [(5, 6), (7, 9)]
    if (lo, hi) == (5, 6):
        return [(5, 5), (6, 6)]
    if (lo, hi) == (7, 9):
        return [(7, 7), (8, 9)]
    mid = (lo + hi) // 2
    return [(lo, mid), (mid + 1, hi)]


def refine_pair_on_subs_v(pair_parts, cand_pairs, pair_idx_by_key, allow_chiral=False):
    """Split the widest sp/hat slot in subs_v (or subs_u if n_v==0) of a rule pair."""
    _, n_u, n_v, sgn, subs_u, subs_v = pair_parts[0]
    added = 0
    if n_v > 0:
        # Find widest sp in subs_v[1:], then widest hat in subs_v
        best = None
        for j in range(1, n_v):
            sp_lo, sp_hi = subs_v[j][0]
            if sp_hi > sp_lo:
                cand = (sp_hi - sp_lo, 1, j, sp_lo, sp_hi)
                if best is None or cand > best:
                    best = cand
        if best is None:
            for j in range(n_v):
                h_lo, h_hi = subs_v[j][1]
                if h_hi > h_lo:
                    cand = (h_hi - h_lo, 0, j, h_lo, h_hi)
                    if best is None or cand > best:
                        best = cand
        if best is None:
            return 0
        _, is_sp, j, lo, hi = best
        for rlo, rhi in split_range(lo, hi):
            nv = list(subs_v)
            sp, hat, fans = nv[j]
            if is_sp:
                nv[j] = ((rlo, rhi), hat, () if rlo != rhi else fans)
            else:
                nv[j] = (sp, (rlo, rhi), fans)
            nv = tuple(nv)
            k1 = (n_u, n_v, sgn, subs_u, nv)
            k2 = (n_u, n_v, sgn, v3b.mirror_subs_u(subs_u), v3b.mirror_subs_v(nv))
            canon = k1 if allow_chiral else min(k1, k2)
            if canon not in pair_idx_by_key:
                pid = len(cand_pairs)
                pair_idx_by_key[canon] = pid
                if allow_chiral or k1 == k2:
                    parts = [(f"W3B_{pid+1}", n_u, n_v, sgn, subs_u, nv)]
                else:
                    parts = [
                        (f"W3B_{pid+1}a", n_u, n_v, sgn, k1[3], k1[4]),
                        (f"W3B_{pid+1}b", n_u, n_v, sgn, k2[3], k2[4]),
                    ]
                cand_pairs.append(parts)
                added += 1
    return added


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--base-rules", required=True)
    parser.add_argument("--active", required=True)
    parser.add_argument("--out-rules", required=True)
    parser.add_argument("--work-cuts", required=True)
    parser.add_argument("--max-iters", type=int, default=15)
    parser.add_argument("--threads", type=int, default=10)
    parser.add_argument("--inner-degs", default="5,6,7,8")
    parser.add_argument("--generalize", action="store_true")
    parser.add_argument("--allow-chiral", action="store_true")
    args = parser.parse_args()

    scale_M, base_parts = v3b.load_rules_3b(args.base_rules, allow_chiral=args.allow_chiral)

    cand_pairs = []  # list of [p1] or [p1, p2] with unit sgn (+1 or -1)
    pair_idx_by_key = {}
    cur_weights = []  # weight (>=0) of each cand_pair in the LAST fast_compress_3b run

    all_leaves = []  # list of dicts: {"W": ..., "box": ..., "ub_base": int}
    seen_leaves = {}  # leaf_key -> index in all_leaves

    cur_rules_path = args.out_rules
    s3b.write_rules_3b(cur_rules_path, scale_M, base_parts)
    check_full = False

    for it in range(1, args.max_iters + 1):
        degs_arg = None if check_full else (args.inner_degs or None)
        sep = s3b.run_sep_3b(cur_rules_path, args.active, args.work_cuts, threads=args.threads, allow_chiral=args.allow_chiral, degs=degs_arg)
        tag_mode = "FULL" if degs_arg is None else f"d={degs_arg}"
        print(
            f"[it={it} {tag_mode}] parts={sep['parts']} active={sep['active_cfgs']} rc={sep['rc']} "
            f"violated={sep['violated']} tail_d0={sep['tail_d0']} lambda*={sep['lambda_star']} ({sep['elapsed_s']}s)",
            flush=True,
        )
        if sep["rc"] == 0 and sep["violated"] == 0 and (sep["tail_d0"] or 99) <= 30:
            if not check_full and degs_arg is not None:
                check_full = True
                continue
            print(f"CONVERGED at it={it}: C={sep['active_cfgs']}, R={sep['parts']}, tail_d0={sep['tail_d0']}")
            return 0
        check_full = False
        if sep["rc"] == 3:
            print("FAILED: Karp tail_d0 > 30!")
            return 3

        new_raw = [json.loads(l) for l in open(args.work_cuts) if l.strip()]
        assert new_raw, f"fast_compress_3b failed without cuts: {sep}"

        new_added = 0
        cands_added = 0
        refined_added = 0
        for r in new_raw:
            lk = leaf_key(r)
            W = v3b.Window3Ball(r["d"], [int(c) for c in r["link"]])
            link_set = set(W.link)
            box = {vc: set(rng) for vc, rng in r["vars"]}
            ub_base = int(r["ub"])
            hit_pids = []
            for pid, w_val in enumerate(cur_weights):
                if w_val <= 0:
                    continue
                so, ai = eval_rule_pair_on_leaf(W, link_set, box, cand_pairs[pid])
                ub_base += (so - ai) * w_val
                if ai > 0:
                    hit_pids.append(pid)

            if lk in seen_leaves:
                idx = seen_leaves[lk]
                if ub_base > all_leaves[idx]["ub_base"]:
                    all_leaves[idx]["ub_base"] = ub_base
            else:
                seen_leaves[lk] = len(all_leaves)
                all_leaves.append({"W": W, "link_set": link_set, "box": box, "ub_base": ub_base})
                new_added += 1
                for pid in hit_pids:
                    refined_added += refine_pair_on_subs_v(cand_pairs[pid], cand_pairs, pair_idx_by_key, allow_chiral=args.allow_chiral)
            cands_added += add_candidate_pairs_for_leaf(r, cand_pairs, pair_idx_by_key, allow_chiral=args.allow_chiral, generalize=args.generalize)

        P_n = len(cand_pairs)
        L_n = len(all_leaves)
        print(f"  leaves: +{new_added} (total {L_n}), cand_pairs: +{cands_added} +{refined_added}ref (total {P_n})", flush=True)

        # Solve fast L1-LP first (linprog)
        rows, cols, vals, lbs = [], [], [], []
        for li, lf in enumerate(all_leaves):
            W, link_set, box = lf["W"], lf["link_set"], lf["box"]
            for pid in range(P_n):
                so, ai = eval_rule_pair_on_leaf(W, link_set, box, cand_pairs[pid])
                coef = float(so - ai)
                if coef != 0.0:
                    rows.append(li)
                    cols.append(pid)
                    vals.append(coef)
            lbs.append(float(lf["ub_base"]))

        A_lp = csc_matrix((vals, (rows, cols)), shape=(L_n, P_n))
        c_lp = np.array([float(len(cand_pairs[pid])) for pid in range(P_n)])
        lp_res = linprog(c=c_lp, A_ub=-A_lp, b_ub=-np.array(lbs), bounds=(0, scale_M), method="highs")
        if not lp_res.success:
            print(f"LP INFEASIBLE/FAILED at it={it}: {lp_res.message}")
            return 2

        w_round = np.rint(lp_res.x).astype(int)
        if np.all(A_lp @ w_round >= np.array(lbs) - 1e-6):
            cur_weights = w_round.tolist()
            n_active_pairs = sum(1 for w in cur_weights if w > 0)
            print(f"  LP-round solved: active_pairs={n_active_pairs}", flush=True)
        else:
            # Solve integer MILP on LP support (or full if needed)
            supp = [pid for pid in range(P_n) if lp_res.x[pid] > 1e-6]
            s_map = {pid: idx for idx, pid in enumerate(supp)}
            S_n = len(supp)
            m_rows, m_cols, m_vals = [], [], []
            for r_i, c_i, v_i in zip(rows, cols, vals):
                if c_i in s_map:
                    m_rows.append(r_i)
                    m_cols.append(s_map[c_i])
                    m_vals.append(v_i)
            for idx in range(S_n):
                ri = L_n + idx
                m_rows.extend([ri, ri])
                m_cols.extend([idx, S_n + idx])
                m_vals.extend([1.0, -float(scale_M)])
            A_m = csc_matrix((m_vals, (m_rows, m_cols)), shape=(L_n + S_n, 2 * S_n))
            m_lbs = np.array(lbs + [-np.inf] * S_n)
            m_ubs = np.array([np.inf] * L_n + [0.0] * S_n)
            m_costs = np.zeros(2 * S_n)
            for idx, pid in enumerate(supp):
                m_costs[idx] = 0.001
                m_costs[S_n + idx] = float(len(cand_pairs[pid]))
            m_res = milp(
                c=m_costs,
                integrality=np.ones(2 * S_n, dtype=int),
                bounds=Bounds(0, np.concatenate([np.full(S_n, scale_M), np.ones(S_n)])),
                constraints=LinearConstraint(A_m, m_lbs, m_ubs),
                options={"mip_rel_gap": 0.05, "time_limit": 20.0},
            )
            if not m_res.success:
                print(f"Support MILP failed ({m_res.message}); using ceil(LP) fallback")
                cur_weights = [int(np.ceil(x - 1e-9)) for x in lp_res.x]
            else:
                cur_weights = [0] * P_n
                for idx, pid in enumerate(supp):
                    cur_weights[pid] = int(round(m_res.x[idx]))
            n_active_pairs = sum(1 for w in cur_weights if w > 0)
            print(f"  MILP solved (supp={S_n}): active_pairs={n_active_pairs}", flush=True)

        active_parts = list(base_parts)
        for pid, w_val in enumerate(cur_weights):
            if w_val > 0:
                for tag, n_u, n_v, sgn, subs_u, subs_v in cand_pairs[pid]:
                    active_parts.append((tag, n_u, n_v, sgn * w_val, subs_u, subs_v))
        print(f"  total_parts={len(active_parts)}", flush=True)
        s3b.write_rules_3b(cur_rules_path, scale_M, active_parts)

    print("Did not converge within max_iters")
    return 1


if __name__ == "__main__":
    sys.exit(main())
