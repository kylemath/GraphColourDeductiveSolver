#!/usr/bin/env python3
"""Uncapped High-R SCALE-420 Window3Ball (PARTS3B) Benders LP Synthesizer (v2).

Team B (@valley-sub586) architecture:
  1. SCALE 420 rational weights (divisible by 5, 6, 7, 10, 12, 60) with zero penalty on R.
  2. Full candidate menu:
     - d >= 9 leaves: pure 5-gram anti-rules (kills all B_3(0) sub-boxes at once and relaxes
       5-gram Karp slack) + spoke-local rot_w[i] anti-rules (surgical on tier-2 spokes).
     - d = 5..8 leaves: 0 -> w_i (9+) rerouting/cancellation rules + outgoing PARTS3B (0 -> w_i)
       + incoming PARTS3B anti-rules (w_i -> 0), both B_2(0)-clean and 3-ball outer-hat.
  3. Exact 2,500-row Karp CP <= cp_cap linear constraints inside the LP, with all n_v=0
     rules kept strictly spoke-local (nv <= 5 in solve_karp_potential -> <0.05s at R=8,000+).
  4. Three-stage separation:
     - Stage A: hot_sep_3b --words-file (<1s/iter on active hot words)
     - Stage B: hot_sep_3b --degs 5,6,7,8 (~12s scan for new small-degree words)
     - Stage C: UNMODIFIED engine/fast_compress_3b --mode sep across ALL d=5..17 (zero-cache!)
"""
import argparse
import collections
import itertools
import json
import os
import re
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, vstack

SUB_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"
BIN_3B = f"{ENGINE_DIR}/fast_compress_3b"
HOT_BIN = f"{SUB_DIR}/hot_sep_3b"
POOL_TXT = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"

sys.path.insert(0, ENGINE_DIR)
import verify_3ball as v3b  # noqa: E402

FULL = (5, 9)


def format_sub(sub):
    (sp_lo, sp_hi), (hat_lo, hat_hi), fans = sub
    toks = [str(sp_lo), str(sp_hi), str(hat_lo), str(hat_hi), str(len(fans))]
    for flo, fhi in fans:
        toks.extend([str(flo), str(fhi)])
    return " ".join(toks)


def write_rules_3b(path, scale_M, parts):
    lines = [f"SCALE {scale_M}", f"PARTS3B {len(parts)}"]
    for tag, n_u, n_v, w, subs_u, subs_v in parts:
        u_str = " ".join(format_sub(s) for s in subs_u)
        if n_v > 0:
            v_str = " ".join(format_sub(s) for s in subs_v)
            lines.append(f"{tag} {n_u} {n_v} {w} {u_str} {v_str}")
        else:
            lines.append(f"{tag} {n_u} 0 {w} {u_str}")
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")


def parse_sep_output(rc, stdout, stderr, dt):
    karp_line, done_line = "", ""
    deg_viol_map = {}
    for line in stdout.splitlines():
        if line.startswith("[KARP-3B]"):
            karp_line = line.strip()
        elif line.startswith("[DONE]"):
            done_line = line.strip()
        else:
            md = re.search(r"d=\s*(\d+)\s*\|\s*words=\s*(\d+)\s*\|\s*violated=\s*(\d+)", line)
            if md and int(md.group(3)) > 0:
                deg_viol_map[int(md.group(1))] = int(md.group(3))
    mk = re.search(r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(-?\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)", karp_line)
    mdone = re.search(r"violated=(\d+)\s+thin=(\d+)", done_line)
    return {
        "rc": rc,
        "elapsed_s": dt,
        "scale_M": int(mk.group(1)) if mk else None,
        "parts": int(mk.group(2)) if mk else None,
        "active_cfgs": int(mk.group(3)) if mk else None,
        "max_cp": int(mk.group(4)) if mk else None,
        "lambda_star": mk.group(5) if mk else None,
        "tail_d0": int(mk.group(6)) if mk else None,
        "violated": int(mdone.group(1)) if mdone else None,
        "deg_viol": deg_viol_map,
        "stdout": stdout,
        "stderr": stderr,
    }


def run_exact_3b(rules_path, active_path, cuts_out, threads=10, allow_chiral=False, degs=None):
    t0 = time.time()
    cmd = [BIN_3B, "--pool", POOL_TXT, "--rules", rules_path, "--active", active_path, "--mode", "sep", "--out", cuts_out, "--threads", str(threads)]
    if degs:
        cmd.extend(["--degs", degs])
    if allow_chiral:
        cmd.append("--allow-chiral")
    p = subprocess.run(cmd, capture_output=True, text=True)
    return parse_sep_output(p.returncode, p.stdout, p.stderr, round(time.time() - t0, 2))


def run_hot_3b(rules_path, active_path, cuts_out, words_file=None, degs=None, b2_cap=24, threads=10, allow_chiral=False):
    t0 = time.time()
    cmd = [HOT_BIN, "--pool", POOL_TXT, "--rules", rules_path, "--active", active_path, "--out", cuts_out, "--b2-cap", str(b2_cap), "--threads", str(threads)]
    if words_file:
        cmd.extend(["--words-file", words_file])
    elif degs:
        cmd.extend(["--degs", degs])
    if allow_chiral:
        cmd.append("--allow-chiral")
    p = subprocess.run(cmd, capture_output=True, text=True)
    return parse_sep_output(p.returncode, p.stdout, p.stderr, round(time.time() - t0, 2))


def load_or_compute_base_cp(scale_M, base_parts, cache_path):
    if os.path.exists(cache_path):
        data = json.load(open(cache_path))
        if data.get("scale_M") == scale_M and data.get("num_parts") == len(base_parts):
            return {tuple(map(int, k)): int(v) for k, v in data["cp"].items()}
    by_nu = collections.defaultdict(list)
    for p in base_parts:
        by_nu[p[1]].append(p)
    cp_map = {}
    for c in range(5, 9):
        for a in range(5, 10):
            for b in range(5, 10):
                for d in range(5, 10):
                    for e in range(5, 10):
                        W10 = v3b.Window3Ball(10, [a, b, c, d, e, 5, 5, 5, 5, 5])
                        pt, mt = v3b.build_ub_terms_3b(W10, by_nu)
                        pw2 = [t for t in pt if t[3] == 2]
                        mw2 = [t for t in mt if t[3] == 2]
                        cp_map[(a, b, c, d, e)] = v3b.maxsat_signed_3b(pw2, mw2)
    json.dump({"scale_M": scale_M, "num_parts": len(base_parts), "cp": {"".join(map(str, k)): v for k, v in cp_map.items()}}, open(cache_path, "w"))
    return cp_map


def extract_karp_clean_subs(W, h, anchor, box, sp_j_filter=None, hat_j23=True):
    """Spoke-local n_v=0 rule extraction: keeps solve_karp_potential nv <= 5!"""
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(S)

    def dom_v(v):
        kind, val = W.deg_info(v)
        if kind == "dec":
            return (val, val)
        if kind == "open" or val >= 300:
            return FULL
        s = box.get(val)
        return (min(s), max(s)) if s else FULL

    subs = []
    for j in range(n):
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        sp = dom_v(x) if (sp_j_filter is None or j in sp_j_filter) else FULL
        hat = dom_v(W.succ(x, xp)) if (hat_j23 and j in (2, 3)) else FULL
        subs.append((sp, hat, ()))
    return tuple(subs)


def extract_subs_filtered(W, h, anchor, box, max_vc=299, keep_hats=True, keep_fans=True):
    """Extract PARTS3B subs around hub h in W (for n_v in {5..8})."""
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(S)

    def dom_v(v):
        kind, val = W.deg_info(v)
        if kind == "dec":
            return (val, val)
        if kind == "open" or val > max_vc:
            return FULL
        s = box.get(val)
        return (min(s), max(s)) if s else FULL

    subs = []
    for j in range(n):
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        xn = S[(anchor + j + 1) % n]
        sp = dom_v(x)
        hat = dom_v(W.succ(x, xp)) if keep_hats else FULL
        fans = ()
        if keep_fans and sp[0] == sp[1] and 6 <= sp[0] <= 8:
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
                    fr = tuple(dom_v(fv) for fv in fvs)
                    if any(r != FULL for r in fr):
                        fans = fr
            elif max_vc >= 300:
                m = W.r2idx[x]
                m_prev = W.r2idx[W.r2prev[x]]
                if 1 <= xp <= W.d:
                    fvs = [W.t_var_vertex(m_prev)] + [W.f_var_vertex(m, fi - 1) for fi in range(1, nf)]
                elif 1 <= xn <= W.d:
                    fvs = [W.f_var_vertex(m, fi) for fi in range(nf - 1)] + [W.t_var_vertex(m)]
                else:
                    fvs = [W.f_var_vertex(m, fi) for fi in range(nf)]
                fr = tuple(dom_v(fv) for fv in fvs)
                if any(r != FULL for r in fr):
                    fans = fr
        subs.append((sp, hat, fans))
    return tuple(subs)


def score_spoke_cost(W, i, box, scale_M, base_by_nu, ub_cache):
    L = W.link[i]
    if L > 8:
        return 0.35
    rw = W.rot_w[i]
    doms = []
    for v in rw:
        k, val = W.deg_info(v)
        if k == "dec":
            doms.append([val])
        elif k == "var":
            doms.append(sorted(box.get(val, {5, 6, 7, 8, 9})))
        else:
            return 3.0
    dom_key = ("SPOKE_COST", L, tuple(tuple(dl) for dl in doms))
    if dom_key in ub_cache:
        return ub_cache[dom_key]
    prod = 1
    for dl in doms:
        prod *= len(dl)
    if prod > 64:
        ub_cache[dom_key] = 1.5 + 0.3 * L
        return ub_cache[dom_key]
    ubs_min, ubs_max = [], []
    for lw in itertools.product(*doms):
        ck = (L, lw)
        if ck not in ub_cache:
            Ww = v3b.Window3Ball(L, list(lw))
            pt, mt = v3b.build_ub_terms_3b(Ww, base_by_nu)
            # Exact O(1) lower bound across all 2-ring completions of w_i:
            lb_w = scale_M * (6 - L) + sum(wt for cs, _, wt, _ in pt if not cs) - sum(wt for _, _, wt, _ in mt)
            vset = {c for cs, _, _, _ in (pt + mt) for c, _, _ in cs}
            if len(vset) <= 6:
                ub_w = scale_M * (6 - L) + v3b.maxsat_signed_3b(pt, mt)
            else:
                ub_w = scale_M * (6 - L) + sum(wt for _, _, wt, _ in pt) - sum(wt for cs, _, wt, _ in mt if not cs)
            ub_cache[ck] = (lb_w, ub_w)
        lb_w, ub_w = ub_cache[ck]
        ubs_min.append(lb_w)
        ubs_max.append(ub_w)
    mn, mx = min(ubs_min), max(ubs_max)
    if mn > 0:
        res_c = 0.001  # Exact Tier 2: lb_w > 0 on ALL 2-rings -> 100% killed by active configs!
    elif mx < 0:
        res_c = max(0.03, 0.40 - float(-mx) / float(scale_M))  # Exact Tier 1: raw negative slack!
    else:
        res_c = 1.5 + float(max(0, mx)) / float(scale_M)
    ub_cache[dom_key] = res_c
    return res_c


def eval_pair_on_leaf(W, link_set, box, pair_parts):
    """Fast pre-filtered evaluation of (sure_out, alive_in) on (W, box)."""
    d = W.d
    link = W.link
    sure_out = 0
    alive_in = 0
    for p in pair_parts:
        _, n_u, n_v, sgn, su, _ = p
        if d != n_u and n_u not in link_set:
            continue
        if n_v > 0 and d != n_v and n_v not in link_set:
            continue
        sp1_lo, sp1_hi = su[1][0]
        sp2_lo, sp2_hi = su[2][0]
        sp3_lo, sp3_hi = su[3][0]

        # Outgoing 0 -> w_i
        if 5 <= d <= 8 and d == n_u and (n_v == 0 or n_v in link_set):
            for i in range(d):
                wi = link[i]
                if n_v > 0 and wi != n_v:
                    continue
                if not (sp2_lo <= wi <= sp2_hi):
                    continue
                if not (sp1_lo <= link[(i - 1) % d] <= sp1_hi):
                    continue
                if not (sp3_lo <= link[(i + 1) % d] <= sp3_hi):
                    continue
                res = v3b.fit_edge_rule_3b(W, 0, (i - 2) % d, 1 + i, 0, p)
                if res is not None:
                    cs = res[0]
                    if sgn > 0:
                        if all(all(lo <= v <= hi for v in box.get(vc, {5, 6, 7, 8, 9})) for vc, lo, hi in cs):
                            sure_out += 1
                    else:
                        if all(any(lo <= v <= hi for v in box.get(vc, {5, 6, 7, 8, 9})) for vc, lo, hi in cs):
                            alive_in += 1

        # Incoming w_i -> 0
        d_clamped = min(d, 9)
        if n_u in link_set and (n_v == 0 or d == n_v) and (sp2_lo <= d_clamped <= sp2_hi):
            h2_lo, h2_hi = su[2][1]
            h3_lo, h3_hi = su[3][1]
            for i in range(d):
                L = link[i]
                if L != n_u:
                    continue
                # Around w_i (anchor L-2): j=1 is w_{i+1}, j=3 is w_{i-1}, j=2.hat is w_{i+2}, j=3.hat is w_{i-2}
                if not (sp1_lo <= link[(i + 1) % d] <= sp1_hi):
                    continue
                if not (sp3_lo <= link[(i - 1) % d] <= sp3_hi):
                    continue
                if not (h2_lo <= link[(i + 2) % d] <= h2_hi):
                    continue
                if not (h3_lo <= link[(i - 2) % d] <= h3_hi):
                    continue
                res = v3b.fit_edge_rule_3b(W, 1 + i, L - 2, 0, i, p)
                if res is not None:
                    cs = res[0]
                    if sgn > 0:
                        if all(any(lo <= v <= hi for v in box.get(vc, {5, 6, 7, 8, 9})) for vc, lo, hi in cs):
                            alive_in += 1
                    else:
                        if all(all(lo <= v <= hi for v in box.get(vc, {5, 6, 7, 8, 9})) for vc, lo, hi in cs):
                            sure_out += 1
    return sure_out, alive_in


def compute_karp_entries_for_pair(pid, parts, w10_cache, karp_row_index):
    """Return sparse entries (row_idx, pid, coef) for the 2,500-row Karp CP <= cp_cap matrix."""
    out = []
    p0 = parts[0]
    if p0[2] != 0:
        return out  # n_v in {5..8} never fires on d >= 9 (W10)
    c = p0[1]
    sgn = p0[3]
    # Collect candidate (a, b, d, e) matching ANY part in the pair
    cand_abde = set()
    for p in parts:
        su = p[4]
        if not (su[2][0][0] <= 9 <= su[2][0][1]):
            continue
        d_lo, d_hi = su[1][0]
        e_lo, e_hi = su[2][1]
        b_lo, b_hi = su[3][0]
        a_lo, a_hi = su[3][1]
        for a in range(max(5, a_lo), min(9, a_hi) + 1):
            for b in range(max(5, b_lo), min(9, b_hi) + 1):
                for d in range(max(5, d_lo), min(9, d_hi) + 1):
                    for e in range(max(5, e_lo), min(9, e_hi) + 1):
                        cand_abde.add((a, b, d, e))
    for a, b, d, e in cand_abde:
        key = (a, b, c, d, e)
        if key not in w10_cache:
            w10_cache[key] = v3b.Window3Ball(10, [a, b, c, d, e, 5, 5, 5, 5, 5])
        W10 = w10_cache[key]
        coef = 0.0
        for p in parts:
            res = v3b.fit_edge_rule_3b(W10, 3, c - 2, 0, 2, p)
            if res is not None:
                if sgn > 0:
                    coef += 1.0
                elif len(res[0]) == 0:
                    # Pure 5-gram unconditional anti-rule reduces CP[a,b,c,d,e] unconditionally!
                    coef -= 1.0
        if coef != 0.0:
            out.append((karp_row_index[key], pid, coef))
    return out


def register_pair(
    n_u, n_v, sgn, subs_u, subs_v, cost,
    cand_pairs, pair_costs, pair_idx_by_key,
    karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index,
    allow_chiral=False,
):
    if n_v > 0:
        if not (subs_u[2][0][0] <= n_v <= subs_u[2][0][1]):
            return 0
        if not (subs_v[0][0][0] <= n_u <= subs_v[0][0][1]):
            return 0
    k1 = (n_u, n_v, sgn, subs_u, subs_v)
    k2 = (n_u, n_v, sgn, v3b.mirror_subs_u(subs_u), v3b.mirror_subs_v(subs_v))
    canon = k1 if allow_chiral else min(k1, k2)
    if canon in pair_idx_by_key:
        pid = pair_idx_by_key[canon]
        if cost < pair_costs[pid]:
            pair_costs[pid] = cost
        return 0
    pid = len(cand_pairs)
    pair_idx_by_key[canon] = pid
    if allow_chiral or k1 == k2:
        parts = [(f"V3B_{pid+1}", n_u, n_v, sgn, subs_u, subs_v)]
    else:
        parts = [
            (f"V3B_{pid+1}a", n_u, n_v, sgn, k1[3], k1[4]),
            (f"V3B_{pid+1}b", n_u, n_v, sgn, k2[3], k2[4]),
        ]
    cand_pairs.append(parts)
    pair_costs.append(cost)
    for r_i, c_i, v_i in compute_karp_entries_for_pair(pid, parts, w10_cache, karp_row_index):
        karp_rows.append(r_i)
        karp_cols.append(c_i)
        karp_vals.append(v_i)
    return 1


def add_candidates_for_leaf(
    W, box, cand_pairs, pair_costs, pair_idx_by_key,
    karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index,
    scale_M, base_by_nu, ub_cache, allow_chiral=False,
):
    d = W.d
    added = 0
    reg_args = (cand_pairs, pair_costs, pair_idx_by_key, karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index, allow_chiral)

    if d >= 9:
        for i in range(d):
            L = W.link[i]
            if L > 8:
                continue
            sp_cost = score_spoke_cost(W, i, box, scale_M, base_by_nu, ub_cache)
            # A0: B_2(0)-gated (hats + fans, zero 3rd-ring vars) -> minimal d=5..8 collateral!
            su_b2f = extract_subs_filtered(W, 1 + i, (L - 2) % L, box, max_vc=299, keep_hats=True, keep_fans=True)
            added += register_pair(L, 0, -1, su_b2f, (), sp_cost, *reg_args)
            # A0b: 3-ball outer hats+fans (max_vc=399, still zero 400+ blowup) -> surgical fallback!
            su_399f = extract_subs_filtered(W, 1 + i, (L - 2) % L, box, max_vc=399, keep_hats=True, keep_fans=True)
            added += register_pair(L, 0, -1, su_399f, (), sp_cost + 0.03, *reg_args)
            # A2: Spoke-local rot_w[i] anti-rule (no fans)
            su_rot = extract_karp_clean_subs(W, 1 + i, (L - 2) % L, box, sp_j_filter=None, hat_j23=True)
            added += register_pair(L, 0, -1, su_rot, (), sp_cost + 0.25, *reg_args)
            # A1: Pure 5-gram anti-rule (high cost fallback: only used when Karp slack needed)
            su_5g = extract_karp_clean_subs(W, 1 + i, (L - 2) % L, box, sp_j_filter={1, 2, 3}, hat_j23=True)
            added += register_pair(L, 0, -1, su_5g, (), 5.0 + sp_cost, *reg_args)
    else:
        for i in range(d):
            L = W.link[i]
            if L == 9:
                # Outgoing 0 -> w_i (9+) rerouting / selective cancellation rule (bounded by exact Karp LP!)
                p_cost = 0.35 if d >= 6 else 0.55
                su_9h = extract_karp_clean_subs(W, 0, (i - 2) % d, box, sp_j_filter=None, hat_j23=True)
                added += register_pair(d, 0, 1, su_9h, (), p_cost, *reg_args)
                su_9l = extract_karp_clean_subs(W, 0, (i - 2) % d, box, sp_j_filter=None, hat_j23=False)
                added += register_pair(d, 0, 1, su_9l, (), p_cost + 0.25, *reg_args)
            else:
                sp_cost = score_spoke_cost(W, i, box, scale_M, base_by_nu, ub_cache)
                # 1) Outgoing PARTS3B push 0 -> w_i (n_u=d, n_v=L, sgn=+1)
                su_299 = extract_subs_filtered(W, 0, (i - 2) % d, box, max_vc=299, keep_hats=True, keep_fans=True)
                sv_299 = extract_subs_filtered(W, 1 + i, 0, box, max_vc=299, keep_hats=True, keep_fans=True)
                added += register_pair(d, L, 1, su_299, sv_299, sp_cost, *reg_args)
                su_nf = extract_subs_filtered(W, 0, (i - 2) % d, box, max_vc=299, keep_hats=True, keep_fans=False)
                sv_nf = extract_subs_filtered(W, 1 + i, 0, box, max_vc=299, keep_hats=True, keep_fans=False)
                added += register_pair(d, L, 1, su_nf, sv_nf, sp_cost + 0.05, *reg_args)
                # 2) Incoming PARTS3B anti-rule w_i -> 0 (n_u=L, n_v=d, sgn=-1)
                su_i299 = extract_subs_filtered(W, 1 + i, (L - 2) % L, box, max_vc=299, keep_hats=True, keep_fans=True)
                sv_i299 = extract_subs_filtered(W, 0, i, box, max_vc=299, keep_hats=True, keep_fans=True)
                added += register_pair(L, d, -1, su_i299, sv_i299, sp_cost + 0.08, *reg_args)
    return added


def solve_master_lp(
    L_n, P_n, mat_rows, mat_cols, mat_vals, lbs, pair_costs,
    karp_rows, karp_cols, karp_vals, base_cp_vec, cp_cap, max_w, scale_M,
):
    A_leaf = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, P_n))
    K_n = len(base_cp_vec)
    A_karp = csc_matrix((karp_vals, (karp_rows, karp_cols)), shape=(K_n, P_n))
    b_karp = float(cp_cap) - base_cp_vec

    A_ub = vstack([-A_leaf, A_karp], format="csc")
    b_ub = np.concatenate([-lbs, b_karp])
    c_lp = np.array(pair_costs, dtype=float)

    lp_res = linprog(c=c_lp, A_ub=A_ub, b_ub=b_ub, bounds=(0, max_w), method="highs")
    if not lp_res.success:
        # Retry with cp_cap = 271 (tail_d0 <= 17) and full scale_M weight bound
        b_karp_17 = 271.0 - base_cp_vec
        b_ub_17 = np.concatenate([-lbs, b_karp_17])
        lp_res = linprog(c=c_lp, A_ub=A_ub, b_ub=b_ub_17, bounds=(0, scale_M), method="highs")
        if not lp_res.success:
            return None, lp_res
        cp_cap_used = 271.0
    else:
        cp_cap_used = float(cp_cap)

    w_int = np.rint(lp_res.x).astype(int)
    leaf_ok = np.max(lbs - (A_leaf @ w_int)) <= 1e-6
    karp_ok = np.max((A_karp @ w_int) - (cp_cap_used - base_cp_vec)) <= 1e-6
    if not (leaf_ok and karp_ok):
        w_ceil = np.ceil(lp_res.x - 1e-7).astype(int)
        if np.max(lbs - (A_leaf @ w_ceil)) <= 1e-6 and np.max((A_karp @ w_ceil) - (cp_cap_used - base_cp_vec)) <= 1e-6:
            w_int = w_ceil
        else:
            # Solve fast integer rounding on active LP support only
            supp = [pid for pid in range(P_n) if lp_res.x[pid] > 1e-7]
            s_map = {pid: k for k, pid in enumerate(supp)}
            sr, sc, sv = [], [], []
            for r_i, c_i, v_i in zip(mat_rows, mat_cols, mat_vals):
                if c_i in s_map:
                    sr.append(r_i)
                    sc.append(s_map[c_i])
                    sv.append(v_i)
            A_s = csc_matrix((sv, (sr, sc)), shape=(L_n, len(supp)))
            kr_r, kr_c, kr_v = [], [], []
            for r_i, c_i, v_i in zip(karp_rows, karp_cols, karp_vals):
                if c_i in s_map:
                    kr_r.append(r_i)
                    kr_c.append(s_map[c_i])
                    kr_v.append(v_i)
            K_s = csc_matrix((kr_v, (kr_r, kr_c)), shape=(K_n, len(supp)))
            c_s = np.array([pair_costs[pid] for pid in supp])
            constraints = [
                LinearConstraint(A_s, lbs, np.full(L_n, np.inf)),
                LinearConstraint(K_s, np.full(K_n, -np.inf), cp_cap_used - base_cp_vec),
            ]
            m_res = milp(
                c=c_s,
                integrality=np.ones(len(supp), dtype=int),
                bounds=Bounds(0, scale_M),
                constraints=constraints,
                options={"mip_rel_gap": 0.01, "time_limit": 15.0},
            )
            if m_res.success:
                w_int = np.zeros(P_n, dtype=int)
                for k, pid in enumerate(supp):
                    w_int[pid] = int(round(m_res.x[k]))
            else:
                w_int = w_ceil
    return w_int, lp_res


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--base-rules", default="/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt")
    parser.add_argument("--target-scale", type=int, default=420)
    parser.add_argument("--active", required=True)
    parser.add_argument("--out-rules", required=True)
    parser.add_argument("--work-cuts", required=True)
    parser.add_argument("--seed-hot-words", default="", help="Optional initial hot words file")
    parser.add_argument("--max-iters", type=int, default=60)
    parser.add_argument("--b2-cap", type=int, default=24)
    parser.add_argument("--cp-cap", type=int, default=252)
    parser.add_argument("--max-rule-weight", type=int, default=168)
    parser.add_argument("--threads", type=int, default=10)
    parser.add_argument("--allow-chiral", action="store_true")
    args = parser.parse_args()

    t_global = time.time()
    orig_M, orig_parts = v3b.load_rules_3b(args.base_rules, allow_chiral=args.allow_chiral)
    assert args.target_scale % orig_M == 0
    mult = args.target_scale // orig_M
    scale_M = args.target_scale
    base_parts = [(tag, nu, nv, w * mult, su, sv) for (tag, nu, nv, w, su, sv) in orig_parts]

    base_by_nu = collections.defaultdict(list)
    for p in base_parts:
        base_by_nu[p[1]].append(p)
    ub_cache = {}

    cp_cache_path = f"{SUB_DIR}/base_cp_s{scale_M}.json"
    base_cp_map = load_or_compute_base_cp(scale_M, base_parts, cp_cache_path)
    karp_keys = sorted(base_cp_map.keys())
    karp_row_index = {k: idx for idx, k in enumerate(karp_keys)}
    base_cp_vec = np.array([float(base_cp_map[k]) for k in karp_keys], dtype=float)
    w10_cache = {}

    cand_pairs = []
    pair_costs = []
    pair_idx_by_key = {}
    karp_rows, karp_cols, karp_vals = [], [], []
    cur_weights = []

    all_leaves = []
    seen_leaves = {}
    mat_rows, mat_cols, mat_vals = [], [], []
    computed_li_up_to = []

    hot_words = set()
    if args.seed_hot_words and os.path.exists(args.seed_hot_words):
        for line in open(args.seed_hot_words):
            toks = line.split()
            if len(toks) == 2:
                hot_words.add((int(toks[0]), toks[1]))

    hot_words_path = args.work_cuts + ".hot_words.txt"
    write_rules_3b(args.out_rules, scale_M, base_parts)

    need_initial_scan = len(hot_words) == 0

    for it in range(1, args.max_iters + 1):
        # Stage selection:
        #   - If need_initial_scan: run hot_sep_3b --degs 5,6,7,8,9,10
        #   - Else run Stage A: hot_sep_3b --words-file (<1s!)
        #   - If Stage A hits 0 violations -> Stage B: hot_sep_3b --degs 5,6,7,8 (~12s)
        #   - If Stage B hits 0 violations -> Stage C: UNMODIFIED fast_compress_3b --mode sep (ALL d=5..17!)
        if need_initial_scan:
            sep = run_hot_3b(args.out_rules, args.active, args.work_cuts, degs="5,6,7,8,9,10,11", b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral)
            stage_tag = "INIT(5..11)"
            need_initial_scan = False
        else:
            with open(hot_words_path, "w") as fw:
                for wd, wl in sorted(hot_words):
                    fw.write(f"{wd} {wl}\n")
            sep = run_hot_3b(args.out_rules, args.active, args.work_cuts, words_file=hot_words_path, b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral)
            stage_tag = f"HOT({len(hot_words)}w)"

            if sep["rc"] == 0 and sep["violated"] == 0:
                print(f"[it={it:02d} {stage_tag}] PASS (0 viol in {sep['elapsed_s']}s) -> checking Stage B (d=5..8)...", flush=True)
                sep = run_exact_3b(args.out_rules, args.active, args.work_cuts, threads=args.threads, allow_chiral=args.allow_chiral, degs="5,6,7,8")
                stage_tag = "SCAN(5..8)"

                if sep["rc"] == 0 and sep["violated"] == 0:
                    print(f"[it={it:02d} {stage_tag}] PASS (0 viol in {sep['elapsed_s']}s) -> checking Stage C (EXACT UNMODIFIED fast_compress_3b d=5..17)...", flush=True)
                    sep = run_exact_3b(args.out_rules, args.active, args.work_cuts, threads=args.threads, allow_chiral=args.allow_chiral, degs=None)
                    stage_tag = "EXACT_FULL(5..17)"
                    if sep["rc"] == 0 and sep["violated"] == 0 and (sep["tail_d0"] or 99) <= 17:
                        tot_dt = round(time.time() - t_global, 2)
                        print(
                            f"=== CONVERGED STRICT SOUNDNESS: C={sep['active_cfgs']}, R={sep['parts']}, "
                            f"SCALE={scale_M}, max_cp={sep['max_cp']}, lambda*={sep['lambda_star']}, "
                            f"tail_d0={sep['tail_d0']} in {tot_dt}s ===",
                            flush=True,
                        )
                        return 0
                    # If Stage C found new d>=9 words, re-expand them via hot_sep_3b so we get clean B_2(0) boxes!
                    raw_c = [json.loads(l) for l in open(args.work_cuts) if l.strip()]
                    new_w = {(r["d"], r["link"]) for r in raw_c}
                    hot_words |= new_w
                    if any(d >= 9 for d, _ in new_w):
                        new_w_path = args.work_cuts + ".new_w.txt"
                        with open(new_w_path, "w") as fw:
                            for wd, wl in sorted(new_w):
                                fw.write(f"{wd} {wl}\n")
                        sep = run_hot_3b(args.out_rules, args.active, args.work_cuts, words_file=new_w_path, b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral)
                        stage_tag = f"EXACT_EXPAND({len(new_w)}w)"

        print(
            f"[it={it:02d} {stage_tag}] C={sep['active_cfgs']} R={sep['parts']} rc={sep['rc']} "
            f"viol={sep['violated']} deg_viol={sep['deg_viol']} max_cp={sep['max_cp']} tail_d0={sep['tail_d0']} ({sep['elapsed_s']}s)",
            flush=True,
        )
        if sep["rc"] == 3 or (sep["tail_d0"] or 99) > 17:
            print(f"FAIL: Karp tail_d0={sep['tail_d0']} > 17!", flush=True)
            return 3

        raw_cuts = [json.loads(l) for l in open(args.work_cuts) if l.strip()]
        assert raw_cuts, f"Separator failed without cuts: {sep}"

        if it == 1 and args.seed_hot_words:
            # Prune seeded superset down to the words that actually violated on base_parts!
            hot_words = {(r["d"], r["link"]) for r in raw_cuts}

        best_by_proj = {}
        for r in raw_cuts:
            hot_words.add((r["d"], r["link"]))
            vc_lim = 300 if r["d"] >= 9 else 400
            pk = (r["d"], r["link"], tuple((vc, tuple(rng)) for vc, rng in r["vars"] if vc < vc_lim))
            if pk not in best_by_proj or int(r["ub"]) > int(best_by_proj[pk]["ub"]):
                best_by_proj[pk] = r
        dedup_cuts = list(best_by_proj.values())

        t_mat0 = time.time()
        new_leaves = 0
        new_cands = 0
        for r in dedup_cuts:
            d = r["d"]
            lk = (d, r["link"], tuple((vc, tuple(rng)) for vc, rng in r["vars"]))
            W = v3b.Window3Ball(d, [int(c) for c in r["link"]])
            link_set = set(W.link)
            box = {vc: set(rng) for vc, rng in r["vars"]}
            ub_base = int(r["ub"])
            for pid, w_val in enumerate(cur_weights):
                if w_val <= 0:
                    continue
                so, ai = eval_pair_on_leaf(W, link_set, box, cand_pairs[pid])
                ub_base += (so - ai) * w_val

            if lk in seen_leaves:
                idx = seen_leaves[lk]
                if ub_base > all_leaves[idx]["ub_base"]:
                    all_leaves[idx]["ub_base"] = ub_base
            else:
                seen_leaves[lk] = len(all_leaves)
                all_leaves.append({"W": W, "link_set": link_set, "box": box, "ub_base": ub_base})
                computed_li_up_to.append(0)
                new_leaves += 1
            new_cands += add_candidates_for_leaf(
                W, box, cand_pairs, pair_costs, pair_idx_by_key,
                karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index,
                scale_M, base_by_nu, ub_cache, allow_chiral=args.allow_chiral,
            )

        L_n = len(all_leaves)
        P_n = len(cand_pairs)
        # Index cand_pairs by (nu, nv) so we only evaluate compatible (leaf, pair) pairs!
        if not hasattr(main, "_pids_by_nuv"):
            main._pids_by_nuv = collections.defaultdict(list)
            main._indexed_P = 0
        for pid in range(main._indexed_P, P_n):
            p0 = cand_pairs[pid][0]
            main._pids_by_nuv[(p0[1], p0[2])].append(pid)
        main._indexed_P = P_n

        for li in range(L_n):
            start_p = computed_li_up_to[li]
            if start_p < P_n:
                lf = all_leaves[li]
                W, link_set, box = lf["W"], lf["link_set"], lf["box"]
                d_w = W.d
                # Compatible (nu, nv) keys for this leaf:
                compat_keys = set()
                if 5 <= d_w <= 8:
                    compat_keys.add((d_w, 0))
                    for lv in link_set:
                        if lv <= 8:
                            compat_keys.add((d_w, lv))
                            compat_keys.add((lv, d_w))
                for lv in link_set:
                    if lv <= 8:
                        compat_keys.add((lv, 0))
                for key in compat_keys:
                    pids = main._pids_by_nuv.get(key)
                    if not pids:
                        continue
                    # Binary search or scan from start_p
                    idx_s = 0 if start_p == 0 else __import__("bisect").bisect_left(pids, start_p)
                    for k_p in range(idx_s, len(pids)):
                        pid = pids[k_p]
                        so, ai = eval_pair_on_leaf(W, link_set, box, cand_pairs[pid])
                        coef = float(so - ai)
                        if coef != 0.0:
                            mat_rows.append(li)
                            mat_cols.append(pid)
                            mat_vals.append(coef)
                computed_li_up_to[li] = P_n
        dt_mat = round(time.time() - t_mat0, 2)

        t_lp0 = time.time()
        lbs = np.array([float(lf["ub_base"]) for lf in all_leaves])
        w_int, lp_res = solve_master_lp(
            L_n, P_n, mat_rows, mat_cols, mat_vals, lbs, pair_costs,
            karp_rows, karp_cols, karp_vals, base_cp_vec, args.cp_cap, args.max_rule_weight, scale_M,
        )
        dt_lp = round(time.time() - t_lp0, 2)
        if w_int is None:
            print(f"  [!!] EXACT LP INFEASIBILITY WITNESS AT it={it}: {lp_res.message}", flush=True)
            return 2

        cur_weights = w_int.tolist()
        active_parts = list(base_parts)
        for pid, w_val in enumerate(cur_weights):
            if w_val > 0:
                for tag, nu, nv, sgn, su, sv in cand_pairs[pid]:
                    active_parts.append((tag, nu, nv, sgn * w_val, su, sv))
        n_act_pairs = sum(1 for w in cur_weights if w > 0)
        print(
            f"  +leaves={new_leaves} (tot={L_n}), +cands={new_cands} (tot={P_n}) [mat={dt_mat}s, lp={dt_lp}s] "
            f"-> active_pairs={n_act_pairs}, R={len(active_parts)}",
            flush=True,
        )
        write_rules_3b(args.out_rules, scale_M, active_parts)

    print("Did not converge within max_iters", flush=True)
    return 1


if __name__ == "__main__":
    sys.exit(main())
