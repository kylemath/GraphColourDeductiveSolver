#!/usr/bin/env python3
"""Deep-East Ultra-High-R Window3Ball (PARTS3B) Benders Synthesizer & Farkas Prover.

Team B — B3 (@valley-pure529) key mathematical upgrades over baseline Benders:
  1. Exact Point-Witness LP Rows (zero coarse-box lock-in):
     By classes_of() in fast_compress_3b.cpp, every non-singleton equivalence class
     contains 9, and no active configuration req ever tests deg == 9. Mapping each
     violated leaf to pt[vc] = cls[0] if len(cls)==1 else 9 gives an exact active-
     avoiding concrete realization with identical ub and binary {0,1} rule firing,
     unlocking arbitrary multi-spoke micro-splitting (R = 1,200 .. 8,000+ uncapped).
  2. Multi-Spoke Closed-B_2 (n_v=0, hat_j1234) & Zero-300+ PARTS3B Rules:
     - At d >= 9: spoke-local rot_w[i] + hat_j23 AND adjacent-spoke 2-ring coupling
       hat_j1234 (j in {1, 2, 3, 4 % L}), keeping solve_karp_potential nv <= 7 (<0.15s)
       while coupling 3 consecutive spokes in B_2(0)!
     - At d = 5..8: Closed-B_2 outgoing/incoming PARTS3B rules (zero >=300 vars at BOTH
       endpoints) + point micro-splits + 0 -> 9+ hat_j1234 reroutes + max_vc=299 fallback.
  3. Lazy Exact Point-Karp Separation:
     Evaluates CP(a,b,c,d,e, pt_w10) linearly at concrete W10 realizations pt_w10 so
     disjoint micro-splits never falsely sum and spoke-local anti-rules cancel pushes
     on matching branches.
  4. Exact Farkas Obstruction Certificate Extraction:
     Whenever a candidate bank C is infeasible (even at unbounded weights and relaxed
     Karp tail_d0 <= 30 or pure finite-degree d=5..10), extracts a minimal sparse
     Farkas dual vector y >= 0 over concrete active-avoiding realizations.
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

PURE_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529"
SUB_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"
BIN_3B = f"{ENGINE_DIR}/fast_compress_3b"
CACHED_BIN = f"{PURE_DIR}/cached_sep_3b"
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
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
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
    mk = re.search(
        r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(-?\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)",
        karp_line,
    )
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


def run_cached_sep(
    rules_path, active_path, cuts_out, emb_cache, cand_pool,
    words_file=None, degs=None, b2_cap=24, threads=6, allow_chiral=False,
):
    t0 = time.time()
    cmd = [
        CACHED_BIN,
        "--pool", POOL_TXT,
        "--rules", rules_path,
        "--active", active_path,
        "--cand-pool", cand_pool,
        "--cache", emb_cache,
        "--out", cuts_out,
        "--b2-cap", str(b2_cap),
        "--threads", str(threads),
    ]
    if words_file:
        cmd.extend(["--words-file", words_file])
    elif degs:
        cmd.extend(["--degs", degs])
    if allow_chiral:
        cmd.append("--allow-chiral")
    p = subprocess.run(cmd, capture_output=True, text=True)
    return parse_sep_output(p.returncode, p.stdout, p.stderr, round(time.time() - t0, 2))


def run_exact_3b(rules_path, active_path, cuts_out, threads=6, allow_chiral=False, degs=None):
    t0 = time.time()
    cmd = [
        BIN_3B,
        "--pool", POOL_TXT,
        "--rules", rules_path,
        "--active", active_path,
        "--mode", "sep",
        "--out", cuts_out,
        "--threads", str(threads),
    ]
    if degs:
        cmd.extend(["--degs", degs])
    if allow_chiral:
        cmd.append("--allow-chiral")
    p = subprocess.run(cmd, capture_output=True, text=True)
    return parse_sep_output(p.returncode, p.stdout, p.stderr, round(time.time() - t0, 2))


def compute_base_ub_at_pt(W, pt, scale_M, base_by_nu, w_terms_cache):
    wkey = (W.d, tuple(W.link))
    if wkey not in w_terms_cache:
        w_terms_cache[wkey] = v3b.build_ub_terms_3b(W, base_by_nu)
    plus_t, minus_t = w_terms_cache[wkey]
    val = scale_M * (6 - W.d)
    for cs, _, wt, _ in plus_t:
        if all(lo <= pt.get(vc, 9) <= hi for vc, lo, hi in cs):
            val += wt
    for cs, _, wt, _ in minus_t:
        if all(lo <= pt.get(vc, 9) <= hi for vc, lo, hi in cs):
            val -= wt
    return val


def extract_nv0_subs(W, h, anchor, dom_map, sp_j_filter=None, hat_j_set=(2, 3)):
    """Extract n_v=0 subs around h (either hat_j23 or multi-spoke hat_j1234)."""
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(S)

    def dom_v(v):
        kind, val = W.deg_info(v)
        if kind == "dec":
            return (val, val)
        if kind == "open" or val >= 300:
            return FULL
        s = dom_map.get(val)
        return (min(s), max(s)) if s else FULL

    subs = []
    for j in range(n):
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        sp = dom_v(x) if (sp_j_filter is None or j in sp_j_filter) else FULL
        hat = dom_v(W.succ(x, xp)) if (j in hat_j_set) else FULL
        subs.append((sp, hat, ()))
    return tuple(subs)


def extract_closed_b2_subs(W, h, anchor, dom_map, is_u_side=True, keep_fans=True):
    """Extract 100% Closed-B_2 (zero >=300 at BOTH endpoints, mirror-invariant) PARTS3B subs."""
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(S)
    hat_set = {1, 2, 3, 4 % n} if is_u_side else {0, 1, 2, n - 1}
    fan_set = {1, 2, 3} if is_u_side else {0, 1, n - 1}

    def dom_v(v):
        kind, val = W.deg_info(v)
        if kind == "dec":
            return (val, val)
        if kind == "open" or val >= 300:
            return FULL
        s = dom_map.get(val)
        return (min(s), max(s)) if s else FULL

    subs = []
    for j in range(n):
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        xn = S[(anchor + j + 1) % n]
        sp = dom_v(x)
        hat = dom_v(W.succ(x, xp)) if (j in hat_set) else FULL
        fans = ()
        if keep_fans and (j in fan_set) and sp[0] == sp[1] and 6 <= sp[0] <= 8:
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
        subs.append((sp, hat, fans))
    return tuple(subs)


def extract_b2_299_subs(W, h, anchor, dom_map, keep_fans=False):
    """Fallback max_vc=299 subs around hub h in W."""
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(S)

    def dom_v(v):
        kind, val = W.deg_info(v)
        if kind == "dec":
            return (val, val)
        if kind == "open" or val > 299:
            return FULL
        s = dom_map.get(val)
        return (min(s), max(s)) if s else FULL

    subs = []
    for j in range(n):
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        xn = S[(anchor + j + 1) % n]
        sp = dom_v(x)
        hat = dom_v(W.succ(x, xp))
        fans = ()
        if keep_fans and sp[0] == sp[1] and 6 <= sp[0] <= 8 and (x == 0 or (1 <= x <= W.d)):
            nf = sp[0] - 5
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
        subs.append((sp, hat, fans))
    return tuple(subs)


def score_spoke_cost(W, i, box, scale_M, base_by_nu, ub_cache, max_prod=64):
    L = W.link[i]
    if L > 8:
        return 0.30
    rw = W.rot_w[i]
    doms = []
    for v in rw:
        k, val = W.deg_info(v)
        if k == "dec":
            doms.append([val])
        elif k == "var":
            doms.append(sorted(box.get(val, {5, 6, 7, 8, 9})))
        else:
            return 2.5
    dom_key = ("SPOKE_COST", L, tuple(tuple(dl) for dl in doms))
    if dom_key in ub_cache:
        return ub_cache[dom_key]
    prod = 1
    for dl in doms:
        prod *= len(dl)
    if prod > max_prod:
        return 0.35 + 0.05 * L
    ubs_min, ubs_max = [], []
    for lw in itertools.product(*doms):
        ck = (L, lw)
        if ck not in ub_cache:
            Ww = v3b.Window3Ball(L, list(lw))
            pt, mt = v3b.build_ub_terms_3b(Ww, base_by_nu)
            lb_w = scale_M * (6 - L) + sum(wt for cs, _, wt, _ in pt if not cs) - sum(wt for _, _, wt, _ in mt)
            vset = {c for cs, _, _, _ in (pt + mt) for c, _, _ in cs}
            if len(vset) <= 8:
                ub_w = scale_M * (6 - L) + int(round(maxsat_signed_with_arg(pt, mt)[0]))
            else:
                ub_w = scale_M * (6 - L) + sum(wt for _, _, wt, _ in pt) - sum(wt for cs, _, wt, _ in mt if not cs)
            ub_cache[ck] = (lb_w, ub_w)
        lb_w, ub_w = ub_cache[ck]
        ubs_min.append(lb_w)
        ubs_max.append(ub_w)
    mn, mx = min(ubs_min), max(ubs_max)
    if mn > 0:
        res_c = 0.002  # Exact Tier 2: guaranteed killed by active configs at w_i!
    elif mx < 0:
        res_c = max(0.025, 0.38 - float(-mx) / float(scale_M))
    else:
        res_c = 1.2 + float(max(0, mx)) / float(scale_M)
    ub_cache[dom_key] = res_c
    return res_c


def fit_pair_on_word(W, link_set, pair_parts):
    """Pre-fit pair_parts ONCE on Window3Ball W, returning [(term_sgn, conds), ...] or empty list."""
    d = W.d
    link = W.link
    terms = []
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
                    terms.append((sgn, res[0]))

        # Incoming w_i -> 0
        d_clamped = min(d, 9)
        if n_u in link_set and (n_v == 0 or d == n_v) and (sp2_lo <= d_clamped <= sp2_hi):
            h2_lo, h2_hi = su[2][1]
            h3_lo, h3_hi = su[3][1]
            for i in range(d):
                L = link[i]
                if L != n_u:
                    continue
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
                    terms.append((-sgn, res[0]))
    return terms


def eval_fitted_terms_at_pt(terms, pt):
    net = 0
    for tsgn, conds in terms:
        if all(lo <= pt.get(vc, 9) <= hi for vc, lo, hi in conds):
            net += tsgn
    return net


class KarpManager:
    """100% Lazy Exact Point-Karp Separator over concrete W10 realizations (a,b,c,d,e, pt_w10)."""

    def __init__(self, scale_M, base_parts, allow_chiral=False):
        self.scale_M = scale_M
        self.allow_chiral = allow_chiral
        self.base_by_nu = collections.defaultdict(list)
        for p in base_parts:
            self.base_by_nu[p[1]].append(p)

        self.w10_cache = {}
        self.base_w2_terms = {}  # key=(a,b,c,d,e) -> (pw2, mw2)
        self.rows = []           # list of (key, pt_dict)
        self.row_idx = {}
        self.base_rhs_vals = []

        self.k_rows = []
        self.k_cols = []
        self.k_vals = []

        # Lazy storage of n_v=0 pairs: (pid, c, sgn, parts)
        self.nv0_pairs = []
        self.nv0_by_c = collections.defaultdict(list)
        self.fit_cache = {}  # (key, pid) -> part_conds list

    def get_w10_base(self, key):
        if key not in self.w10_cache:
            a, b, c, d, e = key
            W10 = v3b.Window3Ball(10, [a, b, c, d, e, 5, 5, 5, 5, 5])
            pt, mt = v3b.build_ub_terms_3b(W10, self.base_by_nu)
            pw2 = [t for t in pt if t[3] == 2]
            mw2 = [t for t in mt if t[3] == 2]
            self.w10_cache[key] = W10
            self.base_w2_terms[key] = (pw2, mw2)
        return self.w10_cache[key], self.base_w2_terms[key]

    def fit_pair_on_5gram(self, key, pid, parts):
        ck = (key, pid)
        if ck in self.fit_cache:
            return self.fit_cache[ck]
        a, b, c, d, e = key
        if parts[0][1] != c:
            self.fit_cache[ck] = ()
            return ()
        matched = []
        W10 = None
        for p in parts:
            su = p[4]
            if not (su[2][0][0] <= 9 <= su[2][0][1]):
                continue
            if not (su[1][0][0] <= d <= su[1][0][1]):
                continue
            if not (su[2][1][0] <= e <= su[2][1][1]):
                continue
            if not (su[3][0][0] <= b <= su[3][0][1]):
                continue
            if not (su[3][1][0] <= a <= su[3][1][1]):
                continue
            if W10 is None:
                W10, _ = self.get_w10_base(key)
            res = v3b.fit_edge_rule_3b(W10, 3, c - 2, 0, 2, p)
            if res is not None:
                matched.append(res[0])
        out = tuple(matched)
        self.fit_cache[ck] = out
        return out

    def eval_base_at_pt(self, key, pt_dict):
        _, (pw2, mw2) = self.get_w10_base(key)
        val = 0
        for cs, _, wt, _ in pw2:
            if all(lo <= pt_dict.get(vc, 9) <= hi for vc, lo, hi in cs):
                val += wt
        for cs, _, wt, _ in mw2:
            if all(lo <= pt_dict.get(vc, 9) <= hi for vc, lo, hi in cs):
                val -= wt
        return val

    def ensure_karp_row(self, key, pt_dict):
        pt_tup = tuple(sorted((vc, v) for vc, v in pt_dict.items() if v != 9))
        rkey = (key, pt_tup)
        if rkey in self.row_idx:
            return self.row_idx[rkey], False
        ridx = len(self.rows)
        pt_clean = dict(pt_tup)
        self.rows.append((key, pt_clean))
        self.row_idx[rkey] = ridx
        self.base_rhs_vals.append(float(self.eval_base_at_pt(key, pt_clean)))
        c = key[2]
        for pid, sgn, parts in self.nv0_by_c.get(c, ()):
            part_conds = self.fit_pair_on_5gram(key, pid, parts)
            if not part_conds:
                continue
            coef = 0.0
            for cs in part_conds:
                if all(lo <= pt_clean.get(vc, 9) <= hi for vc, lo, hi in cs):
                    coef += float(sgn)
            if coef != 0.0:
                self.k_rows.append(ridx)
                self.k_cols.append(pid)
                self.k_vals.append(coef)
        return ridx, True

    def register_pair_karp(self, pid, parts):
        p0 = parts[0]
        if p0[2] != 0:
            return
        c = p0[1]
        sgn = p0[3]
        if not any(p[4][2][0][0] <= 9 <= p[4][2][0][1] for p in parts):
            return
        self.nv0_pairs.append((pid, c, sgn, parts))
        self.nv0_by_c[c].append((pid, sgn, parts))
        # Only evaluate against ALREADY-ACTIVE Karp rows (typically 0..40 rows total!)
        for ridx, (r_key, pt_clean) in enumerate(self.rows):
            if r_key[2] != c:
                continue
            part_conds = self.fit_pair_on_5gram(r_key, pid, parts)
            if not part_conds:
                continue
            coef = 0.0
            for cs in part_conds:
                if all(lo <= pt_clean.get(vc, 9) <= hi for vc, lo, hi in cs):
                    coef += float(sgn)
            if coef != 0.0:
                self.k_rows.append(ridx)
                self.k_cols.append(pid)
                self.k_vals.append(coef)

    def separate_exact_karp_violations(self, w_vec, cp_cap):
        """Find all (a,b,c,d,e) touched by active sgn=+1 pairs where exact max_{pt_w10} CP(w_vec) > cp_cap + 1e-6."""
        cand_keys = set()
        active_by_c = collections.defaultdict(list)
        for pid, c, sgn, parts in self.nv0_pairs:
            wv = float(w_vec[pid])
            if wv <= 1e-7:
                continue
            active_by_c[c].append((pid, wv, sgn, parts))
            if sgn > 0:
                for p in parts:
                    su = p[4]
                    if not (su[2][0][0] <= 9 <= su[2][0][1]):
                        continue
                    for a in range(max(5, su[3][1][0]), min(9, su[3][1][1]) + 1):
                        for b in range(max(5, su[3][0][0]), min(9, su[3][0][1]) + 1):
                            for d in range(max(5, su[1][0][0]), min(9, su[1][0][1]) + 1):
                                for e in range(max(5, su[2][1][0]), min(9, su[2][1][1]) + 1):
                                    cand_keys.add((a, b, c, d, e))

        added_cuts = 0
        max_excess = 0.0
        for key in sorted(cand_keys):
            c = key[2]
            _, (pw2_base, mw2_base) = self.get_w10_base(key)
            pw2 = list(pw2_base)
            mw2 = list(mw2_base)
            for pid, wv, sgn, parts in active_by_c.get(c, ()):
                part_conds = self.fit_pair_on_5gram(key, pid, parts)
                for cs in part_conds:
                    if sgn > 0:
                        pw2.append((cs, False, wv, 2))
                    else:
                        mw2.append((cs, False, wv, 2))
            best_val, best_pt = maxsat_signed_with_arg(pw2, mw2)
            if best_val > cp_cap + 1e-6:
                max_excess = max(max_excess, best_val - cp_cap)
                _, is_new = self.ensure_karp_row(key, best_pt)
                if is_new:
                    added_cuts += 1
        return added_cuts, max_excess


def maxsat_signed_with_arg(plus_w2, minus_w2):
    """Exact branch-and-bound max_{pt in {5..9}^nv} (plus - minus), returning (best_val, best_pt_dict)."""
    vset = set()
    for cs, _, _, _ in plus_w2:
        for vc, _, _ in cs:
            vset.add(vc)
    for cs, _, _, _ in minus_w2:
        for vc, _, _ in cs:
            vset.add(vc)
    names = sorted(vset)
    nv = len(names)
    pos = {vc: k for k, vc in enumerate(names)}

    by_p = [[] for _ in range(nv)]
    by_m = [[] for _ in range(nv)]
    init_p = 0.0
    for t, (cs, _, wt, _) in enumerate(plus_w2):
        init_p += wt
        for vc, lo, hi in cs:
            by_p[pos[vc]].append((t, lo, hi))
    init_sure_m = 0.0
    rem_m = [0] * len(minus_w2)
    for t, (cs, _, wt, _) in enumerate(minus_w2):
        rem_m[t] = len(cs)
        if rem_m[t] == 0:
            init_sure_m += wt
        for vc, lo, hi in cs:
            by_m[pos[vc]].append((t, lo, hi))

    dead_p = [0] * len(plus_w2)
    dead_m = [0] * len(minus_w2)
    cur_assign = [9] * nv
    best_val = -1e18
    best_assign = [9] * nv

    def rec(k, cur_p, cur_m):
        nonlocal best_val, best_assign
        if cur_p - cur_m <= best_val + 1e-9:
            return
        if k == nv:
            best_val = cur_p - cur_m
            best_assign = list(cur_assign)
            return
        # Try 9 first to get a strong bound fast
        for val in (9, 8, 7, 6, 5):
            cur_assign[k] = val
            np_v, nm_v = cur_p, cur_m
            for t, lo, hi in by_p[k]:
                if not (lo <= val <= hi):
                    if dead_p[t] == 0:
                        np_v -= plus_w2[t][2]
                    dead_p[t] += 1
            for t, lo, hi in by_m[k]:
                if lo <= val <= hi:
                    rem_m[t] -= 1
                    if rem_m[t] == 0 and dead_m[t] == 0:
                        nm_v += minus_w2[t][2]
                else:
                    dead_m[t] += 1
            rec(k + 1, np_v, nm_v)
            for t, lo, hi in by_p[k]:
                if not (lo <= val <= hi):
                    dead_p[t] -= 1
            for t, lo, hi in by_m[k]:
                if lo <= val <= hi:
                    rem_m[t] += 1
                else:
                    dead_m[t] -= 1

    rec(0, init_p, init_sure_m)
    if best_val == -1e18:
        return 0.0, {}
    return best_val, {names[k]: best_assign[k] for k in range(nv)}


def register_pair(
    n_u, n_v, sgn, subs_u, subs_v, cost,
    cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral=False, tag_prefix="V3B",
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
        parts = [(f"{tag_prefix}_{pid+1}", n_u, n_v, sgn, subs_u, subs_v)]
    else:
        parts = [
            (f"{tag_prefix}_{pid+1}a", n_u, n_v, sgn, k1[3], k1[4]),
            (f"{tag_prefix}_{pid+1}b", n_u, n_v, sgn, k2[3], k2[4]),
        ]
    cand_pairs.append(parts)
    pair_costs.append(cost)
    karp_mgr.register_pair_karp(pid, parts)
    return 1


def suffix9_set(cls):
    """Largest contiguous suffix {lo..9} subset of cls when 9 in cls; else cls itself.
    Avoids shattering c9={7,8,9}/{8,9} in fast_compress_3b while staying 100% inside cls!"""
    if len(cls) == 1 or 9 not in cls:
        return set(cls)
    lo = 9
    while lo - 1 >= 5 and (lo - 1) in cls:
        lo -= 1
    return set(range(lo, 10))


def add_candidates_for_leaf(
    W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
    scale_M, base_by_nu, ub_cache, allow_chiral=False, prefer_point_splits=False,
):
    d = W.d
    added = 0
    suf_box = {vc: suffix9_set(cls) for vc, cls in box.items()}
    pt_box = {vc: {v} for vc, v in pt.items()}
    pt_pen = 0.015 if prefer_point_splits else 1.80
    reg_args = (cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral)

    if d >= 9:
        for i in range(d):
            L = W.link[i]
            if L > 8:
                continue
            sp_cost_box = score_spoke_cost(W, i, box, scale_M, base_by_nu, ub_cache)
            sp_cost_suf = score_spoke_cost(W, i, suf_box, scale_M, base_by_nu, ub_cache)
            hj1234 = {1, 2, 3, 4 % L}
            # 1) Spoke-local rot_w[i] + hat_j23 (suffix-box, full-box, and exact-point fallback)
            su_rot_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set={2, 3})
            added += register_pair(L, 0, -1, su_rot_suf, (), sp_cost_suf, *reg_args)
            su_rot_box = extract_nv0_subs(W, 1 + i, (L - 2) % L, box, sp_j_filter=None, hat_j_set={2, 3})
            added += register_pair(L, 0, -1, su_rot_box, (), sp_cost_box, *reg_args)
            su_rot_pt = extract_nv0_subs(W, 1 + i, (L - 2) % L, pt_box, sp_j_filter=None, hat_j_set={2, 3})
            added += register_pair(L, 0, -1, su_rot_pt, (), sp_cost_suf + pt_pen, *reg_args)
            # 2) Multi-spoke Closed-B_2 coupling hat_j1234 (couples rot_w[i] with w_{i-1}, w_{i+1} 2-rings!)
            su_adj_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set=hj1234)
            added += register_pair(L, 0, -1, su_adj_suf, (), sp_cost_suf + 0.035, *reg_args)
            su_adj_box = extract_nv0_subs(W, 1 + i, (L - 2) % L, box, sp_j_filter=None, hat_j_set=hj1234)
            added += register_pair(L, 0, -1, su_adj_box, (), sp_cost_box + 0.035, *reg_args)
            su_adj_pt = extract_nv0_subs(W, 1 + i, (L - 2) % L, pt_box, sp_j_filter=None, hat_j_set=hj1234)
            added += register_pair(L, 0, -1, su_adj_pt, (), sp_cost_suf + pt_pen + 0.035, *reg_args)
            # 3) Pure 5-gram fallback
            su_5g = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter={1, 2, 3}, hat_j_set={2, 3})
            added += register_pair(L, 0, -1, su_5g, (), 4.5 + sp_cost_suf, *reg_args)
    else:
        for i in range(d):
            L = W.link[i]
            if L == 9:
                p_cost = 0.28 if d >= 6 else 0.45
                hj1234 = {1, 2, 3, 4 % d}
                su_9_adj_suf = extract_nv0_subs(W, 0, (i - 2) % d, suf_box, sp_j_filter=None, hat_j_set=hj1234)
                added += register_pair(d, 0, 1, su_9_adj_suf, (), p_cost, *reg_args)
                su_9_adj_box = extract_nv0_subs(W, 0, (i - 2) % d, box, sp_j_filter=None, hat_j_set=hj1234)
                added += register_pair(d, 0, 1, su_9_adj_box, (), p_cost + 0.01, *reg_args)
                su_9_adj_pt = extract_nv0_subs(W, 0, (i - 2) % d, pt_box, sp_j_filter=None, hat_j_set=hj1234)
                added += register_pair(d, 0, 1, su_9_adj_pt, (), p_cost + pt_pen, *reg_args)
                su_9_h23 = extract_nv0_subs(W, 0, (i - 2) % d, suf_box, sp_j_filter=None, hat_j_set={2, 3})
                added += register_pair(d, 0, 1, su_9_h23, (), p_cost + 0.06, *reg_args)
            else:
                sp_cost = score_spoke_cost(W, i, suf_box, scale_M, base_by_nu, ub_cache)
                # 1) Closed-B_2 (zero >=300 at BOTH endpoints!) outgoing 0 -> w_i
                su_cs = extract_closed_b2_subs(W, 0, (i - 2) % d, suf_box, is_u_side=True, keep_fans=True)
                sv_cs = extract_closed_b2_subs(W, 1 + i, 0, suf_box, is_u_side=False, keep_fans=True)
                added += register_pair(d, L, 1, su_cs, sv_cs, sp_cost, *reg_args)

                su_cb = extract_closed_b2_subs(W, 0, (i - 2) % d, box, is_u_side=True, keep_fans=True)
                sv_cb = extract_closed_b2_subs(W, 1 + i, 0, box, is_u_side=False, keep_fans=True)
                added += register_pair(d, L, 1, su_cb, sv_cb, sp_cost + 0.01, *reg_args)

                su_cnf = extract_closed_b2_subs(W, 0, (i - 2) % d, suf_box, is_u_side=True, keep_fans=False)
                sv_cnf = extract_closed_b2_subs(W, 1 + i, 0, suf_box, is_u_side=False, keep_fans=False)
                added += register_pair(d, L, 1, su_cnf, sv_cnf, sp_cost + 0.04, *reg_args)

                su_cp = extract_closed_b2_subs(W, 0, (i - 2) % d, pt_box, is_u_side=True, keep_fans=True)
                sv_cp = extract_closed_b2_subs(W, 1 + i, 0, pt_box, is_u_side=False, keep_fans=True)
                added += register_pair(d, L, 1, su_cp, sv_cp, sp_cost + pt_pen, *reg_args)

                # 2) Closed-B_2 incoming w_i -> 0 anti-rule
                su_ics = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, suf_box, is_u_side=True, keep_fans=True)
                sv_ics = extract_closed_b2_subs(W, 0, i, suf_box, is_u_side=False, keep_fans=True)
                added += register_pair(L, d, -1, su_ics, sv_ics, sp_cost + 0.05, *reg_args)

                su_icp = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, pt_box, is_u_side=True, keep_fans=True)
                sv_icp = extract_closed_b2_subs(W, 0, i, pt_box, is_u_side=False, keep_fans=True)
                added += register_pair(L, d, -1, su_icp, sv_icp, sp_cost + pt_pen + 0.05, *reg_args)

                # 3) Full B_2(0) max_vc=299 fallback (higher cost because outer hats on w_i create 300+ vars)
                su_299 = extract_b2_299_subs(W, 0, (i - 2) % d, suf_box, keep_fans=True)
                sv_299 = extract_b2_299_subs(W, 1 + i, 0, suf_box, keep_fans=True)
                added += register_pair(d, L, 1, su_299, sv_299, sp_cost + 1.20, *reg_args)
    return added


def extract_farkas_certificate(
    all_leaves, P_n, mat_rows, mat_cols, mat_vals, lbs, karp_mgr, cp_cap_30, out_json_path, active_path,
):
    """Extract an exact minimal Farkas dual certificate y >= 0 when LP is infeasible."""
    L_n = len(all_leaves)
    A_leaf = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, P_n))

    # Test 1: Is pure finite-degree d=5..10 ALREADY infeasible without ANY Karp bound (tail_d0 = inf)?
    res_nokarp = linprog(
        c=np.zeros(P_n),
        A_ub=-A_leaf,
        b_ub=-lbs,
        bounds=(0, None),
        method="highs",
    )
    nokarp_infeasible = not res_nokarp.success

    if nokarp_infeasible:
        # Solve minimal L1 Farkas dual: min sum(y) s.t. A_leaf.T @ y <= 0, lbs @ y == 1, y >= 0
        c_dual = np.ones(L_n, dtype=float)
        A_eq = lbs.reshape(1, -1)
        b_eq = np.array([1.0])
        dual_res = linprog(
            c=c_dual,
            A_ub=A_leaf.T.tocsc(),
            b_ub=np.zeros(P_n),
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=(0, None),
            method="highs",
        )
        cert = {
            "active_bank": active_path,
            "active_count": len(open(active_path).read().split()),
            "obstruction_kind": "FINITE_DEGREE_EXACT_FARKAS_NO_KARP_NEEDED",
            "candidate_pairs_tested": P_n,
            "point_witnesses_total": L_n,
            "dual_lp_success": bool(dual_res.success),
            "support_size": 0,
            "witnesses": [],
        }
        if dual_res.success:
            y = dual_res.x
            supp = [i for i in range(L_n) if y[i] > 1e-8]
            max_col_dot = float(np.max(A_leaf.T @ y)) if P_n > 0 else 0.0
            rhs_dot = float(lbs @ y)
            cert["support_size"] = len(supp)
            cert["rhs_positive_sum"] = rhs_dot
            cert["max_rule_net_drain_dot"] = max_col_dot
            for i in supp:
                W, _, pt, ub_base = all_leaves[i]
                cert["witnesses"].append({
                    "leaf_idx": i,
                    "dual_weight": float(y[i]),
                    "d": W.d,
                    "link": "".join(map(str, W.link)),
                    "ub_base": int(ub_base),
                    "pt_non9": {str(k): int(v) for k, v in sorted(pt.items()) if v != 9},
                })
    else:
        # Infeasible only with Karp tail_d0 <= 30 bound (cp_cap_30)
        K_n = len(karp_mgr.rows)
        if K_n > 0:
            A_karp = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, P_n))
            b_karp = float(cp_cap_30) - np.array(karp_mgr.base_rhs_vals, dtype=float)
            A_sys = vstack([A_leaf, -A_karp], format="csc")
            b_sys = np.concatenate([lbs, -b_karp])
        else:
            A_sys = A_leaf
            b_sys = lbs
        res_k30 = linprog(c=np.zeros(P_n), A_ub=-A_sys, b_ub=-b_sys, bounds=(0, None), method="highs")
        cert = {
            "active_bank": active_path,
            "active_count": len(open(active_path).read().split()),
            "obstruction_kind": "FINITE_PLUS_KARP_TAIL30_FARKAS" if not res_k30.success else "KARP_TAIL17_ONLY",
            "candidate_pairs_tested": P_n,
            "point_witnesses_total": L_n,
            "karp_rows_total": K_n,
            "feasible_at_tail30": bool(res_k30.success),
        }
        if not res_k30.success:
            M_n = L_n + K_n
            dual_res = linprog(
                c=np.ones(M_n, dtype=float),
                A_ub=A_sys.T.tocsc(),
                b_ub=np.zeros(P_n),
                A_eq=b_sys.reshape(1, -1),
                b_eq=np.array([1.0]),
                bounds=(0, None),
                method="highs",
            )
            if dual_res.success:
                y = dual_res.x
                supp_l = [i for i in range(L_n) if y[i] > 1e-8]
                supp_k = [j for j in range(K_n) if y[L_n + j] > 1e-8]
                cert["leaf_support_size"] = len(supp_l)
                cert["karp_support_size"] = len(supp_k)
                cert["rhs_positive_sum"] = float(b_sys @ y)
                cert["max_rule_net_drain_dot"] = float(np.max(A_sys.T @ y))
                cert["leaf_witnesses"] = [
                    {
                        "dual_weight": float(y[i]),
                        "d": all_leaves[i][0].d,
                        "link": "".join(map(str, all_leaves[i][0].link)),
                        "ub_base": int(all_leaves[i][3]),
                        "pt_non9": {str(k): int(v) for k, v in sorted(all_leaves[i][2].items()) if v != 9},
                    }
                    for i in supp_l
                ]
                cert["karp_witnesses"] = [
                    {
                        "dual_weight": float(y[L_n + j]),
                        "five_gram": "".join(map(str, karp_mgr.rows[j][0])),
                        "base_cp": int(karp_mgr.base_rhs_vals[j]),
                        "pt_w10_non9": {str(k): int(v) for k, v in sorted(karp_mgr.rows[j][1].items()) if v != 9},
                    }
                    for j in supp_k
                ]

    if out_json_path:
        os.makedirs(os.path.dirname(os.path.abspath(out_json_path)), exist_ok=True)
        with open(out_json_path, "w") as f:
            json.dump(cert, f, indent=2)
    return cert


def solve_master_lp_with_lazy_karp(
    L_n, P_n, mat_rows, mat_cols, mat_vals, lbs, pair_costs,
    karp_mgr, cp_cap, cp_cap_fallback, max_w, scale_M,
):
    """Solve Master LP + Lazy Exact Point-Karp Separation + Integer Rounding."""
    A_leaf = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, P_n))
    c_lp = np.array(pair_costs, dtype=float)
    cap_use = float(cp_cap)
    w_bound = float(max_w)

    for karp_round in range(25):
        K_n = len(karp_mgr.rows)
        if K_n > 0:
            A_karp = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, P_n))
            base_cp_vec = np.array(karp_mgr.base_rhs_vals, dtype=float)
            b_karp = cap_use - base_cp_vec
            A_ub = vstack([-A_leaf, A_karp], format="csc")
            b_ub = np.concatenate([-lbs, b_karp])
        else:
            A_ub = -A_leaf
            b_ub = -lbs

        lp_res = linprog(c=c_lp, A_ub=A_ub, b_ub=b_ub, bounds=(0, w_bound), method="highs")
        if not lp_res.success:
            if cap_use < cp_cap_fallback or w_bound < scale_M:
                cap_use = float(cp_cap_fallback)
                w_bound = float(scale_M)
                continue
            return None, lp_res, cap_use

        # Check lazy exact Karp on fractional LP solution
        added_k, max_ex = karp_mgr.separate_exact_karp_violations(lp_res.x, cap_use)
        if added_k > 0:
            continue

        # Round to integer weights
        K_n = len(karp_mgr.rows)
        if K_n > 0:
            A_karp = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, P_n))
            base_cp_vec = np.array(karp_mgr.base_rhs_vals, dtype=float)
        else:
            A_karp = None
            base_cp_vec = None

        w_int = np.rint(lp_res.x).astype(int)
        leaf_ok = (L_n == 0) or (np.max(lbs - (A_leaf @ w_int)) <= 1e-6)
        karp_ok = (K_n == 0) or (np.max((A_karp @ w_int) - (cap_use - base_cp_vec)) <= 1e-6)

        if not (leaf_ok and karp_ok):
            w_ceil = np.ceil(lp_res.x - 1e-7).astype(int)
            leaf_ok_c = (L_n == 0) or (np.max(lbs - (A_leaf @ w_ceil)) <= 1e-6)
            karp_ok_c = (K_n == 0) or (np.max((A_karp @ w_ceil) - (cap_use - base_cp_vec)) <= 1e-6)
            if leaf_ok_c and karp_ok_c:
                w_int = w_ceil
            else:
                supp = [pid for pid in range(P_n) if lp_res.x[pid] > 1e-7]
                s_map = {pid: k for k, pid in enumerate(supp)}
                sr, sc, sv = [], [], []
                for r_i, c_i, v_i in zip(mat_rows, mat_cols, mat_vals):
                    if c_i in s_map:
                        sr.append(r_i)
                        sc.append(s_map[c_i])
                        sv.append(v_i)
                A_s = csc_matrix((sv, (sr, sc)), shape=(L_n, len(supp)))
                c_s = np.array([pair_costs[pid] for pid in supp])
                constraints = [LinearConstraint(A_s, lbs, np.full(L_n, np.inf))]
                if K_n > 0:
                    kr_r, kr_c, kr_v = [], [], []
                    for r_i, c_i, v_i in zip(karp_mgr.k_rows, karp_mgr.k_cols, karp_mgr.k_vals):
                        if c_i in s_map:
                            kr_r.append(r_i)
                            kr_c.append(s_map[c_i])
                            kr_v.append(v_i)
                    K_s = csc_matrix((kr_v, (kr_r, kr_c)), shape=(K_n, len(supp)))
                    constraints.append(LinearConstraint(K_s, np.full(K_n, -np.inf), cap_use - base_cp_vec))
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

        # Final lazy exact Karp check on integer w_int!
        added_ki, _ = karp_mgr.separate_exact_karp_violations(w_int, cap_use)
        if added_ki > 0:
            continue
        return w_int, lp_res, cap_use

    return None, lp_res, cap_use


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--base-rules", default=f"{SUB_DIR}/base_rules_588_s420.txt")
    parser.add_argument("--target-scale", type=int, default=420)
    parser.add_argument("--active", required=True)
    parser.add_argument("--out-rules", required=True)
    parser.add_argument("--work-cuts", required=True)
    parser.add_argument("--seed-hot-words", default=f"{PURE_DIR}/hot_words_529.txt")
    parser.add_argument("--emb-cache", default=f"{PURE_DIR}/emb_cache_702.bin")
    parser.add_argument("--cand-pool", default=f"{PURE_DIR}/cand_702_ids.txt")
    parser.add_argument("--farkas-out", default="")
    parser.add_argument("--skip-seed-filter", action="store_true")
    parser.add_argument("--max-iters", type=int, default=80)
    parser.add_argument("--b2-cap", type=int, default=12)
    parser.add_argument("--cp-cap", type=int, default=252)
    parser.add_argument("--max-rule-weight", type=int, default=210)
    parser.add_argument("--threads", type=int, default=6)
    parser.add_argument("--allow-chiral", action="store_true")
    parser.add_argument("--prefer-point-splits", action="store_true")
    args = parser.parse_args()

    t_global = time.time()
    orig_M, orig_parts = v3b.load_rules_3b(args.base_rules, allow_chiral=args.allow_chiral)
    assert args.target_scale % orig_M == 0, f"target_scale {args.target_scale} must be multiple of {orig_M}"
    mult = args.target_scale // orig_M
    scale_M = args.target_scale
    base_parts = [(tag, nu, nv, w * mult, su, sv) for tag, nu, nv, w, su, sv in orig_parts]

    cp_cap = args.cp_cap * (scale_M // 420) if orig_M == 420 else args.cp_cap
    cp_cap_fb = 271 * (scale_M // 420)
    cp_cap_30 = 336 * (scale_M // 420)
    max_w = args.max_rule_weight * (scale_M // 420)

    base_by_nu = collections.defaultdict(list)
    for p in base_parts:
        base_by_nu[p[1]].append(p)

    karp_mgr = KarpManager(scale_M, base_parts, allow_chiral=args.allow_chiral)
    print(
        f"[INIT] active={os.path.basename(args.active)} scale_M={scale_M} base_parts={len(base_parts)} "
        f"cp_cap={cp_cap} cp_cap_fb={cp_cap_fb}",
        flush=True,
    )

    os.makedirs(os.path.dirname(os.path.abspath(args.work_cuts)), exist_ok=True)
    hot_words_path = args.work_cuts + ".hot_words.txt"
    hot_words_set = set()
    if args.seed_hot_words and os.path.exists(args.seed_hot_words):
        for line in open(args.seed_hot_words):
            sp = line.split()
            if len(sp) == 2:
                hot_words_set.add((int(sp[0]), sp[1]))

    write_rules_3b(args.out_rules, scale_M, base_parts)
    if hot_words_set and args.skip_seed_filter:
        print(f"[SEED] Using {len(hot_words_set)} pre-filtered hot words directly.", flush=True)
    elif hot_words_set:
        # Filter the 475-word superset once (b2_cap=1) down to ONLY words actually violated on this bank!
        seed_tmp = args.work_cuts + ".seed_superset.txt"
        with open(seed_tmp, "w") as fw:
            for wd, wl in sorted(hot_words_set):
                fw.write(f"{wd} {wl}\n")
        st0 = run_cached_sep(
            args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
            words_file=seed_tmp, b2_cap=1, threads=args.threads, allow_chiral=args.allow_chiral,
        )
        filt_words = set()
        if os.path.exists(args.work_cuts):
            for line in open(args.work_cuts):
                if line.strip():
                    r = json.loads(line)
                    filt_words.add((r["d"], r["link"]))
        print(
            f"[SEED-FILTER] {len(hot_words_set)} superset words -> {len(filt_words)} violated words on {os.path.basename(args.active)} ({st0['elapsed_s']}s)",
            flush=True,
        )
        if filt_words:
            hot_words_set = filt_words
    else:
        print("[SEED] Running initial full cached_sep_3b scan ...", flush=True)
        st0 = run_cached_sep(
            args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
            b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral,
        )
        print(f"[SEED] violated={st0['violated']} deg_viol={st0['deg_viol']} ({st0['elapsed_s']}s)", flush=True)
        if st0["rc"] == 0 and st0["violated"] == 0:
            print("[EXACT-VERIFY] Passed at base rules!", flush=True)
            return
        for line in open(args.work_cuts):
            if line.strip():
                r = json.loads(line)
                hot_words_set.add((r["d"], r["link"]))

    def flush_hot_words():
        with open(hot_words_path, "w") as fw:
            for wd, wl in sorted(hot_words_set):
                fw.write(f"{wd} {wl}\n")

    flush_hot_words()

    all_leaves = []  # (W, link_set, pt, ub_base)
    leaf_wkeys = []
    word_cache = {}  # (wd, lstr) -> [W, link_set, fitted_list, last_P, leaf_indices]
    seen_pts = set()
    cand_pairs = []
    pair_costs = []
    pair_idx_by_key = {}
    ub_cache = {}
    w_terms_cache = {}

    mat_rows, mat_cols, mat_vals = [], [], []
    lbs = []
    w_prev = np.zeros(0, dtype=int)

    for it in range(1, args.max_iters + 1):
        # Stage A: fast cached separation on hot_words
        st = run_cached_sep(
            args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
            words_file=hot_words_path, b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral,
        )
        stage = "HOT"
        if st["rc"] == 0 and st["violated"] == 0:
            # Stage B: scan all d=5,6,7,8 words (cached embeddings -> ~0.8s once warmed!)
            st = run_cached_sep(
                args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
                degs="5,6,7,8", b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral,
            )
            stage = "D5-8"
            if st["rc"] == 0 and st["violated"] == 0:
                # Stage B2: scan d=9..17 in cached_sep before full unmodified fast_compress_3b
                st = run_cached_sep(
                    args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
                    degs="9,10,11,12,13,14,15,16,17", b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral,
                )
                stage = "D9-17"
                if st["rc"] == 0 and st["violated"] == 0:
                    # Stage C: Zero-cache UNMODIFIED fast_compress_3b across ALL degrees!
                    print(f"[Iter {it:02d}] Stages A+B clean! Running UNMODIFIED fast_compress_3b --mode sep ...", flush=True)
                    st = run_exact_3b(
                        args.out_rules, args.active, args.work_cuts,
                        threads=args.threads, allow_chiral=args.allow_chiral,
                    )
                    stage = "EXACT-ALL"
                    if st["rc"] == 0 and st["violated"] == 0:
                        tot_dt = round(time.time() - t_global, 2)
                        print(
                            f"\n*** CONVERGED PERFECTLY in {it-1} iters ({tot_dt}s)! ***\n"
                            f"  active_cfgs = {st['active_cfgs']}\n"
                            f"  parts_3b    = {st['parts']} (SCALE {scale_M})\n"
                            f"  max_cp      = {st['max_cp']} (lambda*={st['lambda_star']}, tail_d0={st['tail_d0']})\n"
                            f"  out_rules   = {args.out_rules}",
                            flush=True,
                        )
                        return

        if st["rc"] not in (0, 1):
            print(f"[ERROR] Separator rc={st['rc']}:\n{st['stdout']}\n{st['stderr']}", flush=True)
            sys.exit(2)

        old_L = len(all_leaves)
        old_P = len(cand_pairs)
        new_words = 0

        with open(args.work_cuts) as fc:
            for line in fc:
                if not line.strip():
                    continue
                rec = json.loads(line)
                wd = rec["d"]
                lstr = rec["link"]
                if (wd, lstr) not in hot_words_set:
                    hot_words_set.add((wd, lstr))
                    new_words += 1
                box = {vc: set(cls) for vc, cls in rec["vars"]}
                pt = {vc: (cls[0] if len(cls) == 1 else 9) for vc, cls in rec["vars"]}
                pt_sig = (wd, lstr, tuple(sorted((vc, v) for vc, v in pt.items() if v != 9)))
                if pt_sig in seen_pts:
                    continue
                seen_pts.add(pt_sig)

                wkey = (wd, lstr)
                if wkey not in word_cache:
                    W_obj = v3b.Window3Ball(wd, [int(ch) for ch in lstr])
                    word_cache[wkey] = [W_obj, set(W_obj.link), [], 0, []]
                W, lset = word_cache[wkey][0], word_cache[wkey][1]
                ub_base = compute_base_ub_at_pt(W, pt, scale_M, base_by_nu, w_terms_cache)
                li_new = len(all_leaves)
                all_leaves.append((W, lset, pt, ub_base))
                leaf_wkeys.append(wkey)
                word_cache[wkey][4].append(li_new)
                lbs.append(float(ub_base))
                add_candidates_for_leaf(
                    W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
                    scale_M, base_by_nu, ub_cache, allow_chiral=args.allow_chiral,
                    prefer_point_splits=args.prefer_point_splits,
                )

        if new_words > 0:
            flush_hot_words()

        L_n = len(all_leaves)
        P_n = len(cand_pairs)
        if L_n == old_L:
            print(f"[WARN] Iter {it:02d} ({stage}): violated={st['violated']} but 0 new point witnesses! Stopping.", flush=True)
            sys.exit(4)

        # Populate new matrix blocks via per-word pre-fitted terms (100x faster, bit-for-bit identical!):
        for wkey, wentry in word_cache.items():
            W_w, lset_w, fitted_list, last_P, l_indices = wentry
            new_fitted = []
            for pid in range(last_P, P_n):
                terms = fit_pair_on_word(W_w, lset_w, cand_pairs[pid])
                if terms:
                    new_fitted.append((pid, terms))
            # 1) Old leaves of this word x new_fitted pairs
            if new_fitted:
                for li in l_indices:
                    if li >= old_L:
                        break
                    pt_l = all_leaves[li][2]
                    for pid, terms in new_fitted:
                        nd = eval_fitted_terms_at_pt(terms, pt_l)
                        if nd != 0:
                            mat_rows.append(li)
                            mat_cols.append(pid)
                            mat_vals.append(float(nd))
                fitted_list.extend(new_fitted)
            wentry[3] = P_n
            # 2) New leaves of this word x all fitted_list pairs
            if fitted_list:
                for li in l_indices:
                    if li < old_L:
                        continue
                    pt_l = all_leaves[li][2]
                    for pid, terms in fitted_list:
                        nd = eval_fitted_terms_at_pt(terms, pt_l)
                        if nd != 0:
                            mat_rows.append(li)
                            mat_cols.append(pid)
                            mat_vals.append(float(nd))

        t_lp = time.time()
        w_int, lp_res, cap_used = solve_master_lp_with_lazy_karp(
            L_n, P_n, mat_rows, mat_cols, mat_vals, np.array(lbs, dtype=float),
            pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M,
        )
        dt_lp = round(time.time() - t_lp, 2)

        if w_int is None:
            print(
                f"[INFEASIBLE] Iter {it:02d} ({stage}): Master LP infeasible at L={L_n}, P={P_n}, K={len(karp_mgr.rows)}! "
                f"Extracting exact Farkas obstruction certificate ...",
                flush=True,
            )
            cert = extract_farkas_certificate(
                all_leaves, P_n, mat_rows, mat_cols, mat_vals, np.array(lbs, dtype=float),
                karp_mgr, cp_cap_30, args.farkas_out, args.active,
            )
            print(f"[FARKAS] {json.dumps({k: v for k, v in cert.items() if 'witnesses' not in k})}", flush=True)
            sys.exit(3)

        w_prev = w_int
        new_parts = list(base_parts)
        n_active_pairs = 0
        for pid, wt in enumerate(w_int):
            if wt > 0:
                n_active_pairs += 1
                for tag, nu, nv, sgn, su, sv in cand_pairs[pid]:
                    new_parts.append((tag, nu, nv, int(sgn * wt), su, sv))

        write_rules_3b(args.out_rules, scale_M, new_parts)
        print(
            f"[Iter {it:02d} | {stage:6s}] viol={st['violated']:5d} {st['deg_viol']} | "
            f"+pts={L_n-old_L:4d} (tot={L_n:5d}) +pairs={P_n-old_P:4d} (tot={P_n:5d}) karp_rows={len(karp_mgr.rows):4d} | "
            f"active_pairs={n_active_pairs:4d} -> R={len(new_parts):5d} (cap={int(cap_used)}) | "
            f"sep={st['elapsed_s']:.2f}s lp={dt_lp:.2f}s",
            flush=True,
        )

    print(f"[MAX-ITERS] Reached {args.max_iters} iterations without convergence.", flush=True)
    sys.exit(5)


if __name__ == "__main__":
    main()
