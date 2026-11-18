#!/usr/bin/env python3
"""Shared Engine for Expedition v2 (Kirchhoff Two-Hop CRAM+z + Exact Point-Witness LP + Zero-Trust Audit).

Works seamlessly on both Local MacBook Pro (`/Users/fulkanjou/...`) and Mac Studio (`/Users/kylemathewson/4ct_studio/...`).
"""
import bisect
import collections
import datetime
from fractions import Fraction
import itertools
import json
import math
import os
import re
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, vstack


def detect_paths():
    studio_root = "/Users/kylemathewson/4ct_studio"
    if os.path.isdir(studio_root):
        engine_dir = f"{studio_root}/engine"
        pure_dir = f"{studio_root}/pure529"
        sub_dir = f"{studio_root}/sub586"
        base_mc_259 = f"{studio_root}/basecamp/tier_mc_hull_c587_259.txt"
        if not os.path.exists(base_mc_259):
            # check nested rules/
            alt = f"{studio_root}/basecamp/rules/tier_mc_hull_c587_259.txt"
            if os.path.exists(alt):
                base_mc_259 = alt
        pool_txt = f"{engine_dir}/full_pool.txt"
        evo_dir = f"{studio_root}/evo_568_deep"
        exp_dir = f"{studio_root}/expedition_v2"
    else:
        engine_dir = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"
        pure_dir = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529"
        sub_dir = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
        base_mc_259 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_mc_hull_c587_259.txt"
        pool_txt = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"
        evo_dir = "/Users/fulkanjou/GCOct26/team_valley/evo_568_deep"
        exp_dir = "/Users/fulkanjou/GCOct26/overnight_campaign/expedition_v2"

    return {
        "ENGINE_DIR": engine_dir,
        "PURE_DIR": pure_dir,
        "SUB_DIR": sub_dir,
        "EVO_DIR": evo_dir,
        "EXP_DIR": exp_dir,
        "BIN_3B": f"{engine_dir}/fast_compress_3b",
        "CACHED_BIN": f"{pure_dir}/cached_sep_3b",
        "POOL_TXT": pool_txt,
        "EMB_CACHE": f"{pure_dir}/emb_cache_702.bin",
        "CAND_POOL": f"{pure_dir}/cand_702_ids.txt",
        "HOT_529": f"{pure_dir}/hot_words_529.txt",
        "BASE_MC_259": base_mc_259,
        "ACTIVE_584_DROP3": f"{sub_dir}/active_584_drop593_627_604.txt",
        "ACTIVE_584_SK2457": f"{sub_dir}/active_584_sk2457.txt",
        "ACTIVE_573": f"{sub_dir}/active_573_disjoint.txt",
        "ACTIVE_568": f"{sub_dir}/active_568_drop5.txt",
        "RULES_573_S420": f"{evo_dir}/rules_573_s420.txt",
        "RULES_568_S420": f"{evo_dir}/rules_568_s420.txt",
        "RULES_584_S420": f"{evo_dir}/rules_584_s420.txt",
    }


PATHS = detect_paths()
sys.path.insert(0, PATHS["ENGINE_DIR"])
sys.path.insert(0, PATHS["PURE_DIR"])
import verify_3ball as v3b  # noqa: E402
from ultra_valley_synth import (  # noqa: E402
    FULL,
    compute_base_ub_at_pt,
    extract_b2_299_subs,
    extract_closed_b2_subs,
    extract_nv0_subs,
    fit_pair_on_word,
    maxsat_signed_with_arg,
    parse_sep_output,
    score_spoke_cost,
    suffix9_set,
    write_rules_3b,
)


def eval_fitted_terms_at_pt(terms, pt):
    nd = 0
    for tsgn, cs in terms:
        if all(lo <= pt.get(vc, 9) <= hi for vc, lo, hi in cs):
            nd += tsgn
    return nd


def run_cached_sep_portable(
    rules_path, active_path, cuts_out, words_file=None, degs=None, b2_cap=16, threads=6, allow_chiral=False
):
    t0 = time.time()
    cmd = [
        PATHS["CACHED_BIN"],
        "--pool", PATHS["POOL_TXT"],
        "--rules", rules_path,
        "--active", active_path,
        "--cand-pool", PATHS["CAND_POOL"],
        "--cache", PATHS["EMB_CACHE"],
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


def run_strict_zero_trust_sep(rules_path, active_path, cuts_out, threads=6, allow_chiral=False, degs=None):
    """Unmodified zero-cache `fast_compress_3b --mode sep` referee check."""
    t0 = time.time()
    cmd = [
        PATHS["BIN_3B"],
        "--pool", PATHS["POOL_TXT"],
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
    res = parse_sep_output(p.returncode, p.stdout, p.stderr, round(time.time() - t0, 2))
    mdone = re.search(r"violated=(\d+)\s+thin=(\d+)", p.stdout)
    res["thin"] = int(mdone.group(2)) if mdone else None
    res["strict_pass"] = (
        res["rc"] == 0
        and res["violated"] == 0
        and res["thin"] == 0
        and (res["tail_d0"] is not None and res["tail_d0"] <= 30)
    )
    return res


class CoupledKarpManager:
    """Lazy exact point-Karp manager supporting multi-part coupled columns with mixed signs `(P_ret + P_push)`."""

    def __init__(self, scale_M, base_parts, allow_chiral=False):
        self.scale_M = scale_M
        self.allow_chiral = allow_chiral
        self.base_by_nu = collections.defaultdict(list)
        for p in base_parts:
            self.base_by_nu[p[1]].append(p)
        self.w10_cache = {}
        self.fit_cache = {}
        self.rows = []  # [(key, pt_clean)]
        self.row_idx = {}
        self.base_rhs_vals = []
        self.k_rows = []
        self.k_cols = []
        self.k_vals = []
        # Each entry: (pid, c, sub_parts_for_c) where each p in sub_parts_for_c has p[2]==0 and 9 in su[2].sp
        self.nv0_entries = []
        self.nv0_by_c = collections.defaultdict(list)

    def get_w10_base(self, key):
        if key not in self.w10_cache:
            a, b, c, d, e = key
            W10 = v3b.Window3Ball(10, [a, b, c, d, e, 5, 5, 5, 5, 5])
            pt, mt = v3b.build_ub_terms_3b(W10, self.base_by_nu)
            pw2 = [t for t in pt if t[3] == 2]
            mw2 = [t for t in mt if t[3] == 2]
            self.w10_cache[key] = (W10, (pw2, mw2))
        return self.w10_cache[key]

    def fit_subparts_on_5gram(self, key, pid, c, sub_parts):
        ck = (key, pid, c)
        if ck in self.fit_cache:
            return self.fit_cache[ck]
        a, b, c_k, d, e = key
        if c_k != c:
            self.fit_cache[ck] = ()
            return ()
        W10 = None
        matched = []  # [(sgn, cs), ...]
        for p in sub_parts:
            sgn = p[3]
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
                matched.append((sgn, res[0]))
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
        for pid, sub_parts in self.nv0_by_c.get(c, ()):
            matched = self.fit_subparts_on_5gram(key, pid, c, sub_parts)
            if not matched:
                continue
            coef = 0.0
            for sgn, cs in matched:
                if all(lo <= pt_clean.get(vc, 9) <= hi for vc, lo, hi in cs):
                    coef += float(sgn)
            if coef != 0.0:
                self.k_rows.append(ridx)
                self.k_cols.append(pid)
                self.k_vals.append(coef)
        return ridx, True

    def register_pair_karp(self, pid, parts):
        by_c = collections.defaultdict(list)
        for p in parts:
            if p[2] == 0 and (p[4][2][0][0] <= 9 <= p[4][2][0][1]):
                by_c[p[1]].append(p)
        for c, sub_parts in by_c.items():
            self.nv0_entries.append((pid, c, sub_parts))
            self.nv0_by_c[c].append((pid, sub_parts))
            for ridx, (r_key, pt_clean) in enumerate(self.rows):
                if r_key[2] != c:
                    continue
                matched = self.fit_subparts_on_5gram(r_key, pid, c, sub_parts)
                if not matched:
                    continue
                coef = 0.0
                for sgn, cs in matched:
                    if all(lo <= pt_clean.get(vc, 9) <= hi for vc, lo, hi in cs):
                        coef += float(sgn)
                if coef != 0.0:
                    self.k_rows.append(ridx)
                    self.k_cols.append(pid)
                    self.k_vals.append(coef)

    def seed_base_tight_rows(self, margin_from_max=20):
        """Pre-seed concrete 9-all points on 5-grams whose base CP is near max."""
        if not self.base_by_nu:
            # When base_parts is unlocked (empty fixed base), seed all 500 5-grams at default pt={}
            for c in range(5, 9):
                for a in range(5, 10):
                    for b in range(5, 10):
                        for d in range(5, 10):
                            for e in range(5, 10):
                                self.ensure_karp_row((a, b, c, d, e), {})
            return
        vals = []
        for c in range(5, 9):
            for a in range(5, 10):
                for b in range(5, 10):
                    for d in range(5, 10):
                        for e in range(5, 10):
                            key = (a, b, c, d, e)
                            v0 = self.eval_base_at_pt(key, {})
                            vals.append((v0, key))
        mx = max(v for v, _ in vals)
        for v0, key in vals:
            if v0 >= mx - margin_from_max:
                self.ensure_karp_row(key, {})

    def separate_exact_karp_violations(self, w_vec, cp_cap):
        cand_keys = set()
        active_by_c = collections.defaultdict(list)
        for pid, c, sub_parts in self.nv0_entries:
            wv = float(w_vec[pid])
            if wv <= 1e-7:
                continue
            active_by_c[c].append((pid, wv, sub_parts))
            for p in sub_parts:
                if p[3] > 0:
                    su = p[4]
                    for a in range(max(5, su[3][1][0]), min(9, su[3][1][1]) + 1):
                        for b in range(max(5, su[3][0][0]), min(9, su[3][0][1]) + 1):
                            for d in range(max(5, su[1][0][0]), min(9, su[1][0][1]) + 1):
                                for e in range(max(5, su[2][1][0]), min(9, su[2][1][1]) + 1):
                                    cand_keys.add((a, b, c, d, e))
        # If base was unlocked (base_by_nu empty), check all 500 5-grams touched by any positive rule!
        added_cuts = 0
        max_excess = 0.0
        for key in sorted(cand_keys):
            c = key[2]
            _, (pw2_base, mw2_base) = self.get_w10_base(key)
            pw2 = list(pw2_base)
            mw2 = list(mw2_base)
            for pid, wv, sub_parts in active_by_c.get(c, ()):
                matched = self.fit_subparts_on_5gram(key, pid, c, sub_parts)
                for sgn, cs in matched:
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


def register_single_pair(
    n_u, n_v, sgn, subs_u, subs_v, cost,
    cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral=False, tag_prefix="EX",
):
    if n_v > 0:
        if not (subs_u[2][0][0] <= n_v <= subs_u[2][0][1]):
            return 0
        if not (subs_v[0][0][0] <= n_u <= subs_v[0][0][1]):
            return 0
    k1 = ("SINGLE", n_u, n_v, sgn, subs_u, subs_v)
    k2 = ("SINGLE", n_u, n_v, sgn, v3b.mirror_subs_u(subs_u), v3b.mirror_subs_v(subs_v))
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
            (f"{tag_prefix}_{pid+1}a", n_u, n_v, sgn, k1[4], k1[5]),
            (f"{tag_prefix}_{pid+1}b", n_u, n_v, sgn, k2[4], k2[5]),
        ]
    cand_pairs.append(parts)
    pair_costs.append(cost)
    karp_mgr.register_pair_karp(pid, parts)
    return 1


def register_coupled_twohop_pair(
    L, su_ret, delta, cost,
    cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral=False, tag_prefix="TH",
):
    """Register a Kirchhoff-conserved two-hop column:
       P_ret  = (L, 0, -1, su_ret, ())   [spoke u withholds w from 9+ hub v]
       P_push = (L, 0, +1, su_push, ())  [spoke u immediately forwards w to sink v' at (2+delta)%L]
       Net charge change at intermediate spoke u is IDENTICALLY ZERO on every point!
    """
    sink_sp = su_ret[(2 + delta) % L][0]
    if sink_sp[1] > 8:
        return 0  # Only route to degree <= 8 sinks so W_10 Karp never increases!
    su_push = tuple(su_ret[(j + delta) % L] for j in range(L))

    mr_ret = v3b.mirror_subs_u(su_ret)
    mr_push = v3b.mirror_subs_u(su_push)

    k1 = ("TWOHOP", L, su_ret, su_push)
    k2 = ("TWOHOP", L, mr_ret, mr_push)
    canon = k1 if allow_chiral else min(k1, k2)
    if canon in pair_idx_by_key:
        pid = pair_idx_by_key[canon]
        if cost < pair_costs[pid]:
            pair_costs[pid] = cost
        return 0

    pid = len(cand_pairs)
    pair_idx_by_key[canon] = pid
    parts = []
    if allow_chiral:
        parts.append((f"{tag_prefix}_{pid+1}_r", L, 0, -1, su_ret, ()))
        parts.append((f"{tag_prefix}_{pid+1}_p", L, 0, +1, su_push, ()))
    else:
        if su_ret == mr_ret:
            parts.append((f"{tag_prefix}_{pid+1}_r", L, 0, -1, su_ret, ()))
        else:
            parts.append((f"{tag_prefix}_{pid+1}_ra", L, 0, -1, su_ret, ()))
            parts.append((f"{tag_prefix}_{pid+1}_rb", L, 0, -1, mr_ret, ()))
        if su_push == mr_push:
            parts.append((f"{tag_prefix}_{pid+1}_p", L, 0, +1, su_push, ()))
        else:
            parts.append((f"{tag_prefix}_{pid+1}_pa", L, 0, +1, su_push, ()))
            parts.append((f"{tag_prefix}_{pid+1}_pb", L, 0, +1, mr_push, ()))

    cand_pairs.append(parts)
    pair_costs.append(cost)
    karp_mgr.register_pair_karp(pid, parts)
    return 1


class FastPointMatrix:
    """Dart-4gram indexed point-witness matrix builder (O(1) amortized lookup per word)."""

    def __init__(self):
        self.word_cache = {}  # (wd, lstr) -> [W, lset, fitted_list, last_P, leaf_indices]
        self.pids_by_dart4 = collections.defaultdict(list)
        self.indexed_P = 0
        self.mat_rows = []
        self.mat_cols = []
        self.mat_vals = []

    def index_new_pairs(self, cand_pairs):
        P_n = len(cand_pairs)
        for pid in range(self.indexed_P, P_n):
            keys_pid = set()
            for p in cand_pairs[pid]:
                _, nu, nv, _, su, _ = p
                s1_lo, s1_hi = su[1][0]
                s2_lo, s2_hi = su[2][0]
                if nv > 0:
                    s2_lo = max(s2_lo, nv)
                    s2_hi = min(s2_hi, nv)
                s3_lo, s3_hi = su[3][0]
                if s2_lo > s2_hi:
                    continue
                for a in range(s1_lo, s1_hi + 1):
                    for b in range(s2_lo, s2_hi + 1):
                        for c in range(s3_lo, s3_hi + 1):
                            keys_pid.add((nu, a, b, c))
            for k4 in keys_pid:
                self.pids_by_dart4[k4].append(pid)
        self.indexed_P = P_n

    def ensure_word(self, wd, lstr):
        wkey = (wd, lstr)
        if wkey not in self.word_cache:
            W_obj = v3b.Window3Ball(wd, [int(ch) for ch in lstr])
            compat4 = set()
            dw = W_obj.d
            lnk = W_obj.link
            if 5 <= dw <= 8:
                for i_d in range(dw):
                    compat4.add((dw, lnk[(i_d - 1) % dw], lnk[i_d], lnk[(i_d + 1) % dw]))
            d_cl = min(dw, 9)
            for i_d in range(dw):
                L_d = lnk[i_d]
                if L_d <= 8:
                    compat4.add((L_d, lnk[(i_d + 1) % dw], d_cl, lnk[(i_d - 1) % dw]))
            self.word_cache[wkey] = [W_obj, set(lnk), [], 0, [], compat4]
        return self.word_cache[wkey]

    def sync(self, all_leaves, old_L, cand_pairs):
        self.index_new_pairs(cand_pairs)
        P_n = len(cand_pairs)
        for wentry in self.word_cache.values():
            W_w, lset_w, fitted_list, last_P, l_indices, compat4 = wentry
            if not l_indices:
                continue
            new_fitted = []
            if last_P < P_n:
                cand_pids_set = set()
                for k4 in compat4:
                    plist = self.pids_by_dart4.get(k4)
                    if plist:
                        s_i = 0 if last_P == 0 else bisect.bisect_left(plist, last_P)
                        if s_i < len(plist):
                            cand_pids_set.update(plist[s_i:])
                for pid in sorted(cand_pids_set):
                    terms = fit_pair_on_word(W_w, lset_w, cand_pairs[pid])
                    if terms:
                        new_fitted.append((pid, terms))
                if new_fitted:
                    for li in l_indices:
                        if li >= old_L:
                            break
                        pt_l = all_leaves[li][2]
                        for pid, terms in new_fitted:
                            nd = eval_fitted_terms_at_pt(terms, pt_l)
                            if nd != 0:
                                self.mat_rows.append(li)
                                self.mat_cols.append(pid)
                                self.mat_vals.append(float(nd))
                    fitted_list.extend(new_fitted)
                wentry[3] = P_n

            if fitted_list:
                for li in l_indices:
                    if li < old_L:
                        continue
                    pt_l = all_leaves[li][2]
                    for pid, terms in fitted_list:
                        nd = eval_fitted_terms_at_pt(terms, pt_l)
                        if nd != 0:
                            self.mat_rows.append(li)
                            self.mat_cols.append(pid)
                            self.mat_vals.append(float(nd))


def solve_sparse_simplex_master(
    L_n, P_n, mat_rows, mat_cols, mat_vals, lbs,
    pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M,
    w_prev=None, rw_l1_tau=0.0,
):
    """Simplex (`highs-ds`) + optional Reweighted-L1 sparsity + Lazy Exact Point-Karp."""
    A_leaf = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, P_n))
    c_lp = np.array(pair_costs, dtype=float)
    if rw_l1_tau > 0.0 and w_prev is not None and len(w_prev) > 0:
        n_old = min(len(w_prev), P_n)
        for p in range(n_old):
            c_lp[p] = c_lp[p] * (rw_l1_tau / (float(w_prev[p]) + rw_l1_tau))

    cap_use = float(cp_cap)
    ub_use = float(max_w)

    for _round in range(25):
        K_n = len(karp_mgr.rows)
        if K_n > 0:
            A_karp = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, P_n))
            b_karp = cap_use - np.array(karp_mgr.base_rhs_vals, dtype=float)
            A_ub = vstack([-A_leaf, A_karp], format="csc")
            b_ub = np.concatenate([-lbs, b_karp])
        else:
            A_karp = None
            b_karp = None
            A_ub = -A_leaf
            b_ub = -lbs

        # Use Dual Simplex ("highs-ds") so LP always picks an extreme vertex (sparse R!)
        lp_res = linprog(c=c_lp, A_ub=A_ub, b_ub=b_ub, bounds=(0, ub_use), method="highs-ds")
        if not lp_res.success:
            if cap_use < cp_cap_fb or ub_use < scale_M:
                cap_use = float(cp_cap_fb)
                ub_use = float(scale_M)
                continue
            return None, 1, lp_res, cap_use

        added_k, _ = karp_mgr.separate_exact_karp_violations(lp_res.x, cap_use)
        if added_k > 0:
            continue

        K_n = len(karp_mgr.rows)
        if K_n > 0:
            A_karp = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, P_n))
            b_karp = cap_use - np.array(karp_mgr.base_rhs_vals, dtype=float)

        w_int = np.rint(lp_res.x).astype(int)
        leaf_ok = (L_n == 0) or (np.max(lbs - (A_leaf @ w_int)) <= 1e-6)
        karp_ok = (K_n == 0) or (np.max((A_karp @ w_int) - b_karp) <= 1e-6)

        if not (leaf_ok and karp_ok):
            w_ceil = np.ceil(lp_res.x - 1e-7).astype(int)
            leaf_ok_c = (L_n == 0) or (np.max(lbs - (A_leaf @ w_ceil)) <= 1e-6)
            karp_ok_c = (K_n == 0) or (np.max((A_karp @ w_ceil) - b_karp) <= 1e-6)
            supp = np.where(lp_res.x > 1e-5)[0]
            if leaf_ok_c and karp_ok_c and len(supp) > 1200:
                w_int = w_ceil
            elif len(supp) <= 2500 and len(supp) > 0:
                A_s = A_leaf[:, supp]
                c_s = c_lp[supp] + 1e-3
                constraints = []
                if L_n > 0:
                    constraints.append(LinearConstraint(A_s, lbs, np.full(L_n, np.inf)))
                if K_n > 0:
                    K_s = A_karp[:, supp]
                    constraints.append(LinearConstraint(K_s, np.full(K_n, -np.inf), b_karp))
                m_res = milp(
                    c=c_s,
                    integrality=np.ones(len(supp), dtype=int),
                    bounds=Bounds(0, ub_use),
                    constraints=constraints,
                    options={"mip_rel_gap": 0.01, "time_limit": 12.0},
                )
                if m_res.success:
                    w_int = np.zeros(P_n, dtype=int)
                    for k_i, pid in enumerate(supp):
                        w_int[pid] = int(round(m_res.x[k_i]))
                elif leaf_ok_c and karp_ok_c:
                    w_int = w_ceil
                else:
                    if cap_use < cp_cap_fb or ub_use < scale_M:
                        cap_use = float(cp_cap_fb)
                        ub_use = float(scale_M)
                        continue
                    return None, lp_res, cap_use
            elif leaf_ok_c and karp_ok_c:
                w_int = w_ceil
            else:
                if cap_use < cp_cap_fb or ub_use < scale_M:
                    cap_use = float(cp_cap_fb)
                    ub_use = float(scale_M)
                    continue
                return None, lp_res, cap_use

        added_ki, _ = karp_mgr.separate_exact_karp_violations(w_int, cap_use)
        if added_ki > 0:
            continue
        return w_int, lp_res, cap_use

    return None, lp_res, cap_use


def extract_subs_maxvc_3b(W, h, anchor, dom_map, max_vc=499, keep_hats=True, keep_fans=True):
    """Exact 3-ball (`max_vc=499`, inspecting `300+` shared outer hats and `400+` outer fans) subs extractor."""
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(S)

    def dom_v(v):
        kind, val = W.deg_info(v)
        if kind == "dec":
            return (val, val)
        if kind == "open" or val > max_vc:
            return FULL
        s = dom_map.get(val)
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


def solve_anchored_simplex_master(
    L_n, P_n, mat_rows, mat_cols, mat_vals, lbs,
    pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M,
    w0_anchor, anchor_pen=0.60,
):
    """Anchored-Unlock Dual Simplex (`highs-ds`) + Lazy Exact Point-Karp:
    Minimizes `anchor_pen * sum_{b < B_n} |w_b - w0_anchor[b]| + sum_{p >= B_n} cost_p * w_p`.
    Preserves 100% of `w0_anchor` at untouched base rules while allowing surgical base adjustments!
    """
    B_n = len(w0_anchor)
    N_tot = P_n + B_n
    A_leaf_ext = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, N_tot))

    # Build 2 * B_n anchor rows: w_b - z_b <= w0_b and -w_b - z_b <= -w0_b
    anc_r, anc_c, anc_v, anc_rhs = [], [], [], []
    for b in range(B_n):
        r0, r1 = 2 * b, 2 * b + 1
        anc_r.extend([r0, r0, r1, r1])
        anc_c.extend([b, P_n + b, b, P_n + b])
        anc_v.extend([1.0, -1.0, -1.0, -1.0])
        w0_b = float(w0_anchor[b])
        anc_rhs.extend([w0_b, -w0_b])
    A_anc = csc_matrix((anc_v, (anc_r, anc_c)), shape=(2 * B_n, N_tot))
    b_anc = np.array(anc_rhs, dtype=float)

    c_ext = np.zeros(N_tot, dtype=float)
    c_ext[:B_n] = 1e-4  # tiny sparsity tie-breaker when downward shift is free
    if P_n > B_n:
        c_ext[B_n:P_n] = np.array(pair_costs[B_n:], dtype=float)
    c_ext[P_n:] = float(anchor_pen)

    cap_use = float(cp_cap)
    ub_use = float(max_w)

    for _round in range(25):
        ub_vec = np.full(N_tot, ub_use, dtype=float)
        for b in range(B_n):
            ub_vec[b] = max(ub_use, float(w0_anchor[b]))
        ub_vec[P_n:] = float(scale_M)
        bounds_ext = list(zip(np.zeros(N_tot), ub_vec))

        K_n = len(karp_mgr.rows)
        if K_n > 0:
            A_karp_ext = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, N_tot))
            b_karp = cap_use - np.array(karp_mgr.base_rhs_vals, dtype=float)
            A_ub = vstack([-A_leaf_ext, A_karp_ext, A_anc], format="csc")
            b_ub = np.concatenate([-lbs, b_karp, b_anc])
        else:
            A_ub = vstack([-A_leaf_ext, A_anc], format="csc")
            b_ub = np.concatenate([-lbs, b_anc])

        lp_res = linprog(c=c_ext, A_ub=A_ub, b_ub=b_ub, bounds=bounds_ext, method="highs-ds")
        if not lp_res.success:
            if cap_use < cp_cap_fb or ub_use < scale_M:
                cap_use = float(cp_cap_fb)
                ub_use = float(scale_M)
                continue
            return None, 1, lp_res, cap_use

        w_cont = lp_res.x[:P_n]
        added_k, _ = karp_mgr.separate_exact_karp_violations(w_cont, cap_use)
        if added_k > 0:
            continue

        A_leaf_p = A_leaf_ext[:, :P_n]
        K_n = len(karp_mgr.rows)
        if K_n > 0:
            A_karp_p = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, P_n))
            b_karp = cap_use - np.array(karp_mgr.base_rhs_vals, dtype=float)
        else:
            A_karp_p, b_karp = None, None

        w_int = np.rint(w_cont).astype(int)
        K_mult = 1
        leaf_ok = (L_n == 0) or (np.max(lbs - (A_leaf_p @ w_int)) <= 1e-6)
        karp_ok = (K_n == 0) or (np.max((A_karp_p @ w_int) - b_karp) <= 1e-6)

        if not (leaf_ok and karp_ok):
            # 1) Try exact rational denominator recovery (zero MILP, O(P_n) exact Simplex vertex scaling!)
            cand_Ks = [2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 60, 120, 240, 360, 840, 2520]
            nz_vals = [float(v) for v in w_cont if v > 1e-7]
            if nz_vals:
                lcm_k = 1
                for v in nz_vals:
                    lcm_k = math.lcm(lcm_k, Fraction(v).limit_denominator(500).denominator)
                    if lcm_k > 2500:
                        break
                if 1 < lcm_k <= 2500 and lcm_k not in cand_Ks:
                    cand_Ks.insert(0, lcm_k)

            found_k = False
            for k_try in cand_Ks:
                wk = np.rint(w_cont * float(k_try)).astype(int)
                lok = (L_n == 0) or (np.max(lbs * float(k_try) - (A_leaf_p @ wk)) <= 1e-5)
                kok = (K_n == 0) or (np.max((A_karp_p @ wk) - b_karp * float(k_try)) <= 1e-5)
                if lok and kok:
                    w_int = wk
                    K_mult = k_try
                    found_k = True
                    break

            if not found_k:
                # 2) Scale by K=100, fix all integer-settled variables, and solve tight-box [floor-3, ceil+3] MILP ONLY on fractional coords!
                k_try = 100
                w_sc = w_cont * float(k_try)
                w_base_k = np.rint(w_sc).astype(int)
                frac_idx = np.where(np.abs(w_sc - w_base_k) > 1e-3)[0]
                if len(frac_idx) == 0:
                    frac_idx = np.where(w_cont > 1e-5)[0][:200]
                if 0 < len(frac_idx) <= 1500:
                    w_fixed = w_base_k.copy()
                    w_fixed[frac_idx] = 0
                    rhs_leaf = lbs * float(k_try) - (A_leaf_p @ w_fixed) if L_n > 0 else None
                    rhs_karp = b_karp * float(k_try) - (A_karp_p @ w_fixed) if K_n > 0 else None
                    A_f = A_leaf_p[:, frac_idx] if L_n > 0 else None
                    K_f = A_karp_p[:, frac_idx] if K_n > 0 else None
                    lb_f = np.maximum(0, np.floor(w_sc[frac_idx]).astype(int) - 4)
                    ub_f = np.minimum(int(max(ub_use, float(scale_M)) * k_try), np.ceil(w_sc[frac_idx]).astype(int) + 4)
                    c_f = np.array([1e-3 if p < B_n else float(pair_costs[p]) for p in frac_idx], dtype=float)
                    cons_f = []
                    if L_n > 0:
                        cons_f.append(LinearConstraint(A_f, rhs_leaf, np.full(L_n, np.inf)))
                    if K_n > 0:
                        cons_f.append(LinearConstraint(K_f, np.full(K_n, -np.inf), rhs_karp))
                    m_res = milp(
                        c=c_f, integrality=np.ones(len(frac_idx), dtype=int),
                        bounds=Bounds(lb_f, ub_f), constraints=cons_f,
                        options={"mip_rel_gap": 0.01, "time_limit": 8.0},
                    )
                    if m_res.success:
                        w_fixed[frac_idx] = np.rint(m_res.x).astype(int)
                        w_int = w_fixed
                        K_mult = k_try
                        found_k = True

            if not found_k:
                if cap_use < cp_cap_fb or ub_use < scale_M:
                    cap_use = float(cp_cap_fb)
                    ub_use = float(scale_M)
                    continue
                return None, 1, lp_res, cap_use

        added_ki, _ = karp_mgr.separate_exact_karp_violations(w_int.astype(float) / float(K_mult), cap_use)
        if added_ki > 0:
            continue
        return w_int, K_mult, lp_res, cap_use

    return None, 1, lp_res, cap_use
