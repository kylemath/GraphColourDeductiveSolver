#!/usr/bin/env python3
"""
Paper 3 Final Closure v3 — `K_t2 + bb_hat5_only` (13 surgical `(B,B)` `hat=5` rules, ZERO H-t3,
ZERO 6v7 splits) + 3 Pure-1-Ring Face-Crowns (`8BB + 9BB + BBB`) + ALL 4,212 5-free `d=8` &
9,894 5-free `d=9` Static Cyclic Bounds + Exact `CAP_5G = 0.59992` (`d >= 15`)!

Why v3 fixes EVERY failure mode found in diag_01..diag_13:
  1. ZERO legacy RSST tier-3 rules (deleted `k=8,12,16,...` that starved `M0[8][(6,6,6)]`).
  2. ZERO `tier == 3` rules touching `H = {8, 9+}` and ZERO `6 vs 7` splits: only the `468`
     `(B,B)` `bb_hat5_only` rules with heavy `100x` L1 penalty (diag_13 proved only `13` rules,
     `L1 = 0.712`, drop `+0.071774 -> +0.000000`!).
  3. PERMANENT exact cyclic bounds on ALL `4,212` `5`-free `d = 8` words and ALL `9,894` `5`-free
     `d = 9` words (100% mathematically necessary for irreducible hyperbolic patches like `[6^8]`,
     `[7^9]`, `[7^10]`) + gentle excess regularizer on `e8, e9` -> prevents `d = 8..14` blowup!
  4. ALL 3 pure-1-ring, zero-`I`-leak face-crowns (`8BB + 9BB + BBB`, `1,904` vars, `34,989` alive
     inequalities, active-setted).
  5. Blazing-fast active-set LP (`~18s`/sub-round, pre-seeded new shells, aggressive slack trim) +
     exact `14`-thread C++ B&B (`fast_hb_bnb`, `node_cap = 0`) across ALL `d = 5..14` + `cpp_cp5`!
  6. Strict dual-barrier exit: if `z_pure > 2e-5`, immediately saves the Farkas dual support & stops!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import itertools
import json
import math
from pathlib import Path
import pickle
import sys
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)
warnings.filterwarnings("ignore", message=".*Unrecognized options.*")
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix, vstack as sp_vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
P3 = OUT / "paper3_final_closure"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    cpp_cp5,
    cpp_eval_words_per_shift,
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import (
    load_crown12_9BB,
    load_crown12_BBB,
    corner_9bb_ids_for_word,
    corner_bbb_ids_for_word,
)

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
V4_SEED_PKL = EXP / "step2v_v4_state.pkl"
STATE_PKL = P3 / "paper3_v3_state.pkl"
SCALE_FIN = 720_720
CAP_5G = 0.59992
N_BNB_THREADS = 14


def gen_5free_words(d: int) -> list[list[int]]:
    seen = set(); out = []
    for w in itertools.product((6, 7, 8, 9), repeat=d):
        if min(w) > 7: continue
        wr = w[::-1]
        cw = min([w[i:] + w[:i] for i in range(d)] + [wr[i:] + wr[:i] for i in range(d)])
        if cw not in seen:
            seen.add(cw); out.append(list(cw))
    return out


def main() -> None:
    t0 = time.time()

    # 1. Load all 3 pure-1-ring face-crown tables
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb
    inv_c8 = [None] * n_c8
    for k, i in c6_id.items(): inv_c8[i] = k
    inv_c9 = [None] * n_c9
    for k, i in k9_id.items(): inv_c9[i] = k
    inv_cb = [None] * n_cb
    for k, i in kb_id.items(): inv_cb[i] = k

    # 2. Load vetted DW I-extreme points (32 vetted EPs)
    _, eks, fks, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    # 3. Build basis: STRICTLY K_t2 + bb_hat5_only (K = 8,657; ZERO 6v7 splits, ZERO H-t3, ZERO legacy t3!)
    b8367, _, _, _ = build_airtight_hb_basis_8367()
    K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
    K_full = len(hb_basis)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)

    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]
    rsst8_plain = defaultdict(list)
    for rl in rsst8_rls_10: rsst8_plain[rl[0]].append(rl)

    is_nu8_f = np.array([hb_basis[k][1] == 8 for k in range(K_full)], dtype=bool)
    hits_8_f = np.zeros(K_full, dtype=bool); hits_9_f = np.zeros(K_full, dtype=bool)
    has_sp3_f = np.zeros(K_full, dtype=bool); has_hf_f = np.zeros(K_full, dtype=bool)
    tier_f = np.zeros(K_full, dtype=np.int32)
    is_hat5_only_f = np.zeros(K_full, dtype=bool)
    for k, sc in enumerate(hb_basis):
        for ck, v in sc[3]:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8_f[k] = True
                if v[2] >= 9: hits_9_f[k] = True
            if ck == ".sp" and v[0] == 3: has_sp3_f[k] = True
            if ck in (".hat", ".fan"): has_hf_f[k] = True
        if has_hf_f[k]:
            is_b = all((v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
                       for ck, v in sc[3] if ck in (".hat", ".fan"))
            tier_f[k] = 2 if is_b else 3
            if tier_f[k] == 3:
                is_hat5_only_f[k] = all(
                    ((v[1], v[2]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9))) if ck == ".hat"
                    else ((v[2], v[3]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9)))
                    for ck, v in sc[3] if ck in (".hat", ".fan")
                )
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in sc[3]):
            tier_f[k] = 1

    is_bb_hat5_f = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3) & is_hat5_only_f
    keep_mask = (tier_f <= 2) | is_bb_hat5_f
    active_ks = np.flatnonzero(keep_mask).tolist()
    g2l = {k: i for i, k in enumerate(active_ks)}
    K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]
    loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]
    loc_is_nu8 = is_nu8_f[active_ks]
    loc_hits_8 = hits_8_f[active_ks]; loc_hits_9 = hits_9_f[active_ks]
    loc_h89 = loc_hits_8 | loc_hits_9
    loc_hf = has_hf_f[active_ks]
    loc_broad = loc_h89 & loc_hf & (~has_sp3_f[active_ks])
    loc_nu8_2r = loc_is_nu8 & loc_hf
    loc_w0 = np.array([float(hb_w0[k]) if tier_f[k] <= 1 else 0.0 for k in active_ks], dtype=np.float64)
    loc_w0[loc_nu8_2r] = 0.0

    # Tier sparsity multipliers: 100x on the 468 bb_hat5_only rules so only ~10-25 surgical rules activate!
    tier_l1_mult = np.array([1.0, 2.0, 10.0, 100.0])[loc_tier].astype(np.float64)

    unit_by_nu_tgt: dict[tuple[int, int], list[tuple[int, list]]] = defaultdict(list)
    for k_loc, rls in enumerate(loc_units):
        nu = rls[0][0]
        lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, lo), min(9, hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_loc, rls))

    # Exact 3-gram envelopes env8 & env9 + legacy M0[8], M0[9] for gentle excess tie-breaker!
    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_basis, loc_units, rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    ek8, tg8, tid8_map, env8_rows = envs[8]
    ek9, tg9, tid9_map, env9_rows = envs[9]
    n_u8, n_m8 = len(ek8), len(tg8)
    n_u9, n_m9 = len(ek9), len(tg9)

    M0_vec = {}
    for td, tg_loc in ((8, tg8), (9, tg9)):
        ek_f, tg_f, tid_f, rows_f = build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain)
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        m0 = np.minimum(m0, CAP_5G if td == 9 else 10.0)
        M0_vec[td] = np.array([float(m0[tid_f[tg]]) for tg in tg_loc], dtype=np.float64)

    # 4. Prebuild permanent 5-free d=8 (4,212) & 5-free d=9 (9,894) cyclic bounds!
    w8_5f = gen_5free_words(8); w9_5f = gen_5free_words(9)
    d9_5f_rows = list({tuple(sorted(Counter(
        tid9_map[(min(lk[(i - 1) % 9], lk[(i + 1) % 9]), lk[i], max(lk[(i - 1) % 9], lk[(i + 1) % 9]))]
        for i in range(9) if lk[i] <= 8
    ).items())) for lk in w9_5f})

    out8_by_tgt: dict[int, list[tuple[int, list]]] = defaultdict(list)
    for k_loc in range(K):
        if loc_is_nu8[k_loc] and not loc_hf[k_loc]:
            rls = loc_units[k_loc]
            lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
            for td in range(max(5, lo), min(9, hi) + 1): out8_by_tgt[td].append((k_loc, rls))

    d8_5f_sigs = set()
    for lk in w8_5f:
        mc = Counter(tid8_map[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))] for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        oc = Counter()
        for i in range(8):
            for k_loc, rls in out8_by_tgt.get(min(9, lk[i]), ()):
                for rl in rls:
                    rf = fit(True, i, rl)
                    if rf is not None and len(rf[1]) == 0: oc[k_loc] += 1
        fc = corner_c6_ids_for_word(8, lk, c6_id)
        d8_5f_sigs.add((tuple(sorted(mc.items())), tuple(sorted(oc.items())), tuple(sorted(fc.items()))))
    d8_5f_rows = list(d8_5f_sigs)

    # Also build FC_all for all 34,989 alive crowns
    ip_fc = [0]; ix_fc = []; dt_fc = []; rb_fc = []
    for ka, kb, kc in alive_8bb:
        for cid, mult in Counter((ka, kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(n_c8 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c8 + n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)
    n_fc_tot = len(rb_fc)

    def combined_crown_cnt(d: int, lk: list[int]) -> Counter:
        cnt = Counter()
        for cid, m in corner_c6_ids_for_word(d, lk, c6_id).items(): cnt[cid] += m
        if d <= 7:
            for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): cnt[n_c8 + cid] += m
            for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): cnt[n_c8 + n_c9 + cid] += m
        return cnt

    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    wB_raw = w5_all + w6_all + w7_all
    wB_fcnt = [combined_crown_cnt(d, lk) for d, lk in wB_raw]

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    w8_fcnt = [combined_crown_cnt(8, lk) for lk in w8_all]
    w8_tids = [
        [tid8_map[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))]
         for i in range(8) if lk[i] <= 8]
        for lk in w8_all
    ]
    w8_out_terms = []
    for lk in w8_all:
        fit = gfp._make_sym_fitter(8, lk)
        oc = Counter()
        for i in range(8):
            for k_loc, rls in out8_by_tgt.get(min(9, lk[i]), ()):
                for rl in rls:
                    if fit(True, i, rl) is not None: oc[k_loc] += 1
        w8_out_terms.append(list(oc.items()))

    def quantize_crowns(f_vec: np.ndarray):
        f8 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_vec[:n_c8].tolist()]
        min8 = min(f8[ka] + f8[kb] + f8[kc] for ka, kb, kc in alive_8bb)
        if min8 < 0: f8 = [x + ((-min8 + 2) // 3) for x in f8]
        f9 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_vec[n_c8:n_c8 + n_c9].tolist()]
        min9 = min(f9[kb] + f9[kc] for kb, kc in alive_9bb)
        if min9 < 0: f9 = [x + ((-min9 + 1) // 2) for x in f9]
        fb = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_vec[n_c8 + n_c9:].tolist()]
        minb = min(sum(fb[c] for c in tup) for tup in alive_bbb)
        if minb < 0: fb = [x + (-minb) for x in fb]
        return f8, f9, fb, f8 + f9 + fb

    def q_crown_for_cnt(cnt: Counter, f_all_int: list[int]) -> int:
        return sum(mult * f_all_int[cid] for cid, mult in cnt.items())

    def blended_seam_int(alpha_vec: np.ndarray):
        be_f = sum(float(alpha_vec[m]) * ep_data[m]["be"] for m in range(M))
        bf_f = sum(float(alpha_vec[m]) * ep_data[m]["bf"] for m in range(M))
        tau_f = sum(float(alpha_vec[m]) * ep_data[m]["tau"] for m in range(M))
        be_i = {ek: int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for ek, v in zip(eks, be_f.tolist())}
        bf_i = {}
        for fk, v in zip(fks, bf_f.tolist()):
            iv = int(math.ceil((max(0.0, float(v)) + 1e-6) * SCALE_FIN))
            if iv % 2 == 1: iv += 1
            bf_i[fk] = iv
        tau_i = [int(math.ceil((max(0.0, float(v)) + 1e-6) * SCALE_FIN)) for v in tau_f.tolist()]
        return be_f, bf_f, tau_f, (be_i, bf_i, tau_i)

    def d8_static_screen(w_loc: np.ndarray, f_all_int: list[int]) -> list[int]:
        m8_ub = np.full(n_m8, -1e9)
        for tid, r8_c, rd in env8_rows:
            v = r8_c + sum(val * (max(0.0, float(w_loc[ek8[iv]])) if kind == "u" else float(w_loc[iv])) for (kind, iv), val in rd.items())
            if v > m8_ub[tid]: m8_ub[tid] = v
        need = []
        for wi in range(len(w8_all)):
            inc = sum(float(m8_ub[tid]) for tid in w8_tids[wi])
            out_v = sum(mult * float(w_loc[k_loc]) for k_loc, mult in w8_out_terms[wi])
            qf = q_crown_for_cnt(w8_fcnt[wi], f_all_int) / SCALE_FIN
            if -2.0 + inc - out_v + qf > -0.002:
                need.append(wi)
        return need

    # 5. Shell store + active sets
    shell_rows: list[tuple[dict[int, float], float]] = []
    shell_fcnts: list[Counter] = []
    shell_seams: list[list[float]] = []
    shell_meta: list[tuple[int, float]] = []
    raw_shell_store: list[dict] = []
    shell_keys: set[tuple] = set()
    act_by_d: dict[int, set[tuple[int, ...]]] = {d: set() for d in (8, 9, 10, 11, 12, 13, 14)}
    word_cache: dict[tuple[int, tuple[int, ...]], tuple] = {}
    active_sh_set: set[int] = set()
    active_5f_set: set[int] = set()

    def get_word_info(d: int, lk_t: tuple[int, ...]):
        info = word_cache.get((d, lk_t))
        if info is not None: return info
        lk = list(lk_t); fit = gfp._make_sym_fitter(d, lk)
        r8_all = []
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None: r8_all.append((-f[0] / 10.0, f[1]))
        for i in range(d):
            if lk[i] <= 7:
                for rl in rsst8_plain.get(lk[i], ()):
                    f = fit(False, i, rl)
                    if f is not None: r8_all.append((+f[0] / 10.0, f[1]))
        b_all = []
        if d <= 8:
            for i in range(d):
                for col, rls in unit_by_nu_tgt.get((d, min(9, lk[i])), ()):
                    for rl in rls:
                        rs = fit(True, i, rl)
                        if rs is not None: b_all.append((col, -1.0, rs[1]))
        for i in range(d):
            if lk[i] <= 8:
                for col, rls in unit_by_nu_tgt.get((lk[i], min(9, d)), ()):
                    for rl in rls:
                        rs = fit(False, i, rl)
                        if rs is not None: b_all.append((col, +1.0, rs[1]))
        ep_terms = [
            exact_seam_terms_for_word(d, lk, ep_data[m]["be_lp"], ep_data[m]["bf_lp"], ep_data[m]["tau_lp"])
            if (d <= 7 and max(lk) >= 8) else () for m in range(M)
        ]
        info = (r8_all, b_all, ep_terms, combined_crown_cnt(d, lk))
        word_cache[(d, lk_t)] = info
        return info

    def add_shells_batch(wlist: list[dict], activate_top: int = 3000) -> int:
        new_idxs = []
        for s in wlist:
            d = int(s["d"]); lk_t = tuple(int(x) for x in s["link"])
            sh_i = {int(k): int(v) for k, v in s["witness_shell"].items()}
            key = (d, lk_t, tuple(sorted(sh_i.items())))
            if key in shell_keys: continue
            shell_keys.add(key)
            if d in act_by_d: act_by_d[d].add(lk_t)
            r8_all, b_all, ep_terms, fcnt = get_word_info(d, lk_t)
            tot = float(6 - d) + sum(val for val, cnds in r8_all if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds))
            rd: dict[int, float] = {}
            for col, sgn, cnds in b_all:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                    v = rd.get(col, 0.0) + sgn
                    if v == 0.0: rd.pop(col, None)
                    else: rd[col] = v
            sm_vec = [sum(ws for ws, cs in ep_terms[m] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
                      for m in range(M)]
            idx_new = len(shell_rows)
            shell_rows.append((rd, tot)); shell_fcnts.append(fcnt); shell_seams.append(sm_vec)
            shell_meta.append((d, 0.0)); raw_shell_store.append({"d": d, "link": list(lk_t), "witness_shell": sh_i})
            new_idxs.append((s.get("witness_q_with_seam", 0), idx_new))
        if new_idxs and active_sh_set:
            new_idxs.sort(reverse=True)
            for _, ii in new_idxs[:activate_top]: active_sh_set.add(ii)
        return len(new_idxs)

    if STATE_PKL.exists():
        with open(STATE_PKL, "rb") as f: st = pickle.load(f)
        shell_rows = st["shell_rows"]; shell_fcnts = st["shell_fcnts"]; shell_seams = st["shell_seams"]
        shell_meta = st["shell_meta"]; raw_shell_store = st["raw_shell_store"]; act_by_d = st["act_by_d"]
        w_prev = st["w_prev"]; f_prev = st["f_prev"]; alpha_prev = st["alpha_prev"]
        active_fc_set: set[int] = set(st["active_fc_set"])
        for raw in raw_shell_store:
            shell_keys.add((int(raw["d"]), tuple(int(x) for x in raw["link"]), tuple(sorted((int(k), int(v)) for k, v in raw["witness_shell"].items()))))
        print(f"Resumed {STATE_PKL.name}: {len(shell_rows):,} shells, act_by_d={ {d: len(s) for d, s in act_by_d.items()} } [{time.time()-t0:.1f}s]", flush=True)
    else:
        with open(V4_SEED_PKL, "rb") as f: v4 = pickle.load(f)
        c_cache = {}
        for idx, (rd_g, b0) in enumerate(v4["shell_rows"]):
            raw = v4["raw_shell_store"][idx]
            d = int(raw["d"]); lk_t = tuple(int(x) for x in raw["link"])
            sh_i = {int(k): int(v) for k, v in raw["witness_shell"].items()}
            key = (d, lk_t, tuple(sorted(sh_i.items())))
            if key in shell_keys: continue
            shell_keys.add(key)
            if d in act_by_d: act_by_d[d].add(lk_t)
            rd_loc = {g2l[kg]: vg for kg, vg in rd_g.items() if kg in g2l}
            if (d, lk_t) not in c_cache: c_cache[(d, lk_t)] = combined_crown_cnt(d, list(lk_t))
            shell_rows.append((rd_loc, float(b0))); shell_fcnts.append(c_cache[(d, lk_t)])
            shell_seams.append(list(v4["shell_seams"][idx])); shell_meta.append((d, 0.0))
            raw_shell_store.append({"d": d, "link": list(lk_t), "witness_shell": sh_i})
        w_prev = loc_w0.copy()
        f_prev = np.zeros(n_f_tot, dtype=np.float64)
        alpha_prev = np.full(M, 1.0 / M, dtype=np.float64)
        active_fc_set = set(range(0, len(alive_8bb), 14))
        active_fc_set.update(range(len(alive_8bb), n_fc_tot, 4))
        print(f"Seeded v3 from v4: {len(shell_rows):,} shells, K={K} (bb_hat5=468, ZERO H-t3!), 5f=({len(d8_5f_rows)},{len(d9_5f_rows)}) [{time.time()-t0:.1f}s]", flush=True)

    def save_state():
        tmp = P3 / "paper3_v3_state.pkl.tmp"
        with open(tmp, "wb") as f:
            pickle.dump({
                "shell_rows": shell_rows, "shell_fcnts": shell_fcnts, "shell_seams": shell_seams,
                "shell_meta": shell_meta, "raw_shell_store": raw_shell_store, "act_by_d": act_by_d,
                "w_prev": w_prev, "f_prev": f_prev, "alpha_prev": alpha_prev,
                "active_fc_set": sorted(active_fc_set),
            }, f, protocol=pickle.HIGHEST_PROTOCOL)
        tmp.replace(STATE_PKL)

    # Prebuild static CSR for the 14,106 permanent 5-free cyclic rows (indices in (w, m8, m9, f, z))!
    n_5f_tot = len(d8_5f_rows) + len(d9_5f_rows)
    if not active_5f_set:
        active_5f_set.update(range(0, n_5f_tot, max(1, n_5f_tot // 2200)))

    def build_shell_matrices():
        ns = len(shell_rows)
        ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
        b0_v = np.empty(ns); rhs_v = np.empty(ns); d_v = np.empty(ns, dtype=np.int32)
        for i in range(ns):
            rd, b0 = shell_rows[i]
            for k, v in rd.items(): ix.append(k); dt.append(v)
            ip.append(len(ix))
            for cid, mult in shell_fcnts[i].items(): fix.append(cid); fdt.append(float(mult))
            fip.append(len(fix))
            b0_v[i] = b0; d_v[i] = shell_meta[i][0]; rhs_v[i] = shell_meta[i][1]
        S = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(ns, K))
        F = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(ns, n_f_tot))
        sm = np.array(shell_seams, dtype=np.float64)
        return S, F, sm, b0_v, rhs_v, d_v

    def solve_master_v3(
        w_anc, f_anc,
        margin_d58=0.00015, margin_d9=0.00025,
        lam_l1_0=0.02, lam_prox=0.025,
        lam_f_l1=0.01, lam_f_prox=0.02,
        lam_E=1.5,
        delta=0.60, f_delta=0.35, w_box=1.60, f_box=0.75,
    ):
        S_all, F_all, sm_all, b0_all, rhs_all, d_all = build_shell_matrices()
        ns = len(shell_rows)
        is_pure = (lam_l1_0 == 0.0 and lam_prox == 0.0 and lam_f_l1 == 0.0 and lam_f_prox == 0.0 and lam_E == 0.0)

        w_lo = np.zeros(K); w_hi = np.zeros(K)
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_nu8_2r[k]:
                w_lo[k] = 0.0; w_hi[k] = 0.0
            else:
                w_lo[k] = w0 - w_box
                w_hi[k] = min(w0, w0 + w_box) if loc_broad[k] else (w0 + w_box)
        w_anc_clip = np.clip(w_anc, w_lo, w_hi)
        f_anc_clip = np.clip(f_anc, -f_box, f_box)

        # Vars: dw_p[K], dw_m[K], alpha[M], z[1], u8, m8, e8, u9, m9, e9, f[n_f], (+ tw0, tf, tf0)
        off_wp = 0; off_wm = K; off_al = 2 * K; off_z = 2 * K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + n_u8; off_e8 = off_m8 + n_m8
        off_u9 = off_e8 + n_m8; off_m9 = off_u9 + n_u9; off_e9 = off_m9 + n_m9
        off_f = off_e9 + n_m9
        cur = off_f + n_f_tot
        if not is_pure:
            off_tw0 = cur; cur += K
            off_tf = cur; cur += n_f_tot
            off_tf0 = cur; cur += n_f_tot
        nvars = cur

        c = np.zeros(nvars)
        c[off_z] = 1.0 if is_pure else 1000.0
        if not is_pure:
            c[off_wp:off_wp + K] = lam_prox * tier_l1_mult
            c[off_wm:off_wm + K] = lam_prox * tier_l1_mult
            c[off_tw0:off_tw0 + K] = lam_l1_0 * tier_l1_mult
            c[off_tf:off_tf + n_f_tot] = lam_f_prox
            c[off_tf0:off_tf0 + n_f_tot] = lam_f_l1
            c[off_e8:off_e8 + n_m8] = lam_E
            c[off_e9:off_e9 + n_m9] = lam_E

        bnds = (
            [(0.0, min(delta, float(w_hi[k] - w_anc_clip[k]))) for k in range(K)]
            + [(0.0, min(delta, float(w_anc_clip[k] - w_lo[k]))) for k in range(K)]
            + [(0.0, 1.0)] * M + [(0.0, None)]
            + [(0.0, None)] * n_u8 + [(-2.0, 2.0)] * n_m8 + [(0.0, None)] * n_m8
            + [(0.0, None)] * n_u9 + [(-2.0, CAP_5G)] * n_m9 + [(0.0, None)] * n_m9
            + [(max(-f_box, float(f_anc_clip[i]) - f_delta), min(f_box, float(f_anc_clip[i]) + f_delta)) for i in range(n_f_tot)]
        )
        if not is_pure:
            bnds += [(0.0, None)] * (K + 2 * n_f_tot)

        # Core: env8 + env9 + e8/e9 + L1 epigraphs
        ri = []; cj = []; vl = []; rb = []; rs = 0
        for ek_t, off_ut, off_mt, off_et, m0_v, rows_t in (
            (ek8, off_u8, off_m8, off_e8, M0_vec[8], env8_rows),
            (ek9, off_u9, off_m9, off_e9, M0_vec[9], env9_rows),
        ):
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs, rs]); cj.extend([off_wp + k, off_wm + k, off_ut + i]); vl.extend([1.0, -1.0, -1.0])
                rb.append(-float(w_anc_clip[k])); rs += 1
            for tid in range(len(m0_v)):
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_et + tid]); vl.extend([1.0, -1.0])
                rb.append(float(m0_v[tid])); rs += 1
            for tid, r8_c, rd in rows_t:
                cst = r8_c
                for (kind, iv), val in rd.items():
                    if kind == "w":
                        ri.extend([rs, rs]); cj.extend([off_wp + iv, off_wm + iv]); vl.extend([val, -val])
                        cst += val * float(w_anc_clip[iv])
                    else:
                        ri.append(rs); cj.append(off_ut + iv); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0])
                rb.append(-cst); rs += 1

        if not is_pure:
            idx_k = np.arange(K, dtype=np.int32); idx_f = np.arange(n_f_tot, dtype=np.int32)
            r0 = rs; d_w0 = w_anc_clip - loc_w0
            r_w = np.concatenate([np.repeat(r0 + idx_k, 3), np.repeat(r0 + K + idx_k, 3)])
            c_w = np.concatenate([
                np.column_stack([off_wp + idx_k, off_wm + idx_k, off_tw0 + idx_k]).ravel(),
                np.column_stack([off_wp + idx_k, off_wm + idx_k, off_tw0 + idx_k]).ravel(),
            ])
            v_w = np.concatenate([np.tile([1.0, -1.0, -1.0], K), np.tile([-1.0, 1.0, -1.0], K)])
            b_w = np.concatenate([-d_w0, d_w0])
            r1 = r0 + 2 * K
            r_f = np.concatenate([
                np.repeat(r1 + idx_f, 2), np.repeat(r1 + n_f_tot + idx_f, 2),
                np.repeat(r1 + 2 * n_f_tot + idx_f, 2), np.repeat(r1 + 3 * n_f_tot + idx_f, 2),
            ])
            c_f = np.concatenate([
                np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel(),
                np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel(),
                np.column_stack([off_f + idx_f, off_tf0 + idx_f]).ravel(),
                np.column_stack([off_f + idx_f, off_tf0 + idx_f]).ravel(),
            ])
            v_f = np.concatenate([
                np.tile([1.0, -1.0], n_f_tot), np.tile([-1.0, -1.0], n_f_tot),
                np.tile([1.0, -1.0], n_f_tot), np.tile([-1.0, -1.0], n_f_tot),
            ])
            b_f = np.concatenate([f_anc_clip, -f_anc_clip, np.zeros(n_f_tot), np.zeros(n_f_tot)])
            rs = r1 + 4 * n_f_tot
            A_core = csc_matrix(
                (np.concatenate([np.array(vl), v_w, v_f]),
                 (np.concatenate([np.array(ri, dtype=np.int32), r_w, r_f]),
                  np.concatenate([np.array(cj, dtype=np.int32), c_w, c_f]))),
                shape=(rs, nvars),
            )
            b_core = np.concatenate([np.array(rb), b_w, b_f])
        else:
            A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
            b_core = np.array(rb)

        # Build CSR for permanent 14,106 5-free cyclic rows!
        r5_i = []; c5_j = []; v5_l = []; b5_r = []; r5 = 0
        for mc, oc, fc in d8_5f_rows:
            cst = 0.0
            for tid, mult in mc: r5_i.append(r5); c5_j.append(off_m8 + tid); v5_l.append(float(mult))
            for k, mult in oc:
                r5_i.extend([r5, r5]); c5_j.extend([off_wp + k, off_wm + k]); v5_l.extend([-float(mult), +float(mult)])
                cst -= float(mult) * float(w_anc_clip[k])
            for cid, mult in fc: r5_i.append(r5); c5_j.append(off_f + cid); v5_l.append(float(mult))
            r5_i.append(r5); c5_j.append(off_z); v5_l.append(-1.0)
            b5_r.append(2.0 - margin_d58 - cst); r5 += 1
        for mc in d9_5f_rows:
            for tid, mult in mc: r5_i.append(r5); c5_j.append(off_m9 + tid); v5_l.append(float(mult))
            r5_i.append(r5); c5_j.append(off_z); v5_l.append(-1.0)
            b5_r.append(3.0 - margin_d9); r5 += 1
        A_5f_all = csr_matrix((np.array(v5_l), (np.array(r5_i, dtype=np.int32), np.array(c5_j, dtype=np.int32))), shape=(r5, nvars))
        b_5f_all = np.array(b5_r)

        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0])
        margins = np.where(d_all >= 9, margin_d9, margin_d58)
        b_sh_all = rhs_all - margins - b0_all - (S_all @ w_anc_clip)

        if not active_sh_set:
            v0 = (S_all @ w_anc_clip + F_all @ f_anc_clip + b0_all + sm_all @ alpha_prev) - (rhs_all - margins)
            active_sh_set.update(np.argsort(-v0)[:min(ns, 5500)].tolist())
            for dd in (8, 9):
                di = np.flatnonzero(d_all == dd)
                if len(di) > 0: active_sh_set.update(di[np.argsort(-v0[di])[:min(len(di), 1000)]].tolist())

        w_out = w_anc_clip; f_out = f_anc_clip; a_out = alpha_prev; z_out = 1.0
        idx_a = np.array([], dtype=np.int32); res = None
        viol_tol = 4e-5 if (not is_pure and margin_d58 >= 1e-4) else 1e-5
        for as_rnd in range(14):
            ts_r = time.time()
            idx_a = np.array(sorted(active_sh_set), dtype=np.int32)
            idx_5f = np.array(sorted(active_5f_set), dtype=np.int32)
            idx_fc = np.array(sorted(active_fc_set), dtype=np.int32)
            na = len(idx_a); n5 = len(idx_5f); nfc = len(idx_fc)

            Sa = S_all[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); sma = sm_all[idx_a]
            sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, -Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                 (np.concatenate([Sa.row, Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                  np.concatenate([off_wp + Sa.col, off_wm + Sa.col, off_f + Fa.col,
                                  (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                shape=(na, nvars),
            )
            FCa = FC_all[idx_fc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
            A_ub = sp_vstack([A_sh, A_5f_all[idx_5f].tocsc(), A_fc, A_core], format="csc")
            b_ub = np.concatenate([b_sh_all[idx_a], b_5f_all[idx_5f], b_fc_all[idx_fc], b_core])
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-6})
            if not res.success:
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ds")
            assert res.success, f"LP failed: {res.message}"
            x = res.x
            w_out = w_anc_clip + x[off_wp:off_wp + K] - x[off_wm:off_wm + K]
            f_out = x[off_f:off_f + n_f_tot]
            a_out = np.maximum(0.0, x[off_al:off_al + M]); a_out /= a_out.sum()
            z_out = float(x[off_z])
            if (not is_pure) and z_out > 2.5e-5:
                print(f"    [stage-bail as={as_rnd} na={na} n5={n5} nfc={nfc} z={z_out:.5f} dt={time.time()-ts_r:.1f}s]", flush=True)
                break

            v_sh = (S_all @ w_out + F_all @ f_out + b0_all + sm_all @ a_out - z_out) - (rhs_all - margins)
            v_5f = (A_5f_all @ x) - b_5f_all
            v_fc = (FC_all @ f_out) - b_fc_all
            new_sh = np.array([int(i) for i in np.flatnonzero(v_sh > viol_tol) if int(i) not in active_sh_set], dtype=np.int32)
            new_5f = np.array([int(i) for i in np.flatnonzero(v_5f > viol_tol) if int(i) not in active_5f_set], dtype=np.int32)
            new_fc = np.array([int(i) for i in np.flatnonzero(v_fc > viol_tol) if int(i) not in active_fc_set], dtype=np.int32)
            e8_s = float(x[off_e8:off_e8 + n_m8].sum()); e9_s = float(x[off_e9:off_e9 + n_m9].sum())
            print(f"    [as={as_rnd} na={na} n5={n5} nfc={nfc} z={z_out:.5f} E=({e8_s:.2f},{e9_s:.2f}) +({len(new_sh)},{len(new_5f)},{len(new_fc)}) dt={time.time()-ts_r:.1f}s]", flush=True)
            if len(new_sh) == 0 and len(new_5f) == 0 and len(new_fc) == 0:
                if len(active_sh_set) > 7500:
                    cand = idx_a[v_sh[idx_a] > -0.005]
                    if len(cand) >= 3500: active_sh_set.clear(); active_sh_set.update(cand.tolist())
                if len(active_5f_set) > 3000:
                    cand5 = idx_5f[v_5f[idx_5f] > -0.005]
                    if len(cand5) >= 800: active_5f_set.clear(); active_5f_set.update(cand5.tolist())
                if len(active_fc_set) > 5000:
                    candf = idx_fc[v_fc[idx_fc] > -0.005]
                    if len(candf) >= 1800: active_fc_set.clear(); active_fc_set.update(candf.tolist())
                break
            if len(new_sh) > 0: active_sh_set.update(new_sh[np.argsort(-v_sh[new_sh])[:3000]].tolist())
            if len(new_5f) > 0: active_5f_set.update(new_5f[np.argsort(-v_5f[new_5f])[:1500]].tolist())
            if len(new_fc) > 0: active_fc_set.update(new_fc[np.argsort(-v_fc[new_fc])[:2500]].tolist())

        y_sh_full = np.zeros(ns)
        if res.ineqlin is not None and res.ineqlin.marginals is not None:
            y_sh_full[idx_a] = -res.ineqlin.marginals[:len(idx_a)]
        return w_out, f_out, a_out, z_out, y_sh_full

    Z_TOL = 2e-5
    last_open_w = 1000
    print(f"=== PAPER 3 v3 SOLVER START (K={K} [468 bb_hat5, ZERO H-t3], 3 crowns={n_f_tot}, 5f=({len(d8_5f_rows)},{len(d9_5f_rows)}), M={M}) ===", flush=True)

    for outer in range(1, 20):
        cur_stage = 0
        print(f"\n=== OUTER {outer} (shells={len(shell_rows):,}, d8={len(act_by_d[8])}, d9={len(act_by_d[9])}, d10+={sum(len(act_by_d[d]) for d in range(10,15))}) ===", flush=True)
        for it in range(1, 40):
            ts_it = time.time()
            z_lp = 1.0
            is_first = (outer == 1 and it == 1 and float(np.sum(np.abs(f_prev))) < 1e-9 and not STATE_PKL.exists())
            if cur_stage == 0:
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_v3(
                    w_prev, f_prev, margin_d58=0.00015, margin_d9=0.00025,
                    lam_l1_0=0.02, lam_prox=0.005 if is_first else 0.03,
                    lam_f_l1=0.01, lam_f_prox=0.003 if is_first else 0.02,
                    lam_E=1.5, delta=1.50 if is_first else 0.45, f_delta=0.60 if is_first else 0.25,
                    w_box=1.60, f_box=0.75,
                )
                if z_lp > Z_TOL: cur_stage = 1
            if cur_stage == 1 and z_lp > Z_TOL:
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_v3(
                    w_prev, f_prev, margin_d58=0.00005, margin_d9=0.0001,
                    lam_l1_0=0.008, lam_prox=0.012, lam_f_l1=0.005, lam_f_prox=0.01,
                    lam_E=0.5, delta=0.90, f_delta=0.45, w_box=1.80, f_box=0.85,
                )
                if z_lp > Z_TOL: cur_stage = 2
            if cur_stage >= 2 and z_lp > Z_TOL:
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_v3(
                    w_prev, f_prev, margin_d58=0.0, margin_d9=0.0,
                    lam_l1_0=0.002, lam_prox=0.003, lam_f_l1=0.001, lam_f_prox=0.002,
                    lam_E=0.1, delta=1.80, f_delta=0.70, w_box=2.20, f_box=1.00,
                )
            if z_lp > Z_TOL:
                _, _, a_pure, z_pure, y_sh = solve_master_v3(
                    loc_w0, np.zeros(n_f_tot), margin_d58=0.0, margin_d9=0.0,
                    lam_l1_0=0.0, lam_prox=0.0, lam_f_l1=0.0, lam_f_prox=0.0,
                    lam_E=0.0, delta=2.5, f_delta=1.0, w_box=2.5, f_box=1.0,
                )
                if z_pure > Z_TOL:
                    save_state()
                    supp_idx = np.flatnonzero(y_sh > 1e-6)
                    by_d_y = Counter()
                    for ii in supp_idx: by_d_y[shell_meta[int(ii)][0]] += float(y_sh[ii])
                    print(f"  *** V3 DUAL BARRIER z_pure={z_pure:+.6f} (supp={len(supp_idx)}, by_d={ {d: round(v,4) for d,v in sorted(by_d_y.items())} })!! ***", flush=True)
                    np.savez_compressed(P3 / "v3_dual_barrier.npz", z_pure=np.array(z_pure), alpha=a_pure, y_sh=y_sh, supp_idx=supp_idx)
                    sys.exit(2)
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_v3(
                    w_prev, f_prev, margin_d58=0.0, margin_d9=0.0,
                    lam_l1_0=0.0005, lam_prox=0.0005, lam_f_l1=0.0003, lam_f_prox=0.0005,
                    lam_E=0.05, delta=2.5, f_delta=1.0, w_box=2.5, f_box=1.0,
                )

            dt_lp = time.time() - ts_it
            dl1 = float(np.sum(np.abs(w_lp - w_prev)))
            nnz_w = int((np.abs(w_lp) > 1e-5).sum())
            nnz_t2 = int(((np.abs(w_lp) > 1e-5) & (loc_tier == 2)).sum())
            nnz_t3 = int(((np.abs(w_lp) > 1e-5) & (loc_tier == 3)).sum())
            f_max = float(np.max(np.abs(f_lp)))
            nnz_f = int((np.abs(f_lp) > 1e-5).sum())
            w_prev = w_lp; f_prev = f_lp; alpha_prev = a_lp

            f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_prev)
            _, _, _, seam_theta = blended_seam_int(alpha_prev)
            _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
            comb_rls = rsst8_rls_S + adj_rls

            ws_in = (
                [(d, lk, q_crown_for_cnt(cnt, f_all_i)) for (d, lk), cnt in zip(wB_raw, wB_fcnt)]
                + [(8, list(lk), q_crown_for_cnt(combined_crown_cnt(8, list(lk)), f_all_i)) for lk in sorted(act_by_d[8])]
                + [(9, list(lk), 0) for lk in sorted(act_by_d[9])]
                + [(dh, list(lk), 0) for dh in (10, 11, 12, 13, 14) for lk in sorted(act_by_d[dh])]
            )
            mw = 1 if last_open_w > 200 else (2 if last_open_w > 40 else (4 if last_open_w > 10 else 8))
            ts_bb = time.time()
            all_op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_in, n_threads=N_BNB_THREADS, max_wits=mw, seam_theta=seam_theta)
            dt_bb = time.time() - ts_bb
            op_words_cnt = len({(w["d"], tuple(w["link"])) for w in all_op})
            last_open_w = op_words_cnt
            mqB = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] <= 7), default=0.0)
            mqH = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] >= 8), default=0.0)
            added = add_shells_batch(all_op)
            by_d = Counter(w["d"] for w in all_op)
            print(
                f"  [O{outer}.I{it:2d}] ns={len(shell_rows):5d} act=({len(active_sh_set)},{len(active_5f_set)},{len(active_fc_set)}) z={z_lp:+.5f} st={cur_stage} "
                f"dl1={dl1:4.1f} nnz={nnz_w}(t2={nnz_t2},t3={nnz_t3}) |f|={f_max:.3f}({nnz_f}) rls={len(comb_rls):4d} "
                f"max_q(B={mqB:+.4f},H={mqH:+.4f}) open_w={op_words_cnt:4d} {dict(sorted(by_d.items()))} +{added} "
                f"(lp={dt_lp:.0f}s bb={dt_bb:.1f}s) [{time.time()-t0:.1f}s]",
                flush=True,
            )
            save_state()

            if (it % 2 == 1) or len(all_op) == 0:
                ts_h = time.time()
                cp5_m, m5g_m = cpp_cp5(comb_rls, SCALE_FIN)
                d8_cand = d8_static_screen(w_prev, f_all_i)
                ws_d8_c = [(8, w8_all[wi], q_crown_for_cnt(w8_fcnt[wi], f_all_i)) for wi in d8_cand]
                op_d8, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_d8_c, n_threads=N_BNB_THREADS, max_wits=1)
                add8 = add_shells_batch(sorted(op_d8, key=lambda x: -x["witness_q_with_seam"])[:600], activate_top=600)
                add9 = 0; n_op9 = 0; n_w9 = 0; n_w10 = 0; n_op10 = 0; add10 = 0
                if 15 * m5g_m < 9 * SCALE_FIN:
                    wh_9 = s2k.gen_words_from_cp5_shifted(cp5_m, m5g_m, SCALE_FIN, {9: 0, 10: 0})
                    n_w9 = len(wh_9[9]); n_w10 = len(wh_9[10])
                    op_d9, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, [(9, list(w), 0) for w in wh_9[9]], n_threads=N_BNB_THREADS, max_wits=1)
                    n_op9 = len(op_d9)
                    add9 = add_shells_batch(sorted(op_d9, key=lambda x: -x["witness_q_with_seam"])[:600], activate_top=600)
                    if n_w10 <= 10000:
                        op_d10, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, [(10, list(w), 0) for w in wh_9[10]], n_threads=N_BNB_THREADS, max_wits=1)
                        n_op10 = len(op_d10)
                        add10 = add_shells_batch(sorted(op_d10, key=lambda x: -x["witness_q_with_seam"])[:300], activate_top=300)
                print(
                    f"    [mid H scan]: max_5g={m5g_m/SCALE_FIN:.6f} (d>=15 ub={(6-15)+15*m5g_m/SCALE_FIN:+.5f}), "
                    f"d8={len(op_d8)}/{len(d8_cand)} (+{add8}), d9={n_op9}/{n_w9} (+{add9}), d10={n_op10}/{n_w10} (+{add10}) [{time.time()-ts_h:.1f}s]",
                    flush=True,
                )
                save_state()
                if len(all_op) == 0 and (len(op_d8) > 0 or n_op9 > 0 or n_op10 > 0 or 15 * m5g_m >= 9 * SCALE_FIN):
                    continue
            if len(all_op) == 0:
                print(f"  *** INNER CONVERGED TO 0 OPEN AT [O{outer}.I{it}]!! ***", flush=True)
                break
            if added == 0:
                break

        # FULL GLOBAL EXACT C++ VERIFICATION ACROSS ALL DEGREES d = 5..14 + d >= 15!
        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT C++ VERIFICATION ---", flush=True)
        f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_prev)
        be_b, bf_b, tau_b, seam_theta = blended_seam_int(alpha_prev)
        _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
        comb_rls = rsst8_rls_S + adj_rls
        cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
        print(f"    Exact C++ cp5: raw max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.6f} (d>=15 ub = {(6-15)+15*m5g_c/SCALE_FIN:+.5f})", flush=True)
        assert 15 * m5g_c < 9 * SCALE_FIN, f"d>=15 breached: {m5g_c}"
        words_hi = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
        op_g = []; word_counts = {}
        for lbl, ws_list in [
            ("d5(>=8)", [(5, lk, q_crown_for_cnt(combined_crown_cnt(5, lk), f_all_i)) for _, lk in w5_all]),
            ("d6(>=8)", [(6, lk, q_crown_for_cnt(combined_crown_cnt(6, lk), f_all_i)) for _, lk in w6_all]),
            ("d7(>=8)", [(7, lk, q_crown_for_cnt(combined_crown_cnt(7, lk), f_all_i)) for _, lk in w7_all]),
            ("d8_ALL",  [(8, w8_all[wi], q_crown_for_cnt(w8_fcnt[wi], f_all_i)) for wi in range(len(w8_all))]),
            ("d9",      [(9, list(w), 0) for w in words_hi[9]]),
            ("d10..14", [(dh, list(w), 0) for dh in (10, 11, 12, 13, 14) for w in words_hi[dh]]),
        ]:
            op_x, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_list, n_threads=N_BNB_THREADS, max_wits=1, seam_theta=seam_theta)
            op_g.extend(op_x)
            n_ow = len({(w["d"], tuple(w["link"])) for w in op_x})
            mx_x = max((w["witness_q_with_seam"] / SCALE_FIN for w in op_x), default=0.0)
            word_counts[lbl] = len(ws_list)
            print(f"    {lbl:8s}: open_w = {n_ow:4d}/{len(ws_list):5d} (max_q_eff={mx_x:+.5f}) [{time.time()-t0:.1f}s]", flush=True)

        if not op_g and 15 * m5g_c < 9 * SCALE_FIN:
            print("\n*** HISTORIC COMPLETE PAPER 3 CLOSURE!! ZERO H-t3 + 3 PURE-1-RING CROWNS + ALL d=5..INF CLOSED!! ***", flush=True)
            cert_sc, cert_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
            all_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in rsst8_sc] + cert_sc
            out_bundle = P3 / "paper3_v3_global_solution.npz"
            np.savez_compressed(
                out_bundle,
                w_loc=w_prev.astype(np.float64),
                active_ks=np.array(active_ks, dtype=np.int32),
                f8_int=np.array(f8_i, dtype=np.int64),
                f9_int=np.array(f9_i, dtype=np.int64),
                fb_int=np.array(fb_i, dtype=np.int64),
                alpha=alpha_prev.astype(np.float64),
                ep_names=np.array([ep["name"] for ep in ep_data]),
                raw_max_5g_int=np.array(m5g_c, dtype=np.int64),
            )
            out_json = P3 / "paper3_v3_exact_int.json"
            out_json.write_text(json.dumps({
                "scale": SCALE_FIN,
                "zero_H_tier3": True,
                "zero_6v7_splits": True,
                "dw_alpha": [round(float(x), 8) for x in alpha_prev],
                "dw_ep_names": [ep["name"] for ep in ep_data],
                "raw_max_5g_int": int(m5g_c),
                "d15_raw_q_ub_int": (6 - 15) * SCALE_FIN + 15 * int(m5g_c),
                "verified_word_counts": word_counts,
                "n_schemas": len(all_sc),
                "n_oriented_rules": len(rsst8_rls_S) + len(cert_rls),
                "crowns_8BB_nnz": sum(1 for v in f8_i if v != 0),
                "crowns_9BB_nnz": sum(1 for v in f9_i if v != 0),
                "crowns_BBB_nnz": sum(1 for v in fb_i if v != 0),
                "corners_8BB_int": {",".join(str(x) for x in inv_c8[i]): int(f8_i[i]) for i in range(n_c8) if f8_i[i] != 0},
                "corners_9BB_int": {",".join(str(x) for x in inv_c9[i]): int(f9_i[i]) for i in range(n_c9) if f9_i[i] != 0},
                "corners_BBB_int": {",".join(str(x) for x in inv_cb[i]): int(fb_i[i]) for i in range(n_cb) if fb_i[i] != 0},
                "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in all_sc],
                "wall_seconds": round(time.time() - t0, 1),
            }, indent=2), encoding="utf-8")
            print(f"*** SAVED {out_bundle.name} & {out_json.name}!! ***", flush=True)
            break

        op_g_cap = []
        by_dg = defaultdict(list)
        for w in op_g: by_dg[w["d"]].append(w)
        for dg, lst in by_dg.items():
            lst.sort(key=lambda x: -x["witness_q_with_seam"])
            op_g_cap.extend(lst if dg <= 7 else lst[:500])
        added_g = add_shells_batch(op_g_cap, activate_top=2000)
        save_state()
        print(f"    Added {added_g} outer shells -> continuing!", flush=True)
        last_open_w = len({(w["d"], tuple(w["link"])) for w in op_g})
        if added_g == 0 and outer > 1:
            break


if __name__ == "__main__":
    main()
