#!/usr/bin/env python3
"""
Diagnostic 16 (~75s):
  `diag_15b` achieved z=+0.000038 inside marg=0.00015 (Q <= -0.000112 < 0!) on ALL 61,480 v4 shells
  with locked nu=8 and K=8,657 (ZERO H-t3, ZERO 6v7 splits), AND d8_ALL dropped to 5,958/25,395 (13s),
  BUT using loose `_tight9` with zero excess penalty let cp5 generate 142,674 d=10..14 words!

  Here we test:
    1. `M_9 <= min(CAP_5G, M0[9] + 0.03)` (just like `step2v_v4`!) + `M_8 <= m8_b` (7 bumped to 0.24) + locked nu=8.
    2. If `M0[9] + 0.03` has `z > 0`, test `M_9 <= m9_tight` WITH an excess penalty `lam_e9 = 4.0` on `max(0, M_9 - M0[9])`
       and `lam_e8 = 4.0` on `max(0, M_8 - M0[8])`, plus inspect exact `cp5` word counts for `d = 9..14`!
"""
from __future__ import annotations

from collections import Counter, defaultdict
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
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import (
    load_crown12_9BB,
    load_crown12_BBB,
    corner_9bb_ids_for_word,
    corner_bbb_ids_for_word,
)

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
SCALE_FIN = 720_720
CAP_5G = 0.59992


def main():
    t0 = time.time()
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    _, eks, fks, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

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
    tier_f = np.zeros(K_full, dtype=np.int32); is_hat5_only_f = np.zeros(K_full, dtype=bool)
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
    active_ks = np.flatnonzero((tier_f <= 2) | is_bb_hat5_f).tolist()
    g2l = {k: i for i, k in enumerate(active_ks)}
    K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]
    loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]
    loc_is_nu8 = is_nu8_f[active_ks]
    loc_hits_9 = hits_9_f[active_ks]
    loc_hf = has_hf_f[active_ks]
    loc_broad = (hits_8_f | hits_9_f)[active_ks] & loc_hf & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) if tier_f[k] <= 1 else 0.0 for k in active_ks], dtype=np.float64)
    out8_fixed_loc = [kl for kl in range(K) if loc_is_nu8[kl] and not loc_hits_9[kl] and not loc_hf[kl] and abs(loc_w0[kl]) > 1e-9]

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

    M0_vec = {}
    for td, tg_loc in ((8, tg8), (9, tg9)):
        ek_f, tg_f, tid_f, rows_f = build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain)
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        m0 = np.minimum(m0, CAP_5G if td == 9 else 10.0)
        M0_vec[td] = np.array([float(m0[tid_f[tg]]) for tg in tg_loc], dtype=np.float64)

    # First check cp5 of pure legacy M0[9] vs diag15b!
    sd = np.load(P3 / "diag15b_seed.npz")
    m9_15b = np.full(len(tg9), -1e9)
    for tid, r8_c, rd in env9_rows:
        v = r8_c + sum(val * (max(0.0, float(sd["w"][ek9[iv]])) if kind == "u" else float(sd["w"][iv])) for (kind, iv), val in rd.items())
        if v > m9_15b[tid]: m9_15b[tid] = v
    diffs = sorted([(float(m9_15b[i] - M0_vec[9][i]), tg9[i], float(M0_vec[9][i]), float(m9_15b[i])) for i in range(len(tg9))], reverse=True)
    print("Top 15 tg9 excesses in diag15b over M0[9]:", flush=True)
    for dval, tg, v0, v1 in diffs[:15]:
        print(f"  {tg}: M0={v0:.3f} -> 15b={v1:.3f} (+{dval:.3f})", flush=True)

    # Also check legacy step2v_v4's exact cp5 word counts!
    with open(EXP / "step2v_v4_state.pkl", "rb") as f: v4 = pickle.load(f)
    _, adj_v4 = lp.build_int_rules_from_weights(hb_basis, list(v4["w_prev"]), SCALE_FIN)
    cp5_v4, m5g_v4 = cpp_cp5(rsst8_rls_S + adj_v4, SCALE_FIN)
    wh_v4 = s2k.gen_words_from_cp5_shifted(cp5_v4, m5g_v4, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
    print(f"Legacy step2v_v4 cp5: max_5g={m5g_v4/SCALE_FIN:.6f}, words={ {d: len(wh_v4[d]) for d in range(9, 15)} }", flush=True)

    # Build shell + crown matrices
    sh_rows_v4 = v4["shell_rows"]; sh_seams_v4 = np.array(v4["shell_seams"], dtype=np.float64); raw_v4 = v4["raw_shell_store"]
    n_sh = len(sh_rows_v4)
    def combined_crown_cnt(d, lk):
        cnt = Counter()
        for cid, m in corner_c6_ids_for_word(d, lk, c6_id).items(): cnt[cid] += m
        if d <= 7:
            for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): cnt[n_c8 + cid] += m
            for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): cnt[n_c8 + n_c9 + cid] += m
        return cnt
    fc_cache = {}
    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []; b0_sh = np.empty(n_sh)
    for j in range(n_sh):
        rd_g, b0 = sh_rows_v4[j]
        for kg, v in rd_g.items():
            kl = g2l.get(kg)
            if kl is not None: ix.append(kl); dt.append(v)
        ip.append(len(ix))
        raw = raw_v4[j]; key = (int(raw["d"]), tuple(int(x) for x in raw["link"]))
        if key not in fc_cache: fc_cache[key] = combined_crown_cnt(key[0], list(key[1]))
        for cid, mult in fc_cache[key].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_sh[j] = b0
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(n_sh, K))
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(n_sh, n_f_tot))

    m8_b = M0_vec[8].copy()
    for i, tg in enumerate(tg8):
        if tg in ((7, 7, 7), (6, 7, 7), (7, 6, 7), (7, 7, 8), (7, 7, 9), (7, 6, 8), (7, 6, 9)):
            m8_b[i] = max(m8_b[i], 0.24)

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    pat_min_slack = {}
    for lk in w8_all:
        inc = sum(float(m8_b[tid8_map[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))]]) for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        out_v = sum(float(loc_w0[k]) for k in out8_fixed_loc for i in range(8) for rl in loc_units[k] if fit(True, i, rl) is not None)
        q_stat = -2.0 + inc - out_v
        sl = (-q_stat - 0.002) if q_stat < -0.002 else 0.0
        c8_cnt = corner_c6_ids_for_word(8, lk, c6_id)
        if c8_cnt:
            sig = tuple(sorted(c8_cnt.items()))
            if sig not in pat_min_slack or sl < pat_min_slack[sig]: pat_min_slack[sig] = sl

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
    for sig, sl in pat_min_slack.items():
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(sl)
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)

    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    m9_tight = np.array([min(CAP_5G, max(float(M0_vec[9][i]), _tight9.get(tg, float(M0_vec[9][i]) + 0.02))) for i, tg in enumerate(tg9)])
    m9_p03 = np.minimum(CAP_5G, M0_vec[9] + 0.03)
    m9_p05 = np.minimum(CAP_5G, M0_vec[9] + 0.05)

    def run_cfg(name, m9_cap, lam_e9=0.0):
        print(f"\n=== TEST {name} (lam_e9={lam_e9}) ===", flush=True)
        v_sh0 = S_all @ sd["w"] + F_all @ sd["f"] + b0_sh + sh_seams_v4 @ sd["alpha"]
        v_fc0 = (FC_all @ sd["f"]) - b_fc_all
        act_sh = set(np.argsort(-v_sh0)[:7500].tolist())
        act_fc = set(np.argsort(-v_fc0)[:4000].tolist())

        lam_l1 = 0.015; t3_pen = 0.40; marg = 0.00015
        off_w = 0; off_al = K; off_z = K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8)
        off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
        off_e9 = off_m9 + len(tg9)
        off_f = off_e9 + len(tg9); off_tw = off_f + n_f_tot; off_tf = off_tw + K
        nvars = off_tf + n_f_tot

        c = np.zeros(nvars); c[off_z] = 3000.0
        t_mult = np.array([1.0, 2.0, 6.0, t3_pen / lam_l1])[loc_tier]
        c[off_tw:off_tw + K] = lam_l1 * t_mult
        c[off_tf:off_tf + n_f_tot] = lam_l1 * 0.6
        if lam_e9 > 0.0:
            c[off_e9:off_e9 + len(tg9)] = lam_e9

        bnds = []
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_is_nu8[k] and not loc_hits_9[k]: bnds.append((w0, w0))
            elif loc_is_nu8[k] and loc_hits_9[k]: bnds.append((0.0, max(0.0, w0)))
            else:
                hi = min(w0, w0 + 1.8) if loc_broad[k] else (w0 + 1.8)
                bnds.append((w0 - 1.8, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_b[i])) for i in range(len(tg8))]
        bnds += [(0.0, None)] * len(ek9) + [(-2.0, float(m9_cap[i])) for i in range(len(tg9))]
        bnds += [(0.0, None)] * len(tg9)
        bnds += [(-0.8, 0.8)] * n_f_tot + [(0.0, None)] * (K + n_f_tot)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for ek_t, off_ut, off_mt, rows_t in ((ek8, off_u8, off_m8, env8_rows), (ek9, off_u9, off_m9, env9_rows)):
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        for tid in range(len(tg9)):
            ri.extend([rs, rs]); cj.extend([off_m9 + tid, off_e9 + tid]); vl.extend([1.0, -1.0]); rb.append(float(M0_vec[9][tid])); rs += 1
        idx_k = np.arange(K, dtype=np.int32); idx_f = np.arange(n_f_tot, dtype=np.int32)
        r0 = rs
        r_w = np.concatenate([np.repeat(r0 + idx_k, 2), np.repeat(r0 + K + idx_k, 2)])
        c_w = np.concatenate([np.column_stack([off_w + idx_k, off_tw + idx_k]).ravel(),
                              np.column_stack([off_w + idx_k, off_tw + idx_k]).ravel()])
        v_w = np.concatenate([np.tile([1.0, -1.0], K), np.tile([-1.0, -1.0], K)])
        b_w = np.concatenate([loc_w0, -loc_w0])
        r1 = r0 + 2 * K
        r_f = np.concatenate([np.repeat(r1 + idx_f, 2), np.repeat(r1 + n_f_tot + idx_f, 2)])
        c_f = np.concatenate([np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel(),
                              np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel()])
        v_f = np.concatenate([np.tile([1.0, -1.0], n_f_tot), np.tile([-1.0, -1.0], n_f_tot)])
        b_f = np.zeros(2 * n_f_tot)
        rs = r1 + 2 * n_f_tot
        A_core = csc_matrix((np.concatenate([np.array(vl), v_w, v_f]),
                             (np.concatenate([np.array(ri, dtype=np.int32), r_w, r_f]),
                              np.concatenate([np.array(cj, dtype=np.int32), c_w, c_f]))), shape=(rs, nvars))
        b_core = np.concatenate([np.array(rb), b_w, b_f])
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        for rnd in range(8):
            tr = time.time()
            ia = np.array(sorted(act_sh), dtype=np.int32); ifc = np.array(sorted(act_fc), dtype=np.int32)
            Sa = S_all[ia].tocoo(); Fa = F_all[ia].tocoo(); sma = sh_seams_v4[ia]
            sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(len(ia), -1.0)]),
                 (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(len(ia), dtype=np.int32)]),
                  np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(len(ia), off_z, dtype=np.int32)]))),
                shape=(len(ia), nvars),
            )
            FCa = FC_all[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars))
            A_ub = sp_vstack([A_sh, A_fc, A_core], format="csc")
            b_ub = np.concatenate([-b0_sh[ia] - marg, b_fc_all[ifc], b_core])
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-5})
            if not res.success:
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                              method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-5})
            assert res.success, res.message
            w_v = res.x[off_w:off_w + K]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum()
            f_v = res.x[off_f:off_f + n_f_tot]; z_v = float(res.x[off_z])
            e9_s = float(res.x[off_e9:off_e9 + len(tg9)].sum())
            v_sh = (S_all @ w_v + F_all @ f_v + b0_sh + sh_seams_v4 @ a_v - z_v) + marg
            v_fc = (FC_all @ f_v) - b_fc_all
            new_sh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act_sh], dtype=np.int32)
            new_fc = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
            print(f"  [{name}] r={rnd} na={len(ia)} nfc={len(ifc)} z={z_v:+.6f} sum_e9={e9_s:.3f} +(sh={len(new_sh)},fc={len(new_fc)}) [{time.time()-tr:.1f}s]", flush=True)
            if z_v > 0.002 and rnd >= 1:
                break
            if len(new_sh) == 0 and len(new_fc) == 0:
                break
            if len(new_sh) > 0: act_sh.update(new_sh[np.argsort(-v_sh[new_sh])[:3500]].tolist())
            if len(new_fc) > 0: act_fc.update(new_fc[np.argsort(-v_fc[new_fc])[:3000]].tolist())

        _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_v), SCALE_FIN)
        cp5_c, m5g_c = cpp_cp5(rsst8_rls_S + adj_rls, SCALE_FIN)
        wh = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
        nnz_w = int((np.abs(w_v) > 1e-5).sum()); nnz_t3 = int(((np.abs(w_v) > 1e-5) & (loc_tier == 3)).sum())
        print(f"  => {name}: z={z_v:+.6f}, nnz={nnz_w}(t3={nnz_t3}), |f|={np.abs(f_v).max():.4f}, max_5g={m5g_c/SCALE_FIN:.6f}, cp5={ {d: len(wh[d]) for d in range(9, 15)} }", flush=True)
        return w_v, f_v, a_v, z_v, wh

    w1, f1, a1, z1, _ = run_cfg("M09+0.03", m9_p03, lam_e9=0.0)
    if z1 <= 0.00014:
        np.savez_compressed(P3 / "diag16_m09p03_seed.npz", w=w1, f=f1, alpha=a1, z=z1)
    else:
        w2, f2, a2, z2, _ = run_cfg("tight9+lamE9=6", m9_tight, lam_e9=6.0)
        if z2 <= 0.00014:
            np.savez_compressed(P3 / "diag16_e9_seed.npz", w=w2, f=f2, alpha=a2, z=z2)
    print(f"\nDone diag_16 in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
