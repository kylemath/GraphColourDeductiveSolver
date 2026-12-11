#!/usr/bin/env python3
"""
Diagnostic 22 (~2 min):
  KEY STRATEGIC PIVOT from `diag_17` + `diag_21`:
    `w0_shrunk` (`0.99985 * hb_w0` on `hits_9`, only 272 nonzero rules!) ALREADY closes
    100.000% of `H` (`d = 8_ALL`: 0/25,395, `d = 9..14`: 0/12,055 in 15.7s total, `d >= 15`: -0.00137)!
    Meanwhile, throwing away `hb_w0` let `w` drift far away and blew open 10,000-45,000 `d = 9..14` words.

  Here we keep ALL 272 nonzero `hb_w0` rules PLUS clean `K_t2 + 468 bb_hat5_only` + 3 crowns (`8BB+9BB+BBB`),
  and solve for the MINIMUM PERTURBATION `|w - w0_shrunk|` on `hits_9` (`lam_h9 = 8.0`) & `hits_8` (`lam_h8 = 0.8`),
  absorbing EVERYTHING POSSIBLE into `(B, B)` rules (`lam_bb = 0.01`) and the 3 pure-1-ring face crowns (`lam_f = 0.005`),
  plus a `d2 in (9, 8, 7, 6)` excess penalty `lam_c2r = 12.0` on `td = 9`!
  Then immediately benchmark EXACT 14-thread C++ `cpp_cp5` + `fast_hb_bnb` across `d = 8_ALL` and `d = 9..14`!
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
from diag_21_all9_2ring_envelope import build_exact_const2r_3g_rows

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

    # Basis: clean (tier<=2 | bb_hat5_only) PLUS all 272 nonzero hb_w0 rules (all k < K_base)!
    is_bb_hat5_f = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3) & is_hat5_only_f
    keep_f = (np.arange(K_full) < K_base) & ((tier_f <= 2) | is_bb_hat5_f | (np.abs(hb_w0) > 1e-9))
    active_ks = np.flatnonzero(keep_f).tolist()
    g2l = {k: i for i, k in enumerate(active_ks)}; K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]; loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]; loc_is_nu8 = is_nu8_f[active_ks]
    loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]; loc_hf = has_hf_f[active_ks]
    loc_broad = (loc_h8 | loc_h9) & loc_hf & (~has_sp3_f[active_ks])
    w0_shrunk = hb_w0.copy(); w0_shrunk[hits_9_f] *= 0.99985
    loc_w0 = np.array([float(w0_shrunk[k]) for k in active_ks], dtype=np.float64)
    print(f"Basis K={K} (tier<=2 + 468 bb_hat5 + {int((np.abs(hb_w0)>1e-9).sum())} nonzero hb_w0 rules!)", flush=True)

    # Compute exact 3-gram env8 & env9 + EXACT const-2r rows for d2=(9, 8, 7, 6)!
    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_basis, loc_units, rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    ek8, tg8, tid8_m, env8_rows = envs[8]; ek9, tg9, tid9_m, env9_rows = envs[9]

    # Legacy M0_raw (UNCLIPPED on env9 for exact compatibility with hb_w0!) AND M0_c2r for d2=(9,8,7,6)!
    # Wait: remember why diag_18 had z=+0.399930! Because `m0` BEFORE clipping had 1.00 on (5,5,5) in 3-gram env9!
    # Wait: we MUST cap real 5-grams at CAP_5G=0.59992 for d>=15! Why did env9 give 1.00 on hb_w0?
    # Let's check which tg9 triples had env9(w0_shrunk) > CAP_5G!
    M0_raw = {}; M0_c2r = {}
    for td, tg_loc, tid_loc, ek_l, rows_l in ((8, tg8, tid8_m, ek8, env8_rows), (9, tg9, tid9_m, ek9, env9_rows)):
        m0 = np.full(len(tg_loc), -1e9)
        for tid, r8_c, rd in rows_l:
            v = r8_c + sum(val * (max(0.0, float(loc_w0[ek_l[iv]])) if kind == "u" else float(loc_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0_raw[td] = m0
        for d2 in (9, 8, 7, 6):
            r_l = build_exact_const2r_3g_rows(td, d2, loc_units, rsst8_plain, tid_loc)
            vec_l = np.zeros(len(tg_loc))
            for tid, r8_c, rd in r_l:
                vec_l[tid] = r8_c + sum(val * float(loc_w0[k]) for k, val in rd.items())
            M0_c2r[(td, d2)] = (r_l, vec_l)

    over = [(tg9[i], float(M0_raw[9][i])) for i in range(len(tg9)) if M0_raw[9][i] > CAP_5G + 1e-4]
    print(f"tg9 triples where 3-gram env9(w0_shrunk) > CAP_5G: {over}", flush=True)
    # Use M0_raw[9] (capped at max(CAP_5G, M0_raw[9][i]) on those mutually-exclusive legacy triples, CAP_5G elsewhere) + tight9 on non-legacy!
    m8_b = M0_raw[8].copy()
    for i, tg in enumerate(tg8):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_b[i] = max(m8_b[i], 0.24)
    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    m9_cap = np.array([
        max(float(M0_raw[9][i]), min(CAP_5G, _tight9.get(tg, float(M0_raw[9][i]) + 0.02)))
        for i, tg in enumerate(tg9)
    ])

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    out8_fixed_loc = [kl for kl in range(K) if loc_is_nu8[kl] and not loc_h9[kl] and not loc_hf[kl] and abs(loc_w0[kl]) > 1e-9]
    pat_min_slack = {}
    for lk in w8_all:
        inc = sum(float(m8_b[tid8_m[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        out_v = sum(float(loc_w0[k]) for k in out8_fixed_loc for i in range(8) for rl in loc_units[k] if fit(True, i, rl) is not None)
        q_stat = -2.0 + inc - out_v
        sl = (-q_stat - 0.002) if q_stat < -0.002 else 0.0
        c8_cnt = corner_c6_ids_for_word(8, lk, c6_id)
        if c8_cnt:
            sig = tuple(sorted(c8_cnt.items()))
            if sig not in pat_min_slack or sl < pat_min_slack[sig]: pat_min_slack[sig] = sl

    with open(EXP / "step2v_v4_state.pkl", "rb") as f: v4 = pickle.load(f)
    sh_rows_v4 = v4["shell_rows"]; sh_seams_v4 = np.array(v4["shell_seams"], dtype=np.float64); raw_v4 = v4["raw_shell_store"]
    d_arr = np.array([int(raw["d"]) for raw in raw_v4], dtype=np.int32)
    idx_B = np.flatnonzero(d_arr <= 7); n_B = len(idx_B)

    def combined_crown_cnt(d, lk):
        cnt = Counter()
        for cid, m in corner_c6_ids_for_word(d, lk, c6_id).items(): cnt[cid] += m
        if d <= 7:
            for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): cnt[n_c8 + cid] += m
            for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): cnt[n_c8 + n_c9 + cid] += m
        return cnt
    fc_cache = {}
    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []; b0_B = np.empty(n_B)
    for pos, j in enumerate(idx_B):
        for kg, v in sh_rows_v4[int(j)][0].items():
            kl = g2l.get(kg)
            if kl is not None: ix.append(kl); dt.append(v)
        ip.append(len(ix))
        raw = raw_v4[int(j)]; key = (int(raw["d"]), tuple(int(x) for x in raw["link"]))
        if key not in fc_cache: fc_cache[key] = combined_crown_cnt(key[0], list(key[1]))
        for cid, mult in fc_cache[key].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_B[pos] = sh_rows_v4[int(j)][1]
    S_B = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(n_B, K))
    F_B = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(n_B, n_f_tot))
    sm_B = sh_seams_v4[idx_B]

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

    # LP: Minimum perturbation of hits_9 (lam=8.0) and hits_8 (lam=0.8) from w0_shrunk + excess penalty on c2r(9, d2=9,8,7,6)!
    n_c2r_vars = 4 * len(tg9)
    off_w = 0; off_al = K; off_z = K + M
    off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8)
    off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
    off_ec = off_m9 + len(tg9)
    off_f = off_ec + n_c2r_vars
    off_tw = off_f + n_f_tot; off_tf = off_tw + K
    nvars = off_tf + n_f_tot

    c = np.zeros(nvars); c[off_z] = 50000.0
    c[off_ec:off_ec + n_c2r_vars] = 12.0
    w_pen = np.full(K, 0.01, dtype=np.float64)
    w_pen[loc_tier == 2] = 0.04
    w_pen[loc_tier == 3] = 0.25
    w_pen[loc_h8] = 0.80
    w_pen[loc_h9] = 8.00
    c[off_tw:off_tw + K] = w_pen
    c[off_tf:off_tf + n_f_tot] = 0.005

    bnds = []
    for k in range(K):
        w0 = float(loc_w0[k])
        if loc_is_nu8[k] and not loc_h9[k]: bnds.append((w0, w0))
        elif loc_is_nu8[k] and loc_h9[k]: bnds.append((0.0, max(0.0, w0)))
        else: bnds.append((w0 - 1.8, min(w0, w0 + 1.8) if loc_broad[k] else (w0 + 1.8)))
    bnds += [(0.0, 1.0)] * M + [(0.0, None)]
    bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_b[i])) for i in range(len(tg8))]
    bnds += [(0.0, None)] * len(ek9) + [(-2.0, float(m9_cap[i])) for i in range(len(tg9))]
    bnds += [(0.0, None)] * n_c2r_vars
    bnds += [(-0.5, 0.5)] * n_f_tot + [(0.0, None)] * (K + n_f_tot)

    ri = []; cj = []; vl = []; rb = []; rs = 0
    for ek_t, off_ut, off_mt, rows_t in ((ek8, off_u8, off_m8, env8_rows), (ek9, off_u9, off_m9, env9_rows)):
        for i, k in enumerate(ek_t):
            ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
        for tid, r8_c, rd in rows_t:
            for (kind, iv), val in rd.items():
                ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
            ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
    for di, d2 in enumerate((9, 8, 7, 6)):
        r_l, vec_l = M0_c2r[(9, d2)]
        for tid, r8_c, rd in r_l:
            for k, val in rd.items():
                ri.append(rs); cj.append(off_w + k); vl.append(val)
            ri.append(rs); cj.append(off_ec + di * len(tg9) + tid); vl.append(-1.0)
            rb.append(float(vec_l[tid]) - r8_c); rs += 1
    idx_k = np.arange(K, dtype=np.int32); idx_f = np.arange(n_f_tot, dtype=np.int32)
    r0 = rs
    r_w = np.concatenate([np.repeat(r0 + idx_k, 2), np.repeat(r0 + K + idx_k, 2)])
    c_w = np.concatenate([np.column_stack([off_w + idx_k, off_tw + idx_k]).ravel(), np.column_stack([off_w + idx_k, off_tw + idx_k]).ravel()])
    v_w = np.concatenate([np.tile([1.0, -1.0], K), np.tile([-1.0, -1.0], K)])
    b_w = np.concatenate([loc_w0, -loc_w0])
    r1 = r0 + 2 * K
    r_f = np.concatenate([np.repeat(r1 + idx_f, 2), np.repeat(r1 + n_f_tot + idx_f, 2)])
    c_f = np.concatenate([np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel(), np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel()])
    v_f = np.concatenate([np.tile([1.0, -1.0], n_f_tot), np.tile([-1.0, -1.0], n_f_tot)])
    b_f = np.zeros(2 * n_f_tot); rs = r1 + 2 * n_f_tot
    A_core = csc_matrix((np.concatenate([np.array(vl), v_w, v_f]),
                         (np.concatenate([np.array(ri, dtype=np.int32), r_w, r_f]),
                          np.concatenate([np.array(cj, dtype=np.int32), c_w, c_f]))), shape=(rs, nvars))
    b_core = np.concatenate([np.array(rb), b_w, b_f])
    A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

    marg = 0.00015
    act_sh = set(range(0, n_B, max(1, n_B // 5000)))
    act_fc = set(range(0, len(rb_fc), max(1, len(rb_fc) // 3000)))
    for rnd in range(10):
        tr = time.time()
        ia = np.array(sorted(act_sh), dtype=np.int32); ifc = np.array(sorted(act_fc), dtype=np.int32)
        Sa = S_B[ia].tocoo(); Fa = F_B[ia].tocoo(); sma = sm_B[ia]; sr, sc = np.nonzero(sma)
        A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(len(ia), -1.0)]),
                           (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(len(ia), dtype=np.int32)]),
                            np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(len(ia), off_z, dtype=np.int32)]))),
                          shape=(len(ia), nvars))
        FCa = FC_all[ifc].tocoo()
        A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars))
        res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"), b_ub=np.concatenate([-b0_B[ia] - marg, b_fc_all[ifc], b_core]),
                      A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-5})
        if not res.success:
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"), b_ub=np.concatenate([-b0_B[ia] - marg, b_fc_all[ifc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-5})
        assert res.success, res.message
        w_v = res.x[off_w:off_w + K]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum()
        f_v = res.x[off_f:off_f + n_f_tot]; z_v = float(res.x[off_z])
        dh9 = float(np.abs(w_v[loc_h9] - loc_w0[loc_h9]).sum())
        dh8 = float(np.abs(w_v[loc_h8] - loc_w0[loc_h8]).sum())
        ec_s = float(res.x[off_ec:off_ec + n_c2r_vars].sum())
        v_sh = (S_B @ w_v + F_B @ f_v + b0_B + sm_B @ a_v - z_v) + marg
        v_fc = (FC_all @ f_v) - b_fc_all
        nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act_sh], dtype=np.int32)
        nfc = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
        print(f"  [minPert] r={rnd} na={len(ia)} nfc={len(ifc)} z={z_v:+.6f} dh9={dh9:.2f} dh8={dh8:.2f} ec={ec_s:.2f} |f|={np.abs(f_v).max():.3f} +(sh={len(nsh)},fc={len(nfc)}) [{time.time()-tr:.1f}s]", flush=True)
        if len(nsh) == 0 and len(nfc) == 0: break
        if len(nsh) > 0: act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3000]].tolist())
        if len(nfc) > 0: act_fc.update(nfc[np.argsort(-v_fc[nfc])[:3000]].tolist())

    # Inspect which hits_9 rules moved!
    moved_h9 = [(abs(float(w_v[k] - loc_w0[k])), active_ks[k], float(loc_w0[k]), float(w_v[k]), loc_basis[k])
                for k in range(K) if loc_h9[k] and abs(w_v[k] - loc_w0[k]) > 1e-3]
    moved_h9.sort(reverse=True)
    print(f"\nMoved hits_9 rules: {len(moved_h9)} (total L1={sum(x[0] for x in moved_h9):.3f}). Top 15:", flush=True)
    for d, kg, v0, v1, sc in moved_h9[:15]:
        print(f"  k={kg:5d} w0={v0:+.3f} -> w={v1:+.3f} ({v1-v0:+.3f}) nu={sc[1]} conds={sc[3]}", flush=True)

    np.savez_compressed(P3 / "diag22_minpert_seed.npz", w=w_v, f=f_v, alpha=a_v, z=z_v, active_ks=np.array(active_ks, dtype=np.int32))

    # Quantize crowns & run exact C++ B&B!
    f8 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_v[:n_c8].tolist()]
    min8 = min(f8[ka] + f8[kb] + f8[kc] for ka, kb, kc in alive_8bb)
    if min8 < 0: f8 = [x + ((-min8 + 2) // 3) for x in f8]
    f9 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_v[n_c8:n_c8 + n_c9].tolist()]
    min9 = min(f9[kb] + f9[kc] for kb, kc in alive_9bb)
    if min9 < 0: f9 = [x + ((-min9 + 1) // 2) for x in f9]
    fb = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_v[n_c8 + n_c9:].tolist()]
    minb = min(sum(fb[c] for c in tup) for tup in alive_bbb)
    if minb < 0: fb = [x + (-minb) for x in fb]
    f_all_i = f8 + f9 + fb

    _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_v), SCALE_FIN)
    comb_rls = rsst8_rls_S + adj_rls
    cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
    wh_c = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
    print(f"\n=== EXACT 14-THREAD C++ B&B [diag_22 minPert] (rls={len(comb_rls)}, max_5g={m5g_c/SCALE_FIN:.6f}, d>=15 ub={(6-15)+15*m5g_c/SCALE_FIN:+.5f}) ===", flush=True)
    print(f"  cp5 word counts: { {d: len(wh_c[d]) for d in range(9, 15)} }", flush=True)
    for lbl_d, ws in [
        ("d8_ALL", [(8, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(8, lk).items())) for lk in w8_all]),
        ("d9",     [(9, list(w), 0) for w in wh_c[9]]),
        ("d10",    [(10, list(w), 0) for w in wh_c[10]]),
        ("d11",    [(11, list(w), 0) for w in wh_c[11]]),
        ("d12",    [(12, list(w), 0) for w in wh_c[12]]),
        ("d13",    [(13, list(w), 0) for w in wh_c[13]]),
        ("d14",    [(14, list(w), 0) for w in wh_c[14]]),
    ]:
        if len(ws) > 26000:
            print(f"  {lbl_d:8s}: skipped ({len(ws)} > 26k)", flush=True); continue
        tb = time.time()
        op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws, n_threads=14, max_wits=1)
        mx = max((x["witness_q_with_seam"] / SCALE_FIN for x in op), default=0.0)
        print(f"  {lbl_d:8s}: open={len(op):5d}/{len(ws):5d} max_q={mx:+.5f} [{time.time()-tb:.1f}s]", flush=True)
    print(f"\nDone diag_22 in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
