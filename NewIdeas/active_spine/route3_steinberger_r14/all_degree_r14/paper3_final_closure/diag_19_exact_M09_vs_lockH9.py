#!/usr/bin/env python3
"""
Diagnostic 19 (~2 min):
  1. Fast check (early-bail if z > 0.005): Lock ONLY `hits_9 = 0.99985 * hb_w0`, keep `B->B` & `B->8` free under `m8_b` + 3 crowns.
  2. Solve `A_8657_m8b_M09` (ALREADY PROVEN `z = +0.000000` on ALL 35,973 B-shells in `diag_17`!) with
     `c[off_z] = 100000.0` (ZERO L1-vs-z tradeoff!), `f in [-0.8, 0.8]`, `marg = 0.00015`,
     save `diag19_M09_seed.npz`, and run EXACT 14-thread C++ B&B on `d5..d7`, `d8_ALL`, `d9`, `d10..14`!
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

    w0_shrunk = hb_w0.copy()
    w0_shrunk[hits_9_f] *= 0.99985

    with open(EXP / "step2v_v4_state.pkl", "rb") as f: v4 = pickle.load(f)
    sh_rows_v4 = v4["shell_rows"]; sh_seams_v4 = np.array(v4["shell_seams"], dtype=np.float64); raw_v4 = v4["raw_shell_store"]
    d_arr = np.array([int(raw["d"]) for raw in raw_v4], dtype=np.int32)
    idx_B = np.flatnonzero(d_arr <= 7)
    n_B = len(idx_B)

    def combined_crown_cnt(d, lk):
        cnt = Counter()
        for cid, m in corner_c6_ids_for_word(d, lk, c6_id).items(): cnt[cid] += m
        if d <= 7:
            for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): cnt[n_c8 + cid] += m
            for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): cnt[n_c8 + n_c9 + cid] += m
        return cnt

    fc_cache = {}
    fip = [0]; fix = []; fdt = []; b0_B = np.empty(n_B)
    for pos, j in enumerate(idx_B):
        raw = raw_v4[int(j)]; key = (int(raw["d"]), tuple(int(x) for x in raw["link"]))
        if key not in fc_cache: fc_cache[key] = combined_crown_cnt(key[0], list(key[1]))
        for cid, mult in fc_cache[key].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_B[pos] = sh_rows_v4[int(j)][1]
    F_B = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(n_B, n_f_tot))
    sm_B = sh_seams_v4[idx_B]

    envs_base = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    M0_base = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = envs_base[td]
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0_base[td] = (tid_f, np.minimum(m0, CAP_5G if td == 9 else 10.0))

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    is_bb_hat5_f = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3) & is_hat5_only_f

    # --- TEST 1: Lock ONLY hits_9 = w0_shrunk, FREE clean B->B & B->8 under m8_b ---
    print("\n=== TEST 1: LOCK hits_9 = w0_shrunk, FREE clean B->B & B->8 (m8_b) + 3 crowns ===", flush=True)
    free_mask = (~hits_9_f) & (~is_nu8_f) & ((tier_f <= 2) | is_bb_hat5_f)
    free_ks = np.flatnonzero(free_mask).tolist()
    g2l1 = {k: i for i, k in enumerate(free_ks)}; K1 = len(free_ks)
    ip = [0]; ix = []; dt = []; b0_eff = b0_B.copy()
    for pos, j in enumerate(idx_B):
        for kg, v in sh_rows_v4[int(j)][0].items():
            kl = g2l1.get(kg)
            if kl is not None: ix.append(kl); dt.append(v)
            else: b0_eff[pos] += v * float(w0_shrunk[kg])
        ip.append(len(ix))
    S_B1 = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(n_B, K1))
    ek8_f, tg8_f, tid8_f, rows8_f = envs_base[8]
    m8_b_f = M0_base[8][1].copy()
    for i, tg in enumerate(tg8_f):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)):
            m8_b_f[i] = max(m8_b_f[i], 0.24)
    ek8_l = [k for k in ek8_f if free_mask[k]]; ek8_g2l = {k: i for i, k in enumerate(ek8_l)}
    seen = {}
    for tid, r8_c, rd in rows8_f:
        cst = r8_c; new_rd = {}
        for (kind, iv), val in rd.items():
            gk = iv if kind == "w" else ek8_f[iv]
            if free_mask[gk]:
                kt = ("w", g2l1[gk]) if kind == "w" else ("u", ek8_g2l[gk])
                new_rd[kt] = new_rd.get(kt, 0.0) + val
            else:
                wv = float(w0_shrunk[gk])
                cst += val * (max(0.0, wv) if kind == "u" else wv)
        sig = (tid, tuple(sorted(new_rd.items())))
        if sig not in seen or cst > seen[sig]: seen[sig] = cst
    env8_1 = [(tid, cst, dict(terms)) for (tid, terms), cst in seen.items()]

    out8_fixed_f = [k for k in range(K_base) if is_nu8_f[k] and not hits_9_f[k] and not has_hf_f[k] and abs(float(hb_w0[k])) > 1e-9]
    pat_min_slack = {}
    for lk in w8_all:
        inc = sum(float(m8_b_f[tid8_f[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        out_v = sum(float(hb_w0[k]) for k in out8_fixed_f for i in range(8) for rl in unit_rules_full[k] if fit(True, i, rl) is not None)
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

    off_w = 0; off_al = K1; off_z = K1 + M
    off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8_l); off_f = off_m8 + len(tg8_f)
    nvars1 = off_f + n_f_tot; c1 = np.zeros(nvars1); c1[off_z] = 1.0
    bnds1 = []
    for gk in free_ks:
        w0 = float(w0_shrunk[gk])
        hi = min(w0, w0 + 2.0) if (hits_8_f[gk] and has_hf_f[gk] and not has_sp3_f[gk]) else (w0 + 2.0)
        bnds1.append((w0 - 2.0, hi))
    bnds1 += [(0.0, 1.0)] * M + [(0.0, None)] + [(0.0, None)] * len(ek8_l) + [(-2.0, float(m8_b_f[i])) for i in range(len(tg8_f))] + [(-0.8, 0.8)] * n_f_tot
    ri = []; cj = []; vl = []; rb = []; rs = 0
    for i, gk in enumerate(ek8_l):
        ri.extend([rs, rs]); cj.extend([off_w + g2l1[gk], off_u8 + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
    for tid, cst, rd in env8_1:
        for (kind, iv), val in rd.items():
            ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_u8 + iv)); vl.append(val)
        ri.extend([rs, rs]); cj.extend([off_m8 + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-cst); rs += 1
    Ac1 = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars1))
    bc1 = np.array(rb)
    Aeq1 = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars1))
    act_sh = set(range(0, n_B, max(1, n_B // 5000))); act_fc = set(range(0, len(rb_fc), max(1, len(rb_fc) // 4000)))
    for rnd in range(6):
        tr = time.time()
        ia = np.array(sorted(act_sh), dtype=np.int32); ifc = np.array(sorted(act_fc), dtype=np.int32)
        Sa = S_B1[ia].tocoo(); Fa = F_B[ia].tocoo(); sma = sm_B[ia]; sr, sc = np.nonzero(sma)
        A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(len(ia), -1.0)]),
                           (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(len(ia), dtype=np.int32)]),
                            np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(len(ia), off_z, dtype=np.int32)]))),
                          shape=(len(ia), nvars1))
        FCa = FC_all[ifc].tocoo()
        A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars1))
        res = linprog(c1, A_ub=sp_vstack([A_sh, A_fc, Ac1], format="csc"), b_ub=np.concatenate([-b0_eff[ia], b_fc_all[ifc], bc1]),
                      A_eq=Aeq1, b_eq=np.array([1.0]), bounds=bnds1, method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-5})
        if not res.success:
            res = linprog(c1, A_ub=sp_vstack([A_sh, A_fc, Ac1], format="csc"), b_ub=np.concatenate([-b0_eff[ia], b_fc_all[ifc], bc1]),
                          A_eq=Aeq1, b_eq=np.array([1.0]), bounds=bnds1, method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-5})
        w_v = res.x[off_w:off_w + K1]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum(); f_v = res.x[off_f:off_f + n_f_tot]; z_v = float(res.x[off_z])
        v_sh = (S_B1 @ w_v + F_B @ f_v + b0_eff + sm_B @ a_v - z_v); v_fc = (FC_all @ f_v) - b_fc_all
        nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act_sh], dtype=np.int32)
        nfc = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
        print(f"  [T1_lockH9_m8b] r={rnd} na={len(ia)} nfc={len(ifc)} z={z_v:+.6f} |f|={np.abs(f_v).max():.3f} +(sh={len(nsh)},fc={len(nfc)}) [{time.time()-tr:.1f}s]", flush=True)
        if z_v > 0.005 or (len(nsh) == 0 and len(nfc) == 0): break
        if len(nsh) > 0: act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3000]].tolist())
        if len(nfc) > 0: act_fc.update(nfc[np.argsort(-v_fc[nfc])[:3000]].tolist())

    # --- TEST 2: A_8657_m8b_M09 with c[off_z] = 100000 (ZERO tradeoff!) + exact C++ B&B! ---
    print("\n=== TEST 2: A_8657_m8b_M09 (c_z=1e5, ZERO tradeoff) + EXACT C++ B&B ===", flush=True)
    active_ks = np.flatnonzero((tier_f <= 2) | is_bb_hat5_f).tolist()
    g2l = {k: i for i, k in enumerate(active_ks)}; K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]; loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]; loc_is_nu8 = is_nu8_f[active_ks]; loc_h9 = hits_9_f[active_ks]
    loc_broad = (hits_8_f | hits_9_f)[active_ks] & has_hf_f[active_ks] & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) for k in active_ks], dtype=np.float64)

    ip = [0]; ix = []; dt = []
    for j in idx_B:
        for kg, v in sh_rows_v4[int(j)][0].items():
            kl = g2l.get(kg)
            if kl is not None: ix.append(kl); dt.append(v)
        ip.append(len(ix))
    S_B = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(n_B, K))
    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_basis, loc_units, rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    ek8, tg8, tid8_m, env8_rows = envs[8]; ek9, tg9, tid9_m, env9_rows = envs[9]
    m8_cap = np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8])
    for i, tg in enumerate(tg8):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_cap[i] = max(m8_cap[i], 0.24)
    m9_cap = np.array([float(M0_base[9][1][M0_base[9][0][tg]]) for tg in tg9])

    off_w = 0; off_al = K; off_z = K + M
    off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8); off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
    off_f = off_m9 + len(tg9); off_tw = off_f + n_f_tot; off_tf = off_tw + K
    nvars = off_tf + n_f_tot
    c = np.zeros(nvars); c[off_z] = 100000.0
    c[off_tw:off_tw + K] = 0.005 * np.array([1.0, 2.0, 5.0, 20.0])[loc_tier]
    c[off_tf:off_tf + n_f_tot] = 0.005
    bnds = []
    for k in range(K):
        w0 = float(loc_w0[k])
        if loc_is_nu8[k] and not loc_h9[k]: bnds.append((w0, w0))
        elif loc_is_nu8[k] and loc_h9[k]: bnds.append((0.0, max(0.0, w0)))
        else: bnds.append((w0 - 2.2, min(w0, w0 + 2.2) if loc_broad[k] else (w0 + 2.2)))
    bnds += [(0.0, 1.0)] * M + [(0.0, None)]
    bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_cap[i])) for i in range(len(tg8))]
    bnds += [(0.0, None)] * len(ek9) + [(-2.0, float(m9_cap[i])) for i in range(len(tg9))]
    bnds += [(-0.8, 0.8)] * n_f_tot + [(0.0, None)] * (K + n_f_tot)

    ri = []; cj = []; vl = []; rb = []; rs = 0
    for ek_t, off_ut, off_mt, rows_t in ((ek8, off_u8, off_m8, env8_rows), (ek9, off_u9, off_m9, env9_rows)):
        for i, k in enumerate(ek_t):
            ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
        for tid, r8_c, rd in rows_t:
            for (kind, iv), val in rd.items():
                ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
            ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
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
    act_sh = set(range(0, n_B, max(1, n_B // 5500))); act_fc = set(range(0, len(rb_fc), max(1, len(rb_fc) // 4000)))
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
        v_sh = (S_B @ w_v + F_B @ f_v + b0_B + sm_B @ a_v - z_v) + marg
        v_fc = (FC_all @ f_v) - b_fc_all
        nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act_sh], dtype=np.int32)
        nfc = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
        print(f"  [A_M09] r={rnd} na={len(ia)} nfc={len(ifc)} z={z_v:+.6f} |w|={np.abs(w_v).max():.2f} |f|={np.abs(f_v).max():.3f} +(sh={len(nsh)},fc={len(nfc)}) [{time.time()-tr:.1f}s]", flush=True)
        if len(nsh) == 0 and len(nfc) == 0: break
        if len(nsh) > 0: act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3500]].tolist())
        if len(nfc) > 0: act_fc.update(nfc[np.argsort(-v_fc[nfc])[:3500]].tolist())

    nnz_w = int((np.abs(w_v) > 1e-5).sum()); nnz_t3 = int(((np.abs(w_v) > 1e-5) & (loc_tier == 3)).sum())
    print(f"\nSolved A_M09: z={z_v:+.6f}, nnz={nnz_w}(t3={nnz_t3}), |w|_max={np.abs(w_v).max():.3f}, |f|_max={np.abs(f_v).max():.3f}", flush=True)
    if z_v <= 0.00014:
        np.savez_compressed(P3 / "diag19_M09_seed.npz", w=w_v, f=f_v, alpha=a_v, z=z_v)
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
        print(f"=== EXACT C++ B&B FOR A_M09 (rls={len(comb_rls)}, max_5g={m5g_c/SCALE_FIN:.6f}, d>=15 ub={(6-15)+15*m5g_c/SCALE_FIN:+.5f}) ===", flush=True)
        print(f"  cp5 word counts: { {d: len(wh_c[d]) for d in range(9, 15)} }", flush=True)
        for lbl_d, ws in [
            ("d8_ALL",  [(8, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(8, lk).items())) for lk in w8_all]),
            ("d9",      [(9, list(w), 0) for w in wh_c[9]]),
            ("d10",     [(10, list(w), 0) for w in wh_c[10]]),
            ("d11..14", [(dh, list(w), 0) for dh in range(11, 15) for w in wh_c[dh]]),
        ]:
            tb = time.time()
            op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws, n_threads=14, max_wits=1)
            mx = max((x["witness_q_with_seam"] / SCALE_FIN for x in op), default=0.0)
            print(f"  {lbl_d:8s}: open={len(op):5d}/{len(ws):5d} max_q={mx:+.5f} [{time.time()-tb:.1f}s]", flush=True)
    print(f"\nDone diag_19 in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
