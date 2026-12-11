#!/usr/bin/env python3
"""
Diagnostic 11b (~90 seconds):
  EXACT MINIMAL-EXCESS `e8 = max(0, M_8 - M0[8])`, `e9 = max(0, M_9 - M0[9])` + SPARSE-L1 BENCHMARK!
  Instead of hand-guessing `tight8/tight9` or penalizing raw `M_8` down to `-2.0`:
    - Keep `v1`'s proven `z = 0.000000` zero-tier-3 feasible space (`K_t2 = 8,189`, `8BB + 9BB + BBB`,
      `M_9 <= CAP_5G = 0.59992`).
    - Minimize `1000 * z + 4.0 * sum(e8) + 4.0 * sum(e9) + 0.025 * tier_mult * ||w - w0||_1 + 0.015 * ||f||_1`
      where `e8 >= M_8 - M0[8]`, `e8 >= 0` and `e9 >= M_9 - M0[9]`, `e9 >= 0`!
  Result: Every `d=8`/`d=9` triple stays <= legacy `M0[8]`/`M0[9]` UNLESS strictly needed for `z=0`,
  and ONLY the strictly necessary triples rise by the exact minimum!
  Then IMMEDIATELY evaluates in exact 14-thread C++ `fast_hb_bnb` across ALL `d=5..14` + `cpp_cp5`!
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
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in sc[3]):
            tier_f[k] = 1

    # Compute legacy M0[8] and M0[9] baseline targets
    M0 = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain)
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0[td] = (tid_f, np.minimum(m0, CAP_5G if td == 9 else 10.0))

    active_ks = np.flatnonzero(tier_f <= 2).tolist()
    K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]
    loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]
    loc_is_nu8 = is_nu8_f[active_ks]
    loc_h89 = (hits_8_f | hits_9_f)[active_ks]
    loc_hf = has_hf_f[active_ks]
    loc_broad = loc_h89 & loc_hf & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) if tier_f[k] <= 1 else 0.0 for k in active_ks], dtype=np.float64)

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
    m0_8_vec = np.array([float(M0[8][1][M0[8][0][tg]]) for tg in tg8])
    m0_9_vec = np.array([float(M0[9][1][M0[9][0][tg]]) for tg in tg9])

    with open(P3 / "paper3_zero_t3_state.pkl", "rb") as f:
        st = pickle.load(f)
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]; sh_seams = st["shell_seams"]
    w_v1 = st["w_prev"]; f_v1 = st["f_prev"]; al_v1 = st["alpha_prev"]
    n_sh = len(sh_rows)
    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    b0_sh = np.empty(n_sh); sm_sh = np.empty((n_sh, M))
    for j in range(n_sh):
        rd, b0 = sh_rows[j]
        for k, v in rd.items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[j].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_sh[j] = b0; sm_sh[j] = sh_seams[j]
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(n_sh, K))
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(n_sh, n_f_tot))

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

    # Variables: w[K], al[M], z[1], u8, m8, e8, u9, m9, e9, f[n_f], tw[K], tf[n_f]
    off_w = 0; off_al = K; off_z = K + M
    off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8); off_e8 = off_m8 + len(tg8)
    off_u9 = off_e8 + len(tg8); off_m9 = off_u9 + len(ek9); off_e9 = off_m9 + len(tg9)
    off_f = off_e9 + len(tg9); off_tw = off_f + n_f_tot; off_tf = off_tw + K
    nvars = off_tf + n_f_tot

    tier_mult = np.array([1.0, 2.0, 10.0])[loc_tier]
    c = np.zeros(nvars)
    c[off_z] = 1000.0
    c[off_e8:off_e8 + len(tg8)] = 4.0
    c[off_e9:off_e9 + len(tg9)] = 4.0
    c[off_tw:off_tw + K] = 0.025 * tier_mult
    c[off_tf:off_tf + n_f_tot] = 0.015

    bnds = []
    for k in range(K):
        w0 = float(loc_w0[k])
        if loc_is_nu8[k] and loc_hf[k]:
            bnds.append((0.0, 0.0))
        else:
            hi = min(w0, w0 + 1.4) if loc_broad[k] else (w0 + 1.4)
            bnds.append((w0 - 1.4, hi))
    bnds += [(0.0, 1.0)] * M + [(0.0, None)]
    bnds += [(0.0, None)] * len(ek8) + [(-2.0, 2.0)] * len(tg8) + [(0.0, None)] * len(tg8)
    bnds += [(0.0, None)] * len(ek9) + [(-2.0, CAP_5G)] * len(tg9) + [(0.0, None)] * len(tg9)
    bnds += [(-0.6, 0.6)] * n_f_tot + [(0.0, None)] * (K + n_f_tot)

    ri = []; cj = []; vl = []; rb = []; rs = 0
    for ek_t, off_ut, off_mt, off_et, m0_v, rows_t in (
        (ek8, off_u8, off_m8, off_e8, m0_8_vec, env8_rows),
        (ek9, off_u9, off_m9, off_e9, m0_9_vec, env9_rows),
    ):
        for i, k in enumerate(ek_t):
            ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
        for tid in range(len(m0_v)):
            # m[tid] - e[tid] <= m0[tid]
            ri.extend([rs, rs]); cj.extend([off_mt + tid, off_et + tid]); vl.extend([1.0, -1.0]); rb.append(float(m0_v[tid])); rs += 1
        for tid, r8_c, rd in rows_t:
            for (kind, iv), val in rd.items():
                ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
            ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1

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

    v_init = S_all @ w_v1 + F_all @ f_v1 + b0_sh + sm_sh @ al_v1
    act_sh = set(np.argsort(-v_init)[:8000].tolist())
    act_fc = set(range(0, len(rb_fc), 12))
    MARGIN = 0.00015
    for rnd in range(10):
        tr = time.time()
        ia = np.array(sorted(act_sh), dtype=np.int32); ifc = np.array(sorted(act_fc), dtype=np.int32)
        Sa = S_all[ia].tocoo(); Fa = F_all[ia].tocoo(); sma = sm_sh[ia]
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
        b_ub = np.concatenate([-b0_sh[ia] - MARGIN, b_fc_all[ifc], b_core])
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                      method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-6})
        if not res.success:
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ds")
        assert res.success, res.message
        w_v = res.x[off_w:off_w + K]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum()
        f_v = res.x[off_f:off_f + n_f_tot]; z_v = float(res.x[off_z])
        e8_v = res.x[off_e8:off_e8 + len(tg8)]; e9_v = res.x[off_e9:off_e9 + len(tg9)]
        m8_v = res.x[off_m8:off_m8 + len(tg8)]; m9_v = res.x[off_m9:off_m9 + len(tg9)]
        v_sh = (S_all @ w_v + F_all @ f_v + b0_sh + sm_sh @ a_v - z_v) + MARGIN
        v_fc = (FC_all @ f_v) - b_fc_all
        new_sh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act_sh], dtype=np.int32)
        new_fc = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
        print(f"  [min-exc] r={rnd} na={len(ia)} nfc={len(ifc)} z={z_v:+.5f} sumE=({e8_v.sum():.3f},{e9_v.sum():.3f}) mv=({float(v_sh.max()):.4f},{float(v_fc.max()):.4f}) +({len(new_sh)},{len(new_fc)}) [{time.time()-tr:.1f}s]", flush=True)
        if len(new_sh) == 0 and len(new_fc) == 0:
            break
        if len(new_sh) > 0: act_sh.update(new_sh[np.argsort(-v_sh[new_sh])[:3500]].tolist())
        if len(new_fc) > 0: act_fc.update(new_fc[np.argsort(-v_fc[new_fc])[:2500]].tolist())

    nnz_w = int((np.abs(w_v) > 1e-5).sum()); nnz_t2 = int(((np.abs(w_v) > 1e-5) & (loc_tier == 2)).sum())
    nnz_f = int((np.abs(f_v) > 1e-5).sum())
    print(f"\nSolved min-excess: z={z_v:+.6f}, nnz={nnz_w}(t2={nnz_t2}), |w|_max={np.abs(w_v).max():.3f}, |f|_max={np.abs(f_v).max():.3f}({nnz_f})", flush=True)
    print("Triples exceeding M0[8] by > 0.005:")
    for i, tg in enumerate(tg8):
        if e8_v[i] > 0.005: print(f"  d=8 {tg}: M0={m0_8_vec[i]:.3f} -> M8*={m8_v[i]:.3f} (+{e8_v[i]:.3f})")
    print("Triples exceeding M0[9] by > 0.005:")
    for i, tg in enumerate(tg9):
        if e9_v[i] > 0.005: print(f"  d=9 {tg}: M0={m0_9_vec[i]:.3f} -> M9*={m9_v[i]:.3f} (+{e9_v[i]:.3f})")

    # Save solution for instant warm start!
    np.savez_compressed(P3 / "min_excess_seed.npz", w=w_v, f=f_v, alpha=a_v, m8=m8_v, m9=m9_v, e8=e8_v, e9=e9_v)

    def combined_crown_cnt(d, lk):
        cnt = Counter()
        for cid, m in corner_c6_ids_for_word(d, lk, c6_id).items(): cnt[cid] += m
        if d <= 7:
            for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): cnt[n_c8 + cid] += m
            for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): cnt[n_c8 + n_c9 + cid] += m
        return cnt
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

    be_f = sum(float(a_v[m]) * ep_data[m]["be"] for m in range(M))
    bf_f = sum(float(a_v[m]) * ep_data[m]["bf"] for m in range(M))
    tau_f = sum(float(a_v[m]) * ep_data[m]["tau"] for m in range(M))
    be_i = {ek: int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for ek, v in zip(eks, be_f.tolist())}
    bf_i = {}
    for fk, v in zip(fks, bf_f.tolist()):
        iv = int(math.ceil((max(0.0, float(v)) + 1e-6) * SCALE_FIN))
        if iv % 2 == 1: iv += 1
        bf_i[fk] = iv
    tau_i = [int(math.ceil((max(0.0, float(v)) + 1e-6) * SCALE_FIN)) for v in tau_f.tolist()]
    seam_theta = (be_i, bf_i, tau_i)

    _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_v), SCALE_FIN)
    comb_rls = rsst8_rls_S + adj_rls
    cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
    print(f"\n=== EXACT 14-THREAD C++ B&B BENCHMARK (rls={len(comb_rls)}, max_5g={m5g_c/SCALE_FIN:.6f}, d>=15 ub={(6-15)+15*m5g_c/SCALE_FIN:+.5f}) ===", flush=True)
    words_hi = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
    w5 = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6 = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7 = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    w8 = [list(w) for w in gfp.gen_expected_words(8)]
    for lbl, ws in [
        ("d5(>=8)", [(5, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(5, lk).items())) for _, lk in w5]),
        ("d6(>=8)", [(6, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(6, lk).items())) for _, lk in w6]),
        ("d7(>=8)", [(7, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(7, lk).items())) for _, lk in w7]),
        ("d8_ALL",  [(8, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(8, lk).items())) for lk in w8]),
        ("d9",      [(9, list(w), 0) for w in words_hi[9]]),
        ("d10..14", [(dh, list(w), 0) for dh in (10, 11, 12, 13, 14) for w in words_hi[dh]]),
    ]:
        tb = time.time()
        op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws, n_threads=14, max_wits=1, seam_theta=seam_theta)
        mx = max((x["witness_q_with_seam"] / SCALE_FIN for x in op), default=0.0)
        print(f"  {lbl:8s}: open = {len(op):5d}/{len(ws):5d} (max_q={mx:+.5f}) [{time.time()-tb:.1f}s]", flush=True)
    print(f"Total wall: {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
