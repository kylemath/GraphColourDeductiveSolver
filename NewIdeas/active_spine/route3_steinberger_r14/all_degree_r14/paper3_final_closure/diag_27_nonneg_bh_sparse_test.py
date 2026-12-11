#!/usr/bin/env python3
"""
Diagnostic 27 (~3 min):
  Tests `C2_NONNEG_BH` (`w[k] >= 0` on ALL `B -> H` rules — proven `z_pure = +0.000000` on all 138,219 shells
  at `CAP_5G = 0.59950` with lean `9B` crowns!) in two super-clean steps:
    Step 1 (~15s): Check if locking `B -> H` `t2` (`.hat/.fan` on `B -> H`) to `hb_w0` while keeping
                   `B -> H` `t0, t1, H23 >= 0` and `B -> B` `t0..t3` free stays `z_pure = 0.000000`!
    Step 2 (~90s): Solve `NONNEG_BH` with STRONG crown-first tiered L1 sparsity
                   (`f_9B = 0.25x` vs `t0 = 1x, H23 = 3x, t1 = 15x, t2 = 60x, t3 = 120x`,
                   `CAP_5G = 0.59950`, 2-tier soft `e5/e5t`, and ZERO redundant `u8/u9` vars since `w >= 0`!),
                   save `diag27_nonneg_bh_seed.npz`, and IMMEDIATELY evaluate in 14-thread exact C++ B&B
                   (`d5..d10` + `d8_ns` + `cp5[9..14]`)!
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
    build_exact_5g_h23_coupling,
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
CAP_5G = 0.59950
N_BNB_THREADS = 14


def cpp_eval_chunked(comb_rls, ws_list, seam_theta=None, chunk=5000):
    if not ws_list: return []
    out = []
    for s in range(0, len(ws_list), chunk):
        op, _ = cpp_eval_words_per_shift(
            BANK_TXT, comb_rls, SCALE_FIN, ws_list[s:s + chunk],
            n_threads=N_BNB_THREADS, max_wits=1, seam_theta=seam_theta,
        )
        out.extend(op)
    return out


def main():
    t0 = time.time()
    st = pickle.load(open(P3 / "paper3_v4_locked8_state.pkl", "rb"))
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]
    sh_seams = np.array(st["shell_seams"], dtype=np.float64)
    act_by_d = st["act_by_d"]
    ns = len(sh_rows)
    w_prev = st["w_prev"]; alpha_prev = st["alpha_prev"]
    saved_sh = set(st.get("active_sh_set", []))

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb; nf_9B = n_c9 + n_cb

    _, eks, fks, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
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
    active_nb = np.flatnonzero((np.arange(K_full) < K_base) & ((tier_f <= 2) | is_bb_hat5_f)).tolist()
    active_h23 = list(range(K_base, K_full))
    active_ks = active_nb + active_h23
    K_nb = len(active_nb); K = len(active_ks)
    loc_b = [hb_basis[k] for k in active_ks]; loc_u = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]
    loc_nu8 = is_nu8_f[active_ks]; loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]
    loc_hitsH = (loc_h8 | loc_h9); loc_is_h23 = np.arange(K) >= K_nb
    loc_br = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) for k in active_ks])

    # Verify ZERO negative w0 on hitsH!
    assert (loc_w0[loc_hitsH] >= -1e-9).all(), "Unexpected negative hb_w0 on hitsH!"

    envs_base = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    M0_base = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = envs_base[td]
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0_base[td] = (tid_f, np.minimum(m0, CAP_5G if td == 9 else 10.0))

    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_b[:K_nb], loc_u[:K_nb], rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            # Since w[k] >= 0 for ALL hitsH (hence ALL ek!), `u_iv == w[ek[iv]]` IDENTICALLY!
            rd_w = {}
            for (kind, iv), val in rd.items():
                kk = ek[iv] if kind == "u" else iv
                rd_w[kk] = rd_w.get(kk, 0.0) + val
            sig = (tid, tuple(sorted(rd_w.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    tg8, tid8_m, env8_rows = envs[8]; tg9, tid9_m, env9_rows = envs[9]
    fg_list, _, fg_rows = build_exact_5g_h23_coupling(loc_u, K_nb, tid9_m)
    print(f"Simplified NONNEG_BH envelopes (ZERO u8/u9 aux vars!): env8={len(env8_rows)}, env9={len(env9_rows)}, fg5={len(fg_rows)}", flush=True)

    m8_b = np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8])
    for i, tg in enumerate(tg8):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_b[i] = max(m8_b[i], 0.24)
        elif tg[1] <= 7 and min(tg[0], tg[2]) >= 8: m8_b[i] = max(m8_b[i], 0.50)

    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.330, (6, 5, 7): CAP_5G, (7, 7, 7): 0.330,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    fg_M09 = np.array([min(CAP_5G, float(M0_base[9][1][M0_base[9][0][tg9[tid]]])) for tid, _ in fg_rows])
    fg_tight9 = np.array([
        min(CAP_5G, max(float(fg_M09[fid]), _tight9.get(tg9[tid], float(fg_M09[fid]) + 0.02)))
        for fid, (tid, _) in enumerate(fg_rows)
    ])

    ip_fc = [0]; ix_fc = []; dt_fc = []; rb_fc = []
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    FC_9B = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), nf_9B))
    b_fc_9B = np.array(rb_fc)

    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    for idx in range(ns):
        for k, v in sh_rows[idx][0].items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[idx].items():
            if cid >= n_c8: fix.append(cid - n_c8); fdt.append(float(mult))
        fip.append(len(fix))
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(ns, K))
    F_9B = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(ns, nf_9B))
    b0_all = np.array([r[1] for r in sh_rows], dtype=np.float64)

    # Step 1: Quick test — can we ALSO lock B -> H t2 (.hat/.fan on B -> H) to hb_w0?
    def solve_sparse_nonneg(name: str, lock_H_t2=False, sparse_obj=True):
        ts = time.time()
        n_fg = len(fg_rows)
        off_w = 0; off_al = K; off_z = K + M
        off_m8 = off_z + 1; off_m9 = off_m8 + len(tg8)
        off_f = off_m9 + len(tg9)
        cur = off_f + nf_9B
        if sparse_obj:
            off_tw = cur; cur += K
            off_tf = cur; cur += nf_9B
            off_e5 = cur; cur += n_fg
            off_e5t = cur; cur += n_fg
        nvars = cur

        c = np.zeros(nvars)
        c[off_z] = 5000.0 if sparse_obj else 1.0
        if sparse_obj:
            # Crown-first, super-sparse tiered L1: crowns 240x cheaper than t2, 480x cheaper than t3!
            mult_w = np.array([1.0, 12.0, 50.0, 100.0])[loc_tier].astype(np.float64)
            mult_w[K_nb:] = 3.0
            c[off_tw:off_tw + K] = 0.004 * mult_w
            c[off_tf:off_tf + nf_9B] = 0.0005
            c[off_e5:off_e5 + n_fg] = 1.0
            c[off_e5t:off_e5t + n_fg] = 8.0

        bnds = []
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_nu8[k] and not loc_h9[k]:
                lo, hi = w0, w0
            elif loc_nu8[k] and loc_h9[k]:
                lo, hi = 0.0, max(0.0, w0)
            elif lock_H_t2 and loc_hitsH[k] and (not loc_is_h23[k]) and loc_tier[k] >= 2 and abs(w0) < 1e-9:
                lo, hi = w0, w0
            elif loc_hitsH[k]:
                lo = 0.0
                hi = min(w0, w0 + 2.4) if loc_br[k] else (w0 + 2.4)
            else:
                lo, hi = w0 - 2.4, w0 + 2.4
            bnds.append((lo, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(-2.0, float(m8_b[i])) for i in range(len(tg8))]
        bnds += [(-2.0, 3.0)] * len(tg9)
        bnds += [(-0.75, 0.75)] * nf_9B
        if sparse_obj:
            bnds += [(0.0, None)] * (K + nf_9B + 2 * n_fg)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for off_mt, rows_t in ((off_m8, env8_rows), (off_m9, env9_rows)):
            for tid, r8_c, rd_w in rows_t:
                for k, val in rd_w.items():
                    ri.append(rs); cj.append(off_w + k); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0])
                rb.append(-r8_c); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
            for k_h, mult in h23_terms:
                ri.append(rs); cj.append(off_w + k_h); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0)
            rb.append(CAP_5G); rs += 1
            if sparse_obj:
                for off_e, cap_e in ((off_e5, fg_M09[fid]), (off_e5t, fg_tight9[fid])):
                    ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
                    for k_h, mult in h23_terms:
                        ri.append(rs); cj.append(off_w + k_h); vl.append(float(mult))
                    ri.append(rs); cj.append(off_e + fid); vl.append(-1.0)
                    rb.append(float(cap_e)); rs += 1
        if sparse_obj:
            ik = np.arange(K, dtype=np.int32)
            r0 = rs
            r_w = np.concatenate([np.repeat(r0 + ik, 2), np.repeat(r0 + K + ik, 2)])
            c_w = np.concatenate([
                np.column_stack([off_w + ik, off_tw + ik]).ravel(),
                np.column_stack([off_w + ik, off_tw + ik]).ravel(),
            ])
            v_w = np.concatenate([np.tile([1.0, -1.0], K), np.tile([-1.0, -1.0], K)])
            b_w = np.concatenate([loc_w0, -loc_w0])
            r1 = r0 + 2 * K
            if_i = np.arange(nf_9B, dtype=np.int32)
            r_f = np.concatenate([np.repeat(r1 + if_i, 2), np.repeat(r1 + nf_9B + if_i, 2)])
            c_f = np.concatenate([
                np.column_stack([off_f + if_i, off_tf + if_i]).ravel(),
                np.column_stack([off_f + if_i, off_tf + if_i]).ravel(),
            ])
            v_f = np.concatenate([np.tile([1.0, -1.0], nf_9B), np.tile([-1.0, -1.0], nf_9B)])
            b_f = np.zeros(2 * nf_9B)
            rs = r1 + 2 * nf_9B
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

        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        v0 = S_all @ w_prev + b0_all + sh_seams @ alpha_prev
        act_sh = set(saved_sh) if saved_sh else set(np.argsort(-v0)[:6500].tolist())
        act_sh.update(np.argsort(-v0)[:3000].tolist())
        act_fc = set(range(0, FC_9B.shape[0], 3))

        for rnd in range(10):
            tr = time.time()
            idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
            ifc = np.array(sorted(act_fc), dtype=np.int32); nfc = len(ifc)
            Sa = S_all[idx_a].tocoo(); Fa = F_9B[idx_a].tocoo(); sma = sh_seams[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                               (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                                np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                              shape=(na, nvars))
            FCa = FC_9B[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                          b_ub=np.concatenate([-b0_all[idx_a], b_fc_9B[ifc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-4})
            if not res.success and res.x is None:
                res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                              b_ub=np.concatenate([-b0_all[idx_a], b_fc_9B[ifc], b_core]),
                              A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                              method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 5e-4})
            w_v = res.x[:K]; f_v = res.x[off_f:off_f + nf_9B]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum()
            z_v = float(res.x[off_z])
            v_sh = S_all @ w_v + F_9B @ f_v + b0_all + sh_seams @ a_v - z_v
            v_fc = FC_9B @ f_v - b_fc_9B
            nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 3e-4) if int(i) not in act_sh], dtype=np.int32)
            nfc_n = np.array([int(i) for i in np.flatnonzero(v_fc > 3e-4) if int(i) not in act_fc], dtype=np.int32)
            print(f"    [{name} r={rnd} na={na} nfc={nfc} z={z_v:+.6f} +({len(nsh)},{len(nfc_n)}) dt={time.time()-tr:.1f}s]", flush=True)
            if len(nsh) <= 40 and len(nfc_n) == 0: break
            if len(nsh) > 0: act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3500]].tolist())
            if len(nfc_n) > 0: act_fc.update(nfc_n[np.argsort(-v_fc[nfc_n])[:2500]].tolist())
            if not sparse_obj and z_v > 0.002: break
        dw = np.abs(w_v - loc_w0)
        print(f"  ==> [{name}] z={z_v:+.6f} |f|={np.abs(f_v).max():.3f}(nnz={(np.abs(f_v)>1e-4).sum()}) "
              f"nnz_dw={int((dw>1e-4).sum())} (t0={int(((dw>1e-4)&(loc_tier==0)&(~loc_is_h23)).sum())}, "
              f"H23={int(((dw>1e-4)&loc_is_h23).sum())}, t1={int(((dw>1e-4)&(loc_tier==1)).sum())}, "
              f"t2={int(((dw>1e-4)&(loc_tier==2)).sum())}, t3={int(((dw>1e-4)&(loc_tier==3)).sum())}) "
              f"nnz_BH={int(((np.abs(w_v)>1e-4)&loc_hitsH).sum())} [{time.time()-ts:.1f}s]", flush=True)
        return w_v, f_v, a_v, z_v

    print("\n=== STEP 1: CAN WE ALSO LOCK B->H t2 (.hat/.fan on B->H) TO hb_w0? ===", flush=True)
    _, _, _, z_lockht2 = solve_sparse_nonneg("S1_NONNEG_BH_lockHt2", lock_H_t2=True, sparse_obj=False)

    print("\n=== STEP 2: CROWN-FIRST SUPER-SPARSE NONNEG_BH ON ALL 138,219 SHELLS ===", flush=True)
    use_lock = (z_lockht2 < 1e-4)
    w_sp, f9b_sp, a_sp, z_sp = solve_sparse_nonneg(
        f"S2_SPARSE_NONNEG_BH(lockHt2={use_lock})", lock_H_t2=use_lock, sparse_obj=True
    )
    f_full = np.zeros(n_f_tot, dtype=np.float64); f_full[n_c8:] = f9b_sp
    np.savez_compressed(P3 / "diag27_nonneg_bh_seed.npz", w=w_sp, f=f_full, alpha=a_sp, z=np.array(z_sp), lock_H_t2=np.array(use_lock))

    # Step 3: IMMEDIATE EXACT C++ B&B EVALUATION!
    print("\n=== STEP 3: EXACT C++ B&B EVALUATION OF SPARSE NONNEG_BH ===", flush=True)
    f9_i = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f9b_sp[:n_c9].tolist()]
    min9 = min(f9_i[kb] + f9_i[kc] for kb, kc in alive_9bb)
    if min9 < 0: f9_i = [x + ((-min9 + 1) // 2) for x in f9_i]
    fb_i = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f9b_sp[n_c9:].tolist()]
    minb = min(sum(fb_i[c] for c in tup) for tup in alive_bbb)
    if minb < 0: fb_i = [x + (-minb) for x in fb_i]
    be_f = sum(float(a_sp[m]) * ep_data[m]["be"] for m in range(M))
    bf_f = sum(float(a_sp[m]) * ep_data[m]["bf"] for m in range(M))
    tau_f = sum(float(a_sp[m]) * ep_data[m]["tau"] for m in range(M))
    seam_theta = (
        {eks[i]: int(math.ceil(float(be_f[i]) * SCALE_FIN)) + 1 for i in range(len(eks))},
        {fks[i]: max(0, 2 * (int(math.ceil(float(bf_f[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))},
        [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau_f.tolist()],
    )
    _, adj_rls = lp.build_int_rules_from_weights(loc_b, list(w_sp), SCALE_FIN)
    comb_rls = rsst8_rls_S + adj_rls
    cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
    print(f"  rls={len(comb_rls)}, raw_max_5g={m5g_c}/{SCALE_FIN}={m5g_c/SCALE_FIN:.6f} (d>=15 ub={(6-15)+15*m5g_c/SCALE_FIN:+.5f})", flush=True)

    def qc_b(d, lk):
        tot = 0
        for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): tot += m * f9_i[cid]
        for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): tot += m * fb_i[cid]
        return tot

    w5 = [(5, list(w), qc_b(5, list(w))) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6 = [(6, list(w), qc_b(6, list(w))) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7 = [(7, list(w), qc_b(7, list(w))) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    w8 = [(8, list(w), 0) for w in gfp.gen_expected_words(8)]
    for lbl, ws_l in [("d5(>=8)", w5), ("d6(>=8)", w6), ("d7(>=8)", w7), ("d8_ALL", w8)]:
        tb = time.time()
        op = cpp_eval_chunked(comb_rls, ws_l, seam_theta=seam_theta, chunk=5000)
        mx = max((w["witness_q_with_seam"] / SCALE_FIN for w in op), default=0.0)
        print(f"  {lbl:8s}: open={len(op):5d}/{len(ws_l):5d} (max_q={mx:+.5f}) [{time.time()-tb:.1f}s]", flush=True)
    if 15 * m5g_c < 9 * SCALE_FIN:
        wh = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
        print(f"  cp5 word counts d=9..14: { {d: len(wh[d]) for d in range(9, 15)} }", flush=True)
        for dg in (9, 10):
            tb = time.time()
            op = cpp_eval_chunked(comb_rls, [(dg, list(w), 0) for w in wh[dg]], chunk=5000)
            mx = max((w["witness_q_with_seam"] / SCALE_FIN for w in op), default=0.0)
            print(f"  d{dg:<7d}: open={len(op):5d}/{len(wh[dg]):5d} (max_q={mx:+.5f}) [{time.time()-tb:.1f}s]", flush=True)
    print(f"\nDone diag_27 in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
