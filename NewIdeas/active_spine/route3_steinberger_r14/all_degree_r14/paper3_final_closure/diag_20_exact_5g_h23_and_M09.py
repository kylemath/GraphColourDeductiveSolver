#!/usr/bin/env python3
"""
Diagnostic 20 (~2 min):
  HUGE BUG-CATCH from comparing `diag_17` vs `diag_19`:
    `K=8,657` (`tier <= 2 | is_bb_hat5`) INCLUDES all 328 1-ring 5-gram `H23` rules (`k = 10,113..10,440`)!
    In `diag_15b..19`, we accidentally passed `H23` into 3-gram `build_cell_coupled_3g_envelope` (crushing them!),
    instead of coupling them via exact 1,300-row 5-gram `build_exact_5g_h23_coupling`!

  Here we couple `k < K_base` via 3-gram `env8`/`env9` AND `k >= K_base` (`328` 1-ring H23) via
  EXACT 5-gram `build_exact_5g_h23_coupling`:
    Test A: `fg_cap[fid] = min(CAP_5G, M0[9][tid])` (EXACT RSST M0[9] on all 1,300 5-grams!)
    Test B (if Test A has z > 0.0001): `fg_cap[fid] = min(CAP_5G, tight9[tid])` WITH per-5gram excess
            penalty `lam_e5 = 4.0` on `max(0, m9_5g[fid] - M0[9][tid])`!
  Then immediately benchmark the winning solution with EXACT 14-thread C++ `cpp_cp5` + `fast_hb_bnb`
  across ALL `d = 5..14`!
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

    # Partition active_ks cleanly: first all k < K_base, then all H23 (k >= K_base)!
    is_bb_hat5_f = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3) & is_hat5_only_f
    active_nb = np.flatnonzero((np.arange(K_full) < K_base) & ((tier_f <= 2) | is_bb_hat5_f)).tolist()
    active_h23 = list(range(K_base, K_full))
    active_ks = active_nb + active_h23
    K_nb = len(active_nb); K = len(active_ks)
    g2l = {k: i for i, k in enumerate(active_ks)}
    loc_basis = [hb_basis[k] for k in active_ks]
    loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]; loc_is_nu8 = is_nu8_f[active_ks]; loc_h9 = hits_9_f[active_ks]
    loc_hf = has_hf_f[active_ks]
    loc_broad = (hits_8_f | hits_9_f)[active_ks] & loc_hf & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) for k in active_ks], dtype=np.float64)
    print(f"Clean basis: K={K} = {K_nb} base (tier<=2 + 468 bb_hat5) + {len(active_h23)} 1-ring 5-gram H23!", flush=True)

    # Exact 3-gram env8 & env9 ONLY on loc_basis[:K_nb] + EXACT 5-gram coupling for loc_basis[K_nb:]!
    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_basis[:K_nb], loc_units[:K_nb], rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    ek8, tg8, tid8_m, env8_rows = envs[8]
    ek9, tg9, tid9_m, env9_rows = envs[9]
    fg_list, fg_id, fg_rows = build_exact_5g_h23_coupling(loc_units, K_nb, tid9_m)
    n_fg = len(fg_list)
    print(f"Envelopes: env8=({len(ek8)},{len(tg8)},{len(env8_rows)}), env9=({len(ek9)},{len(tg9)},{len(env9_rows)}), exact 5g H23={n_fg}", flush=True)

    # Compute legacy M0[8] and M0[9] from hb_w0 on full K_base
    M0_vec = {}
    for td, tg_loc in ((8, tg8), (9, tg9)):
        ek_f, tg_f, tid_f, rows_f = build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain)
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        m0 = np.minimum(m0, CAP_5G if td == 9 else 10.0)
        M0_vec[td] = np.array([float(m0[tid_f[tg]]) for tg in tg_loc], dtype=np.float64)

    # Also compute exact cp5 of pure hb_w0 for comparison
    _, adj0 = lp.build_int_rules_from_weights(hb_basis, list(hb_w0), SCALE_FIN)
    cp5_0, _ = cpp_cp5(rsst8_rls_S + adj0, SCALE_FIN)
    # Build per-5gram M0[9] and tight9 caps
    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    fg_M09 = np.array([min(CAP_5G, float(M0_vec[9][tid])) for tid, _ in fg_rows], dtype=np.float64)
    fg_M09_p03 = np.minimum(CAP_5G, fg_M09 + 0.03)
    fg_tight9 = np.array([min(CAP_5G, max(float(M0_vec[9][tid]), _tight9.get(tg9[tid], float(M0_vec[9][tid]) + 0.02))) for tid, _ in fg_rows], dtype=np.float64)

    m8_b = M0_vec[8].copy()
    for i, tg in enumerate(tg8):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_b[i] = max(m8_b[i], 0.24)

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    out8_fixed_loc = [kl for kl in range(K_nb) if loc_is_nu8[kl] and not loc_h9[kl] and not loc_hf[kl] and abs(loc_w0[kl]) > 1e-9]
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
        for kg, v in sh_rows_v4[j][0].items():
            kl = g2l.get(kg)
            if kl is not None: ix.append(kl); dt.append(v)
        ip.append(len(ix))
        raw = raw_v4[j]; key = (int(raw["d"]), tuple(int(x) for x in raw["link"]))
        if key not in fc_cache: fc_cache[key] = combined_crown_cnt(key[0], list(key[1]))
        for cid, mult in fc_cache[key].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_sh[j] = sh_rows_v4[j][1]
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
    for sig, sl in pat_min_slack.items():
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(sl)
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)

    def run_5g_test(name: str, fg_cap: np.ndarray, lam_e5: float = 0.0, use_l1: bool = True):
        print(f"\n=== {name} (lam_e5={lam_e5}, use_l1={use_l1}) ===", flush=True)
        off_w = 0; off_al = K; off_z = K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8)
        off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
        off_e5 = off_m9 + len(tg9)
        off_f = off_e5 + (n_fg if lam_e5 > 0 else 0)
        off_tw = off_f + n_f_tot; off_tf = off_tw + K
        nvars = (off_tf + n_f_tot) if use_l1 else (off_f + n_f_tot)
        c = np.zeros(nvars); c[off_z] = 10000.0 if use_l1 else 1.0
        if lam_e5 > 0: c[off_e5:off_e5 + n_fg] = lam_e5
        if use_l1:
            t_mult = np.array([1.0, 2.0, 6.0, 30.0])[loc_tier]
            t_mult[K_nb:] = 1.5
            c[off_tw:off_tw + K] = 0.01 * t_mult
            c[off_tf:off_tf + n_f_tot] = 0.01

        bnds = []
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_is_nu8[k] and not loc_h9[k]: bnds.append((w0, w0))
            elif loc_is_nu8[k] and loc_h9[k]: bnds.append((0.0, max(0.0, w0)))
            else: bnds.append((w0 - 2.0, min(w0, w0 + 2.0) if loc_broad[k] else (w0 + 2.0)))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_b[i])) for i in range(len(tg8))]
        bnds += [(0.0, None)] * len(ek9) + [(-2.0, 3.0)] * len(tg9)  # m9_base bounded via exact 5g rows!
        if lam_e5 > 0: bnds += [(0.0, None)] * n_fg
        bnds += [(-0.5, 0.5)] * n_f_tot
        if use_l1: bnds += [(0.0, None)] * (K + n_f_tot)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for ek_t, off_ut, off_mt, rows_t in ((ek8, off_u8, off_m8, env8_rows), (ek9, off_u9, off_m9, env9_rows)):
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        # Exact 1,300 5-gram rows: m9_base[tid] + sum(H23) - z <= fg_cap[fid] (and optionally <= fg_M09[fid] + e5[fid])
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
            for k_h, mult in h23_terms:
                ri.append(rs); cj.append(off_w + k_h); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0)
            rb.append(float(fg_cap[fid])); rs += 1
            if lam_e5 > 0:
                ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
                for k_h, mult in h23_terms:
                    ri.append(rs); cj.append(off_w + k_h); vl.append(float(mult))
                ri.append(rs); cj.append(off_e5 + fid); vl.append(-1.0)
                rb.append(float(fg_M09[fid])); rs += 1
        if use_l1:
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
        else:
            A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
            b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        marg = 0.00015 if use_l1 else 0.0
        act_sh = set(range(0, n_sh, max(1, n_sh // 6000)))
        act_fc = set(range(0, len(rb_fc), max(1, len(rb_fc) // 3500)))
        for rnd in range(9):
            tr = time.time()
            ia = np.array(sorted(act_sh), dtype=np.int32); ifc = np.array(sorted(act_fc), dtype=np.int32)
            Sa = S_all[ia].tocoo(); Fa = F_all[ia].tocoo(); sma = sh_seams_v4[ia]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(len(ia), -1.0)]),
                               (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(len(ia), dtype=np.int32)]),
                                np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(len(ia), off_z, dtype=np.int32)]))),
                              shape=(len(ia), nvars))
            FCa = FC_all[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"), b_ub=np.concatenate([-b0_sh[ia] - marg, b_fc_all[ifc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-5})
            if not res.success:
                res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"), b_ub=np.concatenate([-b0_sh[ia] - marg, b_fc_all[ifc], b_core]),
                              A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-5})
            assert res.success, res.message
            w_v = res.x[off_w:off_w + K]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum()
            f_v = res.x[off_f:off_f + n_f_tot]; z_v = float(res.x[off_z])
            e5_s = float(res.x[off_e5:off_e5 + n_fg].sum()) if lam_e5 > 0 else 0.0
            v_sh = (S_all @ w_v + F_all @ f_v + b0_sh + sh_seams_v4 @ a_v - z_v) + marg
            v_fc = (FC_all @ f_v) - b_fc_all
            nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act_sh], dtype=np.int32)
            nfc = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
            print(f"  [{name}] r={rnd} na={len(ia)} nfc={len(ifc)} z={z_v:+.6f} e5={e5_s:.2f} |w|={np.abs(w_v).max():.2f} |f|={np.abs(f_v).max():.3f} +(sh={len(nsh)},fc={len(nfc)}) [{time.time()-tr:.1f}s]", flush=True)
            if z_v > 0.002 and rnd >= 2: break
            if len(nsh) == 0 and len(nfc) == 0: break
            if len(nsh) > 0: act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3500]].tolist())
            if len(nfc) > 0: act_fc.update(nfc[np.argsort(-v_fc[nfc])[:3000]].tolist())
        return w_v, f_v, a_v, z_v

    def eval_cpp(name, w_v, f_v, a_v):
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
        print(f"=== C++ BENCHMARK [{name}] (rls={len(comb_rls)}, max_5g={m5g_c/SCALE_FIN:.6f}, d>=15 ub={(6-15)+15*m5g_c/SCALE_FIN:+.5f}) ===", flush=True)
        print(f"  cp5: { {d: len(wh_c[d]) for d in range(9, 15)} }", flush=True)
        for lbl_d, ws in [
            ("d8_ALL",  [(8, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(8, lk).items())) for lk in w8_all]),
            ("d9",      [(9, list(w), 0) for w in wh_c[9]]),
            ("d10",     [(10, list(w), 0) for w in wh_c[10]]),
            ("d11..14", [(dh, list(w), 0) for dh in range(11, 15) for w in wh_c[dh]]),
        ]:
            if len(ws) > 40000:
                print(f"  {lbl_d:8s}: skipped ({len(ws)} words > 40k)", flush=True)
                continue
            tb = time.time()
            op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws, n_threads=14, max_wits=1)
            mx = max((x["witness_q_with_seam"] / SCALE_FIN for x in op), default=0.0)
            print(f"  {lbl_d:8s}: open={len(op):5d}/{len(ws):5d} max_q={mx:+.5f} [{time.time()-tb:.1f}s]", flush=True)

    # Test A: EXACT M0[9] on all 1,300 5-grams!
    wA, fA, aA, zA = run_5g_test("A_exact_M09_5g", fg_M09, lam_e5=0.0, use_l1=True)
    if zA <= 0.00014:
        np.savez_compressed(P3 / "diag20_A_M09_5g_seed.npz", w=wA, f=fA, alpha=aA, z=zA)
        eval_cpp("A_exact_M09_5g", wA, fA, aA)
    else:
        wB, fB, aB, zB = run_5g_test("B_M09p03_5g_e5", fg_M09_p03, lam_e5=1.0, use_l1=True)
        if zB <= 0.00014:
            np.savez_compressed(P3 / "diag20_B_M09p03_5g_seed.npz", w=wB, f=fB, alpha=aB, z=zB)
            eval_cpp("B_M09p03_5g_e5", wB, fB, aB)
        else:
            wC, fC, aC, zC = run_5g_test("C_tight9_5g_e5", fg_tight9, lam_e5=1.0, use_l1=True)
            if zC <= 0.00014:
                np.savez_compressed(P3 / "diag20_C_tight9_5g_seed.npz", w=wC, f=fC, alpha=aC, z=zC)
                eval_cpp("C_tight9_5g_e5", wC, fC, aC)
    print(f"\nDone diag_20 in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
