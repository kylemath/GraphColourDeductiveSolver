#!/usr/bin/env python3
"""
Diagnostic 17 (~90s):
  MASSIVE FINDING from task-4011:
    Pure `hb_w0` has `cp5 = {9:4846, 10:3852, 11:2219, 12:919, 13:205, 14:14}` and closes
    `d=9` (0/4846 in 4.9s), `d=10` (0/3852 in 3.8s), `d=14` (0/14 in 0.2s) with ZERO OPEN WORDS!
    Whereas even `M0[9] + 0.03` opened 10,757/13,104 d=9 words (`step2v_v4`)!

  Here we:
    1. Check pure `hb_w0` on `d = 8_ALL (25,395)` and `d = 11, 12, 13` (takes ~15s total!).
    2. Compute the EXACT pure feasibility `z_pure` (NO L1 distortion) + Farkas dual support for
       EXACT `M_9 <= min(CAP_5G, M0[9])` (ZERO d=9..14 blowup!) under:
         (A) K_t2 + bb_hat5_only (8,657) + m8_b + M0[9] + 3 crowns (32 EPs)
         (B) ALL K (10,441) + m8_b + M0[9] + 3 crowns (32 EPs)
         (C) ALL K (10,441) + M0[8] + M0[9] + 3 crowns (32 EPs)
         (D) Same as (A)/(B) but locking B->9+ EXACTLY to `hb_w0` (`w[k]=hb_w0[k]` for hits_9) vs free under M0[9]!
       And dump the exact top dual shells AND top dual `env8`/`env9` triples!
"""
from __future__ import annotations

from collections import Counter, defaultdict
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

    # Part 1: Verify pure hb_w0 on d=8_ALL and d=11,12,13!
    print("=== PART 1: Pure hb_w0 exact C++ B&B on d=8_ALL and d=11..13 ===", flush=True)
    _, adj0 = lp.build_int_rules_from_weights(hb_basis, list(hb_w0), SCALE_FIN)
    comb0 = rsst8_rls_S + adj0
    cp5_0, m5g_0 = cpp_cp5(comb0, SCALE_FIN)
    wh_0 = s2k.gen_words_from_cp5_shifted(cp5_0, m5g_0, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    for lbl, ws in [
        ("d8_ALL", [(8, lk, 0) for lk in w8_all]),
        ("d11",    [(11, list(w), 0) for w in wh_0[11]]),
        ("d12",    [(12, list(w), 0) for w in wh_0[12]]),
        ("d13",    [(13, list(w), 0) for w in wh_0[13]]),
    ]:
        tb = time.time()
        op, _ = cpp_eval_words_per_shift(BANK_TXT, comb0, SCALE_FIN, ws, n_threads=14, max_wits=1)
        mx = max((x["witness_q_with_seam"] / SCALE_FIN for x in op), default=0.0)
        print(f"  hb_w0 {lbl:6s}: open={len(op):4d}/{len(ws):5d} max_q={mx:+.5f} [{time.time()-tb:.1f}s]", flush=True)

    # Also check hb_w0 slightly scaled by 0.59992/0.60000 on B->9+ (or subtracting 0.0001 from 0.60 triples)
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
    fip = [0]; fix = []; fdt = []; b0_sh = np.empty(n_sh)
    for j in range(n_sh):
        raw = raw_v4[j]; key = (int(raw["d"]), tuple(int(x) for x in raw["link"]))
        if key not in fc_cache: fc_cache[key] = combined_crown_cnt(key[0], list(key[1]))
        for cid, mult in fc_cache[key].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_sh[j] = sh_rows_v4[j][1]
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(n_sh, n_f_tot))

    # Build M0[8] and M0[9] from hb_w0 on full K_base
    envs_base = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    M0_base = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = envs_base[td]
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0_base[td] = (tid_f, np.minimum(m0, CAP_5G if td == 9 else 10.0))

    # Test PURE feasibility (NO L1!) under EXACT M0[9] on B-shells ONLY (d=5,6,7) vs ALL 61,480 shells!
    d_arr = np.array([int(raw["d"]) for raw in raw_v4], dtype=np.int32)
    idx_B = np.flatnonzero(d_arr <= 7)

    def test_pure_feas(label: str, active_ks: list[int], use_m8b: bool, m9_slack: float, lock_to9_w0: bool, use_h23: bool, only_B: bool = False):
        g2l = {k: i for i, k in enumerate(active_ks)}
        K = len(active_ks)
        loc_basis = [hb_basis[k] for k in active_ks]
        loc_units = [unit_rules_full[k] for k in active_ks]
        loc_is_nu8 = is_nu8_f[active_ks]; loc_hits_9 = hits_9_f[active_ks]
        loc_hf = has_hf_f[active_ks]
        loc_broad = (hits_8_f | hits_9_f)[active_ks] & loc_hf & (~has_sp3_f[active_ks])
        loc_w0 = np.array([float(hb_w0[k]) for k in active_ks], dtype=np.float64)

        # Build S matrix on active_ks (for K_base portion + optional H23)
        k_base_loc = [i for i, k in enumerate(active_ks) if k < K_base]
        ip = [0]; ix = []; dt = []
        for j in range(n_sh):
            for kg, v in sh_rows_v4[j][0].items():
                kl = g2l.get(kg)
                if kl is not None: ix.append(kl); dt.append(v)
            ip.append(len(ix))
        S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(n_sh, K))

        # Build env8 & env9 on non-H23 rules
        loc_b_nb = [hb_basis[k] for k in active_ks if k < K_base]
        loc_u_nb = [unit_rules_full[k] for k in active_ks if k < K_base]
        envs = {}
        for td in (8, 9):
            ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_b_nb, loc_u_nb, rsst8_plain)
            seen = {}
            for tid, r8_c, rd in rows:
                sig = (tid, tuple(sorted(rd.items())))
                if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
            envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
        ek8, tg8, tid8_m, env8_rows = envs[8]
        ek9, tg9, tid9_m, env9_rows = envs[9]

        m8_cap = np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8])
        if use_m8b:
            for i, tg in enumerate(tg8):
                if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)):
                    m8_cap[i] = max(m8_cap[i], 0.24)
        m9_cap = np.minimum(CAP_5G, np.array([float(M0_base[9][1][M0_base[9][0][tg]]) for tg in tg9]) + m9_slack)

        # Optional exact 5g H23 coupling
        fg_list = []; fg_rows = []
        if use_h23:
            assert active_ks == list(range(K_full))
            fg_list, _, fg_rows = build_exact_5g_h23_coupling(unit_rules_full, K_base, tid9_m)

        out8_fixed_loc = [kl for kl in range(len(loc_b_nb)) if loc_is_nu8[kl] and not loc_hits_9[kl] and not loc_hf[kl] and abs(loc_w0[kl]) > 1e-9]
        pat_min_slack = {}
        for lk in w8_all:
            inc = sum(float(m8_cap[tid8_m[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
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

        off_w = 0; off_al = K; off_z = K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8)
        off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
        off_f = off_m9 + len(tg9)
        nvars = off_f + n_f_tot
        c = np.zeros(nvars); c[off_z] = 1.0

        bnds = []
        for k in range(K):
            w0 = float(loc_w0[k])
            if lock_to9_w0 and loc_hits_9[k]:
                bnds.append((w0, w0))
            elif loc_is_nu8[k] and not loc_hits_9[k]:
                bnds.append((w0, w0))
            elif loc_is_nu8[k] and loc_hits_9[k]:
                bnds.append((0.0, max(0.0, w0)))
            else:
                hi = min(w0, w0 + 2.2) if loc_broad[k] else (w0 + 2.2)
                bnds.append((w0 - 2.2, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_cap[i])) for i in range(len(tg8))]
        bnds += [(0.0, None)] * len(ek9) + [(-2.0, float(m9_cap[i])) for i in range(len(tg9))]
        bnds += [(-0.8, 0.8)] * n_f_tot

        ri = []; cj = []; vl = []; rb = []; rs = 0
        row_meta = []
        for tag, ek_t, off_ut, off_mt, tg_t, rows_t in (("8", ek8, off_u8, off_m8, tg8, env8_rows), ("9", ek9, off_u9, off_m9, tg9, env9_rows)):
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); row_meta.append(("u"+tag, tg_t[0])); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); row_meta.append(("env"+tag, tg_t[tid])); rs += 1
        if use_h23:
            for fg_i, tid9, h23_terms in fg_rows:
                b0, b1, b2, b3, b4 = fg_list[fg_i]
                cap5 = float(m9_cap[tid9])
                ri.append(rs); cj.append(off_m9 + tid9); vl.append(1.0)
                for k_h, mult in h23_terms:
                    ri.append(rs); cj.append(off_w + k_h); vl.append(float(mult))
                ri.append(rs); cj.append(off_z); vl.append(-1.0)
                rb.append(cap5); row_meta.append(("fg5", (b0,b1,b2,b3,b4))); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        pool = idx_B if only_B else np.arange(n_sh, dtype=np.int32)
        act_sh = set(pool[::max(1, len(pool) // 6000)].tolist())
        act_fc = set(range(0, len(rb_fc), max(1, len(rb_fc) // 5000)))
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
            b_ub = np.concatenate([-b0_sh[ia], b_fc_all[ifc], b_core])
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-5})
            if not res.success:
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                              method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-5})
            assert res.success, res.message
            w_v = res.x[off_w:off_w + K]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum()
            f_v = res.x[off_f:off_f + n_f_tot]; z_v = float(res.x[off_z])
            v_sh = (S_all[pool] @ w_v + F_all[pool] @ f_v + b0_sh[pool] + sh_seams_v4[pool] @ a_v - z_v)
            v_fc = (FC_all @ f_v) - b_fc_all
            new_sh = pool[np.flatnonzero(v_sh > 5e-5)]
            new_sh = np.array([int(i) for i in new_sh if int(i) not in act_sh], dtype=np.int32)
            new_fc = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
            print(f"  [{label}] r={rnd} na={len(ia)} nfc={len(ifc)} z={z_v:+.6f} +(sh={len(new_sh)},fc={len(new_fc)}) [{time.time()-tr:.1f}s]", flush=True)
            if len(new_sh) == 0 and len(new_fc) == 0:
                break
            if len(new_sh) > 0:
                # sort by violation in full pool
                v_map = {int(pool[p]): float(v_sh[p]) for p in range(len(pool))}
                act_sh.update(sorted(new_sh.tolist(), key=lambda ii: -v_map[ii])[:3500])
            if len(new_fc) > 0: act_fc.update(new_fc[np.argsort(-v_fc[new_fc])[:3500]].tolist())

        # Dump dual if z > 1e-5!
        if z_v > 1e-5 and res.ineqlin is not None and res.ineqlin.marginals is not None:
            y = -res.ineqlin.marginals
            y_sh = y[:len(ia)]; y_fc = y[len(ia):len(ia)+len(ifc)]; y_core = y[len(ia)+len(ifc):]
            print(f"  DUAL[{label}]: sum(y_sh)={y_sh.sum():.4f}, sum(y_fc)={y_fc.sum():.4f}, sum(y_core)={y_core.sum():.4f}", flush=True)
            top_sh = np.argsort(-y_sh)[:8]
            for pos in top_sh:
                if y_sh[pos] < 1e-3: break
                j = int(ia[pos]); raw = raw_v4[j]
                print(f"    sh y={y_sh[pos]:.4f} d={raw['d']} link={raw['link']}", flush=True)
            env_by_tg = defaultdict(float)
            for idx_c in np.flatnonzero(y_core > 1e-4):
                tag, tg = row_meta[int(idx_c)]
                if tag in ("env8", "env9", "fg5"):
                    env_by_tg[(tag, tg)] += float(y_core[idx_c])
            for (tag, tg), yv in sorted(env_by_tg.items(), key=lambda x: -x[1])[:12]:
                print(f"    {tag} {tg}: y={yv:.4f}", flush=True)
        return z_v

    is_bb_hat5_f = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3) & is_hat5_only_f
    ks_8657 = np.flatnonzero((tier_f <= 2) | is_bb_hat5_f).tolist()
    ks_all = list(range(K_full))

    print("\n=== PART 2: Exact M0[9] Pure Feasibility + Farkas Duals ===", flush=True)
    test_pure_feas("A_8657_m8b_M09_Bonly", ks_8657, use_m8b=True, m9_slack=0.0, lock_to9_w0=False, use_h23=False, only_B=True)
    test_pure_feas("B_ALL_m8b_M09_Bonly", ks_all, use_m8b=True, m9_slack=0.0, lock_to9_w0=False, use_h23=True, only_B=True)
    test_pure_feas("C_ALL_M08_M09p03_ALL", ks_all, use_m8b=False, m9_slack=0.03, lock_to9_w0=False, use_h23=True, only_B=False)
    print(f"\nDone diag_17 in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
