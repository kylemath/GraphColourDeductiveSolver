#!/usr/bin/env python3
"""
20-second Laser Diagnostic: With `crown12(8, B, B)` + ALL 25,395 d=8 words locked + `is_nu8 == hb_w0` locked,
how tightly can we lock `m9_5g` (all the way down to `M0[9]` exact -> 0 d>=9 reopening!) and STILL get `z_pure = 0` on T3?!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)
warnings.filterwarnings("ignore", message=".*Unrecognized options.*")
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_bb_hat567_h23,
    build_exact_5g_h23_coupling,
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word

SCALE_FIN = 720_720
CAP_5G = 0.59992


def main():
    t0 = time.time()
    c6_id, alive_triples, _, _, _ = load_crown12_8BB()
    n_c6 = len(c6_id)

    supp = np.load(EXP / "step2u_dual_support.npz")
    supp_idx = supp["supp_idx"].tolist()
    shells_all = json.loads((EXP / "step2u_laser_shells.json").read_text(encoding="utf-8"))
    shells = [shells_all[i] for i in supp_idx]

    _, _, _, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
    K = len(hb_basis)
    unit_rules = lp.expand_basis_unit_rules(hb_basis)
    unit_by_nu_tgt = defaultdict(list)
    for k_idx, rls in enumerate(unit_rules):
        nu = rls[0][0]
        sp2_lo = min(rl[2][2][0][0] for rl in rls)
        sp2_hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, sp2_lo), min(9, sp2_hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_idx, rls))

    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_plain = defaultdict(list)
    for rl in rsst8_rls_10:
        rsst8_plain[rl[0]].append(rl)

    is_nu8 = np.array([hb_basis[k][1] == 8 for k in range(K)], dtype=bool)
    hits_8 = np.zeros(K, dtype=bool)
    hits_9 = np.zeros(K, dtype=bool)
    has_sp3 = np.zeros(K, dtype=bool)
    has_hatfan = np.zeros(K, dtype=bool)
    for k in range(K):
        for ck, v in hb_basis[k][3]:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8[k] = True
                if v[2] >= 9: hits_9[k] = True
            if ck == ".sp" and v[0] == 3: has_sp3[k] = True
            if ck in (".hat", ".fan"): has_hatfan[k] = True
    broad_hat8 = hits_8 & has_hatfan & (~has_sp3)
    broad_hat9 = hits_9 & has_hatfan & (~has_sp3)

    envs = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules[:K_base], rsst8_plain) for td in (8, 9)}
    fg_list, fg_id, fg_rows = build_exact_5g_h23_coupling(unit_rules, K_base, envs[9][2])
    n_fg = len(fg_list)
    out8_1r_nz = [k for k in range(K) if hb_basis[k][1] == 8 and abs(float(hb_w0[k])) > 1e-9
                  and not any(ck in (".hat", ".fan") for ck, _ in hb_basis[k][3])]

    M0 = {}
    for td in (8, 9):
        ek_t, tg_t, _, rows_t = envs[td]
        m0 = np.full(len(tg_t), -1e9)
        for tid, r8_c, rd in rows_t:
            v = r8_c
            for (kind, iv), val in rd.items():
                gk = iv if kind == "w" else ek_t[iv]
                wv = float(hb_w0[gk])
                v += val * (max(0.0, wv) if kind == "u" else wv)
            if v > m0[tid]: m0[tid] = v
        M0[td] = np.minimum(m0, CAP_5G if td == 9 else 10.0)

    # With ALL is_nu8 locked to hb_w0 (both 8->B AND 8->9!), EVERY out8_1r_nz rule is FIXED!
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    tid8 = envs[8][2]
    pat_min_slack = {}
    n_stat_all = 0
    for lk in w8_all:
        c6_cnt = corner_c6_ids_for_word(8, lk, c6_id)
        inc = sum(float(M0[8][tid8[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))]])
                  for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        out_v = 0.0
        for k in out8_1r_nz:
            wk = float(hb_w0[k])
            for i in range(8):
                for rl in unit_rules[k]:
                    if fit(True, i, rl) is not None:
                        out_v += wk
        q_stat = -2.0 + inc - out_v
        if q_stat < -0.002:
            n_stat_all += 1
            sl = -q_stat - 0.002
        else:
            sl = 0.0
        if c6_cnt:
            sig = tuple(sorted(c6_cnt.items()))
            if sig not in pat_min_slack or sl < pat_min_slack[sig]:
                pat_min_slack[sig] = sl
    print(f"With ALL is_nu8 locked: {n_stat_all}/25395 d=8 words statically closed, {len(pat_min_slack)} patterns [{time.time()-t0:.1f}s]", flush=True)

    # Vectorize T3 shells once
    by_w = defaultdict(list)
    for idx, s in enumerate(shells):
        by_w[(int(s["d"]), tuple(int(x) for x in s["link"]))].append(idx)
    sh_rd = [None] * len(shells); sh_c6 = [None] * len(shells)
    sh_b0 = np.zeros(len(shells)); sh_sm = np.zeros((len(shells), M))
    for (d, lk_t), idxs in by_w.items():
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
        c6_cnt = corner_c6_ids_for_word(d, lk, c6_id)
        for idx in idxs:
            sh_i = {int(k): int(v) for k, v in shells[idx]["witness_shell"].items()}
            tot = float(6 - d) + sum(val for val, cnds in r8_all if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds))
            rd = {}
            for col, sgn, cnds in b_all:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                    v = rd.get(col, 0.0) + sgn
                    if v == 0.0: rd.pop(col, None)
                    else: rd[col] = v
            sh_rd[idx] = rd; sh_b0[idx] = tot; sh_c6[idx] = c6_cnt
            for m in range(M):
                sh_sm[idx, m] = sum(ws for ws, cs in ep_terms[m] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN

    tid9_map = envs[9][2]
    m9_exact = np.array([min(CAP_5G, float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]])) for b0, b1, b2, b3, b4 in fg_list])
    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    m9_tight = np.array([
        min(CAP_5G, max(float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]]),
                        _tight9.get((min(b1, b3), b2, max(b1, b3)), float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]]) + 0.02)))
        for b0, b1, b2, b3, b4 in fg_list
    ])

    def run_case(label: str, fg_cap_vec: np.ndarray, lock_all_nu8: bool):
        ts = time.time()
        off_w = 0; off_al = K; off_z = K + M; cur = off_z + 1
        off_u = {}; off_m = {}
        for td in (8, 9):
            off_u[td] = cur; cur += len(envs[td][0])
            off_m[td] = cur; cur += len(envs[td][1])
        off_m9fg = cur; cur += n_fg
        off_f = cur; cur += n_c6
        nvars = cur
        c_obj = np.zeros(nvars); c_obj[off_z] = 1.0
        bnds = []
        for k in range(K):
            w0 = float(hb_w0[k])
            if is_nu8[k] and (lock_all_nu8 or not hits_9[k]): bnds.append((w0, w0))
            elif is_nu8[k] and hits_9[k]: bnds.append((0.0, max(0.0, w0)))
            else:
                lo = w0 - 2.60
                hi = min(w0, w0 + 2.60) if (broad_hat8[k] or broad_hat9[k]) else (w0 + 2.60)
                bnds.append((lo, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        for td in (8, 9):
            bnds += [(0.0, None)] * len(envs[td][0])
            if td == 9: bnds += [(-2.0, 2.5)] * len(envs[9][1])
            else: bnds += [(0.0, float(M0[8][i])) for i in range(len(envs[8][1]))]
        bnds += [(0.0, float(fg_cap_vec[i])) for i in range(n_fg)]
        bnds += [(-0.5, 0.5)] * n_c6
        ri = []; cj = []; vl = []; rb = []; rs = 0
        for td in (8, 9):
            ek_t, _, _, rows_t = envs[td]
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_u[td] + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_u[td] + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_m[td] + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m[9] + tid); vl.append(1.0)
            for k, mult in h23_terms:
                ri.append(rs); cj.append(off_w + k); vl.append(mult)
            ri.extend([rs, rs]); cj.extend([off_m9fg + fid, off_z]); vl.extend([-1.0, -1.0]); rb.append(0.0); rs += 1
        for idx in range(len(shells)):
            for k, v in sh_rd[idx].items():
                ri.append(rs); cj.append(off_w + k); vl.append(v)
            for m in range(M):
                if sh_sm[idx, m] != 0.0:
                    ri.append(rs); cj.append(off_al + m); vl.append(float(sh_sm[idx, m]))
            for cid, mult in sh_c6[idx].items():
                ri.append(rs); cj.append(off_f + cid); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0); rb.append(-float(sh_b0[idx])); rs += 1
        for ka, kb, kc in alive_triples:
            for cid, mult in Counter((ka, kb, kc)).items():
                ri.append(rs); cj.append(off_f + cid); vl.append(-float(mult))
            rb.append(0.0); rs += 1
        for sig, sl in pat_min_slack.items():
            for cid, mult in sig:
                ri.append(rs); cj.append(off_f + cid); vl.append(float(mult))
            rb.append(sl); rs += 1
        A_ub = csc_matrix((np.array(vl), (np.array(ri), np.array(cj))), shape=(rs, nvars))
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=int), np.arange(off_al, off_al + M))), shape=(1, nvars))
        res = linprog(c_obj, A_ub=A_ub, b_ub=np.array(rb), A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                      method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-7})
        print(f"  [{label}] status={res.status} z_pure={float(res.x[off_z]):+.6f} dt={time.time()-ts:.2f}s", flush=True)

    run_case("ALL is_nu8 LOCKED + M9 <= M0[9] EXACT (0 d>=9 inflation!)", m9_exact, True)
    run_case("ALL is_nu8 LOCKED + M9 <= M0[9] + 0.02", np.minimum(CAP_5G, m9_exact + 0.02), True)
    run_case("ALL is_nu8 LOCKED + M9 <= tight9", m9_tight, True)


if __name__ == "__main__":
    main()
