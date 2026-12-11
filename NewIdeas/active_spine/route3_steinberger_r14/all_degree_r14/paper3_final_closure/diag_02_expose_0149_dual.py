#!/usr/bin/env python3
"""
Diagnostic 02 (8 seconds!):
  Expose the EXACT dual support shells of the `+0.149860` barrier under `tier<=2 + H23 + 8BB + 9BB + BBB`,
  AND compute the exact Farkas reduced costs of ALL `1,746` `bb_hat567` schemas against that dual `y`!
  This reveals IN ONE GLANCE:
    1. Exactly WHICH 2–20 shells are locked at `z_pure = +0.149424` (and why!).
    2. Exactly HOW MANY `bb_hat567` rules have negative reduced cost (and whether `5`, `20`, or `100`
       surgical rules — or a clean geometric rule like `diamond12(B,B)`! — already kill `+0.149424 -> 0`!).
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
P3 = OUT / "paper3_final_closure"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    build_exact_5g_h23_coupling,
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import (
    load_crown12_9BB, load_crown12_BBB,
    corner_9bb_ids_for_word, corner_bbb_ids_for_word,
)

SCALE_FIN = 720_720
CAP_5G = 0.59992


def main():
    t0 = time.time()
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()

    supp = np.load(EXP / "step2u_dual_support.npz")
    supp_idx = supp["supp_idx"].tolist()
    shells_all = json.loads((EXP / "step2u_laser_shells.json").read_text(encoding="utf-8"))
    shells = [shells_all[i] for i in supp_idx]

    _, _, _, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    b8367, _, _, _ = build_airtight_hb_basis_8367()
    K_8367 = len(b8367)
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
    rsst8_plain = defaultdict(list)
    for rl in ev.expand_signed_schemas(rsst8_sc):
        rsst8_plain[rl[0]].append(rl)

    is_nu8 = np.array([hb_basis[k][1] == 8 for k in range(K)], dtype=bool)
    hits_8 = np.zeros(K, dtype=bool); hits_9 = np.zeros(K, dtype=bool)
    has_sp3 = np.zeros(K, dtype=bool); has_hatfan = np.zeros(K, dtype=bool)
    tier = np.zeros(K, dtype=np.int32)
    for k in range(K):
        conds = hb_basis[k][3]
        for ck, v in conds:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8[k] = True
                if v[2] >= 9: hits_9[k] = True
            if ck == ".sp" and v[0] == 3: has_sp3[k] = True
            if ck in (".hat", ".fan"): has_hatfan[k] = True
        if has_hatfan[k]:
            is_bool = all(
                (v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
                for ck, v in conds if ck in (".hat", ".fan")
            )
            tier[k] = 2 if is_bool else 3
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in conds):
            tier[k] = 1
        else:
            tier[k] = 0
    broad_hat8 = hits_8 & has_hatfan & (~has_sp3)
    broad_hat9 = hits_9 & has_hatfan & (~has_sp3)
    is_h23 = np.arange(K) >= K_base

    envs = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules[:K_base], rsst8_plain) for td in (8, 9)}
    fg_list, fg_id, fg_rows = build_exact_5g_h23_coupling(unit_rules, K_base, envs[9][2])
    n_fg = len(fg_list)
    out8_fixed = [k for k in range(K) if hb_basis[k][1] == 8 and abs(float(hb_w0[k])) > 1e-9
                  and not hits_9[k] and not has_hatfan[k]]

    M0 = {}
    for td in (8, 9):
        ek_t, tg_t, _, rows_t = envs[td]
        m0 = np.full(len(tg_t), -1e9)
        for tid, r8_c, rd in rows_t:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_t[iv]])) if kind == "u" else float(hb_w0[iv]))
                           for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0[td] = np.minimum(m0, CAP_5G if td == 9 else 10.0)

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    tid8 = envs[8][2]
    pat_min_slack = {}
    for lk in w8_all:
        c6_cnt = corner_c6_ids_for_word(8, lk, c6_id)
        if not c6_cnt: continue
        inc = sum(float(M0[8][tid8[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))]])
                  for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        out_v = sum(float(hb_w0[k]) for k in out8_fixed for i in range(8) for rl in unit_rules[k] if fit(True, i, rl) is not None)
        q_stat = -2.0 + inc - out_v
        sl = (-q_stat - 0.002) if q_stat < -0.002 else 0.0
        sig = tuple(sorted(c6_cnt.items()))
        if sig not in pat_min_slack or sl < pat_min_slack[sig]:
            pat_min_slack[sig] = sl

    by_w = defaultdict(list)
    for idx, s in enumerate(shells):
        by_w[(int(s["d"]), tuple(int(x) for x in s["link"]))].append(idx)
    sh_rd = [None] * len(shells)
    sh_c8 = [None] * len(shells); sh_c9 = [None] * len(shells); sh_cb = [None] * len(shells)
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
        c8_cnt = corner_c6_ids_for_word(d, lk, c6_id)
        c9_cnt = corner_9bb_ids_for_word(d, lk, k9_id)
        cb_cnt = corner_bbb_ids_for_word(d, lk, kb_id)
        for idx in idxs:
            sh_i = {int(k): int(v) for k, v in shells[idx]["witness_shell"].items()}
            tot = float(6 - d) + sum(val for val, cnds in r8_all if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds))
            rd = {}
            for col, sgn, cnds in b_all:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                    v = rd.get(col, 0.0) + sgn
                    if v == 0.0: rd.pop(col, None)
                    else: rd[col] = v
            sh_rd[idx] = rd; sh_b0[idx] = tot
            sh_c8[idx] = c8_cnt; sh_c9[idx] = c9_cnt; sh_cb[idx] = cb_cnt
            for m in range(M):
                sh_sm[idx, m] = sum(ws for ws, cs in ep_terms[m] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN

    tid9_map = envs[9][2]
    m9_exact = np.array([min(CAP_5G, float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]])) for b0, b1, b2, b3, b4 in fg_list])
    n_c8 = len(c6_id); n_c9 = len(k9_id); n_cb = len(kb_id)

    # Solve tier<=2 + H23 + 8BB + 9BB + BBB WITH crossover so dual marginals are exact basic solution!
    free_mask = (tier <= 2) | is_h23
    off_w = 0; off_al = K; off_z = K + M; cur = off_z + 1
    off_u = {}; off_m = {}
    for td in (8, 9):
        off_u[td] = cur; cur += len(envs[td][0])
        off_m[td] = cur; cur += len(envs[td][1])
    off_m9fg = cur; cur += n_fg
    off_f8 = cur; cur += n_c8
    off_f9 = cur; cur += n_c9
    off_fb = cur; cur += n_cb
    nvars = cur

    c_obj = np.zeros(nvars); c_obj[off_z] = 1.0
    bnds = []
    for k in range(K):
        w0 = float(hb_w0[k])
        if (not free_mask[k]) or (is_nu8[k] and not hits_9[k]):
            bnds.append((w0, w0))
        elif is_nu8[k] and hits_9[k]:
            bnds.append((0.0, max(0.0, w0)))
        else:
            lo = w0 - 2.0
            hi = min(w0, w0 + 2.0) if (broad_hat8[k] or broad_hat9[k]) else (w0 + 2.0)
            bnds.append((lo, hi))
    bnds += [(0.0, 1.0)] * M + [(0.0, None)]
    for td in (8, 9):
        bnds += [(0.0, None)] * len(envs[td][0])
        if td == 9: bnds += [(-2.0, 2.5)] * len(envs[9][1])
        else: bnds += [(0.0, float(M0[8][i])) for i in range(len(envs[8][1]))]
    bnds += [(0.0, float(m9_exact[i])) for i in range(n_fg)]
    bnds += [(-1.0, 1.0)] * (n_c8 + n_c9 + n_cb)

    ri = []; cj = []; vl = []; rb = []; rs = 0
    sh_row_start = rs
    for idx in range(len(shells)):
        for k, v in sh_rd[idx].items():
            ri.append(rs); cj.append(off_w + k); vl.append(v)
        for m in range(M):
            if sh_sm[idx, m] != 0.0:
                ri.append(rs); cj.append(off_al + m); vl.append(float(sh_sm[idx, m]))
        for cid, mult in sh_c8[idx].items():
            ri.append(rs); cj.append(off_f8 + cid); vl.append(float(mult))
        for cid, mult in sh_c9[idx].items():
            ri.append(rs); cj.append(off_f9 + cid); vl.append(float(mult))
        for cid, mult in sh_cb[idx].items():
            ri.append(rs); cj.append(off_fb + cid); vl.append(float(mult))
        ri.append(rs); cj.append(off_z); vl.append(-1.0); rb.append(-float(sh_b0[idx])); rs += 1
    sh_row_end = rs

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
    for ka, kb, kc in alive_8bb:
        for cid, mult in Counter((ka, kb, kc)).items():
            ri.append(rs); cj.append(off_f8 + cid); vl.append(-float(mult))
        rb.append(0.0); rs += 1
    for sig, sl in pat_min_slack.items():
        for cid, mult in sig:
            ri.append(rs); cj.append(off_f8 + cid); vl.append(float(mult))
        rb.append(sl); rs += 1
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items():
            ri.append(rs); cj.append(off_f9 + cid); vl.append(-float(mult))
        rb.append(0.0); rs += 1
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items():
            ri.append(rs); cj.append(off_fb + cid); vl.append(-float(mult))
        rb.append(0.0); rs += 1

    A_ub = csc_matrix((np.array(vl), (np.array(ri), np.array(cj))), shape=(rs, nvars))
    A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=int), np.arange(off_al, off_al + M))), shape=(1, nvars))
    res = linprog(c_obj, A_ub=A_ub, b_ub=np.array(rb), A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                  method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-8})
    print(f"Solved tier<=2+H23+8BB+9BB+BBB: status={res.status} z_pure={float(res.x[off_z]):+.6f} [{time.time()-t0:.2f}s]")

    y_sh = -res.ineqlin.marginals[sh_row_start:sh_row_end]
    nz = np.flatnonzero(y_sh > 1e-6)
    nz_sorted = nz[np.argsort(-y_sh[nz])]
    print(f"\n=== EXACT DUAL SUPPORT OF +0.149424 BARRIER: {len(nz)} SHELLS (sum y_sh = {y_sh.sum():.6f}) ===")
    for idx in nz_sorted[:25]:
        s = shells[idx]
        sh_i = {int(k): int(v) for k, v in s["witness_shell"].items()}
        print(f"  y={y_sh[idx]:.5f}  d={s['d']}  link={s['link']}  b0={sh_b0[idx]:+.3f}  "
              f"c8={len(sh_c8[idx])} c9={len(sh_c9[idx])} cb={len(sh_cb[idx])}  shell={sorted(sh_i.items())}")

    # Compute exact Farkas reduced cost for EVERY frozen tier-3 schema k: rc[k] = sum_i y_sh[i] * A[i, k]!
    rc = np.zeros(K, dtype=np.float64)
    for idx in nz:
        yv = float(y_sh[idx])
        for k, v in sh_rd[idx].items():
            rc[k] += yv * v
    frozen_rc = [(abs(rc[k]), rc[k], k) for k in range(K) if (not free_mask[k]) and abs(rc[k]) > 1e-6]
    frozen_rc.sort(reverse=True)
    print(f"\n=== TOP 20 FROZEN TIER-3 SCHEMAS BREAKING THE +0.149424 DUAL BARRIER (total active: {len(frozen_rc)}) ===")
    for _, rv, k in frozen_rc[:20]:
        blk = "bb_hat567" if k >= K_8367 else "base0_t3"
        print(f"  k={k:5d} ({blk:9s}) rc={rv:+.5f}  schema={hb_basis[k]}")

    # BONUS: How many of the top `bb_hat567` rules are ACTUALLY needed to drop +0.1494 -> 0.0000?!
    # Run ONE sparse L1 solve over `free_mask | bb_hat567` minimizing sum_{k in bb_hat567} |w[k]| subject to z == 0!
    print("\n=== MINIMAL SPARSE bb_hat567 SUBSET TEST (how few tier-3 rules kill +0.1494 -> 0?!) ===")
    # Add t_k >= |w_k| for k in [K_8367, K_base)
    n_bb = K_base - K_8367
    # Actually just unlock ALL bb_hat567 with L1 penalty 0.01 + 1000 * z!
    off_t = nvars
    nvars2 = nvars + n_bb
    c2 = np.zeros(nvars2); c2[off_z] = 1000.0; c2[off_t:] = 1.0
    bnds2 = list(bnds)
    for k in range(K_8367, K_base):
        bnds2[k] = (-2.0, 2.0)
    bnds2 += [(0.0, None)] * n_bb
    # Add w_k - t_k <= 0 and -w_k - t_k <= 0
    ri2 = list(ri); cj2 = list(cj); vl2 = list(vl); rb2 = list(rb); rs2 = rs
    for i, k in enumerate(range(K_8367, K_base)):
        ri2.extend([rs2, rs2]); cj2.extend([k, off_t + i]); vl2.extend([1.0, -1.0]); rb2.append(0.0); rs2 += 1
        ri2.extend([rs2, rs2]); cj2.extend([k, off_t + i]); vl2.extend([-1.0, -1.0]); rb2.append(0.0); rs2 += 1
    A2 = csc_matrix((np.array(vl2), (np.array(ri2), np.array(cj2))), shape=(rs2, nvars2))
    Aeq2 = csc_matrix((np.ones(M), (np.zeros(M, dtype=int), np.arange(off_al, off_al + M))), shape=(1, nvars2))
    r2 = linprog(c2, A_ub=A2, b_ub=np.array(rb2), A_eq=Aeq2, b_eq=np.array([1.0]), bounds=bnds2,
                 method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-8})
    w_bb = r2.x[K_8367:K_base]
    nz_bb = np.flatnonzero(np.abs(w_bb) > 1e-5)
    print(f"  L1-minimal bb_hat567: z={float(r2.x[off_z]):+.6f}, nnz_bb={len(nz_bb)}/{n_bb}, L1_bb={np.abs(w_bb).sum():.4f}")
    for i in nz_bb[np.argsort(-np.abs(w_bb[nz_bb]))[:20]]:
        k = K_8367 + int(i)
        print(f"    w[{k:5d}]={w_bb[i]:+.5f}  schema={hb_basis[k]}")


if __name__ == "__main__":
    main()
