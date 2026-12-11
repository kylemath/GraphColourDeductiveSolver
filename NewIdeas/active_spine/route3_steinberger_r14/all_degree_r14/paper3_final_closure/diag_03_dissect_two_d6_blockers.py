#!/usr/bin/env python3
"""
Diagnostic 03 (15 seconds):
  Complete primal + dual anatomy of the `+0.149424` barrier in `diag_02`:
    1. Print ALL dual rows with y > 1e-5 across ALL blocks:
       - shells (`y_sh`)
       - d=8 envelope (`y_u8`, `y_env8`) + `M_8 <= M0[8]` upper-bound duals!
       - d=9 envelope (`y_u9`, `y_env9`) + `fg_rows` (`y_fg`) + `m9fg <= m9_exact` upper-bound duals!
       - crown8 / pat8 / crown9 / crownB rows!
    2. For the top dual shells, dissect EVERY firing rule in:
       - `rsst8_plain` (distinguishing (B,B) edges vs (B,I) edges and 1-ring vs 2-ring!)
       - `hb_w0` (distinguishing frozen tier-3 rules vs free rules!)
       - `seam` across ALL `ep_data_all` vs filtered `ep_data`!
    3. Quick 4-way counterfactual ablation on `T3` (`tier <= 2 + H23 + 8BB + 9BB + BBB`, ZERO arbitrary tier-3):
       (A) Baseline (exact diag_02: `z = +0.149424`)
       (B) + ALL `ep_data_all` (all Dantzig-Wolfe EPs)
       (C) + Unlock `(B,B)` counter-copies of `rsst8` 2-ring rules ONLY (tiny surgical set!)
       (D) + Unfreeze `M_8 <= M0[8]` (allow `M_8` to rise where `d=8` words have slack; bounded by exact `d=8` word constraints!)
       (E) + Unlock `is_nu8` outgoing rules (with exact `d=8` word constraints!)
       (F) + ALL combined!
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
    ep_sub = [ep for ep in ep_data_all if ep["name"] in keep_names]
    print(f"EPs: filtered={len(ep_sub)}, ALL={len(ep_data_all)}")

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
    rsst8_named = defaultdict(list)
    for sc_idx, sc in enumerate(rsst8_sc):
        for rl in ev.expand_signed_schemas([sc]):
            rsst8_plain[rl[0]].append(rl)
            rsst8_named[rl[0]].append((sc_idx, sc, rl))
    print(f"rsst8 schemas count: {len(rsst8_sc)}")
    for idx_s, sc in enumerate(rsst8_sc):
        print(f"  rsst8[{idx_s:2d}]: {sc}")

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

    # Precompute shell data against ALL ep_data_all
    M_all = len(ep_data_all)
    ep_sub_idx = [i for i, ep in enumerate(ep_data_all) if ep["name"] in keep_names]
    by_w = defaultdict(list)
    for idx, s in enumerate(shells):
        by_w[(int(s["d"]), tuple(int(x) for x in s["link"]))].append(idx)
    sh_rd = [None] * len(shells)
    sh_c8 = [None] * len(shells); sh_c9 = [None] * len(shells); sh_cb = [None] * len(shells)
    sh_b0 = np.zeros(len(shells)); sh_sm_all = np.zeros((len(shells), M_all))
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
            exact_seam_terms_for_word(d, lk, ep_data_all[m]["be_lp"], ep_data_all[m]["bf_lp"], ep_data_all[m]["tau_lp"])
            if (d <= 7 and max(lk) >= 8) else () for m in range(M_all)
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
            for m in range(M_all):
                sh_sm_all[idx, m] = sum(ws for ws, cs in ep_terms[m] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN

    # First run baseline LP and print FULL dual breakdown (shells + env8 + env9 + fg + bounds)!
    tid9_map = envs[9][2]
    m9_exact = np.array([min(CAP_5G, float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]])) for b0, b1, b2, b3, b4 in fg_list])
    n_c8 = len(c6_id); n_c9 = len(k9_id); n_cb = len(kb_id)

    def run_variant(label, free_mask, ep_idxs, free_m8=False, free_nu8=False, return_dual=False):
        t1 = time.time()
        M = len(ep_idxs)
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
            if not free_mask[k]:
                bnds.append((w0, w0))
            elif is_nu8[k] and not hits_9[k]:
                bnds.append((-2.0, 2.0) if free_nu8 else (w0, w0))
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
            elif free_m8: bnds += [(-1.0, 2.5)] * len(envs[8][1])
            else: bnds += [(0.0, float(M0[8][i])) for i in range(len(envs[8][1]))]
        bnds += [(0.0, float(m9_exact[i])) for i in range(n_fg)]
        bnds += [(-1.0, 1.0)] * (n_c8 + n_c9 + n_cb)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        blocks = {}
        blocks["sh"] = (rs, rs + len(shells))
        for idx in range(len(shells)):
            for k, v in sh_rd[idx].items():
                ri.append(rs); cj.append(off_w + k); vl.append(v)
            for j_m, m in enumerate(ep_idxs):
                if sh_sm_all[idx, m] != 0.0:
                    ri.append(rs); cj.append(off_al + j_m); vl.append(float(sh_sm_all[idx, m]))
            for cid, mult in sh_c8[idx].items():
                ri.append(rs); cj.append(off_f8 + cid); vl.append(float(mult))
            for cid, mult in sh_c9[idx].items():
                ri.append(rs); cj.append(off_f9 + cid); vl.append(float(mult))
            for cid, mult in sh_cb[idx].items():
                ri.append(rs); cj.append(off_fb + cid); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0); rb.append(-float(sh_b0[idx])); rs += 1

        for td in (8, 9):
            ek_t, _, _, rows_t = envs[td]
            blocks[f"u{td}"] = (rs, rs + len(ek_t))
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_u[td] + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            blocks[f"env{td}"] = (rs, rs + len(rows_t))
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_u[td] + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_m[td] + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1

        blocks["fg"] = (rs, rs + len(fg_rows))
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m[9] + tid); vl.append(1.0)
            for k, mult in h23_terms:
                ri.append(rs); cj.append(off_w + k); vl.append(mult)
            ri.extend([rs, rs]); cj.extend([off_m9fg + fid, off_z]); vl.extend([-1.0, -1.0]); rb.append(0.0); rs += 1

        blocks["c8"] = (rs, rs + len(alive_8bb))
        for ka, kb, kc in alive_8bb:
            for cid, mult in Counter((ka, kb, kc)).items():
                ri.append(rs); cj.append(off_f8 + cid); vl.append(-float(mult))
            rb.append(0.0); rs += 1

        if free_m8 or free_nu8:
            # Replace static pat_min_slack with EXACT d=8 word constraints:
            # -2 + sum_{i: lk[i]<=8} M_8[tid8(i)] - sum_{out8} w[k] + sum_{c8} f8[c] <= -0.002 + z
            # Deduplicate exact d=8 word constraint signatures!
            w8_sigs = set()
            blocks["w8_exact"] = (rs, -1)
            for lk in w8_all:
                m8_cnt = Counter()
                for i in range(8):
                    if lk[i] <= 8:
                        t_id = tid8[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))]
                        m8_cnt[t_id] += 1
                fit = gfp._make_sym_fitter(8, lk)
                out_cnt = Counter()
                for i in range(8):
                    for col, rls in unit_by_nu_tgt.get((8, min(9, lk[i])), ()):
                        if hits_9[col] or has_hatfan[col]: continue
                        if not free_nu8 and col not in out8_fixed: continue
                        for rl in rls:
                            if fit(True, i, rl) is not None:
                                out_cnt[col] += 1
                c8_cnt = corner_c6_ids_for_word(8, lk, c6_id)
                sig = (tuple(sorted(m8_cnt.items())), tuple(sorted(out_cnt.items())), tuple(sorted(c8_cnt.items())))
                if sig in w8_sigs: continue
                w8_sigs.add(sig)
                for tid, mult in m8_cnt.items():
                    ri.append(rs); cj.append(off_m[8] + tid); vl.append(float(mult))
                for col, mult in out_cnt.items():
                    ri.append(rs); cj.append(off_w + col); vl.append(-float(mult))
                for cid, mult in c8_cnt.items():
                    ri.append(rs); cj.append(off_f8 + cid); vl.append(float(mult))
                ri.append(rs); cj.append(off_z); vl.append(-1.0)
                rb.append(2.0 - 0.002); rs += 1
            blocks["w8_exact"] = (blocks["w8_exact"][0], rs)
        else:
            blocks["pat8"] = (rs, rs + len(pat_min_slack))
            for sig, sl in pat_min_slack.items():
                for cid, mult in sig:
                    ri.append(rs); cj.append(off_f8 + cid); vl.append(float(mult))
                rb.append(sl); rs += 1

        blocks["c9"] = (rs, rs + len(alive_9bb))
        for kb, kc in alive_9bb:
            for cid, mult in Counter((kb, kc)).items():
                ri.append(rs); cj.append(off_f9 + cid); vl.append(-float(mult))
            rb.append(0.0); rs += 1

        blocks["cb"] = (rs, rs + len(alive_bbb))
        for tup in alive_bbb:
            for cid, mult in Counter(tup).items():
                ri.append(rs); cj.append(off_fb + cid); vl.append(-float(mult))
            rb.append(0.0); rs += 1

        A_ub = csc_matrix((np.array(vl), (np.array(ri), np.array(cj))), shape=(rs, nvars))
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=int), np.arange(off_al, off_al + M))), shape=(1, nvars))
        res = linprog(c_obj, A_ub=A_ub, b_ub=np.array(rb), A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                      method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-8})
        z_val = float(res.x[off_z]) if res.x is not None else float("nan")
        print(f"[{label:42s}] status={res.status} z_pure={z_val:+.6f}  (rows={rs}, vars={nvars}) [{time.time()-t1:.2f}s]")
        if return_dual:
            return res, blocks, (off_w, off_al, off_z, off_u, off_m, off_m9fg, off_f8, off_f9, off_fb)
        return z_val

    free_t2 = (tier <= 2) | is_h23
    res0, blocks0, offs0 = run_variant("A. Baseline (tier<=2+H23+8BB+9BB+BBB)", free_t2, ep_sub_idx, return_dual=True)
    off_w, off_al, off_z, off_u, off_m, off_m9fg, off_f8, off_f9, off_fb = offs0

    print("\n=== FULL DUAL BREAKDOWN OF BASELINE (+0.149424) ===")
    y_all = -res0.ineqlin.marginals
    for bname, (r0, r1) in blocks0.items():
        yb = y_all[r0:r1]
        nz = np.flatnonzero(yb > 1e-6)
        print(f"  block {bname:8s}: sum_y={yb.sum():.6f}, nnz={len(nz)}")
    # Print active env8 / env9 / fg rows!
    for td in (8, 9):
        ek_t, tg_t, _, rows_t = envs[td]
        r0, r1 = blocks0[f"env{td}"]
        yb = y_all[r0:r1]
        for idx in np.flatnonzero(yb > 1e-5):
            tid, r8_c, rd = rows_t[int(idx)]
            rd_str = [(kind, iv if kind == "w" else ek_t[iv], hb_basis[iv if kind == "w" else ek_t[iv]], val)
                      for (kind, iv), val in rd.items()]
            print(f"  env{td} y={yb[idx]:.5f} tg={tg_t[tid]} r8_c={r8_c:+.3f} M0={M0[td][tid]:+.4f} m_val={res0.x[off_m[td]+tid]:+.4f}")
            for kind, k_idx, sc, val in rd_str:
                print(f"      {kind} k={k_idx:5d} val={val:+.1f} w={res0.x[k_idx]:+.4f} w0={hb_w0[k_idx]:+.4f} tier={tier[k_idx]} sc={sc}")
    r0, r1 = blocks0["fg"]
    yb = y_all[r0:r1]
    for idx in np.flatnonzero(yb > 1e-5):
        tid, h23_t = fg_rows[int(idx)]
        print(f"  fg   y={yb[idx]:.5f} fg={fg_list[int(idx)]} m9_exact={m9_exact[int(idx)]:+.4f} m_val={res0.x[off_m9fg+int(idx)]:+.4f}")
    # Also check upper-bound duals on M_8 and m9fg!
    ub_m8 = -res0.upper.marginals[off_m[8]:off_m[8] + len(envs[8][1])]
    for i in np.flatnonzero(ub_m8 > 1e-5):
        print(f"  UB(M_8) y={ub_m8[i]:.5f} tg={envs[8][1][i]} M0[8]={M0[8][i]:+.4f}")
    ub_fg = -res0.upper.marginals[off_m9fg:off_m9fg + n_fg]
    for i in np.flatnonzero(ub_fg > 1e-5):
        print(f"  UB(m9fg) y={ub_fg[i]:.5f} fg={fg_list[i]} m9_exact={m9_exact[i]:+.4f}")

    # Dissect the two top dual shells in complete detail!
    r0, r1 = blocks0["sh"]
    y_sh = y_all[r0:r1]
    top_sh = np.argsort(-y_sh)[:4]
    print("\n=== ANATOMY OF TOP DUAL SHELLS ===")
    for idx in top_sh:
        if y_sh[idx] < 1e-5: continue
        s = shells[int(idx)]
        d = int(s["d"]); lk = [int(x) for x in s["link"]]
        sh_i = {int(k): int(v) for k, v in s["witness_shell"].items()}
        fit = gfp._make_sym_fitter(d, lk)
        print(f"\n--- Shell idx={idx} y={y_sh[idx]:.5f} d={d} link={lk} b0={sh_b0[idx]:+.4f} ---")
        # 1. Exact rsst8 rules firing:
        print("  [rsst8_plain rules firing]")
        if d <= 7:
            for i in range(d):
                for sc_idx, sc, rl in rsst8_named.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        print(f"    OUT i={i} (u={d}->nbr={lk[i]}, flk=({lk[(i-1)%d]},{lk[(i+1)%d]})) val={-f[0]/10.0:+.2f} sc[{sc_idx}]={sc} conds={f[1]}")
        for i in range(d):
            if lk[i] <= 7:
                for sc_idx, sc, rl in rsst8_named.get(lk[i], ()):
                    f = fit(False, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        print(f"    IN  i={i} (nbr={lk[i]}->u={d}, flk=({lk[(i-1)%d]},{lk[(i+1)%d]})) val={+f[0]/10.0:+.2f} sc[{sc_idx}]={sc} conds={f[1]}")
        # 2. Exact hb_basis rules firing (nonzero in res0.x or hb_w0):
        print("  [hb_basis rules firing with |w|>1e-4 or |w0|>1e-4]")
        tot_w = 0.0; tot_w0 = 0.0
        for k, v in sorted(sh_rd[int(idx)].items()):
            wk = float(res0.x[k]); w0k = float(hb_w0[k])
            tot_w += v * wk; tot_w0 += v * w0k
            if abs(wk) > 1e-4 or abs(w0k) > 1e-4:
                print(f"    k={k:5d} sgn={v:+.0f} w={wk:+.4f} w0={w0k:+.4f} t={tier[k]} free={bool(free_t2[k])} sc={hb_basis[k]}")
        # 3. Seam & crowns:
        al0 = res0.x[off_al:off_al + len(ep_sub_idx)]
        sm_val = sum(float(al0[j]) * sh_sm_all[int(idx), m] for j, m in enumerate(ep_sub_idx))
        c8_val = sum(mult * float(res0.x[off_f8 + cid]) for cid, mult in sh_c8[int(idx)].items())
        c9_val = sum(mult * float(res0.x[off_f9 + cid]) for cid, mult in sh_c9[int(idx)].items())
        cb_val = sum(mult * float(res0.x[off_fb + cid]) for cid, mult in sh_cb[int(idx)].items())
        print(f"  TOTALS: b0={sh_b0[idx]:+.4f}, w_sum={tot_w:+.4f} (w0_sum={tot_w0:+.4f}), seam={sm_val:+.4f} "
              f"(min_all_ep={sh_sm_all[int(idx)].min():+.4f}, max_all_ep={sh_sm_all[int(idx)].max():+.4f}), "
              f"c8={c8_val:+.4f}, c9={c9_val:+.4f}, cb={cb_val:+.4f} => Q={sh_b0[idx]+tot_w+sm_val+c8_val+c9_val+cb_val:+.4f}")

    # Run counterfactual ablations!
    print("\n=== COUNTERFACTUAL ABLATIONS (ZERO ARBITRARY TIER-3) ===")
    run_variant("B. + ALL ep_data_all", free_t2, list(range(M_all)))
    run_variant("C. + Unfreeze M_8 (exact d=8 words)", free_t2, ep_sub_idx, free_m8=True)
    run_variant("D. + Unfreeze M_8 & is_nu8 (exact d=8)", free_t2, ep_sub_idx, free_m8=True, free_nu8=True)
    run_variant("E. + ALL EPs + Unfreeze M_8 & is_nu8", free_t2, list(range(M_all)), free_m8=True, free_nu8=True)

    # Also test: what if we unlock ONLY base0_t3 (the 361 tier-3 rules already in b8367) + unfreeze M_8 & is_nu8?
    free_b0t3 = free_t2 | (np.arange(K) < K_8367)
    run_variant("F. + base0_t3 + ALL EPs + exact d=8", free_b0t3, list(range(M_all)), free_m8=True, free_nu8=True)

    print(f"\nDone in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
