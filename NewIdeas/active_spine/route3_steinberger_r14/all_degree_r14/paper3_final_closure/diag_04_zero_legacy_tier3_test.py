#!/usr/bin/env python3
"""
Diagnostic 04 (20 seconds):
  THE SMOKING-GUN FIX TEST!
  In `diag_03` we discovered that previous tier ablations FROZE legacy RSST tier-3 rules
  (k=8, 12, 16, ...) at `w[k] = hb_w0[k] = +0.10` instead of ZEROING them (`w[k] = 0`)!
  Those 3 frozen rules ate `2*(0.1+0.1+0.1) = +0.6000` == 100% of `M0[8][(6,6,6)]`, starving
  clean 1-ring `6 -> 8` flow down to `+0.055` and causing the entire `+0.149424` barrier!

  Here we ZERO (`w[k] = 0.0`) all disabled rules (and print all legacy `hb_w0 != 0` rules by tier!),
  and test on:
    Part 1: `T3` (`2,383` shells) — pure `tier <= 0`, `tier <= 1` (100% 1-RING!), `tier <= 1 + H23`,
            `tier <= 2`, `tier <= 2 + H23`, with `8BB` alone vs `8BB + 9BB + BBB`!
    Part 2: FULL `step2v_v4_state.pkl` (`61,480` shells!) — test the cleanest zero-tier-3 models
            directly on ALL 61,480 active-set shells (and if `z_pure > 0`, print the top dual blocker)!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import pickle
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


def build_shell_data(shells, unit_by_nu_tgt, rsst8_plain, ep_data, c6_id, k9_id, kb_id):
    M = len(ep_data)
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
    return sh_rd, sh_b0, sh_sm, sh_c8, sh_c9, sh_cb


def main():
    t0 = time.time()
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()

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

    # Print legacy hb_w0 != 0 rules by tier!
    nz_w0 = np.flatnonzero(np.abs(hb_w0) > 1e-9)
    print(f"Legacy hb_w0 != 0 count: {len(nz_w0)} -> by tier: {Counter(int(tier[k]) for k in nz_w0)}")
    print("  Legacy hb_w0 != 0 with tier == 3:")
    for k in nz_w0:
        if tier[k] == 3:
            print(f"    k={k:4d} nu={hb_basis[k][1]} w0={hb_w0[k]:+.2f} sc={hb_basis[k]}")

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

    tid9_map = envs[9][2]
    m9_exact = np.array([min(CAP_5G, float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]])) for b0, b1, b2, b3, b4 in fg_list])
    n_c8 = len(c6_id); n_c9 = len(k9_id); n_cb = len(kb_id)

    def solve_set(label, sh_data, shells_ref, free_mask, use_8bb=True, use_extra=True, zero_disabled=True, print_top_dual=False):
        t1 = time.time()
        sh_rd, sh_b0, sh_sm, sh_c8, sh_c9, sh_cb = sh_data
        n_sh = len(sh_rd)
        off_w = 0; off_al = K; off_z = K + M; cur = off_z + 1
        off_u = {}; off_m = {}
        for td in (8, 9):
            off_u[td] = cur; cur += len(envs[td][0])
            off_m[td] = cur; cur += len(envs[td][1])
        off_m9fg = cur; cur += n_fg
        off_f8 = cur; cur += n_c8 if use_8bb else 0
        off_f9 = cur; cur += n_c9 if use_extra else 0
        off_fb = cur; cur += n_cb if use_extra else 0
        nvars = cur

        c_obj = np.zeros(nvars); c_obj[off_z] = 1.0
        bnds = []
        for k in range(K):
            w0 = float(hb_w0[k])
            if not free_mask[k]:
                # Keep fixed out8_fixed at w0 ONLY (those are 1-ring nu=8 rules needed for pat_min_slack!).
                # ZERO all other disabled rules when zero_disabled=True!
                if zero_disabled and not (is_nu8[k] and not hits_9[k] and not has_hatfan[k]):
                    bnds.append((0.0, 0.0))
                else:
                    bnds.append((w0, w0))
            elif is_nu8[k] and not hits_9[k]:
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
        if use_8bb: bnds += [(-1.0, 1.0)] * n_c8
        if use_extra: bnds += [(-1.0, 1.0)] * (n_c9 + n_cb)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for idx in range(n_sh):
            for k, v in sh_rd[idx].items():
                ri.append(rs); cj.append(off_w + k); vl.append(v)
            for m in range(M):
                if sh_sm[idx, m] != 0.0:
                    ri.append(rs); cj.append(off_al + m); vl.append(float(sh_sm[idx, m]))
            if use_8bb:
                for cid, mult in sh_c8[idx].items():
                    ri.append(rs); cj.append(off_f8 + cid); vl.append(float(mult))
            if use_extra:
                for cid, mult in sh_c9[idx].items():
                    ri.append(rs); cj.append(off_f9 + cid); vl.append(float(mult))
                for cid, mult in sh_cb[idx].items():
                    ri.append(rs); cj.append(off_fb + cid); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0); rb.append(-float(sh_b0[idx])); rs += 1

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
        if use_8bb:
            for ka, kb, kc in alive_8bb:
                for cid, mult in Counter((ka, kb, kc)).items():
                    ri.append(rs); cj.append(off_f8 + cid); vl.append(-float(mult))
                rb.append(0.0); rs += 1
            for sig, sl in pat_min_slack.items():
                for cid, mult in sig:
                    ri.append(rs); cj.append(off_f8 + cid); vl.append(float(mult))
                rb.append(sl); rs += 1
        if use_extra:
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
                      method="highs-ipm", options={"run_crossover": print_top_dual, "ipm_optimality_tolerance": 1e-8})
        zv = float(res.x[off_z]) if res.x is not None else float("nan")
        n_free = int(free_mask.sum())
        print(f"  [{label:46s}] free={n_free:5d} status={res.status} z_pure={zv:+.6f} [{time.time()-t1:.2f}s]")
        if print_top_dual and zv > 1e-5:
            y_sh = -res.ineqlin.marginals[:n_sh]
            nz = np.flatnonzero(y_sh > 1e-5)
            nz = nz[np.argsort(-y_sh[nz])]
            print(f"     Dual support ({len(nz)} shells, sum_y_sh={y_sh.sum():.5f}):")
            for idx in nz[:8]:
                s = shells_ref[int(idx)]
                print(f"       y={y_sh[idx]:.5f} d={s['d']} link={s['link']} b0={sh_b0[idx]:+.3f}")
        return zv

    # PART 1: T3 (2,383 shells)
    supp = np.load(EXP / "step2u_dual_support.npz")
    shells_all_u = json.loads((EXP / "step2u_laser_shells.json").read_text(encoding="utf-8"))
    shells_t3 = [shells_all_u[i] for i in supp["supp_idx"].tolist()]
    t3_data = build_shell_data(shells_t3, unit_by_nu_tgt, rsst8_plain, ep_data, c6_id, k9_id, kb_id)

    print(f"\n=== PART 1: T3 ({len(shells_t3)} SHELLS) — ZEROING LEGACY TIER-3 RULES ===")
    solve_set("1. tier<=0 (PURE 1-ring 3g) + 8BB+9BB+BBB", t3_data, shells_t3, tier <= 0)
    solve_set("2. tier<=1 (100% PURE 1-RING!) + 8BB only", t3_data, shells_t3, tier <= 1, use_extra=False)
    solve_set("3. tier<=1 (100% PURE 1-RING!) + 8BB+9BB+BBB", t3_data, shells_t3, tier <= 1, print_top_dual=True)
    solve_set("4. tier<=1 + H23 + 8BB+9BB+BBB", t3_data, shells_t3, (tier <= 1) | is_h23, print_top_dual=True)
    solve_set("5. tier<=2 (ZERO tier-3!) + 8BB+9BB+BBB", t3_data, shells_t3, tier <= 2, print_top_dual=True)
    solve_set("6. tier<=2 + H23 (ZERO other t3!) + 8+9+B", t3_data, shells_t3, (tier <= 2) | is_h23, print_top_dual=True)
    solve_set("7. tier<=1 (NO crowns at all!)", t3_data, shells_t3, tier <= 1, use_8bb=False, use_extra=False)

    # PART 2: FULL step2v_v4_state.pkl (61,480 shells!)
    print("\n=== PART 2: FULL step2v_v4_state.pkl (61,480 SHELLS) ===")
    with open(EXP / "step2v_v4_state.pkl", "rb") as f:
        st = pickle.load(f)
    shells_v4 = st["shells"]
    print(f"Loaded {len(shells_v4)} v4 shells, building matrices...")
    t_b = time.time()
    v4_data = build_shell_data(shells_v4, unit_by_nu_tgt, rsst8_plain, ep_data, c6_id, k9_id, kb_id)
    print(f"Built v4 shell data in {time.time()-t_b:.2f}s.")
    solve_set("V4-1. tier<=1 (100% PURE 1-RING!) + 8+9+B", v4_data, shells_v4, tier <= 1, print_top_dual=True)
    solve_set("V4-2. tier<=1 + H23 + 8+9+B", v4_data, shells_v4, (tier <= 1) | is_h23, print_top_dual=True)
    solve_set("V4-3. tier<=2 (ZERO tier-3!) + 8+9+B", v4_data, shells_v4, tier <= 2, print_top_dual=True)
    solve_set("V4-4. tier<=2 + H23 (ZERO other t3!) + 8+9+B", v4_data, shells_v4, (tier <= 2) | is_h23, print_top_dual=True)

    print(f"\nAll done in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
