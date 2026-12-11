#!/usr/bin/env python3
"""
Diagnostic 05 (30 seconds):
  THE MOMENT OF TRUTH!
  Test ZERO-LEGACY-TIER-3 pure 1-ring (`tier <= 1`), `tier <= 1 + H23`, and `tier <= 2`
  with `crown12(8,B,B) + crown12(9+,B,B) + crown12(B,B,B)` on:
    1. `T3` (`2,383` shells) under `M0[9]+0.03`, `tight9`, and `CAP_5G`!
    2. FULL `step2v_v4_state.pkl` (`61,480` shells covering `d = 5, 6, 7, 8, 9, 10`!) under:
       - `tight9`
       - `CAP_5G` (exact `d>=15` bound `0.59992`, while all `17,163` `d=9` + `130` `d=10` shells enforce `d=9,10`!)
  If `tier <= 1` (100% PURE 1-RING!) hits `z_pure = 0.000000` on ALL `61,480` shells, we have
  cracked the Paper 3 global closure wide open! If `z_pure > 0`, print the exact dual support
  shells immediately so we know the exact residual geometry in 1 glance!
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

    _, _, _, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
    K = len(hb_basis)
    unit_rules = lp.expand_basis_unit_rules(hb_basis)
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

    tid9_map = envs[9][2]
    fg_caps_exact = np.array([min(CAP_5G, float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]])) for b0, b1, b2, b3, b4 in fg_list])
    fg_caps_p03 = np.minimum(CAP_5G, fg_caps_exact + 0.03)
    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    fg_caps_tight = np.array([
        min(CAP_5G, max(float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]]),
                        _tight9.get((min(b1, b3), b2, max(b1, b3)), float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]]) + 0.02)))
        for b0, b1, b2, b3, b4 in fg_list
    ])
    fg_caps_5g = np.full(n_fg, CAP_5G, dtype=np.float64)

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

    # Load ALL 61,480 cached shells from step2v_v4_state.pkl!
    t1 = time.time()
    with open(EXP / "step2v_v4_state.pkl", "rb") as f:
        st = pickle.load(f)
    sh_rows_v4 = st["shell_rows"]
    sh_c8_v4 = st["shell_c6s"]
    sh_sm_v4 = np.array(st["shell_seams"], dtype=np.float64)
    sh_meta_v4 = st["shell_meta"]
    raw_v4 = st["raw_shell_store"]
    n_v4 = len(sh_rows_v4)

    # Precompute c9 and cb per unique (d, link) in < 0.3s!
    c9_cache = {}; cb_cache = {}
    sh_c9_v4 = []; sh_cb_v4 = []
    for raw in raw_v4:
        key = (int(raw["d"]), tuple(int(x) for x in raw["link"]))
        if key not in c9_cache:
            d, lk_t = key
            lk = list(lk_t)
            c9_cache[key] = corner_9bb_ids_for_word(d, lk, k9_id)
            cb_cache[key] = corner_bbb_ids_for_word(d, lk, kb_id)
        sh_c9_v4.append(c9_cache[key])
        sh_cb_v4.append(cb_cache[key])
    print(f"Loaded {n_v4} v4 shells + computed 9BB/BBB corners in {time.time()-t1:.2f}s.")

    n_c8 = len(c6_id); n_c9 = len(k9_id); n_cb = len(kb_id)

    def solve_v4(label, free_mask, fg_caps, use_extra=True, use_d8_env=True, print_dual=True):
        ts = time.time()
        # Keep only free columns (+ fixed out8_fixed) in shell rows, and deduplicate exact (rd_free, sm_round, c8, c9, cb) keeping MAX (b0 - tgt)!
        keep_col = free_mask.copy()
        for k in out8_fixed:
            keep_col[k] = True

        best_row = {}  # sig -> (rhs_val = b0 - tgt, idx)
        for idx in range(n_v4):
            rd, b0 = sh_rows_v4[idx]
            tgt = float(sh_meta_v4[idx][1])
            rd_f = tuple(sorted((k, v) for k, v in rd.items() if keep_col[k]))
            sm_r = tuple(np.round(sh_sm_v4[idx], 7).tolist()) if sh_sm_v4[idx].any() else ()
            c8_t = tuple(sorted(sh_c8_v4[idx].items()))
            c9_t = tuple(sorted(sh_c9_v4[idx].items())) if use_extra else ()
            cb_t = tuple(sorted(sh_cb_v4[idx].items())) if use_extra else ()
            sig = (rd_f, sm_r, c8_t, c9_t, cb_t)
            lhs_const = float(b0) - tgt  # need lhs_const + ... <= z
            old = best_row.get(sig)
            if old is None or lhs_const > old[0]:
                best_row[sig] = (lhs_const, idx)

        uniq_idxs = [idx for _, idx in best_row.values()]
        n_sh = len(uniq_idxs)

        # Compact variable indexing: only allocate variables for keep_col!
        active_ks = np.flatnonzero(keep_col).tolist()
        k2loc = {k: i for i, k in enumerate(active_ks)}
        K_loc = len(active_ks)

        off_w = 0; off_al = K_loc; off_z = K_loc + M; cur = off_z + 1
        off_u = {}; off_m = {}
        # Filter envs[td] rows to active_ks only!
        env_u_map = {}
        for td in (8, 9):
            ek_t = envs[td][0]
            act_u = [i for i, k in enumerate(ek_t) if keep_col[k]]
            env_u_map[td] = {i: j for j, i in enumerate(act_u)}
            off_u[td] = cur; cur += len(act_u)
            off_m[td] = cur; cur += len(envs[td][1])
        off_m9fg = cur; cur += n_fg
        off_f8 = cur; cur += n_c8
        off_f9 = cur; cur += n_c9 if use_extra else 0
        off_fb = cur; cur += n_cb if use_extra else 0
        nvars = cur

        c_obj = np.zeros(nvars); c_obj[off_z] = 1.0
        bnds = []
        for k in active_ks:
            w0 = float(hb_w0[k])
            if not free_mask[k]:
                bnds.append((w0, w0))  # out8_fixed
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
            bnds += [(0.0, None)] * len(env_u_map[td])
            if td == 9: bnds += [(-2.0, 2.5)] * len(envs[9][1])
            elif use_d8_env: bnds += [(0.0, float(M0[8][i])) for i in range(len(envs[8][1]))]
            else: bnds += [(-2.0, 2.5)] * len(envs[8][1])
        bnds += [(0.0, float(fg_caps[i])) for i in range(n_fg)]
        bnds += [(-1.0, 1.0)] * n_c8
        if use_extra:
            bnds += [(-1.0, 1.0)] * (n_c9 + n_cb)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for idx in uniq_idxs:
            rd, b0 = sh_rows_v4[idx]
            tgt = float(sh_meta_v4[idx][1])
            for k, v in rd.items():
                lk_i = k2loc.get(k)
                if lk_i is not None:
                    ri.append(rs); cj.append(off_w + lk_i); vl.append(v)
            sm = sh_sm_v4[idx]
            if sm.any():
                for m in range(M):
                    if sm[m] != 0.0:
                        ri.append(rs); cj.append(off_al + m); vl.append(float(sm[m]))
            for cid, mult in sh_c8_v4[idx].items():
                ri.append(rs); cj.append(off_f8 + cid); vl.append(float(mult))
            if use_extra:
                for cid, mult in sh_c9_v4[idx].items():
                    ri.append(rs); cj.append(off_f9 + cid); vl.append(float(mult))
                for cid, mult in sh_cb_v4[idx].items():
                    ri.append(rs); cj.append(off_fb + cid); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0); rb.append(tgt - float(b0)); rs += 1

        # Envelopes (deduplicated after filtering to keep_col!)
        for td in (8, 9):
            ek_t, _, _, rows_t = envs[td]
            umap = env_u_map[td]
            for i_orig, j_loc in umap.items():
                k = ek_t[i_orig]
                ri.extend([rs, rs]); cj.extend([off_w + k2loc[k], off_u[td] + j_loc]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            env_seen = {}
            for tid, r8_c, rd in rows_t:
                terms = []
                for (kind, iv), val in rd.items():
                    if kind == "w":
                        lk_i = k2loc.get(iv)
                        if lk_i is not None: terms.append((off_w + lk_i, val))
                    else:
                        ju = umap.get(iv)
                        if ju is not None: terms.append((off_u[td] + ju, val))
                sig = (tid, tuple(sorted(terms)))
                old = env_seen.get(sig)
                if old is None or r8_c > old:
                    env_seen[sig] = r8_c
            for (tid, terms), r8_c in env_seen.items():
                for col, val in terms:
                    ri.append(rs); cj.append(col); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_m[td] + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1

        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m[9] + tid); vl.append(1.0)
            for k, mult in h23_terms:
                lk_i = k2loc.get(k)
                if lk_i is not None:
                    ri.append(rs); cj.append(off_w + lk_i); vl.append(mult)
            ri.extend([rs, rs]); cj.extend([off_m9fg + fid, off_z]); vl.extend([-1.0, -1.0]); rb.append(0.0); rs += 1

        for ka, kb, kc in alive_8bb:
            for cid, mult in Counter((ka, kb, kc)).items():
                ri.append(rs); cj.append(off_f8 + cid); vl.append(-float(mult))
            rb.append(0.0); rs += 1
        if use_d8_env:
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
                      method="highs-ipm", options={"run_crossover": print_dual, "ipm_optimality_tolerance": 1e-8})
        zv = float(res.x[off_z]) if res.x is not None else float("nan")
        print(f"[{label:48s}] uniq={n_sh:5d}/{n_v4} K={K_loc:4d} status={res.status} z_pure={zv:+.6f} [{time.time()-ts:.2f}s]", flush=True)
        if print_dual and zv > 1e-5:
            y_sh = -res.ineqlin.marginals[:n_sh]
            nz = np.flatnonzero(y_sh > 1e-5)
            nz = nz[np.argsort(-y_sh[nz])]
            by_d = Counter()
            for ii in nz:
                by_d[int(raw_v4[uniq_idxs[int(ii)]]["d"])] += float(y_sh[ii])
            print(f"   Dual support: {len(nz)} shells, sum_y_sh={y_sh.sum():.5f}, by_d={ {d: round(v, 4) for d, v in sorted(by_d.items())} }")
            for ii in nz[:10]:
                orig = uniq_idxs[int(ii)]
                r = raw_v4[orig]
                print(f"     y={y_sh[ii]:.5f} d={r['d']} link={r['link']} b0={sh_rows_v4[orig][1]:+.3f}")
        return zv

    print("\n=== FULL 61,480-SHELL TESTS (ZERO LEGACY TIER-3!) ===", flush=True)
    solve_v4("1. PURE 1-RING (tier<=1) + 8+9+B + M0[9]+0.03", tier <= 1, fg_caps_p03)
    solve_v4("2. PURE 1-RING (tier<=1) + 8+9+B + tight9", tier <= 1, fg_caps_tight)
    solve_v4("3. PURE 1-RING (tier<=1) + 8+9+B + CAP_5G", tier <= 1, fg_caps_5g)
    solve_v4("4. PURE 1-RING (tier<=1) + 8+9+B + CAP_5G + freeM8", tier <= 1, fg_caps_5g, use_d8_env=False)
    solve_v4("5. tier<=2 (ZERO t3) + 8+9+B + tight9", tier <= 2, fg_caps_tight)
    solve_v4("6. tier<=2 (ZERO t3) + 8+9+B + CAP_5G", tier <= 2, fg_caps_5g)
    solve_v4("7. tier<=2 + H23 (ZERO other t3) + CAP_5G", (tier <= 2) | is_h23, fg_caps_5g)
    print(f"\nDone in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
