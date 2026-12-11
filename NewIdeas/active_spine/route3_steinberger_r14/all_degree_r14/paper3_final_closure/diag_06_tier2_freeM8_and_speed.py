#!/usr/bin/env python3
"""
Diagnostic 06 (~60 seconds total):
  In `diag_05`, ZEROING legacy tier-3 rules slashed `tier<=2 + 8BB+9BB+BBB + CAP_5G` on ALL
  61,480 v4 shells down to `z_pure = +0.035239`, where **92%+ of the entire dual support** was
  just TWO `7 -> 8` flanked by `(7,7)` shells hitting the frozen legacy cap `M0[8][(7,7,7)] = +0.10`!

  Here we lift that frozen `M0[8]` cap (`freeM8`, relying on the 8,214 exact `d=8` shells already
  in `v4`!) and also test `free_nu8` (unlocking 1-ring `d=8` outgoing rules) and ALL 86 DW EPs:
    1. `tier<=1` (100% PURE 1-RING!) + 8+9+B + CAP_5G + freeM8 + free_nu8 + ALL 86 EPs
    2. `tier<=2` (ZERO TIER-3!)      + 8+9+B + CAP_5G + freeM8
    3. `tier<=2` (ZERO TIER-3!)      + 8+9+B + CAP_5G + freeM8 + free_nu8
    4. `tier<=2` (ZERO TIER-3!)      + 8+9+B + CAP_5G + freeM8 + free_nu8 + ALL 86 EPs
    5. `tier<=2 + H23`               + 8+9+B + CAP_5G + freeM8 + free_nu8 + ALL 86 EPs
  Uses fast `highs-ipm` (no crossover unless `z > 1e-4`), and saves any `z < 1e-4` solution!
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
from test_crown12_8BB_on_T3 import load_crown12_8BB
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
    ep_sub = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M_sub = len(ep_sub); M_all = len(ep_data_all)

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

    with open(EXP / "step2v_v4_state.pkl", "rb") as f:
        st = pickle.load(f)
    sh_rows_v4 = st["shell_rows"]
    sh_c8_v4 = st["shell_c6s"]
    sh_sm_sub = np.array(st["shell_seams"], dtype=np.float64)
    sh_meta_v4 = st["shell_meta"]
    raw_v4 = st["raw_shell_store"]
    n_v4 = len(sh_rows_v4)

    # Precompute c9, cb, AND seams for ALL 86 EPs (grouped by unique (d, link))!
    t1 = time.time()
    c9_cache = {}; cb_cache = {}
    sh_c9_v4 = []; sh_cb_v4 = []
    by_w = defaultdict(list)
    for idx, raw in enumerate(raw_v4):
        key = (int(raw["d"]), tuple(int(x) for x in raw["link"]))
        by_w[key].append(idx)
        if key not in c9_cache:
            d, lk_t = key
            lk = list(lk_t)
            c9_cache[key] = corner_9bb_ids_for_word(d, lk, k9_id)
            cb_cache[key] = corner_bbb_ids_for_word(d, lk, kb_id)
        sh_c9_v4.append(c9_cache[key])
        sh_cb_v4.append(cb_cache[key])

    sh_sm_all = np.zeros((n_v4, M_all), dtype=np.float64)
    for (d, lk_t), idxs in by_w.items():
        if d > 7 or max(lk_t) < 8:
            continue
        lk = list(lk_t)
        ep_terms = [exact_seam_terms_for_word(d, lk, ep_data_all[m]["be_lp"], ep_data_all[m]["bf_lp"], ep_data_all[m]["tau_lp"])
                    for m in range(M_all)]
        for idx in idxs:
            sh_i = {int(k): int(v) for k, v in raw_v4[idx]["witness_shell"].items()}
            for m in range(M_all):
                sh_sm_all[idx, m] = sum(ws for ws, cs in ep_terms[m] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
    print(f"Prepared {n_v4} v4 shells + 9BB/BBB + ALL {M_all} EP seams in {time.time()-t1:.2f}s.", flush=True)

    n_c8 = len(c6_id); n_c9 = len(k9_id); n_cb = len(kb_id)
    fg_caps_5g = np.full(n_fg, CAP_5G, dtype=np.float64)

    def solve_case(label, free_mask, use_all_eps=False, free_nu8=False, save_tag=None):
        ts = time.time()
        sh_sm = sh_sm_all if use_all_eps else sh_sm_sub
        M = M_all if use_all_eps else M_sub

        keep_col = free_mask.copy()
        for k in out8_fixed:
            keep_col[k] = True

        # Deduplicate rows after filtering to keep_col!
        best_row = {}
        for idx in range(n_v4):
            rd, b0 = sh_rows_v4[idx]
            tgt = float(sh_meta_v4[idx][1])
            rd_f = tuple(sorted((k, v) for k, v in rd.items() if keep_col[k]))
            sm_r = tuple(np.round(sh_sm[idx], 6).tolist()) if sh_sm[idx].any() else ()
            c8_t = tuple(sorted(sh_c8_v4[idx].items()))
            c9_t = tuple(sorted(sh_c9_v4[idx].items()))
            cb_t = tuple(sorted(sh_cb_v4[idx].items()))
            sig = (rd_f, sm_r, c8_t, c9_t, cb_t)
            lhs_const = float(b0) - tgt
            old = best_row.get(sig)
            if old is None or lhs_const > old[0]:
                best_row[sig] = (lhs_const, idx)
        uniq_idxs = [idx for _, idx in best_row.values()]
        n_sh = len(uniq_idxs)

        active_ks = np.flatnonzero(keep_col).tolist()
        k2loc = {k: i for i, k in enumerate(active_ks)}
        K_loc = len(active_ks)

        off_w = 0; off_al = K_loc; off_z = K_loc + M; cur = off_z + 1
        off_u = {}; off_m = {}; env_u_map = {}
        # Notice: with freeM8, we ONLY need env9 + fg_rows (for d>=15 CAP_5G)!
        # Wait: d=8 is enforced by the 8,214 d=8 shells, AND we can keep env8 with M_8 in [-2, 2.5] (harmless diagnostic)
        # Actually drop env8 completely when freeM8 since M_8 is unconstrained (no upper bound!) - saves 15k rows and 2x faster!
        for td in (9,):
            ek_t = envs[td][0]
            act_u = [i for i, k in enumerate(ek_t) if keep_col[k]]
            env_u_map[td] = {i: j for j, i in enumerate(act_u)}
            off_u[td] = cur; cur += len(act_u)
            off_m[td] = cur; cur += len(envs[td][1])
        off_m9fg = cur; cur += n_fg
        off_f8 = cur; cur += n_c8
        off_f9 = cur; cur += n_c9
        off_fb = cur; cur += n_cb
        nvars = cur

        c_obj = np.zeros(nvars); c_obj[off_z] = 1.0
        bnds = []
        for k in active_ks:
            w0 = float(hb_w0[k])
            if not free_mask[k]:
                bnds.append((w0, w0))
            elif is_nu8[k] and not hits_9[k]:
                bnds.append((-2.0, 2.0) if free_nu8 else (w0, w0))
            elif is_nu8[k] and hits_9[k]:
                bnds.append((0.0, max(0.0, w0)) if not free_nu8 else (-2.0, 2.0))
            else:
                lo = w0 - 2.0
                hi = min(w0, w0 + 2.0) if (broad_hat8[k] or broad_hat9[k]) else (w0 + 2.0)
                bnds.append((lo, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(env_u_map[9])
        bnds += [(-2.0, 2.5)] * len(envs[9][1])
        bnds += [(0.0, float(fg_caps_5g[i])) for i in range(n_fg)]
        bnds += [(-1.0, 1.0)] * (n_c8 + n_c9 + n_cb)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for idx in uniq_idxs:
            rd, b0 = sh_rows_v4[idx]
            tgt = float(sh_meta_v4[idx][1])
            for k, v in rd.items():
                lk_i = k2loc.get(k)
                if lk_i is not None:
                    ri.append(rs); cj.append(off_w + lk_i); vl.append(v)
            sm = sh_sm[idx]
            if sm.any():
                for m in range(M):
                    if sm[m] != 0.0:
                        ri.append(rs); cj.append(off_al + m); vl.append(float(sm[m]))
            for cid, mult in sh_c8_v4[idx].items():
                ri.append(rs); cj.append(off_f8 + cid); vl.append(float(mult))
            for cid, mult in sh_c9_v4[idx].items():
                ri.append(rs); cj.append(off_f9 + cid); vl.append(float(mult))
            for cid, mult in sh_cb_v4[idx].items():
                ri.append(rs); cj.append(off_fb + cid); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0); rb.append(tgt - float(b0)); rs += 1

        # env9 + fg_rows (exact d>=15 CAP_5G!)
        ek_t, _, _, rows_t = envs[9]
        umap = env_u_map[9]
        for i_orig, j_loc in umap.items():
            k = ek_t[i_orig]
            ri.extend([rs, rs]); cj.extend([off_w + k2loc[k], off_u[9] + j_loc]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
        env_seen = {}
        for tid, r8_c, rd in rows_t:
            terms = []
            for (kind, iv), val in rd.items():
                if kind == "w":
                    lk_i = k2loc.get(iv)
                    if lk_i is not None: terms.append((off_w + lk_i, val))
                else:
                    ju = umap.get(iv)
                    if ju is not None: terms.append((off_u[9] + ju, val))
            sig = (tid, tuple(sorted(terms)))
            old = env_seen.get(sig)
            if old is None or r8_c > old:
                env_seen[sig] = r8_c
        for (tid, terms), r8_c in env_seen.items():
            for col, val in terms:
                ri.append(rs); cj.append(col); vl.append(val)
            ri.extend([rs, rs]); cj.extend([off_m[9] + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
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
                      method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-7})
        zv = float(res.x[off_z]) if res.x is not None else float("nan")
        print(f"[{label:52s}] rows={rs:6d} K={K_loc:4d} st={res.status} z_pure={zv:+.6f} [{time.time()-ts:.2f}s]", flush=True)
        if res.x is not None and zv > 1e-4:
            # Print approximate IPM dual top shells (free, no crossover wait!)
            y_sh = -res.ineqlin.marginals[:n_sh]
            nz = np.flatnonzero(y_sh > 1e-4)
            nz = nz[np.argsort(-y_sh[nz])]
            by_d = Counter()
            for ii in nz:
                by_d[int(raw_v4[uniq_idxs[int(ii)]]["d"])] += float(y_sh[ii])
            print(f"   IPM dual: {len(nz)} shells, sum_y_sh={y_sh.sum():.4f}, by_d={ {d: round(v, 4) for d, v in sorted(by_d.items())} }")
            for ii in nz[:6]:
                orig = uniq_idxs[int(ii)]
                r = raw_v4[orig]
                print(f"     y={y_sh[ii]:.5f} d={r['d']} link={r['link']} b0={sh_rows_v4[orig][1]:+.3f}")
        elif res.x is not None and save_tag is not None:
            w_full = np.zeros(K, dtype=np.float64)
            for i_loc, k in enumerate(active_ks):
                w_full[k] = float(res.x[off_w + i_loc])
            np.savez_compressed(
                P3 / f"sol_{save_tag}.npz",
                w=w_full,
                alpha=res.x[off_al:off_al + M],
                f8=res.x[off_f8:off_f8 + n_c8],
                f9=res.x[off_f9:off_f9 + n_c9],
                fb=res.x[off_fb:off_fb + n_cb],
                z=zv,
                use_all_eps=use_all_eps,
            )
            print(f"   *** SAVED z={zv:+.6f} SOLUTION -> sol_{save_tag}.npz ***", flush=True)
        return zv

    print("\n=== ZERO-TIER-3 + freeM8 + CAP_5G ON ALL 61,480 V4 SHELLS ===", flush=True)
    solve_case("1. tier<=1 (100% 1-RING) + freeM8 + free_nu8 + 86EP", tier <= 1, use_all_eps=True, free_nu8=True, save_tag="t1_all86")
    solve_case("2. tier<=2 (ZERO t3)     + freeM8 + fixed_nu8 + 32EP", tier <= 2, use_all_eps=False, free_nu8=False, save_tag="t2_fix8_32")
    solve_case("3. tier<=2 (ZERO t3)     + freeM8 + free_nu8  + 32EP", tier <= 2, use_all_eps=False, free_nu8=True, save_tag="t2_free8_32")
    solve_case("4. tier<=2 (ZERO t3)     + freeM8 + free_nu8  + 86EP", tier <= 2, use_all_eps=True, free_nu8=True, save_tag="t2_free8_86")
    solve_case("5. tier<=2 + H23         + freeM8 + free_nu8  + 86EP", (tier <= 2) | is_h23, use_all_eps=True, free_nu8=True, save_tag="t2h23_free8_86")
    print(f"\nAll done in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
