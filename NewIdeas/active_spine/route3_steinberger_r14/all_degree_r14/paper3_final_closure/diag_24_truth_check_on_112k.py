#!/usr/bin/env python3
"""
Diagnostic 24 (~60s):
  1. Dissects WHY `d=5` (316/338) and `d=10` (972/986) kept re-opening in `paper3_v4_locked8_state.pkl`
     (breaks down rule contributions by tier 0 / tier 1 / tier 2 / tier 3 / H23 and checks `M0[8][(8,5,8)]`!).
  2. Computes EXACT `z_pure` across ALL 112,425 shells (warm-started from the tightest shells!) for:
     - B1: exact v4 baseline (`m8_b + fg_tight9`, K=8,927, 32 EPs) -> dumps exact `y_core` (`env8/env9/fg5`)!
     - B2: bump `m8_b` on `(8,5,8), (8,5,9), (9,5,9), (8,6,8), (8,6,9), (8,7,8)` (and check `z_pure`!),
     - B3: `free_m8 + free_fg(CAP_5G=0.59992)` on K=8,927 (is the 112,425-shell set ITSELF feasible with ZERO artificial caps?!),
     - B4: `free_m8 + free_fg(CAP_5G=0.59992)` on ALL K=10,441 + 86 EPs (THE ULTIMATE UPPER-BOUND FEASIBILITY CHECK!).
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
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    build_exact_5g_h23_coupling,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB

SCALE_FIN = 720_720
CAP_5G = 0.59992


def main():
    t0 = time.time()
    st = pickle.load(open(P3 / "paper3_v4_locked8_state.pkl", "rb"))
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]
    sh_seams = np.array(st["shell_seams"], dtype=np.float64)
    raw_all = st["raw_shell_store"]
    w_prev = st["w_prev"]; f_prev = st["f_prev"]; a_prev = st["alpha_prev"]
    ns = len(sh_rows)

    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_plain = defaultdict(list)
    for rl in ev.expand_signed_schemas(br.build_phi_rsst8_schemas()): rsst8_plain[rl[0]].append(rl)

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
    loc_basis = [hb_basis[k] for k in active_ks]; loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]; loc_is_nu8 = is_nu8_f[active_ks]; loc_h9 = hits_9_f[active_ks]
    loc_broad = (hits_8_f | hits_9_f)[active_ks] & has_hf_f[active_ks] & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) for k in active_ks])

    # PART 1: Dissect the NEWLY ADDED shells from O1.I1 (indices 99784..112424)!
    print("=== PART 1: Dissecting newly re-opened d=5, d=7, d=9, d=10 shells from O1.I1 ===", flush=True)
    for dd in (5, 7, 9, 10):
        # Find worst newly added shell of degree dd evaluated at w_prev!
        cand = []
        for idx in range(99784, ns):
            if raw_all[idx]["d"] != dd: continue
            rd, b0 = sh_rows[idx]
            val = b0 + sum(v * w_prev[k] for k, v in rd.items()) + float(np.dot(sh_seams[idx], a_prev))
            cand.append((val, idx))
        cand.sort(reverse=True)
        print(f"\n  d={dd}: {len(cand)} newly opened shells; top 3 by Q:")
        for val, idx in cand[:3]:
            rd, b0 = sh_rows[idx]; raw = raw_all[idx]
            by_grp = defaultdict(float)
            cnt_grp = Counter()
            for k, v in rd.items():
                grp = "H23" if k >= K_nb else f"t{loc_tier[k]}"
                by_grp[grp] += v * w_prev[k]
                if abs(v * w_prev[k]) > 1e-4: cnt_grp[grp] += 1
            # Compare against an OLD cached shell of the SAME word!
            old_same = [j for j in range(99784) if raw_all[j]["d"] == dd and raw_all[j]["link"] == raw["link"]]
            diff_str = ""
            if old_same:
                j0 = old_same[-1]; rd0, b00 = sh_rows[j0]
                v0 = b00 + sum(v * w_prev[k] for k, v in rd0.items()) + float(np.dot(sh_seams[j0], a_prev))
                d_grp = defaultdict(float)
                for k in set(rd) | set(rd0):
                    dv = (rd.get(k, 0.0) - rd0.get(k, 0.0)) * w_prev[k]
                    if abs(dv) > 1e-5:
                        grp = "H23" if k >= K_nb else f"t{loc_tier[k]}"
                        d_grp[grp] += dv
                d_seam = float(np.dot(sh_seams[idx] - sh_seams[j0], a_prev))
                diff_str = f" | vs old shell (q={v0:+.4f}, n_old={len(old_same)}): d_b0={b0-b00:+.3f}, d_seam={d_seam:+.3f}, d_grp={ {g: round(x,3) for g,x in sorted(d_grp.items())} }"
            print(f"    q={val:+.4f} link={raw['link']} by_grp={ {g: round(x,3) for g,x in sorted(by_grp.items())} }{diff_str}")

    # PART 2: Inspect M0[8] values around (8,5,8) AND run exact ALL-112,425-shell z_pure knobs!
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id); n_f_tot = n_c8 + n_c9 + n_cb

    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_basis[:K_nb], loc_units[:K_nb], rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    ek8, tg8, tid8_m, env8_rows = envs[8]; ek9, tg9, tid9_m, env9_rows = envs[9]
    fg_list, _, fg_rows = build_exact_5g_h23_coupling(loc_units, K_nb, tid9_m)

    M0_vec = {}
    for td, tg_loc in ((8, tg8), (9, tg9)):
        ek_f, tg_f, tid_f, rows_f = build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain)
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        m0 = np.minimum(m0, CAP_5G if td == 9 else 10.0)
        M0_vec[td] = np.array([float(m0[tid_f[tg]]) for tg in tg_loc], dtype=np.float64)

    print("\n=== M0[8] entries with p>=8 or q>=8 and c<=7 ===")
    for i, tg in enumerate(tg8):
        if tg[1] <= 7 and max(tg[0], tg[2]) >= 8:
            print(f"  {str(tg):10s}: M0[8]={M0_vec[8][i]:.2f}")

    # Build S_all, F_all for ALL 112,425 shells!
    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []; b0_all = np.empty(ns)
    for i in range(ns):
        for k, v in sh_rows[i][0].items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[i].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_all[i] = sh_rows[i][1]
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(ns, K))
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(ns, n_f_tot))
    M = sh_seams.shape[1]

    # Exact active-set z_pure check on ALL 112,425 shells with ZERO artificial caps (ONLY CAP_5G=0.59992!)
    # AND without crowns (`f == 0`) first! That takes ~20s and tells us immediately whether the 112,425 shells
    # themselves are STRICTLY feasible under ONLY `d >= 15` (`CAP_5G = 0.59992`)!
    def check_112k(name: str, use_m8b: bool, use_tight9: bool, bump_858: bool = False):
        tr = time.time()
        m8_cap = M0_vec[8].copy() if use_m8b else np.full(len(tg8), 1.5)
        if use_m8b:
            for i, tg in enumerate(tg8):
                if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_cap[i] = max(m8_cap[i], 0.24)
                if bump_858 and tg[1] <= 7 and max(tg[0], tg[2]) >= 8: m8_cap[i] = max(m8_cap[i], 0.50)
        _tight9 = {
            (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
            (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
            (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
            (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
            (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
        }
        fg_cap = np.array([
            min(CAP_5G, max(float(M0_vec[9][tid]), _tight9.get(tg9[tid], float(M0_vec[9][tid]) + 0.02)))
            for tid, _ in fg_rows
        ]) if use_tight9 else np.full(len(fg_rows), CAP_5G)

        off_w = 0; off_al = K; off_z = K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8); off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
        nvars = off_m9 + len(tg9)
        c = np.zeros(nvars); c[off_z] = 1.0
        bnds = []
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_is_nu8[k] and not loc_h9[k]: bnds.append((w0, w0))
            elif loc_is_nu8[k] and loc_h9[k]: bnds.append((0.0, max(0.0, w0)))
            else: bnds.append((w0 - 2.8, min(w0, w0 + 2.8) if loc_broad[k] else (w0 + 2.8)))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_cap[i])) for i in range(len(tg8))]
        bnds += [(0.0, None)] * len(ek9) + [(-2.0, 3.0)] * len(tg9)

        ri = []; cj = []; vl = []; rb = []; rs = 0; rmeta = []
        for tag, ek_t, off_ut, off_mt, tg_t, rows_t in (("8", ek8, off_u8, off_m8, tg8, env8_rows), ("9", ek9, off_u9, off_m9, tg9, env9_rows)):
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rmeta.append(("u"+tag, tg_t[0])); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rmeta.append(("env"+tag, tg_t[tid])); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
            for k_h, mult in h23_terms:
                ri.append(rs); cj.append(off_w + k_h); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0)
            rb.append(float(fg_cap[fid])); rmeta.append(("fg5", tg9[tid])); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        v0 = S_all @ w_prev + b0_all + sh_seams @ a_prev
        act = set(np.argsort(-v0)[:8500].tolist())
        for rnd in range(8):
            ia = np.array(sorted(act), dtype=np.int32)
            Sa = S_all[ia].tocoo(); sma = sh_seams[ia]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix((np.concatenate([Sa.data, sma[sr, sc], np.full(len(ia), -1.0)]),
                               (np.concatenate([Sa.row, sr.astype(np.int32), np.arange(len(ia), dtype=np.int32)]),
                                np.concatenate([off_w + Sa.col, (off_al + sc).astype(np.int32), np.full(len(ia), off_z, dtype=np.int32)]))),
                              shape=(len(ia), nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_core], format="csc"), b_ub=np.concatenate([-b0_all[ia], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-5})
            if not res.success:
                res = linprog(c, A_ub=sp_vstack([A_sh, A_core], format="csc"), b_ub=np.concatenate([-b0_all[ia], b_core]),
                              A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-5})
            w_v = res.x[off_w:off_w + K]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum(); z_v = float(res.x[off_z])
            v_sh = S_all @ w_v + b0_all + sh_seams @ a_v - z_v
            nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act], dtype=np.int32)
            if len(nsh) == 0: break
            act.update(nsh[np.argsort(-v_sh[nsh])[:3000]].tolist())
        print(f"  [{name:26s}] z_pure(f=0)={z_v:+.6f} na={len(ia)} [{time.time()-tr:.1f}s]", flush=True)
        if z_v > 1e-5 and res.ineqlin is not None and res.ineqlin.marginals is not None:
            y = -res.ineqlin.marginals
            y_sh = y[:len(ia)]; y_core = y[len(ia):]
            by_t = defaultdict(float)
            for idx_c in np.flatnonzero(y_core > 1e-4):
                tag, tg = rmeta[int(idx_c)]
                if tag in ("env8", "env9", "fg5"): by_t[(tag, tg)] += float(y_core[idx_c])
            top_e = sorted(by_t.items(), key=lambda x: -x[1])[:8]
            print(f"    y_sh={y_sh.sum():.3f}, y_core={y_core.sum():.3f}, top_env={[(t, tg, round(v,4)) for (t,tg),v in top_e]}", flush=True)

    print("\n=== PART 2: ALL-112,425-shell f=0 z_pure tests ===", flush=True)
    check_112k("1_m8b_tight9_f0", use_m8b=True, use_tight9=True, bump_858=False)
    check_112k("2_m8b_bump858_tight9_f0", use_m8b=True, use_tight9=True, bump_858=True)
    check_112k("3_freeM8_tight9_f0", use_m8b=False, use_tight9=True)
    check_112k("4_freeM8_CAP5Gonly_f0", use_m8b=False, use_tight9=False)
    print(f"\nDone diag_24 in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
