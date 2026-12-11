#!/usr/bin/env python3
"""
Diagnostic 10 (~60 seconds):
  THE GOLDILOCKS ENVELOPE TEST: `tight8` + `tight9` + ZERO TIER-3 (`K_t2 = 8,189`) + `8BB + 9BB + BBB`!

  Why previous runs bracketed the exact sweet spot:
    - `M0[8] + tight9` (diag_05): closed 90%+ of d=8,9 statically, missed `z=0` by ONLY `+0.0352`
      where 92% of the dual was just `M0[8][(7,7,7)] = +0.10` (far below the `2.0/8 = +0.25` avg!)
    - `freeM8 + CAP_5G` (v1/v2): hit `z = 0.00000` easily, but let unseen `d=8,9` spokes blow up!

  Here we:
    1. Print ALL 60 entries of `M0[8]` and `M0[9]` vs `tight8` (bumping ONLY ultra-low `M0[8]` entries
       like `(7,7,7): 0.10 -> 0.24`, `(6,7,7): 0.20 -> 0.28`, `(7,6,7): -> 0.26`, etc.) and `tight9`.
    2. Count how many of the `25,395` `d=8` words stay 100% STATICALLY CLOSED under `tight8`!
    3. Test `z_pure` AND a clean L1-sparse solve (`lam_l1 = 0.02`, `tier_mult = [1, 2, 10]`) on ALL
       `81,267` shells WITH `M_8 <= tight8` + `pat_min_slack(tight8)` + `M_9 <= tight9`!
    4. Immediately evaluate the L1-sparse solution in exact 14-thread C++ `fast_hb_bnb` across:
       - ALL `7,448` `B`-words,
       - ALL `25,395` `d = 8` words,
       - `cpp_cp5` (`d >= 15`),
       - ALL `d = 9` words passing `cp5`!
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
    build_airtight_hb_basis_bb_hat567_h23,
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
    tier_f = np.zeros(K_full, dtype=np.int32)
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
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in sc[3]):
            tier_f[k] = 1

    # Compute legacy M0[8], M0[9] on hb_w0
    M0 = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain)
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0[td] = (tg_f, tid_f, np.minimum(m0, CAP_5G if td == 9 else 10.0))

    print("Legacy M0[8] for b2 in {5,6,7} with M0[8] <= 0.35:")
    for tg, val in zip(M0[8][0], M0[8][2]):
        if tg[1] <= 7 and val <= 0.35:
            print(f"  tg8={tg}: M0[8]={val:.3f}")

    # Build zero-tier-3 local basis K_t2 = 8,189
    active_ks = np.flatnonzero(tier_f <= 2).tolist()
    K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]
    loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]
    loc_is_nu8 = is_nu8_f[active_ks]
    loc_hits_8 = hits_8_f[active_ks]; loc_hits_9 = hits_9_f[active_ks]
    loc_h89 = loc_hits_8 | loc_hits_9
    loc_hf = has_hf_f[active_ks]
    loc_broad = loc_h89 & loc_hf & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) if tier_f[k] <= 1 else 0.0 for k in active_ks], dtype=np.float64)
    out8_fixed_loc = [kl for kl in range(K) if loc_is_nu8[kl] and not loc_hits_9[kl] and not loc_hf[kl] and abs(loc_w0[kl]) > 1e-9]

    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_basis, loc_units, rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    ek8, tg8, tid8_map, env8_rows = envs[8]
    ek9, tg9, tid9_map, env9_rows = envs[9]

    # Define tight8 (bumping ONLY ultra-low M0[8] entries!) and tight9!
    _tight8_bump = {
        (7, 7, 7): 0.22, (6, 7, 7): 0.25, (7, 6, 7): 0.25,
        (7, 7, 8): 0.15, (7, 7, 9): 0.15, (6, 7, 8): 0.20, (6, 7, 9): 0.20,
        (7, 6, 8): 0.20, (7, 6, 9): 0.20, (6, 6, 7): 0.34,
        (7, 5, 7): 0.35, (6, 5, 7): 0.45,
    }
    m8_tight = np.array([
        max(float(M0[8][2][M0[8][1][tg]]), _tight8_bump.get(tg, float(M0[8][2][M0[8][1][tg]]) + 0.02))
        for tg in tg8
    ], dtype=np.float64)
    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    m9_tight = np.array([
        min(CAP_5G, max(float(M0[9][2][M0[9][1][tg]]), _tight9.get(tg, float(M0[9][2][M0[9][1][tg]]) + 0.02)))
        for tg in tg9
    ], dtype=np.float64)

    # Check how many of ALL 25,395 d=8 words are STATICALLY CLOSED under m8_tight!
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    pat_min_slack = {}
    w8_nonstat = []
    for wi, lk in enumerate(w8_all):
        inc = sum(float(m8_tight[tid8_map[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))]])
                  for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        out_v = sum(float(loc_w0[k]) for k in out8_fixed_loc for i in range(8) for rl in loc_units[k] if fit(True, i, rl) is not None)
        q_stat = -2.0 + inc - out_v
        if q_stat < -0.002:
            sl = -q_stat - 0.002
        else:
            sl = 0.0
            w8_nonstat.append(wi)
        c8_cnt = corner_c6_ids_for_word(8, lk, c6_id)
        if c8_cnt:
            sig = tuple(sorted(c8_cnt.items()))
            if sig not in pat_min_slack or sl < pat_min_slack[sig]:
                pat_min_slack[sig] = sl
    print(f"Under tight8: STATICALLY CLOSED d=8 = {len(w8_all) - len(w8_nonstat):,}/{len(w8_all):,} ({100*(1 - len(w8_nonstat)/len(w8_all)):.1f}%), nonstat = {len(w8_nonstat):,}!", flush=True)

    # Load all 81,267 shells from paper3_zero_t3_state.pkl
    with open(P3 / "paper3_zero_t3_state.pkl", "rb") as f:
        st = pickle.load(f)
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]; sh_seams = st["shell_seams"]; raws = st["raw_shell_store"]
    n_sh = len(sh_rows)
    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    b0_sh = np.empty(n_sh); sm_sh = np.empty((n_sh, M)); d_sh = np.empty(n_sh, dtype=np.int32)
    for j in range(n_sh):
        rd, b0 = sh_rows[j]
        for k, v in rd.items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[j].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_sh[j] = b0; sm_sh[j] = sh_seams[j]; d_sh[j] = int(raws[j]["d"])
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(n_sh, K))
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(n_sh, n_f_tot))

    # FC_all: alive 8BB + alive 9BB + alive BBB + pat_min_slack(tight8)!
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
    n_alive_fc = len(rb_fc)
    for sig, sl in pat_min_slack.items():
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(sl)
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)

    def solve_goldilocks(label, m8_cap, m9_cap, lam_l1=0.0, use_pat8=True, fixed_nu8=True, nonneg_t12=False):
        ts = time.time()
        off_w = 0; off_al = K; off_z = K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8)
        off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
        off_f = off_m9 + len(tg9); cur = off_f + n_f_tot
        if lam_l1 > 0:
            off_tw = cur; cur += K
            off_tf = cur; cur += n_f_tot
        nvars = cur

        c = np.zeros(nvars); c[off_z] = 1.0 if lam_l1 == 0 else 1000.0
        tier_mult = np.array([1.0, 2.0, 10.0])[loc_tier]
        if lam_l1 > 0:
            c[off_tw:off_tw + K] = lam_l1 * tier_mult
            c[off_tf:off_tf + n_f_tot] = lam_l1 * 0.6

        bnds = []
        for k in range(K):
            w0 = float(loc_w0[k])
            if fixed_nu8 and loc_is_nu8[k] and not loc_hits_9[k]:
                bnds.append((w0, w0))
            elif fixed_nu8 and loc_is_nu8[k] and loc_hits_9[k]:
                bnds.append((0.0, max(0.0, w0)))
            elif nonneg_t12 and loc_tier[k] >= 1 and loc_h89[k] and not loc_is_nu8[k]:
                bnds.append((0.0, 0.0 if loc_broad[k] else 1.8))
            else:
                hi = min(w0, w0 + 1.8) if loc_broad[k] else (w0 + 1.8)
                bnds.append((w0 - 1.8, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_cap[i])) for i in range(len(tg8))]
        bnds += [(0.0, None)] * len(ek9) + [(-2.0, float(m9_cap[i])) for i in range(len(tg9))]
        bnds += [(-0.8, 0.8)] * n_f_tot
        if lam_l1 > 0:
            bnds += [(0.0, None)] * (K + n_f_tot)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for ek_t, off_ut, off_mt, rows_t in ((ek8, off_u8, off_m8, env8_rows), (ek9, off_u9, off_m9, env9_rows)):
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        if lam_l1 > 0:
            idx_k = np.arange(K, dtype=np.int32); idx_f = np.arange(n_f_tot, dtype=np.int32)
            r0 = rs
            r_w = np.concatenate([np.repeat(r0 + idx_k, 2), np.repeat(r0 + K + idx_k, 2)])
            c_w = np.concatenate([np.column_stack([off_w + idx_k, off_tw + idx_k]).ravel(),
                                  np.column_stack([off_w + idx_k, off_tw + idx_k]).ravel()])
            v_w = np.concatenate([np.tile([1.0, -1.0], K), np.tile([-1.0, -1.0], K)])
            b_w = np.concatenate([loc_w0, -loc_w0])
            r1 = r0 + 2 * K
            r_f = np.concatenate([np.repeat(r1 + idx_f, 2), np.repeat(r1 + n_f_tot + idx_f, 2)])
            c_f = np.concatenate([np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel(),
                                  np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel()])
            v_f = np.concatenate([np.tile([1.0, -1.0], n_f_tot), np.tile([-1.0, -1.0], n_f_tot)])
            b_f = np.zeros(2 * n_f_tot)
            rs = r1 + 2 * n_f_tot
            A_core = csc_matrix((np.concatenate([np.array(vl), v_w, v_f]),
                                 (np.concatenate([np.array(ri, dtype=np.int32), r_w, r_f]),
                                  np.concatenate([np.array(cj, dtype=np.int32), c_w, c_f]))), shape=(rs, nvars))
            b_core = np.concatenate([np.array(rb), b_w, b_f])
        else:
            A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
            b_core = np.array(rb)

        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        fc_lim = len(rb_fc) if use_pat8 else n_alive_fc
        FC_use = FC_all[:fc_lim]; b_fc_use = b_fc_all[:fc_lim]

        act_sh = set(range(0, n_sh, 14))
        act_fc = set(range(0, n_alive_fc, 14))
        if use_pat8: act_fc.update((np.argsort(b_fc_all[n_alive_fc:])[:600] + n_alive_fc).tolist())
        w_v = None; f_v = None; a_v = None; z_v = 1.0
        for rnd in range(12):
            tr = time.time()
            ia = np.array(sorted(act_sh), dtype=np.int32)
            ifc = np.array(sorted(act_fc), dtype=np.int32)
            Sa = S_all[ia].tocoo(); Fa = F_all[ia].tocoo(); sma = sm_sh[ia]
            sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(len(ia), -1.0)]),
                 (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(len(ia), dtype=np.int32)]),
                  np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(len(ia), off_z, dtype=np.int32)]))),
                shape=(len(ia), nvars),
            )
            FCa = FC_use[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                          b_ub=np.concatenate([-b0_sh[ia] - (0.00015 if lam_l1 > 0 else 0.0), b_fc_use[ifc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-6})
            assert res.success, res.message
            w_v = res.x[off_w:off_w + K]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum()
            f_v = res.x[off_f:off_f + n_f_tot]; z_v = float(res.x[off_z])
            margin_v = 0.00015 if lam_l1 > 0 else 0.0
            v_sh = (S_all @ w_v + F_all @ f_v + b0_sh + sm_sh @ a_v - z_v) + margin_v
            v_fc = (FC_use @ f_v) - b_fc_use
            new_sh = np.array([int(i) for i in np.flatnonzero(v_sh > 4e-5) if int(i) not in act_sh], dtype=np.int32)
            new_fc = np.array([int(i) for i in np.flatnonzero(v_fc > 4e-5) if int(i) not in act_fc], dtype=np.int32)
            print(f"  [{label}] r={rnd:2d} na={len(ia):5d} nfc={len(ifc):5d} z={z_v:+.6f} mv=({float(v_sh.max()):.4f},{float(v_fc.max()):.4f}) +({len(new_sh)},{len(new_fc)}) [{time.time()-tr:.1f}s]", flush=True)
            if (len(new_sh) == 0 and len(new_fc) == 0) or (lam_l1 > 0 and z_v > 0.002):
                break
            if len(new_sh) > 0: act_sh.update(new_sh[np.argsort(-v_sh[new_sh])[:3500]].tolist())
            if len(new_fc) > 0: act_fc.update(new_fc[np.argsort(-v_fc[new_fc])[:3000]].tolist())
        nnz_w = int((np.abs(w_v) > 1e-5).sum()); nnz_t2 = int(((np.abs(w_v) > 1e-5) & (loc_tier == 2)).sum())
        nnz_f = int((np.abs(f_v) > 1e-5).sum())
        print(f"==> [{label}] FINAL z={z_v:+.6f} nnz={nnz_w}(t2={nnz_t2}) |f|={float(np.abs(f_v).max()):.3f}({nnz_f}) [{time.time()-ts:.1f}s]", flush=True)
        return z_v, w_v, f_v, a_v

    # 1. Pure z check for tight8 + tight9 (with pat8 & fixed_nu8!)
    z1, _, _, _ = solve_goldilocks("1. tight8+tight9 (pat8, fix8) PURE", m8_tight, m9_tight, lam_l1=0.0)
    # 2. Sparse L1 solve on tight8 + tight9 + IMMEDIATELY TEST IN C++ B&B!
    if z1 < 1e-4:
        z2, w_sp, f_sp, a_sp = solve_goldilocks("2. tight8+tight9 (pat8, fix8) SPARSE L1", m8_tight, m9_tight, lam_l1=0.02)
        if z2 < 1e-4:
            print("\n=== EXACT 14-THREAD C++ B&B CHECK OF GOLDILOCKS SOLUTION ===", flush=True)
            def combined_crown_cnt(d, lk):
                cnt = Counter()
                for cid, m in corner_c6_ids_for_word(d, lk, c6_id).items(): cnt[cid] += m
                if d <= 7:
                    for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): cnt[n_c8 + cid] += m
                    for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): cnt[n_c8 + n_c9 + cid] += m
                return cnt
            f8 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_sp[:n_c8].tolist()]
            min8 = min(f8[ka] + f8[kb] + f8[kc] for ka, kb, kc in alive_8bb)
            if min8 < 0: f8 = [x + ((-min8 + 2) // 3) for x in f8]
            f9 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_sp[n_c8:n_c8 + n_c9].tolist()]
            min9 = min(f9[kb] + f9[kc] for kb, kc in alive_9bb)
            if min9 < 0: f9 = [x + ((-min9 + 1) // 2) for x in f9]
            fb = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_sp[n_c8 + n_c9:].tolist()]
            minb = min(sum(fb[c] for c in tup) for tup in alive_bbb)
            if minb < 0: fb = [x + (-minb) for x in fb]
            f_all_i = f8 + f9 + fb

            be_f = sum(float(a_sp[m]) * ep_data[m]["be"] for m in range(M))
            bf_f = sum(float(a_sp[m]) * ep_data[m]["bf"] for m in range(M))
            tau_f = sum(float(a_sp[m]) * ep_data[m]["tau"] for m in range(M))
            be_i = {ek: int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for ek, v in zip(eks, be_f.tolist())}
            bf_i = {}
            for fk, v in zip(fks, bf_f.tolist()):
                iv = int(math.ceil((max(0.0, float(v)) + 1e-6) * SCALE_FIN))
                if iv % 2 == 1: iv += 1
                bf_i[fk] = iv
            tau_i = [int(math.ceil((max(0.0, float(v)) + 1e-6) * SCALE_FIN)) for v in tau_f.tolist()]
            seam_theta = (be_i, bf_i, tau_i)

            _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_sp), SCALE_FIN)
            comb_rls = rsst8_rls_S + adj_rls
            cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
            print(f"  rls={len(comb_rls)}, raw_max_5g={m5g_c/SCALE_FIN:.6f} (d>=15 ub={(6-15)+15*m5g_c/SCALE_FIN:+.5f})", flush=True)
            words_hi = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
            w5 = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
            w6 = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
            w7 = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
            for lbl, ws in [
                ("d5(>=8)", [(5, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(5, lk).items())) for _, lk in w5]),
                ("d6(>=8)", [(6, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(6, lk).items())) for _, lk in w6]),
                ("d7(>=8)", [(7, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(7, lk).items())) for _, lk in w7]),
                ("d8_ns",   [(8, w8_all[wi], sum(m * f_all_i[c] for c, m in combined_crown_cnt(8, w8_all[wi]).items())) for wi in w8_nonstat]),
                ("d9",      [(9, list(w), 0) for w in words_hi[9]]),
                ("d10..14", [(dh, list(w), 0) for dh in (10, 11, 12, 13, 14) for w in words_hi[dh]]),
            ]:
                tb = time.time()
                op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws, n_threads=14, max_wits=1, seam_theta=seam_theta)
                mx = max((x["witness_q_with_seam"] / SCALE_FIN for x in op), default=0.0)
                print(f"  {lbl:8s}: open = {len(op):4d}/{len(ws):5d} (max_q={mx:+.5f}) [{time.time()-tb:.1f}s]", flush=True)
    else:
        # Also try slightly wider tight8 (+0.05) and tight9 (+0.05) if z1 > 0!
        m8_w = np.minimum(0.75, m8_tight + 0.05)
        m9_w = np.minimum(CAP_5G, m9_tight + 0.05)
        solve_goldilocks("1b. tight8+0.05 & tight9+0.05 (no pat8, fix8) PURE", m8_w, m9_w, lam_l1=0.0, use_pat8=False)

    print(f"Done in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
