#!/usr/bin/env python3
"""
Diagnostic 31 (~60s): Exact 2-Ring-Immune Perturbation Ladder around INTACT `hb_w0` (on all 75,798 v6 shells)!

Tests whether we even NEED the 4,000+ unlocked 2-ring (`t1/t2/hat5`) rules that caused `w` to drift
`||w - hb_w0||_1 -> 86.0` and reopen `d=9` (`1,202` words)!
Tests 4 nested subspaces `w = hb_w0 + dw` (with ALL 3 1-ring crowns `8BB + 9BB + BBB` + ALL 39 exact-Z DW EPs,
`CAP_5G = 0.59950`, sign-locked zero-aux `env8/env9`):
  - `L0_PURE_1RING_LOCK_HBW0` : `dw` ONLY on `tier == 0` (200) + `H23` (328) = 528 pure 1-ring rules!
                                (ALL 272 `hb_w0` 2-ring rules 100% FROZEN at `hb_w0` -> ZERO 2-ring drift!)
  - `L1_1RING_PLUS_272_HBW0`  : `L0` + the 272 existing `hb_w0` rules (`Kf <= 800`, ZERO new 2-ring rules!)
  - `L2_L1_PLUS_BB_TIER1`     : `L1` + `B -> B` `tier == 1` (`0` hat/fan rules, `0` new `B -> H` 2-ring rules!)
  - `L3_L1_PLUS_ALL_TIER1`    : `L1` + ALL `tier == 1` (`0` new hat/fan `tier >= 2` rules!)
Also checks exact DW `I`-pricing signal on `L0` / `L1` if `z_pure > 0`!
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
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    build_exact_5g_h23_coupling,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB

CAP_5G = 0.59950


def main():
    t0 = time.time()
    st = pickle.load(open(P3 / "paper3_v6_state.pkl", "rb"))
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]
    sh_seams = np.array(st["shell_seams"], dtype=np.float64)
    sh_meta = st["shell_meta"]
    ns, M = sh_seams.shape
    print(f"Loaded v6 state: ns={ns:,} shells, M={M} exact-Z DW EPs [{time.time()-t0:.1f}s]", flush=True)

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
    hb_w0_arr = np.array([float(x) for x in hb_w0], dtype=np.float64)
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
    is_hbw0_nz_f = (np.arange(K_full) < K_base) & (np.abs(hb_w0_arr) > 1e-9)
    active_nb = np.flatnonzero((np.arange(K_full) < K_base) & ((tier_f <= 2) | is_bb_hat5_f | is_hbw0_nz_f)).tolist()
    active_h23 = list(range(K_base, K_full))
    active_ks = active_nb + active_h23
    K_nb = len(active_nb); K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]; loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]; loc_is_nu8 = is_nu8_f[active_ks]
    loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]; loc_hitsH = (loc_h8 | loc_h9)
    loc_is_h23 = np.arange(K) >= K_nb
    loc_w0 = hb_w0_arr[active_ks].copy()
    loc_is_w0nz = np.abs(loc_w0) > 1e-9
    loc_2r_bh = loc_hitsH & (loc_tier >= 1) & (~loc_is_h23)
    loc_neg_bh = loc_2r_bh & (loc_w0 < -1e-9)
    loc_pos_bh = loc_2r_bh & (loc_w0 >= -1e-9)
    loc_broad = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks]) & (~loc_is_w0nz)

    envs_base = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    M0_base = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = envs_base[td]
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0_base[td] = (tid_f, np.minimum(m0, CAP_5G if td == 9 else 10.0))

    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_basis[:K_nb], loc_units[:K_nb], rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            rd_w = {}
            for (kind, iv), val in rd.items():
                if kind == "u":
                    kk = ek[iv]
                    if loc_neg_bh[kk]: continue
                    rd_w[kk] = rd_w.get(kk, 0.0) + val
                else:
                    rd_w[iv] = rd_w.get(iv, 0.0) + val
            sig = (tid, tuple(sorted(rd_w.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    tg8, tid8_m, env8_rows = envs[8]; tg9, tid9_m, env9_rows = envs[9]
    n_m8, n_m9 = len(tg8), len(tg9)
    _, _, fg_rows = build_exact_5g_h23_coupling(loc_units, K_nb, tid9_m)

    m8_b = np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8], dtype=np.float64)
    for i, tg in enumerate(tg8):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_b[i] = max(m8_b[i], 0.24)
        elif tg[1] <= 7 and min(tg[0], tg[2]) >= 8: m8_b[i] = max(m8_b[i], 0.50)

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    pat_min_slack = {}
    for lk in w8_all:
        inc = sum(float(m8_b[tid8_m[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
        q_stat = -2.0 + inc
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
    for sig, sl in sorted(pat_min_slack.items()):
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(float(sl))
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc, dtype=np.float64)

    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    for idx in range(ns):
        for k, v in sh_rows[idx][0].items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[idx].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(ns, K))
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(ns, n_f_tot))
    b0_all = np.array([r[1] for r in sh_rows], dtype=np.float64)

    def test_mask(name: str, col_mask: np.ndarray, free_nu8_1r: bool = False):
        ts = time.time()
        w_lo = np.empty(K); w_hi = np.empty(K)
        for k in range(K):
            w0 = float(loc_w0[k])
            if not col_mask[k]:
                w_lo[k] = w0; w_hi[k] = w0
            elif loc_is_nu8[k] and (not loc_is_h23[k]) and not (free_nu8_1r and loc_tier[k] == 0):
                if loc_h9[k]: w_lo[k] = 0.0; w_hi[k] = max(0.0, w0)
                else: w_lo[k] = w0; w_hi[k] = w0
            elif loc_neg_bh[k]:
                w_lo[k] = w0 - 2.6; w_hi[k] = 0.0
            elif loc_pos_bh[k]:
                w_lo[k] = 0.0; w_hi[k] = min(w0, w0 + 2.6) if loc_broad[k] else (w0 + 2.6)
            else:
                w_lo[k] = w0 - 2.6; w_hi[k] = min(w0, w0 + 2.6) if loc_broad[k] else (w0 + 2.6)
        free_ks = np.flatnonzero(w_hi > w_lo + 1e-12).astype(np.int32)
        Kf = len(free_ks)
        k2f = np.full(K, -1, dtype=np.int32); k2f[free_ks] = np.arange(Kf, dtype=np.int32)

        off_w = 0; off_al = Kf; off_z = Kf + M
        off_m8 = off_z + 1; off_m9 = off_m8 + n_m8
        off_f = off_m9 + n_m9; nvars = off_f + n_f_tot
        c = np.zeros(nvars); c[off_z] = 1.0
        bnds = ([(float(w_lo[k]), float(w_hi[k])) for k in free_ks]
                + [(0.0, 1.0)] * M + [(0.0, None)]
                + [(-2.0, float(m8_b[i])) for i in range(n_m8)]
                + [(-2.0, 3.0)] * n_m9
                + [(-1.0, 1.0)] * n_f_tot)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for off_mt, rows_t in ((off_m8, env8_rows), (off_m9, env9_rows)):
            for tid, r8_c, rd_w in rows_t:
                cst = r8_c
                for k, val in rd_w.items():
                    fk = int(k2f[k])
                    if fk >= 0:
                        ri.append(rs); cj.append(off_w + fk); vl.append(val)
                    else:
                        cst += val * float(loc_w0[k])
                ri.append(rs); cj.append(off_mt + tid); vl.append(-1.0); rb.append(-cst); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            cst = 0.0
            ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
            for k_h, mult in h23_terms:
                fk = int(k2f[k_h])
                if fk >= 0:
                    ri.append(rs); cj.append(off_w + fk); vl.append(float(mult))
                else:
                    cst += float(mult) * float(loc_w0[k_h])
            rb.append(CAP_5G - cst); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        fixed_ks = np.flatnonzero(k2f < 0).astype(np.int32)
        b0_eff = b0_all + (S_all[:, fixed_ks] @ loc_w0[fixed_ks])
        S_free = S_all[:, free_ks].tocsr()

        # Seed active shells + active FC
        v0 = (S_all @ loc_w0) + b0_all + sh_seams[:, -1]
        act_sh = set(np.argsort(-v0)[:5000].tolist())
        act_fc = set(range(0, FC_all.shape[0], 3))
        res = None; idx_a = np.array([], dtype=np.int32)
        for rnd in range(10):
            idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
            idx_fc = np.array(sorted(act_fc), dtype=np.int32); nfc = len(idx_fc)
            Sa = S_free[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); sma = sh_seams[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                               (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                                np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                              shape=(na, nvars))
            FCa = FC_all[idx_fc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                          b_ub=np.concatenate([-b0_eff[idx_a], b_fc_all[idx_fc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 5e-5})
            if res.x is None:
                res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                              b_ub=np.concatenate([-b0_eff[idx_a], b_fc_all[idx_fc], b_core]),
                              A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                              method="highs", options={"presolve": True})
            if res.x is None:
                print(f"  [{name:30s}] Kf={Kf:4d} INFEASIBLE ({res.message}) [{time.time()-ts:.1f}s]", flush=True)
                return 999.0
            w_f = res.x[:Kf]; f_v = res.x[off_f:off_f + n_f_tot]; a_v = res.x[off_al:off_al + M]; z_v = float(res.x[off_z])
            v_sh = (S_free @ w_f) + (F_all @ f_v) + b0_eff + (sh_seams @ a_v) - z_v
            v_fc = (FC_all @ f_v) - b_fc_all
            nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act_sh], dtype=np.int32)
            nfc_new = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
            if len(nsh) == 0 and len(nfc_new) == 0:
                break
            act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3500]].tolist())
            act_fc.update(nfc_new[np.argsort(-v_fc[nfc_new])[:4500]].tolist())
        by_d = Counter()
        if res is not None and res.ineqlin is not None and res.ineqlin.marginals is not None and z_v > 1e-5:
            ym = -res.ineqlin.marginals[:len(idx_a)]
            for pos, ii in enumerate(idx_a):
                if ym[pos] > 1e-6: by_d[sh_meta[int(ii)][0]] += float(ym[pos])
        print(f"  [{name:30s}] Kf={Kf:4d} z_pure={z_v:+.6f} na={len(idx_a):5d} |f|={np.abs(f_v).max():.3f} "
              f"by_d={ {d: round(v,3) for d,v in sorted(by_d.items())} } [{time.time()-ts:.1f}s]", flush=True)
        return z_v

    print("\n=== EXACT 2-RING-IMMUNE PERTURBATION LADDER ON ALL 75,798 SHELLS ===", flush=True)
    m_1r = (loc_tier == 0) | loc_is_h23
    test_mask("L0_PURE_1RING_LOCK_HBW0", m_1r, free_nu8_1r=False)
    test_mask("L0b_PURE_1RING_FREE_NU8", m_1r, free_nu8_1r=True)
    test_mask("L1_1RING_PLUS_272_HBW0", m_1r | loc_is_w0nz, free_nu8_1r=False)
    test_mask("L2_L1_PLUS_BB_TIER1", m_1r | loc_is_w0nz | ((loc_tier == 1) & (~loc_hitsH)), free_nu8_1r=False)
    test_mask("L3_L1_PLUS_ALL_TIER1", m_1r | loc_is_w0nz | (loc_tier == 1), free_nu8_1r=False)
    print(f"\nDone diag_31 in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
