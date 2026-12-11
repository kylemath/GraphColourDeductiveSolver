#!/usr/bin/env python3
"""
Diagnostic 26 (~3 min): KILL THE 2-RING WHACK-A-MOLE ONCE AND FOR ALL!
  `task-4474` revealed WHY `open_w` stalled at `12,235` (`d8=3196, d9=4070, d10=935, d5..7=4020`):
    - `O1.I1` activated `5,230` nonzero rules (`t2=1,381`, `t3=444`, plus `~2,500` `t1` `B -> H` rules)
      with `dl1 = 69.5` and `|f| = 0.000` (didn't even use crowns!) — creating infinite 2-ring shell oscillation!
    - By contrast, `hb_w0` closes ALL `37,450 / 37,450` `d = 8..14` words with `0` open using ONLY `240` `B -> H` rules!

  Here we test FOUR surgical anti-whackamole bases across ALL 137,957 saved shells (with `CAP_5G = 0.5995`,
  exact `m8_b`, and `9B` -> `all` crowns):
    (C1) `PURE_1RING_H`: `B -> H` restricted ONLY to `tier == 0` (3-gram) + `H23` (5-gram) + `hb_w0`'s nonzero
         `B -> H` rules (ALL ~3,000 new 2-ring-peeking `B -> H` rules LOCKED to 0!); `B -> B` keeps full `K_nb`.
    (C2) `NONNEG_BH`: Full `K = 8,927`, EXCEPT `w[k] >= 0` (monotone non-negative!) on all `B -> H` rules!
    (C3) `ZERO_NEW_T23`: Lock ALL `t2` and `t3` (`.hat`/`.fan`) rules to `hb_w0` EVERYWHERE (ONLY `tier <= 1` + `H23`)!
    (C4) `CLEAN_BOTH`: BOTH `PURE_1RING_H` (`B -> H` has ZERO new 2-ring rules!) AND `ZERO_NEW_T23` (`B -> B` has ZERO
         new `.hat`/`.fan` rules!) + 3 pure-1-ring face-crowns (`8BB + 9BB + BBB`)!
    (C5) `PURE_1RING_H_NONNEG`: `C1` + `w[k] >= 0` on all `B -> H` rules!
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
    st = pickle.load(open(P3 / "paper3_v4_locked8_state.pkl", "rb"))
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]
    sh_seams = np.array(st["shell_seams"], dtype=np.float64)
    d_all = np.array([m[0] for m in st["shell_meta"]], dtype=np.int32)
    ns = len(sh_rows)
    w_prev = st["w_prev"]; alpha_prev = st["alpha_prev"]
    saved_sh = set(st.get("active_sh_set", []))
    saved_fc = set(st["active_fc_set"])
    print(f"Loaded state: ns={ns:,}, saved_sh={len(saved_sh):,}, saved_fc={len(saved_fc):,}", flush=True)

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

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
    loc_b = [hb_basis[k] for k in active_ks]; loc_u = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]
    loc_nu8 = is_nu8_f[active_ks]; loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]
    loc_hitsH = (loc_h8 | loc_h9)
    loc_is_h23 = np.arange(K) >= K_nb
    loc_br = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) for k in active_ks])

    print(f"Basis breakdown (K={K}):")
    print(f"  hitsH total={int(loc_hitsH.sum())}, hitsH & t0={int((loc_hitsH & (loc_tier==0) & (~loc_is_h23)).sum())}, "
          f"H23={int(loc_is_h23.sum())}, hitsH & w0!=0={int((loc_hitsH & (np.abs(loc_w0)>1e-9)).sum())}")
    print(f"  B->B (!hitsH & !nu8): t0={int(((~loc_hitsH)&(~loc_nu8)&(loc_tier==0)).sum())}, "
          f"t1={int(((~loc_hitsH)&(~loc_nu8)&(loc_tier==1)).sum())}, "
          f"t2={int(((~loc_hitsH)&(~loc_nu8)&(loc_tier==2)).sum())}, "
          f"t3={int(((~loc_hitsH)&(~loc_nu8)&(loc_tier==3)).sum())}", flush=True)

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
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_b[:K_nb], loc_u[:K_nb], rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    ek8, tg8, tid8_m, env8_rows = envs[8]; ek9, tg9, tid9_m, env9_rows = envs[9]
    fg_list, _, fg_rows = build_exact_5g_h23_coupling(loc_u, K_nb, tid9_m)

    m8_b = np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8])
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
    n_alive_8bb = len(alive_8bb)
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
    FC_9B = FC_all[n_alive_8bb:n_alive_fc, n_c8:].tocsr()
    b_fc_9B = b_fc_all[n_alive_8bb:n_alive_fc]

    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    for idx in range(ns):
        for k, v in sh_rows[idx][0].items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[idx].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(ns, K))
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(ns, n_f_tot))
    F_9B = F_all[:, n_c8:].tocsr()
    b0_all = np.array([r[1] for r in sh_rows], dtype=np.float64)
    M = sh_seams.shape[1]

    # Prebuild core rows (CAP_5G ONLY on 5-grams!)
    def test_basis(name: str, pure_1ring_H=False, nonneg_BH=False, zero_new_t23=False, crown_mode="9B"):
        ts = time.time()
        nf = (n_c9 + n_cb) if crown_mode == "9B" else n_f_tot
        F_u = F_9B if crown_mode == "9B" else F_all
        FC_u = FC_9B if crown_mode == "9B" else FC_all
        b_fc_u = b_fc_9B if crown_mode == "9B" else b_fc_all

        off_w = 0; off_al = K; off_z = K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8); off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
        off_f = off_m9 + len(tg9); nvars = off_f + nf
        c = np.zeros(nvars); c[off_z] = 1.0

        bnds = []
        n_free_w = 0
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_nu8[k] and not loc_h9[k]:
                lo, hi = w0, w0
            elif loc_nu8[k] and loc_h9[k]:
                lo, hi = 0.0, max(0.0, w0)
            else:
                locked = False
                if pure_1ring_H and loc_hitsH[k] and (not loc_is_h23[k]) and loc_tier[k] >= 1 and abs(w0) < 1e-9:
                    locked = True
                if zero_new_t23 and (not loc_is_h23[k]) and loc_tier[k] >= 2 and abs(w0) < 1e-9:
                    locked = True
                if locked:
                    lo, hi = w0, w0
                else:
                    lo = w0 - 2.8
                    hi = min(w0, w0 + 2.8) if loc_br[k] else (w0 + 2.8)
                    if nonneg_BH and loc_hitsH[k]:
                        lo = max(0.0, lo) if w0 >= -1e-9 else min(0.0, w0)
            if hi > lo + 1e-9: n_free_w += 1
            bnds.append((lo, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_b[i])) for i in range(len(tg8))]
        bnds += [(0.0, None)] * len(ek9) + [(-2.0, 3.0)] * len(tg9)
        bnds += [(-0.8, 0.8)] * nf

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for ek_t, off_ut, off_mt, rows_t in ((ek8, off_u8, off_m8, env8_rows), (ek9, off_u9, off_m9, env9_rows)):
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
            for k_h, mult in h23_terms:
                ri.append(rs); cj.append(off_w + k_h); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0)
            rb.append(CAP_5G); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        v0 = S_all @ w_prev + b0_all + sh_seams @ alpha_prev
        act_sh = set(saved_sh) if saved_sh else set(np.argsort(-v0)[:7000].tolist())
        act_sh.update(np.argsort(-v0)[:3500].tolist())
        act_fc = set(range(FC_9B.shape[0])) if crown_mode == "9B" else set(saved_fc)

        z_v = 1.0
        for rnd in range(8):
            idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
            ifc = np.array(sorted(act_fc), dtype=np.int32); nfc = len(ifc)
            Sa = S_all[idx_a].tocoo(); Fa = F_u[idx_a].tocoo(); sma = sh_seams[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                               (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                                np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                              shape=(na, nvars))
            FCa = FC_u[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                          b_ub=np.concatenate([-b0_all[idx_a], b_fc_u[ifc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 5e-5})
            if not res.success and res.x is None:
                res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                              b_ub=np.concatenate([-b0_all[idx_a], b_fc_u[ifc], b_core]),
                              A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                              method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 5e-4})
            w_v = res.x[:K]; f_v = res.x[off_f:off_f + nf]; a_v = res.x[off_al:off_al + M]; z_v = float(res.x[off_z])
            v_sh = S_all @ w_v + F_u @ f_v + b0_all + sh_seams @ a_v - z_v
            nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 2e-4) if int(i) not in act_sh], dtype=np.int32)
            if crown_mode == "all":
                v_fc = FC_u @ f_v - b_fc_u
                nfc_n = np.array([int(i) for i in np.flatnonzero(v_fc > 2e-4) if int(i) not in act_fc], dtype=np.int32)
            else:
                nfc_n = np.empty(0, dtype=np.int32)
            if len(nsh) <= 20 and len(nfc_n) == 0:
                break
            if len(nsh) > 0: act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3500]].tolist())
            if len(nfc_n) > 0: act_fc.update(nfc_n[np.argsort(-v_fc[nfc_n])[:3500]].tolist())
            if z_v > 0.005: break
        print(f"  [{name:26s}] free_w={n_free_w:4d} cr={crown_mode:3s} na={na:5d} z_pure={z_v:+.6f} |f|={np.abs(f_v).max():.3f} [{time.time()-ts:.1f}s]", flush=True)
        return z_v

    print("\n=== TESTING 5 ANTI-WHACKAMOLE CLEAN BASES ON ALL 137,957 SHELLS ===", flush=True)
    z1 = test_basis("C1_PURE_1RING_H_9B", pure_1ring_H=True, crown_mode="9B")
    z2 = test_basis("C2_NONNEG_BH_9B", nonneg_BH=True, crown_mode="9B")
    z3 = test_basis("C3_ZERO_NEW_T23_9B", zero_new_t23=True, crown_mode="9B")
    z4 = test_basis("C4_CLEAN_BOTH_9B", pure_1ring_H=True, zero_new_t23=True, crown_mode="9B")
    z5 = test_basis("C5_1RING_H_NONNEG_9B", pure_1ring_H=True, nonneg_BH=True, crown_mode="9B")
    if z1 > 1e-4:
        test_basis("C1_PURE_1RING_H_all", pure_1ring_H=True, crown_mode="all")
    if z3 > 1e-4:
        test_basis("C3_ZERO_NEW_T23_all", zero_new_t23=True, crown_mode="all")
    if z4 > 1e-4:
        test_basis("C4_CLEAN_BOTH_all", pure_1ring_H=True, zero_new_t23=True, crown_mode="all")
    print(f"\nDone diag_26 in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
