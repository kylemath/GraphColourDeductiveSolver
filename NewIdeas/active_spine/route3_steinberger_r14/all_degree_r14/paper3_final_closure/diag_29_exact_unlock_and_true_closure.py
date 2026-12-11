#!/usr/bin/env python3
"""
Diagnostic 29 (~3-4 min):
  `diag_28` revealed the EXACT primal-dual sensitivities of the `z_pure = +0.000482` (`+0.000517` in 9B)
  barrier on all 144,190 shells:
    - `m8_b upper bound` dual     = 0.00000 (ZERO!)
    - `loc_broad upper` dual      = 0.00000 (ZERO!)
    - `fg5 <= CAP_5G` dual        = 0.08557 (tiny!)
    - `NONNEG_BH w >= 0` dual     = 1.79551 (HUGE! max = 0.05717!)
    - `locked nu = 8` dual        = 2.45681 (HUGE!)

  Here we immediately test FOUR surgical, zero-oscillation unlocks across ALL 144,190 shells (`9B` crowns,
  hard `CAP_5G = 0.59950`, hard `m8_b`, `K = 8,927`, `32 EPs`):
    (U1) `1RING_NEG_BH`: Keep `w >= 0` on ALL 2-ring (`t1, t2`) `B -> H` rules (ZERO `u8/u9` aux vars!
         ZERO 2-ring negative cancellation on `H`!), allow signed ONLY on pure 1-ring (`t0` + `H23`) `B -> H`!
    (U2) `NONNEG_NU8`: Keep `NONNEG_BH` (`w >= 0` on ALL `B -> H`), unlock `nu = 8` to `[0, 1.5]` (NON-NEGATIVE!
         ZERO negative `env8` bypass — `d = 8` can only send OUT `>= 0` charge!).
    (U3) `BOTH_U1_U2`: `1RING_NEG_BH` + `NONNEG_NU8` (STILL ZERO `u8/u9` aux vars! STILL ZERO 2-ring `H` oscillation!).
    (U4) `SIGNED_BH_LOCK8`: Full signed `B -> H` (with `u8/u9`), keeping `locked nu = 8` (`m8_b`, `CAP_5G = 0.59950`).
    (U5) Also check `U1` with `w >= -0.05` on `t1` `B -> H` ONLY if `U1..U4` don't already hit `0.000000`!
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
from test_crown12_8BB_on_T3 import load_crown12_8BB
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB

CAP_5G = 0.59950


def main():
    t0 = time.time()
    db = np.load(P3 / "v5_dual_barrier.npz")
    supp_pos = np.flatnonzero(db["y_sh"] > 0.0).astype(np.int32)
    st = pickle.load(open(P3 / "paper3_v5_nonneg_cg_state.pkl", "rb"))
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]
    sh_seams = np.array(st["shell_seams"], dtype=np.float64)
    ns = len(sh_rows); M = sh_seams.shape[1]

    c6_id, _, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    nf_9B = n_c9 + n_cb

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
    loc_tier = tier_f[active_ks]; loc_nu8 = is_nu8_f[active_ks]
    loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]; loc_hitsH = (loc_h8 | loc_h9)
    loc_is_h23 = np.arange(K) >= K_nb
    loc_br = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) for k in active_ks])

    # Inspect nu=8 rules in our basis!
    print(f"nu=8 rules in K={K}: total={int(loc_nu8.sum())}, hits9={int((loc_nu8 & loc_h9).sum())}, !hits9={int((loc_nu8 & (~loc_h9)).sum())}, "
          f"w0!=0={int((loc_nu8 & (np.abs(loc_w0)>1e-9)).sum())}", flush=True)

    envs_base = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    M0_base = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = envs_base[td]
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0_base[td] = (tid_f, np.minimum(m0, CAP_5G if td == 9 else 10.0))

    envs_s = {}; envs_n = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_b[:K_nb], loc_u[:K_nb], rsst8_plain)
        # Note: in `build_cell_coupled_3g_envelope`, `kind=="w"` are `t0` (1-ring 3-gram) rules, `kind=="u"` are `t1/t2` (2-ring) rules!
        assert all(loc_tier[ek[iv]] >= 1 for iv in range(len(ek))), "Expected all ek to be tier >= 1!"
        seen_s = {}; seen_n = {}
        for tid, r8_c, rd in rows:
            sig_s = (tid, tuple(sorted(rd.items())))
            if sig_s not in seen_s or r8_c > seen_s[sig_s]: seen_s[sig_s] = r8_c
            rd_w = {}
            for (kind, iv), val in rd.items():
                kk = ek[iv] if kind == "u" else iv
                rd_w[kk] = rd_w.get(kk, 0.0) + val
            sig_n = (tid, tuple(sorted(rd_w.items())))
            if sig_n not in seen_n or r8_c > seen_n[sig_n]: seen_n[sig_n] = r8_c
        envs_s[td] = (ek, tg, tid_m, [(tid, r8_c, dict(t)) for (tid, t), r8_c in seen_s.items()])
        envs_n[td] = (tg, tid_m, [(tid, r8_c, dict(t)) for (tid, t), r8_c in seen_n.items()])
    ek8, tg8, tid8_m, env8_s = envs_s[8]; ek9, tg9, tid9_m, env9_s = envs_s[9]
    _, _, env8_n = envs_n[8]; _, _, env9_n = envs_n[9]
    fg_list, _, fg_rows = build_exact_5g_h23_coupling(loc_u, K_nb, tid9_m)

    m8_b = np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8])
    for i, tg in enumerate(tg8):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_b[i] = max(m8_b[i], 0.24)
        elif tg[1] <= 7 and min(tg[0], tg[2]) >= 8: m8_b[i] = max(m8_b[i], 0.50)

    ip_fc = [0]; ix_fc = []; dt_fc = []; rb_fc = []
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    FC_9B = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), nf_9B))
    b_fc_9B = np.array(rb_fc)

    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    for idx in range(ns):
        for k, v in sh_rows[idx][0].items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[idx].items():
            if cid >= n_c8: fix.append(cid - n_c8); fdt.append(float(mult))
        fip.append(len(fix))
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(ns, K))
    F_9B = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(ns, nf_9B))
    b0_all = np.array([r[1] for r in sh_rows], dtype=np.float64)

    def run_u(name: str, bh_mode="nonneg", nu8_mode="locked"):
        """
        bh_mode: "nonneg" (all hitsH >= 0), "1ring_neg" (t0 & H23 signed, t1 & t2 >= 0 -> ZERO u8/u9!), "signed" (full signed with u8/u9)
        nu8_mode: "locked" (v4/v5 lock), "nonneg" (nu8 !hits9 in [0, 1.5], nu8 hits9 in [0, max(0,w0)]), "free_t01" (nu8 t0/t1 in [0, 1.5])
        """
        ts = time.time()
        use_u = (bh_mode == "signed")
        off_w = 0; off_al = K; off_z = K + M
        if not use_u:
            off_m8 = off_z + 1; off_m9 = off_m8 + len(tg8)
        else:
            off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8); off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
        off_f = off_m9 + len(tg9); nvars = off_f + nf_9B
        c = np.zeros(nvars); c[off_z] = 1.0

        bnds = []
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_nu8[k]:
                if loc_h9[k]:
                    lo, hi = 0.0, max(0.0, w0)
                elif nu8_mode == "locked":
                    lo, hi = w0, w0
                elif nu8_mode == "nonneg":
                    lo, hi = 0.0, max(w0, 1.5)
                else:
                    lo, hi = (0.0, max(w0, 1.5)) if loc_tier[k] <= 1 else (w0, w0)
            elif loc_hitsH[k]:
                hi = min(w0, w0 + 2.8) if loc_br[k] else (w0 + 2.8)
                if bh_mode == "nonneg":
                    lo = 0.0
                elif bh_mode == "1ring_neg":
                    lo = (w0 - 2.8) if (loc_tier[k] == 0 or loc_is_h23[k]) else 0.0
                else:
                    lo = w0 - 2.8
            else:
                lo, hi = w0 - 2.8, w0 + 2.8
            bnds.append((lo, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        if not use_u:
            bnds += [(-2.0, float(m8_b[i])) for i in range(len(tg8))] + [(-2.0, 3.0)] * len(tg9)
        else:
            bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_b[i])) for i in range(len(tg8))]
            bnds += [(0.0, None)] * len(ek9) + [(-2.0, 3.0)] * len(tg9)
        bnds += [(-0.80, 0.80)] * nf_9B

        ri = []; cj = []; vl = []; rb = []; rs = 0
        if not use_u:
            for off_mt, rows_t in ((off_m8, env8_n), (off_m9, env9_n)):
                for tid, r8_c, rd_w in rows_t:
                    for k, val in rd_w.items(): ri.append(rs); cj.append(off_w + k); vl.append(val)
                    ri.append(rs); cj.append(off_mt + tid); vl.append(-1.0); rb.append(-r8_c); rs += 1
        else:
            for ek_t, off_ut, off_mt, rows_t in ((ek8, off_u8, off_m8, env8_s), (ek9, off_u9, off_m9, env9_s)):
                for i, k in enumerate(ek_t):
                    ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
                for tid, r8_c, rd in rows_t:
                    for (kind, iv), val in rd.items():
                        ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                    ri.append(rs); cj.append(off_mt + tid); vl.append(-1.0); rb.append(-r8_c); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
            for k_h, mult in h23_terms: ri.append(rs); cj.append(off_w + k_h); vl.append(float(mult))
            rb.append(CAP_5G); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        FCa = FC_9B.tocoo()
        A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(FC_9B.shape[0], nvars))
        act_sh = set(supp_pos.tolist())
        for rnd in range(8):
            idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
            Sa = S_all[idx_a].tocoo(); Fa = F_9B[idx_a].tocoo(); sma = sh_seams[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                               (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                                np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                              shape=(na, nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                          b_ub=np.concatenate([-b0_all[idx_a], b_fc_9B, b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 3e-5})
            if not res.success and res.x is None:
                res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                              b_ub=np.concatenate([-b0_all[idx_a], b_fc_9B, b_core]),
                              A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                              method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 5e-4})
            w_v = res.x[:K]; f_v = res.x[off_f:off_f + nf_9B]; a_v = res.x[off_al:off_al + M]; z_v = float(res.x[off_z])
            v_sh = S_all @ w_v + F_9B @ f_v + b0_all + sh_seams @ a_v - z_v
            nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 1e-4) if int(i) not in act_sh], dtype=np.int32)
            if len(nsh) <= 5: break
            act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3500]].tolist())
        print(f"  [{name:24s}] z_pure={z_v:+.6f} na={na} |f|={np.abs(f_v).max():.3f} [{time.time()-ts:.1f}s]", flush=True)
        return z_v

    print("\n=== TESTING 4 SURGICAL UNLOCKS ON ALL 144,190 SHELLS ===", flush=True)
    z1 = run_u("U1_1RING_NEG_BH", bh_mode="1ring_neg", nu8_mode="locked")
    z2 = run_u("U2_NONNEG_NU8", bh_mode="nonneg", nu8_mode="nonneg")
    z3 = run_u("U3_1RING_NEG_AND_NN_NU8", bh_mode="1ring_neg", nu8_mode="nonneg")
    if min(z1, z2, z3) > 1e-5:
        run_u("U4_SIGNED_BH_LOCK8", bh_mode="signed", nu8_mode="locked")
    print(f"\nDone diag_29 in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
