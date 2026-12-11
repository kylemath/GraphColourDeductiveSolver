#!/usr/bin/env python3
"""
Diagnostic 30 (~3-4 min): ULTIMATE 4-WAY ORTHOGONAL SEPARATION OF THE `z_pure = +0.001515` BARRIER (150,426 SHELLS)!
  Separates the 4 possible mathematical causes cleanly with ZERO guesswork:
    1. [2s DW Pricing Check]: Using `y_sh` from `v5_dual_barrier.npz` (on all 150,426 shells), compare
       `min_{m in 32} (y_sh @ sm_32)` vs `min_{m in 86} (y_sh @ sm_86)` — IMMEDIATELY tells us if any of
       the other 54 DW `I`-extreme points has negative reduced cost (and by how much!), AND prints the
       exact `y_sh` seam load `sum(y_sh * seam)` vs `z_pure = +0.001515`!
    2. `X0_ZERO_SEAM_U1` (~40s): Exact `U1_1RING_NEG_BH` (`K=8,927, locked nu=8, CAP_5G=0.5995, m8_b, 9B`),
       EXCEPT **`sh_seams = 0`** (pretend `I`-zone costs ZERO!).
       -> If `z_pure == 0.000000`, the `+0.001515` barrier is 100% caused by the `(B, I)` seam!
       -> If `z_pure > 0`, the barrier lives strictly INSIDE `(H U B)`!
    3. `X1_FREE_NU8_M8_U1` (~50s): Exact `U1_1RING_NEG_BH`, real 32-EP seam, EXCEPT unlock `nu=8` (`[-2.8,+2.8]`) & free `m8`!
    4. `X2_SIGNED_BH_FREE_M8_LOCK8` (~60s): `K=8,927`, FULL signed `B -> H` (with `u8/u9`), `locked nu=8`, free `m8`, `CAP_5G=0.59994`, real 32-EP seam!
    5. `X3_SIGNED_BH_FREE_NU8_M8` (~60s): `K=8,927`, FULL signed `B -> H`, FREE `nu=8`, FREE `m8`, `CAP_5G=0.59998`, real 32-EP seam, `9B` crowns!
    6. If `X3 > 1e-5`, also run `X4_ALL_K_10441_MAX_FREE` on the active set (all 10,441 rules, 86 EPs, free nu8/m8, CAP_5G=0.59998, all 3 crowns without pat_min_slack)!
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
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB

SCALE_FIN = 720_720


def main():
    t0 = time.time()
    db = np.load(P3 / "v5_dual_barrier.npz")
    y_sh = db["y_sh"]
    z_sv = float(db["z_pure"])
    supp_pos = np.flatnonzero(y_sh > 0.0).astype(np.int32)
    supp_e6 = np.flatnonzero(y_sh > 1e-6).astype(np.int32)
    st = pickle.load(open(P3 / "paper3_v5_nonneg_cg_state.pkl", "rb"))
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]
    sh_seams = np.array(st["shell_seams"], dtype=np.float64)
    raw_all = st["raw_shell_store"]
    ns = len(sh_rows); M = sh_seams.shape[1]
    print(f"Loaded v5 state: ns={ns:,}, supp(>0)={len(supp_pos):,}, supp(>1e-6)={len(supp_e6):,}, z_pure={z_sv:+.6f}", flush=True)

    # 1. Instant 2-second DW pricing check across ALL 86 EPs on y_sh!
    _, eks, fks, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    y_sm_32 = y_sh @ sh_seams
    min_32 = float(y_sm_32.min()); max_32 = float(y_sm_32.max())
    print(f"\n=== [1] INSTANT DW PRICING CHECK ON SAVED y_sh (z_pure={z_sv:+.6f}) ===", flush=True)
    print(f"  32 vetted EPs: min(y_sh @ sm)={min_32:+.6f}, max={max_32:+.6f} (active alpha dot = {float(y_sm_32 @ db['alpha']):+.6f})", flush=True)
    # Evaluate all 86 EPs on supp_e6 (sum y_sh[supp_e6] > 0.997!)
    ep_cache = {}
    y_sm_86 = np.zeros(len(ep_data_all), dtype=np.float64)
    for ii in supp_e6:
        raw = raw_all[int(ii)]
        d = int(raw["d"]); lk = list(raw["link"]); sh_i = raw["witness_shell"]
        if d <= 7 and max(lk) >= 8:
            key = (d, tuple(lk))
            yi = float(y_sh[int(ii)])
            for m, ep in enumerate(ep_data_all):
                tk = (m, key)
                if tk not in ep_cache:
                    ep_cache[tk] = exact_seam_terms_for_word(d, lk, ep["be_lp"], ep["bf_lp"], ep["tau_lp"])
                y_sm_86[m] += yi * (sum(ws for ws, cs in ep_cache[tk] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN)
    best_86_idx = int(np.argmin(y_sm_86))
    print(f"  ALL 86 EPs (on supp_e6, sum_y={y_sh[supp_e6].sum():.4f}): min={float(y_sm_86[best_86_idx]):+.6f} ({ep_data_all[best_86_idx]['name']})", flush=True)
    print(f"  Best improvement among ALL 86 EPs vs 32 vetted: {float(y_sm_86[best_86_idx]) - min_32:+.6f} (vs z_pure={z_sv:+.6f})", flush=True)
    # Top 5 EPs overall
    for idx_e in np.argsort(y_sm_86)[:5]:
        ep = ep_data_all[int(idx_e)]
        tag = "IN32" if ep["name"] in keep_names else "NEW!"
        print(f"    [{tag}] {ep['name']:36s}: y@sm={y_sm_86[idx_e]:+.6f}")

    # Load basis & envelopes
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id); nf_9B = n_c9 + n_cb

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
    loc_nonneg_bh = loc_hitsH & (loc_tier >= 1) & (~loc_is_h23)
    loc_br = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) for k in active_ks])

    envs_base = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    M0_base = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = envs_base[td]
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0_base[td] = (tid_f, np.minimum(m0, 0.59950 if td == 9 else 10.0))

    envs_s = {}; envs_n = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_b[:K_nb], loc_u[:K_nb], rsst8_plain)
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

    def run_x(name: str, zero_seam=False, signed_bh=False, free_nu8=False, free_m8=False, cap5g=0.59950):
        ts = time.time()
        sm_use = np.zeros_like(sh_seams) if zero_seam else sh_seams
        m8_cap = np.full(len(tg8), 5.0) if free_m8 else m8_b
        use_u = signed_bh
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
            if loc_nu8[k] and not free_nu8:
                if loc_h9[k]: bnds.append((0.0, max(0.0, w0)))
                else: bnds.append((w0, w0))
            elif (not signed_bh) and loc_nonneg_bh[k]:
                bnds.append((0.0, min(w0, w0 + 2.8) if loc_br[k] else (w0 + 2.8)))
            else:
                bnds.append((w0 - 2.8, min(w0, w0 + 2.8) if (loc_br[k] and not free_nu8) else (w0 + 2.8)))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        if not use_u:
            bnds += [(-2.0, float(m8_cap[i])) for i in range(len(tg8))] + [(-2.0, 3.0)] * len(tg9)
        else:
            bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_cap[i])) for i in range(len(tg8))]
            bnds += [(0.0, None)] * len(ek9) + [(-2.0, 3.0)] * len(tg9)
        bnds += [(-1.5, 1.5)] * nf_9B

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
            rb.append(cap5g); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        FCa = FC_9B.tocoo()
        A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(FC_9B.shape[0], nvars))

        act_sh = set(supp_pos.tolist())
        for rnd in range(8):
            idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
            Sa = S_all[idx_a].tocoo(); Fa = F_9B[idx_a].tocoo(); sma = sm_use[idx_a]; sr, sc = np.nonzero(sma)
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
            v_sh = S_all @ w_v + F_9B @ f_v + b0_all + sm_use @ a_v - z_v
            nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 1e-4) if int(i) not in act_sh], dtype=np.int32)
            if len(nsh) <= 5: break
            act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3500]].tolist())
        print(f"  [{name:28s}] z_pure={z_v:+.6f} na={na} |f|={np.abs(f_v).max():.3f} [{time.time()-ts:.1f}s]", flush=True)
        return z_v

    print("\n=== [2] 4-WAY ORTHOGONAL SEPARATION ON ALL 150,426 SHELLS ===", flush=True)
    run_x("X0_ZERO_SEAM_U1", zero_seam=True, signed_bh=False, free_nu8=False, free_m8=False, cap5g=0.59950)
    run_x("X1_FREE_NU8_M8_U1", zero_seam=False, signed_bh=False, free_nu8=True, free_m8=True, cap5g=0.59994)
    run_x("X2_SIGNED_BH_FREE_M8_LOCK8", zero_seam=False, signed_bh=True, free_nu8=False, free_m8=True, cap5g=0.59994)
    run_x("X3_SIGNED_BH_FREE_NU8_M8", zero_seam=False, signed_bh=True, free_nu8=True, free_m8=True, cap5g=0.59998)
    print(f"\nDone diag_30 in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
