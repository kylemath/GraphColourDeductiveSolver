#!/usr/bin/env python3
"""
Diagnostic 23 (~45s):
  `solve_paper3_final_v4_locked8.py` hit a razor-thin `z_pure = +0.000052` Farkas dual barrier on
  112,425 shells with `supp = 1,740` shells (`sum(y_sh) = 0.5220` -> **`0.4780` (48% of the dual!)**
  is sitting directly on our hard static `env8`/`env9`/`fg_tight9` caps!).

  Because the dual support has ONLY `1,740` shells, every exact ablation takes ~3-5 seconds!
  Here we:
    1. Reproduce `z_pure = +0.000052` on the `1,740` support shells and dump BOTH:
       - Top 12 binding shells (`d`, `link`, `y_sh`), AND
       - Top 20 binding `env8` / `env9` / `fg_tight9` triples (`y_core` totaling `0.4780`!)
    2. Test 6 surgical knobs in ~3s each on those `1,740` support shells:
       (K1) Exact baseline (`z = +0.000052`),
       (K2) `CAP_5G = 0.59998` (still strictly `< 0.60000` for `d >= 15`!),
       (K3) Soften `fg_tight9` -> `CAP_5G` (keeping ONLY `d >= 15` hard cap!),
       (K4) Soften `m8_b` -> free `M_8 <= 1.0` (letting exact `d = 8` B&B shells guard `d = 8`!),
       (K5) Expand `ep_data` from `32` -> ALL `86` EPs,
       (K6) Expand `K = 8,927` -> `ALL K = 10,441` (with baseline `m8_b + fg_tight9`)!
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
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB

SCALE_FIN = 720_720
CAP_5G = 0.59992


def main():
    t0 = time.time()
    db = np.load(P3 / "v4_dual_barrier.npz")
    supp_idx = db["supp_idx"].astype(np.int32)
    y_sh_saved = db["y_sh"]
    print(f"Loaded v4_dual_barrier.npz: z_pure={float(db['z_pure']):+.6f}, len(supp_idx)={len(supp_idx)}, sum(y_sh)={float(y_sh_saved[supp_idx].sum()):.4f}", flush=True)

    st = pickle.load(open(P3 / "paper3_v4_locked8_state.pkl", "rb"))
    raw_all = st["raw_shell_store"]
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]; sh_seams = np.array(st["shell_seams"], dtype=np.float64)
    print("\nTop 15 support shells from saved Farkas dual:")
    order = supp_idx[np.argsort(-y_sh_saved[supp_idx])]
    for ii in order[:15]:
        raw = raw_all[int(ii)]
        print(f"  y={y_sh_saved[ii]:.5f} d={raw['d']} link={raw['link']} 2r={dict(sorted(Counter(raw['witness_shell'].values()).items()))}")

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    _, eks, fks, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data_32 = [ep for ep in ep_data_all if ep["name"] in keep_names]
    print(f"EPs: 32 vetted vs {len(ep_data_all)} total", flush=True)

    b8367, _, _, _ = build_airtight_hb_basis_8367()
    K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
    K_full = len(hb_basis)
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
    active_ks_8927 = active_nb + active_h23
    K_nb_8927 = len(active_nb)

    # Prebuild M0_base
    envs_base = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    M0_base = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = envs_base[td]
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0_base[td] = (tid_f, np.minimum(m0, CAP_5G if td == 9 else 10.0))

    # Build F_supp once
    n_s = len(supp_idx)
    fip = [0]; fix = []; fdt = []; b0_s = np.empty(n_s)
    for pos, ii in enumerate(supp_idx):
        for cid, mult in sh_fcnts[int(ii)].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_s[pos] = sh_rows[int(ii)][1]
    F_s = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(n_s, n_f_tot))

    # Build FC_all using m8_b
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    ek8_f, tg8_f, tid8_f, _ = envs_base[8]
    m8_b_f = M0_base[8][1].copy()
    for i, tg in enumerate(tg8_f):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_b_f[i] = max(m8_b_f[i], 0.24)
    out8_fixed_f = [k for k in range(K_base) if is_nu8_f[k] and not hits_9_f[k] and not has_hf_f[k] and abs(float(hb_w0[k])) > 1e-9]
    pat_min_slack = {}
    for lk in w8_all:
        inc = sum(float(m8_b_f[tid8_f[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        out_v = sum(float(hb_w0[k]) for k in out8_fixed_f for i in range(8) for rl in unit_rules_full[k] if fit(True, i, rl) is not None)
        q_stat = -2.0 + inc - out_v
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
    for sig, sl in pat_min_slack.items():
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(sl)
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)

    # Prebuild S_s for K=8927 (straight from sh_rows!) and for K=10441 (re-vectorized on 1,740 support shells!)
    ip8 = [0]; ix8 = []; dt8 = []
    for ii in supp_idx:
        for k, v in sh_rows[int(ii)][0].items(): ix8.append(k); dt8.append(v)
        ip8.append(len(ix8))
    S_s_8927 = csr_matrix((np.array(dt8), np.array(ix8, dtype=np.int32), np.array(ip8, dtype=np.int32)), shape=(n_s, len(active_ks_8927)))
    sm_s_32 = sh_seams[supp_idx]

    # Prebuild 86-EP seams for the 1,740 support shells
    ep_term_cache = {}
    sm_s_86 = np.zeros((n_s, len(ep_data_all)), dtype=np.float64)
    for pos, ii in enumerate(supp_idx):
        raw = raw_all[int(ii)]
        d = int(raw["d"]); lk = list(raw["link"]); sh_i = raw["witness_shell"]
        if d <= 7 and max(lk) >= 8:
            key = (d, tuple(lk))
            for m, ep in enumerate(ep_data_all):
                tkey = (m, key)
                if tkey not in ep_term_cache:
                    ep_term_cache[tkey] = exact_seam_terms_for_word(d, lk, ep["be_lp"], ep["bf_lp"], ep["tau_lp"])
                sm_s_86[pos, m] = sum(ws for ws, cs in ep_term_cache[tkey] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN

    # Prebuild S_s for ALL K=10441 on the 1,740 support shells
    by_nt = defaultdict(list)
    for k_f, rls in enumerate(unit_rules_full):
        nu = rls[0][0]; lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, lo), min(9, hi) + 1): by_nt[(nu, td)].append((k_f, rls))
    b_cache = {}
    ip10 = [0]; ix10 = []; dt10 = []
    for ii in supp_idx:
        raw = raw_all[int(ii)]
        d = int(raw["d"]); lk = list(raw["link"]); lk_t = tuple(lk); sh_i = raw["witness_shell"]
        if (d, lk_t) not in b_cache:
            fit = gfp._make_sym_fitter(d, lk); ba = []
            if d <= 8:
                for i in range(d):
                    for col, rls in by_nt.get((d, min(9, lk[i])), ()):
                        for rl in rls:
                            rs = fit(True, i, rl)
                            if rs is not None: ba.append((col, -1.0, rs[1]))
            for i in range(d):
                if lk[i] <= 8:
                    for col, rls in by_nt.get((lk[i], min(9, d)), ()):
                        for rl in rls:
                            rs = fit(False, i, rl)
                            if rs is not None: ba.append((col, +1.0, rs[1]))
            b_cache[(d, lk_t)] = ba
        rd = {}
        for col, sgn, cnds in b_cache[(d, lk_t)]:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                v = rd.get(col, 0.0) + sgn
                if v == 0.0: rd.pop(col, None)
                else: rd[col] = v
        for k, v in rd.items(): ix10.append(k); dt10.append(v)
        ip10.append(len(ix10))
    S_s_10441 = csr_matrix((np.array(dt10), np.array(ix10, dtype=np.int32), np.array(ip10, dtype=np.int32)), shape=(n_s, K_full))

    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }

    def run_knob(name: str, use_all_k=False, cap5g=CAP_5G, free_fg=False, free_m8=False, use_86_ep=False, dump_dual=False):
        tr = time.time()
        aks = list(range(K_full)) if use_all_k else active_ks_8927
        k_nb = K_base if use_all_k else K_nb_8927
        K = len(aks)
        S_s = S_s_10441 if use_all_k else S_s_8927
        sm_s = sm_s_86 if use_86_ep else sm_s_32
        M = sm_s.shape[1]
        loc_b = [hb_basis[k] for k in aks]; loc_u = [unit_rules_full[k] for k in aks]
        loc_nu8 = is_nu8_f[aks]; loc_h9 = hits_9_f[aks]
        loc_br = (hits_8_f | hits_9_f)[aks] & has_hf_f[aks] & (~has_sp3_f[aks])
        loc_w0 = np.array([float(hb_w0[k]) for k in aks])

        envs = {}
        for td in (8, 9):
            ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_b[:k_nb], loc_u[:k_nb], rsst8_plain)
            seen = {}
            for tid, r8_c, rd in rows:
                sig = (tid, tuple(sorted(rd.items())))
                if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
            envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
        ek8, tg8, tid8_m, env8_rows = envs[8]; ek9, tg9, tid9_m, env9_rows = envs[9]
        fg_list, _, fg_rows = build_exact_5g_h23_coupling(loc_u, k_nb, tid9_m)

        m8_cap = np.full(len(tg8), 1.5) if free_m8 else np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8])
        if not free_m8:
            for i, tg in enumerate(tg8):
                if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_cap[i] = max(m8_cap[i], 0.24)
        fg_cap = np.full(len(fg_rows), cap5g) if free_fg else np.array([
            min(cap5g, max(float(M0_base[9][1][M0_base[9][0][tg9[tid]]]), _tight9.get(tg9[tid], float(M0_base[9][1][M0_base[9][0][tg9[tid]]]) + 0.02)))
            for tid, _ in fg_rows
        ])

        off_w = 0; off_al = K; off_z = K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8); off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
        off_f = off_m9 + len(tg9); nvars = off_f + n_f_tot
        c = np.zeros(nvars); c[off_z] = 1.0
        bnds = []
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_nu8[k] and not loc_h9[k]: bnds.append((w0, w0))
            elif loc_nu8[k] and loc_h9[k]: bnds.append((0.0, max(0.0, w0)))
            else: bnds.append((w0 - 2.8, min(w0, w0 + 2.8) if loc_br[k] else (w0 + 2.8)))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_cap[i])) for i in range(len(tg8))]
        bnds += [(0.0, None)] * len(ek9) + [(-2.0, 3.0)] * len(tg9)
        bnds += [(-0.8, 0.8)] * n_f_tot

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
            rb.append(float(fg_cap[fid])); rmeta.append(("fg5", (tg9[tid], fg_list[fid]))); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        Sa = S_s.tocoo(); Fa = F_s.tocoo(); sr, sc = np.nonzero(sm_s)
        A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sm_s[sr, sc], np.full(n_s, -1.0)]),
                           (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(n_s, dtype=np.int32)]),
                            np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(n_s, off_z, dtype=np.int32)]))),
                          shape=(n_s, nvars))
        act_fc = set(range(0, len(rb_fc), max(1, len(rb_fc) // 4500)))
        for rnd in range(8):
            ifc = np.array(sorted(act_fc), dtype=np.int32)
            FCa = FC_all[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"), b_ub=np.concatenate([-b0_s, b_fc_all[ifc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-6})
            if not res.success:
                res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"), b_ub=np.concatenate([-b0_s, b_fc_all[ifc], b_core]),
                              A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-6})
            f_v = res.x[off_f:off_f + n_f_tot]; z_v = float(res.x[off_z])
            v_fc = (FC_all @ f_v) - b_fc_all
            nfc = np.array([int(i) for i in np.flatnonzero(v_fc > 1e-5) if int(i) not in act_fc], dtype=np.int32)
            if len(nfc) == 0: break
            act_fc.update(nfc[np.argsort(-v_fc[nfc])[:3500]].tolist())
        print(f"  [{name:22s}] z_pure={z_v:+.6f} |f|={np.abs(f_v).max():.3f} nfc={len(ifc)} [{time.time()-tr:.1f}s]", flush=True)
        if dump_dual and res.ineqlin is not None and res.ineqlin.marginals is not None:
            y = -res.ineqlin.marginals
            y_sh = y[:n_s]; y_fc = y[n_s:n_s + len(ifc)]; y_core = y[n_s + len(ifc):]
            print(f"    Dual mass: y_sh={y_sh.sum():.4f}, y_fc={y_fc.sum():.4f}, y_core={y_core.sum():.4f}", flush=True)
            by_tag = defaultdict(float)
            for idx_c in np.flatnonzero(y_core > 1e-4):
                tag, info = rmeta[int(idx_c)]
                if tag == "fg5": by_tag[("fg5_tg9", info[0])] += float(y_core[idx_c])
                elif tag in ("env8", "env9"): by_tag[(tag, info)] += float(y_core[idx_c])
            print("    Top 15 binding envelope triples:")
            for (tag, tg), yv in sorted(by_tag.items(), key=lambda x: -x[1])[:15]:
                print(f"      {tag:8s} {str(tg):12s}: y={yv:.4f}")
        return z_v

    print("\n=== RUNNING 6 SURGICAL KNOBS ON THE 1,740 DUAL SUPPORT SHELLS ===", flush=True)
    run_knob("K1_baseline", dump_dual=True)
    run_knob("K2_cap5g_059998", cap5g=0.59998)
    run_knob("K3_free_fg_to_CAP5G", free_fg=True)
    run_knob("K4_free_m8", free_m8=True)
    run_knob("K5_all_86_EPs", use_86_ep=True)
    run_knob("K6_ALL_K_10441", use_all_k=True)
    print(f"\nDone diag_23 in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
