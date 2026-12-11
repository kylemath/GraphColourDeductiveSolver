#!/usr/bin/env python3
"""
Diagnostic 13 (~90 seconds):
  In `diag_12`, ALL `K = 10,441` hit `z_pure = +0.000000` EVEN WITH ALL `4,212` `5`-free `d = 8`
  and ALL `14,911` `5`-free `d = 9` cyclic bounds enforced statically (while `K_t2` hit `+0.071774`
  on `[5,6,6,8,6,6]` + `[6,6,7,6,6,8]` vs `[6^8]`)!

  Here we pinpoint the EXACT minimal bridge that drops `+0.071774 -> 0.000000` (with ZERO guesswork!):
    1. `K_t2 + bb_hat567` (strictly `(B,B)` edges — ZERO tier-3 touching `H`!)
    2. `K_t2 + bb_hat5_only` (ONLY `hat/fan == (5,5)` inside `bb_hat567` — ZERO 6 vs 7 splits, ZERO tier-3 on `H`!)
    3. `K_t2 + base0_t3` (ONLY the 361 legacy `b8367` tier-3 rules — ZERO `bb_hat567`!)
  For the cleanest `z = 0.000000` winner, immediately run an L1-minimal sparse solve (`10.0 * ||w_t3||_1`)
  to see HOW FEW tier-3 rules are actually needed, print them, AND benchmark in 14-thread C++ `fast_hb_bnb`!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import itertools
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
    build_airtight_hb_basis_8367,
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


def gen_5free_words(d: int):
    seen = set(); out = []
    for w in itertools.product((6, 7, 8, 9), repeat=d):
        if min(w) > 7: continue
        wr = w[::-1]
        cw = min([w[i:] + w[:i] for i in range(d)] + [wr[i:] + wr[:i] for i in range(d)])
        if cw not in seen:
            seen.add(cw); out.append(list(cw))
    return out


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

    b8367, _, _, _ = build_airtight_hb_basis_8367()
    K_8367 = len(b8367)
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
    is_hat5_only = np.zeros(K_full, dtype=bool)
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
                is_hat5_only[k] = all(
                    ((v[1], v[2]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9))) if ck == ".hat"
                    else ((v[2], v[3]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9)))
                    for ck, v in sc[3] if ck in (".hat", ".fan")
                )
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in sc[3]):
            tier_f[k] = 1
    broad_f = (hits_8_f | hits_9_f) & has_hf_f & (~has_sp3_f)
    is_bb_t3 = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3)
    is_base0_t3 = (np.arange(K_full) < K_8367) & (tier_f == 3)
    is_bb_hat5 = is_bb_t3 & is_hat5_only
    print(f"Tier-3 breakdown: bb_t3={int(is_bb_t3.sum())} (hat5_only={int(is_bb_hat5.sum())}), base0_t3={int(is_base0_t3.sum())}", flush=True)

    # 5-free d=8 and d=9 cyclic bounds
    w8_5f = gen_5free_words(8); w9_5f = gen_5free_words(9)
    envs_full = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    tid8_f = envs_full[8][2]; tid9_f = envs_full[9][2]
    d9_3g_rows = list({tuple(sorted(Counter(
        tid9_f[(min(lk[(i - 1) % 9], lk[(i + 1) % 9]), lk[i], max(lk[(i - 1) % 9], lk[(i + 1) % 9]))]
        for i in range(9) if lk[i] <= 8
    ).items())) for lk in w9_5f})

    out8_by_tgt = defaultdict(list)
    for k in range(K_full):
        if is_nu8_f[k] and not has_hf_f[k]:
            rls = unit_rules_full[k]
            lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
            for td in range(max(5, lo), min(9, hi) + 1): out8_by_tgt[td].append((k, rls))
    d8_5f_sigs = set()
    for lk in w8_5f:
        mc = Counter(tid8_f[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))] for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        oc = Counter()
        for i in range(8):
            for k, rls in out8_by_tgt.get(min(9, lk[i]), ()):
                for rl in rls:
                    rf = fit(True, i, rl)
                    if rf is not None and len(rf[1]) == 0: oc[k] += 1
        fc = corner_c6_ids_for_word(8, lk, c6_id)
        d8_5f_sigs.add((tuple(sorted(mc.items())), tuple(sorted(oc.items())), tuple(sorted(fc.items()))))
    d8_5f_rows = list(d8_5f_sigs)

    with open(EXP / "step2v_v4_state.pkl", "rb") as f:
        v4 = pickle.load(f)
    sh_rows_v4 = v4["shell_rows"]; sh_seams_v4 = np.array(v4["shell_seams"], dtype=np.float64)
    raw_v4 = v4["raw_shell_store"]
    b_only_idx = [i for i in range(len(sh_rows_v4)) if int(raw_v4[i]["d"]) <= 7]
    fc_cache = {}; sh_fcnts_v4 = []
    for raw in raw_v4:
        key = (int(raw["d"]), tuple(int(x) for x in raw["link"]))
        if key not in fc_cache:
            d, lk_t = key; lk = list(lk_t); cnt = Counter()
            for cid, m in corner_c6_ids_for_word(d, lk, c6_id).items(): cnt[cid] += m
            if d <= 7:
                for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): cnt[n_c8 + cid] += m
                for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): cnt[n_c8 + n_c9 + cid] += m
            fc_cache[key] = cnt
        sh_fcnts_v4.append(fc_cache[key])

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
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)

    def run_subset(label, free_mask, lam_l1=0.0, t3_penalty=10.0):
        ts = time.time()
        active_ks = np.flatnonzero(free_mask).tolist()
        g2l = {k: i for i, k in enumerate(active_ks)}
        K_loc = len(active_ks)
        loc_tier = tier_f[active_ks]
        loc_w0 = np.array([float(hb_w0[k]) if tier_f[k] <= 1 else 0.0 for k in active_ks], dtype=np.float64)

        env_u_map = {}; env_rows_loc = {}
        for td in (8, 9):
            ek_t, tg_t, _, rows_t = envs_full[td]
            act_u = [i for i, k in enumerate(ek_t) if k in g2l]
            umap = {i: j for j, i in enumerate(act_u)}
            env_u_map[td] = (act_u, umap)
            seen = {}
            for tid, r8_c, rd in rows_t:
                terms = []
                for (kind, iv), val in rd.items():
                    if kind == "w":
                        if iv in g2l: terms.append(("w", g2l[iv], val))
                    else:
                        if iv in umap: terms.append(("u", umap[iv], val))
                sig = (tid, tuple(sorted(terms)))
                if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
            env_rows_loc[td] = [(tid, r8_c, terms) for (tid, terms), r8_c in seen.items()]

        off_w = 0; off_al = K_loc; off_z = K_loc + M; cur = off_z + 1
        off_u8 = cur; cur += len(env_u_map[8][0]); off_m8 = cur; cur += len(envs_full[8][1])
        off_u9 = cur; cur += len(env_u_map[9][0]); off_m9 = cur; cur += len(envs_full[9][1])
        off_f = cur; cur += n_f_tot
        if lam_l1 > 0:
            off_tw = cur; cur += K_loc
            off_tf = cur; cur += n_f_tot
        nvars = cur

        c = np.zeros(nvars); c[off_z] = 1.0 if lam_l1 == 0 else 1000.0
        if lam_l1 > 0:
            t_mult = np.array([1.0, 2.0, 8.0, t3_penalty / lam_l1])[loc_tier]
            c[off_tw:off_tw + K_loc] = lam_l1 * t_mult
            c[off_tf:off_tf + n_f_tot] = lam_l1 * 0.5

        bnds = []
        for i_l, k in enumerate(active_ks):
            w0 = float(loc_w0[i_l])
            if is_nu8_f[k] and has_hf_f[k]:
                bnds.append((0.0, 0.0))
            else:
                hi = min(w0, w0 + 1.8) if broad_f[k] else (w0 + 1.8)
                bnds.append((w0 - 1.8, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(env_u_map[8][0]) + [(-2.0, 2.5)] * len(envs_full[8][1])
        bnds += [(0.0, None)] * len(env_u_map[9][0]) + [(-2.0, CAP_5G)] * len(envs_full[9][1])
        bnds += [(-0.8, 0.8)] * n_f_tot
        if lam_l1 > 0: bnds += [(0.0, None)] * (K_loc + n_f_tot)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for td, off_ut, off_mt in ((8, off_u8, off_m8), (9, off_u9, off_m9)):
            ek_t = envs_full[td][0]
            for j_loc, i_orig in enumerate(env_u_map[td][0]):
                ri.extend([rs, rs]); cj.extend([off_w + g2l[ek_t[i_orig]], off_ut + j_loc]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, terms in env_rows_loc[td]:
                for kind, iv, val in terms:
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        if lam_l1 > 0:
            idx_k = np.arange(K_loc, dtype=np.int32); idx_f = np.arange(n_f_tot, dtype=np.int32)
            r0 = rs
            r_w = np.concatenate([np.repeat(r0 + idx_k, 2), np.repeat(r0 + K_loc + idx_k, 2)])
            c_w = np.concatenate([np.column_stack([off_w + idx_k, off_tw + idx_k]).ravel(),
                                  np.column_stack([off_w + idx_k, off_tw + idx_k]).ravel()])
            v_w = np.concatenate([np.tile([1.0, -1.0], K_loc), np.tile([-1.0, -1.0], K_loc)])
            b_w = np.concatenate([loc_w0, -loc_w0])
            r1 = r0 + 2 * K_loc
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

        p_ri = []; p_cj = []; p_vl = []; p_rb = []; r_p = 0
        marg = 0.00015 if lam_l1 > 0 else 0.0
        for idx in b_only_idx:
            rd, b0 = sh_rows_v4[idx]
            for k, v in rd.items():
                if k in g2l: p_ri.append(r_p); p_cj.append(off_w + g2l[k]); p_vl.append(v)
            sm = sh_seams_v4[idx]
            for m in np.flatnonzero(sm): p_ri.append(r_p); p_cj.append(off_al + int(m)); p_vl.append(float(sm[m]))
            for cid, mult in sh_fcnts_v4[idx].items(): p_ri.append(r_p); p_cj.append(off_f + cid); p_vl.append(float(mult))
            p_ri.append(r_p); p_cj.append(off_z); p_vl.append(-1.0); p_rb.append(-float(b0) - marg); r_p += 1
        for mc, oc, fc in d8_5f_rows:
            for tid, mult in mc: p_ri.append(r_p); p_cj.append(off_m8 + tid); p_vl.append(float(mult))
            for k, mult in oc:
                if k in g2l: p_ri.append(r_p); p_cj.append(off_w + g2l[k]); p_vl.append(-float(mult))
            for cid, mult in fc: p_ri.append(r_p); p_cj.append(off_f + cid); p_vl.append(float(mult))
            p_ri.append(r_p); p_cj.append(off_z); p_vl.append(-1.0); p_rb.append(2.0 - marg); r_p += 1
        for mc in d9_3g_rows:
            for tid, mult in mc: p_ri.append(r_p); p_cj.append(off_m9 + tid); p_vl.append(float(mult))
            p_ri.append(r_p); p_cj.append(off_z); p_vl.append(-1.0); p_rb.append(3.0 - marg); r_p += 1

        A_pool = csr_matrix((np.array(p_vl), (np.array(p_ri, dtype=np.int32), np.array(p_cj, dtype=np.int32))), shape=(r_p, nvars))
        b_pool = np.array(p_rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        n_sh_part = len(b_only_idx)
        act_p = set(range(0, n_sh_part, max(1, n_sh_part // 5000)))
        act_p.update(range(n_sh_part, r_p, max(1, (r_p - n_sh_part) // 2500)))
        act_fc = set(range(0, len(rb_fc), 12))
        x = None; z_v = 1.0
        for rnd in range(12):
            tr = time.time()
            ia = np.array(sorted(act_p), dtype=np.int32); ifc = np.array(sorted(act_fc), dtype=np.int32)
            FCa = FC_all[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars))
            A_ub = sp_vstack([A_pool[ia].tocsc(), A_fc, A_core], format="csc")
            b_ub = np.concatenate([b_pool[ia], b_fc_all[ifc], b_core])
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-6})
            if not res.success:
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ds")
            assert res.success, res.message
            x = res.x; z_v = float(x[off_z])
            vp = (A_pool @ x) - b_pool; vf = (FC_all @ x[off_f:off_f + n_f_tot]) - b_fc_all
            new_p = np.array([int(i) for i in np.flatnonzero(vp > 5e-5) if int(i) not in act_p], dtype=np.int32)
            new_f = np.array([int(i) for i in np.flatnonzero(vf > 5e-5) if int(i) not in act_fc], dtype=np.int32)
            print(f"  [{label}] r={rnd:2d} na={len(ia):5d} nfc={len(ifc):5d} z={z_v:+.6f} mv=({float(vp.max()):.4f},{float(vf.max()):.4f}) +({len(new_p)},{len(new_f)}) [{time.time()-tr:.1f}s]", flush=True)
            if (len(new_p) == 0 and len(new_f) == 0) or z_v > 0.08:
                break
            if len(new_p) > 0: act_p.update(new_p[np.argsort(-vp[new_p])[:3500]].tolist())
            if len(new_f) > 0: act_fc.update(new_f[np.argsort(-vf[new_f])[:3000]].tolist())
        w_l = x[off_w:off_w + K_loc]
        t3_nz = [(abs(float(w_l[i])), float(w_l[i]), active_ks[i]) for i in range(K_loc) if loc_tier[i] == 3 and abs(w_l[i]) > 1e-4]
        t3_nz.sort(reverse=True)
        print(f"==> [{label}] FINAL z={z_v:+.6f}, K={K_loc}, nnz_t3={len(t3_nz)}, L1_t3={sum(a for a,_,_ in t3_nz):.3f} [{time.time()-ts:.1f}s]", flush=True)
        if lam_l1 > 0 and z_v < 1e-4:
            print(f"    TOP 25 SURGICAL TIER-3 RULES USED (out of {len(t3_nz)}):")
            for _, wv, kg in t3_nz[:25]:
                print(f"      w[{kg:5d}]={wv:+.4f}  sc={hb_basis[kg]}")
        return z_v, x, active_ks, (off_w, off_al, off_f)

    m_t2 = tier_f <= 2
    z_h5, _, _, _ = run_subset("1. K_t2 + bb_hat5_only (0 6v7, 0 H-t3)", m_t2 | is_bb_hat5, lam_l1=0.0)
    if z_h5 < 1e-4:
        run_subset("1S. SPARSE K_t2 + bb_hat5_only (L1_t3=5.0)", m_t2 | is_bb_hat5, lam_l1=0.02, t3_penalty=5.0)
    else:
        z_bb, _, _, _ = run_subset("2. K_t2 + ALL bb_t3 (0 H-t3)", m_t2 | is_bb_t3, lam_l1=0.0)
        if z_bb < 1e-4:
            run_subset("2S. SPARSE K_t2 + ALL bb_t3 (L1_t3=5.0)", m_t2 | is_bb_t3, lam_l1=0.02, t3_penalty=5.0)
        else:
            run_subset("3. K_t2 + base0_t3 (0 bb_t3)", m_t2 | is_base0_t3, lam_l1=0.0)
            run_subset("4S. SPARSE ALL K_base (L1_t3=5.0)", np.arange(K_full) < K_base, lam_l1=0.02, t3_penalty=5.0)
    print(f"All done in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
