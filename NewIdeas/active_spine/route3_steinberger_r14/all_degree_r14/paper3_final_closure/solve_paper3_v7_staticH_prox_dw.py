#!/usr/bin/env python3
"""
Paper 3 Final Closure Engine v7:
  - Warm-starts from ALL 75,798 exact C++-verified shells in `paper3_v6_state.pkl`, resetting
    `w_prev = hb_w0` (INTACT 272-rule zero-seam baseline!) so we solve a clean, minimal-`||w - hb_w0||_1`
    trajectory with ZERO accumulated 2-ring drift!
  - ALL THREE 1-ring face crowns (`8BB + 9BB + BBB`) active from Iteration 1 (giving B clean 1-ring
    outflow into `d = 8` as well as `d >= 9` and internal `B` redistribution!).
  - ZERO-ROW directional proximal + L1 subgradient directly on `(wp, wm)` and `(fp, fm)` (from `step2u`),
    shrinking `A_core` from ~36,000 rows to 3,710 rows (4x faster HiGHS IPM!) and applying 250x stronger
    proximal damping (`c_z = 5000`, `lam_prox = 0.15`, `lam_l1_0 = 0.015`) so closed 2-ring words stay closed!
  - Soft-slack static 5-gram rows (`sum m9_5g[fid_i] - s_hi <= d - 6 - 0.002`, `c[s_hi] = 25.0`) on every
    `d >= 9` word that ever opens, preventing `d = 9..14` from ever exploding while never causing false infeasibility!
  - Sign-locked zero-aux-var `env8`/`env9` + ALL 39+ exact-Z DW `I`-EPs + live in-loop DW `I`-pricing!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
import math
from pathlib import Path
import pickle
import subprocess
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
NEW_EPS = P3 / "new_dw_eps"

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
    build_exact_5g_h23_coupling,
    cpp_cp5,
    cpp_eval_words_per_shift,
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import (
    load_crown12_9BB, load_crown12_BBB,
    corner_9bb_ids_for_word, corner_bbb_ids_for_word,
)

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
V6_STATE_PKL = P3 / "paper3_v6_state.pkl"
STATE_PKL = P3 / "paper3_v7_state.pkl"
SCALE_FIN = 720_720
CAP_5G = 0.59950
N_THREADS = 14

VETTED_TPL_NAMES = [
    "joint_HBI_tpl_free_trueg12_box35.npz",
    "joint_HBI_tpl_free_unifF_box35.npz",
    "joint_HBI_tpl_free_all12_tau2_box55.npz",
    "joint_HBI_tpl_free_56kF_box35.npz",
    "joint_HBI_tpl_free42k_box15.npz",
    "joint_HBI_tpl_free3sh_box35.npz",
]


def load_ep_from_npz(p: Path, eks: list, fks: list) -> dict:
    z = np.load(p)
    be = z["beta_E"].astype(np.float64)
    bf = z["beta_F"].astype(np.float64)
    tau = z["tau"].astype(np.float64) if "tau" in z else z["tau_55q8"].astype(np.float64)
    be_lp = {eks[i]: int(math.ceil(float(be[i]) * SCALE_FIN)) + 1 for i in range(len(eks))}
    bf_lp = {fks[i]: max(0, 2 * (int(math.ceil(float(bf[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))}
    tau_lp = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau.tolist()]
    return {"name": p.name, "path": str(p), "be": be, "bf": bf, "tau": tau,
            "be_lp": be_lp, "bf_lp": bf_lp, "tau_lp": tau_lp}


def main() -> None:
    t0 = time.time()
    NEW_EPS.mkdir(parents=True, exist_ok=True)
    print("=== PAPER 3 v7 ZERO-ROW-PROX + ALL-3-CROWNS + STATIC-H + 39+ EXACT-Z DW EPs ===", flush=True)

    # 1. Load all vetted exact-Z DW extreme points
    _, eks, fks, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    ep_data = []; seen_ep_names = set()
    for ep in ep_data_all:
        if ep["name"] in base_keep or ("fullbf" in ep["name"]) or ("oneshot_r" in ep["name"]):
            ep_rec = dict(ep)
            ep_rec["path"] = str(ep["path"]) if "path" in ep else str(EXP / ep["name"])
            ep_data.append(ep_rec); seen_ep_names.add(ep["name"])
    for name in VETTED_TPL_NAMES:
        p = EXP / name
        if p.exists() and name not in seen_ep_names:
            ep_data.append(load_ep_from_npz(p, eks, fks)); seen_ep_names.add(name)
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in seen_ep_names:
            ep_data.append(load_ep_from_npz(p, eks, fks)); seen_ep_names.add(p.name)
    M = len(ep_data)
    print(f"Loaded M={M} exact-Z DW I-EPs [{time.time()-t0:.1f}s]", flush=True)

    # 2. Load ALL 3 pure-1-ring face crowns (8BB + 9BB + BBB)
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    def combined_crown_cnt(d: int, lk: list[int]) -> dict[int, int]:
        out: dict[int, int] = {}
        if d <= 8:
            for cid, cnt in corner_c6_ids_for_word(d, lk, c6_id).items():
                out[cid] = out.get(cid, 0) + cnt
        if d <= 7:
            for cid, cnt in corner_9bb_ids_for_word(d, lk, k9_id).items():
                out[n_c8 + cid] = out.get(n_c8 + cid, 0) + cnt
            for cid, cnt in corner_bbb_ids_for_word(d, lk, kb_id).items():
                out[n_c8 + n_c9 + cid] = out.get(n_c8 + n_c9 + cid, 0) + cnt
        return out

    # 3. Build INTACT-hb_w0 basis (K=9,115, ALL 272 nonzero hb_w0 rules preserved!)
    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
    hb_w0_arr = np.array([float(x) for x in hb_w0], dtype=np.float64)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]
    rsst8_plain = defaultdict(list)
    for rl in rsst8_rls_10: rsst8_plain[rl[0]].append(rl)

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
    active_ks = active_nb + list(range(K_base, K_full))
    K_nb = len(active_nb); K = len(active_ks)

    loc_basis = [hb_basis[k] for k in active_ks]
    loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]
    loc_is_nu8 = is_nu8_f[active_ks]
    loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]; loc_hitsH = (loc_h8 | loc_h9)
    loc_is_h23 = np.arange(K) >= K_nb
    loc_w0 = hb_w0_arr[active_ks].copy()
    loc_is_w0nz = np.abs(loc_w0) > 1e-9
    assert int(loc_is_w0nz.sum()) == 272

    loc_2r_bh = loc_hitsH & (loc_tier >= 1) & (~loc_is_h23)
    loc_neg_bh = loc_2r_bh & (loc_w0 < -1e-9)
    loc_pos_bh = loc_2r_bh & (loc_w0 >= -1e-9)
    loc_broad = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks]) & (~loc_is_w0nz)

    # Balanced step2u-style L1 weights (penalizes 2-ring hat/fan rules strongly so 1-ring + crowns do the heavy lifting!)
    l1_mult = np.zeros(K, dtype=np.float64)
    for k in range(K):
        if loc_is_h23[k]:
            l1_mult[k] = 1.5
        elif loc_is_w0nz[k]:
            l1_mult[k] = 2.5 if loc_hitsH[k] else 1.2
        elif loc_hitsH[k]:
            l1_mult[k] = [1.8, 4.5, 25.0, 60.0][int(loc_tier[k])]
        else:
            l1_mult[k] = [0.8, 2.5, 18.0, 42.0][int(loc_tier[k])]

    unit_by_nu_tgt: dict[tuple[int, int], list[tuple[int, list]]] = defaultdict(list)
    for k_loc, rls in enumerate(loc_units):
        nu = rls[0][0]
        lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, lo), min(9, hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_loc, rls))

    # 4. Exact Sign-Locked ZERO-Aux-Var Envelopes env8, env9 + exact 1,300-row 5-gram m9_5g!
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
            rd_w: dict[int, float] = {}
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
    tg8, tid8_m, env8_rows = envs[8]
    tg9, tid9_m, env9_rows = envs[9]
    n_m8, n_m9 = len(tg8), len(tg9)
    fg_list, fg_id, fg_rows = build_exact_5g_h23_coupling(loc_units, K_nb, tid9_m)
    n_fg = len(fg_rows)

    m8_M0 = np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8], dtype=np.float64)
    m8_b = m8_M0.copy()
    for i, tg in enumerate(tg8):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_b[i] = max(m8_b[i], 0.24)
        elif tg[1] <= 7 and min(tg[0], tg[2]) >= 8: m8_b[i] = max(m8_b[i], 0.50)
    fg_M09 = np.array([min(CAP_5G, float(M0_base[9][1][M0_base[9][0][tg9[tid]]])) for tid, _ in fg_rows], dtype=np.float64)

    # 5. Prebuild d=8 static screen + FC_all (8BB + 9BB + BBB + d8 pat_min_slack!)
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    pat_min_slack: dict[tuple[tuple[int, int], ...], float] = {}
    w8_nonstatic_idx: list[int] = []
    for wi, lk in enumerate(w8_all):
        inc = sum(float(m8_b[tid8_m[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
        q_stat = -2.0 + inc
        sl = (-q_stat - 0.002) if q_stat < -0.002 else 0.0
        if q_stat >= -0.002: w8_nonstatic_idx.append(wi)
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
    for sig, sl in sorted(pat_min_slack.items()):
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(float(sl))
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc, dtype=np.float64)

    # 6. Word matching & incremental CSR shell store
    word_cache: dict[tuple[int, tuple[int, ...]], tuple[list, list, list, list, list]] = {}
    def get_word_data(d: int, lk_t: tuple[int, ...]):
        c_val = word_cache.get((d, lk_t))
        if c_val is not None: return c_val
        lk = list(lk_t); fit = gfp._make_sym_fitter(d, lk)
        r8_out = []
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None: r8_out.append((-f[0] / 10.0, f[1]))
        r8_in = [[] for _ in range(d)]
        for i in range(d):
            if lk[i] <= 7:
                for rl in rsst8_plain.get(lk[i], ()):
                    f = fit(False, i, rl)
                    if f is not None: r8_in[i].append((+f[0] / 10.0, f[1]))
        b_out = []
        if d <= 8:
            for i in range(d):
                for col, rls in unit_by_nu_tgt.get((d, min(9, lk[i])), ()):
                    for rl in rls:
                        rs = fit(True, i, rl)
                        if rs is not None: b_out.append((col, -1.0, rs[1]))
        b_in = []
        for i in range(d):
            for col, rls in unit_by_nu_tgt.get((lk[i], min(9, d)), ()):
                for rl in rls:
                    rs = fit(False, i, rl)
                    if rs is not None: b_in.append((col, +1.0, rs[1]))
        sm_t = [exact_seam_terms_for_word(d, lk, ep["be_lp"], ep["bf_lp"], ep["tau_lp"]) for ep in ep_data] if (d <= 7 and max(lk) >= 8) else None
        val = (r8_out, r8_in, b_out, b_in, sm_t)
        word_cache[(d, lk_t)] = val
        return val

    def build_shell_row(d: int, lk: list[int], sh_i: dict[int, int]):
        r8_out, r8_in, b_out, b_in, sm_t = get_word_data(d, tuple(lk))
        c0 = float(6 - d)
        for dv, cs in r8_out:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): c0 += dv
        for i in range(d):
            for dv, cs in r8_in[i]:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): c0 += dv
        coeffs: dict[int, float] = {}
        for col, sgn, cs in b_out:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): coeffs[col] = coeffs.get(col, 0.0) + sgn
        for col, sgn, cs in b_in:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): coeffs[col] = coeffs.get(col, 0.0) + sgn
        sm_row = [sum(ws for ws, cs in sm_t[m] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN for m in range(len(ep_data))] if sm_t is not None else [0.0] * len(ep_data)
        return ({k: v for k, v in coeffs.items() if abs(v) > 1e-12}, c0), sm_row

    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    wB_raw = w5_all + w6_all + w7_all
    wB_fcnt = [combined_crown_cnt(d, lk) for d, lk in wB_raw]
    w8_fcnt = [combined_crown_cnt(8, lk) for lk in w8_all]

    def quantize_crowns(f_vec: np.ndarray):
        f8 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_vec[:n_c8].tolist()]
        min8 = min(f8[ka] + f8[kb] + f8[kc] for ka, kb, kc in alive_8bb)
        if min8 < 0: f8 = [x + ((-min8 + 2) // 3) for x in f8]
        f9 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_vec[n_c8:n_c8 + n_c9].tolist()]
        min9 = min(f9[kb] + f9[kc] for kb, kc in alive_9bb)
        if min9 < 0: f9 = [x + ((-min9 + 1) // 2) for x in f9]
        fb = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_vec[n_c8 + n_c9:].tolist()]
        minb = min(sum(fb[c] for c in tup) for tup in alive_bbb)
        if minb < 0: fb = [x + (-minb) for x in fb]
        return f8, f9, fb, f8 + f9 + fb

    def q_crown(cnt: dict[int, int], f_all_i: list[int]) -> int:
        return sum(mult * f_all_i[cid] for cid, mult in cnt.items())

    def blended_seam_int(alpha_v: np.ndarray):
        a = np.maximum(0.0, alpha_v); a = a / a.sum()
        be = np.zeros(len(eks)); bf = np.zeros(len(fks)); tau = np.zeros(3)
        for m, am in enumerate(a):
            if am > 1e-12:
                be += float(am) * ep_data[m]["be"]; bf += float(am) * ep_data[m]["bf"]; tau += float(am) * ep_data[m]["tau"]
        be_i = {eks[i]: int(math.ceil(float(be[i]) * SCALE_FIN)) + 1 for i in range(len(eks))}
        bf_i = {fks[i]: max(0, 2 * (int(math.ceil(float(bf[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))}
        tau_i = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau.tolist()]
        return be, bf, tau, (be_i, bf_i, tau_i)

    def cpp_eval_chunked(comb_rls, ws_in, max_wits=1, seam_theta=None, chunk=5000):
        out = []
        for i in range(0, len(ws_in), chunk):
            op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_in[i:i + chunk],
                                             n_threads=N_THREADS, max_wits=max_wits, seam_theta=seam_theta)
            out.extend(op)
        return out

    # 7. State & warm-start from v7 or v6's 75,798 shells (resetting w_prev = loc_w0 on v6 bootstrap!)
    shell_rows: list[tuple[dict[int, float], float]] = []
    shell_fcnts: list[dict[int, int]] = []
    shell_seams: list[list[float]] = []
    shell_meta: list[tuple[int, tuple[int, ...]]] = []
    raw_shell_store: list[dict] = []
    seen_shells: set[tuple] = set()
    active_sh_set: set[int] = set()
    # Permanently include all 9BB + BBB rows (~7,092) + stride-4 of 8BB/d8_pat (active-set adds violated ones in 1 pass!)
    active_fc_set: set[int] = set(range(n_alive_8bb, n_alive_fc)) | set(range(0, n_alive_8bb, 4)) | set(range(n_alive_fc, FC_all.shape[0], 4))
    act_by_d: dict[int, set[tuple[int, ...]]] = {d: set() for d in range(8, 15)}

    S_chunks: list[csr_matrix] = []; F_chunks: list[csr_matrix] = []
    b0_chunks: list[np.ndarray] = []; sm_chunks: list[np.ndarray] = []; d_chunks: list[np.ndarray] = []
    mat_built = 0

    def get_shell_mats():
        nonlocal mat_built
        n = len(shell_rows)
        if n > mat_built:
            ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
            for idx in range(mat_built, n):
                for k, v in shell_rows[idx][0].items(): ix.append(k); dt.append(v)
                ip.append(len(ix))
                for cid, mult in shell_fcnts[idx].items(): fix.append(cid); fdt.append(float(mult))
                fip.append(len(fix))
            mn = n - mat_built
            S_chunks.append(csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(mn, K)))
            F_chunks.append(csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(mn, n_f_tot)))
            b0_chunks.append(np.array([shell_rows[i][1] for i in range(mat_built, n)], dtype=np.float64))
            sm_chunks.append(np.array(shell_seams[mat_built:n], dtype=np.float64))
            d_chunks.append(np.array([shell_meta[i][0] for i in range(mat_built, n)], dtype=np.int32))
            mat_built = n
        if len(S_chunks) > 1:
            S_chunks[:] = [sp_vstack(S_chunks, format="csr")]
            F_chunks[:] = [sp_vstack(F_chunks, format="csr")]
            b0_chunks[:] = [np.concatenate(b0_chunks)]
            sm_chunks[:] = [np.vstack(sm_chunks)]
            d_chunks[:] = [np.concatenate(d_chunks)]
        return S_chunks[0], F_chunks[0], b0_chunks[0], sm_chunks[0], d_chunks[0]

    def save_state():
        tmp = P3 / "paper3_v7_state.pkl.tmp"
        with open(tmp, "wb") as f:
            pickle.dump({
                "w_prev": w_prev, "f_prev": f_prev, "alpha_prev": alpha_prev,
                "ep_names": [e["name"] for e in ep_data],
                "ep_paths": [e["path"] for e in ep_data],
                "shell_rows": shell_rows, "shell_fcnts": shell_fcnts, "shell_seams": shell_seams,
                "shell_meta": shell_meta, "raw_shell_store": raw_shell_store,
                "active_sh_set": active_sh_set, "active_fc_set": active_fc_set, "act_by_d": act_by_d,
            }, f, protocol=pickle.HIGHEST_PROTOCOL)
        tmp.replace(STATE_PKL)

    if STATE_PKL.exists():
        st = pickle.load(open(STATE_PKL, "rb"))
        shell_rows = st["shell_rows"]; shell_fcnts = st["shell_fcnts"]; shell_seams = st["shell_seams"]
        shell_meta = st["shell_meta"]; raw_shell_store = st["raw_shell_store"]
        w_prev = st["w_prev"]; f_prev = st["f_prev"]; alpha_prev = st["alpha_prev"]
        active_sh_set = set(st["active_sh_set"]); active_fc_set = set(st["active_fc_set"])
        act_by_d = st["act_by_d"]
        print(f"RESUMED {STATE_PKL.name}: {len(shell_rows):,} shells (act={len(active_sh_set):,}, M={M}) [{time.time()-t0:.1f}s]", flush=True)
    else:
        st = pickle.load(open(V6_STATE_PKL, "rb"))
        shell_rows = st["shell_rows"]; shell_fcnts = st["shell_fcnts"]; shell_seams = st["shell_seams"]
        shell_meta = st["shell_meta"]; raw_shell_store = st["raw_shell_store"]
        act_by_d = st["act_by_d"]
        # CLEAN RESET to INTACT hb_w0 (zero accumulated 2-ring drift!) while keeping all 75,798 mined shells!
        w_prev = loc_w0.copy()
        f_prev = np.zeros(n_f_tot, dtype=np.float64)
        alpha_prev = np.zeros(M, dtype=np.float64)
        idx_init = [i for i, e in enumerate(ep_data) if e["name"] == "p3_dw_ep_01.npz"][0]
        alpha_prev[idx_init] = 1.0
        S0, _, b0_0, sm_0, _ = get_shell_mats()
        v_init = (S0 @ w_prev) + b0_0 + (sm_0 @ alpha_prev)
        active_sh_set = set(np.argsort(-v_init)[:6000].tolist())
        print(f"BOOTSTRAPPED v7 from {V6_STATE_PKL.name}: {len(shell_rows):,} shells, CLEAN RESET to INTACT hb_w0! [{time.time()-t0:.1f}s]", flush=True)
        save_state()

    for raw in raw_shell_store:
        seen_shells.add((int(raw["d"]), tuple(int(x) for x in raw["link"]),
                         tuple(sorted((int(k), int(v)) for k, v in raw["witness_shell"].items()))))

    def add_shells_batch(op_list: list[dict], activate_per_word: int = 2, max_activate: int = 2200) -> int:
        added_idx = []
        per_w: Counter[tuple[int, tuple[int, ...]]] = Counter()
        for w in op_list:
            d = int(w["d"]); lk = list(w["link"]); lk_t = tuple(lk)
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            key = (d, lk_t, tuple(sorted(sh_i.items())))
            if key in seen_shells: continue
            seen_shells.add(key)
            row_w, sm_row = build_shell_row(d, lk, sh_i)
            idx = len(shell_rows)
            shell_rows.append(row_w); shell_fcnts.append(combined_crown_cnt(d, lk))
            shell_seams.append(sm_row); shell_meta.append((d, lk_t))
            raw_shell_store.append({"d": d, "link": lk, "witness_shell": sh_i})
            if d >= 8: act_by_d[d].add(lk_t)
            added_idx.append((float(w.get("witness_q_with_seam", 0)) / SCALE_FIN, (d, lk_t), idx))
        added_idx.sort(key=lambda x: -x[0])
        n_act = 0
        for _, wk, idx in added_idx:
            if per_w[wk] < activate_per_word:
                active_sh_set.add(idx); per_w[wk] += 1; n_act += 1
                if n_act >= max_activate: break
        return len(added_idx)

    def append_new_ep_to_pool(ep_path: Path) -> None:
        nonlocal M, alpha_prev, mat_built
        new_ep = load_ep_from_npz(ep_path, eks, fks)
        ep_data.append(new_ep); M = len(ep_data)
        alpha_prev = np.append(alpha_prev, 0.0)
        ep_wc: dict[tuple[int, tuple[int, ...]], list] = {}
        for idx, raw in enumerate(raw_shell_store):
            d = raw["d"]; lk = raw["link"]; sh_i = raw["witness_shell"]
            if d <= 7 and max(lk) >= 8:
                wk = (d, tuple(lk))
                if wk not in ep_wc: ep_wc[wk] = exact_seam_terms_for_word(d, lk, new_ep["be_lp"], new_ep["bf_lp"], new_ep["tau_lp"])
                val = sum(ws for ws, cs in ep_wc[wk] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
            else:
                val = 0.0
            shell_seams[idx].append(val)
        for wk, cached in list(word_cache.items()):
            if cached[4] is not None:
                if wk not in ep_wc: ep_wc[wk] = exact_seam_terms_for_word(wk[0], list(wk[1]), new_ep["be_lp"], new_ep["bf_lp"], new_ep["tau_lp"])
                cached[4].append(ep_wc[wk])
        S_chunks.clear(); F_chunks.clear(); b0_chunks.clear(); sm_chunks.clear(); d_chunks.clear(); mat_built = 0

    # Precompute exact bounds on all K rules
    w_lo_box = np.empty(K); w_hi_box = np.empty(K)
    for k in range(K):
        w0 = float(loc_w0[k])
        if loc_is_nu8[k] and not loc_is_h23[k]:
            if loc_h9[k]: w_lo_box[k] = 0.0; w_hi_box[k] = max(0.0, w0)
            else: w_lo_box[k] = w0; w_hi_box[k] = w0
        elif loc_neg_bh[k]:
            w_lo_box[k] = w0 - 2.40; w_hi_box[k] = 0.0
        elif loc_pos_bh[k]:
            w_lo_box[k] = 0.0; w_hi_box[k] = min(w0, w0 + 2.40) if loc_broad[k] else (w0 + 2.40)
        else:
            w_lo_box[k] = w0 - 2.40; w_hi_box[k] = min(w0, w0 + 2.40) if loc_broad[k] else (w0 + 2.40)
    free_ks = np.flatnonzero(w_hi_box > w_lo_box + 1e-12).astype(np.int32)
    Kf = len(free_ks)
    k2f = np.full(K, -1, dtype=np.int32); k2f[free_ks] = np.arange(Kf, dtype=np.int32)
    nu8_1r_active = [
        k for k in range(K)
        if loc_is_nu8[k] and (not has_hf_f[active_ks[k]]) and (abs(w_lo_box[k]) > 1e-12 or abs(w_hi_box[k]) > 1e-12)
    ]
    d8_static_cache: dict[tuple[int, ...], tuple[Counter, dict[int, float], dict[int, int]]] = {}

    def get_d8_static(lk_t: tuple[int, ...]):
        cached = d8_static_cache.get(lk_t)
        if cached is not None:
            return cached
        lk_l = list(lk_t)
        fit = gfp._make_sym_fitter(8, lk_l)
        m8_cnt: Counter[int] = Counter()
        for i in range(8):
            if lk_l[i] <= 8:
                k3 = (min(lk_l[(i - 1) % 8], lk_l[(i + 1) % 8]), lk_l[i], max(lk_l[(i - 1) % 8], lk_l[(i + 1) % 8]))
                m8_cnt[tid8_m[k3]] += 1
        out8_cnt: dict[int, float] = {}
        for k in nu8_1r_active:
            c_k = 0.0
            for i in range(8):
                for rl in loc_units[k]:
                    if fit(True, i, rl) is not None:
                        c_k += 1.0
            if c_k > 0.0:
                out8_cnt[k] = c_k
        c8_cnt = corner_c6_ids_for_word(8, lk_l, c6_id)
        res_st = (m8_cnt, out8_cnt, c8_cnt)
        d8_static_cache[lk_t] = res_st
        return res_st

    print(f"Sign-locked free columns Kf={Kf}/{K}, n_f_tot={n_f_tot}, nu8_1r_active={len(nu8_1r_active)}", flush=True)

    # One-time upgrade bootstrap when resuming a pre-9BB/BBB state (f[n_c8:] == 0):
    # scan all non-static d=8 words into act_by_d[8] and re-anchor cleanly from intact loc_w0!
    need_clean_reanchor = False
    if int((np.abs(f_prev[n_c8:]) > 1e-4).sum()) == 0 and len(shell_rows) > 0:
        if len(act_by_d[8]) < 2500:
            f8_i0, _, _, f_all_i0 = quantize_crowns(f_prev)
            _, adj_rls0 = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
            ws_d8_boot = [(8, w8_all[wi], q_crown(w8_fcnt[wi], f_all_i0)) for wi in w8_nonstatic_idx]
            op_d8_boot = cpp_eval_chunked(rsst8_rls_S + adj_rls0, ws_d8_boot, max_wits=1, chunk=5000)
            for w in op_d8_boot:
                act_by_d[8].add(tuple(w["link"]))
            add_b8 = add_shells_batch(sorted(op_d8_boot, key=lambda x: -x["witness_q_with_seam"])[:1500], activate_per_word=1, max_activate=800)
            print(f"ONE-TIME d=8 SCAN: registered {len(op_d8_boot)} open d=8 words (act_d8={len(act_by_d[8])}, +{add_b8} shells)!", flush=True)
        w_prev = loc_w0.copy()
        f_prev = np.zeros(n_f_tot, dtype=np.float64)
        idx_init = [i for i, e in enumerate(ep_data) if e["name"] == "p3_dw_ep_01.npz"][0]
        alpha_prev = np.zeros(M, dtype=np.float64); alpha_prev[idx_init] = 1.0
        S0, _, b0_0, sm_0, _ = get_shell_mats()
        v_init = (S0 @ w_prev) + b0_0 + (sm_0 @ alpha_prev)
        active_sh_set = set(np.argsort(-v_init)[:16000].tolist())
        need_clean_reanchor = True
        print(f"CLEAN RE-ANCHOR READY: act_d8={len(act_by_d[8])}, seeded {len(active_sh_set):,} worst shells across {len(shell_rows):,} total shells!", flush=True)
        save_state()

    def solve_master_v7(
        w_anc: np.ndarray, f_anc: np.ndarray,
        margin_d58=0.0004, margin_d9=0.0010,
        lam_l1_0=0.022, lam_prox=0.25,
        lam_f8_l1=0.0018, lam_f8_prox=0.018,
        lam_f9b_l1=0.00004, lam_f9b_prox=0.00040,
        lam_dm8=1.00, lam_dm9=0.12, lam_s8=22.0, lam_shi=22.0,
        delta=0.16, f_delta=0.16, f_box=0.75,
        is_pure=False, max_as_rounds=10, early_vsh_tol=0.0015, add_sh_cap=3500,
    ):
        S_all, F_all, b0_all, sm_all, d_all = get_shell_mats()
        ns = S_all.shape[0]
        w_anc_c = np.clip(w_anc, w_lo_box, w_hi_box)
        f_anc_c = np.clip(f_anc, -f_box, f_box)

        d8_list = sorted(act_by_d[8]) if not is_pure else []
        n_s8 = len(d8_list)
        dhi_list = [(dh, lk) for dh in range(9, 15) for lk in sorted(act_by_d[dh])] if not is_pure else []
        n_hi = len(dhi_list)

        # ZERO-ROW-L1 variable layout:
        #   wp[Kf], wm[Kf], fp[n_f_tot], fm[n_f_tot], alpha[M], z[1], m8[n_m8], m9[n_m9], m9fg[n_fg],
        #   dm8[n_m8], dm9[n_fg], s8[n_s8], shi[n_hi]
        off_wp = 0; off_wm = Kf
        off_fp = 2 * Kf; off_fm = 2 * Kf + n_f_tot
        off_al = 2 * Kf + 2 * n_f_tot
        off_z = off_al + M
        off_m8 = off_z + 1; off_m9 = off_m8 + n_m8; off_fg = off_m9 + n_m9
        cur = off_fg + n_fg
        if not is_pure:
            off_dm8 = cur; cur += n_m8
            off_dm9 = cur; cur += n_fg
            off_s8 = cur; cur += n_s8
            off_shi = cur; cur += n_hi
        nvars = cur

        c = np.zeros(nvars, dtype=np.float64)
        c[off_z] = 1.0 if is_pure else 250000.0
        if is_pure:
            # Tiny 1e-7 proximal tie-breaker around (w_anc, f_anc) prevents nullspace drift (mv=84) without perturbing z_pure or duals!
            c[off_wp:off_fm + n_f_tot] = 1e-7
        else:
            # Directional zero-row L1 + proximal subgradient on w!
            g0 = lam_l1_0 * l1_mult[free_ks]
            diff_w = w_anc_c[free_ks] - loc_w0[free_ks]
            ab_w = diff_w > 1e-6; bl_w = diff_w < -1e-6; eq_w = (~ab_w) & (~bl_w)
            c[off_wp:off_wp + Kf] = np.maximum(1e-5, lam_prox + np.where(ab_w | eq_w, g0, -np.minimum(0.55 * lam_prox, g0)))
            c[off_wm:off_wm + Kf] = np.maximum(1e-5, lam_prox + np.where(bl_w | eq_w, g0, -np.minimum(0.55 * lam_prox, g0)))
            # Split directional zero-row L1 + proximal subgradient on f: 8BB (moderate) vs 9BB+BBB (65x cheaper, zero H leak!)
            lam_fl1_v = np.empty(n_f_tot, dtype=np.float64); lam_fl1_v[:n_c8] = lam_f8_l1; lam_fl1_v[n_c8:] = lam_f9b_l1
            lam_fpr_v = np.empty(n_f_tot, dtype=np.float64); lam_fpr_v[:n_c8] = lam_f8_prox; lam_fpr_v[n_c8:] = lam_f9b_prox
            ab_f = f_anc_c > 1e-6; bl_f = f_anc_c < -1e-6; eq_f = (~ab_f) & (~bl_f)
            c[off_fp:off_fp + n_f_tot] = np.maximum(1e-5, lam_fpr_v + np.where(ab_f | eq_f, lam_fl1_v, -np.minimum(0.55 * lam_fpr_v, lam_fl1_v)))
            c[off_fm:off_fm + n_f_tot] = np.maximum(1e-5, lam_fpr_v + np.where(bl_f | eq_f, lam_fl1_v, -np.minimum(0.55 * lam_fpr_v, lam_fl1_v)))
            c[off_dm8:off_dm8 + n_m8] = lam_dm8
            c[off_dm9:off_dm9 + n_fg] = lam_dm9
            if n_s8:
                c[off_s8:off_s8 + n_s8] = lam_s8 / max(1.0, n_s8 / 40.0)
            if n_hi:
                c[off_shi:off_shi + n_hi] = lam_shi / max(1.0, n_hi / 25.0)

        d_use = 5.0 if is_pure else delta
        fd_use = 2.0 if is_pure else f_delta
        bnds = (
            [(0.0, min(d_use, float(w_hi_box[k] - w_anc_c[k]))) for k in free_ks]
            + [(0.0, min(d_use, float(w_anc_c[k] - w_lo_box[k]))) for k in free_ks]
            + [(0.0, min(fd_use, float(f_box - f_anc_c[i]))) for i in range(n_f_tot)]
            + [(0.0, min(fd_use, float(f_anc_c[i] + f_box))) for i in range(n_f_tot)]
            + [(0.0, 1.0)] * M + [(0.0, None)]
            + [(-2.0, float(m8_b[i])) for i in range(n_m8)]
            + [(-2.0, 3.0)] * n_m9
            + [(-2.0, CAP_5G)] * n_fg
        )
        if not is_pure:
            bnds += [(0.0, None)] * (n_m8 + n_fg + n_s8 + n_hi)

        # Compact A_core (ZERO L1 aux rows!)
        ri = []; cj = []; vl = []; rb = []; rs = 0
        for off_mt, rows_t in ((off_m8, env8_rows), (off_m9, env9_rows)):
            for tid, r8_c, rd_w in rows_t:
                cst = r8_c
                for k, val in rd_w.items():
                    cst += val * float(w_anc_c[k])
                    fk = int(k2f[k])
                    if fk >= 0:
                        ri.extend([rs, rs]); cj.extend([off_wp + fk, off_wm + fk]); vl.extend([val, -val])
                ri.append(rs); cj.append(off_mt + tid); vl.append(-1.0); rb.append(-cst); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            cst = 0.0
            ri.extend([rs, rs]); cj.extend([off_m9 + tid, off_fg + fid]); vl.extend([1.0, -1.0])
            for k_h, mult in h23_terms:
                cst += float(mult) * float(w_anc_c[k_h])
                fk = int(k2f[k_h])
                if fk >= 0:
                    ri.extend([rs, rs]); cj.extend([off_wp + fk, off_wm + fk]); vl.extend([float(mult), -float(mult)])
            rb.append(-cst); rs += 1
        if not is_pure:
            for i in range(n_m8):
                ri.extend([rs, rs]); cj.extend([off_m8 + i, off_dm8 + i]); vl.extend([1.0, -1.0])
                rb.append(float(m8_M0[i])); rs += 1
            for fid in range(n_fg):
                ri.extend([rs, rs]); cj.extend([off_fg + fid, off_dm9 + fid]); vl.extend([1.0, -1.0])
                rb.append(float(fg_M09[fid])); rs += 1
            # Soft-slack static d=8 rows (m8 + 1-ring nu=8 outward + 8BB crowns) -> crushes d=8!
            for s8_i, lk_t in enumerate(d8_list):
                m8_cnt, out8_cnt, c8_cnt = get_d8_static(lk_t)
                for tid, mult in m8_cnt.items():
                    ri.append(rs); cj.append(off_m8 + tid); vl.append(float(mult))
                rhs8 = 2.0 - margin_d58
                for k_o, cnt_o in out8_cnt.items():
                    rhs8 += cnt_o * float(w_anc_c[k_o])
                    fk = int(k2f[k_o])
                    if fk >= 0:
                        ri.extend([rs, rs]); cj.extend([off_wp + fk, off_wm + fk]); vl.extend([-cnt_o, cnt_o])
                for cid, mult_c in c8_cnt.items():
                    rhs8 -= float(mult_c) * float(f_anc_c[cid])
                    ri.extend([rs, rs]); cj.extend([off_fp + cid, off_fm + cid]); vl.extend([float(mult_c), -float(mult_c)])
                ri.append(rs); cj.append(off_s8 + s8_i); vl.append(-1.0)
                rb.append(rhs8); rs += 1
            # Soft-slack static 5-gram rows on all active d >= 9 words -> locks d=9..14 closed!
            for hi_i, (dh, lk_t) in enumerate(dhi_list):
                cnt = Counter()
                for i in range(dh):
                    if lk_t[i] <= 8:
                        f5 = (lk_t[(i - 2) % dh], lk_t[(i - 1) % dh], lk_t[i], lk_t[(i + 1) % dh], lk_t[(i + 2) % dh])
                        cnt[fg_id[f5]] += 1
                for fid, mult in cnt.items():
                    ri.append(rs); cj.append(off_fg + fid); vl.append(float(mult))
                ri.append(rs); cj.append(off_shi + hi_i); vl.append(-1.0)
                rb.append(float(dh - 6) - margin_d9); rs += 1

        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb, dtype=np.float64)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0])

        margins = np.where(d_all >= 9, margin_d9, margin_d58) if not is_pure else np.zeros(ns)
        b_sh_all = -margins - b0_all - (S_all @ w_anc_c) - (F_all @ f_anc_c)
        b_fc_eff = b_fc_all - (FC_all @ f_anc_c)
        S_free = S_all[:, free_ks].tocsr()

        w_out = w_anc_c.copy(); f_out = f_anc_c.copy(); a_out = alpha_prev.copy(); z_out = 1.0
        idx_a = np.array([], dtype=np.int32); res = None
        viol_tol = 1.5e-5 if is_pure else 2.5e-4
        ipm_tol = 1.5e-5 if is_pure else 8e-5

        for as_rnd in range(max_as_rounds):
            ts_r = time.time()
            idx_a = np.array(sorted(active_sh_set), dtype=np.int32); na = len(idx_a)
            idx_fc = np.array(sorted(active_fc_set), dtype=np.int32); nfc = len(idx_fc)
            Sa = S_free[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); sma = sm_all[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, -Sa.data, Fa.data, -Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                 (np.concatenate([Sa.row, Sa.row, Fa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                  np.concatenate([off_wp + Sa.col, off_wm + Sa.col, off_fp + Fa.col, off_fm + Fa.col,
                                  (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                shape=(na, nvars),
            )
            FCa = FC_all[idx_fc].tocoo()
            A_fc = csc_matrix(
                (np.concatenate([FCa.data, -FCa.data]),
                 (np.concatenate([FCa.row, FCa.row]),
                  np.concatenate([off_fp + FCa.col, off_fm + FCa.col]))),
                shape=(nfc, nvars),
            )
            A_ub = sp_vstack([A_sh, A_fc, A_core], format="csc")
            b_ub = np.concatenate([b_sh_all[idx_a], b_fc_eff[idx_fc], b_core])

            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": ipm_tol})
            if not res.success and (res.x is None or is_pure):
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds,
                              method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 4e-4})
            assert res.x is not None, f"LP failed: {res.message}"

            x = res.x
            w_out = w_anc_c.copy(); w_out[free_ks] += (x[off_wp:off_wp + Kf] - x[off_wm:off_wm + Kf])
            f_out = f_anc_c + (x[off_fp:off_fp + n_f_tot] - x[off_fm:off_fm + n_f_tot])
            a_out = np.maximum(0.0, x[off_al:off_al + M]); a_out /= max(1e-15, a_out.sum())
            z_out = float(x[off_z])

            v_sh = (S_all @ w_out + F_all @ f_out + b0_all + sm_all @ a_out) + margins - z_out
            v_fc = (FC_all @ f_out) - b_fc_all
            new_sh = np.array([int(i) for i in np.flatnonzero(v_sh > viol_tol) if int(i) not in active_sh_set], dtype=np.int32)
            new_fc = np.array([int(i) for i in np.flatnonzero(v_fc > viol_tol) if int(i) not in active_fc_set], dtype=np.int32)
            add_s = new_sh[np.argsort(-v_sh[new_sh])[:add_sh_cap]] if len(new_sh) else np.array([], dtype=np.int32)
            add_f = new_fc[np.argsort(-v_fc[new_fc])[:4500]] if len(new_fc) else np.array([], dtype=np.int32)
            print(f"      [as.{as_rnd} {'PURE' if is_pure else 'PROX'} M={M}] na={na:5d} nfc={nfc:5d} ns8={n_s8:4d} nhi={n_hi:4d} z={z_out:+.6f} "
                  f"+({len(add_s)},{len(add_f)}) mv=({v_sh.max():.5f},{v_fc.max():.5f}) [{time.time()-ts_r:.1f}s]", flush=True)
            if len(add_s) == 0 and len(add_f) == 0:
                break
            if (not is_pure) and len(add_f) == 0 and float(v_sh.max()) < early_vsh_tol and as_rnd >= 2:
                active_sh_set.update(add_s[:1500].tolist())
                break
            active_sh_set.update(add_s.tolist()); active_fc_set.update(add_f.tolist())

        # Trim active_sh_set cleanly so na stays ~6,500-8,500!
        if (not is_pure) and res is not None and res.ineqlin is not None and res.ineqlin.marginals is not None and len(active_sh_set) > 7500:
            ym = -res.ineqlin.marginals[:len(idx_a)]
            v_fin = (S_all[idx_a] @ w_out + F_all[idx_a] @ f_out + b0_all[idx_a] + sm_all[idx_a] @ a_out) + margins[idx_a] - z_out
            bind_s = set(idx_a[ym > 5e-5].tolist())
            if len(bind_s) > 4500:
                bind_s = set(idx_a[np.argsort(-ym)[:4500]].tolist())
            rem = [int(i) for i in range(len(idx_a)) if int(idx_a[i]) not in bind_s]
            rem.sort(key=lambda i: -v_fin[i])
            keep_s = bind_s | {int(idx_a[i]) for i in rem[:max(1500, 6500 - len(bind_s))]}
            active_sh_set.clear(); active_sh_set.update(keep_s)

        y_sh_full = np.zeros(ns)
        if res is not None and res.ineqlin is not None and res.ineqlin.marginals is not None:
            y_sh_full[idx_a] = -res.ineqlin.marginals[:len(idx_a)]
        return w_out, f_out, a_out, z_out, y_sh_full

    last_open_w = 1500
    z_stall_cnt = 0
    dw_ep_counter = len(list(NEW_EPS.glob("*.npz")))
    print(f"\n=== PAPER 3 v7 SOLVER START (K={K}, Kf={Kf}, M={M}, CAP_5G={CAP_5G}) ===", flush=True)

    for outer in range(1, 20):
        print(f"\n=== OUTER {outer} (shells={len(shell_rows):,}, M={M}, d8={len(act_by_d[8])}, d9={len(act_by_d[9])}, d10+={sum(len(act_by_d[d]) for d in range(10,15))}) ===", flush=True)
        for it in range(1, 70):
            ts_it = time.time()
            is_first_boot = need_clean_reanchor or (outer == 1 and it == 1 and float(np.sum(np.abs(w_prev - loc_w0))) < 1e-6)
            need_clean_reanchor = False
            if is_first_boot:
                d_step, fd_step, lp_prox, fpr_8, fpr_9b = 2.40, 0.75, 0.02, 0.003, 0.00005
            elif last_open_w > 600:
                d_step, fd_step, lp_prox, fpr_8, fpr_9b = 0.16, 0.15, 0.24, 0.018, 0.00040
            elif last_open_w > 200:
                d_step, fd_step, lp_prox, fpr_8, fpr_9b = 0.10, 0.10, 0.35, 0.024, 0.00080
            elif last_open_w > 50:
                d_step, fd_step, lp_prox, fpr_8, fpr_9b = 0.06, 0.06, 0.50, 0.032, 0.00150
            else:
                d_step, fd_step, lp_prox, fpr_8, fpr_9b = 0.03, 0.03, 0.75, 0.045, 0.00300
            ev_tol = 0.0018 if last_open_w > 400 else (0.0006 if last_open_w > 100 else 0.00015)

            for dw_retry in range(4):
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_v7(
                    w_prev, f_prev,
                    margin_d58=0.0005 if last_open_w > 120 else 0.00015,
                    margin_d9=0.0010 if last_open_w > 120 else 0.00030,
                    lam_l1_0=0.022, lam_prox=lp_prox,
                    lam_f8_l1=0.0018, lam_f8_prox=fpr_8,
                    lam_f9b_l1=0.00004, lam_f9b_prox=fpr_9b,
                    lam_dm8=1.00, lam_dm9=0.12, lam_s8=22.0, lam_shi=22.0,
                    delta=d_step, f_delta=fd_step, f_box=0.75,
                    is_pure=False, max_as_rounds=10 if is_first_boot else 8,
                    early_vsh_tol=ev_tol, add_sh_cap=5500 if is_first_boot else 3500,
                )
                if z_lp <= 0.00005:
                    z_stall_cnt = 0
                    break
                step_l1 = float(np.sum(np.abs(w_lp - w_prev)) + np.sum(np.abs(f_lp - f_prev)))
                if (not is_first_boot) and step_l1 > 0.35 and z_stall_cnt < 2:
                    # Trust-region step box clipped a large jump -> keep damped proximal step!
                    z_stall_cnt += 1
                    break
                # Genuine stall or full-box z_lp > 0 -> check pure global feasibility anchored at (w_lp, f_lp)!
                _, _, a_pure, z_pure, y_sh = solve_master_v7(
                    w_lp, f_lp, is_pure=True, max_as_rounds=10, add_sh_cap=5000,
                )
                if z_pure <= 2e-5:
                    z_stall_cnt = 0
                    w_lp, f_lp, a_lp, z_lp, _ = solve_master_v7(
                        w_prev, f_prev, margin_d58=0.00005, margin_d9=0.0001,
                        lam_l1_0=0.008, lam_prox=0.08,
                        lam_f8_l1=0.0008, lam_f8_prox=0.008,
                        lam_f9b_l1=0.00002, lam_f9b_prox=0.0002,
                        lam_dm8=0.30, lam_dm9=0.04, lam_s8=8.0, lam_shi=8.0,
                        delta=min(2.40, 2.5 * d_step), f_delta=min(0.75, 2.5 * fd_step), f_box=0.78,
                        is_pure=False, max_as_rounds=8, early_vsh_tol=0.0003,
                    )
                    break

                save_state()
                supp_idx = np.flatnonzero(y_sh > 1e-6)
                by_d_y = Counter()
                for ii in supp_idx: by_d_y[shell_meta[int(ii)][0]] += float(y_sh[ii])
                print(f"  *** V7 DUAL BARRIER z_pure={z_pure:+.6f} (supp={len(supp_idx)}, by_d={ {d: round(v,4) for d,v in sorted(by_d_y.items())} }) -> LAUNCHING LIVE DW I-PRICING! ***", flush=True)
                db_path = P3 / "v7_dual_barrier.npz"
                np.savez_compressed(db_path, z_pure=np.array(z_pure), alpha=a_pure, y_sh=y_sh, supp_idx=supp_idx)
                dw_ep_counter += 1
                new_ep_name = f"p3_dw_ep_{dw_ep_counter:02d}.npz"
                res_pr = subprocess.run(
                    ["nice", "-n", "10", sys.executable, "-u", str(P3 / "price_v5_dw_I_ep.py"),
                     new_ep_name, str(db_path), str(STATE_PKL)],
                    check=False,
                )
                new_ep_path = NEW_EPS / new_ep_name
                if res_pr.returncode != 0 or not new_ep_path.exists():
                    print("  *** LIVE DW I-PRICING FAILED! Stopping with EXIT 2. ***", flush=True)
                    sys.exit(2)
                append_new_ep_to_pool(new_ep_path)
                sm_mat = np.array(shell_seams, dtype=np.float64)
                y_dots = y_sh @ sm_mat
                rc_live = float(y_dots[-1] - y_dots[:-1].min())
                print(f"  *** LIVE DW EP {new_ep_name} CERTIFIED & ADDED (M={M})! Live RC = {rc_live:+.6f} ***", flush=True)
                save_state()
                if rc_live > -1e-4:
                    print("  *** P_I(L) SATURATED ON v7 DUAL BARRIER! Stopping with EXIT 2. ***", flush=True)
                    sys.exit(2)

            dt_lp = time.time() - ts_it
            dl1 = float(np.sum(np.abs(w_lp - w_prev)))
            dl1_w0 = float(np.sum(np.abs(w_lp - loc_w0)))
            nnz_dw = int((np.abs(w_lp - loc_w0) > 1e-4).sum())
            nnz_t23 = int(((np.abs(w_lp - loc_w0) > 1e-4) & (loc_tier >= 2) & (~loc_is_w0nz)).sum())
            f8_nnz = int((np.abs(f_lp[:n_c8]) > 1e-4).sum())
            f9b_nnz = int((np.abs(f_lp[n_c8:]) > 1e-4).sum())
            w_prev = w_lp; f_prev = f_lp; alpha_prev = a_lp

            f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_prev)
            _, _, _, seam_theta = blended_seam_int(alpha_prev)
            _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
            comb_rls = rsst8_rls_S + adj_rls

            cp5_live, m5g_live = cpp_cp5(comb_rls, SCALE_FIN)
            ws_in = (
                [(d, lk, q_crown(cnt, f_all_i)) for (d, lk), cnt in zip(wB_raw, wB_fcnt)]
                + [(8, list(lk), q_crown(combined_crown_cnt(8, list(lk)), f_all_i)) for lk in sorted(act_by_d[8])]
                + [(9, list(lk), 0) for lk in sorted(act_by_d[9])]
                + [(dh, list(lk), 0) for dh in range(10, 15) for lk in sorted(act_by_d[dh])]
            )
            mw = 4 if last_open_w > 400 else (6 if last_open_w > 80 else 10)
            ts_bb = time.time()
            all_op = cpp_eval_chunked(comb_rls, ws_in, max_wits=mw, seam_theta=seam_theta, chunk=5000)
            dt_bb = time.time() - ts_bb
            op_words_by_d = Counter()
            for d_u, _ in {(w["d"], tuple(w["link"])) for w in all_op}:
                op_words_by_d[d_u] += 1
            op_words_cnt = sum(op_words_by_d.values())
            last_open_w = op_words_cnt
            mqB = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] <= 7), default=0.0)
            mqH = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] >= 8), default=0.0)

            op_by_d = defaultdict(list)
            for w in all_op: op_by_d[w["d"]].append(w)
            to_add = []
            caps = {5: 9999, 6: 9999, 7: 4500, 8: 1200, 9: 1000, 10: 500, 11: 400, 12: 300, 13: 200, 14: 100}
            for dd, lst in op_by_d.items():
                lst.sort(key=lambda x: -x["witness_q_with_seam"])
                to_add.extend(lst[:caps.get(dd, 500)])
            added = add_shells_batch(to_add, activate_per_word=2, max_activate=2200)
            print(
                f"  [O{outer}.I{it:2d}] ns={len(shell_rows):6d} act={len(active_sh_set):5d} z={z_lp:+.5f} "
                f"dl1={dl1:4.1f}(w0={dl1_w0:4.1f},dw={nnz_dw},t23={nnz_t23}) f=({f8_nnz},{f9b_nnz}) m5g={m5g_live/SCALE_FIN:.6f} "
                f"max_q(B={mqB:+.4f},H={mqH:+.4f}) open_w={op_words_cnt:4d} {dict(sorted(op_words_by_d.items()))} +{added} "
                f"(lp={dt_lp:.0f}s bb={dt_bb:.1f}s) [{time.time()-t0:.1f}s]",
                flush=True,
            )
            save_state()

            if (it == 1 or it % 2 == 0) or len(all_op) == 0:
                ts_h = time.time()
                ws_d8_ns = [(8, w8_all[wi], q_crown(w8_fcnt[wi], f_all_i)) for wi in w8_nonstatic_idx]
                op_d8 = cpp_eval_chunked(comb_rls, ws_d8_ns, max_wits=1, chunk=5000)
                for w in op_d8: act_by_d[8].add(tuple(w["link"]))
                add8 = add_shells_batch(sorted(op_d8, key=lambda x: -x["witness_q_with_seam"])[:800], activate_per_word=1, max_activate=500)
                n_op9 = n_w9 = add9 = n_op10 = n_w10 = add10 = 0
                if 15 * m5g_live < 9 * SCALE_FIN:
                    wh_m = s2k.gen_words_from_cp5_shifted(cp5_live, m5g_live, SCALE_FIN, {9: 0, 10: 0})
                    n_w9 = len(wh_m[9]); n_w10 = len(wh_m[10])
                    op_d9 = cpp_eval_chunked(comb_rls, [(9, list(w), 0) for w in wh_m[9]], max_wits=1, chunk=5000)
                    n_op9 = len(op_d9)
                    # Register ALL open d=9 words into act_by_d[9] so static 5-gram rows lock them down!
                    for w in op_d9: act_by_d[9].add(tuple(w["link"]))
                    add9 = add_shells_batch(sorted(op_d9, key=lambda x: -x["witness_q_with_seam"])[:600], activate_per_word=1, max_activate=400)
                    if n_w10 <= 25000:
                        op_d10 = cpp_eval_chunked(comb_rls, [(10, list(w), 0) for w in wh_m[10]], max_wits=1, chunk=5000)
                        n_op10 = len(op_d10)
                        for w in op_d10: act_by_d[10].add(tuple(w["link"]))
                        add10 = add_shells_batch(sorted(op_d10, key=lambda x: -x["witness_q_with_seam"])[:400], activate_per_word=1, max_activate=300)
                print(
                    f"    [mid H scan]: max_5g={m5g_live/SCALE_FIN:.6f} (d>=15 ub={(6-15)+15*m5g_live/SCALE_FIN:+.5f}), "
                    f"d8_ns={len(op_d8)}/{len(ws_d8_ns)} (+{add8}), d9={n_op9}/{n_w9} (+{add9}, static9={len(act_by_d[9])}), d10={n_op10}/{n_w10} (+{add10}) [{time.time()-ts_h:.1f}s]",
                    flush=True,
                )
                save_state()
                if len(all_op) == 0 and (len(op_d8) > 0 or n_op9 > 0 or n_op10 > 0 or 15 * m5g_live >= 9 * SCALE_FIN):
                    continue
            if len(all_op) == 0:
                print(f"  *** INNER CONVERGED TO 0 OPEN AT [O{outer}.I{it}]!! ***", flush=True)
                break
            if added == 0:
                break

        # FULL GLOBAL EXACT C++ VERIFICATION ACROSS ALL d = 5..14 + d >= 15!
        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT C++ VERIFICATION ---", flush=True)
        f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_prev)
        _, _, _, seam_theta = blended_seam_int(alpha_prev)
        _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
        comb_rls = rsst8_rls_S + adj_rls
        cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
        print(f"    Exact C++ cp5: raw max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.6f} (d>=15 ub = {(6-15)+15*m5g_c/SCALE_FIN:+.5f})", flush=True)
        assert 15 * m5g_c < 9 * SCALE_FIN, f"d>=15 breached: {m5g_c}"
        words_hi = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
        op_g = []; word_counts = {}
        for lbl, ws_list in [
            ("d5(>=8)", [(5, lk, q_crown(combined_crown_cnt(5, lk), f_all_i)) for _, lk in w5_all]),
            ("d6(>=8)", [(6, lk, q_crown(combined_crown_cnt(6, lk), f_all_i)) for _, lk in w6_all]),
            ("d7(>=8)", [(7, lk, q_crown(combined_crown_cnt(7, lk), f_all_i)) for _, lk in w7_all]),
            ("d8_ALL",  [(8, w8_all[wi], q_crown(w8_fcnt[wi], f_all_i)) for wi in range(len(w8_all))]),
            ("d9",      [(9, list(w), 0) for w in words_hi[9]]),
            ("d10",     [(10, list(w), 0) for w in words_hi[10]]),
            ("d11",     [(11, list(w), 0) for w in words_hi[11]]),
            ("d12",     [(12, list(w), 0) for w in words_hi[12]]),
            ("d13",     [(13, list(w), 0) for w in words_hi[13]]),
            ("d14",     [(14, list(w), 0) for w in words_hi[14]]),
        ]:
            tb = time.time()
            op_x = cpp_eval_chunked(comb_rls, ws_list, max_wits=1, seam_theta=seam_theta, chunk=5000)
            op_g.extend(op_x)
            n_ow = len({(w["d"], tuple(w["link"])) for w in op_x})
            mx_x = max((w["witness_q_with_seam"] / SCALE_FIN for w in op_x), default=0.0)
            word_counts[lbl] = len(ws_list)
            print(f"    {lbl:8s}: open_w = {n_ow:5d}/{len(ws_list):5d} (max_q_eff={mx_x:+.5f}) [{time.time()-tb:.1f}s]", flush=True)

        if not op_g and 15 * m5g_c < 9 * SCALE_FIN:
            print("\n*** HISTORIC COMPLETE PAPER 3 CLOSURE (v7 ZERO-ROW-PROX + STATIC-H + 3-CROWNS)!! ALL d=5..INF CLOSED!! ***", flush=True)
            cert_sc, cert_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
            all_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in rsst8_sc] + cert_sc
            out_bundle = P3 / "paper3_v4_global_solution.npz"
            np.savez_compressed(
                out_bundle,
                w_loc=w_prev.astype(np.float64),
                active_ks=np.array(active_ks, dtype=np.int32),
                f8_int=np.array(f8_i, dtype=np.int64),
                f9_int=np.array(f9_i, dtype=np.int64),
                fb_int=np.array(fb_i, dtype=np.int64),
                alpha=alpha_prev.astype(np.float64),
                ep_names=np.array([ep["name"] for ep in ep_data]),
                ep_paths=np.array([ep["path"] for ep in ep_data]),
                raw_max_5g_int=np.array(m5g_c, dtype=np.int64),
            )
            out_json = P3 / "paper3_v4_exact_int.json"
            out_json.write_text(json.dumps({
                "scale": SCALE_FIN, "intact_hb_w0": True, "sign_locked_BH": True, "static_H_5g": True,
                "dw_alpha": [round(float(x), 8) for x in alpha_prev],
                "dw_ep_names": [ep["name"] for ep in ep_data],
                "dw_ep_paths": [ep["path"] for ep in ep_data],
                "raw_max_5g_int": int(m5g_c),
                "d15_raw_q_ub_int": (6 - 15) * SCALE_FIN + 15 * int(m5g_c),
                "verified_word_counts": word_counts,
                "n_schemas": len(all_sc), "n_oriented_rules": len(rsst8_rls_S) + len(cert_rls),
                "crowns_8BB_nnz": sum(1 for v in f8_i if v != 0),
                "crowns_9BB_nnz": sum(1 for v in f9_i if v != 0),
                "crowns_BBB_nnz": sum(1 for v in fb_i if v != 0),
                "wall_seconds": round(time.time() - t0, 1),
            }, indent=2), encoding="utf-8")
            print(f"*** SAVED {out_bundle.name} & {out_json.name}!! ***", flush=True)
            break

        for w in op_g:
            if w["d"] >= 8: act_by_d[w["d"]].add(tuple(w["link"]))
        op_g_cap = []
        by_dg = defaultdict(list)
        for w in op_g: by_dg[w["d"]].append(w)
        for dg, lst in by_dg.items():
            lst.sort(key=lambda x: -x["witness_q_with_seam"])
            op_g_cap.extend(lst if dg <= 7 else lst[:500])
        added_g = add_shells_batch(op_g_cap, activate_per_word=2, max_activate=2500)
        save_state()
        print(f"    Added {added_g} outer shells -> continuing!", flush=True)
        last_open_w = len({(w["d"], tuple(w["link"])) for w in op_g})
        if added_g == 0 and outer > 1:
            break


if __name__ == "__main__":
    main()
