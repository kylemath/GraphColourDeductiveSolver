#!/usr/bin/env python3
"""
Clean-Slate Paper 3 Closure Solver starting directly from native `hb_w0` (272 nonzero rules,
0 open d=8..14 words!) + ALL M=50 exact-Z EPs (including Track A's 7 free-`al` EPs).

Why clean-slate from `hb_w0` instead of `paper3_v8_state.pkl`?
  - `hb_w0` natively has 0 open words on d=8 (0/25,395), d=9 (0/4,846), d=10 (0/3,852), d=11 (0/2,219),
    and only 1,591 open words on d=5..7 (133 d5, 607 d6, 851 d7) before using ANY crowns `f`!
  - `v8` only drifted ||w - hb_w0||_1 = 125.07 (turning on 2,143 Tier-2/3 2-ring rules and breaking
    d=8..9 into 6,700+ open words) because `v8` lacked Track A's free-`al` EPs.
  - Starting clean from `hb_w0` with strong hierarchical L1-to-`hb_w0` penalties (keeping Tier-2/3
    and `hitsH` sparse) + 5-gram envelope protection (`dm8, dm9`) keeps `na` tiny (~2k-10k -> 3-15s LP!)
    and evaluates ALL d=5..14 on 16 threads in ~18s!
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
import math
from pathlib import Path
import pickle
import sys
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore")
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix, vstack as sp_vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
P3 = OUT / "paper3_final_closure"
NEW_EPS = P3 / "new_dw_eps"
ALT = P3 / "diag_alt_solvers"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    cpp_cp5,
    cpp_eval_words_per_shift,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import (
    load_crown12_9BB, load_crown12_BBB,
    corner_9bb_ids_for_word, corner_bbb_ids_for_word,
)
from solve_paper3_v8_zero_gap_5g_dw import VETTED_TPL_NAMES, load_ep_from_npz, FG_CACHE_PKL
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
FRESH_STATE_PKL = ALT / "fresh_hbw0_state.pkl"
FRESH_LOG_JSON = ALT / "fresh_hbw0_log.json"
CAND_NPZ = ALT / "candidate_global_solution.npz"
BARRIER_NPZ = ALT / "fresh_dual_barrier.npz"

SCALE_FIN = 720_720
CAP_5G = 0.59880
N_CPP_THREADS = 16
N_LP_THREADS = 8


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--budget-s", type=float, default=240.0)
    ap.add_argument("--max-iters", type=int, default=25)
    ap.add_argument("--lp-time-limit", type=float, default=65.0)
    ap.add_argument("--max-na", type=int, default=11000)
    ap.add_argument("--full-h-every", type=int, default=3, help="Evaluate full d=8..14 every N iters (always evals d=5..7).")
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    ALT.mkdir(parents=True, exist_ok=True)
    print(f"=== CLEAN-SLATE hb_w0 + M=50 CLOSURE SOLVER (budget={args.budget_s:.0f}s, lp_cap={args.lp_time_limit:.0f}s) ===", flush=True)

    # 1. Load ALL M=50 exact-Z EPs
    _, eks, fks, ep_data_all = load_tightened_eps()
    edge5_id = {k: i for i, k in enumerate(eks)}
    face12_id = {k: i for i, k in enumerate(fks)}
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    ep_data = []
    seen_ep = set()
    for ep in ep_data_all:
        if ep["name"] in base_keep or ("fullbf" in ep["name"]) or ("oneshot_r" in ep["name"]):
            ep_data.append(ep); seen_ep.add(ep["name"])
    for name in VETTED_TPL_NAMES:
        p = EXP / name
        if p.exists() and name not in seen_ep:
            ep_data.append(load_ep_from_npz(p, eks, fks)); seen_ep.add(name)
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in seen_ep:
            ep_data.append(load_ep_from_npz(p, eks, fks)); seen_ep.add(p.name)
    M = len(ep_data)
    ep_names = [e["name"] for e in ep_data]
    BE_MAT = np.array([[float(ep["be_lp"][k]) / SCALE_FIN for k in eks] for ep in ep_data], dtype=np.float64)
    BF_MAT = np.array([[float(ep["bf_lp"][k]) / SCALE_FIN for k in fks] for ep in ep_data], dtype=np.float64)
    TAU_MAT = np.array([[float(v) / SCALE_FIN for v in ep["tau_lp"]] for ep in ep_data], dtype=np.float64)

    # 2. Crowns, basis, box bounds, Fg8, Fg9
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    def combined_crown_cnt(d: int, lk: list[int]) -> dict[int, int]:
        out: dict[int, int] = {}
        if d <= 8:
            for cid, cnt in corner_c6_ids_for_word(d, lk, c6_id).items(): out[cid] = out.get(cid, 0) + cnt
        if d <= 7:
            for cid, cnt in corner_9bb_ids_for_word(d, lk, k9_id).items(): out[n_c8 + cid] = out.get(n_c8 + cid, 0) + cnt
            for cid, cnt in corner_bbb_ids_for_word(d, lk, kb_id).items(): out[n_c8 + n_c9 + cid] = out.get(n_c8 + n_c9 + cid, 0) + cnt
        return out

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
    loc_tier = tier_f[active_ks]; loc_is_nu8 = is_nu8_f[active_ks]
    loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]; loc_hitsH = (loc_h8 | loc_h9)
    loc_is_h23 = np.arange(K) >= K_nb; loc_w0 = hb_w0_arr[active_ks].copy()
    loc_is_w0nz = np.abs(loc_w0) > 1e-9
    loc_broad = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks]) & (~loc_is_w0nz)

    unit_by_nu_tgt = defaultdict(list)
    for k_loc, rls in enumerate(loc_units):
        nu = rls[0][0]
        lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, lo), min(9, hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_loc, rls))

    w_lo = np.empty(K); w_hi = np.empty(K)
    for k in range(K):
        w0 = float(loc_w0[k])
        if loc_is_nu8[k] and not loc_is_h23[k]:
            if loc_h9[k]: w_lo[k] = 0.0; w_hi[k] = max(0.0, w0)
            else: w_lo[k] = w0; w_hi[k] = w0
        else:
            w_lo[k] = w0 - 2.60
            w_hi[k] = min(w0, w0 + 2.60) if loc_broad[k] else (w0 + 2.60)
    free_ks = np.flatnonzero(w_hi > w_lo + 1e-12).astype(np.int32)
    nonfree_ks = np.flatnonzero(w_hi <= w_lo + 1e-12)
    w_fixed = np.zeros(K, dtype=np.float64); w_fixed[nonfree_ks] = w_lo[nonfree_ks]
    Kf = len(free_ks)

    # Hierarchical L1-to-hb_w0 sparsity weights (strongly protects d>=8 & suppresses Tier-2/3 2-ring whack-a-mole!)
    l1_w0_cost = np.empty(Kf, dtype=np.float64)
    for j, k in enumerate(free_ks):
        if loc_is_h23[k]: l1_w0_cost[j] = 0.030
        elif loc_hitsH[k]: l1_w0_cost[j] = [0.025, 0.060, 0.35, 1.00][int(loc_tier[k])]
        else: l1_w0_cost[j] = [0.004, 0.015, 0.20, 0.60][int(loc_tier[k])]

    with open(FG_CACHE_PKL, "rb") as f:
        fg_data = pickle.load(f)
    Fg8_all = fg_data["Fg8"]; c0_8 = fg_data["c0_8"]; fid_8 = fg_data["fid_8"]; M8_0 = fg_data["M8_0"]; arg8 = fg_data["arg8"]
    Fg9_all = fg_data["Fg9"]; c0_9 = fg_data["c0_9"]; fid_9 = fg_data["fid_9"]; M9_0 = fg_data["M9_0"]; arg9 = fg_data["arg9"]
    n_fg = len(fg_data["fg_list"])
    M9_anchor = np.minimum(CAP_5G, M9_0)
    Fg8_free = Fg8_all[:, free_ks].tocsr(); Fg9_free = Fg9_all[:, free_ks].tocsr()
    b_fg8_base = -c0_8 - (Fg8_all @ w_fixed)
    b_fg9_base = -c0_9 - (Fg9_all @ w_fixed)
    base_fg8_set = set(int(x) for x in arg8.tolist())
    base_fg9_set = set(int(x) for x in arg9.tolist())

    ip_fc = [0]; ix_fc = []; dt_fc = []
    for ka, kb, kc in alive_8bb:
        for cid, mult in Counter((ka, kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc))
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(n_c8 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc))
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c8 + n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc))
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(ip_fc) - 1, n_f_tot))

    # Word lists
    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    wB_raw = w5_all + w6_all + w7_all
    wB_fcnt = [combined_crown_cnt(d, lk) for d, lk in wB_raw]
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    w8_fcnt = [combined_crown_cnt(8, lk) for lk in w8_all]

    # State initialization (CLEAN from hb_w0!)
    if args.resume and FRESH_STATE_PKL.exists():
        with open(FRESH_STATE_PKL, "rb") as f:
            st = pickle.load(f)
        shell_rows = list(st["shell_rows"]); shell_fcnts = list(st["shell_fcnts"])
        shell_seams = list(st["shell_seams"]); shell_meta = list(st["shell_meta"])
        raw_shell_store = list(st["raw_shell_store"])
        w_cur = st["w_cur"].astype(np.float64); f_cur = st["f_cur"].astype(np.float64)
        alpha_cur = st["alpha_cur"].astype(np.float64)
        active_sh_set = set(st["active_sh_set"]); active_fc_set = set(st["active_fc_set"])
        active_fg8_set = set(st["active_fg8_set"]); active_fg9_set = set(st["active_fg9_set"])
        history = json.loads(FRESH_LOG_JSON.read_text()) if FRESH_LOG_JSON.exists() else []
        print(f"Resumed {FRESH_STATE_PKL.name}: ns={len(shell_rows):,}, na={len(active_sh_set):,}", flush=True)
    else:
        shell_rows = []; shell_fcnts = []; shell_seams = []; shell_meta = []; raw_shell_store = []
        w_cur = loc_w0.copy()
        f_cur = np.zeros(n_f_tot, dtype=np.float64)
        alpha_cur = np.zeros(M, dtype=np.float64)
        idx_v8 = ep_names.index("trackA_dw_v8_free_al.npz") if "trackA_dw_v8_free_al.npz" in ep_names else 0
        alpha_cur[idx_v8] = 1.0
        active_sh_set = set()
        active_fc_set = set(range(0, FC_all.shape[0], 20))  # lean initial seed, lazy-grows cleanly
        active_fg8_set = set(base_fg8_set)
        active_fg9_set = set(base_fg9_set)
        history = []

    active_ep_set = set(
        i for i, nm in enumerate(ep_names)
        if ("free_al" in nm) or ("p3_dw_ep" in nm) or ("trueg12" in nm) or (alpha_cur[i] > 1e-4)
    )

    S_chunks = []; F_chunks = []; b0_chunks = []; sm_chunks = []; mat_built = 0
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
            mat_built = n
        if len(S_chunks) > 1:
            S_chunks[:] = [sp_vstack(S_chunks, format="csr")]
            F_chunks[:] = [sp_vstack(F_chunks, format="csr")]
            b0_chunks[:] = [np.concatenate(b0_chunks)]
            sm_chunks[:] = [np.vstack(sm_chunks)]
        return S_chunks[0], F_chunks[0], b0_chunks[0], sm_chunks[0]

    word_cache = {}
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
        val = (r8_out, r8_in, b_out, b_in)
        word_cache[(d, lk_t)] = val
        return val

    def build_shell_row(d: int, lk: list[int], sh_i: dict[int, int]):
        r8_out, r8_in, b_out, b_in = get_word_data(d, tuple(lk))
        c0 = float(6 - d)
        for dv, cs in r8_out:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): c0 += dv
        for i in range(d):
            for dv, cs in r8_in[i]:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): c0 += dv
        coeffs = {}
        for col, sgn, cs in b_out:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): coeffs[col] = coeffs.get(col, 0.0) + sgn
        for col, sgn, cs in b_in:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): coeffs[col] = coeffs.get(col, 0.0) + sgn
        if d <= 7 and max(lk) >= 8:
            ge, gf, gt = exact_seam_gradient_for_shell(d, lk, sh_i, edge5_id, face12_id)
            sm_vec = np.zeros(M, dtype=np.float64)
            if ge: sm_vec += BE_MAT[:, np.fromiter(ge.keys(), dtype=np.int32)] @ np.fromiter(ge.values(), dtype=np.float64)
            if gf: sm_vec += BF_MAT[:, np.fromiter(gf.keys(), dtype=np.int32)] @ np.fromiter(gf.values(), dtype=np.float64)
            if any(gt): sm_vec += TAU_MAT @ np.array(gt, dtype=np.float64)
            sm_row = sm_vec.tolist()
        else:
            sm_row = [0.0] * M
        return ({k: v for k, v in coeffs.items() if abs(v) > 1e-12}, c0), sm_row

    seen_shells = {
        (int(r["d"]), tuple(int(x) for x in r["link"]), tuple(sorted((int(k), int(v)) for k, v in r["witness_shell"].items())))
        for r in raw_shell_store
    }

    def add_shells_batch(op_list, max_add=3500):
        ordered = sorted(op_list, key=lambda x: -int(x.get("witness_q_with_seam", 0)))
        added = 0
        for w in ordered:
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
            active_sh_set.add(idx)
            added += 1
            if added >= max_add: break
        return added

    def quantize_crowns(f_vec):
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

    def blended_seam_int(alpha_v):
        a = np.maximum(0.0, alpha_v); a /= max(1e-15, a.sum())
        be = np.zeros(len(eks)); bf = np.zeros(len(fks)); tau = np.zeros(3)
        for m, am in enumerate(a):
            if am > 1e-12:
                be += float(am) * ep_data[m]["be"]; bf += float(am) * ep_data[m]["bf"]; tau += float(am) * ep_data[m]["tau"]
        return (
            {eks[i]: int(math.ceil(float(be[i]) * SCALE_FIN)) + 1 for i in range(len(eks))},
            {fks[i]: max(0, 2 * (int(math.ceil(float(bf[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))},
            [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau.tolist()],
        )

    def eval_cpp(w_v, f_v, a_v, include_H: bool = True, max_wits_B: int = 3):
        f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_v)
        seam_theta = blended_seam_int(a_v)
        _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_v), SCALE_FIN)
        comb_rls = rsst8_rls_S + adj_rls
        cp5_live, m5g_live = cpp_cp5(comb_rls, SCALE_FIN)
        ws_B = [(d, lk, sum(m * f_all_i[c] for c, m in cnt.items())) for (d, lk), cnt in zip(wB_raw, wB_fcnt)]
        all_op = []
        for i in range(0, len(ws_B), 4000):
            op, _ = cpp_eval_words_per_shift(
                BANK_TXT, comb_rls, SCALE_FIN, ws_B[i:i + 4000],
                n_threads=N_CPP_THREADS, max_wits=max_wits_B, seam_theta=seam_theta,
            )
            all_op.extend(op)
        if include_H:
            ws_H = [(8, w8_all[wi], sum(m * f_all_i[c] for c, m in w8_fcnt[wi].items())) for wi in range(len(w8_all))]
            m5g_gen = min(m5g_live, int(0.5999 * SCALE_FIN))
            wh = s2k.gen_words_from_cp5_shifted(cp5_live, m5g_gen, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
            for dh in range(9, 15):
                ws_H.extend([(dh, list(w), 0) for w in wh[dh]])
            for i in range(0, len(ws_H), 6000):
                op, _ = cpp_eval_words_per_shift(
                    BANK_TXT, comb_rls, SCALE_FIN, ws_H[i:i + 6000],
                    n_threads=N_CPP_THREADS, max_wits=1, seam_theta=seam_theta,
                )
                all_op.extend(op)
        return all_op, m5g_live, (f8_i, f9_i, fb_i)

    def save_state():
        tmp = ALT / "fresh_hbw0_state.pkl.tmp"
        with open(tmp, "wb") as f:
            pickle.dump({
                "w_cur": w_cur, "f_cur": f_cur, "alpha_cur": alpha_cur,
                "ep_names": ep_names, "shell_rows": shell_rows, "shell_fcnts": shell_fcnts,
                "shell_seams": shell_seams, "shell_meta": shell_meta, "raw_shell_store": raw_shell_store,
                "active_sh_set": active_sh_set, "active_fc_set": active_fc_set,
                "active_fg8_set": active_fg8_set, "active_fg9_set": active_fg9_set,
            }, f, protocol=pickle.HIGHEST_PROTOCOL)
        tmp.replace(FRESH_STATE_PKL)
        FRESH_LOG_JSON.write_text(json.dumps(history, indent=2), encoding="utf-8")

    # Clean Diagonal-L1-to-hb_w0 + 5-gram anchor protection solver!
    def solve_clean_lp(use_all_eps: bool = False, margin: float = 0.0002, max_rounds: int = 5, protected_idx: set[int] | None = None):
        S_all, F_all, b0_all, sm_all = get_shell_mats()
        ns = S_all.shape[0]
        # Pre-LP slack trim: drop massively slack old shells (e.g. old I1 d=8 shells at -0.5) so na <= max_na BEFORE HiGHS runs!
        if len(active_sh_set) > args.max_na:
            v_pre = (S_all @ w_cur) + (F_all @ f_cur) + b0_all + (sm_all @ alpha_cur)
            prot = set(protected_idx) if protected_idx else set()
            prot |= set(int(i) for i in np.flatnonzero(v_pre > -0.002).tolist() if int(i) in active_sh_set)
            if len(prot) > args.max_na:
                cand = np.array(sorted(prot), dtype=np.int32)
                prot = set(cand[np.argsort(-v_pre[cand])[:args.max_na]].tolist())
            else:
                rem = sorted([i for i in active_sh_set if i not in prot], key=lambda i: -v_pre[i])
                prot.update(rem[:max(0, args.max_na - len(prot))])
            active_sh_set.clear(); active_sh_set.update(prot)
        S_free = S_all[:, free_ks].tocsr()
        b_sh_all = -margin - b0_all - (S_all @ w_fixed)

        ep_idx = list(range(M)) if use_all_eps else sorted(active_ep_set)
        M_u = len(ep_idx); sm_sub = sm_all[:, ep_idx]

        # Variables: [w (Kf), f (n_f_tot), tw (Kf), tf (n_f_tot), al (M_u), dm8 (n_fg), dm9 (n_fg), z (1)]
        # Notice: Fg8 <= M8_0[fid] + dm8[fid], Fg9 <= M9_anchor[fid] + dm9[fid], AND Fg9 <= CAP_5G!
        off_w = 0; off_f = Kf; off_tw = Kf + n_f_tot; off_tf = off_tw + Kf; off_al = off_tf + n_f_tot
        off_dm8 = off_al + M_u; off_dm9 = off_dm8 + n_fg; off_z = off_dm9 + n_fg; nvars = off_z + 1

        n_wf = Kf + n_f_tot
        idx_wf = np.arange(n_wf, dtype=np.int32)
        A_l1 = csc_matrix(
            (np.concatenate([np.ones(n_wf), -np.ones(n_wf), -np.ones(n_wf), -np.ones(n_wf)]),
             (np.concatenate([idx_wf, idx_wf, n_wf + idx_wf, n_wf + idx_wf]),
              np.concatenate([idx_wf, off_tw + idx_wf, idx_wf, off_tw + idx_wf]))),
            shape=(2 * n_wf, nvars),
        )
        wf_0 = np.concatenate([loc_w0[free_ks], np.zeros(n_f_tot, dtype=np.float64)])
        b_l1 = np.concatenate([wf_0, -wf_0])
        A_eq = csc_matrix(
            (np.ones(M_u), (np.zeros(M_u, dtype=np.int32), np.arange(off_al, off_al + M_u, dtype=np.int32))),
            shape=(1, nvars),
        )

        c = np.zeros(nvars, dtype=np.float64)
        c[off_z] = 100.0
        c[off_tw:off_tw + Kf] = l1_w0_cost
        c[off_tf:off_tf + n_c8] = 0.004           # tiny L1 on 8BB crowns so unused d=8 corners stay 0!
        c[off_tf + n_c8:off_tf + n_f_tot] = 0.001  # tiny L1 on 9BB/BBB crowns
        c[off_dm8:off_dm8 + n_fg] = 0.08   # strongly discourages breaking hb_w0's d=8 5-gram envelopes!
        c[off_dm9:off_dm9 + n_fg] = 0.15   # strongly discourages breaking hb_w0's d>=9 5-gram envelopes!

        bnds = (
            [(float(w_lo[k]), float(w_hi[k])) for k in free_ks]
            + [(-0.75, 0.75)] * n_f_tot
            + [(0.0, 2.65)] * Kf
            + [(0.0, 0.75)] * n_f_tot
            + [(0.0, 1.0)] * M_u
            + [(0.0, 1.0)] * n_fg
            + [(0.0, max(0.0, CAP_5G - float(M9_anchor[i]))) for i in range(n_fg)]  # hard m9 <= CAP_5G!
            + [(0.0, None)]
        )

        w_out = w_cur.copy(); f_out = f_cur.copy(); a_full = alpha_cur.copy(); z_out = 1.0
        y_sh_full = np.zeros(ns, dtype=np.float64)
        hit_timeout = False
        for rnd in range(max_rounds):
            ts = time.time()
            idx_a = np.array(sorted(active_sh_set), dtype=np.int32); na = len(idx_a)
            idx_fc = np.array(sorted(active_fc_set), dtype=np.int32); nfc = len(idx_fc)
            idx_g8 = np.array(sorted(active_fg8_set), dtype=np.int32); ng8 = len(idx_g8)
            idx_g9 = np.array(sorted(active_fg9_set), dtype=np.int32); ng9 = len(idx_g9)

            Sa = S_free[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); sma = sm_sub[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                 (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                  np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                shape=(na, nvars),
            )
            FCa = FC_all[idx_fc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
            G8a = Fg8_free[idx_g8].tocoo()
            A_g8 = csc_matrix(
                (np.concatenate([G8a.data, np.full(ng8, -1.0)]),
                 (np.concatenate([G8a.row, np.arange(ng8, dtype=np.int32)]),
                  np.concatenate([off_w + G8a.col, off_dm8 + fid_8[idx_g8]]))),
                shape=(ng8, nvars),
            )
            G9a = Fg9_free[idx_g9].tocoo()
            A_g9 = csc_matrix(
                (np.concatenate([G9a.data, np.full(ng9, -1.0)]),
                 (np.concatenate([G9a.row, np.arange(ng9, dtype=np.int32)]),
                  np.concatenate([off_w + G9a.col, off_dm9 + fid_9[idx_g9]]))),
                shape=(ng9, nvars),
            )

            res = linprog(
                c,
                A_ub=sp_vstack([A_sh, A_fc, A_g8, A_g9, A_l1], format="csc"),
                b_ub=np.concatenate([
                    b_sh_all[idx_a],
                    np.zeros(nfc),
                    M8_0[fid_8[idx_g8]] + b_fg8_base[idx_g8],
                    M9_anchor[fid_9[idx_g9]] + b_fg9_base[idx_g9],
                    b_l1,
                ]),
                A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm",
                options={"run_crossover": False, "ipm_optimality_tolerance": 2e-5, "threads": N_LP_THREADS, "time_limit": args.lp_time_limit},
            )
            if res.x is None:
                hit_timeout = True
                print(f"      [CLEAN.r{rnd}] TIMEOUT ({time.time()-ts:.1f}s): {res.message}", flush=True)
                break
            x = res.x
            w_out = w_fixed.copy(); w_out[free_ks] = x[off_w:off_w + Kf]
            f_out = x[off_f:off_f + n_f_tot]
            a_sub = np.maximum(0.0, x[off_al:off_al + M_u]); a_sub /= max(1e-15, a_sub.sum())
            a_full = np.zeros(M, dtype=np.float64)
            for j, ei in enumerate(ep_idx): a_full[ei] = a_sub[j]
            dm8_out = x[off_dm8:off_dm8 + n_fg]; dm9_out = x[off_dm9:off_dm9 + n_fg]
            z_out = float(x[off_z])
            l1_0 = float(np.sum(np.abs(w_out - loc_w0)))

            v_sh = (S_all @ w_out + F_all @ f_out + b0_all + sm_all @ a_full) + margin - z_out
            v_fc = FC_all @ f_out
            v_g8 = (Fg8_all @ w_out + c0_8) - (M8_0[fid_8] + dm8_out[fid_8])
            v_g9 = (Fg9_all @ w_out + c0_9) - (M9_anchor[fid_9] + dm9_out[fid_9])

            add_s = [int(i) for i in np.flatnonzero(v_sh > 1e-4) if int(i) not in active_sh_set]
            add_f = [int(i) for i in np.flatnonzero(v_fc > 1e-4) if int(i) not in active_fc_set]
            add_s.sort(key=lambda i: -v_sh[i]); add_f.sort(key=lambda i: -v_fc[i])
            add_g8 = []; pg8 = Counter()
            for i in sorted([int(r) for r in np.flatnonzero(v_g8 > 1e-4) if int(r) not in active_fg8_set], key=lambda r: -v_g8[r]):
                fi = int(fid_8[i])
                if pg8[fi] < 2: add_g8.append(i); pg8[fi] += 1
                if len(add_g8) >= 600: break
            add_g9 = []; pg9 = Counter()
            for i in sorted([int(r) for r in np.flatnonzero(v_g9 > 1e-4) if int(r) not in active_fg9_set], key=lambda r: -v_g9[r]):
                fi = int(fid_9[i])
                if pg9[fi] < 2: add_g9.append(i); pg9[fi] += 1
                if len(add_g9) >= 600: break

            if res.ineqlin is not None and res.ineqlin.marginals is not None:
                y_sh_full = np.zeros(ns, dtype=np.float64)
                y_sh_full[idx_a] = np.maximum(0.0, -res.ineqlin.marginals[:na])

            n_t23_nz = int((np.abs(w_out - loc_w0)[(loc_tier >= 2) & (~loc_is_h23)] > 1e-4).sum())
            print(
                f"      [CLEAN.r{rnd} M={M_u}] na={na:5d} nfc={nfc:5d} fg=({ng8},{ng9}) z={z_out:+.6f} "
                f"L1_w0={l1_0:5.2f} T23_nz={n_t23_nz:3d} +({len(add_s[:2000])},{len(add_f[:3500])},{len(add_g8)+len(add_g9)}) "
                f"mv=({v_sh.max():+.4f},{v_fc.max():+.4f},{max(v_g8.max(),v_g9.max()):+.4f}) [{time.time()-ts:.1f}s]",
                flush=True,
            )
            if not add_s and not add_f and not add_g8 and not add_g9:
                break
            if not add_s and max(float(v_fc.max()), float(v_g8.max()), float(v_g9.max())) < 0.008 and rnd >= 2:
                active_fc_set.update(add_f[:2000]); active_fg8_set.update(add_g8); active_fg9_set.update(add_g9)
                break
            if not add_f and not add_g8 and not add_g9 and float(v_sh.max()) < 0.001 and rnd >= 1:
                active_sh_set.update(add_s[:1200])
                break
            active_sh_set.update(add_s[:2000]); active_fc_set.update(add_f[:3500])
            active_fg8_set.update(add_g8); active_fg9_set.update(add_g9)

        # Keep active_fg8/9 lean
        if len(active_fg8_set) > 3000:
            v8_cur = (Fg8_all @ w_out + c0_8) - M8_0[fid_8]
            active_fg8_set.intersection_update({r for r in active_fg8_set if v8_cur[r] > -0.01})
            active_fg8_set.update(base_fg8_set)
        if len(active_fg9_set) > 3000:
            v9_cur = (Fg9_all @ w_out + c0_9) - M9_anchor[fid_9]
            active_fg9_set.intersection_update({r for r in active_fg9_set if v9_cur[r] > -0.01})
            active_fg9_set.update(base_fg9_set)
        if len(active_sh_set) > args.max_na:
            v_fin = (S_all @ w_out + F_all @ f_out + b0_all + sm_all @ a_full) + margin - z_out
            keep = set(np.flatnonzero(y_sh_full > 1e-5).tolist())
            rem = [int(i) for i in np.argsort(-v_fin) if int(i) not in keep]
            keep.update(rem[:max(1000, args.max_na - len(keep))])
            active_sh_set.clear(); active_sh_set.update(keep)

        return w_out, f_out, a_full, z_out, y_sh_full, hit_timeout

    # Initial C++ harvest at hb_w0 if starting fresh!
    if len(shell_rows) == 0:
        ts_c = time.time()
        all_op, m5g_live, _ = eval_cpp(w_cur, f_cur, alpha_cur, include_H=True, max_wits_B=2)
        by_d = Counter(int(w["d"]) for w in all_op)
        added = add_shells_batch(all_op, max_add=4000)
        print(f"[INIT hb_w0] m5g={m5g_live/SCALE_FIN:.6f} open_w={len(all_op)} {dict(sorted(by_d.items()))} +{added} [{time.time()-ts_c:.1f}s]", flush=True)

    consec_to = 0
    best_open_w = 10**9
    stalled_iters = 0
    last_new_idx: set[int] = set()
    for it in range(1, args.max_iters + 1):
        if time.time() - t0 > args.budget_s:
            print(f"Wall budget {args.budget_s:.0f}s reached cleanly before iter {it}.", flush=True)
            break
        ts_it = time.time()
        w_lp, f_lp, a_lp, z_lp, y_sh, hit_to = solve_clean_lp(use_all_eps=False, margin=0.0002, max_rounds=4, protected_idx=last_new_idx)
        if hit_to:
            consec_to += 1
            if consec_to >= 2:
                print("QUICK-KILL: 2 consecutive LP timeouts.", flush=True)
                save_state()
                return 3
            continue
        consec_to = 0

        if z_lp > 2e-4:
            print(f"  -> z_lp={z_lp:+.6f}; checking all M={M} EPs with margin=0...", flush=True)
            w_lp, f_lp, a_lp, z_lp, y_sh, hit_to2 = solve_clean_lp(use_all_eps=True, margin=0.0, max_rounds=5, protected_idx=last_new_idx)
            if (not hit_to2) and z_lp > 5e-5:
                supp = np.flatnonzero(y_sh > 1e-7)
                ysum = float(y_sh[supp].sum())
                g_E = np.zeros(len(eks)); g_F = np.zeros(len(fks)); g_tau = np.zeros(3)
                if ysum > 1e-12:
                    for ii in supp:
                        yi = float(y_sh[int(ii)]) / ysum
                        raw = raw_shell_store[int(ii)]
                        ge, gf, gt = exact_seam_gradient_for_shell(int(raw["d"]), list(raw["link"]), raw["witness_shell"], edge5_id, face12_id)
                        for ei, v in ge.items(): g_E[ei] += yi * v
                        for fi, v in gf.items(): g_F[fi] += yi * v
                        for ti in range(3): g_tau[ti] += yi * gt[ti]
                np.savez_compressed(BARRIER_NPZ, z_pure=np.array(z_lp), alpha=a_lp, y_sh=y_sh,
                                    supp_idx=supp.astype(np.int32), g_E=g_E, g_F=g_F, g_tau=g_tau, ep_names=np.array(ep_names))
                print(f"QUICK-KILL DUAL BARRIER (z={z_lp:+.6f} at M={M}) -> {BARRIER_NPZ.name}!", flush=True)
                save_state()
                return 4

        dt_lp = time.time() - ts_it
        w_cur, f_cur, alpha_cur = w_lp, f_lp, a_lp
        l1_0 = float(np.sum(np.abs(w_cur - loc_w0)))

        ts_c = time.time()
        do_H = (it % args.full_h_every == 0)
        all_op, m5g_live, (f8_i, f9_i, fb_i) = eval_cpp(w_cur, f_cur, alpha_cur, include_H=do_H, max_wits_B=3)
        dt_cpp = time.time() - ts_c
        # Count UNIQUE open 1-ring words by degree
        uniq_by_d = Counter(d_u for d_u, _ in {(int(w["d"]), tuple(w["link"])) for w in all_op})
        max_q = defaultdict(float)
        for w in all_op:
            dd = int(w["d"]); qv = float(w.get("witness_q_with_seam", 0)) / SCALE_FIN
            if qv > max_q[dd]: max_q[dd] = qv
        open_w = sum(uniq_by_d.values())

        if open_w == 0 and 15 * m5g_live < 9 * SCALE_FIN:
            if not do_H:
                print("  *** B-ZONE HIT 0 OPEN WORDS! Running FULL d=5..14 global verification! ***", flush=True)
                all_op, m5g_live, (f8_i, f9_i, fb_i) = eval_cpp(w_cur, f_cur, alpha_cur, include_H=True, max_wits_B=1)
                uniq_by_d = Counter(d_u for d_u, _ in {(int(w["d"]), tuple(w["link"])) for w in all_op})
                open_w = sum(uniq_by_d.values())
            if open_w == 0 and 15 * m5g_live < 9 * SCALE_FIN:
                np.savez_compressed(
                    CAND_NPZ,
                    w_loc=w_cur.astype(np.float64), active_ks=np.array(active_ks, dtype=np.int32),
                    f8_int=np.array(f8_i, dtype=np.int64), f9_int=np.array(f9_i, dtype=np.int64), fb_int=np.array(fb_i, dtype=np.int64),
                    alpha=alpha_cur.astype(np.float64),
                    ep_names=np.array(ep_names), ep_paths=np.array([e["path"] for e in ep_data]),
                    raw_max_5g_int=np.array(m5g_live, dtype=np.int64),
                )
                print(f"*** GLOBAL 0-OPEN CLOSURE ACHIEVED AT ITER {it} ({time.time()-t0:.1f}s) -> {CAND_NPZ} ***", flush=True)
                save_state()
                return 0

        ts_a = time.time()
        ns_before = len(shell_rows)
        added = add_shells_batch(all_op, max_add=3000)
        last_new_idx = set(range(ns_before, len(shell_rows)))
        dt_add = time.time() - ts_a
        nz_a = [(ep_names[i], round(float(alpha_cur[i]), 3)) for i in np.argsort(-alpha_cur) if alpha_cur[i] > 1e-3]
        rec = {
            "it": it, "full_H": do_H, "ns": len(shell_rows), "na": len(active_sh_set), "z_lp": round(z_lp, 6),
            "L1_w0": round(l1_0, 2), "m5g": round(m5g_live / SCALE_FIN, 6),
            "open_w": open_w, "by_d": {str(k): v for k, v in sorted(uniq_by_d.items())},
            "max_q": {str(k): round(v, 4) for k, v in sorted(max_q.items())},
            "added": added, "dt_lp": round(dt_lp, 1), "dt_cpp": round(dt_cpp, 1), "dt_add": round(dt_add, 1),
            "wall_s": round(time.time() - t0, 1), "nz_alpha": nz_a[:4],
        }
        history.append(rec)
        print(
            f"[FRESH I{it:2d}{'*' if do_H else ' '}] ns={len(shell_rows):5d} na={len(active_sh_set):5d} z={z_lp:+.5f} L1_w0={l1_0:5.1f} "
            f"m5g={m5g_live/SCALE_FIN:.6f} open_w={open_w:4d} {dict(sorted(uniq_by_d.items()))} "
            f"max_q={ {k: round(v,3) for k,v in sorted(max_q.items())} } +{added} "
            f"(lp={dt_lp:.0f}s cpp={dt_cpp:.0f}s add={dt_add:.1f}s) [{time.time()-t0:.0f}s]",
            flush=True,
        )
        save_state()
        if do_H:
            if open_w < best_open_w - 25:
                best_open_w = open_w
                stalled_iters = 0
            else:
                stalled_iters += 1
            if stalled_iters >= 4:
                print(f"QUICK-KILL STALL: full-H open_w stalled for {stalled_iters} sweeps (best={best_open_w}, cur={open_w}).", flush=True)
                return 5

    save_state()
    print(f"Clean-slate sprint finished in {time.time()-t0:.1f}s.", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
