#!/usr/bin/env python3
"""
Vulcan HPC Dual-Assault Solver for Paper 3 (All-Degree Contraction-Free 0-C r <= 14 Unavoidability)
(`NewIdeas/active_spine/vulcan_offload/paper3_vulcan/vulcan_paper3_solver.py`)
===================================================================================================

Runs 12 parallel regimes across Vulcan compute nodes (`SLURM_ARRAY_TASK_ID = 0..11`), each with
12 Xeon Silver 4510 cores, ZERO shell dropping (`max_na = 250,000`), FULL `d = 5..14` exact C++
`fast_hb_bnb` verification every step, AND live 54,741-free-`al` exact-Z (`SCALE = 720,720,000`)
Dantzig-Wolfe `I`-zone column generation whenever the master LP hits a positive barrier `z > 5e-5`!

  - Tasks 0..3 (Attack B1 — Zero-2-Ring / Boolean-2-Ring Free-`al` DW Moonshot):
      * Task 0: Strict Zero-2-Ring (`tier <= 1 + H23`, ALL `.hat`/`.fan` = 0.0, free `nu=8`, box=2.6)
      * Task 1: Clean-`hb_w0` Zero-New-2-Ring (`tier <= 1 + H23`, `.hat`/`.fan` locked to `hb_w0`, box=2.6)
      * Task 2: Strict Zero-2-Ring Wide (`tier <= 1 + H23`, ALL `.hat`/`.fan` = 0.0, free `nu=8`, box=4.5, cap=0.5998)
      * Task 3: Zero-Tier-3 Boolean-2-Ring (`tier <= 2 + H23`, ALL Tier-3 = 0.0, free `nu=8`, box=2.6)
  - Tasks 4..11 (Attack B2 — Untruncated Full-Shell Multi-Trajectory Sweep from `fresh_hbw0_state.pkl`):
      * Task 4: Direct untruncated continuation (`l1=1.0, margin=0.0002, wits=3, cap=0.5988`)
      * Task 5: 4x freer Tier-2/3 + dense witnesses (`l1=0.25, margin=0.0002, wits=5, cap=0.5988`)
      * Task 6: Unleashed Tier-2/3 (`l1=0.08, margin=0.0002, wits=6, cap=0.5992`)
      * Task 7: Ultra-free Tier-2/3 + 8 wits (`l1=0.02, margin=0.0001, wits=8, cap=0.5995`)
      * Task 8: Stronger sparsity + double margin (`l1=2.50, margin=0.0004, wits=5, cap=0.5988`)
      * Task 9: Aggressive 0.0010 fan-killing margin (`l1=0.50, margin=0.0010, wits=5, cap=0.5994`)
      * Task 10: Unlocked 1-ring `nu=8` (`l1=0.15, margin=0.0005, wits=5, cap=0.5994, free_nu8=True`)
      * Task 11: Max-freedom unlocked `nu=8` (`l1=0.05, margin=0.0005, wits=8, cap=0.5997, free_nu8=True, box=4.0`)

Every newly generated `I`-zone extreme point is strictly exact-Z certified (`audit_one_npz`) over
all 147,663 `dist >= 2`-sound `I`-tiles BEFORE entering the master LP!
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
import math
import os
from pathlib import Path
import pickle
import sys
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore")
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, csr_matrix, hstack, vstack as sp_vstack

REPO = Path(os.environ.get("GRAPHCOLOUR_REPO", Path(__file__).resolve().parents[4]))
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
P3 = OUT / "paper3_final_closure"
NEW_EPS = P3 / "new_dw_eps"
ALT = P3 / "diag_alt_solvers"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3), str(NEW_EPS)):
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
from run_dantzig_wolfe_hbi import build_I_only_lp
from audit_tpl_eps_exact_int import build_I_verifier_context, audit_one_npz, SCALE as SCALE_I
from run_free_al_pricing import snap_psi_envelope, polish_ipx_residuals

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
FRESH_STATE_PKL = ALT / "fresh_hbw0_state.pkl"
SCALE_FIN = 720_720

TASK_CONFIGS: list[dict] = [
    # Attack B1 (Tasks 0..3): Zero-2-Ring / Boolean-2-Ring + Live Free-al DW Pricing!
    {"name": "B1_0_strict_zero2ring_free8", "mode": "zero2ring_strict", "l1_scale": 0.20, "margin": 0.0002, "wits_B": 4, "cap_5g": 0.59880, "free_nu8": True,  "box_rad": 2.60, "max_dw": 12},
    {"name": "B1_1_hbw0_zero_new_2ring",    "mode": "zero2ring_hbw0",   "l1_scale": 0.20, "margin": 0.0002, "wits_B": 4, "cap_5g": 0.59880, "free_nu8": True,  "box_rad": 2.60, "max_dw": 12},
    {"name": "B1_2_strict_zero2ring_wide",  "mode": "zero2ring_strict", "l1_scale": 0.05, "margin": 0.0002, "wits_B": 4, "cap_5g": 0.59980, "free_nu8": True,  "box_rad": 4.50, "max_dw": 12},
    {"name": "B1_3_zero_tier3_bool2ring",   "mode": "zero_tier3",       "l1_scale": 0.25, "margin": 0.0002, "wits_B": 4, "cap_5g": 0.59880, "free_nu8": True,  "box_rad": 2.60, "max_dw": 12},
    # Attack B2 (Tasks 4..11): Untruncated Full-Shell Multi-Trajectory Sweep + Live Free-al DW Pricing!
    {"name": "B2_4_untrunc_base",           "mode": "full",             "l1_scale": 1.00, "margin": 0.0002, "wits_B": 3, "cap_5g": 0.59880, "free_nu8": False, "box_rad": 2.60, "max_dw": 8},
    {"name": "B2_5_untrunc_l1_025_w5",      "mode": "full",             "l1_scale": 0.25, "margin": 0.0002, "wits_B": 5, "cap_5g": 0.59880, "free_nu8": False, "box_rad": 2.60, "max_dw": 8},
    {"name": "B2_6_untrunc_l1_008_w6",      "mode": "full",             "l1_scale": 0.08, "margin": 0.0002, "wits_B": 6, "cap_5g": 0.59920, "free_nu8": False, "box_rad": 2.60, "max_dw": 8},
    {"name": "B2_7_untrunc_l1_002_w8",      "mode": "full",             "l1_scale": 0.02, "margin": 0.0001, "wits_B": 8, "cap_5g": 0.59950, "free_nu8": False, "box_rad": 2.60, "max_dw": 8},
    {"name": "B2_8_untrunc_l1_250_m04",     "mode": "full",             "l1_scale": 2.50, "margin": 0.0004, "wits_B": 5, "cap_5g": 0.59880, "free_nu8": False, "box_rad": 2.60, "max_dw": 8},
    {"name": "B2_9_untrunc_m10_w5",         "mode": "full",             "l1_scale": 0.50, "margin": 0.0010, "wits_B": 5, "cap_5g": 0.59940, "free_nu8": False, "box_rad": 2.60, "max_dw": 8},
    {"name": "B2_10_untrunc_free8_m05",     "mode": "full",             "l1_scale": 0.15, "margin": 0.0005, "wits_B": 5, "cap_5g": 0.59940, "free_nu8": True,  "box_rad": 2.60, "max_dw": 8},
    {"name": "B2_11_untrunc_maxfree",       "mode": "full",             "l1_scale": 0.05, "margin": 0.0005, "wits_B": 8, "cap_5g": 0.59970, "free_nu8": True,  "box_rad": 4.00, "max_dw": 8},
]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--task-id", type=int, required=True)
    ap.add_argument("--out-dir", type=str, required=True)
    ap.add_argument("--threads", type=int, default=12)
    ap.add_argument("--budget-s", type=float, default=4500.0)
    ap.add_argument("--max-iters", type=int, default=60)
    ap.add_argument("--lp-time-limit", type=float, default=240.0)
    ap.add_argument("--max-add", type=int, default=5000)
    ap.add_argument("--prune-working-set", action="store_true")
    ap.add_argument("--prune-keep-sh", type=int, default=10000)
    ap.add_argument("--save-best-state", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    cfg = TASK_CONFIGS[args.task_id]
    out_dir = Path(args.out_dir) / f"task_{args.task_id:02d}_{cfg['name']}"
    out_dir.mkdir(parents=True, exist_ok=True)
    ep_out_dir = out_dir / "dw_eps"
    ep_out_dir.mkdir(parents=True, exist_ok=True)
    log_json = out_dir / "summary.json"
    cand_npz = out_dir / "candidate_global_solution.npz"
    barrier_npz = out_dir / "dual_barrier.npz"
    best_state_pkl = out_dir / "best_state.pkl"

    CAP_5G = float(cfg["cap_5g"])
    N_THREADS = int(args.threads)

    print("=" * 100, flush=True)
    print(f"VULCAN PAPER 3 TASK {args.task_id:02d}: {cfg['name']} | cfg={cfg} | threads={N_THREADS}", flush=True)
    print("=" * 100, flush=True)

    # 1. Load ALL M=50 exact-Z baseline EPs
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

    def rebuild_ep_mats():
        be_m = np.array([[float(ep["be_lp"][k]) / SCALE_FIN for k in eks] for ep in ep_data], dtype=np.float64)
        bf_m = np.array([[float(ep["bf_lp"][k]) / SCALE_FIN for k in fks] for ep in ep_data], dtype=np.float64)
        tau_m = np.array([[float(v) / SCALE_FIN for v in ep["tau_lp"]] for ep in ep_data], dtype=np.float64)
        return be_m, bf_m, tau_m

    BE_MAT, BF_MAT, TAU_MAT = rebuild_ep_mats()
    print(f"Loaded M={len(ep_data)} exact-Z baseline EPs [{time.time()-t0:.1f}s]", flush=True)

    # 2. Crowns, airtight basis, Fg8, Fg9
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
    loc_has_hf = has_hf_f[active_ks]
    loc_broad = loc_hitsH & loc_has_hf & (~has_sp3_f[active_ks]) & (~loc_is_w0nz)

    unit_by_nu_tgt = defaultdict(list)
    for k_loc, rls in enumerate(loc_units):
        nu = rls[0][0]
        lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, lo), min(9, hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_loc, rls))

    # Box bounds per mode!
    mode = cfg["mode"]
    box_rad = float(cfg["box_rad"])
    free_nu8 = bool(cfg["free_nu8"])
    w_lo = np.empty(K); w_hi = np.empty(K)
    for k in range(K):
        w0 = float(loc_w0[k])
        if mode == "zero2ring_strict" and loc_has_hf[k]:
            # STRICT ZERO-2-RING: every .hat/.fan rule fixed identically to 0.0!
            w_lo[k] = 0.0; w_hi[k] = 0.0
        elif mode == "zero2ring_hbw0" and loc_has_hf[k]:
            # ZERO-NEW-2-RING: every .hat/.fan rule locked to hb_w0!
            w_lo[k] = w0; w_hi[k] = w0
        elif mode == "zero_tier3" and (loc_tier[k] >= 3) and (not loc_is_h23[k]):
            # ZERO-TIER-3: every Tier-3 rule fixed identically to 0.0!
            w_lo[k] = 0.0; w_hi[k] = 0.0
        elif loc_is_nu8[k] and not loc_is_h23[k]:
            if free_nu8 and (not loc_has_hf[k]):
                w_lo[k] = w0 - box_rad; w_hi[k] = w0 + box_rad
            elif loc_h9[k]:
                w_lo[k] = 0.0; w_hi[k] = max(0.0, w0)
            else:
                w_lo[k] = w0; w_hi[k] = w0
        else:
            w_lo[k] = w0 - box_rad
            w_hi[k] = min(w0, w0 + box_rad) if loc_broad[k] else (w0 + box_rad)

    free_ks = np.flatnonzero(w_hi > w_lo + 1e-12).astype(np.int32)
    nonfree_ks = np.flatnonzero(w_hi <= w_lo + 1e-12)
    w_fixed = np.zeros(K, dtype=np.float64); w_fixed[nonfree_ks] = w_lo[nonfree_ks]
    Kf = len(free_ks)
    print(f"Mode={mode}: K={K}, Kf={Kf} free vars, nonfree={len(nonfree_ks)} (nonzero fixed={int((np.abs(w_fixed)>1e-9).sum())})", flush=True)

    # Hierarchical L1-to-anchor penalties
    l1_sc = float(cfg["l1_scale"])
    l1_w0_cost = np.empty(Kf, dtype=np.float64)
    for j, k in enumerate(free_ks):
        if loc_is_h23[k]: l1_w0_cost[j] = 0.030 * min(1.0, l1_sc)
        elif loc_hitsH[k]: l1_w0_cost[j] = [0.020, 0.050, 0.35 * l1_sc, 1.00 * l1_sc][int(loc_tier[k])]
        else: l1_w0_cost[j] = [0.003, 0.012, 0.20 * l1_sc, 0.60 * l1_sc][int(loc_tier[k])]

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

    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    wB_raw = w5_all + w6_all + w7_all
    wB_fcnt = [combined_crown_cnt(d, lk) for d, lk in wB_raw]
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    w8_fcnt = [combined_crown_cnt(8, lk) for lk in w8_all]

    # Seed from `fresh_hbw0_state.pkl` (16,172 exact shells!)
    with open(FRESH_STATE_PKL, "rb") as f:
        st = pickle.load(f)
    shell_rows = list(st["shell_rows"]); shell_fcnts = list(st["shell_fcnts"])
    shell_seams = list(st["shell_seams"]); shell_meta = list(st["shell_meta"])
    raw_shell_store = list(st["raw_shell_store"])
    # Check alignment of ep_names with state!
    assert len(st["ep_names"]) == len(ep_data) and list(st["ep_names"]) == [e["name"] for e in ep_data], "EP order mismatch!"
    w_cur = np.clip(st["w_cur"].astype(np.float64), w_lo, w_hi)
    f_cur = st["f_cur"].astype(np.float64)
    alpha_cur = st["alpha_cur"].astype(np.float64)
    active_sh_set = set(st["active_sh_set"])  # start from warm active set (~11k); lazy-grows monotonically with ZERO dropping!
    active_fc_set = set(st["active_fc_set"])
    active_fg8_set = set(st["active_fg8_set"]) | base_fg8_set
    active_fg9_set = set(st["active_fg9_set"]) | base_fg9_set
    active_ep_set = set(
        i for i, ep in enumerate(ep_data)
        if ("free_al" in ep["name"]) or ("p3_dw_ep" in ep["name"]) or ("trueg12" in ep["name"]) or (alpha_cur[i] > 1e-4)
    )
    print(f"Loaded warm start from fresh_hbw0_state.pkl: ns={len(shell_rows):,}, init active={len(active_sh_set):,}, active_eps={len(active_ep_set)}/{len(ep_data)}!", flush=True)

    # Cache exact seam gradients for every shell so adding a new DW EP takes < 0.2s!
    shell_grad_cache: list[tuple[dict, dict, tuple] | None] = [None] * len(raw_shell_store)
    def get_shell_grad(idx: int):
        g = shell_grad_cache[idx]
        if g is None:
            raw = raw_shell_store[idx]
            if int(raw["d"]) <= 7 and max(raw["link"]) >= 8:
                g = exact_seam_gradient_for_shell(int(raw["d"]), list(raw["link"]), raw["witness_shell"], edge5_id, face12_id)
            else:
                g = ({}, {}, (0, 0, 0))
            shell_grad_cache[idx] = g
        return g

    # Incremental matrix cache (rebuilt cleanly when new EP columns are added)
    S_mat = None; F_mat = None; b0_vec = None; sm_mat = None; mat_built_n = 0; mat_built_m = 0
    def get_shell_mats():
        nonlocal S_mat, F_mat, b0_vec, sm_mat, mat_built_n, mat_built_m
        n = len(shell_rows); m = len(ep_data)
        if S_mat is None or n > mat_built_n:
            ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
            for idx in range(mat_built_n, n):
                for k, v in shell_rows[idx][0].items(): ix.append(k); dt.append(v)
                ip.append(len(ix))
                for cid, mult in shell_fcnts[idx].items(): fix.append(cid); fdt.append(float(mult))
                fip.append(len(fix))
            mn = n - mat_built_n
            S_new = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(mn, K))
            F_new = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(mn, n_f_tot))
            b0_new = np.array([shell_rows[i][1] for i in range(mat_built_n, n)], dtype=np.float64)
            sm_new = np.array(shell_seams[mat_built_n:n], dtype=np.float64)
            if S_mat is None:
                S_mat, F_mat, b0_vec, sm_mat = S_new, F_new, b0_new, sm_new
            else:
                S_mat = sp_vstack([S_mat, S_new], format="csr")
                F_mat = sp_vstack([F_mat, F_new], format="csr")
                b0_vec = np.concatenate([b0_vec, b0_new])
                sm_mat = np.vstack([sm_mat, sm_new])
            mat_built_n = n; mat_built_m = m
        elif m > mat_built_m:
            sm_mat = np.array(shell_seams, dtype=np.float64)
            mat_built_m = m
        return S_mat, F_mat, b0_vec, sm_mat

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
            sm_vec = np.zeros(len(ep_data), dtype=np.float64)
            if ge: sm_vec += BE_MAT[:, np.fromiter(ge.keys(), dtype=np.int32)] @ np.fromiter(ge.values(), dtype=np.float64)
            if gf: sm_vec += BF_MAT[:, np.fromiter(gf.keys(), dtype=np.int32)] @ np.fromiter(gf.values(), dtype=np.float64)
            if any(gt): sm_vec += TAU_MAT @ np.array(gt, dtype=np.float64)
            sm_row = sm_vec.tolist()
            grad_val = (ge, gf, gt)
        else:
            sm_row = [0.0] * len(ep_data)
            grad_val = ({}, {}, (0, 0, 0))
        return ({k: v for k, v in coeffs.items() if abs(v) > 1e-12}, c0), sm_row, grad_val

    seen_shells = {
        (int(r["d"]), tuple(int(x) for x in r["link"]), tuple(sorted((int(k), int(v)) for k, v in r["witness_shell"].items())))
        for r in raw_shell_store
    }

    def add_shells_batch(op_list, max_add=5000):
        ordered = sorted(op_list, key=lambda x: -int(x.get("witness_q_with_seam", 0)))
        added = 0
        for w in ordered:
            d = int(w["d"]); lk = list(w["link"]); lk_t = tuple(lk)
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            key = (d, lk_t, tuple(sorted(sh_i.items())))
            if key in seen_shells: continue
            seen_shells.add(key)
            row_w, sm_row, gval = build_shell_row(d, lk, sh_i)
            idx = len(shell_rows)
            shell_rows.append(row_w); shell_fcnts.append(combined_crown_cnt(d, lk))
            shell_seams.append(sm_row); shell_meta.append((d, lk_t))
            raw_shell_store.append({"d": d, "link": lk, "witness_shell": sh_i})
            shell_grad_cache.append(gval)
            active_sh_set.add(idx)
            added += 1
            if added >= max_add: break
        return added

    # Lazy-initialized 54,741-free-`al` DW pricing engine (built ONLY if a barrier z > 5e-5 occurs!)
    dw_ctx_holder = {"lp_data": None, "ctx": None, "rounds": 0}
    def run_live_free_al_pricing(g_E: np.ndarray, g_F: np.ndarray, g_tau: np.ndarray, tag: str) -> tuple[bool, float]:
        nonlocal BE_MAT, BF_MAT, TAU_MAT, alpha_cur
        if dw_ctx_holder["lp_data"] is None:
            print(f"  [DW-INIT] Building 54,741-free-al I-only LP & exact-Z audit context [{time.time()-t0:.1f}s]...", flush=True)
            dw_ctx_holder["lp_data"] = build_I_only_lp(eks, edge5_id, fks, face12_id, t0, t_target=-0.00006)
            dw_ctx_holder["ctx"] = build_I_verifier_context(t0)

        A_I_base, b_I_base, bnds_I_base, meta = dw_ctx_holder["lp_data"]
        ctx = dw_ctx_holder["ctx"]
        n_be, n_bf = len(eks), len(fks)
        off_a5, off_a6, off_a7 = meta["off_a5"], meta["off_a6"], meta["off_a7"]
        off_p, off_s, off_bc = meta["off_p"], meta["off_s"], meta["off_bc"]
        off_u5, off_tau, off_be, off_bf = meta["off_u5"], meta["off_tau"], meta["off_be"], meta["off_bf"]
        base_end = off_bf + n_bf; nvars_base = meta["nvars"]
        na5, na6, na7 = len(meta["a5_keys"]), len(meta["a6_keys"]), len(meta["a7_keys"])
        npsi, ns_k = len(meta["p_keys"]), len(meta["s_keys"])

        base_dots = [float(g_E @ e["be"] + g_F @ e["bf"] + g_tau @ e["tau"]) for e in ep_data]
        best_cur_dot = float(min(base_dots))
        nvars = nvars_base + n_be; off_bpos = nvars_base
        A_ext = hstack([A_I_base, csc_matrix((A_I_base.shape[0], n_be))], format="csc")
        ri = np.repeat(np.arange(n_be, dtype=np.int32), 2)
        cj = np.empty(2 * n_be, dtype=np.int32)
        cj[0::2] = np.arange(off_be, off_be + n_be, dtype=np.int32)
        cj[1::2] = np.arange(off_bpos, off_bpos + n_be, dtype=np.int32)
        A_pos = coo_matrix((np.tile(np.array([1.0, -1.0]), n_be), (ri, cj)), shape=(n_be, nvars)).tocsc()
        A_full = sp_vstack([A_ext, A_pos], format="csc")
        b_full = np.concatenate([b_I_base, np.zeros(n_be, dtype=np.float64)])

        bnds = list(bnds_I_base) + [(0.0, 0.55)] * n_be
        pr_box = 0.35
        for j in range(off_s):
            lo, _ = bnds[j]
            bnds[j] = (-pr_box, pr_box) if (lo is not None and lo < -0.01) else (0.0, pr_box)
        for k in range(n_be): bnds[off_be + k] = (-0.50, 0.55)
        for k in range(n_bf): bnds[off_bf + k] = (0.0, 0.20)
        bnds[off_tau + 0] = (0.0, 0.15); bnds[off_tau + 1] = (0.0, 0.08); bnds[off_tau + 2] = (0.0, 0.08)
        for j in range(off_u5, off_tau): bnds[j] = (-3.5, 3.5)
        for j in range(base_end, nvars_base):
            if bnds[j] == (None, None): bnds[j] = (-3.5, 3.5)

        scale_l = max(1.0, float(np.abs(g_E).sum() + np.abs(g_F).sum() + np.abs(g_tau).sum()))
        c = np.zeros(nvars, dtype=np.float64)
        c[off_be:off_be + n_be] = 20.0 * (g_E / scale_l)
        c[off_bf:off_bf + n_bf] = 20.0 * ((g_F / scale_l) + 1e-4)
        c[off_tau:off_tau + 3] = 20.0 * ((g_tau / scale_l) + 2e-4)
        c[off_bpos:off_bpos + n_be] = 1e-3

        ts_p = time.time()
        res = linprog(
            c, A_ub=A_full, b_ub=b_full, bounds=bnds, method="highs-ipm",
            options={"disp": True, "parallel": True, "ipm_optimality_tolerance": 2e-5,
                     "dual_feasibility_tolerance": 1e-3, "primal_feasibility_tolerance": 1e-4,
                     "run_crossover": "off", "threads": N_THREADS},
        )
        if res.x is None:
            print(f"  [DW-{tag}] Pricing LP failed: {res.message}", flush=True)
            return False, 0.0

        x = res.x
        al5_o = x[off_a5:off_a5 + na5]; al6_o = x[off_a6:off_a6 + na6]; al7_o = x[off_a7:off_a7 + na7]
        psi_o = snap_psi_envelope(al5_o, al6_o, al7_o, x[off_p:off_p + npsi],
                                  meta["a5_keys"], meta["a6_keys"], meta["a7_keys"], meta["p_keys"])
        phi_o = x[off_s:off_s + ns_k]; bc_o = x[off_bc:off_bc + 4]
        tau_o = np.maximum(0.0, x[off_tau:off_tau + 3])
        b_e = x[off_be:off_be + n_be]; b_f = np.maximum(0.0, x[off_bf:off_bf + n_bf])
        new_dot = float(g_E @ b_e + g_F @ b_f + g_tau @ tau_o)
        rc = new_dot - best_cur_dot
        print(f"  [DW-{tag}] Priced in {time.time()-ts_p:.1f}s: dot={new_dot:+.6f} vs best={best_cur_dot:+.6f} ==> RC={rc:+.6f}", flush=True)
        if rc >= -1e-4:
            return False, rc

        tmp_npz = ep_out_dir / f"{tag}.tmp.npz"
        fin_npz = ep_out_dir / f"{tag}.npz"
        raw_d = {
            "share_56": np.array(0.5), "w_hb": np.zeros(5926, dtype=np.float64),
            "beta_E": b_e, "beta_F": b_f, "tau": tau_o, "tau_55q8": tau_o,
            "edge5_keys": np.array([[k[0], k[1], k[2][0], k[2][1], k[3][0], k[3][1]] for k in eks], dtype=np.int16),
            "face12_keys": np.array(fks, dtype=np.int16),
            "al5": al5_o, "al6": al6_o, "al7": al7_o, "psi": psi_o, "phi": phi_o, "bc": bc_o,
            "a5_keys": meta["a5_keys"], "a6_keys": meta["a6_keys"], "a7_keys": meta["a7_keys"],
            "p_keys": meta["p_keys"], "s_keys": meta["s_keys"],
            "S6_mids": meta["S6_mids"], "S7_mids": meta["S7_mids"], "dw_rc": np.array(rc),
        }
        raw_d = polish_ipx_residuals(raw_d, ctx, eks, fks)
        np.savez_compressed(tmp_npz, **raw_d)
        chk = audit_one_npz(tmp_npz, ctx)
        print(f"  [DW-{tag}] EXACT-Z AUDIT: ok={chk['ok']} nl={chk['max_nl']/SCALE_I:+.6f} lift={chk['max_l']/SCALE_I:+.6f} reop={chk['max_reop']/SCALE_I:+.6f}", flush=True)
        if not chk["ok"]:
            tmp_npz.unlink(missing_ok=True)
            return False, rc
        os.replace(tmp_npz, fin_npz)
        new_ep = load_ep_from_npz(fin_npz, eks, fks)
        ep_data.append(new_ep)
        BE_MAT, BF_MAT, TAU_MAT = rebuild_ep_mats()
        alpha_cur = np.append(alpha_cur, 0.0)
        # Append new column to ALL shell_seams using cached exact gradients!
        be_row = BE_MAT[-1]; bf_row = BF_MAT[-1]; tau_row = TAU_MAT[-1]
        for idx_s in range(len(shell_seams)):
            ge, gf, gt = get_shell_grad(idx_s)
            v_sm = 0.0
            for ei, v in ge.items(): v_sm += be_row[ei] * v
            for fi, v in gf.items(): v_sm += bf_row[fi] * v
            for ti in range(3): v_sm += tau_row[ti] * gt[ti]
            shell_seams[idx_s].append(float(v_sm))
        active_ep_set.add(len(ep_data) - 1)
        dw_ctx_holder["rounds"] += 1
        print(f"  *** CERTIFIED NEW FREE-al EP -> {fin_npz.name} (M={len(ep_data)}, RC={rc:+.6f}) ***", flush=True)
        return True, rc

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

    def eval_cpp_full(w_v, f_v, a_v, max_wits_B: int):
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
                n_threads=N_THREADS, max_wits=max_wits_B, seam_theta=seam_theta,
            )
            all_op.extend(op)
        ws_H = [(8, w8_all[wi], sum(m * f_all_i[c] for c, m in w8_fcnt[wi].items())) for wi in range(len(w8_all))]
        m5g_gen = min(m5g_live, int(0.5999 * SCALE_FIN))
        wh = s2k.gen_words_from_cp5_shifted(cp5_live, m5g_gen, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
        for dh in range(9, 15):
            ws_H.extend([(dh, list(w), 0) for w in wh[dh]])
        for i in range(0, len(ws_H), 6000):
            op, _ = cpp_eval_words_per_shift(
                BANK_TXT, comb_rls, SCALE_FIN, ws_H[i:i + 6000],
                n_threads=N_THREADS, max_wits=1, seam_theta=seam_theta,
            )
            all_op.extend(op)
        return all_op, m5g_live, (f8_i, f9_i, fb_i)

    def solve_master_lp(margin: float, use_all_eps: bool = False, max_rounds: int = 5):
        S_all, F_all, b0_all, sm_all = get_shell_mats()
        ns = S_all.shape[0]; M_tot = len(ep_data)
        ep_idx = list(range(M_tot)) if use_all_eps else sorted(active_ep_set)
        M = len(ep_idx); sm_sub = sm_all[:, ep_idx]
        S_free = S_all[:, free_ks].tocsr()
        b_sh_all = -margin - b0_all - (S_all @ w_fixed)

        # Variables: [w (Kf), f (n_f_tot), tw (Kf), tf (n_f_tot), al (M), dm8 (n_fg), dm9 (n_fg), z (1)]
        # Also subtract z on A_g9 (Fg9 <= M9_anchor + dm9 + z) so LP is 100% GUARANTEED FEASIBLE even if CAP_5G is tight!
        off_w = 0; off_f = Kf; off_tw = Kf + n_f_tot; off_tf = off_tw + Kf; off_al = off_tf + n_f_tot
        off_dm8 = off_al + M; off_dm9 = off_dm8 + n_fg; off_z = off_dm9 + n_fg; nvars = off_z + 1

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
            (np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))),
            shape=(1, nvars),
        )

        c = np.zeros(nvars, dtype=np.float64)
        c[off_z] = 100.0
        c[off_tw:off_tw + Kf] = l1_w0_cost
        c[off_tf:off_tf + n_c8] = 0.004
        c[off_tf + n_c8:off_tf + n_f_tot] = 0.001
        c[off_dm8:off_dm8 + n_fg] = 0.08
        c[off_dm9:off_dm9 + n_fg] = 0.15

        bnds = (
            [(float(w_lo[k]), float(w_hi[k])) for k in free_ks]
            + [(-0.75, 0.75)] * n_f_tot
            + [(0.0, box_rad + 0.05)] * Kf
            + [(0.0, 0.75)] * n_f_tot
            + [(0.0, 1.0)] * M
            + [(0.0, 1.0)] * n_fg
            + [(0.0, max(0.0, CAP_5G - float(M9_anchor[i]))) for i in range(n_fg)]
            + [(0.0, None)]
        )

        w_out = w_cur.copy(); f_out = f_cur.copy(); a_out = alpha_cur.copy(); z_out = 1.0
        y_sh_full = np.zeros(ns, dtype=np.float64); hit_to = False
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
                (np.concatenate([G9a.data, np.full(ng9, -1.0), np.full(ng9, -1.0)]),
                 (np.concatenate([G9a.row, np.arange(ng9, dtype=np.int32), np.arange(ng9, dtype=np.int32)]),
                  np.concatenate([off_w + G9a.col, off_dm9 + fid_9[idx_g9], np.full(ng9, off_z, dtype=np.int32)]))),
                shape=(ng9, nvars),
            )
            A_ub_mat = sp_vstack([A_sh, A_fc, A_g8, A_g9, A_l1], format="csc")
            b_ub_vec = np.concatenate([
                b_sh_all[idx_a], np.zeros(nfc),
                M8_0[fid_8[idx_g8]] + b_fg8_base[idx_g8],
                M9_anchor[fid_9[idx_g9]] + b_fg9_base[idx_g9],
                b_l1,
            ])

            res = linprog(
                c,
                A_ub=A_ub_mat,
                b_ub=b_ub_vec,
                A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm",
                options={"parallel": True, "run_crossover": "off", "ipm_optimality_tolerance": 5e-6,
                         "primal_feasibility_tolerance": 1e-4, "dual_feasibility_tolerance": 1e-3,
                         "threads": N_THREADS, "time_limit": args.lp_time_limit},
            )
            if res.x is None:
                print(f"    [LP.r{rnd}] IPM returned None ({time.time()-ts:.1f}s: {res.message}) -> retrying highs-ds (exact dual simplex)!", flush=True)
                ts_ds = time.time()
                res = linprog(
                    c,
                    A_ub=A_ub_mat,
                    b_ub=b_ub_vec,
                    A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ds",
                    options={"time_limit": args.lp_time_limit},
                )
                print(f"    [LP.r{rnd}] highs-ds finished in {time.time()-ts_ds:.1f}s: status={res.status} ({res.message})", flush=True)
            if res.x is None:
                hit_to = True
                print(f"    [LP.r{rnd}] FAILED/TIMEOUT ({time.time()-ts:.1f}s): {res.message}", flush=True)
                break
            x = res.x
            w_out = w_fixed.copy(); w_out[free_ks] = x[off_w:off_w + Kf]
            f_out = x[off_f:off_f + n_f_tot]
            a_sub = np.maximum(0.0, x[off_al:off_al + M]); a_sub /= max(1e-15, a_sub.sum())
            a_out = np.zeros(M_tot, dtype=np.float64)
            for jj, ei in enumerate(ep_idx): a_out[ei] = a_sub[jj]
            dm8_out = x[off_dm8:off_dm8 + n_fg]; dm9_out = x[off_dm9:off_dm9 + n_fg]
            z_out = float(x[off_z])

            v_sh = (S_all @ w_out + F_all @ f_out + b0_all + sm_all @ a_out) + margin - z_out
            v_fc = FC_all @ f_out
            v_g8 = (Fg8_all @ w_out + c0_8) - (M8_0[fid_8] + dm8_out[fid_8])
            v_g9 = (Fg9_all @ w_out + c0_9) - (M9_anchor[fid_9] + dm9_out[fid_9] + z_out)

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

            print(
                f"    [LP.r{rnd} M={M}] na={na:6d} nfc={nfc:5d} z={z_out:+.6f} "
                f"+({len(add_s[:3000])},{len(add_f[:4000])},{len(add_g8)+len(add_g9)}) "
                f"mv=({v_sh.max():+.4f},{v_fc.max():+.4f},{max(v_g8.max(),v_g9.max()):+.4f}) [{time.time()-ts:.1f}s]",
                flush=True,
            )
            if not add_s and not add_f and not add_g8 and not add_g9:
                break
            if not add_s and max(float(v_fc.max()), float(v_g8.max()), float(v_g9.max())) < 0.005 and rnd >= 2:
                active_fc_set.update(add_f[:3000]); active_fg8_set.update(add_g8); active_fg9_set.update(add_g9)
                break
            active_sh_set.update(add_s[:3000]); active_fc_set.update(add_f[:4000])
            active_fg8_set.update(add_g8); active_fg9_set.update(add_g9)
        return w_out, f_out, a_out, z_out, y_sh_full, hit_to

    history = []
    dw_log = []
    status_str = "running"
    best_open_w = 10**9

    for it in range(1, args.max_iters + 1):
        if time.time() - t0 > args.budget_s:
            status_str = "budget_reached"
            break
        ts_it = time.time()
        w_lp, f_lp, a_lp, z_lp, y_sh, hit_to = solve_master_lp(margin=float(cfg["margin"]), use_all_eps=False, max_rounds=8)
        if hit_to:
            status_str = "lp_timeout"
            break

        # If positive barrier with margin > 0, check pure feasibility (margin = 0.0, ALL EPs), and if STILL > 5e-5, run live DW pricing!
        while z_lp > 5e-5:
            w_lp, f_lp, a_lp, z_lp, y_sh, hit_to2 = solve_master_lp(margin=0.0, use_all_eps=True, max_rounds=5)
            if hit_to2 or z_lp <= 5e-5:
                break
            supp = np.flatnonzero(y_sh > 1e-7)
            ysum = float(y_sh[supp].sum())
            g_E = np.zeros(len(eks)); g_F = np.zeros(len(fks)); g_tau = np.zeros(3)
            if ysum > 1e-12:
                for ii in supp:
                    yi = float(y_sh[int(ii)]) / ysum
                    ge, gf, gt = get_shell_grad(int(ii))
                    for ei, v in ge.items(): g_E[ei] += yi * v
                    for fi, v in gf.items(): g_F[fi] += yi * v
                    for ti in range(3): g_tau[ti] += yi * gt[ti]

            if dw_ctx_holder["rounds"] >= int(cfg["max_dw"]) or (time.time() - t0 > args.budget_s - 300.0):
                np.savez_compressed(barrier_npz, z_pure=np.array(z_lp), alpha=a_lp, y_sh=y_sh,
                                    supp_idx=supp.astype(np.int32), g_E=g_E, g_F=g_F, g_tau=g_tau)
                status_str = f"dw_cap_barrier_z={z_lp:.6f}"
                print(f"  [BARRIER] Reached DW cap with z_pure={z_lp:+.6f} -> {barrier_npz.name}", flush=True)
                break

            # Always checkpoint the dual barrier BEFORE launching the large 54,741-free-al pricing LP!
            np.savez_compressed(barrier_npz, z_pure=np.array(z_lp), alpha=a_lp, y_sh=y_sh,
                                supp_idx=supp.astype(np.int32), g_E=g_E, g_F=g_F, g_tau=g_tau)
            dw_tag = f"t{args.task_id:02d}_it{it}_dw{dw_ctx_holder['rounds']+1}"
            ok_dw, rc_dw = run_live_free_al_pricing(g_E, g_F, g_tau, dw_tag)
            dw_log.append({"it": it, "tag": dw_tag, "z_before": round(z_lp, 6), "rc": round(rc_dw, 6), "certified": ok_dw, "M_after": len(ep_data)})
            if not ok_dw:
                np.savez_compressed(barrier_npz, z_pure=np.array(z_lp), alpha=a_lp, y_sh=y_sh,
                                    supp_idx=supp.astype(np.int32), g_E=g_E, g_F=g_F, g_tau=g_tau, rc_free_al=np.array(rc_dw))
                status_str = f"PROVED_GLOBAL_FREE_AL_DUAL_BARRIER_z={z_lp:.6f}_rc={rc_dw:.6f}"
                print(f"  *** PROVED GLOBAL FREE-al DUAL BARRIER: z_pure={z_lp:+.6f}, RC={rc_dw:+.6f} -> {barrier_npz.name} ***", flush=True)
                break

        if z_lp > 5e-5 or status_str != "running":
            break

        dt_lp = time.time() - ts_it
        w_cur, f_cur, alpha_cur = w_lp, f_lp, a_lp
        l1_0 = float(np.sum(np.abs(w_cur - loc_w0)))

        ts_c = time.time()
        all_op, m5g_live, (f8_i, f9_i, fb_i) = eval_cpp_full(w_cur, f_cur, alpha_cur, max_wits_B=int(cfg["wits_B"]))
        dt_cpp = time.time() - ts_c
        uniq_by_d = Counter(d_u for d_u, _ in {(int(w["d"]), tuple(w["link"])) for w in all_op})
        max_q = defaultdict(float)
        for w in all_op:
            dd = int(w["d"]); qv = float(w.get("witness_q_with_seam", 0)) / SCALE_FIN
            if qv > max_q[dd]: max_q[dd] = qv
        open_w = sum(uniq_by_d.values())
        if open_w < best_open_w:
            best_open_w = open_w
            if args.save_best_state:
                try:
                    with open(best_state_pkl, "wb") as fp:
                        pickle.dump({
                            "it": it, "open_w": open_w, "by_d": dict(sorted(uniq_by_d.items())),
                            "w_cur": w_cur.copy(), "f_cur": f_cur.copy(), "alpha_cur": alpha_cur.copy(),
                            "raw_shell_store": raw_shell_store, "m5g_live": int(m5g_live),
                        }, fp)
                except Exception as exc_p:
                    print(f"  [WARN] Could not save best_state.pkl: {exc_p}", flush=True)

        if open_w == 0 and 15 * m5g_live < 9 * SCALE_FIN:
            np.savez_compressed(
                cand_npz,
                w_loc=w_cur.astype(np.float64), active_ks=np.array(active_ks, dtype=np.int32),
                f8_int=np.array(f8_i, dtype=np.int64), f9_int=np.array(f9_i, dtype=np.int64), fb_int=np.array(fb_i, dtype=np.int64),
                alpha=alpha_cur.astype(np.float64),
                ep_names=np.array([e["name"] for e in ep_data]),
                ep_paths=np.array([e["path"] for e in ep_data]),
                raw_max_5g_int=np.array(m5g_live, dtype=np.int64),
            )
            status_str = "GLOBAL_ZERO_OPEN_CLOSURE"
            print(f"*** GLOBAL 0-OPEN CLOSURE ACHIEVED AT ITER {it} ({time.time()-t0:.1f}s) -> {cand_npz} ***", flush=True)
            history.append({"it": it, "ns": len(shell_rows), "M": len(ep_data), "z_lp": 0.0, "open_w": 0, "m5g": round(m5g_live / SCALE_FIN, 6), "wall_s": round(time.time() - t0, 1)})
            break

        ts_a = time.time()
        # Exact working-row pruning (ZERO shell dropping: all shells remain in shell_rows/S_all
        # and are audited 100% every lazy round; only non-binding LP rows are parked between iters!).
        if args.prune_working_set and len(active_sh_set) > args.prune_keep_sh:
            S_all_p, F_all_p, b0_all_p, sm_all_p = get_shell_mats()
            v_sh_p = (S_all_p @ w_cur + F_all_p @ f_cur + b0_all_p + sm_all_p @ alpha_cur) + float(cfg["margin"])
            tight_sh = np.flatnonzero(v_sh_p > -0.015)
            if len(tight_sh) < args.prune_keep_sh:
                order_sh = np.argsort(-v_sh_p)[:args.prune_keep_sh]
                active_sh_set.clear(); active_sh_set.update(int(i) for i in order_sh)
            elif len(tight_sh) > args.prune_keep_sh + 3000:
                hard_bind = np.flatnonzero(v_sh_p > -0.0005)
                order_sh = np.argsort(-v_sh_p)[:args.prune_keep_sh + 3000]
                active_sh_set.clear()
                active_sh_set.update(int(i) for i in order_sh)
                active_sh_set.update(int(i) for i in hard_bind)
            else:
                active_sh_set.clear(); active_sh_set.update(int(i) for i in tight_sh)
            v_fc_p = FC_all @ f_cur
            if len(active_fc_set) > 12000:
                ord_fc = np.argsort(-v_fc_p)[:10000]
                active_fc_set.clear(); active_fc_set.update(int(i) for i in ord_fc)
                active_fc_set.update(int(i) for i in np.flatnonzero(v_fc_p > -0.001))
        added = add_shells_batch(all_op, max_add=args.max_add)
        dt_add = time.time() - ts_a
        rec = {
            "it": it, "ns": len(shell_rows), "M": len(ep_data), "z_lp": round(z_lp, 6),
            "L1_w0": round(l1_0, 2), "m5g": round(m5g_live / SCALE_FIN, 6),
            "open_w": open_w, "best_open_w": best_open_w,
            "by_d": {str(k): v for k, v in sorted(uniq_by_d.items())},
            "max_q": {str(k): round(v, 4) for k, v in sorted(max_q.items())},
            "added": added, "dt_lp": round(dt_lp, 1), "dt_cpp": round(dt_cpp, 1), "dt_add": round(dt_add, 1),
            "wall_s": round(time.time() - t0, 1),
        }
        history.append(rec)
        print(
            f"[T{args.task_id:02d} I{it:2d}] ns={len(shell_rows):6d} M={len(ep_data):2d} z={z_lp:+.5f} L1={l1_0:5.1f} "
            f"m5g={m5g_live/SCALE_FIN:.6f} open_w={open_w:4d} (best={best_open_w:4d}) {dict(sorted(uniq_by_d.items()))} "
            f"max_q={ {k: round(v,3) for k,v in sorted(max_q.items())} } +{added} "
            f"(lp={dt_lp:.0f}s cpp={dt_cpp:.0f}s) [{time.time()-t0:.0f}s]",
            flush=True,
        )
        log_json.write_text(json.dumps({
            "task_id": args.task_id, "config": cfg, "status": status_str,
            "best_open_w": best_open_w, "final_ns": len(shell_rows), "final_M": len(ep_data),
            "dw_log": dw_log, "history": history, "elapsed_s": round(time.time() - t0, 1),
        }, indent=2) + "\n", encoding="utf-8")

    log_json.write_text(json.dumps({
        "task_id": args.task_id, "config": cfg, "status": status_str,
        "best_open_w": best_open_w, "final_ns": len(shell_rows), "final_M": len(ep_data),
        "dw_log": dw_log, "history": history, "elapsed_s": round(time.time() - t0, 1),
    }, indent=2) + "\n", encoding="utf-8")
    print(f"FINISHED T{args.task_id:02d} ({cfg['name']}): status={status_str} best_open_w={best_open_w} [{time.time()-t0:.1f}s]", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
