#!/usr/bin/env python3
"""
Fast Bounded-Time Paper 3 Global Closure Solver (Diagonal-L1 No-Split LP + 16-Thread C++ B&B).

Key speedups over `run_priority3_joint_solver.py` (10x-15x faster per iteration):
  1. Diagonal-L1 anchor (`t_w >= |w - w_anc|`, `t_f >= |f - f_anc|`) WITHOUT `wp - wm` splitting
     in `A_sh`, `A_fc`, `A_g9` -> cuts `nnz` in half (`~1.2M` vs `~2.5M`), dropping HiGHS IPM from
     `140-210s` down to `12-25s` per call while preventing unregularized corner jumps.
  2. Active EP subset (`M_sub`, all Track A free-`al` + `p3_dw_ep` + top anchor EPs) with exact
     full-`M=50` reduced-cost column check whenever `z > 1e-4`.
  3. 16-thread untruncated C++ B&B (`node_cap = 0`, `~1.6s` for all `d=5..7`, `~10s` for `d=8`).
  4. Strict per-call HiGHS `time_limit` (`45s`), total wall-clock cap, and automatic stall /
     dual-barrier quick-kill watchdogs so runtime never blows up silently.
  5. Isolated checkpointing (`fast_closure_state.pkl`, `fast_closure_log.json`); on global
     `0`-open closure (`d=5..14` + `15*m5g < 9*SCALE`), exports
     `diag_alt_solvers/candidate_global_solution.npz` matching `handoff_runner.py --sol-path`.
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
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import (
    load_crown12_9BB, load_crown12_BBB,
    corner_9bb_ids_for_word, corner_bbb_ids_for_word,
)
from solve_paper3_v8_zero_gap_5g_dw import VETTED_TPL_NAMES, load_ep_from_npz, FG_CACHE_PKL, STATE_PKL
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
ALT_STATE_PKL = ALT / "alt_v8_state.pkl"
FAST_STATE_PKL = ALT / "fast_closure_state.pkl"
FAST_LOG_JSON = ALT / "fast_closure_log.json"
CAND_NPZ = ALT / "candidate_global_solution.npz"
BARRIER_NPZ = ALT / "fast_dual_barrier.npz"

SCALE_FIN = 720_720
CAP_5G = 0.59880
N_CPP_THREADS = 16
N_LP_THREADS = 8


def main() -> int:
    ap = argparse.ArgumentParser(description="Fast bounded-time Paper 3 cutting-plane closure solver.")
    ap.add_argument("--budget-s", type=float, default=300.0, help="Total wall-clock budget in seconds.")
    ap.add_argument("--max-iters", type=int, default=20, help="Maximum outer cutting-plane iterations.")
    ap.add_argument("--lp-time-limit", type=float, default=45.0, help="Hard per-HiGHS-call time limit in seconds.")
    ap.add_argument("--max-na", type=int, default=12000, help="Max active shells kept between outer iterations.")
    ap.add_argument("--margin", type=float, default=0.0, help="Strict negative margin on active shells.")
    ap.add_argument("--unfreeze-f-every", type=int, default=5, help="Unfreeze crown vars f every N iters (or if z>1e-4).")
    ap.add_argument("--full-sweep-every", type=int, default=4, help="Run full d=5..14 C++ sweep every N iters.")
    ap.add_argument("--fresh", action="store_true", help="Ignore fast_closure_state.pkl and bootstrap from alt_v8_state.pkl.")
    args = ap.parse_args()

    t0 = time.time()
    ALT.mkdir(parents=True, exist_ok=True)
    print(
        f"=== FAST PAPER 3 CLOSURE SOLVER (budget={args.budget_s:.0f}s, max_iters={args.max_iters}, "
        f"lp_cap={args.lp_time_limit:.0f}s, max_na={args.max_na}) ===",
        flush=True,
    )

    # 1. Load all certified EPs (baseline + VETTED + all new_dw_eps/*.npz)
    _, eks, fks, ep_data_all = load_tightened_eps()
    edge5_id = {k: i for i, k in enumerate(eks)}
    face12_id = {k: i for i, k in enumerate(fks)}
    by_name = {ep["name"]: ep for ep in ep_data_all}
    for name in VETTED_TPL_NAMES:
        p = EXP / name
        if p.exists() and name not in by_name:
            by_name[name] = load_ep_from_npz(p, eks, fks)
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in by_name:
            by_name[p.name] = load_ep_from_npz(p, eks, fks)

    # 2. Load checkpoint (fast_closure_state.pkl -> alt_v8_state.pkl -> paper3_v8_state.pkl)
    if (not args.fresh) and FAST_STATE_PKL.exists():
        src_pkl = FAST_STATE_PKL
    elif ALT_STATE_PKL.exists():
        src_pkl = ALT_STATE_PKL
    else:
        src_pkl = STATE_PKL

    with open(src_pkl, "rb") as f:
        st = pickle.load(f)
    shell_rows = list(st["shell_rows"])
    shell_fcnts = list(st["shell_fcnts"])
    shell_seams = [list(r) for r in st["shell_seams"]]
    shell_meta = list(st["shell_meta"])
    raw_shell_store = list(st["raw_shell_store"])
    w_prev = st["w_prev"].astype(np.float64)
    f_prev = st["f_prev"].astype(np.float64)
    alpha_prev = st["alpha_prev"].astype(np.float64)
    st_ep_names = list(st["ep_names"])
    active_sh_set = set(int(i) for i in st["active_sh_set"])
    active_fc_set = set(int(i) for i in st["active_fc_set"])
    active_fg9_set = set(int(i) for i in st["active_fg9_set"])
    act_by_d = {int(d): set(s) for d, s in st["act_by_d"].items()}
    for d in range(8, 15):
        act_by_d.setdefault(d, set())

    ep_data = [by_name[nm] for nm in st_ep_names]
    seen_ep = set(st_ep_names)
    extra_eps = []
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in seen_ep:
            ep_data.append(by_name[p.name])
            extra_eps.append(by_name[p.name])
            seen_ep.add(p.name)
    if extra_eps:
        print(f"Appending {len(extra_eps)} EPs from new_dw_eps: {[e['name'] for e in extra_eps]}", flush=True)
        ep_wc = {}
        for idx, raw in enumerate(raw_shell_store):
            d = int(raw["d"])
            lk = list(raw["link"])
            sh_i = raw["witness_shell"]
            for ep in extra_eps:
                if d <= 7 and max(lk) >= 8:
                    wk = (ep["name"], d, tuple(lk))
                    if wk not in ep_wc:
                        ep_wc[wk] = exact_seam_terms_for_word(d, lk, ep["be_lp"], ep["bf_lp"], ep["tau_lp"])
                    val = sum(ws for ws, cs in ep_wc[wk] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
                else:
                    val = 0.0
                shell_seams[idx].append(val)
        alpha_prev = np.concatenate([alpha_prev, np.zeros(len(extra_eps), dtype=np.float64)])
    M = len(ep_data)
    ep_names = [e["name"] for e in ep_data]
    # Prebuild vectorized seam matrices for O(1) dot product across all M EPs (71s -> ~1.5s!)
    BE_MAT = np.array([[float(ep["be_lp"][k]) / SCALE_FIN for k in eks] for ep in ep_data], dtype=np.float64)  # (M, n_be)
    BF_MAT = np.array([[float(ep["bf_lp"][k]) / SCALE_FIN for k in fks] for ep in ep_data], dtype=np.float64)  # (M, n_bf)
    TAU_MAT = np.array([[float(v) / SCALE_FIN for v in ep["tau_lp"]] for ep in ep_data], dtype=np.float64)     # (M, 3)
    print(f"Loaded {src_pkl.name}: {len(shell_rows):,} shells, M={M} EPs [{time.time()-t0:.1f}s]", flush=True)

    # 3. Build crowns, basis, box bounds, Fg9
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

    b8367, _, _, _ = build_airtight_hb_basis_8367()
    K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
    K_full = len(hb_basis)
    hb_w0_arr = np.array([float(x) for x in hb_w0], dtype=np.float64)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]
    rsst8_plain = defaultdict(list)
    for rl in rsst8_rls_10:
        rsst8_plain[rl[0]].append(rl)

    is_nu8_f = np.array([hb_basis[k][1] == 8 for k in range(K_full)], dtype=bool)
    hits_8_f = np.zeros(K_full, dtype=bool)
    hits_9_f = np.zeros(K_full, dtype=bool)
    has_sp3_f = np.zeros(K_full, dtype=bool)
    has_hf_f = np.zeros(K_full, dtype=bool)
    tier_f = np.zeros(K_full, dtype=np.int32)
    is_hat5_only_f = np.zeros(K_full, dtype=bool)
    for k, sc in enumerate(hb_basis):
        for ck, v in sc[3]:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8_f[k] = True
                if v[2] >= 9: hits_9_f[k] = True
            if ck == ".sp" and v[0] == 3: has_sp3_f[k] = True
            if ck in (".hat", ".fan"): has_hf_f[k] = True
        if has_hf_f[k]:
            is_b = all(
                (v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
                for ck, v in sc[3] if ck in (".hat", ".fan")
            )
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
    K_nb = len(active_nb)
    K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]
    loc_units = [unit_rules_full[k] for k in active_ks]
    loc_is_nu8 = is_nu8_f[active_ks]
    loc_h9 = hits_9_f[active_ks]
    loc_is_h23 = np.arange(K) >= K_nb
    loc_w0 = hb_w0_arr[active_ks].copy()
    loc_hitsH = (hits_8_f | hits_9_f)[active_ks]
    loc_is_w0nz = np.abs(loc_w0) > 1e-9
    loc_broad = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks]) & (~loc_is_w0nz)

    unit_by_nu_tgt = defaultdict(list)
    for k_loc, rls in enumerate(loc_units):
        nu = rls[0][0]
        lo = min(rl[2][2][0][0] for rl in rls)
        hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, lo), min(9, hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_loc, rls))

    w_lo = np.empty(K)
    w_hi = np.empty(K)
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
    w_fixed = np.zeros(K, dtype=np.float64)
    w_fixed[nonfree_ks] = w_lo[nonfree_ks]
    Kf = len(free_ks)

    with open(FG_CACHE_PKL, "rb") as f:
        fg_data = pickle.load(f)
    Fg9_all = fg_data["Fg9"]
    c0_9 = fg_data["c0_9"]
    arg9 = fg_data["arg9"]
    Fg9_free = Fg9_all[:, free_ks].tocsr()
    b_fg9_cap = CAP_5G - c0_9 - (Fg9_all @ w_fixed)
    base_fg9_set = set(int(x) for x in arg9.tolist())
    active_fg9_set |= base_fg9_set

    # Crown feasibility matrix FC_all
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
    FC_all = csr_matrix(
        (np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)),
        shape=(len(ip_fc) - 1, n_f_tot),
    )

    # Incremental shell matrix cache
    S_chunks = []; F_chunks = []; b0_chunks = []; sm_chunks = []; d_chunks = []; mat_built = 0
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

    word_cache = {}
    def get_word_data(d: int, lk_t: tuple[int, ...]):
        c_val = word_cache.get((d, lk_t))
        if c_val is not None:
            return c_val
        lk = list(lk_t)
        fit = gfp._make_sym_fitter(d, lk)
        r8_out = []
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None:
                        r8_out.append((-f[0] / 10.0, f[1]))
        r8_in = [[] for _ in range(d)]
        for i in range(d):
            if lk[i] <= 7:
                for rl in rsst8_plain.get(lk[i], ()):
                    f = fit(False, i, rl)
                    if f is not None:
                        r8_in[i].append((+f[0] / 10.0, f[1]))
        b_out = []
        if d <= 8:
            for i in range(d):
                for col, rls in unit_by_nu_tgt.get((d, min(9, lk[i])), ()):
                    for rl in rls:
                        rs = fit(True, i, rl)
                        if rs is not None:
                            b_out.append((col, -1.0, rs[1]))
        b_in = []
        for i in range(d):
            for col, rls in unit_by_nu_tgt.get((lk[i], min(9, d)), ()):
                for rl in rls:
                    rs = fit(False, i, rl)
                    if rs is not None:
                        b_in.append((col, +1.0, rs[1]))
        val = (r8_out, r8_in, b_out, b_in)
        word_cache[(d, lk_t)] = val
        return val

    def build_shell_row(d: int, lk: list[int], sh_i: dict[int, int]):
        r8_out, r8_in, b_out, b_in = get_word_data(d, tuple(lk))
        c0 = float(6 - d)
        for dv, cs in r8_out:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs):
                c0 += dv
        for i in range(d):
            for dv, cs in r8_in[i]:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs):
                    c0 += dv
        coeffs = {}
        for col, sgn, cs in b_out:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs):
                coeffs[col] = coeffs.get(col, 0.0) + sgn
        for col, sgn, cs in b_in:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs):
                coeffs[col] = coeffs.get(col, 0.0) + sgn
        if d <= 7 and max(lk) >= 8:
            ge, gf, gt = exact_seam_gradient_for_shell(d, lk, sh_i, edge5_id, face12_id)
            sm_vec = np.zeros(M, dtype=np.float64)
            if ge:
                ei = np.fromiter(ge.keys(), dtype=np.int32)
                ev_a = np.fromiter(ge.values(), dtype=np.float64)
                sm_vec += BE_MAT[:, ei] @ ev_a
            if gf:
                fi = np.fromiter(gf.keys(), dtype=np.int32)
                fv_a = np.fromiter(gf.values(), dtype=np.float64)
                sm_vec += BF_MAT[:, fi] @ fv_a
            if any(gt):
                sm_vec += TAU_MAT @ np.array(gt, dtype=np.float64)
            sm_row = sm_vec.tolist()
        else:
            sm_row = [0.0] * M
        return ({k: v for k, v in coeffs.items() if abs(v) > 1e-12}, c0), sm_row

    seen_shells = {
        (int(raw["d"]), tuple(int(x) for x in raw["link"]), tuple(sorted((int(k), int(v)) for k, v in raw["witness_shell"].items())))
        for raw in raw_shell_store
    }

    def add_shells_batch(op_list, max_new_activate=3600):
        # Balanced degree-quota prioritization so d<=7, d=8, and d>=9 ALL shrink together!
        by_d = defaultdict(list)
        for w in op_list:
            by_d[int(w["d"])].append(w)
        for dd in by_d:
            by_d[dd].sort(key=lambda x: -int(x.get("witness_q_with_seam", 0)))
        quotas = {5: 500, 6: 600, 7: 700, 8: 1000, 9: 1000, 10: 200, 11: 100, 12: 50, 13: 50, 14: 50}
        ordered = []
        rem = []
        for dd in sorted(by_d.keys()):
            q_d = quotas.get(dd, 500)
            ordered.extend(by_d[dd][:q_d])
            rem.extend(by_d[dd][q_d:])
        rem.sort(key=lambda x: -int(x.get("witness_q_with_seam", 0)))
        ordered.extend(rem)

        added = 0
        new_indices = []
        for w in ordered:
            d = int(w["d"])
            lk = list(w["link"])
            lk_t = tuple(lk)
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            key = (d, lk_t, tuple(sorted(sh_i.items())))
            if key in seen_shells:
                continue
            seen_shells.add(key)
            row_w, sm_row = build_shell_row(d, lk, sh_i)
            idx = len(shell_rows)
            shell_rows.append(row_w)
            shell_fcnts.append(combined_crown_cnt(d, lk))
            shell_seams.append(sm_row)
            shell_meta.append((d, lk_t))
            raw_shell_store.append({"d": d, "link": lk, "witness_shell": sh_i})
            if d >= 8:
                act_by_d[d].add(lk_t)
            added += 1
            new_indices.append(idx)
            if len(new_indices) >= max_new_activate:
                break
        active_sh_set.update(new_indices)
        return added, new_indices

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

    def q_crown(cnt, f_all_i):
        return sum(mult * f_all_i[cid] for cid, mult in cnt.items())

    def blended_seam_int(alpha_v):
        a = np.maximum(0.0, alpha_v)
        a /= max(1e-15, a.sum())
        be = np.zeros(len(eks)); bf = np.zeros(len(fks)); tau = np.zeros(3)
        for m, am in enumerate(a):
            if am > 1e-12:
                be += float(am) * ep_data[m]["be"]
                bf += float(am) * ep_data[m]["bf"]
                tau += float(am) * ep_data[m]["tau"]
        return (
            {eks[i]: int(math.ceil(float(be[i]) * SCALE_FIN)) + 1 for i in range(len(eks))},
            {fks[i]: max(0, 2 * (int(math.ceil(float(bf[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))},
            [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau.tolist()],
        )

    def cpp_eval_chunked(comb_rls, ws_in, max_wits=1, seam_theta=None, chunk=6000):
        out = []
        for i in range(0, len(ws_in), chunk):
            op, _ = cpp_eval_words_per_shift(
                BANK_TXT, comb_rls, SCALE_FIN, ws_in[i:i + chunk],
                n_threads=N_CPP_THREADS, max_wits=max_wits, seam_theta=seam_theta,
            )
            out.extend(op)
        return out

    # Prebuild word lists
    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    wB_raw = w5_all + w6_all + w7_all
    wB_fcnt = [combined_crown_cnt(d, lk) for d, lk in wB_raw]
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    w8_fcnt = [combined_crown_cnt(8, lk) for lk in w8_all]
    w8_fcnt_map = {tuple(lk): cnt for lk, cnt in zip(w8_all, w8_fcnt)}

    # Active EP subset (always includes Track A free-al, p3_dw_ep, and current nonzero EPs)
    active_ep_set = set(
        i for i, nm in enumerate(ep_names)
        if ("free_al" in nm) or ("p3_dw_ep" in nm) or ("trueg12" in nm) or (alpha_prev[i] > 1e-4)
    )
    if len(active_ep_set) < 8:
        active_ep_set.update(np.argsort(-alpha_prev)[:8].tolist())

    def save_state(history):
        tmp = ALT / "fast_closure_state.pkl.tmp"
        with open(tmp, "wb") as f:
            pickle.dump({
                "w_prev": w_prev, "f_prev": f_prev, "alpha_prev": alpha_prev,
                "ep_names": ep_names, "ep_paths": [e["path"] for e in ep_data],
                "shell_rows": shell_rows, "shell_fcnts": shell_fcnts, "shell_seams": shell_seams,
                "shell_meta": shell_meta, "raw_shell_store": raw_shell_store,
                "active_sh_set": active_sh_set, "active_fc_set": active_fc_set,
                "active_fg8_set": set(), "active_fg9_set": active_fg9_set,
                "act_by_d": act_by_d,
            }, f, protocol=pickle.HIGHEST_PROTOCOL)
        tmp.replace(FAST_STATE_PKL)
        FAST_LOG_JSON.write_text(json.dumps(history, indent=2), encoding="utf-8")

    # Fast Diagonal-L1 No-Split LP Solver (supports freeze_f=True for ~8-12s rounds with 0 FC rows!)
    def solve_fast_lp(
        w_anc: np.ndarray,
        f_anc: np.ndarray,
        a_anc: np.ndarray,
        delta: float = 0.25,
        f_delta: float = 0.20,
        c_tw: float = 0.05,
        c_tf: float = 0.25,
        margin: float = 0.0,
        freeze_f: bool = True,
        use_all_eps: bool = False,
        max_rounds: int = 2,
    ):
        S_all, F_all, b0_all, sm_all, _ = get_shell_mats()
        ns = S_all.shape[0]
        S_free = S_all[:, free_ks].tocsr()
        if freeze_f:
            b_sh_all = -margin - b0_all - (S_all @ w_fixed) - (F_all @ f_anc)
        else:
            b_sh_all = -margin - b0_all - (S_all @ w_fixed)

        ep_idx = list(range(M)) if use_all_eps else sorted(active_ep_set)
        M_u = len(ep_idx)
        sm_sub = sm_all[:, ep_idx]

        if freeze_f:
            off_w = 0
            off_tw = Kf
            off_al = 2 * Kf
            off_z = off_al + M_u
            nvars = off_z + 1
            idx_w = np.arange(Kf, dtype=np.int32)
            A_l1 = csc_matrix(
                (np.concatenate([np.ones(Kf), -np.ones(Kf), -np.ones(Kf), -np.ones(Kf)]),
                 (np.concatenate([idx_w, idx_w, Kf + idx_w, Kf + idx_w]),
                  np.concatenate([idx_w, off_tw + idx_w, idx_w, off_tw + idx_w]))),
                shape=(2 * Kf, nvars),
            )
            b_l1 = np.concatenate([w_anc[free_ks], -w_anc[free_ks]])
            c = np.zeros(nvars, dtype=np.float64)
            c[off_z] = 100.0
            c[off_tw:off_tw + Kf] = c_tw
            bnds = (
                [(max(float(w_lo[k]), float(w_anc[k]) - delta), min(float(w_hi[k]), float(w_anc[k]) + delta)) for k in free_ks]
                + [(0.0, delta)] * Kf
                + [(0.0, 1.0)] * M_u
                + [(0.0, None)]
            )
        else:
            # Lean f-free LP: L1 anchor ONLY on w (no tf vars/rows!), f bounded by trust-region f_delta!
            off_w = 0
            off_f = Kf
            off_tw = Kf + n_f_tot
            off_al = off_tw + Kf
            off_z = off_al + M_u
            nvars = off_z + 1
            idx_w = np.arange(Kf, dtype=np.int32)
            A_l1 = csc_matrix(
                (np.concatenate([np.ones(Kf), -np.ones(Kf), -np.ones(Kf), -np.ones(Kf)]),
                 (np.concatenate([idx_w, idx_w, Kf + idx_w, Kf + idx_w]),
                  np.concatenate([idx_w, off_tw + idx_w, idx_w, off_tw + idx_w]))),
                shape=(2 * Kf, nvars),
            )
            b_l1 = np.concatenate([w_anc[free_ks], -w_anc[free_ks]])
            c = np.zeros(nvars, dtype=np.float64)
            c[off_z] = 100.0
            c[off_tw:off_tw + Kf] = c_tw
            bnds = (
                [(max(float(w_lo[k]), float(w_anc[k]) - delta), min(float(w_hi[k]), float(w_anc[k]) + delta)) for k in free_ks]
                + [(max(-0.75, float(f_anc[i]) - f_delta), min(0.75, float(f_anc[i]) + f_delta)) for i in range(n_f_tot)]
                + [(0.0, delta)] * Kf
                + [(0.0, 1.0)] * M_u
                + [(0.0, None)]
            )

        A_eq = csc_matrix(
            (np.ones(M_u), (np.zeros(M_u, dtype=np.int32), np.arange(off_al, off_al + M_u, dtype=np.int32))),
            shape=(1, nvars),
        )

        w_out = w_anc.copy()
        f_out = f_anc.copy()
        a_out_full = a_anc.copy()
        z_out = 1.0
        y_sh_full = np.zeros(ns, dtype=np.float64)
        hit_timeout = False
        last_idx_a = np.array([], dtype=np.int32)
        last_ym_sh = np.array([], dtype=np.float64)

        for rnd in range(max_rounds):
            ts = time.time()
            idx_a = np.array(sorted(active_sh_set), dtype=np.int32); na = len(idx_a)
            idx_g9 = np.array(sorted(active_fg9_set), dtype=np.int32); ng9 = len(idx_g9)

            Sa = S_free[idx_a].tocoo()
            sma = sm_sub[idx_a]
            sr, sc = np.nonzero(sma)
            if freeze_f:
                A_sh = csc_matrix(
                    (np.concatenate([Sa.data, sma[sr, sc], np.full(na, -1.0)]),
                     (np.concatenate([Sa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                      np.concatenate([off_w + Sa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                    shape=(na, nvars),
                )
                G9a = Fg9_free[idx_g9].tocoo()
                A_g9 = csc_matrix((G9a.data, (G9a.row, off_w + G9a.col)), shape=(ng9, nvars))
                A_ub = sp_vstack([A_sh, A_g9, A_l1], format="csc")
                b_ub = np.concatenate([b_sh_all[idx_a], b_fg9_cap[idx_g9], b_l1])
                nfc = 0
            else:
                idx_fc = np.array(sorted(active_fc_set), dtype=np.int32); nfc = len(idx_fc)
                Fa = F_all[idx_a].tocoo()
                A_sh = csc_matrix(
                    (np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                     (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                      np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                    shape=(na, nvars),
                )
                FCa = FC_all[idx_fc].tocoo()
                A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
                G9a = Fg9_free[idx_g9].tocoo()
                A_g9 = csc_matrix((G9a.data, (G9a.row, off_w + G9a.col)), shape=(ng9, nvars))
                A_ub = sp_vstack([A_sh, A_fc, A_g9, A_l1], format="csc")
                b_ub = np.concatenate([b_sh_all[idx_a], np.zeros(nfc), b_fg9_cap[idx_g9], b_l1])

            res = linprog(
                c,
                A_ub=A_ub,
                b_ub=b_ub,
                A_eq=A_eq,
                b_eq=np.array([1.0]),
                bounds=bnds,
                method="highs-ipm",
                options={
                    "run_crossover": False,
                    "ipm_optimality_tolerance": 2e-5,
                    "threads": N_LP_THREADS,
                    "time_limit": args.lp_time_limit,
                },
            )
            if res.x is None:
                hit_timeout = True
                print(f"      [LP.r{rnd} {'FRZ' if freeze_f else 'FUL'}] TIMEOUT/FAIL ({time.time()-ts:.1f}s): {res.message}", flush=True)
                break

            x = res.x
            w_out = w_fixed.copy()
            w_out[free_ks] = x[off_w:off_w + Kf]
            f_out = f_anc.copy() if freeze_f else x[off_f:off_f + n_f_tot]
            a_sub = np.maximum(0.0, x[off_al:off_al + M_u])
            a_sub /= max(1e-15, a_sub.sum())
            a_out_full = np.zeros(M, dtype=np.float64)
            for j, ei in enumerate(ep_idx):
                a_out_full[ei] = a_sub[j]
            z_out = float(x[off_z])
            dl1 = float(np.sum(np.abs(w_out - w_anc)))

            v_sh = (S_all @ w_out + F_all @ f_out + b0_all + sm_all @ a_out_full) + margin - z_out
            v_fc = FC_all @ f_out
            v_g9 = (Fg9_all @ w_out + c0_9) - CAP_5G

            add_s = [int(i) for i in np.flatnonzero(v_sh > 1.5e-4) if int(i) not in active_sh_set]
            add_f = [] if freeze_f else [int(i) for i in np.flatnonzero(v_fc > 1.5e-4) if int(i) not in active_fc_set]
            add_g = [int(i) for i in np.flatnonzero(v_g9 > 1.5e-4) if int(i) not in active_fg9_set]
            add_s.sort(key=lambda i: -v_sh[i])
            add_f.sort(key=lambda i: -v_fc[i])
            add_g.sort(key=lambda i: -v_g9[i])

            last_idx_a = idx_a
            if res.ineqlin is not None and res.ineqlin.marginals is not None:
                last_ym_sh = np.maximum(0.0, -res.ineqlin.marginals[:na])
                y_sh_full = np.zeros(ns, dtype=np.float64)
                y_sh_full[idx_a] = last_ym_sh

            print(
                f"      [LP.r{rnd} {'FRZ' if freeze_f else 'FUL'} M={M_u}] na={na:5d} nfc={nfc:5d} ng9={ng9:4d} z={z_out:+.6f} dl1={dl1:5.2f} "
                f"+({len(add_s[:1500])},{len(add_f[:4000])},{len(add_g[:600])}) "
                f"mv=({v_sh.max():+.4f},{v_fc.max():+.4f},{v_g9.max():+.4f}) [{time.time()-ts:.1f}s]",
                flush=True,
            )

            # Check if any unused EP has negative reduced cost when z > 1e-4
            if (not use_all_eps) and z_out > 1e-4 and float(y_sh_full.sum()) > 1e-6:
                y_norm = y_sh_full / float(y_sh_full.sum())
                ep_dots = y_norm @ sm_all
                best_in = float(ep_dots[ep_idx].min())
                best_all_i = int(np.argmin(ep_dots))
                if float(ep_dots[best_all_i]) < best_in - 1e-4 and best_all_i not in active_ep_set:
                    active_ep_set.add(best_all_i)
                    print(f"      -> Pulled EP {ep_names[best_all_i]} (RC={float(ep_dots[best_all_i])-best_in:+.5f})", flush=True)

            if not add_s and not add_f and not add_g:
                break
            if not add_f and not add_g and float(v_sh.max()) < 0.0020 and rnd >= 0:
                active_sh_set.update(add_s[:1200])
                break
            active_sh_set.update(add_s[:1500])
            active_fc_set.update(add_f[:4000])
            active_fg9_set.update(add_g[:600])

        # Gentle post-solve active-set trimming ONLY if above max_na (preserves binding + near-tight shells!)
        if len(active_sh_set) > args.max_na and len(last_idx_a) > 0:
            v_fin = (S_all[last_idx_a] @ w_out + F_all[last_idx_a] @ f_out + b0_all[last_idx_a] + sm_all[last_idx_a] @ a_out_full) + margin - z_out
            keep_mask = (v_fin > -0.005) | (last_ym_sh > 1e-5)
            keep_ids = last_idx_a[keep_mask]
            if len(keep_ids) > args.max_na:
                score = last_ym_sh * 100.0 + np.maximum(-0.1, v_fin)
                keep_ids = last_idx_a[np.argsort(-score)[:args.max_na]]
            elif len(keep_ids) < int(0.75 * args.max_na):
                order = np.argsort(-v_fin)[:int(0.80 * args.max_na)]
                keep_ids = last_idx_a[order]
            active_sh_set.clear()
            active_sh_set.update(int(i) for i in keep_ids.tolist())
        if len(active_fg9_set) > 2500:
            v_g9_fin = (Fg9_all @ w_out + c0_9) - CAP_5G
            active_fg9_set.intersection_update({r for r in active_fg9_set if v_g9_fin[r] > -0.008})
            active_fg9_set.update(base_fg9_set)

        return w_out, f_out, a_out_full, z_out, y_sh_full, hit_timeout

    # Keep initial active_sh_set <= max_na and lean active_fg9_set
    S0, F0, b0_0, sm_0, _ = get_shell_mats()
    if len(active_sh_set) > args.max_na:
        v0 = (S0 @ w_prev) + (F0 @ f_prev) + b0_0 + (sm_0 @ alpha_prev)
        active_sh_set.clear()
        active_sh_set.update(int(i) for i in np.argsort(-v0)[:args.max_na].tolist())
    v_g9_0 = (Fg9_all @ w_prev + c0_9) - CAP_5G
    active_fg9_set = set(np.flatnonzero(v_g9_0 > -0.008).tolist()) | base_fg9_set
    if len(active_fc_set) < 2000:
        active_fc_set.update(np.flatnonzero((FC_all @ f_prev) > -1e-3).tolist())

    history = []
    if (not args.fresh) and FAST_LOG_JSON.exists():
        try:
            history = json.loads(FAST_LOG_JSON.read_text(encoding="utf-8"))
        except Exception:
            history = []

    consec_timeouts = 0
    best_open_w = 10**9
    stalled_iters = 0

    for it in range(1, args.max_iters + 1):
        if time.time() - t0 > args.budget_s:
            print(f"Wall budget {args.budget_s:.0f}s reached cleanly before iter {it}.", flush=True)
            break
        ts_it = time.time()

        # Step 1: Fast Lean f-free LP (L1 on w only, f in trust region +/-0.08, M_sub=13 -> ~25-35s!)
        w_lp, f_lp, a_lp, z_lp, y_sh, hit_to = solve_fast_lp(
            w_prev, f_prev, alpha_prev,
            delta=0.25, f_delta=0.08, c_tw=0.05, c_tf=0.0, margin=args.margin,
            freeze_f=False, use_all_eps=False, max_rounds=2,
        )
        if hit_to:
            consec_timeouts += 1
            if consec_timeouts >= 2:
                print("QUICK-KILL: 2 consecutive LP timeouts — saving state and exiting cleanly.", flush=True)
                save_state(history)
                return 3
            if len(active_sh_set) > 8500:
                S_c, F_c, b0_c, sm_c, _ = get_shell_mats()
                vc = (S_c @ w_prev) + (F_c @ f_prev) + b0_c + (sm_c @ alpha_prev)
                active_sh_set.clear()
                active_sh_set.update(int(i) for i in np.argsort(-vc)[:8500].tolist())
            continue
        consec_timeouts = 0

        # If z_lp > 2e-4 inside tight trust region, relax to full box with all M EPs!
        if z_lp > 2e-4:
            print(f"  -> z_lp={z_lp:+.6f} > 2e-4; relaxing to delta=1.5, f_delta=0.5, M={M}...", flush=True)
            w_lp, f_lp, a_lp, z_lp, y_sh, hit_to2 = solve_fast_lp(
                w_prev, f_prev, alpha_prev,
                delta=1.50, f_delta=0.50, c_tw=0.002, c_tf=0.0, margin=0.0,
                freeze_f=False, use_all_eps=True, max_rounds=3,
            )
            if hit_to2:
                consec_timeouts += 1
                if consec_timeouts >= 2:
                    print("QUICK-KILL: relaxation LP timed out — saving state and exiting.", flush=True)
                    save_state(history)
                    return 3
                continue
            if (not hit_to2) and z_lp > 5e-5:
                # Save exact dual barrier for Track A free-al pricing!
                supp = np.flatnonzero(y_sh > 1e-7)
                ysum = float(y_sh[supp].sum())
                g_E = np.zeros(len(eks)); g_F = np.zeros(len(fks)); g_tau = np.zeros(3)
                if ysum > 1e-12:
                    for ii in supp:
                        yi = float(y_sh[int(ii)]) / ysum
                        raw = raw_shell_store[int(ii)]
                        ge, gf, gt = exact_seam_gradient_for_shell(
                            int(raw["d"]), list(raw["link"]), raw["witness_shell"], edge5_id, face12_id
                        )
                        for ei, v in ge.items(): g_E[ei] += yi * v
                        for fi, v in gf.items(): g_F[fi] += yi * v
                        for ti in range(3): g_tau[ti] += yi * gt[ti]
                np.savez_compressed(
                    BARRIER_NPZ,
                    z_pure=np.array(z_lp), alpha=a_lp, y_sh=y_sh,
                    supp_idx=supp.astype(np.int32), g_E=g_E, g_F=g_F, g_tau=g_tau,
                    ep_names=np.array(ep_names),
                )
                print(f"QUICK-KILL DUAL BARRIER (z_pure={z_lp:+.6f} at M={M}, supp={len(supp)}) -> saved {BARRIER_NPZ.name}!", flush=True)
                save_state(history)
                return 4

        dt_lp = time.time() - ts_it
        dl1 = float(np.sum(np.abs(w_lp - w_prev)))
        w_prev = w_lp
        f_prev = f_lp
        alpha_prev = a_lp

        # Step 2: 16-Thread C++ B&B Oracle
        ts_cpp = time.time()
        f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_prev)
        seam_theta = blended_seam_int(alpha_prev)
        _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
        comb_rls = rsst8_rls_S + adj_rls
        cp5_live, m5g_live = cpp_cp5(comb_rls, SCALE_FIN)

        do_full = (it % args.full_sweep_every == 0)
        ws_in = (
            [(d, lk, q_crown(cnt, f_all_i)) for (d, lk), cnt in zip(wB_raw, wB_fcnt)]
            + (
                [(8, w8_all[wi], q_crown(w8_fcnt[wi], f_all_i)) for wi in range(len(w8_all))]
                if do_full else
                [(8, list(lk), q_crown(w8_fcnt_map[lk], f_all_i)) for lk in sorted(act_by_d[8])]
            )
        )
        if do_full and 15 * m5g_live < 9 * SCALE_FIN:
            wh_all = s2k.gen_words_from_cp5_shifted(cp5_live, m5g_live, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
            for dh in range(9, 15):
                ws_in.extend([(dh, list(w), 0) for w in wh_all[dh]])
        else:
            for dh in range(9, 15):
                ws_in.extend([(dh, list(lk), 0) for lk in sorted(act_by_d[dh])])

        all_op = cpp_eval_chunked(comb_rls, ws_in, max_wits=1, seam_theta=seam_theta)
        dt_cpp = time.time() - ts_cpp

        op_by_d = Counter()
        max_q_by_d = defaultdict(float)
        for w in all_op:
            dd = int(w["d"])
            op_by_d[dd] += 1
            qv = float(w.get("witness_q_with_seam", 0)) / SCALE_FIN
            if qv > max_q_by_d[dd]:
                max_q_by_d[dd] = qv
        open_w = sum(op_by_d.values())

        # Check global closure!
        if open_w == 0 and 15 * m5g_live < 9 * SCALE_FIN:
            if not do_full:
                print("  *** ACTIVE SET HIT 0 OPEN WORDS! Running FULL untruncated d=5..14 verification! ***", flush=True)
                wh_all = s2k.gen_words_from_cp5_shifted(cp5_live, m5g_live, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
                ws_full = (
                    [(d, lk, q_crown(cnt, f_all_i)) for (d, lk), cnt in zip(wB_raw, wB_fcnt)]
                    + [(8, w8_all[wi], q_crown(w8_fcnt[wi], f_all_i)) for wi in range(len(w8_all))]
                    + [(dh, list(w), 0) for dh in range(9, 15) for w in wh_all[dh]]
                )
                all_op = cpp_eval_chunked(comb_rls, ws_full, max_wits=1, seam_theta=seam_theta)
                op_by_d = Counter(int(w["d"]) for w in all_op)
                open_w = sum(op_by_d.values())
            if open_w == 0:
                np.savez_compressed(
                    CAND_NPZ,
                    w_loc=w_prev.astype(np.float64),
                    active_ks=np.array(active_ks, dtype=np.int32),
                    f8_int=np.array(f8_i, dtype=np.int64),
                    f9_int=np.array(f9_i, dtype=np.int64),
                    fb_int=np.array(fb_i, dtype=np.int64),
                    alpha=alpha_prev.astype(np.float64),
                    ep_names=np.array(ep_names),
                    ep_paths=np.array([ep["path"] for ep in ep_data]),
                    raw_max_5g_int=np.array(m5g_live, dtype=np.int64),
                )
                print(f"*** GLOBAL 0-OPEN CLOSURE ACHIEVED! Exported -> {CAND_NPZ} ***", flush=True)
                save_state(history)
                return 0

        # Step 3: Harvest new witness shells into active_sh_set
        ts_add = time.time()
        added, _ = add_shells_batch(all_op, max_new_activate=3500)
        dt_add = time.time() - ts_add

        nz_a = [(ep_names[i], round(float(alpha_prev[i]), 3)) for i in np.argsort(-alpha_prev) if alpha_prev[i] > 1e-3]
        rec = {
            "it": it,
            "full_sweep": do_full,
            "ns": len(shell_rows),
            "na": len(active_sh_set),
            "z_lp": round(z_lp, 6),
            "dl1": round(dl1, 2),
            "m5g": round(m5g_live / SCALE_FIN, 6),
            "open_w": open_w,
            "by_d": {str(k): v for k, v in sorted(op_by_d.items())},
            "max_q": {str(k): round(v, 4) for k, v in sorted(max_q_by_d.items())},
            "added": added,
            "dt_lp": round(dt_lp, 1),
            "dt_cpp": round(dt_cpp, 1),
            "dt_add": round(dt_add, 1),
            "wall_s": round(time.time() - t0, 1),
            "nz_alpha": nz_a[:4],
        }
        history.append(rec)
        print(
            f"[FAST I{it:2d}{'*' if do_full else ' '}] ns={len(shell_rows):6d} na={len(active_sh_set):5d} z={z_lp:+.5f} "
            f"dl1={dl1:5.1f} m5g={m5g_live/SCALE_FIN:.6f} open_w={open_w:4d} {dict(sorted(op_by_d.items()))} "
            f"+{added} (lp={dt_lp:.0f}s cpp={dt_cpp:.0f}s add={dt_add:.0f}s) [{time.time()-t0:.0f}s]",
            flush=True,
        )
        save_state(history)

        if not do_full:
            if open_w < best_open_w - 50:
                best_open_w = open_w
                stalled_iters = 0
            else:
                stalled_iters += 1
            if stalled_iters >= 5:
                print(f"QUICK-KILL STALL: open_w failed to drop for {stalled_iters} consecutive iters (best={best_open_w}, cur={open_w}).", flush=True)
                return 5

    save_state(history)
    print(f"Finished cleanly in {time.time()-t0:.1f}s (open_w={history[-1]['open_w'] if history else 'n/a'}).", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
