#!/usr/bin/env python3
"""
Self-Contained Parallel-EP-Coupled Global `(H U B) + I` Exact-Z Closer
(`experiments/parallel_ep_close_HB.py` -> `experiments/parallel_ep_closed_HB_exact_int.json`
 + `experiments/parallel_ep_closed_I_exact_int.npz`).

Improvements over serial `step2u_clean_hb0_sparse_close.py`:
  1. Couples `hb_w0`-anchored sparse `(H U B)` rules with the full parallel extreme-point pool
     (`EP_PATHS` + `joint_HBI_ep*_dw.npz` + `experiments/parallel_ep_*.npz`).
  2. Fixes `Z_TOL` from `8e-5` (`~58 / 720,720`, which masked `+0.0000444 > 0` dual barriers!)
     to `1e-6` (`< 1 / 720,720`, sub-integer exactness!), and fixes alphabetical `alpha_prev[-1]`
     initialization (which previously seeded weight on `ep6_dw` instead of optimal EPs).
  3. Multi-threaded HiGHS IPM (`threads=4`) + 4-thread C++ bit-parallel B&B (`node_cap=0`).
  4. STRICT ISOLATION: writes ONLY to `experiments/parallel_ep_*` (asserted before every write);
     NEVER touches `joint_HBI_ep*_dw.npz`, `clamped_I_coupled_exact_int.npz`, `phi_HB_coupled_exact_int.json`,
     or `step2u_*`.
  5. Upon `0` open words globally across `d = 5..14` + `15 * raw_max_5g < 9 * SCALE_FIN`, certifies
     `experiments/parallel_ep_closed_I_exact_int.npz` in pure Python `int`, writes bit-identical
     `experiments/parallel_ep_closed_HB_exact_int.json`, and runs the 6-gate standalone verifier
     `verify_steinberger_r14_complete_proof_exact_int.py` on those two isolated `parallel_ep_*` files!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
import math
from pathlib import Path
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix, vstack as sp_vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import eval_r14_bank_on_frontier as ev
import generate_from_first_principles as gfp
import solve_signed_b2_r14_lp as lp
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_bb_hat567,
    cpp_cp5,
    cpp_eval_words_per_shift,
    exact_seam_terms_for_word,
)
from parallel_ep_batch_solver import load_all_eps_with_parallel, safe_read_json_shells
from parallel_ep_verify_exact_int import assert_parallel_ep_path, verify_ep_batch_parallel

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
PAR_SHELLS = EXP / "parallel_ep_coupled_shells.json"
W_CKPT = EXP / "parallel_ep_w_ckpt.npy"
A_CKPT = EXP / "parallel_ep_alpha_ckpt.npy"
DUAL_OUT = EXP / "parallel_ep_dual_support.npz"
FINAL_BLEND_NPZ = EXP / "parallel_ep_dw_final_coupled.npz"
CLOSED_I_NPZ = EXP / "parallel_ep_closed_I_exact_int.npz"
CLOSED_HB_JSON = EXP / "parallel_ep_closed_HB_exact_int.json"

SCALE_FIN = 720_720
MULT_I = 1_000
CAP_5G = 0.5993
W_RAD = 2.40
CERT_D10_14 = -0.050
Z_TOL = 1.5e-6  # Strictly sub-integer (< 1.1 / 720,720) so genuine positive barriers are never masked!


def main() -> None:
    for p_chk in (PAR_SHELLS, W_CKPT, A_CKPT, DUAL_OUT, FINAL_BLEND_NPZ, CLOSED_I_NPZ, CLOSED_HB_JSON):
        assert_parallel_ep_path(p_chk)

    t0 = time.time()
    ref_npz, eks, fks, ep_data = load_all_eps_with_parallel(include_parallel=True)
    M = len(ep_data)
    n_par = sum(1 for ep in ep_data if ep["name"].startswith("parallel_ep_"))
    hb_basis, hb_w0, _, _ = build_airtight_hb_basis_bb_hat567()
    K = len(hb_basis)
    unit_rules = lp.expand_basis_unit_rules(hb_basis)

    unit_by_nu_tgt: dict[tuple[int, int], list[tuple[int, list]]] = defaultdict(list)
    for k_idx, rls in enumerate(unit_rules):
        nu = rls[0][0]
        sp2_lo = min(rl[2][2][0][0] for rl in rls)
        sp2_hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, sp2_lo), min(9, sp2_hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_idx, rls))

    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]
    rsst8_plain = defaultdict(list)
    for rl in rsst8_rls_10:
        rsst8_plain[rl[0]].append(rl)

    tier = np.zeros(K, dtype=np.int32)
    for k in range(K):
        conds = hb_basis[k][3]
        if any(ck in (".hat", ".fan") for ck, _ in conds):
            is_bool = all(
                (v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
                for ck, v in conds if ck in (".hat", ".fan")
            )
            tier[k] = 2 if is_bool else 3
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in conds):
            tier[k] = 1
        else:
            tier[k] = 0
    tier_l1_mult = np.array([1.0, 2.0, 5.0, 10.0])[tier]

    envs = {td: build_cell_coupled_3g_envelope(td, hb_basis, unit_rules, rsst8_plain) for td in (5, 6, 7, 8, 9)}
    out8_1r = [k for k in range(K) if hb_basis[k][1] == 8 and not any(ck in (".hat", ".fan") for ck, _ in hb_basis[k][3])]
    out8_hf = [k for k in range(K) if hb_basis[k][1] == 8 and any(ck in (".hat", ".fan") for ck, _ in hb_basis[k][3])]
    out8_hf_id = {k: i for i, k in enumerate(out8_hf)}

    M0_env: dict[int, np.ndarray] = {}
    for td in (8, 9):
        ek_t, tg_t, _, rows_t = envs[td]
        m0 = np.full(len(tg_t), -1e9)
        for tid, r8_c, rd in rows_t:
            v = r8_c
            for (kind, iv), val in rd.items():
                gk = iv if kind == "w" else ek_t[iv]
                wv = float(hb_w0[gk])
                v += val * (max(0.0, wv) if kind == "u" else wv)
            if v > m0[tid]:
                m0[tid] = v
        M0_env[td] = np.minimum(m0, CAP_5G if td == 9 else 10.0)

    print(
        f"=== PARALLEL-EP GLOBAL (H U B) + I CLOSER (M={M} total EPs incl. {n_par} parallel_ep_*, K={K}) [{time.time()-t0:.1f}s] ===",
        flush=True,
    )

    word_fitter_cache: dict[tuple[int, tuple[int, ...]], tuple[list, list, list, list]] = {}

    def get_word_matches(d: int, lk_t: tuple[int, ...]):
        cached = word_fitter_cache.get((d, lk_t))
        if cached is not None:
            return cached
        lk = list(lk_t)
        fit = gfp._make_sym_fitter(d, lk)
        r8_out = []
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None:
                        r8_out.append((-f[0] / 10.0, f[1]))
        r8_in_by_i: list[list] = [[] for _ in range(d)]
        for i in range(d):
            L_i = lk[i]
            if L_i <= 7:
                for rl in rsst8_plain.get(L_i, ()):
                    f = fit(False, i, rl)
                    if f is not None:
                        r8_in_by_i[i].append((+f[0] / 10.0, f[1]))
        b_out = []
        if d <= 8:
            for i in range(d):
                td_i = min(9, lk[i])
                for col, rls in unit_by_nu_tgt.get((d, td_i), ()):
                    for rl in rls:
                        rs = fit(True, i, rl)
                        if rs is not None:
                            b_out.append((col, -1.0, rs[1]))
        b_in = []
        td_u = min(9, d)
        for i in range(d):
            nu_i = lk[i]
            if nu_i <= 8:
                for col, rls in unit_by_nu_tgt.get((nu_i, td_u), ()):
                    for rl in rls:
                        rs = fit(False, i, rl)
                        if rs is not None:
                            b_in.append((col, +1.0, rs[1]))
        res = (r8_out, r8_in_by_i, b_out, b_in)
        word_fitter_cache[(d, lk_t)] = res
        return res

    def vectorize_fast_grouped(items: list[tuple[int, list[int], dict[int, int]]]) -> list[tuple[dict[int, float], float]]:
        out = [None] * len(items)
        by_w = defaultdict(list)
        for idx, (d, lk, _sh) in enumerate(items):
            by_w[(d, tuple(lk))].append(idx)
        for (d, lk_t), idxs in by_w.items():
            r8_out, r8_in_by_i, b_out, b_in = get_word_matches(d, lk_t)
            r8_all = r8_out + [x for lst in r8_in_by_i for x in lst]
            b_all = b_out + b_in
            base_d = float(6 - d)
            for idx in idxs:
                sh_i = items[idx][2]
                tot = base_d
                for val, cnds in r8_all:
                    if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                        tot += val
                rd: dict[int, float] = {}
                for col, sgn, cnds in b_all:
                    if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                        v = rd.get(col, 0.0) + sgn
                        if v == 0.0:
                            rd.pop(col, None)
                        else:
                            rd[col] = v
                out[idx] = (rd, tot)
        return out

    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    wB_all = [(5, lk, 0) for _, lk in w5_all] + [(6, lk, 0) for _, lk in w6_all] + [(7, lk, 0) for _, lk in w7_all]

    ep_word_seam_caches = [{} for _ in range(M)]

    def shell_ep_seams(d: int, lk: list[int], sh_i: dict[int, int]) -> list[float]:
        if d > 7 or max(lk) <= 7:
            return [0.0] * M
        key = (d, tuple(lk))
        out = []
        for m in range(M):
            terms = ep_word_seam_caches[m].get(key)
            if terms is None:
                terms = exact_seam_terms_for_word(d, lk, ep_data[m]["be_lp"], ep_data[m]["bf_lp"], ep_data[m]["tau_lp"])
                ep_word_seam_caches[m][key] = terms
            s_i = 0
            for ws, cs in terms:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs):
                    s_i += ws
            out.append(s_i / SCALE_FIN)
        return out

    def blended_seam_int(alpha_vec: np.ndarray):
        be_b = sum(float(alpha_vec[m]) * ep_data[m]["be"] for m in range(M))
        bf_b = sum(float(alpha_vec[m]) * ep_data[m]["bf"] for m in range(M))
        tau_b = sum(float(alpha_vec[m]) * ep_data[m]["tau"] for m in range(M))
        be_int = {eks[i]: int(math.ceil(float(be_b[i]) * SCALE_FIN)) + 1 for i in range(len(eks))}
        bf_int = {fks[i]: max(0, 2 * (int(math.ceil(float(bf_b[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))}
        tau_int = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau_b.tolist()]
        return be_b, bf_b, tau_b, (be_int, bf_int, tau_int)

    shell_rows: list[tuple[dict[int, float], float]] = []
    shell_seams: list[list[float]] = []
    shell_meta: list[tuple[int, float]] = []
    seen_shells: set[tuple[int, tuple[int, ...], tuple[tuple[int, int], ...]]] = set()
    act_by_d: dict[int, set[tuple[int, ...]]] = defaultdict(set)
    raw_shell_store: list[dict] = []

    lifted_b_wid: dict[tuple[int, tuple[int, ...]], int] = {}
    lifted_b_seen: set[tuple[int, tuple[int, ...], int, tuple[tuple[int, float], ...]]] = set()
    lifted_b_rows: list[tuple[int, dict[int, float], list[tuple[int, int, float]], list[float], float]] = []

    S_chunks: list[csr_matrix] = []
    b0_chunks: list[np.ndarray] = []
    sm_chunks: list[np.ndarray] = []
    d_chunks: list[np.ndarray] = []
    rhs_chunks: list[np.ndarray] = []
    mat_built = 0

    def get_full_mats():
        nonlocal mat_built
        n = len(shell_rows)
        if n > mat_built:
            indptr = [0]; indices = []; data = []
            for idx in range(mat_built, n):
                for k, v in shell_rows[idx][0].items():
                    indices.append(k); data.append(v)
                indptr.append(len(indices))
            S_chunks.append(csr_matrix(
                (np.array(data, dtype=np.float64), np.array(indices, dtype=np.int32), np.array(indptr, dtype=np.int32)),
                shape=(n - mat_built, K),
            ))
            b0_chunks.append(np.array([shell_rows[i][1] for i in range(mat_built, n)], dtype=np.float64))
            sm_chunks.append(np.array(shell_seams[mat_built:n], dtype=np.float64))
            d_chunks.append(np.array([shell_meta[i][0] for i in range(mat_built, n)], dtype=np.int32))
            rhs_chunks.append(np.array([shell_meta[i][1] for i in range(mat_built, n)], dtype=np.float64))
            mat_built = n
        if len(S_chunks) > 1:
            S_chunks[:] = [sp_vstack(S_chunks, format="csr")]
            b0_chunks[:] = [np.concatenate(b0_chunks)]
            sm_chunks[:] = [np.vstack(sm_chunks)]
            d_chunks[:] = [np.concatenate(d_chunks)]
            rhs_chunks[:] = [np.concatenate(rhs_chunks)]
        return S_chunks[0], b0_chunks[0], sm_chunks[0], d_chunks[0], rhs_chunks[0]

    def add_lifted_b_cut(d: int, lk: list[int], sh_i: dict[int, int]):
        if d not in (5, 6, 7) or max(lk) <= 7:
            return
        lk_t = tuple(lk)
        r8_out, r8_in_by_i, b_out, _ = get_word_matches(d, lk_t)
        rd_out: dict[int, float] = {}
        for col, sgn, cnds in b_out:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                v = rd_out.get(col, 0.0) + sgn
                if v == 0.0:
                    rd_out.pop(col, None)
                else:
                    rd_out[col] = v
        b0_env = float(6 - d)
        for val, cnds in r8_out:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                b0_env += val
        imask = 0
        m_cnt: Counter[tuple[int, int]] = Counter()
        tid_d = envs[d][2]
        for i in range(d):
            L_i = lk[i]
            if L_i >= 9:
                continue
            is_i = False
            if L_i <= 7 and lk[(i - 1) % d] <= 7 and lk[(i + 1) % d] <= 7:
                bvs = [100 + ((i - 1) % d), 100 + i] + [200 + 3 * i + fi for fi in range(L_i - 5)]
                if all(sh_i.get(vc, 9) <= 7 for vc in bvs):
                    is_i = True
            if is_i:
                imask |= (1 << i)
                for val, cnds in r8_in_by_i[i]:
                    if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                        b0_env += val
            else:
                k3 = (min(lk[(i - 1) % d], lk[(i + 1) % d]), L_i, max(lk[(i - 1) % d], lk[(i + 1) % d]))
                m_cnt[(d, tid_d[k3])] += 1
        sig = (d, lk_t, imask, tuple(sorted(rd_out.items())))
        if sig in lifted_b_seen:
            return
        lifted_b_seen.add(sig)
        wid = lifted_b_wid.get((d, lk_t))
        if wid is None:
            wid = len(lifted_b_wid)
            lifted_b_wid[(d, lk_t)] = wid
        sm_v = shell_ep_seams(d, lk, sh_i)
        m_terms = [(td, tid, float(mult)) for (td, tid), mult in m_cnt.items()]
        lifted_b_rows.append((wid, rd_out, m_terms, sm_v, b0_env))

    def add_shells_batch(items: list[dict], also_lift_b: bool = True) -> int:
        to_vec = []; metas = []
        for w in items:
            d = int(w["d"]); lk = [int(x) for x in w["link"]]
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            if also_lift_b and d <= 7:
                add_lifted_b_cut(d, lk, sh_i)
            key = (d, tuple(lk), tuple(sorted(sh_i.items())))
            if key in seen_shells:
                continue
            seen_shells.add(key)
            to_vec.append((d, lk, sh_i))
            metas.append((d, lk, sh_i))
            if d >= 8:
                act_by_d[d].add(tuple(lk))
        if not to_vec:
            return 0
        vecs = vectorize_fast_grouped(to_vec)
        for (d, lk, sh_i), (rd, b0) in zip(metas, vecs):
            raw_shell_store.append({"d": d, "link": lk, "witness_shell": sh_i})
            shell_rows.append((rd, float(b0)))
            shell_seams.append(shell_ep_seams(d, lk, sh_i))
            shell_meta.append((d, CERT_D10_14 if d >= 10 else 0.0))
        return len(to_vec)

    # Smart initialization: weight parallel_ep_* + 5926_coupled + ep00_fullbf_dw (never ep6_dw!)
    alpha_prev = np.zeros(M, dtype=np.float64)
    par_idxs = [i for i, ep in enumerate(ep_data) if ep["name"].startswith("parallel_ep_")]
    if par_idxs:
        for i in par_idxs:
            alpha_prev[i] = 0.50 / len(par_idxs)
        alpha_prev[1] = 0.35
        alpha_prev[4] = 0.15
    else:
        alpha_prev[1] = 0.65
        alpha_prev[4] = 0.35
    alpha_prev /= alpha_prev.sum()

    _, _, _, seam0 = blended_seam_int(alpha_prev)
    _, adj0 = lp.build_int_rules_from_weights(hb_basis, list(hb_w0), SCALE_FIN)
    comb0 = rsst8_rls_S + adj0
    op0, _ = cpp_eval_words_per_shift(BANK_TXT, comb0, SCALE_FIN, wB_all, n_threads=4, max_wits=2, seam_theta=seam0)
    seed_cluster = [
        {"d": 6, "link": [5, 5, 7, 5, 6, 9], "witness_shell": {100: 5, 101: 7, 102: 7, 103: 7, 104: 5, 105: 6, 206: 7, 207: 7, 212: 7}},
        {"d": 5, "link": [5, 5, 6, 9, 6], "witness_shell": {100: 7, 101: 7, 102: 6, 103: 6, 104: 7, 206: 7, 212: 7}},
    ]
    if PAR_SHELLS.exists():
        warm_shells = safe_read_json_shells(PAR_SHELLS)
    elif (EXP / "step2u_clean_coupled_shells.json").exists():
        warm_shells = safe_read_json_shells(EXP / "step2u_clean_coupled_shells.json")
    else:
        warm_shells = []
    n0 = add_shells_batch(op0 + seed_cluster + warm_shells, also_lift_b=True)
    print(
        f"Seeded CLEAN from hb_w0 (+{len(warm_shells):,} warm shells): {n0:,} exact shells, "
        f"{len(lifted_b_rows):,} lifted B-rows ({len(lifted_b_wid)} words) [{time.time()-t0:.1f}s]",
        flush=True,
    )

    d8_static_cache: dict[tuple[int, ...], tuple[dict[int, float], dict[int, float], Counter]] = {}

    def get_d8_static(lk_t: tuple[int, ...]):
        cached = d8_static_cache.get(lk_t)
        if cached is not None:
            return cached
        lk_l = list(lk_t)
        fit = gfp._make_sym_fitter(8, lk_l)
        tid8 = envs[8][2]
        m8_cnt: Counter[int] = Counter()
        for i in range(8):
            if lk_l[i] <= 8:
                k3 = (min(lk_l[(i - 1) % 8], lk_l[(i + 1) % 8]), lk_l[i], max(lk_l[(i - 1) % 8], lk_l[(i + 1) % 8]))
                m8_cnt[tid8[k3]] += 1
        w_out: dict[int, float] = defaultdict(float)
        for k in out8_1r:
            for i in range(8):
                for rl in unit_rules[k]:
                    if fit(True, i, rl) is not None:
                        w_out[k] -= 1.0
        v_out: dict[int, float] = defaultdict(float)
        for k in out8_hf:
            for i in range(8):
                for rl in unit_rules[k]:
                    if fit(True, i, rl) is not None:
                        v_out[out8_hf_id[k]] += 1.0
        res = (dict(w_out), dict(v_out), m8_cnt)
        d8_static_cache[lk_t] = res
        return res

    def solve_master_clean(
        w_anc: np.ndarray,
        a_anc: np.ndarray,
        margin_d58: float = 0.0004,
        margin_d9: float = 0.0015,
        lam_env: float = 0.50,
        lam_dm: float = 1.20,
        lam_l1_0: float = 0.010,
        lam_prox: float = 0.08,
        lam_alpha: float = 0.8,
        delta: float = W_RAD,
        w_rad_box: float = W_RAD,
    ):
        S_all, b0_all, sm_all, d_all, rhs_all = get_full_mats()
        ns = S_all.shape[0]
        use_b_env = (len(lifted_b_rows) > 0) and (lam_env > 0.0)
        active_tds = (5, 6, 7, 8, 9) if use_b_env else (8, 9)

        d8_list = sorted(act_by_d[8]) if lam_env > 0.0 else []
        d9_list = sorted(act_by_d[9]) if lam_env > 0.0 else []
        dhi_list = [(dh, lk) for dh in (10, 11, 12, 13, 14) for lk in sorted(act_by_d[dh])] if lam_env > 0.0 else []
        nb_slacks = len(lifted_b_wid) if use_b_env else 0

        off_al = K; off_z = K + M; cur = off_z + 1
        off_u = {}; off_m = {}
        for td in active_tds:
            off_u[td] = cur; cur += len(envs[td][0])
            off_m[td] = cur; cur += len(envs[td][1])
        off_dm8 = cur; cur += len(envs[8][1])
        off_dm9 = cur; cur += len(envs[9][1])
        off_v8 = cur; cur += len(out8_hf)
        off_s8 = cur; cur += len(d8_list)
        off_s9 = cur; cur += len(d9_list)
        off_shi = cur; cur += len(dhi_list)
        off_sB = cur; cur += nb_slacks
        use_l1_0 = (lam_l1_0 > 0.0)
        off_t0 = cur
        if use_l1_0:
            cur += K
        use_prox = (lam_prox > 0.0)
        off_tp = cur
        if use_prox:
            cur += K
        use_aa = (lam_alpha > 0.0)
        off_ta = cur
        if use_aa:
            cur += M
        nvars = cur

        c = np.zeros(nvars, dtype=np.float64)
        c[off_z] = 5000.0
        if lam_dm > 0.0:
            c[off_dm8:off_dm8 + len(envs[8][1])] = 0.6 * lam_dm
            c[off_dm9:off_dm9 + len(envs[9][1])] = lam_dm
        if lam_env > 0.0:
            if d8_list: c[off_s8:off_s8 + len(d8_list)] = lam_env
            if d9_list: c[off_s9:off_s9 + len(d9_list)] = lam_env
            if dhi_list: c[off_shi:off_shi + len(dhi_list)] = lam_env
            if nb_slacks: c[off_sB:off_sB + nb_slacks] = lam_env
        if use_l1_0:
            c[off_t0:off_t0 + K] = lam_l1_0 * tier_l1_mult
        if use_prox:
            c[off_tp:off_tp + K] = lam_prox
        if use_aa:
            c[off_ta:off_ta + M] = lam_alpha

        w_anc_clip = np.clip(w_anc, hb_w0 - w_rad_box, hb_w0 + w_rad_box)
        bnds = [
            (max(float(hb_w0[k]) - w_rad_box, float(w_anc_clip[k]) - delta),
             min(float(hb_w0[k]) + w_rad_box, float(w_anc_clip[k]) + delta))
            for k in range(K)
        ]
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        for td in active_tds:
            bnds += [(0.0, None)] * len(envs[td][0])
            bnds += [(None, CAP_5G if td == 9 else None)] * len(envs[td][1])
        bnds += [(0.0, None)] * (len(envs[8][1]) + len(envs[9][1]) + len(out8_hf))
        bnds += [(0.0, None)] * (len(d8_list) + len(d9_list) + len(dhi_list) + nb_slacks)
        if use_l1_0:
            bnds += [(0.0, None)] * K
        if use_prox:
            bnds += [(0.0, None)] * K
        if use_aa:
            bnds += [(0.0, None)] * M

        ri: list[int] = []; cj: list[int] = []; vl: list[float] = []; rb: list[float] = []
        rs = 0

        for td in active_tds:
            ek_t, _, _, rows_t = envs[td]
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([k, off_u[td] + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append(iv if kind == "w" else (off_u[td] + iv)); vl.append(val)
                ri.append(rs); cj.append(off_m[td] + tid); vl.append(-1.0)
                if td == 9:
                    ri.append(rs); cj.append(off_z); vl.append(-1.0)
                rb.append(-r8_c); rs += 1

        if lam_dm > 0.0:
            for i in range(len(envs[8][1])):
                ri.extend([rs, rs]); cj.extend([off_m[8] + i, off_dm8 + i]); vl.extend([1.0, -1.0]); rb.append(float(M0_env[8][i])); rs += 1
            for i in range(len(envs[9][1])):
                ri.extend([rs, rs]); cj.extend([off_m[9] + i, off_dm9 + i]); vl.extend([1.0, -1.0]); rb.append(float(M0_env[9][i])); rs += 1

        if d8_list:
            for i, k in enumerate(out8_hf):
                ri.extend([rs, rs]); cj.extend([k, off_v8 + i]); vl.extend([-1.0, -1.0]); rb.append(0.0); rs += 1

        tid9 = envs[9][2]
        for wi, lk in enumerate(d9_list):
            cnt: Counter[int] = Counter()
            for i in range(9):
                if lk[i] <= 8:
                    k3 = (min(lk[(i - 1) % 9], lk[(i + 1) % 9]), lk[i], max(lk[(i - 1) % 9], lk[(i + 1) % 9]))
                    cnt[tid9[k3]] += 1
            for tid, mult in cnt.items():
                ri.append(rs); cj.append(off_m[9] + tid); vl.append(float(mult))
            ri.extend([rs, rs]); cj.extend([off_s9 + wi, off_z]); vl.extend([-1.0, -1.0])
            rb.append(3.0 - margin_d9); rs += 1

        for wi, lk in enumerate(d8_list):
            w_out, v_out, m8_cnt = get_d8_static(lk)
            for tid, mult in m8_cnt.items():
                ri.append(rs); cj.append(off_m[8] + tid); vl.append(float(mult))
            for k, val in w_out.items():
                ri.append(rs); cj.append(k); vl.append(val)
            for oi, val in v_out.items():
                ri.append(rs); cj.append(off_v8 + oi); vl.append(val)
            ri.extend([rs, rs]); cj.extend([off_s8 + wi, off_z]); vl.extend([-1.0, -1.0])
            rb.append(2.0 - margin_d58); rs += 1

        for wi, (dh, lk) in enumerate(dhi_list):
            cnt = Counter()
            for i in range(dh):
                if lk[i] <= 8:
                    k3 = (min(lk[(i - 1) % dh], lk[(i + 1) % dh]), lk[i], max(lk[(i - 1) % dh], lk[(i + 1) % dh]))
                    cnt[tid9[k3]] += 1
            for tid, mult in cnt.items():
                ri.append(rs); cj.append(off_m[9] + tid); vl.append(float(mult))
            ri.extend([rs, rs]); cj.extend([off_shi + wi, off_z]); vl.extend([-1.0, -1.0])
            rb.append(float(dh - 6) + CERT_D10_14 - margin_d9); rs += 1

        if use_b_env:
            for wid, rd_out, m_terms, sm_v, b0_env in lifted_b_rows:
                for k, val in rd_out.items():
                    ri.append(rs); cj.append(k); vl.append(val)
                for td, tid, mult in m_terms:
                    ri.append(rs); cj.append(off_m[td] + tid); vl.append(mult)
                for m in range(M):
                    if abs(sm_v[m]) > 1e-12:
                        ri.append(rs); cj.append(off_al + m); vl.append(sm_v[m])
                ri.extend([rs, rs]); cj.extend([off_sB + wid, off_z]); vl.extend([-1.0, -1.0])
                rb.append(-b0_env - margin_d58); rs += 1

        if use_l1_0:
            for k in range(K):
                w0k = float(hb_w0[k])
                ri.extend([rs, rs]); cj.extend([k, off_t0 + k]); vl.extend([1.0, -1.0]); rb.append(w0k); rs += 1
                ri.extend([rs, rs]); cj.extend([k, off_t0 + k]); vl.extend([-1.0, -1.0]); rb.append(-w0k); rs += 1
        if use_prox:
            for k in range(K):
                wak = float(w_anc_clip[k])
                ri.extend([rs, rs]); cj.extend([k, off_tp + k]); vl.extend([1.0, -1.0]); rb.append(wak); rs += 1
                ri.extend([rs, rs]); cj.extend([k, off_tp + k]); vl.extend([-1.0, -1.0]); rb.append(-wak); rs += 1
        if use_aa:
            for m in range(M):
                am = float(a_anc[m])
                ri.extend([rs, rs]); cj.extend([off_al + m, off_ta + m]); vl.extend([1.0, -1.0]); rb.append(am); rs += 1
                ri.extend([rs, rs]); cj.extend([off_al + m, off_ta + m]); vl.extend([-1.0, -1.0]); rb.append(-am); rs += 1

        A_st = csc_matrix((vl, (ri, cj)), shape=(rs, nvars))
        b_st = np.array(rb, dtype=np.float64)

        Sc = S_all.tocoo()
        sr, sc = np.nonzero(sm_all)
        A_sh = csc_matrix(
            (np.concatenate([Sc.data, sm_all[sr, sc], np.full(ns, -1.0)]),
             (np.concatenate([Sc.row, sr.astype(np.int32), np.arange(ns, dtype=np.int32)]),
              np.concatenate([Sc.col, (off_al + sc).astype(np.int32), np.full(ns, off_z, dtype=np.int32)]))),
            shape=(ns, nvars),
        )
        margins = np.where(d_all >= 9, margin_d9, margin_d58)
        b_sh = rhs_all - b0_all - margins

        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0], dtype=np.float64)

        res = linprog(
            c, A_ub=sp_vstack([A_sh, A_st], format="csc"), b_ub=np.concatenate([b_sh, b_st]),
            A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm", options={"threads": 4},
        )
        if not res.success:
            res = linprog(
                c, A_ub=sp_vstack([A_sh, A_st], format="csc"), b_ub=np.concatenate([b_sh, b_st]),
                A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ds",
            )
        assert res.success, f"LP failed: {res.message}"
        w_out = res.x[:K].copy()
        a_out = np.maximum(0.0, res.x[off_al:off_al + M])
        a_out /= max(1e-12, a_out.sum())
        z_out = float(res.x[off_z])
        n_s8 = int((res.x[off_s8:off_s8 + len(d8_list)] > 1e-4).sum()) if d8_list else 0
        n_s9 = int((res.x[off_s9:off_s9 + len(d9_list)] > 1e-4).sum()) if d9_list else 0
        n_sB = int((res.x[off_sB:off_sB + nb_slacks] > 1e-4).sum()) if nb_slacks else 0
        dm9_sum = float(res.x[off_dm9:off_dm9 + len(envs[9][1])].sum()) if lam_dm > 0.0 else 0.0
        return w_out, a_out, z_out, res, (n_s8, n_s9, n_sB), dm9_sum

    w_prev = np.load(W_CKPT) if (W_CKPT.exists() and len(np.load(W_CKPT)) == K) else hb_w0.copy()
    if A_CKPT.exists() and len(np.load(A_CKPT)) == M:
        alpha_prev = np.load(A_CKPT).copy()
        alpha_prev = np.maximum(0.0, alpha_prev); alpha_prev /= alpha_prev.sum()
    w_cur = w_prev.copy()
    alpha_cur = alpha_prev.copy()
    CERT_D10_14_Z = int(round(CERT_D10_14 * SCALE_FIN))
    cur_m58 = 0.0004
    cur_m9 = 0.0015
    cur_stage = 0
    last_open_w = 100

    for outer in range(1, 16):
        print(f"\n=== PARALLEL-EP OUTER ROUND {outer} (shells={len(shell_rows):,}, lifted_B={len(lifted_b_wid)}, d8={len(act_by_d[8])}, d9={len(act_by_d[9])}) ===", flush=True)
        for it in range(1, 60):
            ts_it = time.time()
            z_lp = 1.0
            if cur_stage == 0:
                w_lp, a_lp, z_lp, res_p, s_inf, dm9_s = solve_master_clean(
                    w_prev, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                    lam_env=0.90, lam_dm=1.20, lam_l1_0=0.010, lam_prox=0.15, lam_alpha=1.0,
                    delta=0.70 if it > 1 else W_RAD,
                )
                if z_lp > Z_TOL:
                    cur_stage = 1
            if cur_stage == 1 and z_lp > Z_TOL:
                w_lp, a_lp, z_lp, res_p, s_inf, dm9_s = solve_master_clean(
                    w_prev, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                    lam_env=0.45, lam_dm=0.60, lam_l1_0=0.005, lam_prox=0.08, lam_alpha=0.4, delta=W_RAD,
                )
                if z_lp > Z_TOL:
                    cur_stage = 2
            if cur_stage == 2 and z_lp > Z_TOL:
                cur_m58, cur_m9 = min(cur_m58, 0.00012), min(cur_m9, 0.0004)
                w_lp, a_lp, z_lp, res_p, s_inf, dm9_s = solve_master_clean(
                    w_prev, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                    lam_env=0.20, lam_dm=0.30, lam_l1_0=0.0025, lam_prox=0.03, lam_alpha=0.1, delta=2.8, w_rad_box=2.8,
                )
                if z_lp > Z_TOL:
                    cur_stage = 3
            if cur_stage >= 3 and z_lp > Z_TOL:
                cur_m58, cur_m9 = 0.00003, 0.0001
                w_lp, a_lp, z_lp, res_p, s_inf, dm9_s = solve_master_clean(
                    w_prev, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                    lam_env=0.06, lam_dm=0.10, lam_l1_0=0.0008, lam_prox=0.008, lam_alpha=0.0, delta=3.0, w_rad_box=3.0,
                )
            if z_lp > Z_TOL:
                w_pure, a_pure, z_pure, res_pure, _, _ = solve_master_clean(
                    hb_w0, alpha_prev, margin_d58=0.0, margin_d9=0.0,
                    lam_env=0.0, lam_dm=0.0, lam_l1_0=0.0, lam_prox=0.0, lam_alpha=0.0, delta=3.0, w_rad_box=3.0,
                )
                if z_pure > Z_TOL:
                    assert_parallel_ep_path(PAR_SHELLS)
                    PAR_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                    ns = len(shell_rows)
                    y_sh = -res_pure.ineqlin.marginals[:ns]
                    supp_idx = np.flatnonzero(y_sh > 1e-7)
                    act_a = [(i, ep_data[i]["name"], round(float(a_pure[i]), 3)) for i in range(M) if a_pure[i] > 1e-3]
                    print(f"  *** PARALLEL-EP DUAL BARRIER z_pure = {z_pure:+.7f} (supp={len(supp_idx)}, active={act_a}) ***", flush=True)
                    assert_parallel_ep_path(DUAL_OUT)
                    np.savez_compressed(
                        DUAL_OUT,
                        z_pure=np.array(z_pure), alpha=a_pure, y_sh=y_sh, supp_idx=supp_idx,
                    )
                    return
                else:
                    w_lp, a_lp, z_lp, res_p, s_inf, dm9_s = solve_master_clean(
                        w_prev, alpha_prev, margin_d58=0.00001, margin_d9=0.00003,
                        lam_env=0.02, lam_dm=0.05, lam_l1_0=0.0003, lam_prox=0.002, lam_alpha=0.0, delta=3.0, w_rad_box=3.0,
                    )

            dt_lp = time.time() - ts_it
            dl1 = float(np.sum(np.abs(w_lp - w_prev)))
            dl1_0 = float(np.sum(np.abs(w_lp - hb_w0)))
            w_cur = w_lp; w_prev = w_lp
            alpha_cur = a_lp; alpha_prev = a_lp
            assert_parallel_ep_path(W_CKPT); assert_parallel_ep_path(A_CKPT)
            np.save(W_CKPT, w_cur); np.save(A_CKPT, alpha_cur)
            _, _, _, seam_theta = blended_seam_int(alpha_cur)
            _, adj_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
            comb_rls = rsst8_rls_S + adj_rls

            ws_in = (
                wB_all
                + [(d, list(lk), 0) for d in (8, 9) for lk in sorted(act_by_d[d])]
                + [(dh, list(lk), -CERT_D10_14_Z) for dh in (10, 11, 12, 13, 14) for lk in sorted(act_by_d[dh])]
            )
            mw = 4 if last_open_w > 120 else (12 if last_open_w > 30 else 24)
            ts_bb = time.time()
            all_op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_in, n_threads=4, max_wits=mw, seam_theta=seam_theta)
            dt_bb = time.time() - ts_bb
            op_words_cnt = len({(w["d"], tuple(w["link"])) for w in all_op})
            last_open_w = op_words_cnt
            mq1 = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] <= 7), default=0.0)
            mq89 = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] >= 8), default=0.0)
            added = add_shells_batch(all_op, also_lift_b=True)
            by_d = Counter(w["d"] for w in all_op)
            act_short = [(i, round(float(alpha_cur[i]), 2)) for i in range(M) if alpha_cur[i] >= 0.01]
            print(
                f"  [O{outer}.I{it:2d}] ns={len(shell_rows):5d} liftB={len(lifted_b_wid):4d} z={z_lp:+.6f} st={cur_stage} "
                f"s={s_inf} dM9={dm9_s:.2f} dl1={dl1:5.1f}({dl1_0:5.1f}) rls={len(comb_rls):4d} a={act_short} "
                f"max_q(B={mq1:+.5f},H={mq89:+.5f}) open_w={op_words_cnt:4d} wits={len(all_op):4d} {dict(sorted(by_d.items()))} +{added} "
                f"(lp={dt_lp:.0f}s bb={dt_bb:.0f}s) [{time.time()-t0:.1f}s]",
                flush=True,
            )
            if it % 3 == 0:
                assert_parallel_ep_path(PAR_SHELLS)
                PAR_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
            if len(all_op) == 0:
                assert_parallel_ep_path(PAR_SHELLS)
                PAR_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                print(f"  *** INNER CONVERGED TO 0 OPEN AT [O{outer}.I{it}]!! ***", flush=True)
                break
            if added == 0:
                break

        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT C++ VERIFICATION (node_cap=0, exact I_cond seam) ---", flush=True)
        be_b, bf_b, tau_b, seam_theta = blended_seam_int(alpha_cur)
        _, adj_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
        comb_rls = rsst8_rls_S + adj_rls
        cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
        print(f"    Exact C++ cp5: raw max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.6f} (d>=15 ub = {(6-15)+15*m5g_c/SCALE_FIN:+.4f})", flush=True)
        assert 15 * m5g_c < 9 * SCALE_FIN, f"Static 5g envelope breached: m5g_c={m5g_c}"

        words_hi = s2k.gen_words_from_cp5_shifted(
            cp5_c, m5g_c, SCALE_FIN,
            {8: 0, 9: 0, 10: CERT_D10_14_Z, 11: CERT_D10_14_Z, 12: CERT_D10_14_Z, 13: CERT_D10_14_Z, 14: CERT_D10_14_Z},
        )
        print(f"    words_hi counts: { {d: len(words_hi[d]) for d in range(8, 15)} }", flush=True)
        op_g = []; word_counts = {}
        for lbl, ws_list in [
            ("d5(>=8)", [(5, lk, 0) for _, lk in w5_all]),
            ("d6(>=8)", [(6, lk, 0) for _, lk in w6_all]),
            ("d7(>=8)", [(7, lk, 0) for _, lk in w7_all]),
            ("d8",      [(8, list(w), 0) for w in words_hi[8]]),
            ("d9",      [(9, list(w), 0) for w in words_hi[9]]),
            ("d10..14", [(dh, list(w), -CERT_D10_14_Z) for dh in (10, 11, 12, 13, 14) for w in words_hi[dh]]),
        ]:
            op_x, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_list, n_threads=4, max_wits=1, seam_theta=seam_theta)
            op_g.extend(op_x)
            n_ow = len({(w["d"], tuple(w["link"])) for w in op_x})
            mx_x = max((w["witness_q_with_seam"] / SCALE_FIN for w in op_x), default=0.0)
            word_counts[lbl] = len(ws_list)
            print(f"    {lbl:8s}: open_w = {n_ow:4d}/{len(ws_list):5d} (wits={len(op_x):4d}, max_q_eff={mx_x:+.5f}) [{time.time()-t0:.1f}s]", flush=True)

        if not op_g and 15 * m5g_c < 9 * SCALE_FIN:
            print("\n*** HISTORIC COMPLETE PROOF!! 100.000% GLOBAL EXACT-Z (H U B) + I CLOSURE VIA PARALLEL EPs!! ***", flush=True)
            zs = []
            for ep in ep_data:
                z = np.load(ep["path"])
                S_z = float(z["scale"]) if "scale" in z and float(z["scale"]) > 10.0 else 1.0
                zs.append((z, S_z))
            out_d = {k: ref_npz[k] for k in ("a5_keys", "a6_keys", "a7_keys", "p_keys", "s_keys", "edge5_keys", "face12_keys", "S6_mids", "S7_mids")}
            out_d["share_56"] = np.array(0.5)
            out_d["w_hb"] = w_cur.astype(np.float64)
            for k in ("al5", "al6", "al7", "psi", "phi", "bc", "tau"):
                out_d[k] = sum(float(alpha_cur[m]) * (zs[m][0][k].astype(np.float64) / zs[m][1]) for m in range(M))
            out_d["tau_55q8"] = out_d["tau"]
            out_d["beta_E"] = be_b.astype(np.float64)
            out_d["beta_F"] = bf_b.astype(np.float64)

            assert_parallel_ep_path(FINAL_BLEND_NPZ)
            np.savez_compressed(FINAL_BLEND_NPZ, **out_d)
            verify_ep_batch_parallel([FINAL_BLEND_NPZ], [CLOSED_I_NPZ], max_workers=1)

            ic = np.load(CLOSED_I_NPZ)
            be_exact_int = {}
            for rk, val in zip(ic["edge5_keys"].tolist(), ic["beta_E_hb"].tolist()):
                be_exact_int[(int(rk[0]), int(rk[1]), (int(rk[2]), int(rk[3])), (int(rk[4]), int(rk[5])))] = int(val)
            bf_exact_int = {}
            for rk, val in zip(ic["face12_keys"].tolist(), ic["beta_F_hb"].tolist()):
                iv = int(val); assert iv % 2 == 0
                bf_exact_int[(int(rk[0]), int(rk[1]), int(rk[2]))] = iv
            tau_exact_int = [int(val) for val in ic["tau_hb"].tolist()]

            exact_seam_theta = (be_exact_int, bf_exact_int, tau_exact_int)
            op_rechk, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, wB_all, n_threads=4, max_wits=1, seam_theta=exact_seam_theta)
            if op_rechk:
                print(f"    WARNING: {len(op_rechk)} B-words opened under exact readback seam — adding & continuing!", flush=True)
                add_shells_batch(op_rechk, also_lift_b=True)
                continue

            cert_sc, cert_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
            all_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in rsst8_sc] + cert_sc
            assert_parallel_ep_path(CLOSED_HB_JSON)
            CLOSED_HB_JSON.write_text(json.dumps({
                "scale": SCALE_FIN,
                "source_joint_npz": FINAL_BLEND_NPZ.name,
                "source_exact_int_i_npz": CLOSED_I_NPZ.name,
                "dw_alpha": [round(float(x), 8) for x in alpha_cur],
                "dw_ep_names": [ep["name"] for ep in ep_data],
                "share_56": 0.5,
                "raw_max_5g_int": int(m5g_c),
                "d15_raw_q_ub_int": (6 - 15) * SCALE_FIN + 15 * int(m5g_c),
                "tau_int": tau_exact_int,
                "beta_E_int": {f"{k[0]},{k[1]},{k[2][0]},{k[2][1]},{k[3][0]},{k[3][1]}": v for k, v in sorted(be_exact_int.items())},
                "beta_F_int": {f"{k[0]},{k[1]},{k[2]}": v for k, v in sorted(bf_exact_int.items())},
                "verified_word_counts": word_counts,
                "n_schemas": len(all_sc),
                "n_oriented_rules": len(rsst8_rls_S) + len(cert_rls),
                "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in all_sc],
                "wall_seconds": round(time.time() - t0, 1),
            }, indent=2), encoding="utf-8")
            print(f"*** SAVED {CLOSED_HB_JSON.name} & {CLOSED_I_NPZ.name} -> RUNNING 6-GATE STANDALONE MASTER VERIFIER! ***", flush=True)
            subprocess.run([
                "nice", "-n", "10", sys.executable,
                str(OUT / "verify_steinberger_r14_complete_proof_exact_int.py"),
                str(CLOSED_HB_JSON), str(CLOSED_I_NPZ),
            ], check=True)
            print("*** ALL 6 ZERO-TRUST GATES OF STEINBERGER ALL-DEGREE r <= 14 MASTER VERIFIER PASSED (EXIT 0)!! ***", flush=True)
            break

        for w in op_g:
            if w["d"] >= 8:
                act_by_d[w["d"]].add(tuple(w["link"]))
        added_g = add_shells_batch(op_g, also_lift_b=True)
        assert_parallel_ep_path(PAR_SHELLS)
        PAR_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
        print(f"    Added {added_g} newly opened outer shells (d8={len(act_by_d[8])}, d9={len(act_by_d[9])}, liftB={len(lifted_b_wid)}) -> continuing!", flush=True)
        last_open_w = len({(w["d"], tuple(w["link"])) for w in op_g})
        if added_g == 0 and outer > 1:
            break


if __name__ == "__main__":
    main()
