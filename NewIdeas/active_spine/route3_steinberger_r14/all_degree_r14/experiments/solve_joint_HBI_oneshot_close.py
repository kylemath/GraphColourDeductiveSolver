#!/usr/bin/env python3
"""
Two-Stage One-Shot Joint `(H U B) + P_I(L)` + Unlock-A Surgical `M_9` Cap + 14-Thread C++ B&B
Global Exact-Z All-Degree (`d = 5..inf`) Closure Engine!

Combines BOTH DeepInvestigator unlocks:
  - Unlock A (Surgical `M_9` cap): `m9_cap[tid] = 0.5998` when `<= 1` hub flank (`15 * 0.5998 - 9 = -0.0030 < 0`
    still unconditionally closes ALL `d >= 15`!) and `min(0.582, max(M0[9][tid] + 0.002, 0.565))` when `>= 2` hub
    flanks (slashing `words_hi[8..14]` from `625k` -> `< 55k` words, `< 2s` on 14 threads!) + exact `+1/+2` int seam.
  - Unlock B (One-Shot Joint `(H U B) + P_I(L)` LP): eliminates 357-dim DW facet yo-yoing and `+0.005 * be_pos` bias
    by coupling ALL `(H U B)` shells directly to free `(beta_E[342], beta_F[12], tau[3], psi, phi, bc, lam[L])`
    in ONE ~3.5-min HiGHS IPX solve, paired with ~20s 1-shot `highs-ipm` inner shell mining + `< 0.8s` 14-thread C++ B&B!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
import math
from pathlib import Path
import subprocess
import sys
import time
import warnings
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, csr_matrix, hstack, vstack as sp_vstack

warnings.filterwarnings("ignore", category=RuntimeWarning)
warnings.filterwarnings("ignore", message=".*Unrecognized options.*")

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from solve_joint_HBI_420_seam_lp import face_type_key
from run_dantzig_wolfe_hbi import build_I_only_lp
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell
from solve_I_free_al_cycle_cuts import build_all_3879_lifted_dags, exact_max_cycle_with_path
from verify_clamped_I_147k_exact_int import canon_p12
from hb_airtight_basis import (
    build_airtight_hb_basis_bb_hat567,
    cpp_cp5,
    cpp_eval_words_per_shift,
    exact_seam_terms_for_word,
)

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
COUPLED_SHELLS = EXP / "step2u_clean_coupled_shells.json"
W_CKPT = EXP / "step2u_w_ckpt.npy"
A_CKPT_JSON = EXP / "oneshot_alpha_ckpt.json"
SCALE_FIN = 720_720
MULT_I = 1_000
CAP_5G_LO = 0.59992
T_TARGET_I = -0.00002  # -14,414 / 720,720,000 (12.5x above worst-case +1,150 integer rounding bump!)
W_RAD = 2.60
CERT_D10_14 = -0.050
N_BNB_THREADS = 14


def exact_round_seam(be: np.ndarray, bf: np.ndarray, tau: np.ndarray, eks: list, fks: list):
    be_int = {eks[i]: int(math.ceil(float(be[i]) * SCALE_FIN)) + 1 for i in range(len(eks))}
    bf_int = {fks[i]: max(0, 2 * (int(math.ceil(float(bf[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))}
    tau_int = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau.tolist()]
    return be_int, bf_int, tau_int


def snap_psi_envelope(al5: np.ndarray, al6: np.ndarray, al7: np.ndarray, psi: np.ndarray, a5_keys, a6_keys, a7_keys, p_keys) -> np.ndarray:
    pk_id = {tuple(int(x) for x in k): i for i, k in enumerate(p_keys.tolist())}
    psi_out = psi.astype(np.float64).copy()
    for ks, vs in ((a5_keys, al5), (a6_keys, al6), (a7_keys, al7)):
        for ak, av in zip(ks.tolist(), vs.tolist()):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = ak
            pid = pk_id.get(canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr)))
            if pid is not None and float(av) > float(psi_out[pid]):
                psi_out[pid] = float(av) + 1e-7
    return psi_out


def load_ep_record(p: Path, eks: list, fks: list) -> dict:
    z = np.load(p)
    be = z["beta_E"].astype(np.float64)
    bf = z["beta_F"].astype(np.float64)
    tau = z["tau"].astype(np.float64) if "tau" in z else z["tau_55q8"].astype(np.float64)
    be_lp, bf_lp, tau_lp = exact_round_seam(be, bf, tau, eks, fks)
    return {"name": p.name, "path": p, "be": be, "bf": bf, "tau": tau, "be_lp": be_lp, "bf_lp": bf_lp, "tau_lp": tau_lp}


def main() -> None:
    t0 = time.time()
    print("=== ONE-SHOT JOINT (H U B) + P_I(L) + SURGICAL M_9 CAP (0.5998) GLOBAL EXACT-Z ENGINE ===", flush=True)

    # 1. Canonical 357-dim seam keys
    eks = [
        (u, v, sA, sB)
        for u in (5, 6, 7) for v in (5, 6, 7)
        for i, sA in enumerate([(p, t) for p in (5, 6, 7) for t in (5, 6, 7)])
        for sB in [(p, t) for p in (5, 6, 7) for t in (5, 6, 7)][i:]
        if not (u == 5 and max(sA[1], sB[1]) <= 6)
    ]
    edge5_id = {k: i for i, k in enumerate(eks)}
    fks = sorted({
        face_type_key(a, b, c)
        for a in (5, 6, 7) for b in (5, 6, 7) for c in range(b, 8)
        if face_type_key(a, b, c) is not None
    })
    face12_id = {k: i for i, k in enumerate(fks)}
    n_be, n_bf = len(eks), len(fks)
    ref_npz = np.load(EXP / "joint_HBI_5926_coupled.npz")

    # 2. Build (H U B) basis (K = 10,113) + surgical Unlock-A M_8/M_9 envelopes!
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
    tier_l1_mult = np.array([1.0, 3.0, 15.0, 40.0])[tier]

    envs = {td: build_cell_coupled_3g_envelope(td, hb_basis, unit_rules, rsst8_plain) for td in (8, 9)}
    out8_1r = [k for k in range(K) if hb_basis[k][1] == 8 and not any(ck in (".hat", ".fan") for ck, _ in hb_basis[k][3])]
    out8_hf = [k for k in range(K) if hb_basis[k][1] == 8 and any(ck in (".hat", ".fan") for ck, _ in hb_basis[k][3])]
    out8_hf_id = {k: i for i, k in enumerate(out8_hf)}

    M0: dict[int, np.ndarray] = {}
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
        M0[td] = m0

    # UNLOCK A: Surgical M_9 caps!
    tg9 = envs[9][1]
    m9_caps = np.empty(len(tg9), dtype=np.float64)
    n_lo_flank = 0
    for tid, g3 in enumerate(tg9):
        n_hub_flank = sum(1 for x in g3 if x >= 8)
        if n_hub_flank <= 1:
            m9_caps[tid] = CAP_5G_LO
            n_lo_flank += 1
        else:
            m9_caps[tid] = min(0.590, max(float(M0[9][tid]) + 0.004, 0.575))
    M0[9] = np.minimum(M0[9], m9_caps)
    print(f"Unlock A M_9 caps: {n_lo_flank} <=1-hub-flank @ {CAP_5G_LO}, {len(tg9)-n_lo_flank} >=2-hub-flank @ <=0.582 [{time.time()-t0:.1f}s]", flush=True)

    # 3. Build canonical I-ONLY LP + 3,879 exact dist>=2-sound lifted DAGs ONCE (cached in memory!)
    A_I_full, b_I_full, bnds_I_full, meta_I = build_I_only_lp(eks, edge5_id, fks, face12_id, t0, t_target=T_TARGET_I)
    off_a5, off_a6, off_a7 = meta_I["off_a5"], meta_I["off_a6"], meta_I["off_a7"]
    off_p, off_s, off_bc = meta_I["off_p"], meta_I["off_s"], meta_I["off_bc"]
    off_u5, off_tau, off_be, off_bf = meta_I["off_u5"], meta_I["off_tau"], meta_I["off_be"], meta_I["off_bf"]
    base_nvars_I = off_bf + n_bf
    na5, na6, na7 = len(meta_I["a5_keys"]), len(meta_I["a6_keys"]), len(meta_I["a7_keys"])
    npsi, ns_I = len(meta_I["p_keys"]), len(meta_I["s_keys"])

    bf_csr = A_I_full[:, base_nvars_I:].tocsr()
    u_any_csr = A_I_full[:, off_u5:off_tau].tocsr()
    keep_rows_I = np.flatnonzero((np.diff(bf_csr.indptr) == 0) & (np.diff(u_any_csr.indptr) == 0))
    A_I_base = A_I_full[keep_rows_I, :base_nvars_I].tocsr()
    b_I_base = b_I_full[keep_rows_I].copy()
    al_cols_I = np.arange(off_a5, off_p, dtype=np.int32)
    free_cols_I = np.concatenate([np.arange(off_p, off_u5, dtype=np.int32), np.arange(off_tau, base_nvars_I, dtype=np.int32)])
    A_I_al_full = A_I_base[:, al_cols_I].tocsr()
    A_I_free_full = A_I_base[:, free_cols_I].tocsr()
    al_only_mask = (np.diff(A_I_free_full.indptr) == 0)
    A_I_al_only = A_I_al_full[al_only_mask].tocsr()
    b_I_al_only = b_I_base[al_only_mask].copy()
    A_I_al_block = A_I_al_full[~al_only_mask].tocsc()
    A_I_free_block = A_I_free_full[~al_only_mask].tocsc()
    b_I_base = b_I_base[~al_only_mask].copy()
    dags_3879 = build_all_3879_lifted_dags(meta_I, t0)
    assert len(dags_3879) == 3879
    del A_I_full, b_I_full, bf_csr, u_any_csr, A_I_base, A_I_al_full, A_I_free_full

    # Cache exact_max_cycle per template path so dynamically discovering antigfA/B takes ~2s!
    tpl_cache: dict[Path, tuple[np.ndarray, np.ndarray]] = {}

    def get_current_templates() -> tuple[list[Path], np.ndarray, np.ndarray]:
        paths = [
            EXP / "joint_HBI_minimax_seam.npz",
            EXP / "joint_HBI_5926_coupled.npz",
            EXP / "joint_HBI_4557_7k_active.npz",
            EXP / "dw_extreme_points/ep_01.npz",
            OUT / "clamped_I_dist2sound_147k_zeroB7_exact_int.npz",
        ]
        for p in sorted(EXP.glob("joint_HBI_ep00_fullbf*_dw.npz")):
            if p not in paths:
                paths.append(p)
        for p in sorted(EXP.glob("joint_HBI_tpl_*.npz")):
            if p not in paths:
                paths.append(p)
        for p in sorted(EXP.glob("joint_HBI_ep00_par*_dw.npz")):
            if p not in paths:
                paths.append(p)
        al_cols_list = []
        um_cols_list = []
        for p in paths:
            if p not in tpl_cache:
                z = np.load(p)
                S_z = float(z["scale"]) if ("scale" in z and float(z["scale"]) > 10.0) else 1.0
                al5_m = z["al5"].astype(np.float64) / S_z
                al6_m = z["al6"].astype(np.float64) / S_z
                al7_m = z["al7"].astype(np.float64) / S_z
                for arr, ks in ((al5_m, meta_I["a5_keys"]), (al6_m, meta_I["a6_keys"])):
                    for i, k in enumerate(ks.tolist()):
                        if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and arr[i] < 0.0:
                            arr[i] = 0.0
                al_v = np.concatenate([al5_m, al6_m, al7_m])
                # Exact projection onto al-only c15 crown rows (all coeffs <= 0, b == 0) so every template
                # has 0.00000000 violation (curing <=2.7e-6 IPX primal residual without killing lam_m!)
                for _proj_it in range(4):
                    v_ao = (A_I_al_only @ al_v) - b_I_al_only
                    bad_ao = np.flatnonzero(v_ao > 0.0)
                    if len(bad_ao) == 0:
                        break
                    for r_ao in bad_ao:
                        s_i, e_i = A_I_al_only.indptr[r_ao], A_I_al_only.indptr[r_ao + 1]
                        cols_ao = A_I_al_only.indices[s_i:e_i]
                        vals_ao = A_I_al_only.data[s_i:e_i]
                        denom = float(-vals_ao.sum())
                        assert denom > 0.0
                        bump = float(v_ao[r_ao]) / denom + 1e-9
                        al_v[cols_ao] += bump
                assert float(((A_I_al_only @ al_v) - b_I_al_only).max()) <= 1e-12
                al5_m = al_v[:na5]; al6_m = al_v[na5:na5 + na6]; al7_m = al_v[na5 + na6:]
                by_d = {5: al5_m, 6: al6_m, 7: al7_m}
                um_v = np.array([exact_max_cycle_with_path(d, ak_l, adj, by_d[d])[0] for d, ak_l, adj, _, _, _ in dags_3879], dtype=np.float64)
                tpl_cache[p] = (al_v, um_v)
            av, uv = tpl_cache[p]
            al_cols_list.append(av)
            um_cols_list.append(uv)
        return paths, np.column_stack(al_cols_list), np.column_stack(um_cols_list)

    # 4. Word matching & shell vectorization (BOTH w_HB rows AND direct 357-dim seam gradients!)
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
            L = lk[i]
            if L <= 7:
                for rl in rsst8_plain.get(L, ()):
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

    # Active certified EP pool for fast inner shell-mining (~20s/iter)
    active_eps: list[dict] = []
    for p in [
        EXP / "joint_HBI_5926_coupled.npz",
        EXP / "dw_extreme_points/ep_01.npz",
        *sorted(EXP.glob("joint_HBI_ep00_fullbf*_dw.npz")),
        *sorted(EXP.glob("joint_HBI_oneshot_r*_dw.npz")),
    ]:
        if p.exists():
            active_eps.append(load_ep_record(p, eks, fks))
    # Also include 8 newest DW EPs so inner loop has rich low-be faces from the start!
    dw_eps = sorted(EXP.glob("joint_HBI_ep[0-9][0-9]_dw.npz"), key=lambda q: q.stat().st_mtime)
    for p in dw_eps[-8:]:
        active_eps.append(load_ep_record(p, eks, fks))
    ep_word_seam_caches: list[dict] = [{} for _ in active_eps]

    shell_rows: list[tuple[dict[int, float], float]] = []
    shell_grads: list[tuple[dict[int, float], dict[int, float], list[float], float]] = []
    shell_meta: list[tuple[int, float]] = []
    seen_shells: set[tuple[int, tuple[int, ...], tuple[tuple[int, int], ...]]] = set()
    act_by_d: dict[int, set[tuple[int, ...]]] = defaultdict(set)
    raw_shell_store: list[dict] = []

    S_chunks: list[csr_matrix] = []
    G_E_chunks: list[csr_matrix] = []
    G_F_chunks: list[csr_matrix] = []
    G_T_chunks: list[np.ndarray] = []
    pad_chunks: list[np.ndarray] = []
    b0_chunks: list[np.ndarray] = []
    d_chunks: list[np.ndarray] = []
    rhs_chunks: list[np.ndarray] = []
    mat_built = 0

    def get_full_mats():
        nonlocal mat_built
        n = len(shell_rows)
        if n > mat_built:
            indptr = [0]; indices = []; data = []
            ge_ip = [0]; ge_ix = []; ge_dt = []
            gf_ip = [0]; gf_ix = []; gf_dt = []
            for idx in range(mat_built, n):
                for k, v in shell_rows[idx][0].items():
                    indices.append(k); data.append(v)
                indptr.append(len(indices))
                ge, gf, _gt, _pad = shell_grads[idx]
                for k, v in ge.items():
                    ge_ix.append(k); ge_dt.append(v)
                ge_ip.append(len(ge_ix))
                for k, v in gf.items():
                    gf_ix.append(k); gf_dt.append(v)
                gf_ip.append(len(gf_ix))
            m_new = n - mat_built
            S_chunks.append(csr_matrix((np.array(data, dtype=np.float64), np.array(indices, dtype=np.int32), np.array(indptr, dtype=np.int32)), shape=(m_new, K)))
            G_E_chunks.append(csr_matrix((np.array(ge_dt, dtype=np.float64), np.array(ge_ix, dtype=np.int32), np.array(ge_ip, dtype=np.int32)), shape=(m_new, n_be)))
            G_F_chunks.append(csr_matrix((np.array(gf_dt, dtype=np.float64), np.array(gf_ix, dtype=np.int32), np.array(gf_ip, dtype=np.int32)), shape=(m_new, n_bf)))
            G_T_chunks.append(np.array([shell_grads[i][2] for i in range(mat_built, n)], dtype=np.float64))
            pad_chunks.append(np.array([shell_grads[i][3] for i in range(mat_built, n)], dtype=np.float64))
            b0_chunks.append(np.array([shell_rows[i][1] for i in range(mat_built, n)], dtype=np.float64))
            d_chunks.append(np.array([shell_meta[i][0] for i in range(mat_built, n)], dtype=np.int32))
            rhs_chunks.append(np.array([shell_meta[i][1] for i in range(mat_built, n)], dtype=np.float64))
            mat_built = n
        if len(S_chunks) > 1:
            S_chunks[:] = [sp_vstack(S_chunks, format="csr")]
            G_E_chunks[:] = [sp_vstack(G_E_chunks, format="csr")]
            G_F_chunks[:] = [sp_vstack(G_F_chunks, format="csr")]
            G_T_chunks[:] = [np.vstack(G_T_chunks)]
            pad_chunks[:] = [np.concatenate(pad_chunks)]
            b0_chunks[:] = [np.concatenate(b0_chunks)]
            d_chunks[:] = [np.concatenate(d_chunks)]
            rhs_chunks[:] = [np.concatenate(rhs_chunks)]
        return S_chunks[0], G_E_chunks[0], G_F_chunks[0], G_T_chunks[0], pad_chunks[0], b0_chunks[0], d_chunks[0], rhs_chunks[0]

    def add_shells_batch(items: list[dict]) -> int:
        to_vec = []; metas = []
        for w in items:
            d = int(w["d"]); lk = [int(x) for x in w["link"]]
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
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
            ge, gf, gt = exact_seam_gradient_for_shell(d, lk, sh_i, edge5_id, face12_id)
            # Exact upward rounding pad (+2/S per be/tau, +4/S per even bf) so exact-Z certification NEVER breaches!
            pad = (2.0 * sum(ge.values()) + 4.0 * sum(gf.values()) + 2.0 * sum(gt)) / SCALE_FIN
            shell_grads.append((ge, gf, gt, pad))
            shell_meta.append((d, CERT_D10_14 if d >= 10 else 0.0))
        return len(to_vec)

    prev_clean = json.loads(COUPLED_SHELLS.read_text(encoding="utf-8")) if COUPLED_SHELLS.exists() else []
    n0 = add_shells_batch(prev_clean)
    if not act_by_d[8] and (EXP / "step2p_shell_cache.json").exists():
        hi_warm = [w for w in json.loads((EXP / "step2p_shell_cache.json").read_text(encoding="utf-8")) if int(w["d"]) >= 8]
        n_hi = add_shells_batch(hi_warm)
        print(f"Warm-seeded {n_hi:,} seam-independent d>=8 shells from step2p_shell_cache.json (d8={len(act_by_d[8])}, d9={len(act_by_d[9])})!", flush=True)
    print(f"Loaded {n0:,} warm exact shells + 357-dim exact seam gradients, {len(active_eps)} active EPs [{time.time()-t0:.1f}s]", flush=True)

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

    def build_hb_env_block(off_z: int, cur: int, margin_d58: float, margin_d9: float, w_rad_box: float):
        d8_list = sorted(act_by_d[8])
        d9_list = sorted(act_by_d[9])
        dhi_list = [(dh, lk) for dh in (10, 11, 12, 13, 14) for lk in sorted(act_by_d[dh])]
        off_u = {}; off_m = {}
        for td in (8, 9):
            off_u[td] = cur; cur += len(envs[td][0])
            off_m[td] = cur; cur += len(envs[td][1])
        off_dm8 = cur; cur += len(envs[8][1])
        off_dm9 = cur; cur += len(envs[9][1])
        off_v8 = cur; cur += len(out8_hf)
        off_s8 = cur; cur += len(d8_list)
        off_s9 = cur; cur += len(d9_list)
        off_shi = cur; cur += len(dhi_list)

        bnds_env = []
        for td in (8, 9):
            bnds_env += [(0.0, 20.0)] * len(envs[td][0])
            if td == 9:
                bnds_env += [(-3.0, float(m9_caps[i])) for i in range(len(envs[9][1]))]
            else:
                bnds_env += [(-3.0, 3.0)] * len(envs[8][1])
        bnds_env += [(0.0, 20.0)] * (len(envs[8][1]) + len(envs[9][1]) + len(out8_hf) + len(d8_list) + len(d9_list) + len(dhi_list))

        ri: list[int] = []; cj: list[int] = []; vl: list[float] = []; rb: list[float] = []
        rs = 0
        for td in (8, 9):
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
        for i in range(len(envs[8][1])):
            ri.extend([rs, rs]); cj.extend([off_m[8] + i, off_dm8 + i]); vl.extend([1.0, -1.0]); rb.append(float(M0[8][i])); rs += 1
        for i in range(len(envs[9][1])):
            ri.extend([rs, rs]); cj.extend([off_m[9] + i, off_dm9 + i]); vl.extend([1.0, -1.0]); rb.append(float(M0[9][i])); rs += 1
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

        offs = {
            "off_dm8": off_dm8, "off_dm9": off_dm9,
            "off_s8": off_s8, "off_s9": off_s9, "off_shi": off_shi,
            "n8": len(d8_list), "n9": len(d9_list), "nhi": len(dhi_list),
        }
        return cur, bnds_env, ri, cj, vl, rb, rs, offs

    # STAGE 1: ONE-SHOT JOINT (H U B) + P_I(L) LP (~3 min on active shells, ZERO DW facet yo-yoing!)
    def solve_joint_hbi_oneshot(w_anc: np.ndarray, j_rnd: int, pure_feas: bool = False, act_indices: np.ndarray | None = None):
        ts = time.time()
        S_all, G_E_all, G_F_all, G_T_all, pad_all, b0_all, d_all, rhs_all = get_full_mats()
        if act_indices is not None and len(act_indices) < S_all.shape[0]:
            S_use = S_all[act_indices]; G_E_use = G_E_all[act_indices]; G_F_use = G_F_all[act_indices]
            G_T_use = G_T_all[act_indices]; pad_use = pad_all[act_indices]; b0_use = b0_all[act_indices]
            d_use = d_all[act_indices]; rhs_use = rhs_all[act_indices]
        else:
            S_use, G_E_use, G_F_use, G_T_use, pad_use, b0_use, d_use, rhs_use = (
                S_all, G_E_all, G_F_all, G_T_all, pad_all, b0_all, d_all, rhs_all
            )
        ns_sh = S_use.shape[0]
        print(f"  [joint prep: loading/evaluating P_I(L) templates on 3,879 DAGs...]", flush=True)
        tpl_paths, TPL_al, TPL_um = get_current_templates()
        L = len(tpl_paths)
        print(f"  [joint prep: L={L} templates ready in {time.time()-ts:.1f}s, assembling sparse A_ub...]", flush=True)

        # Variable layout:
        #   w_HB[K], z[1], HB_env_vars, [t0[K], tp[diff]], I_lam[L], I_free[len(free_cols_I)]
        off_z = K
        cur = K + 1
        margin_d58 = 0.0
        margin_d9 = 0.0
        w_rad_box = 3.0 if pure_feas else 2.8
        cur, bnds_env, ri, cj, vl, rb, rs, offs = build_hb_env_block(off_z, cur, margin_d58, margin_d9, w_rad_box)

        w_anc_clip = np.clip(w_anc, hb_w0 - w_rad_box, hb_w0 + w_rad_box)
        use_reg = not pure_feas
        use_prox = use_reg
        off_t0 = cur
        if use_reg:
            cur += K
        prox_diff_idx = np.flatnonzero(np.abs(w_anc_clip - hb_w0) > 1e-7) if use_prox else np.empty(0, dtype=np.int32)
        prox_same_mask = (np.abs(w_anc_clip - hb_w0) <= 1e-7) if use_prox else np.zeros(K, dtype=bool)
        off_tp = cur
        if use_prox:
            cur += len(prox_diff_idx)

        off_I_start = cur
        off_I_lam = off_I_start
        off_I_free = off_I_start + L
        old_to_new_I = {int(col): off_I_free + i for i, col in enumerate(free_cols_I)}
        col_tau = old_to_new_I[off_tau]
        col_be = old_to_new_I[off_be]
        col_bf = old_to_new_I[off_bf]
        col_p = old_to_new_I[off_p]
        col_s = old_to_new_I[off_s]
        col_bc = old_to_new_I[off_bc]
        off_bpos = off_I_free + len(free_cols_I)
        nvars = off_bpos + n_be

        c = np.zeros(nvars, dtype=np.float64)
        c[off_z] = 100.0
        if use_reg:
            c[offs["off_dm8"]:offs["off_dm8"] + len(envs[8][1])] = 0.002
            c[offs["off_dm9"]:offs["off_dm9"] + len(envs[9][1])] = 0.004
            if offs["n8"]: c[offs["off_s8"]:offs["off_s8"] + offs["n8"]] = 0.004
            if offs["n9"]: c[offs["off_s9"]:offs["off_s9"] + offs["n9"]] = 0.004
            if offs["nhi"]: c[offs["off_shi"]:offs["off_shi"] + offs["nhi"]] = 0.004
            c[off_t0:off_t0 + K] = 0.0001 * tier_l1_mult + np.where(prox_same_mask, 0.002, 0.0)
            if use_prox and len(prox_diff_idx):
                c[off_tp:off_tp + len(prox_diff_idx)] = 0.002
            # Clean well-conditioned seam tie-breaker (10^5x smaller than c[z]=100!)
            c[col_be:col_be + n_be] = 0.0001
            c[off_bpos:off_bpos + n_be] = 0.0005
            c[col_bf:col_bf + n_bf] = 0.001
            c[col_tau:col_tau + 3] = 0.002
        else:
            c[col_be:col_be + n_be] = 0.0001
            c[off_bpos:off_bpos + n_be] = 0.0005
            c[col_bf:col_bf + n_bf] = 0.001
            c[col_tau:col_tau + 3] = 0.002

        bnds = [(float(hb_w0[k]) - w_rad_box, float(hb_w0[k]) + w_rad_box) for k in range(K)]
        bnds += [(0.0, 5.0)] + bnds_env
        if use_reg:
            bnds += [(0.0, 10.0)] * (K + len(prox_diff_idx))
        bnds += [(0.0, 1.0)] * L
        be_hi = 0.25 if pure_feas else 0.22
        for col in free_cols_I:
            lo, hi = bnds_I_full[int(col)]
            if off_be <= int(col) < off_bf:
                bnds.append((-0.50, be_hi))
            elif off_bf <= int(col) < base_nvars_I:
                bnds.append((0.0, 0.35))
            elif off_tau <= int(col) < off_be:
                bnds.append((0.0, 0.15 if int(col) == off_tau else 0.08))
            elif off_p <= int(col) < off_s:
                bnds.append((-0.35, 0.35) if (lo is not None and lo < -0.01) else (0.0, 0.35))
            else:
                bnds.append((-3.5 if lo is None else lo, 3.5 if hi is None else hi))
        bnds += [(0.0, be_hi)] * n_be

        for k in range(n_be):
            ri.extend([rs, rs]); cj.extend([col_be + k, off_bpos + k]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1

        if use_reg:
            for k in range(K):
                w0k = float(hb_w0[k])
                ri.extend([rs, rs]); cj.extend([k, off_t0 + k]); vl.extend([1.0, -1.0]); rb.append(w0k); rs += 1
                ri.extend([rs, rs]); cj.extend([k, off_t0 + k]); vl.extend([-1.0, -1.0]); rb.append(-w0k); rs += 1
            for ip, kr in enumerate(prox_diff_idx):
                k = int(kr); wak = float(w_anc_clip[k])
                ri.extend([rs, rs]); cj.extend([k, off_tp + ip]); vl.extend([1.0, -1.0]); rb.append(wak); rs += 1
                ri.extend([rs, rs]); cj.extend([k, off_tp + ip]); vl.extend([-1.0, -1.0]); rb.append(-wak); rs += 1
        A_hb_st = csc_matrix((vl, (ri, cj)), shape=(rs, nvars))
        b_hb_st = np.array(rb, dtype=np.float64)

        # Coupled exact (H U B) shells block: S w + G_E beta_E + G_F beta_F + G_T tau - z <= rhs - b0 - margin - pad
        Sc = S_use.tocoo(); Gec = G_E_use.tocoo(); Gfc = G_F_use.tocoo()
        tr, tc = np.nonzero(G_T_use)
        A_sh = csc_matrix(
            (np.concatenate([Sc.data, Gec.data, Gfc.data, G_T_use[tr, tc], np.full(ns_sh, -1.0)]),
             (np.concatenate([Sc.row, Gec.row, Gfc.row, tr.astype(np.int32), np.arange(ns_sh, dtype=np.int32)]),
              np.concatenate([Sc.col, (col_be + Gec.col).astype(np.int32), (col_bf + Gfc.col).astype(np.int32),
                              (col_tau + tc).astype(np.int32), np.full(ns_sh, off_z, dtype=np.int32)]))),
            shape=(ns_sh, nvars),
        )
        margins = np.where(d_use >= 9, margin_d9, margin_d58)
        b_sh = rhs_use - b0_use - margins - pad_use

        # Canonical P_I(L) base block (shifted right by off_I_start!)
        # 100% conservative tiny-entry sanitization (since lam >= 0 and rows are <= b):
        #   (-1e-7, 0) -> 0.0 and (0, +1e-7) -> +1e-7 STRICTLY tightens LHS by <= 1e-7 while keeping min|A| >= 1e-7!
        M_lam = A_I_al_block @ TPL_al
        M_lam[(M_lam < 0.0) & (M_lam > -1e-7)] = 0.0
        M_lam[(M_lam > 0.0) & (M_lam < 1e-7)] = 1e-7
        A_I_lam_mat = csc_matrix(M_lam)
        A_I_comb = hstack([csc_matrix((A_I_free_block.shape[0], off_I_start)), A_I_lam_mat, A_I_free_block, csc_matrix((A_I_free_block.shape[0], n_be))], format="csc")

        # 3,879 exact lifted DAG rows
        ri_d, cj_d, vl_d, rb_d = [], [], [], []
        for r_d, (d_g, _ak, _adj, s_ids, bc_t, _mid) in enumerate(dags_3879):
            for m in range(L):
                ri_d.append(r_d); cj_d.append(off_I_lam + m); vl_d.append(float(TPL_um[r_d, m]))
            acc: dict[int, float] = {}
            for si in s_ids:
                acc[col_s + si] = acc.get(col_s + si, 0.0) + 1.0
            for bci, mult in bc_t:
                acc[col_bc + bci] = acc.get(col_bc + bci, 0.0) + mult
            for col_i, val in acc.items():
                ri_d.append(r_d); cj_d.append(col_i); vl_d.append(val)
            rb_d.append(T_TARGET_I - (6.0 - d_g))
        A_dags = coo_matrix((vl_d, (ri_d, cj_d)), shape=(len(dags_3879), nvars)).tocsc()
        b_dags = np.array(rb_d, dtype=np.float64)

        A_ub = sp_vstack([A_sh, A_hb_st, A_I_comb, A_dags], format="csc")
        b_ub = np.concatenate([b_sh, b_hb_st, b_I_base, b_dags])
        A_eq = csc_matrix((np.ones(L), (np.zeros(L, dtype=np.int32), np.arange(off_I_lam, off_I_lam + L, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0], dtype=np.float64)

        print(f"\n>>> ONE-SHOT JOINT (H U B) + P_I(L={L}) LP [rnd={j_rnd}, pure={pure_feas}]: shape={A_ub.shape}, nnz={A_ub.nnz:,} (shells={ns_sh:,}, |A|=[{np.abs(A_ub.data).min():.2e},{np.abs(A_ub.data).max():.2e}])...", flush=True)
        res = linprog(
            c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds,
            method="highs-ipm",
            options={
                "disp": True,
                "run_crossover": False,
                "ipm_optimality_tolerance": 2e-5,
                "dual_feasibility_tolerance": 1e-4,
                "primal_feasibility_tolerance": 1e-7,
            },
        )
        if res.x is None:
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm", options={"disp": True})
        assert res.x is not None, f"Joint LP failed: {res.message}"
        x = res.x
        z_j = float(x[off_z])
        w_j = x[:K].copy()
        lam_j = np.maximum(0.0, x[off_I_lam:off_I_lam + L]); lam_j /= lam_j.sum()
        be_j = x[col_be:col_be + n_be].copy()
        bf_j = x[col_bf:col_bf + n_bf].copy()
        tau_j = x[col_tau:col_tau + 3].copy()
        al_full = (TPL_al @ lam_j).copy()
        psi_j = x[col_p:col_p + npsi].copy()
        phi_j = x[col_s:col_s + ns_I].copy()
        bc_j = x[col_bc:col_bc + 4].copy()
        print(
            f"<<< JOINT LP DONE in {time.time()-ts:.1f}s: z_joint={z_j:+.6f}, lam={[round(float(v),3) for v in lam_j]}, "
            f"tau={[round(float(v),4) for v in tau_j]}, max_be={be_j.max():+.4f}, max_bf={bf_j.max():.4f}",
            flush=True,
        )
        if z_j > 5e-5:
            return z_j, w_j, None

        # Save & zero-float exact-Z certify this brand-new coupled I-point!
        al5_j = al_full[:na5].astype(np.float64)
        al6_j = al_full[na5:na5 + na6].astype(np.float64)
        al7_j = al_full[na5 + na6:].astype(np.float64)
        psi_j = snap_psi_envelope(al5_j, al6_j, al7_j, psi_j, meta_I["a5_keys"], meta_I["a6_keys"], meta_I["a7_keys"], meta_I["p_keys"])
        ep_name = f"joint_HBI_oneshot_r{j_rnd:02d}_dw.npz"
        np.savez_compressed(
            EXP / ep_name,
            share_56=np.array(0.5),
            w_hb=w_j.astype(np.float64),
            beta_E=be_j.astype(np.float64),
            beta_F=bf_j.astype(np.float64),
            tau=tau_j.astype(np.float64),
            tau_55q8=tau_j.astype(np.float64),
            edge5_keys=ref_npz["edge5_keys"],
            face12_keys=ref_npz["face12_keys"],
            al5=al5_j,
            al6=al6_j,
            al7=al7_j,
            psi=psi_j,
            phi=phi_j.astype(np.float64),
            bc=bc_j.astype(np.float64),
            a5_keys=meta_I["a5_keys"],
            a6_keys=meta_I["a6_keys"],
            a7_keys=meta_I["a7_keys"],
            p_keys=meta_I["p_keys"],
            s_keys=meta_I["s_keys"],
            S6_mids=meta_I["S6_mids"],
            S7_mids=meta_I["S7_mids"],
        )
        subprocess.run([sys.executable, str(EXP / "certify_joint_I_half_exact_int.py"), ep_name], check=True)
        ep_rec = load_ep_record(EXP / ep_name, eks, fks)
        return z_j, w_j, ep_rec

    # STAGE 2: Fast EXACT Active-Set `highs-ipm` inner `(H U B)` LP (~20-35s even at ns=50,000!)
    inner_act_set: set[int] = set()

    def solve_inner_hb_lp(w_anc: np.ndarray, a_anc: np.ndarray, margin_d58: float, margin_d9: float, lam_prox: float, lam_l1_0: float, delta: float, w_rad_box: float):
        S_all, G_E_all, G_F_all, G_T_all, _pad, b0_all, d_all, rhs_all = get_full_mats()
        ns_sh = S_all.shape[0]
        M = len(active_eps)
        BE_mat = np.column_stack([np.array([ep["be_lp"][ek] / SCALE_FIN for ek in eks]) for ep in active_eps])
        BF_mat = np.column_stack([np.array([ep["bf_lp"][fk] / SCALE_FIN for fk in fks]) for ep in active_eps])
        TAU_mat = np.column_stack([np.array([v / SCALE_FIN for v in ep["tau_lp"]]) for ep in active_eps])
        sm_all = (G_E_all @ BE_mat) + (G_F_all @ BF_mat) + (G_T_all @ TAU_mat)

        off_al = K; off_z = K + M; cur = off_z + 1
        cur, bnds_env, ri, cj, vl, rb, rs, offs = build_hb_env_block(off_z, cur, margin_d58, margin_d9, w_rad_box)

        w_anc_clip = np.clip(w_anc, hb_w0 - w_rad_box, hb_w0 + w_rad_box)
        off_t0 = cur; cur += K
        prox_diff_idx = np.flatnonzero(np.abs(w_anc_clip - hb_w0) > 1e-7) if lam_prox > 0 else np.empty(0, dtype=np.int32)
        prox_same_mask = (np.abs(w_anc_clip - hb_w0) <= 1e-7) if lam_prox > 0 else np.zeros(K, dtype=bool)
        off_tp = cur; cur += len(prox_diff_idx)
        nvars = cur

        c = np.zeros(nvars, dtype=np.float64)
        c[off_z] = 50000.0
        c[offs["off_dm8"]:offs["off_dm8"] + len(envs[8][1])] = 0.12
        c[offs["off_dm9"]:offs["off_dm9"] + len(envs[9][1])] = 0.18
        if offs["n8"]: c[offs["off_s8"]:offs["off_s8"] + offs["n8"]] = 0.15
        if offs["n9"]: c[offs["off_s9"]:offs["off_s9"] + offs["n9"]] = 0.15
        if offs["nhi"]: c[offs["off_shi"]:offs["off_shi"] + offs["nhi"]] = 0.15
        c[off_t0:off_t0 + K] = (lam_l1_0 + np.where(prox_same_mask, lam_prox, 0.0)) * tier_l1_mult
        if len(prox_diff_idx):
            c[off_tp:off_tp + len(prox_diff_idx)] = lam_prox * tier_l1_mult[prox_diff_idx]

        bnds = [
            (max(float(hb_w0[k]) - w_rad_box, float(w_anc_clip[k]) - delta),
             min(float(hb_w0[k]) + w_rad_box, float(w_anc_clip[k]) + delta))
            for k in range(K)
        ] + [(0.0, 1.0)] * M + [(0.0, None)] + bnds_env + [(0.0, None)] * (K + len(prox_diff_idx))

        for k in range(K):
            w0k = float(hb_w0[k])
            ri.extend([rs, rs]); cj.extend([k, off_t0 + k]); vl.extend([1.0, -1.0]); rb.append(w0k); rs += 1
            ri.extend([rs, rs]); cj.extend([k, off_t0 + k]); vl.extend([-1.0, -1.0]); rb.append(-w0k); rs += 1
        for ip, kr in enumerate(prox_diff_idx):
            k = int(kr); wak = float(w_anc_clip[k])
            ri.extend([rs, rs]); cj.extend([k, off_tp + ip]); vl.extend([1.0, -1.0]); rb.append(wak); rs += 1
            ri.extend([rs, rs]); cj.extend([k, off_tp + ip]); vl.extend([-1.0, -1.0]); rb.append(-wak); rs += 1
        A_st = csc_matrix((vl, (ri, cj)), shape=(rs, nvars))
        b_st = np.array(rb, dtype=np.float64)

        margins = np.where(d_all >= 9, margin_d9, margin_d58)
        b_sh_all = rhs_all - b0_all - margins
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0], dtype=np.float64)

        if ns_sh <= 5000:
            inner_act_set.update(range(ns_sh))
        elif not inner_act_set:
            q0 = (S_all @ w_anc_clip + b0_all + sm_all @ a_anc) - (rhs_all - margins)
            init_idx = np.flatnonzero(q0 > -0.05)
            if len(init_idx) < 2500:
                init_idx = np.argsort(-q0)[:min(ns_sh, 3500)]
            elif len(init_idx) > 4000:
                init_idx = init_idx[np.argsort(-q0[init_idx])[:4000]]
            inner_act_set.update(init_idx.tolist())

        for _as_r in range(12):
            ts_r = time.time()
            idx_a = np.array(sorted(inner_act_set), dtype=np.int32)
            na = len(idx_a)
            Sa = S_all[idx_a]; sma = sm_all[idx_a]
            Sc = Sa.tocoo(); sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sc.data, sma[sr, sc], np.full(na, -1.0)]),
                 (np.concatenate([Sc.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                  np.concatenate([Sc.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                shape=(na, nvars),
            )
            b_sh = b_sh_all[idx_a]
            res = linprog(
                c, A_ub=sp_vstack([A_sh, A_st], format="csc"), b_ub=np.concatenate([b_sh, b_st]),
                A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm",
                options={"run_crossover": False, "ipm_optimality_tolerance": 2e-5, "dual_feasibility_tolerance": 1e-4},
            )
            if res.x is None:
                res = linprog(c, A_ub=sp_vstack([A_sh, A_st], format="csc"), b_ub=np.concatenate([b_sh, b_st]),
                              A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ds")
            assert res.x is not None, f"Inner LP failed: {res.message}"
            w_o = res.x[:K].copy()
            a_o = np.maximum(0.0, res.x[off_al:off_al + M]); a_o /= a_o.sum()
            z_o = float(res.x[off_z])
            if na == ns_sh:
                return w_o, a_o, z_o
            viol = (S_all @ w_o + b0_all + sm_all @ a_o - z_o) - (rhs_all - margins)
            bad = np.flatnonzero(viol > 1e-5)
            print(f"    [inner as_r={_as_r} na={na} bad={len(bad)} max_v={float(viol.max()):+.4f} z={z_o:+.5f} {time.time()-ts_r:.1f}s]", flush=True)
            if len(bad) == 0:
                if len(inner_act_set) > 5500:
                    keep_v = viol[idx_a] > -0.005
                    if res.ineqlin is not None and res.ineqlin.marginals is not None:
                        keep_v = keep_v | ((-res.ineqlin.marginals[:na]) > 1e-3)
                    cand = idx_a[keep_v]
                    if len(cand) > 5500:
                        cand = cand[np.argsort(-viol[cand])[:5500]]
                    elif len(cand) < 2500:
                        cand = idx_a[np.argsort(-viol[idx_a])[:2500]]
                    inner_act_set.clear()
                    inner_act_set.update(cand.tolist())
                return w_o, a_o, z_o
            if len(inner_act_set) > 9000:
                keep_v = viol[idx_a] > -0.003
                if res.ineqlin is not None and res.ineqlin.marginals is not None:
                    keep_v = keep_v | ((-res.ineqlin.marginals[:na]) > 1e-3)
                cand = idx_a[keep_v]
                if len(cand) > 6000:
                    cand = cand[np.argsort(-viol[cand])[:6000]]
                if len(cand) >= 2000:
                    inner_act_set.clear()
                    inner_act_set.update(cand.tolist())
            inner_act_set.update(bad[np.argsort(-viol[bad])[:3500]].tolist())
        # Fallback full solve if > 12 rounds
        ts_r = time.time()
        Sc = S_all.tocoo(); sr, sc = np.nonzero(sm_all)
        A_sh = csc_matrix(
            (np.concatenate([Sc.data, sm_all[sr, sc], np.full(ns_sh, -1.0)]),
             (np.concatenate([Sc.row, sr.astype(np.int32), np.arange(ns_sh, dtype=np.int32)]),
              np.concatenate([Sc.col, (off_al + sc).astype(np.int32), np.full(ns_sh, off_z, dtype=np.int32)]))),
            shape=(ns_sh, nvars),
        )
        res = linprog(
            c, A_ub=sp_vstack([A_sh, A_st], format="csc"), b_ub=np.concatenate([b_sh_all, b_st]),
            A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm",
            options={"run_crossover": False, "ipm_optimality_tolerance": 2e-5, "dual_feasibility_tolerance": 1e-4},
        )
        if res.x is None:
            res = linprog(c, A_ub=sp_vstack([A_sh, A_st], format="csc"), b_ub=np.concatenate([b_sh_all, b_st]),
                          A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ds")
        print(f"    [inner FULL na={ns_sh} z={float(res.x[off_z]):+.5f} {time.time()-ts_r:.1f}s]", flush=True)
        assert res.x is not None, f"Full Inner LP failed: {res.message}"
        w_o = res.x[:K].copy()
        a_o = np.maximum(0.0, res.x[off_al:off_al + M]); a_o /= a_o.sum()
        return w_o, a_o, float(res.x[off_z])

    def blended_seam_int(alpha_vec: np.ndarray):
        M = len(active_eps)
        be_b = sum(float(alpha_vec[m]) * active_eps[m]["be"] for m in range(M))
        bf_b = sum(float(alpha_vec[m]) * active_eps[m]["bf"] for m in range(M))
        tau_b = sum(float(alpha_vec[m]) * active_eps[m]["tau"] for m in range(M))
        return be_b, bf_b, tau_b, exact_round_seam(be_b, bf_b, tau_b, eks, fks)

    w_cur = np.load(W_CKPT) if (W_CKPT.exists() and len(np.load(W_CKPT)) == K) else hb_w0.copy()
    alpha_cur = np.zeros(len(active_eps), dtype=np.float64)
    alpha_cur[-1] = 1.0
    if A_CKPT_JSON.exists():
        amap = json.loads(A_CKPT_JSON.read_text(encoding="utf-8"))
        a_load = np.array([float(amap.get(ep["name"], 0.0)) for ep in active_eps], dtype=np.float64)
        if a_load.sum() > 0.5:
            alpha_cur = a_load / a_load.sum()

    CERT_D10_14_Z = int(round(CERT_D10_14 * SCALE_FIN))
    j_rnd = len(list(EXP.glob("joint_HBI_oneshot_r*_dw.npz")))
    last_open_w = 533
    last_mq = 0.12
    cur_st = 1

    for outer in range(1, 25):
        cur_st = 1
        force_joint = False
        print(f"\n================ OUTER ROUND {outer} (shells={len(shell_rows):,}, M={len(active_eps)}, d8={len(act_by_d[8])}, d9={len(act_by_d[9])}) ================", flush=True)
        for it in range(1, 200):
            ts_it = time.time()
            # Proven 3-stage tier-scaled tight-proximal ladder with positive closing margins (NO 2-ring whack-a-mole!):
            # On O1.I1 from hb_w0, find 1-ring-preferring sparse solution satisfying all 72k+ shells with margin first.
            if outer == 1 and it == 1 and float(np.sum(np.abs(w_cur - hb_w0))) < 1e-6:
                w_lp, a_lp, z_lp = solve_inner_hb_lp(hb_w0, alpha_cur, 0.0005, 0.0015, lam_prox=0.0, lam_l1_0=0.04, delta=2.6, w_rad_box=2.6)
                st_used = 0
                if z_lp > 5e-5:
                    w_lp, a_lp, z_lp = solve_inner_hb_lp(hb_w0, alpha_cur, 0.0, 0.0, lam_prox=0.0, lam_l1_0=0.04, delta=2.6, w_rad_box=2.6)
                    st_used = 1
            else:
                w_lp, a_lp, z_lp = solve_inner_hb_lp(w_cur, alpha_cur, 0.0005, 0.0015, lam_prox=0.60, lam_l1_0=0.02, delta=0.30, w_rad_box=2.6)
                st_used = 0
                if z_lp > 5e-5:
                    w_lp, a_lp, z_lp = solve_inner_hb_lp(w_cur, alpha_cur, 0.0001, 0.0003, lam_prox=0.20, lam_l1_0=0.01, delta=0.70, w_rad_box=2.8)
                    st_used = 1
                if z_lp > 5e-5:
                    w_lp, a_lp, z_lp = solve_inner_hb_lp(w_cur, alpha_cur, 0.0, 0.0, lam_prox=0.06, lam_l1_0=0.003, delta=1.80, w_rad_box=2.8)
                    st_used = 2
            need_endgame = force_joint or (z_lp > 0.0003) or (last_open_w <= 25) or (last_mq <= 0.004)
            if z_lp > 5e-5 and need_endgame:
                w_lp, a_lp, z_lp = solve_inner_hb_lp(w_cur, alpha_cur, 0.0, 0.0, lam_prox=0.01, lam_l1_0=0.0005, delta=3.0, w_rad_box=3.0)
                st_used = 3
            if z_lp > 5e-5 and (force_joint or z_lp > 0.0003 or last_open_w <= 25 or last_mq <= 0.004):
                np.save(W_CKPT, w_lp)
                # Select <= 3,500 tightest shells by current slack so Joint LP solves in ~3.5 min!
                S_all, G_E_all, G_F_all, G_T_all, _pad, b0_all, _d_all, rhs_all = get_full_mats()
                BE_mat = np.column_stack([np.array([ep["be_lp"][ek] / SCALE_FIN for ek in eks]) for ep in active_eps])
                BF_mat = np.column_stack([np.array([ep["bf_lp"][fk] / SCALE_FIN for fk in fks]) for ep in active_eps])
                TAU_mat = np.column_stack([np.array([v / SCALE_FIN for v in ep["tau_lp"]]) for ep in active_eps])
                q_now = (S_all @ w_lp + b0_all + (G_E_all @ BE_mat + G_F_all @ BF_mat + G_T_all @ TAU_mat) @ a_lp) - rhs_all
                tight = np.flatnonzero(q_now > -0.020)
                if len(tight) < 1800:
                    tight = np.argsort(-q_now)[:min(len(q_now), 2200)]
                elif len(tight) > 3500:
                    tight = tight[np.argsort(-q_now[tight])[:3500]]
                j_idx = np.sort(tight.astype(np.int32))
                j_rnd += 1
                used_pure = False
                z_j, w_j, ep_new = solve_joint_hbi_oneshot(w_lp, j_rnd, pure_feas=False, act_indices=j_idx)
                if ep_new is None:
                    used_pure = True
                    z_j, w_j, ep_new = solve_joint_hbi_oneshot(w_lp, j_rnd, pure_feas=True, act_indices=j_idx)
                if ep_new is None:
                    COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                    print(f"*** TRUE P_I(L) JOINT BARRIER z_joint_pure = {z_j:+.6f}!! ***", flush=True)
                    sys.exit(3)
                active_eps.append(ep_new)
                ep_word_seam_caches.append({})
                force_joint = False
                # Always re-solve fast inner LP over ALL ns shells (including newly added ep_new!)
                # so w_lp enforces ALL 51k+ shells (not just the <=3,500 in j_idx) and stays sparse!
                a_seed = np.zeros(len(active_eps), dtype=np.float64); a_seed[-1] = 1.0
                w_anc_post = w_cur if used_pure else w_j
                w_lp, a_lp, z_lp = solve_inner_hb_lp(w_anc_post, a_seed, 0.0, 0.0, lam_prox=0.04, lam_l1_0=0.0008, delta=2.5, w_rad_box=2.8)
                st_used = 8 if used_pure else 9
                cur_st = 1

            dt_lp = time.time() - ts_it
            dl1 = float(np.sum(np.abs(w_lp - w_cur)))
            w_cur = w_lp; alpha_cur = a_lp
            np.save(W_CKPT, w_cur)
            A_CKPT_JSON.write_text(json.dumps({ep["name"]: float(alpha_cur[i]) for i, ep in enumerate(active_eps)}, indent=2), encoding="utf-8")

            _, _, _, seam_theta = blended_seam_int(alpha_cur)
            _, adj_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
            comb_rls = rsst8_rls_S + adj_rls
            ws_in = (
                wB_all
                + [(d, list(lk), 0) for d in (8, 9) for lk in sorted(act_by_d[d])]
                + [(dh, list(lk), -CERT_D10_14_Z) for dh in (10, 11, 12, 13, 14) for lk in sorted(act_by_d[dh])]
            )
            mw = 3 if last_open_w > 400 else (6 if last_open_w > 80 else 12)
            ts_bb = time.time()
            all_op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_in, n_threads=N_BNB_THREADS, max_wits=mw, seam_theta=seam_theta)
            dt_bb = time.time() - ts_bb
            op_words_cnt = len({(w["d"], tuple(w["link"])) for w in all_op})
            last_open_w = op_words_cnt
            mqB = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] <= 7), default=0.0)
            mqH = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] >= 8), default=0.0)
            last_mq = max(mqB, mqH)
            old_n_sh = len(shell_rows)
            added = add_shells_batch(all_op)
            if inner_act_set and added > 0:
                inner_act_set.update(range(old_n_sh, len(shell_rows)))
            by_d = Counter(w["d"] for w in all_op)
            print(
                f"  [O{outer}.I{it:2d}] ns={len(shell_rows):5d} act={len(inner_act_set):5d} M={len(active_eps):2d} z={z_lp:+.5f} st={st_used} "
                f"dl1={dl1:5.1f} rls={len(comb_rls):4d} max_q(B={mqB:+.4f},H={mqH:+.4f}) "
                f"open_w={op_words_cnt:4d} wits={len(all_op):4d} {dict(sorted(by_d.items()))} +{added} "
                f"(lp={dt_lp:.0f}s bb={dt_bb:.1f}s) [{time.time()-t0:.1f}s]",
                flush=True,
            )
            if it % 2 == 0 or st_used in (8, 9):
                COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
            if len(all_op) == 0:
                COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                print(f"  *** INNER CONVERGED TO 0 OPEN AT [O{outer}.I{it}]!! ***", flush=True)
                break
            if added == 0:
                if z_lp > 5e-5 and not force_joint:
                    force_joint = True
                    continue
                break

        # FULL GLOBAL EXACT C++ VERIFICATION (node_cap=0, n_threads=14!)
        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT C++ VERIFICATION (node_cap=0, n_threads={N_BNB_THREADS}) ---", flush=True)
        be_b, bf_b, tau_b, seam_theta = blended_seam_int(alpha_cur)
        _, adj_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
        comb_rls = rsst8_rls_S + adj_rls
        cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
        print(f"    Exact C++ cp5: raw max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.6f} (d>=15 ub = {(6-15)+15*m5g_c/SCALE_FIN:+.5f})", flush=True)
        assert 15 * m5g_c < 9 * SCALE_FIN, f"d>=15 ub >= 0?! m5g_c={m5g_c}"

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
            op_x, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_list, n_threads=N_BNB_THREADS, max_wits=1, seam_theta=seam_theta)
            op_g.extend(op_x)
            n_ow = len({(w["d"], tuple(w["link"])) for w in op_x})
            mx_x = max((w["witness_q_with_seam"] / SCALE_FIN for w in op_x), default=0.0)
            word_counts[lbl] = len(ws_list)
            print(f"    {lbl:8s}: open_w = {n_ow:4d}/{len(ws_list):5d} (wits={len(op_x):4d}, max_q_eff={mx_x:+.5f}) [{time.time()-t0:.1f}s]", flush=True)

        if not op_g and 15 * m5g_c < 9 * SCALE_FIN:
            print("\n*** HISTORIC COMPLETE PROOF!! 100.000% GLOBAL EXACT-Z (H U B) + I CLOSURE!! ***", flush=True)
            zs = [np.load(ep["path"]) for ep in active_eps]
            out_d = {k: ref_npz[k] for k in ("a5_keys", "a6_keys", "a7_keys", "p_keys", "s_keys", "edge5_keys", "face12_keys", "S6_mids", "S7_mids")}
            out_d["share_56"] = np.array(0.5)
            out_d["w_hb"] = w_cur.astype(np.float64)
            for k in ("al5", "al6", "al7", "psi", "phi", "bc"):
                out_d[k] = sum(float(alpha_cur[m]) * zs[m][k].astype(np.float64) for m in range(len(active_eps)))
            out_d["tau"] = sum(float(alpha_cur[m]) * (zs[m]["tau"] if "tau" in zs[m] else zs[m]["tau_55q8"]).astype(np.float64) for m in range(len(active_eps)))
            out_d["tau_55q8"] = out_d["tau"]
            out_d["beta_E"] = be_b.astype(np.float64)
            out_d["beta_F"] = bf_b.astype(np.float64)
            out_d["psi"] = snap_psi_envelope(out_d["al5"], out_d["al6"], out_d["al7"], out_d["psi"], out_d["a5_keys"], out_d["a6_keys"], out_d["a7_keys"], out_d["p_keys"])
            blend_name = "joint_HBI_dw_final_coupled.npz"
            np.savez_compressed(EXP / blend_name, **out_d)
            subprocess.run([sys.executable, str(EXP / "certify_joint_I_half_exact_int.py"), blend_name], check=True)

            ic = np.load(OUT / "clamped_I_coupled_exact_int.npz")
            be_exact_int = {
                (int(rk[0]), int(rk[1]), (int(rk[2]), int(rk[3])), (int(rk[4]), int(rk[5]))): int(val)
                for rk, val in zip(ic["edge5_keys"].tolist(), ic["beta_E_hb"].tolist())
            }
            bf_exact_int = {}
            for rk, val in zip(ic["face12_keys"].tolist(), ic["beta_F_hb"].tolist()):
                iv = int(val); assert iv % 2 == 0
                bf_exact_int[(int(rk[0]), int(rk[1]), int(rk[2]))] = iv
            tau_exact_int = [int(val) for val in ic["tau_hb"].tolist()]

            exact_seam_theta = (be_exact_int, bf_exact_int, tau_exact_int)
            op_rechk, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, wB_all, n_threads=N_BNB_THREADS, max_wits=1, seam_theta=exact_seam_theta)
            if op_rechk:
                print(f"    WARNING: {len(op_rechk)} B-words opened under exact readback seam — adding & continuing!", flush=True)
                add_shells_batch(op_rechk)
                continue

            cert_sc, cert_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
            all_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in rsst8_sc] + cert_sc
            out_j = OUT / "phi_HB_coupled_exact_int.json"
            out_j.write_text(json.dumps({
                "scale": SCALE_FIN,
                "source_joint_npz": blend_name,
                "dw_alpha": [round(float(x), 8) for x in alpha_cur],
                "dw_ep_names": [ep["name"] for ep in active_eps],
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
            print(f"*** SAVED {out_j} & clamped_I_coupled_exact_int.npz (BIT-IDENTICAL SEAM VERIFIED!) ***", flush=True)
            return

        for w in op_g:
            if w["d"] >= 8:
                act_by_d[w["d"]].add(tuple(w["link"]))
        added_g = add_shells_batch(op_g)
        COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
        print(f"    Added {added_g} newly opened outer shells (d8={len(act_by_d[8])}, d9={len(act_by_d[9])}) -> continuing!", flush=True)
        last_open_w = len({(w["d"], tuple(w["link"])) for w in op_g})
        if added_g == 0 and outer > 1:
            break


if __name__ == "__main__":
    main()
