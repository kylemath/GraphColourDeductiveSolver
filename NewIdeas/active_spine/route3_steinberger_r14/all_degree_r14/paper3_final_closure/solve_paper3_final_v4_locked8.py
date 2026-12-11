#!/usr/bin/env python3
"""
Paper 3 Final Closure v4 (`solve_paper3_final_v4_locked8.py`):
  Unifies EVERY discovery from `diag_01`..`diag_22`:
    1. Clean minimal basis `K = 8,927`:
         - `8,599` base rules (`tier <= 2` [1-ring + boolean I-vs-H bit] + `468` `(B,B)` `bb_hat5_only`;
           ZERO `6 vs 7` splits, ZERO legacy RSST tier-3, ZERO H-touching tier-3!)
         - `328` 1-ring 5-gram `H23` rules coupled EXACTLY via 1,300-row `build_exact_5g_h23_coupling`!
    2. Locked `nu = 8` (`w[k] = loc_w0[k]` for `nu = 8, !hits_9`; `[0, max(0, w0)]` for `nu = 8, hits_9`)
       -> ZERO `env8` negative bypass!
    3. Tight Goldilocks envelopes + soft structural regularizers:
         - `M_8 <= m8_b` (`70.1%` of all `25,395` `d = 8` words statically closed via `pat_min_slack(m8_b)`!)
         - Exact 5-gram `m9_5g <= fg_tight9 <= CAP_5G = 0.59992` -> `d >= 15` unconditionally closed!
         - Soft per-5-gram excess `lam_e5` above `M0[9]` (slashed `cp5` by 2-4.5x in `diag_20`!)
         - Soft constant-2-ring (`d2 in (9, 8, 7, 6)`) excess `lam_c2r` on `td = 9` (prevents Class-U bloat!)
    4. All 3 pure-1-ring, zero-`I`-leak face-crowns: `8BB + 9BB + BBB` (`1,904` vars, `34,989` alive + `pat_min_slack`).
    5. Warm-started from `diag20_C_tight9_5g_seed.npz` (`z = +0.000000`, `|f| = 0.000` on all 61,480 v4 shells!),
       with fast active-set trimming, `c[off_z] = 20000` (no L1-vs-z tradeoff), `run_crossover=True` IPM fallback
       (NEVER `highs-ds`), chunked 14-thread C++ B&B (`node_cap = 0`), and strict Alpoge dual-barrier exit!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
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
    build_exact_5g_h23_coupling,
    cpp_cp5,
    cpp_eval_words_per_shift,
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import (
    load_crown12_9BB,
    load_crown12_BBB,
    corner_9bb_ids_for_word,
    corner_bbb_ids_for_word,
)
from diag_21_all9_2ring_envelope import build_exact_const2r_3g_rows

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
V4_SEED_PKL = EXP / "step2v_v4_state.pkl"
SEED_NPZ = P3 / "diag20_C_tight9_5g_seed.npz"
STATE_PKL = P3 / "paper3_v4_locked8_state.pkl"
SCALE_FIN = 720_720
CAP_5G = 0.59994
N_BNB_THREADS = 14


def cpp_eval_chunked(comb_rls, ws_list, max_wits=1, seam_theta=None, chunk=5000):
    if not ws_list:
        return []
    out = []
    for s in range(0, len(ws_list), chunk):
        op, _ = cpp_eval_words_per_shift(
            BANK_TXT, comb_rls, SCALE_FIN, ws_list[s:s + chunk],
            n_threads=N_BNB_THREADS, max_wits=max_wits, seam_theta=seam_theta,
        )
        out.extend(op)
    return out


def main() -> None:
    t0 = time.time()

    # 1. Load all 3 pure-1-ring face-crown tables
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb
    inv_c8 = [None] * n_c8
    for k, i in c6_id.items(): inv_c8[i] = k
    inv_c9 = [None] * n_c9
    for k, i in k9_id.items(): inv_c9[i] = k
    inv_cb = [None] * n_cb
    for k, i in kb_id.items(): inv_cb[i] = k

    # 2. Load 32 vetted DW I-extreme points
    _, eks, fks, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    # 3. Build clean basis K = 8,927 = 8,599 (tier<=2 + 468 bb_hat5_only) + 328 1-ring 5-gram H23!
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
    g2l = {k: i for i, k in enumerate(active_ks)}
    loc_basis = [hb_basis[k] for k in active_ks]
    loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]
    loc_is_nu8 = is_nu8_f[active_ks]
    loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]
    loc_hf = has_hf_f[active_ks]
    loc_broad = (loc_h8 | loc_h9) & loc_hf & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) for k in active_ks], dtype=np.float64)

    tier_l1_mult = np.array([1.0, 2.0, 10.0, 35.0])[loc_tier].astype(np.float64)
    tier_l1_mult[K_nb:] = 5.0

    unit_by_nu_tgt: dict[tuple[int, int], list[tuple[int, list]]] = defaultdict(list)
    for k_loc, rls in enumerate(loc_units):
        nu = rls[0][0]
        lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, lo), min(9, hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_loc, rls))

    # 4. Exact 3-gram envelopes env8, env9 on [:K_nb] + Exact 5-gram H23 coupling on [K_nb:] + c2r(9, d2)
    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_basis[:K_nb], loc_units[:K_nb], rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    ek8, tg8, tid8_m, env8_rows = envs[8]
    ek9, tg9, tid9_m, env9_rows = envs[9]
    n_u8, n_m8 = len(ek8), len(tg8)
    n_u9, n_m9 = len(ek9), len(tg9)
    fg_list, fg_id, fg_rows = build_exact_5g_h23_coupling(loc_units, K_nb, tid9_m)
    n_fg = len(fg_list)

    M0_vec = {}
    M0_c2r_9 = {}
    for td, tg_loc in ((8, tg8), (9, tg9)):
        ek_f, tg_f, tid_f, rows_f = build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain)
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        m0 = np.minimum(m0, CAP_5G if td == 9 else 10.0)
        M0_vec[td] = np.array([float(m0[tid_f[tg]]) for tg in tg_loc], dtype=np.float64)
        if td == 9:
            for d2 in (9, 8, 7, 6):
                r_f = build_exact_const2r_3g_rows(9, d2, unit_rules_full[:K_base], rsst8_plain, tid_f)
                vf = np.zeros(len(tg_f))
                for tid, r8_c, rd in r_f:
                    vf[tid] = r8_c + sum(val * float(hb_w0[k]) for k, val in rd.items())
                M0_c2r_9[d2] = (
                    build_exact_const2r_3g_rows(9, d2, loc_units[:K_nb], rsst8_plain, tid9_m),
                    np.array([float(vf[tid_f[tg]]) for tg in tg_loc], dtype=np.float64),
                )

    m8_b = M0_vec[8].copy()
    for i, tg in enumerate(tg8):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)):
            m8_b[i] = max(m8_b[i], 0.24)
        elif tg[1] <= 7 and min(tg[0], tg[2]) >= 8:
            # Two H-neighbors flanking a B-spoke (e.g. (8,5,8), which held 73.4% of dual mass in diag_23!):
            # both flanking H-spokes send 0.00 to d=8, so raising to 0.50 preserves ~68% static d=8 closure!
            m8_b[i] = max(m8_b[i], 0.50)
    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.330, (6, 5, 7): CAP_5G, (7, 7, 7): 0.330,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    fg_M09 = np.array([min(CAP_5G, float(M0_vec[9][tid])) for tid, _ in fg_rows], dtype=np.float64)
    fg_tight9 = np.array([
        min(CAP_5G, max(float(M0_vec[9][tid]), _tight9.get(tg9[tid], float(M0_vec[9][tid]) + 0.02)))
        for tid, _ in fg_rows
    ], dtype=np.float64)

    # 5. Prebuild d=8 static screen + pat_min_slack(m8_b) + FC_all for all 3 crowns!
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    out8_fixed_loc = [kl for kl in range(K_nb) if loc_is_nu8[kl] and not loc_h9[kl] and not loc_hf[kl] and abs(loc_w0[kl]) > 1e-9]
    pat_min_slack: dict[tuple[tuple[int, int], ...], float] = {}
    w8_nonstatic_idx: list[int] = []
    for wi, lk in enumerate(w8_all):
        inc = sum(float(m8_b[tid8_m[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        out_v = sum(float(loc_w0[k]) for k in out8_fixed_loc for i in range(8) for rl in loc_units[k] if fit(True, i, rl) is not None)
        q_stat = -2.0 + inc - out_v
        if q_stat < -0.002:
            sl = -q_stat - 0.002
        else:
            sl = 0.0
            w8_nonstatic_idx.append(wi)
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
    for sig, sl in pat_min_slack.items():
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(sl)
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)
    n_fc_tot = len(rb_fc)
    # Also prebuild lean FC_9B (ONLY 9BB + BBB: 7,092 alive rows, ZERO pat_min_slack, 804 vars!)
    FC_9B = FC_all[n_alive_8bb:n_alive_fc, n_c8:].tocsr()
    b_fc_9B = b_fc_all[n_alive_8bb:n_alive_fc]

    def combined_crown_cnt(d: int, lk: list[int]) -> Counter:
        cnt = Counter()
        for cid, m in corner_c6_ids_for_word(d, lk, c6_id).items(): cnt[cid] += m
        if d <= 7:
            for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): cnt[n_c8 + cid] += m
            for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): cnt[n_c8 + n_c9 + cid] += m
        return cnt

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

    def q_crown(cnt: Counter, f_all_int: list[int]) -> int:
        return sum(mult * f_all_int[cid] for cid, mult in cnt.items())

    def blended_seam_int(alpha_vec: np.ndarray):
        be_f = sum(float(alpha_vec[m]) * ep_data[m]["be"] for m in range(M))
        bf_f = sum(float(alpha_vec[m]) * ep_data[m]["bf"] for m in range(M))
        tau_f = sum(float(alpha_vec[m]) * ep_data[m]["tau"] for m in range(M))
        be_i = {eks[i]: int(math.ceil(float(be_f[i]) * SCALE_FIN)) + 1 for i in range(len(eks))}
        bf_i = {fks[i]: max(0, 2 * (int(math.ceil(float(bf_f[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))}
        tau_i = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau_f.tolist()]
        return be_f, bf_f, tau_f, (be_i, bf_i, tau_i)

    # 6. Shell store + incremental CSR cache
    shell_rows: list[tuple[dict[int, float], float]] = []
    shell_fcnts: list[Counter] = []
    shell_seams: list[list[float]] = []
    shell_meta: list[tuple[int, float]] = []
    raw_shell_store: list[dict] = []
    shell_keys: set[tuple] = set()
    act_by_d: dict[int, set[tuple[int, ...]]] = {d: set() for d in range(8, 15)}
    word_cache: dict[tuple[int, tuple[int, ...]], tuple] = {}
    active_sh_set: set[int] = set()
    active_fc_set: set[int] = set()

    S_chunks: list[csr_matrix] = []
    F_chunks: list[csr_matrix] = []
    b0_chunks: list[np.ndarray] = []
    sm_chunks: list[np.ndarray] = []
    d_chunks: list[np.ndarray] = []
    mat_built = 0

    def get_full_mats():
        nonlocal mat_built
        n = len(shell_rows)
        if n > mat_built:
            ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
            for idx in range(mat_built, n):
                for k, v in shell_rows[idx][0].items(): ix.append(k); dt.append(v)
                ip.append(len(ix))
                for cid, mult in shell_fcnts[idx].items(): fix.append(cid); fdt.append(float(mult))
                fip.append(len(fix))
            S_chunks.append(csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(n - mat_built, K)))
            F_chunks.append(csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(n - mat_built, n_f_tot)))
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

    def get_word_info(d: int, lk_t: tuple[int, ...]):
        info = word_cache.get((d, lk_t))
        if info is not None: return info
        lk = list(lk_t); fit = gfp._make_sym_fitter(d, lk)
        r8_all = []
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None: r8_all.append((-f[0] / 10.0, f[1]))
        for i in range(d):
            if lk[i] <= 7:
                for rl in rsst8_plain.get(lk[i], ()):
                    f = fit(False, i, rl)
                    if f is not None: r8_all.append((+f[0] / 10.0, f[1]))
        b_all = []
        if d <= 8:
            for i in range(d):
                for col, rls in unit_by_nu_tgt.get((d, min(9, lk[i])), ()):
                    for rl in rls:
                        rs = fit(True, i, rl)
                        if rs is not None: b_all.append((col, -1.0, rs[1]))
        for i in range(d):
            if lk[i] <= 8:
                for col, rls in unit_by_nu_tgt.get((lk[i], min(9, d)), ()):
                    for rl in rls:
                        rs = fit(False, i, rl)
                        if rs is not None: b_all.append((col, +1.0, rs[1]))
        ep_terms = [
            exact_seam_terms_for_word(d, lk, ep_data[m]["be_lp"], ep_data[m]["bf_lp"], ep_data[m]["tau_lp"])
            if (d <= 7 and max(lk) >= 8) else () for m in range(M)
        ]
        info = (r8_all, b_all, ep_terms, combined_crown_cnt(d, lk))
        word_cache[(d, lk_t)] = info
        return info

    def add_shells_batch(wlist: list[dict], activate_top: int = 2500) -> int:
        new_B = []; new_H = []
        for s in wlist:
            d = int(s["d"]); lk_t = tuple(int(x) for x in s["link"])
            sh_i = {int(k): int(v) for k, v in s["witness_shell"].items()}
            key = (d, lk_t, tuple(sorted(sh_i.items())))
            if key in shell_keys: continue
            shell_keys.add(key)
            if d in act_by_d: act_by_d[d].add(lk_t)
            r8_all, b_all, ep_terms, fcnt = get_word_info(d, lk_t)
            tot = float(6 - d) + sum(val for val, cnds in r8_all if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds))
            rd: dict[int, float] = {}
            for col, sgn, cnds in b_all:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                    v = rd.get(col, 0.0) + sgn
                    if v == 0.0: rd.pop(col, None)
                    else: rd[col] = v
            sm_vec = [sum(ws for ws, cs in ep_terms[m] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
                      for m in range(M)]
            idx_new = len(shell_rows)
            shell_rows.append((rd, tot)); shell_fcnts.append(fcnt); shell_seams.append(sm_vec)
            shell_meta.append((d, 0.0)); raw_shell_store.append({"d": d, "link": list(lk_t), "witness_shell": sh_i})
            rec = (s.get("witness_q_with_seam", 0), idx_new)
            (new_B if d <= 7 else new_H).append(rec)
        n_tot = len(new_B) + len(new_H)
        if n_tot and active_sh_set:
            new_B.sort(reverse=True); new_H.sort(reverse=True)
            kB = min(len(new_B), max(activate_top // 2, activate_top - len(new_H)))
            kH = min(len(new_H), activate_top - kB)
            for _, ii in new_B[:kB]: active_sh_set.add(ii)
            for _, ii in new_H[:kH]: active_sh_set.add(ii)
        return n_tot

    if STATE_PKL.exists():
        with open(STATE_PKL, "rb") as f: st = pickle.load(f)
        shell_rows = st["shell_rows"]; shell_fcnts = st["shell_fcnts"]; shell_seams = st["shell_seams"]
        shell_meta = st["shell_meta"]; raw_shell_store = st["raw_shell_store"]; act_by_d = st["act_by_d"]
        w_prev = st["w_prev"]; f_prev = st["f_prev"]; alpha_prev = st["alpha_prev"]
        active_fc_set = set(st["active_fc_set"])
        if "active_sh_set" in st:
            active_sh_set = set(st["active_sh_set"])
        for raw in raw_shell_store:
            shell_keys.add((int(raw["d"]), tuple(int(x) for x in raw["link"]), tuple(sorted((int(k), int(v)) for k, v in raw["witness_shell"].items()))))
        print(f"Resumed {STATE_PKL.name}: {len(shell_rows):,} shells, act_by_d={ {d: len(s) for d, s in act_by_d.items()} } [{time.time()-t0:.1f}s]", flush=True)
    else:
        with open(V4_SEED_PKL, "rb") as f: v4 = pickle.load(f)
        c_cache = {}
        for idx, (rd_g, b0) in enumerate(v4["shell_rows"]):
            raw = v4["raw_shell_store"][idx]
            d = int(raw["d"]); lk_t = tuple(int(x) for x in raw["link"])
            sh_i = {int(k): int(v) for k, v in raw["witness_shell"].items()}
            key = (d, lk_t, tuple(sorted(sh_i.items())))
            if key in shell_keys: continue
            shell_keys.add(key)
            if d in act_by_d: act_by_d[d].add(lk_t)
            rd_loc = {g2l[kg]: vg for kg, vg in rd_g.items() if kg in g2l}
            if (d, lk_t) not in c_cache: c_cache[(d, lk_t)] = combined_crown_cnt(d, list(lk_t))
            shell_rows.append((rd_loc, float(b0))); shell_fcnts.append(c_cache[(d, lk_t)])
            shell_seams.append(list(v4["shell_seams"][idx])); shell_meta.append((d, 0.0))
            raw_shell_store.append({"d": d, "link": list(lk_t), "witness_shell": sh_i})
        if SEED_NPZ.exists():
            sd = np.load(SEED_NPZ)
            w_prev = sd["w"].astype(np.float64); f_prev = sd["f"].astype(np.float64); alpha_prev = sd["alpha"].astype(np.float64)
            print(f"Warm-started from {SEED_NPZ.name} (z={float(sd['z']):+.6f}) + {len(shell_rows):,} v4 shells [{time.time()-t0:.1f}s]", flush=True)
        else:
            w_prev = loc_w0.copy(); f_prev = np.zeros(n_f_tot, dtype=np.float64); alpha_prev = np.full(M, 1.0 / M, dtype=np.float64)
        active_fc_set = set(range(0, n_alive_fc, 14))
        active_fc_set.update((np.argsort(b_fc_all[n_alive_fc:])[:600] + n_alive_fc).tolist())

    def save_state():
        tmp = P3 / "paper3_v4_locked8_state.pkl.tmp"
        with open(tmp, "wb") as f:
            pickle.dump({
                "shell_rows": shell_rows, "shell_fcnts": shell_fcnts, "shell_seams": shell_seams,
                "shell_meta": shell_meta, "raw_shell_store": raw_shell_store, "act_by_d": act_by_d,
                "w_prev": w_prev, "f_prev": f_prev, "alpha_prev": alpha_prev,
                "active_fc_set": sorted(active_fc_set),
                "active_sh_set": sorted(active_sh_set),
            }, f, protocol=pickle.HIGHEST_PROTOCOL)
        tmp.replace(STATE_PKL)

    # 7. Master LP solver (locked nu=8 + exact 5g H23 + true CAP_5G hard cap + 2-tier soft e5/e5t + tiered crowns)
    def solve_master_v4(
        w_anc, f_anc,
        margin_d58=0.00010, margin_d9=0.00020,
        lam_l1_0=0.012, lam_prox=0.020,
        lam_f_l1=0.006, lam_f_prox=0.012,
        lam_e5=0.8, lam_e5t=6.0, lam_c2r=2.0,
        delta=0.65, f_delta=0.25, w_box=2.20, f_box=0.50,
        crown_mode: str = "none",
        bail_z: float = 0.00008,
        fast_mode: bool = True,
    ):
        S_all, F_all, b0_all, sm_all, d_all = get_full_mats()
        ns = len(shell_rows)
        is_pure = (lam_l1_0 == 0.0 and lam_prox == 0.0 and lam_f_l1 == 0.0 and lam_f_prox == 0.0
                   and lam_e5 == 0.0 and lam_e5t == 0.0 and lam_c2r == 0.0)
        use_crowns = (crown_mode != "none")
        if crown_mode == "9B":
            nf = n_c9 + n_cb
            F_use = F_all[:, n_c8:].tocsr()
            FC_use = FC_9B; b_fc_use = b_fc_9B
            f_anc_sub = np.clip(f_anc[n_c8:], -f_box, f_box)
        elif crown_mode == "all":
            nf = n_f_tot
            F_use = F_all
            FC_use = FC_all; b_fc_use = b_fc_all
            f_anc_sub = np.clip(f_anc, -f_box, f_box)
        else:
            nf = 0
            F_use = None; FC_use = None; b_fc_use = None
            f_anc_sub = np.zeros(0, dtype=np.float64)

        w_lo = np.zeros(K); w_hi = np.zeros(K)
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_is_nu8[k] and not loc_h9[k]:
                w_lo[k] = w0; w_hi[k] = w0
            elif loc_is_nu8[k] and loc_h9[k]:
                w_lo[k] = 0.0; w_hi[k] = max(0.0, w0)
            else:
                w_lo[k] = w0 - w_box
                w_hi[k] = min(w0, w0 + w_box) if loc_broad[k] else (w0 + w_box)
        w_anc_clip = np.clip(w_anc, w_lo, w_hi)

        n_c2r = 4 * n_m9
        off_wp = 0; off_wm = K; off_al = 2 * K; off_z = 2 * K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + n_u8
        off_u9 = off_m8 + n_m8; off_m9 = off_u9 + n_u9
        off_f = off_m9 + n_m9
        cur = off_f + nf
        if not is_pure:
            off_e5 = cur; cur += n_fg
            off_e5t = cur; cur += n_fg
            off_ec = cur; cur += n_c2r
            off_tw0 = cur; cur += K
            off_tf = cur; cur += nf
            off_tf0 = cur; cur += nf
        nvars = cur

        c = np.zeros(nvars)
        c[off_z] = 1.0 if is_pure else 3000.0
        if not is_pure:
            c[off_wp:off_wp + K] = lam_prox * tier_l1_mult
            c[off_wm:off_wm + K] = lam_prox * tier_l1_mult
            c[off_tw0:off_tw0 + K] = lam_l1_0 * tier_l1_mult
            if use_crowns:
                c[off_tf:off_tf + nf] = lam_f_prox
                c[off_tf0:off_tf0 + nf] = lam_f_l1
            c[off_e5:off_e5 + n_fg] = lam_e5
            c[off_e5t:off_e5t + n_fg] = lam_e5t
            c[off_ec:off_ec + n_c2r] = lam_c2r

        bnds = (
            [(0.0, min(delta, float(w_hi[k] - w_anc_clip[k]))) for k in range(K)]
            + [(0.0, min(delta, float(w_anc_clip[k] - w_lo[k]))) for k in range(K)]
            + [(0.0, 1.0)] * M + [(0.0, None)]
            + [(0.0, None)] * n_u8 + [(-2.0, float(m8_b[i])) for i in range(n_m8)]
            + [(0.0, None)] * n_u9 + [(-2.0, 3.0)] * n_m9
        )
        if use_crowns:
            bnds += [(max(-f_box, float(f_anc_sub[i]) - f_delta), min(f_box, float(f_anc_sub[i]) + f_delta)) for i in range(nf)]
        if not is_pure:
            bnds += [(0.0, None)] * (2 * n_fg + n_c2r + K + 2 * nf)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for ek_t, off_ut, off_mt, rows_t in ((ek8, off_u8, off_m8, env8_rows), (ek9, off_u9, off_m9, env9_rows)):
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs, rs]); cj.extend([off_wp + k, off_wm + k, off_ut + i]); vl.extend([1.0, -1.0, -1.0])
                rb.append(-float(w_anc_clip[k])); rs += 1
            for tid, r8_c, rd in rows_t:
                cst = r8_c
                for (kind, iv), val in rd.items():
                    if kind == "w":
                        ri.extend([rs, rs]); cj.extend([off_wp + iv, off_wm + iv]); vl.extend([val, -val])
                        cst += val * float(w_anc_clip[iv])
                    else:
                        ri.append(rs); cj.append(off_ut + iv); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0])
                rb.append(-cst); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            cst = 0.0
            ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
            for k_h, mult in h23_terms:
                ri.extend([rs, rs]); cj.extend([off_wp + k_h, off_wm + k_h]); vl.extend([float(mult), -float(mult)])
                cst += float(mult) * float(w_anc_clip[k_h])
            ri.append(rs); cj.append(off_z); vl.append(-1.0)
            # True mathematical d >= 15 hard cap ONLY (no artificial fg_tight9 barrier!)
            rb.append(CAP_5G - cst); rs += 1
            if not is_pure:
                # Soft tier-1: excess above M0[9]
                ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
                for k_h, mult in h23_terms:
                    ri.extend([rs, rs]); cj.extend([off_wp + k_h, off_wm + k_h]); vl.extend([float(mult), -float(mult)])
                ri.append(rs); cj.append(off_e5 + fid); vl.append(-1.0)
                rb.append(float(fg_M09[fid]) - cst); rs += 1
                # Soft tier-2: steeper excess above fg_tight9 (keeps cp5 compact without infeasibility!)
                ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
                for k_h, mult in h23_terms:
                    ri.extend([rs, rs]); cj.extend([off_wp + k_h, off_wm + k_h]); vl.extend([float(mult), -float(mult)])
                ri.append(rs); cj.append(off_e5t + fid); vl.append(-1.0)
                rb.append(float(fg_tight9[fid]) - cst); rs += 1
        if not is_pure:
            for di, d2 in enumerate((9, 8, 7, 6)):
                r_l, vec_l = M0_c2r_9[d2]
                for tid, r8_c, rd in r_l:
                    cst = r8_c
                    for k, val in rd.items():
                        ri.extend([rs, rs]); cj.extend([off_wp + k, off_wm + k]); vl.extend([val, -val])
                        cst += val * float(w_anc_clip[k])
                    ri.append(rs); cj.append(off_ec + di * n_m9 + tid); vl.append(-1.0)
                    rb.append(float(vec_l[tid]) - cst); rs += 1
            idx_k = np.arange(K, dtype=np.int32)
            r0 = rs; d_w0 = w_anc_clip - loc_w0
            r_w = np.concatenate([np.repeat(r0 + idx_k, 3), np.repeat(r0 + K + idx_k, 3)])
            c_w = np.concatenate([
                np.column_stack([off_wp + idx_k, off_wm + idx_k, off_tw0 + idx_k]).ravel(),
                np.column_stack([off_wp + idx_k, off_wm + idx_k, off_tw0 + idx_k]).ravel(),
            ])
            v_w = np.concatenate([np.tile([1.0, -1.0, -1.0], K), np.tile([-1.0, 1.0, -1.0], K)])
            b_w = np.concatenate([-d_w0, d_w0])
            r1 = r0 + 2 * K
            if use_crowns:
                idx_f = np.arange(nf, dtype=np.int32)
                r_f = np.concatenate([
                    np.repeat(r1 + idx_f, 2), np.repeat(r1 + nf + idx_f, 2),
                    np.repeat(r1 + 2 * nf + idx_f, 2), np.repeat(r1 + 3 * nf + idx_f, 2),
                ])
                c_f = np.concatenate([
                    np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel(),
                    np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel(),
                    np.column_stack([off_f + idx_f, off_tf0 + idx_f]).ravel(),
                    np.column_stack([off_f + idx_f, off_tf0 + idx_f]).ravel(),
                ])
                v_f = np.concatenate([
                    np.tile([1.0, -1.0], nf), np.tile([-1.0, -1.0], nf),
                    np.tile([1.0, -1.0], nf), np.tile([-1.0, -1.0], nf),
                ])
                b_f = np.concatenate([f_anc_sub, -f_anc_sub, np.zeros(nf), np.zeros(nf)])
                rs = r1 + 4 * nf
                A_core = csc_matrix(
                    (np.concatenate([np.array(vl), v_w, v_f]),
                     (np.concatenate([np.array(ri, dtype=np.int32), r_w, r_f]),
                      np.concatenate([np.array(cj, dtype=np.int32), c_w, c_f]))),
                    shape=(rs, nvars),
                )
                b_core = np.concatenate([np.array(rb), b_w, b_f])
            else:
                rs = r1
                A_core = csc_matrix(
                    (np.concatenate([np.array(vl), v_w]),
                     (np.concatenate([np.array(ri, dtype=np.int32), r_w]),
                      np.concatenate([np.array(cj, dtype=np.int32), c_w]))),
                    shape=(rs, nvars),
                )
                b_core = np.concatenate([np.array(rb), b_w])
        else:
            A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
            b_core = np.array(rb)

        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0])
        margins = np.where(d_all >= 9, margin_d9, margin_d58)
        b_sh_all = -margins - b0_all - (S_all @ w_anc_clip)

        if not active_sh_set:
            v0 = (S_all @ w_anc_clip + (F_use @ f_anc_sub if use_crowns else 0.0) + b0_all + sm_all @ alpha_prev) + margins
            active_sh_set.update(np.argsort(-v0)[:min(ns, 5000)].tolist())
            for dd in (8, 9):
                di = np.flatnonzero(d_all == dd)
                if len(di) > 0: active_sh_set.update(di[np.argsort(-v0[di])[:min(len(di), 900)]].tolist())

        if crown_mode == "9B":
            loc_fc_set = set(range(0, FC_9B.shape[0], 4))
        elif crown_mode == "all":
            loc_fc_set = active_fc_set
        else:
            loc_fc_set = set()

        w_out = w_anc_clip; f_out = np.zeros(n_f_tot, dtype=np.float64); a_out = alpha_prev; z_out = 1.0
        idx_a = np.array([], dtype=np.int32); res = None
        viol_tol = 4e-4 if (fast_mode and not is_pure) else (4e-5 if (not is_pure and margin_d58 >= 1e-4) else 1.5e-5)
        ipm_tol = 1e-4 if (fast_mode and not is_pure) else 1e-5
        for as_rnd in range(14):
            ts_r = time.time()
            idx_a = np.array(sorted(active_sh_set), dtype=np.int32)
            na = len(idx_a)

            Sa = S_all[idx_a].tocoo(); sma = sm_all[idx_a]
            sr, sc = np.nonzero(sma)
            if use_crowns:
                idx_fc = np.array(sorted(loc_fc_set), dtype=np.int32)
                nfc = len(idx_fc)
                Fa = F_use[idx_a].tocoo()
                A_sh = csc_matrix(
                    (np.concatenate([Sa.data, -Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                     (np.concatenate([Sa.row, Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                      np.concatenate([off_wp + Sa.col, off_wm + Sa.col, off_f + Fa.col,
                                      (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                    shape=(na, nvars),
                )
                FCa = FC_use[idx_fc].tocoo()
                A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
                A_ub = sp_vstack([A_sh, A_fc, A_core], format="csc")
                b_ub = np.concatenate([b_sh_all[idx_a], b_fc_use[idx_fc], b_core])
            else:
                nfc = 0
                A_sh = csc_matrix(
                    (np.concatenate([Sa.data, -Sa.data, sma[sr, sc], np.full(na, -1.0)]),
                     (np.concatenate([Sa.row, Sa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                      np.concatenate([off_wp + Sa.col, off_wm + Sa.col,
                                      (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                    shape=(na, nvars),
                )
                A_ub = sp_vstack([A_sh, A_core], format="csc")
                b_ub = np.concatenate([b_sh_all[idx_a], b_core])

            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": ipm_tol})
            if not res.success and (res.x is None or is_pure):
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds,
                              method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": max(ipm_tol * 5.0, 5e-4)})
            if not res.success and res.x is None:
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds,
                              method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": max(ipm_tol * 5.0, 5e-4)})
            assert res.x is not None, f"LP failed with no primal x: {res.message}"
            x = res.x
            w_out = w_anc_clip + x[off_wp:off_wp + K] - x[off_wm:off_wm + K]
            if crown_mode == "9B":
                f_sub = x[off_f:off_f + nf]
                f_out = np.zeros(n_f_tot, dtype=np.float64); f_out[n_c8:] = f_sub
            elif crown_mode == "all":
                f_sub = x[off_f:off_f + nf]; f_out = f_sub
            else:
                f_sub = np.zeros(0, dtype=np.float64); f_out = np.zeros(n_f_tot, dtype=np.float64)
            a_out = np.maximum(0.0, x[off_al:off_al + M]); a_out /= a_out.sum()
            z_out = float(x[off_z])
            if (not is_pure) and z_out > bail_z:
                print(f"    [stage-bail({crown_mode}) as={as_rnd} na={na} nfc={nfc} z={z_out:.5f} dt={time.time()-ts_r:.1f}s]", flush=True)
                break

            v_sh = (S_all @ w_out + (F_use @ f_sub if use_crowns else 0.0) + b0_all + sm_all @ a_out - z_out) + margins
            new_sh = np.array([int(i) for i in np.flatnonzero(v_sh > viol_tol) if int(i) not in active_sh_set], dtype=np.int32)
            if use_crowns:
                v_fc = (FC_use @ f_sub) - b_fc_use
                new_fc = np.array([int(i) for i in np.flatnonzero(v_fc > viol_tol) if int(i) not in loc_fc_set], dtype=np.int32)
            else:
                new_fc = np.empty(0, dtype=np.int32)
            e5_s = float(x[off_e5:off_e5 + n_fg].sum()) if not is_pure else 0.0
            e5t_s = float(x[off_e5t:off_e5t + n_fg].sum()) if not is_pure else 0.0
            print(f"    [as={as_rnd}({crown_mode}) na={na} nfc={nfc} z={z_out:.5f} e5={e5_s:.1f} e5t={e5t_s:.2f} +({len(new_sh)},{len(new_fc)}) dt={time.time()-ts_r:.1f}s]", flush=True)
            # In fast_mode, stop chasing tiny tail shells: queue them for next iteration & move on!
            tail_lim = 60 if last_open_w > 500 else 30
            done_as = (len(new_sh) == 0 and len(new_fc) == 0) or (fast_mode and not is_pure and len(new_sh) <= tail_lim and len(new_fc) == 0)
            if done_as:
                if len(new_sh) > 0: active_sh_set.update(new_sh.tolist())
                if len(active_sh_set) > 8000:
                    tight = idx_a[v_sh[idx_a] > -0.0012]
                    if len(tight) > 7000:
                        tight = tight[np.argsort(-v_sh[tight])[:7000]]
                    elif len(tight) < 4000:
                        tight = idx_a[np.argsort(-v_sh[idx_a])[:4500]]
                    active_sh_set.clear(); active_sh_set.update(tight.tolist())
                    if len(new_sh) > 0: active_sh_set.update(new_sh.tolist())
                if crown_mode == "all" and len(active_fc_set) > 5500:
                    candf = idx_fc[v_fc[idx_fc] > -0.008]
                    if len(candf) >= 1800: active_fc_set.clear(); active_fc_set.update(candf.tolist())
                break
            if len(new_sh) > 0: active_sh_set.update(new_sh[np.argsort(-v_sh[new_sh])[:3000]].tolist())
            if len(new_fc) > 0: loc_fc_set.update(new_fc[np.argsort(-v_fc[new_fc])[:2500]].tolist())

        y_sh_full = np.zeros(ns)
        if res.ineqlin is not None and res.ineqlin.marginals is not None:
            y_sh_full[idx_a] = -res.ineqlin.marginals[:len(idx_a)]
        return w_out, f_out, a_out, z_out, y_sh_full

    last_open_w = 1000
    print(f"=== PAPER 3 v4 LOCKED-NU8 SOLVER START (K={K}={K_nb}+{len(active_h23)} H23, CAP_5G+2-tier soft e5/e5t, tiered crowns none->9B->all, d8_nonstat={len(w8_nonstatic_idx)}, M={M}) ===", flush=True)

    for outer in range(1, 20):
        cur_stage = 2 if len(shell_rows) >= 120000 else 0
        print(f"\n=== OUTER {outer} (shells={len(shell_rows):,}, d8={len(act_by_d[8])}, d9={len(act_by_d[9])}, d10+={sum(len(act_by_d[d]) for d in range(10,15))}) ===", flush=True)
        for it in range(1, 50):
            ts_it = time.time()
            z_lp = 1.0
            fm = (last_open_w > 150)
            # Only retry crown_mode="none" if shell count < 120k and previous iterate had |f| == 0
            if len(shell_rows) < 120000 and float(np.max(np.abs(f_prev))) < 1e-6 and cur_stage >= 2:
                cur_stage = 1
            if cur_stage == 0:
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_v4(
                    w_prev, f_prev, margin_d58=0.00010, margin_d9=0.00020,
                    lam_l1_0=0.012, lam_prox=0.020, lam_f_l1=0.006, lam_f_prox=0.012,
                    lam_e5=0.8, lam_e5t=6.0, lam_c2r=2.0, delta=0.65, f_delta=0.25, w_box=2.20, f_box=0.50,
                    crown_mode="none", bail_z=0.00008, fast_mode=fm,
                )
                if z_lp > 0.00008: cur_stage = 1
            if cur_stage == 1 and z_lp > 0.00008:
                # Stage 1: Wide-box crown_mode="none" (ZERO crown rows — 5x faster than 9B when f==0 works!)
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_v4(
                    w_prev, f_prev, margin_d58=0.00005, margin_d9=0.00010,
                    lam_l1_0=0.004, lam_prox=0.008, lam_f_l1=0.004, lam_f_prox=0.008,
                    lam_e5=0.4, lam_e5t=4.0, lam_c2r=1.0, delta=1.40, f_delta=0.35, w_box=2.60, f_box=0.60,
                    crown_mode="none", bail_z=0.00004, fast_mode=fm,
                )
                if z_lp > 0.00004: cur_stage = 2
            if cur_stage == 2 and z_lp > 0.00004:
                # Stage 2: Lean 9BB + BBB crowns ONLY (804 vars, 7,092 alive rows, ZERO pat_min_slack!)
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_v4(
                    w_prev, f_prev, margin_d58=0.00004, margin_d9=0.00008,
                    lam_l1_0=0.002, lam_prox=0.004, lam_f_l1=0.002, lam_f_prox=0.004,
                    lam_e5=0.2, lam_e5t=2.5, lam_c2r=0.5, delta=1.80, f_delta=0.45, w_box=2.70, f_box=0.70,
                    crown_mode="9B", bail_z=0.00003, fast_mode=fm,
                )
                if z_lp > 0.00003: cur_stage = 3
            if cur_stage >= 3 and z_lp > 0.00003:
                # Stage 3: Unlock ALL 3 crowns (8BB + 9BB + BBB)
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_v4(
                    w_prev, f_prev, margin_d58=0.00002, margin_d9=0.00004,
                    lam_l1_0=0.001, lam_prox=0.002, lam_f_l1=0.001, lam_f_prox=0.002,
                    lam_e5=0.1, lam_e5t=1.2, lam_c2r=0.2, delta=2.40, f_delta=0.55, w_box=2.80, f_box=0.75,
                    crown_mode="all", bail_z=0.000025, fast_mode=fm,
                )
            if (cur_stage >= 3 and z_lp > 0.000025):
                _, _, a_pure, z_pure, y_sh = solve_master_v4(
                    loc_w0, np.zeros(n_f_tot), margin_d58=0.0, margin_d9=0.0,
                    lam_l1_0=0.0, lam_prox=0.0, lam_f_l1=0.0, lam_f_prox=0.0,
                    lam_e5=0.0, lam_e5t=0.0, lam_c2r=0.0, delta=2.8, f_delta=0.80, w_box=2.8, f_box=0.80,
                    crown_mode="all", bail_z=10.0, fast_mode=False,
                )
                if z_pure > 2e-5:
                    save_state()
                    supp_idx = np.flatnonzero(y_sh > 1e-6)
                    by_d_y = Counter()
                    for ii in supp_idx: by_d_y[shell_meta[int(ii)][0]] += float(y_sh[ii])
                    print(f"  *** V4 DUAL BARRIER z_pure={z_pure:+.6f} (supp={len(supp_idx)}, by_d={ {d: round(v,4) for d,v in sorted(by_d_y.items())} })!! ***", flush=True)
                    np.savez_compressed(P3 / "v4_dual_barrier.npz", z_pure=np.array(z_pure), alpha=a_pure, y_sh=y_sh, supp_idx=supp_idx)
                    sys.exit(2)
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_v4(
                    w_prev, f_prev, margin_d58=0.0, margin_d9=0.0,
                    lam_l1_0=0.0003, lam_prox=0.0005, lam_f_l1=0.0002, lam_f_prox=0.0004,
                    lam_e5=0.02, lam_e5t=0.15, lam_c2r=0.05, delta=2.6, f_delta=0.80, w_box=2.8, f_box=0.80,
                    crown_mode="all", bail_z=10.0, fast_mode=False,
                )

            dt_lp = time.time() - ts_it
            dl1 = float(np.sum(np.abs(w_lp - w_prev)))
            nnz_w = int((np.abs(w_lp) > 1e-5).sum())
            nnz_t2 = int(((np.abs(w_lp) > 1e-5) & (loc_tier == 2)).sum())
            nnz_t3 = int(((np.abs(w_lp) > 1e-5) & (loc_tier == 3)).sum())
            f_max = float(np.max(np.abs(f_lp))); nnz_f = int((np.abs(f_lp) > 1e-5).sum())
            w_prev = w_lp; f_prev = f_lp; alpha_prev = a_lp

            f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_prev)
            _, _, _, seam_theta = blended_seam_int(alpha_prev)
            _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
            comb_rls = rsst8_rls_S + adj_rls

            # 0.2s live check of exact raw max_5g on every iteration!
            cp5_live, m5g_live = cpp_cp5(comb_rls, SCALE_FIN)

            ws_56 = [(d, lk, q_crown(cnt, f_all_i)) for (d, lk), cnt in zip(wB_raw, wB_fcnt) if d <= 6]
            ws_7  = [(d, lk, q_crown(cnt, f_all_i)) for (d, lk), cnt in zip(wB_raw, wB_fcnt) if d == 7]
            ws_H  = (
                [(8, list(lk), q_crown(combined_crown_cnt(8, list(lk)), f_all_i)) for lk in sorted(act_by_d[8])]
                + [(9, list(lk), 0) for lk in sorted(act_by_d[9])]
                + [(dh, list(lk), 0) for dh in range(10, 15) for lk in sorted(act_by_d[dh])]
            )
            mw_56 = 2 if last_open_w > 120 else (4 if last_open_w > 30 else 8)
            mw_7H = 1 if last_open_w > 250 else (2 if last_open_w > 60 else (4 if last_open_w > 15 else 8))
            ts_bb = time.time()
            op_56 = cpp_eval_chunked(comb_rls, ws_56, max_wits=mw_56, seam_theta=seam_theta, chunk=5000)
            op_7H = cpp_eval_chunked(comb_rls, ws_7 + ws_H, max_wits=mw_7H, seam_theta=seam_theta, chunk=5000)
            all_op = op_56 + op_7H
            dt_bb = time.time() - ts_bb
            op_words_cnt = len({(w["d"], tuple(w["link"])) for w in all_op})
            last_open_w = op_words_cnt
            mqB = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] <= 7), default=0.0)
            mqH = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] >= 8), default=0.0)
            added = add_shells_batch(all_op, activate_top=2200)
            by_d = Counter(w["d"] for w in all_op)
            print(
                f"  [O{outer}.I{it:2d}] ns={len(shell_rows):5d} act=({len(active_sh_set)},{len(active_fc_set)}) z={z_lp:+.5f} st={cur_stage} "
                f"dl1={dl1:4.1f} nnz={nnz_w}(t2={nnz_t2},t3={nnz_t3}) |f|={f_max:.3f}({nnz_f}) m5g={m5g_live/SCALE_FIN:.6f} "
                f"max_q(B={mqB:+.4f},H={mqH:+.4f}) open_w={op_words_cnt:4d} {dict(sorted(by_d.items()))} +{added} "
                f"(lp={dt_lp:.0f}s bb={dt_bb:.1f}s) [{time.time()-t0:.1f}s]",
                flush=True,
            )
            save_state()

            if (it == 1 or it % 3 == 0) or len(all_op) == 0:
                ts_h = time.time()
                cp5_m, m5g_m = cp5_live, m5g_live
                ws_d8_ns = [(8, w8_all[wi], q_crown(w8_fcnt[wi], f_all_i)) for wi in w8_nonstatic_idx]
                op_d8 = cpp_eval_chunked(comb_rls, ws_d8_ns, max_wits=1, chunk=5000)
                add8 = add_shells_batch(sorted(op_d8, key=lambda x: -x["witness_q_with_seam"])[:700], activate_top=500)
                add9 = 0; n_op9 = 0; n_w9 = 0; n_w10 = 0; n_op10 = 0; add10 = 0
                if 15 * m5g_m < 9 * SCALE_FIN:
                    wh_m = s2k.gen_words_from_cp5_shifted(cp5_m, m5g_m, SCALE_FIN, {9: 0, 10: 0})
                    n_w9 = len(wh_m[9]); n_w10 = len(wh_m[10])
                    op_d9 = cpp_eval_chunked(comb_rls, [(9, list(w), 0) for w in wh_m[9]], max_wits=1, chunk=5000)
                    n_op9 = len(op_d9)
                    add9 = add_shells_batch(sorted(op_d9, key=lambda x: -x["witness_q_with_seam"])[:800], activate_top=600)
                    if (last_open_w < 2500 or len(all_op) == 0) and n_w10 <= 15000:
                        op_d10 = cpp_eval_chunked(comb_rls, [(10, list(w), 0) for w in wh_m[10]], max_wits=1, chunk=5000)
                        n_op10 = len(op_d10)
                        add10 = add_shells_batch(sorted(op_d10, key=lambda x: -x["witness_q_with_seam"])[:500], activate_top=400)
                print(
                    f"    [mid H scan]: max_5g={m5g_m/SCALE_FIN:.6f} (d>=15 ub={(6-15)+15*m5g_m/SCALE_FIN:+.5f}), "
                    f"d8_ns={len(op_d8)}/{len(ws_d8_ns)} (+{add8}), d9={n_op9}/{n_w9} (+{add9}), d10={n_op10}/{n_w10} (+{add10}) [{time.time()-ts_h:.1f}s]",
                    flush=True,
                )
                save_state()
                if len(all_op) == 0 and (len(op_d8) > 0 or n_op9 > 0 or n_op10 > 0 or 15 * m5g_m >= 9 * SCALE_FIN):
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
            print("\n*** HISTORIC COMPLETE PAPER 3 CLOSURE!! ZERO H-t3 + ZERO 6v7 + 3 PURE-1-RING CROWNS + ALL d=5..INF CLOSED!! ***", flush=True)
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
                raw_max_5g_int=np.array(m5g_c, dtype=np.int64),
            )
            out_json = P3 / "paper3_v4_exact_int.json"
            out_json.write_text(json.dumps({
                "scale": SCALE_FIN,
                "zero_H_tier3": True,
                "zero_6v7_splits": True,
                "dw_alpha": [round(float(x), 8) for x in alpha_prev],
                "dw_ep_names": [ep["name"] for ep in ep_data],
                "raw_max_5g_int": int(m5g_c),
                "d15_raw_q_ub_int": (6 - 15) * SCALE_FIN + 15 * int(m5g_c),
                "verified_word_counts": word_counts,
                "n_schemas": len(all_sc),
                "n_oriented_rules": len(rsst8_rls_S) + len(cert_rls),
                "crowns_8BB_nnz": sum(1 for v in f8_i if v != 0),
                "crowns_9BB_nnz": sum(1 for v in f9_i if v != 0),
                "crowns_BBB_nnz": sum(1 for v in fb_i if v != 0),
                "corners_8BB_int": {",".join(str(x) for x in inv_c8[i]): int(f8_i[i]) for i in range(n_c8) if f8_i[i] != 0},
                "corners_9BB_int": {",".join(str(x) for x in inv_c9[i]): int(f9_i[i]) for i in range(n_c9) if f9_i[i] != 0},
                "corners_BBB_int": {",".join(str(x) for x in inv_cb[i]): int(fb_i[i]) for i in range(n_cb) if fb_i[i] != 0},
                "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in all_sc],
                "wall_seconds": round(time.time() - t0, 1),
            }, indent=2), encoding="utf-8")
            print(f"*** SAVED {out_bundle.name} & {out_json.name}!! ***", flush=True)
            break

        op_g_cap = []
        by_dg = defaultdict(list)
        for w in op_g: by_dg[w["d"]].append(w)
        for dg, lst in by_dg.items():
            lst.sort(key=lambda x: -x["witness_q_with_seam"])
            op_g_cap.extend(lst if dg <= 7 else lst[:500])
        added_g = add_shells_batch(op_g_cap, activate_top=2500)
        save_state()
        print(f"    Added {added_g} outer shells -> continuing!", flush=True)
        last_open_w = len({(w["d"], tuple(w["link"])) for w in op_g})
        if added_g == 0 and outer > 1:
            break


if __name__ == "__main__":
    main()
