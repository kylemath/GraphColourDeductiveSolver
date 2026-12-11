#!/usr/bin/env python3
"""
Track B Priority 3 (Part 2): Isolated M=48+ Joint (H U B) + I Solver (`diag_alt_solvers/`).

Differences from live `v8`:
  - Read-only bootstrap from `paper3_v8_state.pkl` (`"rb"`), isolated state saved strictly to
    `diag_alt_solvers/alt_v8_state.pkl`.
  - Enriched `I`-polytope: loads ALL `M=48+` certified EPs in `new_dw_eps/` (including Track A's
    7 free-`al` EPs, where `trackA_dw_v8_free_al.npz` cuts `v8_snap` by `RC = -0.029540`).
  - Tighter in-loop active-set pruning (`na <= 16,000`) for faster HiGHS IPM iterations.
  - Strictly enforces `node_cap = 0` in all C++ B&B evaluations (`cpp_eval_words_per_shift`).
  - On global 0-open closure (`d=5..14` + `d>=15`), exports `diag_alt_solvers/candidate_global_solution.npz`
    matching `SPEC.md` Section 3.1 (`active_ks` in `0..10440`, `(8BB, 9BB, BBB)` crowns).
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

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
ALT_STATE_PKL = ALT / "alt_v8_state.pkl"
SCALE_FIN = 720_720
CAP_5G = 0.59880
N_THREADS = 8


def main() -> None:
    t0 = time.time()
    max_wall_s = float(sys.argv[1]) if len(sys.argv) > 1 else 1500.0
    ALT.mkdir(parents=True, exist_ok=True)
    print(f"=== TRACK B ISOLATED M=48+ JOINT SOLVER (budget={max_wall_s:.0f}s) ===", flush=True)

    _, eks, fks, ep_data_all = load_tightened_eps()
    by_name = {ep["name"]: ep for ep in ep_data_all}
    for name in VETTED_TPL_NAMES:
        p = EXP / name
        if p.exists() and name not in by_name:
            by_name[name] = load_ep_from_npz(p, eks, fks)
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in by_name:
            by_name[p.name] = load_ep_from_npz(p, eks, fks)

    # Bootstrap read-only from paper3_v8_state.pkl (or resume alt_v8_state.pkl)
    src_pkl = ALT_STATE_PKL if ALT_STATE_PKL.exists() else STATE_PKL
    with open(src_pkl, "rb") as f:
        st = pickle.load(f)
    shell_rows = list(st["shell_rows"]); shell_fcnts = list(st["shell_fcnts"])
    shell_seams = [list(r) for r in st["shell_seams"]]; shell_meta = list(st["shell_meta"])
    raw_shell_store = list(st["raw_shell_store"])
    w_prev = st["w_prev"].astype(np.float64); f_prev = st["f_prev"].astype(np.float64)
    alpha_prev = st["alpha_prev"].astype(np.float64)
    st_ep_names = list(st["ep_names"])
    active_sh_set = set(st["active_sh_set"])
    active_fc_set = set(st["active_fc_set"])
    active_fg8_set = set(st["active_fg8_set"])
    active_fg9_set = set(st["active_fg9_set"])
    act_by_d = {int(d): set(s) for d, s in st["act_by_d"].items()}

    ep_data = [by_name[nm] for nm in st_ep_names]
    seen_ep = set(st_ep_names); extra_eps = []
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in seen_ep:
            ep_data.append(by_name[p.name]); extra_eps.append(by_name[p.name]); seen_ep.add(p.name)
    if extra_eps:
        print(f"Appending {len(extra_eps)} EPs from new_dw_eps: {[e['name'] for e in extra_eps]}", flush=True)
        ep_wc = {}
        for idx, raw in enumerate(raw_shell_store):
            d = int(raw["d"]); lk = list(raw["link"]); sh_i = raw["witness_shell"]
            for ep in extra_eps:
                if d <= 7 and max(lk) >= 8:
                    wk = (ep["name"], d, tuple(lk))
                    if wk not in ep_wc: ep_wc[wk] = exact_seam_terms_for_word(d, lk, ep["be_lp"], ep["bf_lp"], ep["tau_lp"])
                    val = sum(ws for ws, cs in ep_wc[wk] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
                else:
                    val = 0.0
                shell_seams[idx].append(val)
        alpha_prev = np.concatenate([alpha_prev, np.zeros(len(extra_eps), dtype=np.float64)])
    M = len(ep_data)
    print(f"Bootstrapped from {src_pkl.name}: {len(shell_rows):,} shells, M={M} EPs [{time.time()-t0:.1f}s]", flush=True)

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
    loc_basis = [hb_basis[k] for k in active_ks]; loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]; loc_is_nu8 = is_nu8_f[active_ks]
    loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]; loc_hitsH = (loc_h8 | loc_h9)
    loc_is_h23 = np.arange(K) >= K_nb; loc_w0 = hb_w0_arr[active_ks].copy()
    loc_is_w0nz = np.abs(loc_w0) > 1e-9
    loc_broad = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks]) & (~loc_is_w0nz)

    l1_mult = np.zeros(K, dtype=np.float64)
    for k in range(K):
        if loc_is_h23[k]: l1_mult[k] = 1.5
        elif loc_is_w0nz[k]: l1_mult[k] = 2.0 if loc_hitsH[k] else 1.2
        elif loc_hitsH[k]: l1_mult[k] = [1.8, 4.0, 22.0, 50.0][int(loc_tier[k])]
        else: l1_mult[k] = [0.8, 2.2, 15.0, 35.0][int(loc_tier[k])]

    unit_by_nu_tgt = defaultdict(list)
    for k_loc, rls in enumerate(loc_units):
        nu = rls[0][0]
        lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, lo), min(9, hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_loc, rls))

    with open(FG_CACHE_PKL, "rb") as f:
        fg_data = pickle.load(f)
    fg_list = fg_data["fg_list"]; fg_id = fg_data["fg_id"]; n_fg = len(fg_list)
    Fg8_all = fg_data["Fg8"]; c0_8 = fg_data["c0_8"]; fid_8 = fg_data["fid_8"]; M8_0 = fg_data["M8_0"]; arg8 = fg_data["arg8"]
    Fg9_all = fg_data["Fg9"]; c0_9 = fg_data["c0_9"]; fid_9 = fg_data["fid_9"]; M9_0 = fg_data["M9_0"]; arg9 = fg_data["arg9"]
    M9_anchor = np.minimum(CAP_5G, M9_0)
    base_fg8_set = set(arg8.tolist()); base_fg9_set = set(arg9.tolist())
    active_fg8_set |= base_fg8_set; active_fg9_set |= base_fg9_set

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
    b_fc_all = np.array(rb_fc, dtype=np.float64)

    w_lo_box = np.empty(K); w_hi_box = np.empty(K)
    for k in range(K):
        w0 = float(loc_w0[k])
        if loc_is_nu8[k] and not loc_is_h23[k]:
            if loc_h9[k]: w_lo_box[k] = 0.0; w_hi_box[k] = max(0.0, w0)
            else: w_lo_box[k] = w0; w_hi_box[k] = w0
        else:
            w_lo_box[k] = w0 - 2.60
            w_hi_box[k] = min(w0, w0 + 2.60) if loc_broad[k] else (w0 + 2.60)
    free_ks = np.flatnonzero(w_hi_box > w_lo_box + 1e-12).astype(np.int32)
    Kf = len(free_ks); k2f = np.full(K, -1, dtype=np.int32); k2f[free_ks] = np.arange(Kf, dtype=np.int32)
    Fg8_free = Fg8_all[:, free_ks].tocsr(); Fg9_free = Fg9_all[:, free_ks].tocsr()

    nu8_1r_active = [k for k in range(K) if loc_is_nu8[k] and (not has_hf_f[active_ks[k]]) and (abs(w_lo_box[k]) > 1e-12 or abs(w_hi_box[k]) > 1e-12)]
    d8_static_cache = {}
    def get_d8_static_5g(lk_t):
        cached = d8_static_cache.get(lk_t)
        if cached is not None: return cached
        lk_l = list(lk_t); fit = gfp._make_sym_fitter(8, lk_l)
        m8_cnt = Counter()
        for i in range(8):
            if lk_l[i] <= 8:
                f5 = (min(9, lk_l[(i-2)%8]), min(9, lk_l[(i-1)%8]), lk_l[i], min(9, lk_l[(i+1)%8]), min(9, lk_l[(i+2)%8]))
                m8_cnt[fg_id[f5]] += 1
        out8_cnt = {}
        for k in nu8_1r_active:
            c_k = sum(1.0 for i in range(8) for rl in loc_units[k] if fit(True, i, rl) is not None)
            if c_k > 0.0: out8_cnt[k] = c_k
        res_st = (m8_cnt, out8_cnt, corner_c6_ids_for_word(8, lk_l, c6_id))
        d8_static_cache[lk_t] = res_st
        return res_st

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
        coeffs = {}
        for col, sgn, cs in b_out:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): coeffs[col] = coeffs.get(col, 0.0) + sgn
        for col, sgn, cs in b_in:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): coeffs[col] = coeffs.get(col, 0.0) + sgn
        sm_row = [sum(ws for ws, cs in sm_t[m] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN for m in range(len(ep_data))] if sm_t is not None else [0.0] * len(ep_data)
        return ({k: v for k, v in coeffs.items() if abs(v) > 1e-12}, c0), sm_row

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

    seen_shells = {(int(raw["d"]), tuple(int(x) for x in raw["link"]), tuple(sorted((int(k), int(v)) for k, v in raw["witness_shell"].items()))) for raw in raw_shell_store}
    def add_shells_batch(op_list, activate_per_word=2, max_activate=2200):
        added_idx = []; per_w = Counter()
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

    def save_alt_state():
        tmp = ALT / "alt_v8_state.pkl.tmp"
        with open(tmp, "wb") as f:
            pickle.dump({
                "w_prev": w_prev, "f_prev": f_prev, "alpha_prev": alpha_prev,
                "ep_names": [e["name"] for e in ep_data], "ep_paths": [e["path"] for e in ep_data],
                "shell_rows": shell_rows, "shell_fcnts": shell_fcnts, "shell_seams": shell_seams,
                "shell_meta": shell_meta, "raw_shell_store": raw_shell_store,
                "active_sh_set": active_sh_set, "active_fc_set": active_fc_set,
                "active_fg8_set": active_fg8_set, "active_fg9_set": active_fg9_set,
                "act_by_d": act_by_d,
            }, f, protocol=pickle.HIGHEST_PROTOCOL)
        tmp.replace(ALT_STATE_PKL)

    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    wB_raw = w5_all + w6_all + w7_all
    wB_fcnt = [combined_crown_cnt(d, lk) for d, lk in wB_raw]
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    w8_fcnt = [combined_crown_cnt(8, lk) for lk in w8_all]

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

    def cpp_eval_chunked(comb_rls, ws_in, max_wits=1, seam_theta=None, chunk=5000):
        out = []
        for i in range(0, len(ws_in), chunk):
            op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_in[i:i + chunk], n_threads=N_THREADS, max_wits=max_wits, seam_theta=seam_theta)
            out.extend(op)
        return out

    def solve_master(w_anc, f_anc, margin_d58=0.0004, margin_d9=0.0010, lam_l1_0=0.008, lam_prox=0.20,
                     lam_f8_l1=0.0010, lam_f8_prox=0.015, lam_f9b_l1=0.00003, lam_f9b_prox=0.00035,
                     c_dm8_each=0.0002, c_dm9_each=0.0003, c_s8_tot=0.20, c_shi_tot=0.30,
                     delta=0.18, f_delta=0.18, f_box=0.75, is_pure=False, max_as_rounds=8, early_vsh_tol=0.0012):
        S_all, F_all, b0_all, sm_all, d_all = get_shell_mats()
        ns = S_all.shape[0]
        w_anc_c = np.clip(w_anc, w_lo_box, w_hi_box); f_anc_c = np.clip(f_anc, -f_box, f_box)
        d8_list = sorted(act_by_d[8]) if not is_pure else []
        n_s8 = len(d8_list)
        dhi_list = [(dh, lk) for dh in range(9, 15) for lk in sorted(act_by_d[dh])] if not is_pure else []
        n_hi = len(dhi_list)

        off_wp = 0; off_wm = Kf; off_fp = 2 * Kf; off_fm = 2 * Kf + n_f_tot
        off_al = 2 * Kf + 2 * n_f_tot; off_z = off_al + M; off_m8 = off_z + 1; off_m9 = off_m8 + n_fg
        cur = off_m9 + n_fg
        if not is_pure:
            off_dm8 = cur; cur += n_fg; off_dm9 = cur; cur += n_fg
            off_s8 = cur; cur += n_s8; off_shi = cur; cur += n_hi
        nvars = cur

        c = np.zeros(nvars); c[off_z] = 1.0 if is_pure else 250000.0
        if is_pure:
            c[off_wp:off_fm + n_f_tot] = 1e-7
        else:
            g0 = lam_l1_0 * l1_mult[free_ks]
            diff_w = w_anc_c[free_ks] - loc_w0[free_ks]
            ab_w = diff_w > 1e-6; bl_w = diff_w < -1e-6; eq_w = (~ab_w) & (~bl_w)
            c[off_wp:off_wp + Kf] = np.maximum(1e-5, lam_prox + np.where(ab_w | eq_w, g0, -np.minimum(0.35 * lam_prox, g0)))
            c[off_wm:off_wm + Kf] = np.maximum(1e-5, lam_prox + np.where(bl_w | eq_w, g0, -np.minimum(0.35 * lam_prox, g0)))
            lam_fl1_v = np.empty(n_f_tot); lam_fl1_v[:n_c8] = lam_f8_l1; lam_fl1_v[n_c8:] = lam_f9b_l1
            lam_fpr_v = np.empty(n_f_tot); lam_fpr_v[:n_c8] = lam_f8_prox; lam_fpr_v[n_c8:] = lam_f9b_prox
            ab_f = f_anc_c > 1e-6; bl_f = f_anc_c < -1e-6; eq_f = (~ab_f) & (~bl_f)
            c[off_fp:off_fp + n_f_tot] = np.maximum(1e-5, lam_fpr_v + np.where(ab_f | eq_f, lam_fl1_v, -np.minimum(0.35 * lam_fpr_v, lam_fl1_v)))
            c[off_fm:off_fm + n_f_tot] = np.maximum(1e-5, lam_fpr_v + np.where(bl_f | eq_f, lam_fl1_v, -np.minimum(0.35 * lam_fpr_v, lam_fl1_v)))
            c[off_dm8:off_dm8 + n_fg] = c_dm8_each; c[off_dm9:off_dm9 + n_fg] = c_dm9_each
            if n_s8: c[off_s8:off_s8 + n_s8] = c_s8_tot / max(20.0, float(n_s8))
            if n_hi: c[off_shi:off_shi + n_hi] = c_shi_tot / max(20.0, float(n_hi))

        d_use = 5.5 if is_pure else delta; fd_use = 2.0 if is_pure else f_delta
        bnds = (
            [(0.0, min(d_use, float(w_hi_box[k] - w_anc_c[k]))) for k in free_ks]
            + [(0.0, min(d_use, float(w_anc_c[k] - w_lo_box[k]))) for k in free_ks]
            + [(0.0, min(fd_use, float(f_box - f_anc_c[i]))) for i in range(n_f_tot)]
            + [(0.0, min(fd_use, float(f_anc_c[i] + f_box))) for i in range(n_f_tot)]
            + [(0.0, 1.0)] * M + [(0.0, None)] + [(0.0, 1.0)] * n_fg + [(0.0, CAP_5G)] * n_fg
        )
        if not is_pure:
            bnds += [(0.0, None)] * (2 * n_fg + n_s8 + n_hi)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        if not is_pure:
            for fid in range(n_fg):
                ri.extend([rs, rs]); cj.extend([off_m8 + fid, off_dm8 + fid]); vl.extend([1.0, -1.0]); rb.append(float(M8_0[fid])); rs += 1
            for fid in range(n_fg):
                ri.extend([rs, rs]); cj.extend([off_m9 + fid, off_dm9 + fid]); vl.extend([1.0, -1.0]); rb.append(float(M9_anchor[fid])); rs += 1
            for s8_i, lk_t in enumerate(d8_list):
                m8_cnt, out8_cnt, c8_cnt = get_d8_static_5g(lk_t)
                for fid, mult in m8_cnt.items(): ri.append(rs); cj.append(off_m8 + fid); vl.append(float(mult))
                rhs8 = 2.0 - margin_d58
                for k_o, cnt_o in out8_cnt.items():
                    rhs8 += cnt_o * float(w_anc_c[k_o]); fk = int(k2f[k_o])
                    if fk >= 0: ri.extend([rs, rs]); cj.extend([off_wp + fk, off_wm + fk]); vl.extend([-cnt_o, cnt_o])
                for cid, mult_c in c8_cnt.items():
                    rhs8 -= float(mult_c) * float(f_anc_c[cid])
                    ri.extend([rs, rs]); cj.extend([off_fp + cid, off_fm + cid]); vl.extend([float(mult_c), -float(mult_c)])
                ri.append(rs); cj.append(off_s8 + s8_i); vl.append(-1.0); rb.append(rhs8); rs += 1
            for hi_i, (dh, lk_t) in enumerate(dhi_list):
                cnt = Counter()
                for i in range(dh):
                    if lk_t[i] <= 8:
                        cnt[fg_id[(min(9, lk_t[(i-2)%dh]), min(9, lk_t[(i-1)%dh]), lk_t[i], min(9, lk_t[(i+1)%dh]), min(9, lk_t[(i+2)%dh]))]] += 1
                for fid, mult in cnt.items(): ri.append(rs); cj.append(off_m9 + fid); vl.append(float(mult))
                ri.append(rs); cj.append(off_shi + hi_i); vl.append(-1.0); rb.append(float(dh - 6) - margin_d9); rs += 1

        A_stat = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars)) if rs > 0 else csc_matrix((0, nvars))
        b_stat = np.array(rb, dtype=np.float64) if rs > 0 else np.zeros(0)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        margins = np.where(d_all >= 9, margin_d9, margin_d58) if not is_pure else np.zeros(ns)
        b_sh_all = -margins - b0_all - (S_all @ w_anc_c) - (F_all @ f_anc_c)
        b_fc_eff = b_fc_all - (FC_all @ f_anc_c)
        b_fg8_all = -c0_8 - (Fg8_all @ w_anc_c)
        b_fg9_all = -c0_9 - (Fg9_all @ w_anc_c)
        S_free = S_all[:, free_ks].tocsr()

        w_out = w_anc_c.copy(); f_out = f_anc_c.copy(); a_out = alpha_prev.copy(); z_out = 1.0
        m8_out = M8_0.copy(); m9_out = M9_anchor.copy()
        idx_a = np.array([], dtype=np.int32); res = None
        viol_tol = 2.5e-5 if is_pure else 2.5e-4

        for as_rnd in range(max_as_rounds):
            ts_r = time.time()
            idx_a = np.array(sorted(active_sh_set), dtype=np.int32); na = len(idx_a)
            idx_fc = np.array(sorted(active_fc_set), dtype=np.int32); nfc = len(idx_fc)
            idx_g8 = np.array(sorted(active_fg8_set), dtype=np.int32); ng8 = len(idx_g8)
            idx_g9 = np.array(sorted(active_fg9_set), dtype=np.int32); ng9 = len(idx_g9)
            Sa = S_free[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); sma = sm_all[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, -Sa.data, Fa.data, -Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                 (np.concatenate([Sa.row, Sa.row, Fa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                  np.concatenate([off_wp + Sa.col, off_wm + Sa.col, off_fp + Fa.col, off_fm + Fa.col,
                                  (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                shape=(na, nvars),
            )
            FCa = FC_all[idx_fc].tocoo()
            A_fc = csc_matrix((np.concatenate([FCa.data, -FCa.data]), (np.concatenate([FCa.row, FCa.row]), np.concatenate([off_fp + FCa.col, off_fm + FCa.col]))), shape=(nfc, nvars))
            G8a = Fg8_free[idx_g8].tocoo()
            A_g8 = csc_matrix((np.concatenate([G8a.data, -G8a.data, np.full(ng8, -1.0)]), (np.concatenate([G8a.row, G8a.row, np.arange(ng8, dtype=np.int32)]), np.concatenate([off_wp + G8a.col, off_wm + G8a.col, off_m8 + fid_8[idx_g8]]))), shape=(ng8, nvars))
            G9a = Fg9_free[idx_g9].tocoo()
            A_g9 = csc_matrix((np.concatenate([G9a.data, -G9a.data, np.full(ng9, -1.0)]), (np.concatenate([G9a.row, G9a.row, np.arange(ng9, dtype=np.int32)]), np.concatenate([off_wp + G9a.col, off_wm + G9a.col, off_m9 + fid_9[idx_g9]]))), shape=(ng9, nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_g8, A_g9, A_stat], format="csc"),
                          b_ub=np.concatenate([b_sh_all[idx_a], b_fc_eff[idx_fc], b_fg8_all[idx_g8], b_fg9_all[idx_g9], b_stat]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm",
                          options={"run_crossover": False, "ipm_optimality_tolerance": 3e-5, "threads": 4})
            assert res.x is not None, res.message
            if is_pure and not res.success:
                res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_g8, A_g9, A_stat], format="csc"),
                              b_ub=np.concatenate([b_sh_all[idx_a], b_fc_eff[idx_fc], b_fg8_all[idx_g8], b_fg9_all[idx_g9], b_stat]),
                              A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm",
                              options={"run_crossover": True, "ipm_optimality_tolerance": 1e-8,
                                       "primal_feasibility_tolerance": 1e-8, "dual_feasibility_tolerance": 1e-8, "threads": 4})
                assert res.success and res.status == 0, f"Pure crossover failed: {res.message}"
            x = res.x
            w_out = w_anc_c.copy(); w_out[free_ks] += (x[off_wp:off_wp + Kf] - x[off_wm:off_wm + Kf])
            f_out = f_anc_c + (x[off_fp:off_fp + n_f_tot] - x[off_fm:off_fm + n_f_tot])
            a_out = np.maximum(0.0, x[off_al:off_al + M]); a_out /= max(1e-15, a_out.sum())
            z_out = float(x[off_z]); m8_out = x[off_m8:off_m8 + n_fg]; m9_out = x[off_m9:off_m9 + n_fg]

            v_sh = (S_all @ w_out + F_all @ f_out + b0_all + sm_all @ a_out) + margins - z_out
            v_fc = (FC_all @ f_out) - b_fc_all
            v_g8 = (Fg8_all @ w_out + c0_8) - m8_out[fid_8]
            v_g9 = (Fg9_all @ w_out + c0_9) - m9_out[fid_9]
            new_sh = np.array([int(i) for i in np.flatnonzero(v_sh > viol_tol) if int(i) not in active_sh_set], dtype=np.int32)
            new_fc = np.array([int(i) for i in np.flatnonzero(v_fc > viol_tol) if int(i) not in active_fc_set], dtype=np.int32)
            add_g8 = []; per_f8 = Counter()
            for ri_8 in sorted([int(i) for i in np.flatnonzero(v_g8 > viol_tol) if int(i) not in active_fg8_set], key=lambda i: -v_g8[i]):
                if per_f8[int(fid_8[ri_8])] < 2: add_g8.append(ri_8); per_f8[int(fid_8[ri_8])] += 1
                if len(add_g8) >= 1500: break
            add_g9 = []; per_f9 = Counter()
            for ri_9 in sorted([int(i) for i in np.flatnonzero(v_g9 > viol_tol) if int(i) not in active_fg9_set], key=lambda i: -v_g9[i]):
                if per_f9[int(fid_9[ri_9])] < 2: add_g9.append(ri_9); per_f9[int(fid_9[ri_9])] += 1
                if len(add_g9) >= 1500: break
            add_s = new_sh[np.argsort(-v_sh[new_sh])[:3500]] if len(new_sh) else np.array([], dtype=np.int32)
            add_f = new_fc[np.argsort(-v_fc[new_fc])[:3500]] if len(new_fc) else np.array([], dtype=np.int32)
            mv_g = max(float(v_g8.max()), float(v_g9.max()))
            print(f"      [as.{as_rnd} {'PURE' if is_pure else 'PROX'} M={M}] na={na:5d} fg=({ng8},{ng9}) z={z_out:+.6f} "
                  f"+({len(add_s)},{len(add_f)},{len(add_g8)+len(add_g9)}) mv=({v_sh.max():.4f},{v_fc.max():.4f},{mv_g:.4f}) [{time.time()-ts_r:.1f}s]", flush=True)
            if (not is_pure) and z_out > 0.0025 and as_rnd >= 1 and delta < 1.5:
                active_sh_set.update(add_s[:2000].tolist()); active_fc_set.update(add_f[:2000].tolist())
                active_fg8_set.update(add_g8[:600]); active_fg9_set.update(add_g9[:600])
                break
            if len(add_s) == 0 and len(add_f) == 0 and len(add_g8) == 0 and len(add_g9) == 0:
                break
            if (not is_pure) and len(add_f) == 0 and len(add_g9) == 0 and float(v_sh.max()) < early_vsh_tol and mv_g < 0.0015 and as_rnd >= 2:
                active_sh_set.update(add_s[:1200].tolist()); active_fg8_set.update(add_g8[:400]); active_fg9_set.update(add_g9[:400])
                break
            # Tighter active-set pruning (na <= 18,000) for faster IPM solves without cycling
            if (not is_pure) and len(active_sh_set) > 18000 and as_rnd >= 2 and res.ineqlin is not None and res.ineqlin.marginals is not None:
                ym_in = -res.ineqlin.marginals[:na]
                keep_in = idx_a[(v_sh[idx_a] > -0.025) | (ym_in > 1e-6)]
                if len(keep_in) >= 8500:
                    active_sh_set.clear(); active_sh_set.update(keep_in.tolist())
            active_sh_set.update(add_s.tolist()); active_fc_set.update(add_f.tolist())
            active_fg8_set.update(add_g8); active_fg9_set.update(add_g9)

        if (not is_pure) and res is not None and res.ineqlin is not None and res.ineqlin.marginals is not None:
            if len(active_sh_set) > 7500:
                ym = -res.ineqlin.marginals[:len(idx_a)]
                v_fin = (S_all[idx_a] @ w_out + F_all[idx_a] @ f_out + b0_all[idx_a] + sm_all[idx_a] @ a_out) + margins[idx_a] - z_out
                bind_s = set(idx_a[ym > 5e-5].tolist())
                if len(bind_s) > 4500: bind_s = set(idx_a[np.argsort(-ym)[:4500]].tolist())
                rem = sorted([int(i) for i in range(len(idx_a)) if int(idx_a[i]) not in bind_s], key=lambda i: -v_fin[i])
                active_sh_set.clear(); active_sh_set.update(bind_s | {int(idx_a[i]) for i in rem[:max(1500, 7000 - len(bind_s))]})
            if len(active_fg8_set) > 4000:
                vg8_cur = (Fg8_all @ w_out + c0_8) - m8_out[fid_8]
                active_fg8_set.intersection_update({r for r in active_fg8_set if vg8_cur[r] > -0.012})
                active_fg8_set.update(base_fg8_set)
            if len(active_fg9_set) > 4000:
                vg9_cur = (Fg9_all @ w_out + c0_9) - m9_out[fid_9]
                active_fg9_set.intersection_update({r for r in active_fg9_set if vg9_cur[r] > -0.012})
                active_fg9_set.update(base_fg9_set)

        y_sh_full = np.zeros(ns)
        if res is not None and res.ineqlin is not None and res.ineqlin.marginals is not None:
            y_sh_full[idx_a] = -res.ineqlin.marginals[:len(idx_a)]
        return w_out, f_out, a_out, z_out, y_sh_full

    # Trim initial active sets for fast startup
    if len(active_sh_set) > 12000:
        S0, F0, b0_0, sm_0, _ = get_shell_mats()
        v_init = (S0 @ w_prev) + (F0 @ f_prev) + b0_0 + (sm_0 @ alpha_prev)
        active_sh_set = set(np.argsort(-v_init)[:10000].tolist())
    if len(active_fg9_set) > 4500:
        active_fg9_set = set(list(base_fg9_set) + list(sorted(active_fg9_set))[:3000])

    history = []
    last_open_w = 1500
    for outer in range(1, 10):
        for it in range(1, 30):
            if time.time() - t0 > max_wall_s:
                print(f"Budget {max_wall_s}s reached; saving state and exiting.", flush=True)
                save_alt_state()
                (ALT / "priority3_joint_solver_log.json").write_text(json.dumps(history, indent=2), encoding="utf-8")
                return
            ts_it = time.time()
            if last_open_w > 600: d_step, fd_step, lp_prox, fpr_8, fpr_9b = 0.25, 0.25, 0.12, 0.010, 0.00025
            elif last_open_w > 200: d_step, fd_step, lp_prox, fpr_8, fpr_9b = 0.14, 0.14, 0.25, 0.018, 0.00050
            elif last_open_w > 50: d_step, fd_step, lp_prox, fpr_8, fpr_9b = 0.07, 0.07, 0.45, 0.028, 0.00100
            else: d_step, fd_step, lp_prox, fpr_8, fpr_9b = 0.035, 0.035, 0.80, 0.040, 0.00200
            cdm8 = (0.80 * lp_prox) / float(n_fg); cdm9 = (1.20 * lp_prox) / float(n_fg)
            cs8_t = 1.00 * lp_prox; cshi_t = 1.50 * lp_prox

            w_lp, f_lp, a_lp, z_lp, _ = solve_master(
                w_prev, f_prev, margin_d58=0.0004 if last_open_w > 120 else 0.00015,
                margin_d9=0.0008 if last_open_w > 120 else 0.00030,
                lam_l1_0=0.006, lam_prox=lp_prox, lam_f8_l1=0.001, lam_f8_prox=fpr_8,
                lam_f9b_l1=0.00003, lam_f9b_prox=fpr_9b,
                c_dm8_each=cdm8, c_dm9_each=cdm9, c_s8_tot=cs8_t, c_shi_tot=cshi_t,
                delta=d_step, f_delta=fd_step,
            )
            if z_lp > 0.0002:
                w_lp, f_lp, a_lp, z_lp, _ = solve_master(
                    w_prev, f_prev, margin_d58=0.0002, margin_d9=0.0004,
                    lam_l1_0=0.004, lam_prox=0.5 * lp_prox, lam_f8_l1=0.0008, lam_f8_prox=0.5 * fpr_8,
                    lam_f9b_l1=0.00002, lam_f9b_prox=0.5 * fpr_9b,
                    c_dm8_each=0.5 * cdm8, c_dm9_each=0.5 * cdm9, c_s8_tot=0.5 * cs8_t, c_shi_tot=0.5 * cshi_t,
                    delta=max(0.60, 3.5 * d_step), f_delta=max(0.60, 3.5 * fd_step),
                )
                if z_lp > 0.0002:
                    _, _, a_pure, z_pure, y_sh = solve_master(w_lp, f_lp, is_pure=True, max_as_rounds=10)
                    print(f"  ALT DUAL BARRIER at M={M}: z_pure={z_pure:+.6f}", flush=True)
                    if z_pure > 2e-5:
                        supp_idx = np.flatnonzero(y_sh > 1e-6)
                        np.savez_compressed(ALT / "alt_dual_barrier.npz", z_pure=np.array(z_pure), alpha=a_pure, y_sh=y_sh, supp_idx=supp_idx)
                        save_alt_state()
                        (ALT / "priority3_joint_solver_log.json").write_text(json.dumps(history, indent=2), encoding="utf-8")
                        return

            dl1 = float(np.sum(np.abs(w_lp - w_prev)))
            w_prev = w_lp; f_prev = f_lp; alpha_prev = a_lp
            f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_prev)
            seam_theta = blended_seam_int(alpha_prev)
            _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
            comb_rls = rsst8_rls_S + adj_rls
            cp5_live, m5g_live = cpp_cp5(comb_rls, SCALE_FIN)
            ws_in = (
                [(d, lk, q_crown(cnt, f_all_i)) for (d, lk), cnt in zip(wB_raw, wB_fcnt)]
                + [(8, list(lk), q_crown(combined_crown_cnt(8, list(lk)), f_all_i)) for lk in sorted(act_by_d[8])]
                + [(9, list(lk), 0) for lk in sorted(act_by_d[9])]
                + [(dh, list(lk), 0) for dh in range(10, 15) for lk in sorted(act_by_d[dh])]
            )
            all_op = cpp_eval_chunked(comb_rls, ws_in, max_wits=4 if last_open_w > 300 else 8, seam_theta=seam_theta)
            op_by_d_cnt = Counter()
            for d_u, _ in {(w["d"], tuple(w["link"])) for w in all_op}: op_by_d_cnt[d_u] += 1
            op_words_cnt = sum(op_by_d_cnt.values()); last_open_w = op_words_cnt
            op_by_d = defaultdict(list)
            for w in all_op: op_by_d[w["d"]].append(w)
            to_add = []
            for dd, lst in op_by_d.items():
                lst.sort(key=lambda x: -x["witness_q_with_seam"])
                to_add.extend(lst[:(4500 if dd <= 7 else 1000)])
            added = add_shells_batch(to_add, activate_per_word=2, max_activate=2200)

            nz_a = [(ep_data[i]["name"], round(float(alpha_prev[i]), 4)) for i in np.argsort(-alpha_prev) if alpha_prev[i] > 1e-3]
            rec = {
                "outer": outer, "it": it, "ns": len(shell_rows), "z_lp": round(z_lp, 6),
                "dl1": round(dl1, 2), "m5g": m5g_live / SCALE_FIN,
                "open_w": op_words_cnt, "by_d": {str(k): v for k, v in sorted(op_by_d_cnt.items())},
                "added": added, "nz_alpha": nz_a[:5], "wall_s": round(time.time() - t0, 1),
            }
            history.append(rec)
            print(f"  [ALT O{outer}.I{it:2d}] ns={len(shell_rows):6d} z={z_lp:+.5f} dl1={dl1:4.1f} m5g={m5g_live/SCALE_FIN:.6f} "
                  f"open_w={op_words_cnt:4d} {dict(sorted(op_by_d_cnt.items()))} +{added} alpha={nz_a[:3]} [{time.time()-t0:.1f}s]", flush=True)
            save_alt_state()

            if it % 2 == 0 or len(all_op) == 0:
                ws_d8 = [(8, w8_all[wi], q_crown(w8_fcnt[wi], f_all_i)) for wi in range(len(w8_all))]
                op_d8 = cpp_eval_chunked(comb_rls, ws_d8, max_wits=1)
                for w in op_d8: act_by_d[8].add(tuple(w["link"]))
                add8 = add_shells_batch(sorted(op_d8, key=lambda x: -x["witness_q_with_seam"])[:800], activate_per_word=1, max_activate=500)
                n_op9 = n_op10 = 0
                if 15 * m5g_live < 9 * SCALE_FIN:
                    wh_m = s2k.gen_words_from_cp5_shifted(cp5_live, m5g_live, SCALE_FIN, {9: 0, 10: 0})
                    op_d9 = cpp_eval_chunked(comb_rls, [(9, list(w), 0) for w in wh_m[9]], max_wits=1)
                    n_op9 = len(op_d9)
                    for w in op_d9: act_by_d[9].add(tuple(w["link"]))
                    add_shells_batch(sorted(op_d9, key=lambda x: -x["witness_q_with_seam"])[:600], activate_per_word=1, max_activate=400)
                    if len(wh_m[10]) <= 25000:
                        op_d10 = cpp_eval_chunked(comb_rls, [(10, list(w), 0) for w in wh_m[10]], max_wits=1)
                        n_op10 = len(op_d10)
                        for w in op_d10: act_by_d[10].add(tuple(w["link"]))
                        add_shells_batch(sorted(op_d10, key=lambda x: -x["witness_q_with_seam"])[:400], activate_per_word=1, max_activate=300)
                print(f"    [mid H]: d8={len(op_d8)} (+{add8}), d9={n_op9}, d10={n_op10}", flush=True)
                if len(all_op) == 0 and (len(op_d8) > 0 or n_op9 > 0 or n_op10 > 0 or 15 * m5g_live >= 9 * SCALE_FIN):
                    continue
            if len(all_op) == 0:
                break
            if added == 0:
                break

        # Full C++ node_cap=0 verification across d=5..14 + d>=15!
        f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_prev)
        seam_theta = blended_seam_int(alpha_prev)
        _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
        comb_rls = rsst8_rls_S + adj_rls
        cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
        words_hi = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
        op_g = []
        for lbl, ws_list in [
            ("d5", [(5, lk, q_crown(combined_crown_cnt(5, lk), f_all_i)) for _, lk in w5_all]),
            ("d6", [(6, lk, q_crown(combined_crown_cnt(6, lk), f_all_i)) for _, lk in w6_all]),
            ("d7", [(7, lk, q_crown(combined_crown_cnt(7, lk), f_all_i)) for _, lk in w7_all]),
            ("d8", [(8, w8_all[wi], q_crown(w8_fcnt[wi], f_all_i)) for wi in range(len(w8_all))]),
            ("d9", [(9, list(w), 0) for w in words_hi[9]]),
            ("d10", [(10, list(w), 0) for w in words_hi[10]]),
            ("d11", [(11, list(w), 0) for w in words_hi[11]]),
            ("d12", [(12, list(w), 0) for w in words_hi[12]]),
            ("d13", [(13, list(w), 0) for w in words_hi[13]]),
            ("d14", [(14, list(w), 0) for w in words_hi[14]]),
        ]:
            op_x = cpp_eval_chunked(comb_rls, ws_list, max_wits=1, seam_theta=seam_theta)
            op_g.extend(op_x)
            print(f"    FULL {lbl}: open={len({(w['d'], tuple(w['link'])) for w in op_x})}/{len(ws_list)}", flush=True)
        if not op_g and 15 * m5g_c < 9 * SCALE_FIN:
            cand_path = ALT / "candidate_global_solution.npz"
            np.savez_compressed(
                cand_path,
                w_loc=w_prev.astype(np.float64), active_ks=np.array(active_ks, dtype=np.int32),
                f8_int=np.array(f8_i, dtype=np.int64), f9_int=np.array(f9_i, dtype=np.int64), fb_int=np.array(fb_i, dtype=np.int64),
                alpha=alpha_prev.astype(np.float64),
                ep_names=np.array([ep["name"] for ep in ep_data]), ep_paths=np.array([ep["path"] for ep in ep_data]),
                raw_max_5g_int=np.array(m5g_c, dtype=np.int64),
            )
            print(f"*** EXPORTED GLOBAL CLOSURE CANDIDATE -> {cand_path} ***", flush=True)
            break
        for w in op_g:
            if w["d"] >= 8: act_by_d[w["d"]].add(tuple(w["link"]))
        add_shells_batch(sorted(op_g, key=lambda x: -x["witness_q_with_seam"])[:3000], activate_per_word=2, max_activate=2200)
        save_alt_state()

    (ALT / "priority3_joint_solver_log.json").write_text(json.dumps(history, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
