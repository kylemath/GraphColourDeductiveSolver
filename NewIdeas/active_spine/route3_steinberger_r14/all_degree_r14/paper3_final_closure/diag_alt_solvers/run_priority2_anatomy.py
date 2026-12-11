#!/usr/bin/env python3
"""
Track B Priority 2: Open-Word Anatomy, Dual Support Dissection, Basis Expressivity, & Track A EP Check.

Strictly read-only access to `paper3_v8_state.pkl` and `new_dw_eps/*.npz`.
Uses C++ `cpp_eval_words_per_shift` (enforces `node_cap = 0` Stage 2).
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
SCALE_FIN = 720_720
N_THREADS = 8


def main() -> None:
    t0 = time.time()
    with open(STATE_PKL, "rb") as f:
        st = pickle.load(f)
    shell_rows = st["shell_rows"]
    shell_fcnts = st["shell_fcnts"]
    shell_seams = [list(r) for r in st["shell_seams"]]
    shell_meta = st["shell_meta"]
    raw_shell_store = st["raw_shell_store"]
    w_prev = st["w_prev"].astype(np.float64)
    f_prev = st["f_prev"].astype(np.float64)
    alpha_prev = st["alpha_prev"].astype(np.float64)
    st_ep_names = list(st["ep_names"])
    ns = len(shell_rows)

    _, eks, fks, ep_data_all = load_tightened_eps()
    by_name = {ep["name"]: ep for ep in ep_data_all}
    for name in VETTED_TPL_NAMES:
        p = EXP / name
        if p.exists() and name not in by_name:
            by_name[name] = load_ep_from_npz(p, eks, fks)
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in by_name:
            by_name[p.name] = load_ep_from_npz(p, eks, fks)
    ep_data = [by_name[nm] for nm in st_ep_names]

    # Check any new Track A / v8 EPs in NEW_EPS not in st_ep_names
    extra_eps = []
    seen_ep = set(st_ep_names)
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in seen_ep:
            extra_eps.append(by_name[p.name])
            seen_ep.add(p.name)

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
    hb_w0_arr = np.array([float(x) for x in hb_w0], dtype=np.float64)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]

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

    # === PART A: C++ Evaluation (node_cap = 0) of current v8 (w_prev, f_prev, alpha_prev) ===
    print("\n=== PART A: C++ B&B EVALUATION (node_cap=0) OF CURRENT v8 STATE ===", flush=True)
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
        return f8 + f9 + fb

    def comb_cnt(d, lk):
        out = {}
        if d <= 8:
            for c_, m_ in corner_c6_ids_for_word(d, lk, c6_id).items(): out[c_] = out.get(c_, 0) + m_
        if d <= 7:
            for c_, m_ in corner_9bb_ids_for_word(d, lk, k9_id).items(): out[n_c8 + c_] = out.get(n_c8 + c_, 0) + m_
            for c_, m_ in corner_bbb_ids_for_word(d, lk, kb_id).items(): out[n_c8 + n_c9 + c_] = out.get(n_c8 + n_c9 + c_, 0) + m_
        return out

    f_all_i = quantize_crowns(f_prev)
    a_n = np.maximum(0.0, alpha_prev); a_n /= a_n.sum()
    be = sum(float(a_n[m]) * ep_data[m]["be"] for m in range(len(ep_data)))
    bf = sum(float(a_n[m]) * ep_data[m]["bf"] for m in range(len(ep_data)))
    tau = sum(float(a_n[m]) * ep_data[m]["tau"] for m in range(len(ep_data)))
    seam_theta = (
        {eks[i]: int(math.ceil(float(be[i]) * SCALE_FIN)) + 1 for i in range(len(eks))},
        {fks[i]: max(0, 2 * (int(math.ceil(float(bf[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))},
        [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau.tolist()],
    )
    _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
    comb_rls = rsst8_rls_S + adj_rls
    cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
    print(f"cp5(w_prev): raw_max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.6f}, d>=15 ub = {(6-15)+15*m5g_c/SCALE_FIN:+.5f}", flush=True)

    words_hi = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]

    def eval_chunked(ws, max_wits=1, use_seam=True):
        out = []
        for i in range(0, len(ws), 5000):
            op, _ = cpp_eval_words_per_shift(
                BANK_TXT, comb_rls, SCALE_FIN, ws[i:i + 5000],
                n_threads=N_THREADS, max_wits=max_wits,
                seam_theta=seam_theta if use_seam else None,
            )
            out.extend(op)
        return out

    open_summary = {}
    open_examples = {}
    for lbl, ws in [
        ("d5", [(5, lk, sum(m_ * f_all_i[c_] for c_, m_ in comb_cnt(5, lk).items())) for _, lk in w5_all]),
        ("d6", [(6, lk, sum(m_ * f_all_i[c_] for c_, m_ in comb_cnt(6, lk).items())) for _, lk in w6_all]),
        ("d7", [(7, lk, sum(m_ * f_all_i[c_] for c_, m_ in comb_cnt(7, lk).items())) for _, lk in w7_all]),
        ("d8", [(8, lk, sum(m_ * f_all_i[c_] for c_, m_ in comb_cnt(8, lk).items())) for lk in w8_all]),
        ("d9", [(9, list(w), 0) for w in words_hi[9]]),
        ("d10", [(10, list(w), 0) for w in words_hi[10]]),
        ("d11", [(11, list(w), 0) for w in words_hi[11]]),
        ("d12", [(12, list(w), 0) for w in words_hi[12]]),
        ("d13", [(13, list(w), 0) for w in words_hi[13]]),
        ("d14", [(14, list(w), 0) for w in words_hi[14]]),
    ]:
        op = eval_chunked(ws, max_wits=1, use_seam=True)
        uniq_w = {(w["d"], tuple(w["link"])) for w in op}
        qs = [w["witness_q_with_seam"] / SCALE_FIN for w in op]
        mx_q = max(qs, default=0.0)
        med_q = float(np.median(qs)) if qs else 0.0
        # Anatomy of open words
        vc_100 = sum(1 for w in op if any(100 <= k < 200 for k in w["witness_shell"]))
        vc_200 = sum(1 for w in op if any(k >= 200 for k in w["witness_shell"]))
        n_ic = sum(1 for w in op if any(w["link"][(i-1)%w["d"]] <= 7 and w["link"][i] <= 7 and w["link"][(i+1)%w["d"]] <= 7 for i in range(w["d"])))
        open_summary[lbl] = {
            "total_words": len(ws), "open_words": len(uniq_w),
            "max_q": mx_q, "median_q": med_q,
            "with_vc100": vc_100, "with_vc200": vc_200, "with_I_corner": n_ic,
        }
        op_sorted = sorted(op, key=lambda w: -w["witness_q_with_seam"])
        open_examples[lbl] = [
            {
                "d": w["d"], "link": w["link"], "q": round(w["witness_q_with_seam"] / SCALE_FIN, 6),
                "q_shift": round(w["q_shift"] / SCALE_FIN, 6),
                "shell": w["witness_shell"],
            }
            for w in op_sorted[:10]
        ]
        print(f"  {lbl:4s}: open={len(uniq_w):4d}/{len(ws):5d} max_q={mx_q:+.5f} med_q={med_q:+.5f} vc200={vc_200}/{len(op)}", flush=True)

    # Also test d5..d7 WITHOUT seam (`use_seam=False`) on open B-words to measure seam contribution!
    b_open_no_seam = {}
    for lbl, ws in [
        ("d5", [(5, lk, sum(m_ * f_all_i[c_] for c_, m_ in comb_cnt(5, lk).items())) for _, lk in w5_all]),
        ("d6", [(6, lk, sum(m_ * f_all_i[c_] for c_, m_ in comb_cnt(6, lk).items())) for _, lk in w6_all]),
        ("d7", [(7, lk, sum(m_ * f_all_i[c_] for c_, m_ in comb_cnt(7, lk).items())) for _, lk in w7_all]),
    ]:
        op0 = eval_chunked(ws, max_wits=1, use_seam=False)
        b_open_no_seam[lbl] = {"open_words": len({(w["d"], tuple(w["link"])) for w in op0}),
                               "max_q": max((w["witness_q_with_seam"] / SCALE_FIN for w in op0), default=0.0)}
    print(f"  B-words WITHOUT I-seam: {b_open_no_seam}", flush=True)

    # === PART B: Dissect v8_snap_dual_barrier.npz + Track A EP reduced-cost check ===
    print("\n=== PART B: DUAL BARRIER DISSECTION & TRACK A EP CHECK ===", flush=True)
    snap = np.load(ALT / "v8_snap_dual_barrier.npz")
    y_sh = snap["y_sh"]
    z_snap = float(snap["z_pure"])
    supp = snap["supp_idx"]
    ysum = float(y_sh[supp].sum())
    g_E = snap["g_E"]; g_F = snap["g_F"]; g_tau = snap["g_tau"]

    by_d_mass = Counter()
    by_d_cnt = Counter()
    by_word = defaultdict(float)
    by_ic_count = Counter()
    for ii in supp:
        yi = float(y_sh[int(ii)]) / ysum
        d_m, lk_m = shell_meta[int(ii)]
        by_d_mass[d_m] += yi
        by_d_cnt[d_m] += 1
        by_word[(d_m, tuple(lk_m))] += yi
        n_ic_w = sum(1 for i in range(d_m) if lk_m[(i-1)%d_m] <= 7 and lk_m[i] <= 7 and lk_m[(i+1)%d_m] <= 7)
        by_ic_count[(d_m, n_ic_w)] += yi

    print(f"  Dual barrier z_pure={z_snap:+.6f}, supp={len(supp)}, normalized by_d={ {d: round(v,4) for d,v in sorted(by_d_mass.items())} }", flush=True)
    print(f"  Dual support counts by_d={dict(sorted(by_d_cnt.items()))}", flush=True)
    top_words = sorted(by_word.items(), key=lambda kv: -kv[1])[:20]
    for (dw, lkw), mv in top_words[:12]:
        print(f"    y_mass={mv:.5f}  d={dw} link={list(lkw)}", flush=True)

    # Check reduced costs of ALL EPs in NEW_EPS (including any Track A EPs!)
    all_ep_dots = {}
    for p in sorted(NEW_EPS.glob("*.npz")):
        ep = load_ep_from_npz(p, eks, fks)
        dot_lin = float(g_E @ ep["be"] + g_F @ ep["bf"] + g_tau @ ep["tau"])
        # Also exact shell dot
        ep_wc = {}
        dot_sh = 0.0
        for ii in supp:
            yi = float(y_sh[int(ii)]) / ysum
            raw = raw_shell_store[int(ii)]
            d_r = int(raw["d"]); lk_r = list(raw["link"]); sh_r = raw["witness_shell"]
            if d_r <= 7 and max(lk_r) >= 8:
                wk = (d_r, tuple(lk_r))
                if wk not in ep_wc:
                    ep_wc[wk] = exact_seam_terms_for_word(d_r, lk_r, ep["be_lp"], ep["bf_lp"], ep["tau_lp"])
                dot_sh += yi * sum(ws for ws, cs in ep_wc[wk] if all(lo <= sh_r.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
        all_ep_dots[p.name] = {"dot_linear": dot_lin, "dot_int_shell": dot_sh}
    snap_dots = snap["ep_dots"]
    snap_names = [str(x) for x in snap["ep_names"].tolist()]
    best_base_dot = float(snap_dots.min())
    best_base_name = snap_names[int(np.argmin(snap_dots))]
    print(f"  Best M=39 EP on v8_snap: {best_base_name} dot={best_base_dot:+.6f}", flush=True)
    for nm, dd in all_ep_dots.items():
        print(f"    NEW_EPS/{nm}: dot_lin={dd['dot_linear']:+.6f} (RC={dd['dot_linear']-best_base_dot:+.6f}), dot_int={dd['dot_int_shell']:+.6f}", flush=True)

    report = {
        "open_summary_cpp_node_cap_0": open_summary,
        "open_examples": open_examples,
        "b_open_without_seam": b_open_no_seam,
        "dual_barrier_dissection": {
            "z_pure": z_snap,
            "supp_count": int(len(supp)),
            "by_d_mass": {str(k): float(v) for k, v in sorted(by_d_mass.items())},
            "by_d_cnt": {str(k): int(v) for k, v in sorted(by_d_cnt.items())},
            "by_ic_count": {f"d{d}_ic{ic}": float(v) for (d, ic), v in sorted(by_ic_count.items())},
            "top_20_words": [{"d": int(d), "link": list(lk), "y_mass": float(v)} for (d, lk), v in top_words],
        },
        "new_dw_eps_dots": all_ep_dots,
        "best_m39_ep": {"name": best_base_name, "dot": best_base_dot},
        "wall_seconds": round(time.time() - t0, 2),
    }
    (ALT / "priority2_anatomy_summary.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nDONE Priority 2 in {time.time()-t0:.1f}s -> {ALT / 'priority2_anatomy_summary.json'}", flush=True)


if __name__ == "__main__":
    main()
