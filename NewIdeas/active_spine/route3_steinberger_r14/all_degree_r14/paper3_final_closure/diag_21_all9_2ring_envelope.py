#!/usr/bin/env python3
"""
Diagnostic 21 (~2 min):
  BREAKTHROUGH INSIGHT from `diag_20` + inspecting `hb_w0`'s 48 `hits_9` rules:
    Why did `hb_w0` close 37,450 / 37,450 `d = 8..14` words with ZERO open in 15.7s,
    while `diag_20` (`C_tight9_5g_e5`) opened 45,622 / 47,141 (96.8%) of `d = 9..14` words?!

    BECAUSE in `hb_w0`, heavy `B -> 8, 9+` charge (0.30..0.60) is routed through 1-ring `B` rules
    with `sp[0]=5` / `sp[4]=5` (which are in the **2-ring of the `H` vertex!**).
    When the 2-ring of `H` is all `9`s (or all `8`s or all `7`s — ALWAYS irreducible!),
    those Class-C rules TURN OFF, leaving `M_all9[9] <= 0.20` on `(6,5,6)`, `<= 0.10` on `7`, `<= 0.00` on `(6,6,6)`!
    Whereas our LP had NO `M_all9` / `M_all7` envelope, so it dumped `0.50-0.60` onto Class-U rules
    that fire EVEN ON THE ALL-9 / ALL-7 2-RING SHELL!

  Here we:
    1. Build the EXACT `M_all(d2)` 3-gram upper bound for `d2 in (9, 8, 7)` (every 2-ring vertex of H has degree `d2`)
       for both `td = 8` and `td = 9`, print `hb_w0`'s exact values,
    2. Add `M_all9[td] <= M_all9_0[td] + eps` AND `M_all7[td] <= M_all7_0[td] + eps` (just 240 extra LP rows!),
    3. Solve `K = 8,657` (`K_t2 + 468 bb_hat5_only`, ZERO 6v7, ZERO H-t3!) on ALL 61,480 shells,
    4. Run exact 14-thread C++ `cpp_cp5` + `fast_hb_bnb` across `d8_ALL`, `d9`, `d10`, `d11..14`!
"""
from __future__ import annotations

from collections import Counter, defaultdict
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


def build_exact_const2r_3g_rows(td: int, d2: int, unit_rules: list[list], rsst8_plain: dict, tid_map: dict):
    """For EVERY canonical 3-gram `(p, c, q)` (`c <= 8`, `p <= q`) around a degree-`td` vertex `v`,
    compute the EXACT linear expression (with ZERO over-approximation!) of incoming charge to `v`
    along spoke `c` when EVERY 2-ring vertex of `v` has constant degree `d2` (e.g. `d2 = 9` or `7`)!
    Returns `rows`: list of `(tid, r8_const, {k: mult})` (one exact row per `(p, c, q)`).
    """
    rows = []
    # Pre-index unit_rules by nu (source degree) targeting td
    by_nu = defaultdict(list)
    for k, rls in enumerate(unit_rules):
        nu = rls[0][0]
        lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
        if lo <= td <= hi:
            by_nu[nu].append((k, rls))
    # Use a dummy link of length td with spoke 1 = c, neighbors p, q, rest = d2 (irrelevant since 1-ring of c only sees p, c, q, td!)
    # Wait: what about rules with sp[0]/sp[4] of c? Those ARE in the 2-ring of v (fit returns them in rs[1]!).
    # What about H23 rules with sp around v? Check fit(False, 1, rl) on link [p, c, q, d2, ...]!
    for (p, c, q), tid in tid_map.items():
        lk = [p, c, q] + [d2] * (td - 3)
        fit = gfp._make_sym_fitter(td, lk)
        r8_c = 0.0
        if c <= 7:
            for rl in rsst8_plain.get(c, ()):
                rf = fit(False, 1, rl)
                if rf is not None and all(lo <= d2 <= hi for _, (lo, hi) in rf[1]):
                    r8_c += rf[0] / 10.0
        rd = {}
        for k, rls in by_nu.get(c, ()):
            for rl in rls:
                rf = fit(False, 1, rl)
                if rf is not None and all(lo <= d2 <= hi for _, (lo, hi) in rf[1]):
                    rd[k] = rd.get(k, 0.0) + 1.0
        rows.append((tid, r8_c, rd))
    return rows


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

    # Pure K_nb (ZERO H23! ZERO 6v7! ZERO legacy RSST t3! ZERO H-t3!): 8,599 rules!
    is_bb_hat5_f = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3) & is_hat5_only_f
    active_ks = np.flatnonzero((np.arange(K_full) < K_base) & ((tier_f <= 2) | is_bb_hat5_f)).tolist()
    g2l = {k: i for i, k in enumerate(active_ks)}; K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]; loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]; loc_is_nu8 = is_nu8_f[active_ks]; loc_h9 = hits_9_f[active_ks]
    loc_hf = has_hf_f[active_ks]
    loc_broad = (hits_8_f | hits_9_f)[active_ks] & loc_hf & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) for k in active_ks], dtype=np.float64)

    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_basis, loc_units, rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    ek8, tg8, tid8_m, env8_rows = envs[8]
    ek9, tg9, tid9_m, env9_rows = envs[9]

    # Compute hb_w0's EXACT M0_total AND M0_const2r(d2 = 9, 8, 7, 6) for td=8 and td=9!
    M0_vec = {}
    M0_c2r = {}
    for td, tg_loc, tid_loc in ((8, tg8, tid8_m), (9, tg9, tid9_m)):
        ek_f, tg_f, tid_f, rows_f = build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain)
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        m0 = np.minimum(m0, CAP_5G if td == 9 else 10.0)
        M0_vec[td] = np.array([float(m0[tid_f[tg]]) for tg in tg_loc], dtype=np.float64)
        for d2 in (9, 8, 7, 6):
            r_f = build_exact_const2r_3g_rows(td, d2, unit_rules_full[:K_base], rsst8_plain, tid_f)
            vec_f = np.zeros(len(tg_f))
            for tid, r8_c, rd in r_f:
                vec_f[tid] = r8_c + sum(val * float(hb_w0[k]) for k, val in rd.items())
            M0_c2r[(td, d2)] = np.array([float(vec_f[tid_f[tg]]) for tg in tg_loc], dtype=np.float64)

    print("=== Pure hb_w0 EXACT 2-ring-constant incoming charge (td=9) ===")
    for i, tg in enumerate(tg9):
        if tg[1] <= 7 and tg[0] <= 7 and tg[2] <= 7:
            print(f"  {str(tg):10s}: M0_tot={M0_vec[9][i]:.2f} | d2=9:{M0_c2r[(9,9)][i]:.2f}  d2=8:{M0_c2r[(9,8)][i]:.2f}  d2=7:{M0_c2r[(9,7)][i]:.2f}  d2=6:{M0_c2r[(9,6)][i]:.2f}")

    # Build exact const2r rows on loc_units for d2 in (9, 8, 7, 6)!
    loc_c2r = {}
    for td, tid_m in ((8, tid8_m), (9, tid9_m)):
        for d2 in (9, 8, 7, 6):
            loc_c2r[(td, d2)] = build_exact_const2r_3g_rows(td, d2, loc_units, rsst8_plain, tid_m)

    # Compare diag16_e9_seed.npz against hb_w0's d2=9,7 values!
    sd16 = np.load(P3 / "diag16_e9_seed.npz")
    # Wait: diag16 had K=8,657 (with 58 H23), so skip loading it directly; just run LP!

    m8_b = M0_vec[8].copy()
    for i, tg in enumerate(tg8):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_b[i] = max(m8_b[i], 0.24)
    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    m9_tight = np.array([min(CAP_5G, max(float(M0_vec[9][i]), _tight9.get(tg, float(M0_vec[9][i]) + 0.02))) for i, tg in enumerate(tg9)])

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    out8_fixed_loc = [kl for kl in range(K) if loc_is_nu8[kl] and not loc_h9[kl] and not loc_hf[kl] and abs(loc_w0[kl]) > 1e-9]
    pat_min_slack = {}
    for lk in w8_all:
        inc = sum(float(m8_b[tid8_m[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        out_v = sum(float(loc_w0[k]) for k in out8_fixed_loc for i in range(8) for rl in loc_units[k] if fit(True, i, rl) is not None)
        q_stat = -2.0 + inc - out_v
        sl = (-q_stat - 0.002) if q_stat < -0.002 else 0.0
        c8_cnt = corner_c6_ids_for_word(8, lk, c6_id)
        if c8_cnt:
            sig = tuple(sorted(c8_cnt.items()))
            if sig not in pat_min_slack or sl < pat_min_slack[sig]: pat_min_slack[sig] = sl

    with open(EXP / "step2v_v4_state.pkl", "rb") as f: v4 = pickle.load(f)
    sh_rows_v4 = v4["shell_rows"]; sh_seams_v4 = np.array(v4["shell_seams"], dtype=np.float64); raw_v4 = v4["raw_shell_store"]
    n_sh = len(sh_rows_v4)
    def combined_crown_cnt(d, lk):
        cnt = Counter()
        for cid, m in corner_c6_ids_for_word(d, lk, c6_id).items(): cnt[cid] += m
        if d <= 7:
            for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): cnt[n_c8 + cid] += m
            for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): cnt[n_c8 + n_c9 + cid] += m
        return cnt
    fc_cache = {}
    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []; b0_sh = np.empty(n_sh)
    for j in range(n_sh):
        for kg, v in sh_rows_v4[j][0].items():
            kl = g2l.get(kg)
            if kl is not None: ix.append(kl); dt.append(v)
        ip.append(len(ix))
        raw = raw_v4[j]; key = (int(raw["d"]), tuple(int(x) for x in raw["link"]))
        if key not in fc_cache: fc_cache[key] = combined_crown_cnt(key[0], list(key[1]))
        for cid, mult in fc_cache[key].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_sh[j] = sh_rows_v4[j][1]
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(n_sh, K))
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(n_sh, n_f_tot))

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
    for sig, sl in pat_min_slack.items():
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(sl)
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)

    def solve_c2r(name: str, eps9: float, eps8: float, d2_list=(9, 8, 7), lam_e9: float = 4.0):
        print(f"\n=== {name} (eps9={eps9}, eps8={eps8}, d2={d2_list}) ===", flush=True)
        off_w = 0; off_al = K; off_z = K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8)
        off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
        off_e9 = off_m9 + len(tg9)
        off_f = off_e9 + len(tg9); off_tw = off_f + n_f_tot; off_tf = off_tw + K
        nvars = off_tf + n_f_tot
        c = np.zeros(nvars); c[off_z] = 10000.0
        c[off_e9:off_e9 + len(tg9)] = lam_e9
        c[off_tw:off_tw + K] = 0.01 * np.array([1.0, 2.0, 6.0, 25.0])[loc_tier]
        c[off_tf:off_tf + n_f_tot] = 0.01

        bnds = []
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_is_nu8[k] and not loc_h9[k]: bnds.append((w0, w0))
            elif loc_is_nu8[k] and loc_h9[k]: bnds.append((0.0, max(0.0, w0)))
            else: bnds.append((w0 - 1.8, min(w0, w0 + 1.8) if loc_broad[k] else (w0 + 1.8)))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_b[i])) for i in range(len(tg8))]
        bnds += [(0.0, None)] * len(ek9) + [(-2.0, float(m9_tight[i])) for i in range(len(tg9))]
        bnds += [(0.0, None)] * len(tg9)
        bnds += [(-0.4, 0.4)] * n_f_tot + [(0.0, None)] * (K + n_f_tot)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for ek_t, off_ut, off_mt, rows_t in ((ek8, off_u8, off_m8, env8_rows), (ek9, off_u9, off_m9, env9_rows)):
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        for tid in range(len(tg9)):
            ri.extend([rs, rs]); cj.extend([off_m9 + tid, off_e9 + tid]); vl.extend([1.0, -1.0]); rb.append(float(M0_vec[9][tid])); rs += 1
        # NEW: Exact constant-2-ring caps for d2 in d2_list!
        for td, eps_t in ((8, eps8), (9, eps9)):
            for d2 in d2_list:
                caps = M0_c2r[(td, d2)] + eps_t
                for tid, r8_c, rd in loc_c2r[(td, d2)]:
                    for k, val in rd.items():
                        ri.append(rs); cj.append(off_w + k); vl.append(val)
                    ri.append(rs); cj.append(off_z); vl.append(-1.0)
                    rb.append(float(caps[tid]) - r8_c); rs += 1
        idx_k = np.arange(K, dtype=np.int32); idx_f = np.arange(n_f_tot, dtype=np.int32)
        r0 = rs
        r_w = np.concatenate([np.repeat(r0 + idx_k, 2), np.repeat(r0 + K + idx_k, 2)])
        c_w = np.concatenate([np.column_stack([off_w + idx_k, off_tw + idx_k]).ravel(), np.column_stack([off_w + idx_k, off_tw + idx_k]).ravel()])
        v_w = np.concatenate([np.tile([1.0, -1.0], K), np.tile([-1.0, -1.0], K)])
        b_w = np.concatenate([loc_w0, -loc_w0])
        r1 = r0 + 2 * K
        r_f = np.concatenate([np.repeat(r1 + idx_f, 2), np.repeat(r1 + n_f_tot + idx_f, 2)])
        c_f = np.concatenate([np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel(), np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel()])
        v_f = np.concatenate([np.tile([1.0, -1.0], n_f_tot), np.tile([-1.0, -1.0], n_f_tot)])
        b_f = np.zeros(2 * n_f_tot); rs = r1 + 2 * n_f_tot
        A_core = csc_matrix((np.concatenate([np.array(vl), v_w, v_f]),
                             (np.concatenate([np.array(ri, dtype=np.int32), r_w, r_f]),
                              np.concatenate([np.array(cj, dtype=np.int32), c_w, c_f]))), shape=(rs, nvars))
        b_core = np.concatenate([np.array(rb), b_w, b_f])
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        marg = 0.00015
        act_sh = set(range(0, n_sh, max(1, n_sh // 6000)))
        act_fc = set(range(0, len(rb_fc), max(1, len(rb_fc) // 3000)))
        for rnd in range(9):
            tr = time.time()
            ia = np.array(sorted(act_sh), dtype=np.int32); ifc = np.array(sorted(act_fc), dtype=np.int32)
            Sa = S_all[ia].tocoo(); Fa = F_all[ia].tocoo(); sma = sh_seams_v4[ia]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(len(ia), -1.0)]),
                               (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(len(ia), dtype=np.int32)]),
                                np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(len(ia), off_z, dtype=np.int32)]))),
                              shape=(len(ia), nvars))
            FCa = FC_all[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"), b_ub=np.concatenate([-b0_sh[ia] - marg, b_fc_all[ifc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-5})
            if not res.success:
                res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"), b_ub=np.concatenate([-b0_sh[ia] - marg, b_fc_all[ifc], b_core]),
                              A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-5})
            assert res.success, res.message
            w_v = res.x[off_w:off_w + K]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum()
            f_v = res.x[off_f:off_f + n_f_tot]; z_v = float(res.x[off_z])
            e9_s = float(res.x[off_e9:off_e9 + len(tg9)].sum())
            v_sh = (S_all @ w_v + F_all @ f_v + b0_sh + sh_seams_v4 @ a_v - z_v) + marg
            v_fc = (FC_all @ f_v) - b_fc_all
            nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act_sh], dtype=np.int32)
            nfc = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
            print(f"  [{name}] r={rnd} na={len(ia)} nfc={len(ifc)} z={z_v:+.6f} e9={e9_s:.2f} |w|={np.abs(w_v).max():.2f} |f|={np.abs(f_v).max():.3f} +(sh={len(nsh)},fc={len(nfc)}) [{time.time()-tr:.1f}s]", flush=True)
            if z_v > 0.002 and rnd >= 2: break
            if len(nsh) == 0 and len(nfc) == 0: break
            if len(nsh) > 0: act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3500]].tolist())
            if len(nfc) > 0: act_fc.update(nfc[np.argsort(-v_fc[nfc])[:3000]].tolist())
            # Trim deeply slack fc rows!
            if len(act_fc) > 7000:
                ia_fc = np.array(sorted(act_fc), dtype=np.int32)
                keep_fc = ia_fc[v_fc[ia_fc] > -0.01]
                if len(keep_fc) >= 2500: act_fc = set(keep_fc.tolist())
        return w_v, f_v, a_v, z_v

    def eval_cpp(name, w_v, f_v):
        _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_v), SCALE_FIN)
        comb_rls = rsst8_rls_S + adj_rls
        cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
        wh_c = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
        print(f"=== C++ BENCHMARK [{name}] (rls={len(comb_rls)}, max_5g={m5g_c/SCALE_FIN:.6f}, d>=15 ub={(6-15)+15*m5g_c/SCALE_FIN:+.5f}) ===", flush=True)
        print(f"  cp5: { {d: len(wh_c[d]) for d in range(9, 15)} }", flush=True)
        for lbl_d, ws in [
            ("d8_ALL", [(8, lk, 0) for lk in w8_all]),
            ("d9",     [(9, list(w), 0) for w in wh_c[9]]),
            ("d10",    [(10, list(w), 0) for w in wh_c[10]]),
            ("d14",    [(14, list(w), 0) for w in wh_c[14]]),
        ]:
            tb = time.time()
            op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws, n_threads=14, max_wits=1)
            mx = max((x["witness_q_with_seam"] / SCALE_FIN for x in op), default=0.0)
            print(f"  {lbl_d:8s}: open={len(op):5d}/{len(ws):5d} max_q={mx:+.5f} [{time.time()-tb:.1f}s]", flush=True)

    # Test 1: EXACT hb_w0 const-2-ring caps for d2 in (9, 8, 7)!
    w1, f1, a1, z1 = solve_c2r("C2R_987_eps00", eps9=0.0, eps8=0.0, d2_list=(9, 8, 7))
    if z1 <= 0.00014:
        np.savez_compressed(P3 / "diag21_c2r987_eps00.npz", w=w1, f=f1, alpha=a1, z=z1)
        eval_cpp("C2R_987_eps00", w1, f1)
    else:
        # Test 2: slightly relaxed eps=0.02 on d2=(9,8,7) OR only d2=(9,8)!
        w2, f2, a2, z2 = solve_c2r("C2R_987_eps03", eps9=0.03, eps8=0.03, d2_list=(9, 8, 7))
        if z2 <= 0.00014:
            np.savez_compressed(P3 / "diag21_c2r987_eps03.npz", w=w2, f=f2, alpha=a2, z=z2)
            eval_cpp("C2R_987_eps03", w2, f2)
        else:
            w3, f3, a3, z3 = solve_c2r("C2R_98_eps00", eps9=0.0, eps8=0.0, d2_list=(9, 8))
            if z3 <= 0.00014:
                np.savez_compressed(P3 / "diag21_c2r98_eps00.npz", w=w3, f=f3, alpha=a3, z=z3)
                eval_cpp("C2R_98_eps00", w3, f3)
    print(f"\nDone diag_21 in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
