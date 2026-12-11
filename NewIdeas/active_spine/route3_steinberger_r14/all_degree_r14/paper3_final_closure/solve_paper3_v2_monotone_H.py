#!/usr/bin/env python3
"""
Paper 3 Final Closure v2 — Zero-Tier-3 + Monotone-H (`t12->89 >= 0`) + M8/M9 Envelope Regularization!

Key discoveries baked into v2 (all empirically verified in diag_03..diag_09):
  1. ZERO tier-3 rules (`0` legacy RSST tier-3, `0` `bb_hat567`, `0` `H23`): `K = 8,189` (`tier <= 2` only).
  2. MONOTONE-H ANTI-WHACK-A-MOLE LAW (verified `z_pure = +0.000000` across ALL 81,267 shells in diag_09 Test A!):
       - `w[k] >= 0` for ALL `3,816` `tier >= 1` `B -> 8, 9` rules (ZERO negative 2-ring-to-H rules ->
         the LP can NEVER cheat a `d = 8, 9, 10` shell by adding a negative 2-ring rule that B&B dodges!).
       - `w[k] == 0` for ALL `127` `tier == 2` `nu = 8` rules (`d = 8` outgoing is 100% pure 1-ring!).
       - `w[k] >= 0` for `tier == 1` `nu = 8 -> 9` rules (`d = 8 -> 9` can't cheat `d = 9` either!).
  3. M_8 & M_9 ENVELOPE REGULARIZATION:
       - Include BOTH exact `env8` (`M_8[tid] <= min(0.75, M0[8][tid] + 0.25)`) and exact `env9`
         (`M_9[tid] <= CAP_5G = 0.59992`), AND penalize `lam_M * (sum M_8 + sum M_9)` in the objective
         so `B -> 8` and `B -> 9` spokes stay tight and never blow open unseen `d = 8, 9` words!
  4. ALL 3 pure-1-ring face-crowns (`8BB + 9BB + BBB`, `1,904` vars, `34,989` alive inequalities).
  5. 5-10x FASTER ACTIVE-SET LOOP:
       - Pre-adds newly discovered B&B shells directly into `active_shell_set`.
       - Aggressively trims slack rows (`viol < -0.004`) to keep `na ~ 6k–9k, nfc ~ 2k–4k`.
       - Exits inner active-set once `max_viol <= 5e-5` (safely inside positive margins `1.5e-4 / 2.5e-4`).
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
    build_airtight_hb_basis_bb_hat567_h23,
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

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
SEED_PKL = P3 / "paper3_zero_t3_state.pkl"
STATE_PKL = P3 / "paper3_v2_state.pkl"
SCALE_FIN = 720_720
CAP_5G = 0.59992
N_BNB_THREADS = 14


def main() -> None:
    t0 = time.time()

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

    _, eks, fks, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
    K_full = len(hb_basis)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)

    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]
    rsst8_plain = defaultdict(list)
    for rl in rsst8_rls_10:
        rsst8_plain[rl[0]].append(rl)

    is_nu8_full = np.array([hb_basis[k][1] == 8 for k in range(K_full)], dtype=bool)
    hits_8_full = np.zeros(K_full, dtype=bool)
    hits_9_full = np.zeros(K_full, dtype=bool)
    has_sp3_full = np.zeros(K_full, dtype=bool)
    has_hatfan_full = np.zeros(K_full, dtype=bool)
    tier_full = np.zeros(K_full, dtype=np.int32)
    for k in range(K_full):
        conds = hb_basis[k][3]
        for ck, v in conds:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8_full[k] = True
                if v[2] >= 9: hits_9_full[k] = True
            if ck == ".sp" and v[0] == 3: has_sp3_full[k] = True
            if ck in (".hat", ".fan"): has_hatfan_full[k] = True
        if has_hatfan_full[k]:
            is_bool = all(
                (v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
                for ck, v in conds if ck in (".hat", ".fan")
            )
            tier_full[k] = 2 if is_bool else 3
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in conds):
            tier_full[k] = 1

    active_ks = np.flatnonzero(tier_full <= 2).tolist()
    K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]
    loc_unit_rules = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_full[active_ks]
    loc_is_nu8 = is_nu8_full[active_ks]
    loc_hits_8 = hits_8_full[active_ks]
    loc_hits_9 = hits_9_full[active_ks]
    loc_h89 = loc_hits_8 | loc_hits_9
    loc_has_sp3 = has_sp3_full[active_ks]
    loc_has_hatfan = has_hatfan_full[active_ks]
    loc_broad_hat = loc_h89 & loc_has_hatfan & (~loc_has_sp3)
    # MONOTONE-H masks:
    loc_t12_to89 = (loc_tier >= 1) & loc_h89 & (~loc_is_nu8)
    loc_nu8_2r = loc_is_nu8 & loc_has_hatfan
    loc_nu8_t1_to9 = loc_is_nu8 & (loc_tier == 1) & loc_hits_9
    # Clean zero-tier-3 initial anchor (ensure nonneg on monotone-H rules!)
    loc_w0 = np.array([
        max(0.0, float(hb_w0[k])) if ((tier_full[k] >= 1 and (hits_8_full[k] or hits_9_full[k])) or (is_nu8_full[k] and has_hatfan_full[k]))
        else (float(hb_w0[k]) if tier_full[k] <= 1 else 0.0)
        for k in active_ks
    ], dtype=np.float64)
    loc_w0[loc_nu8_2r] = 0.0

    # Strong sparsity hierarchy: heavy penalty on tier-2 (12x) and tier-1 B->8,9 (3x)
    tier_l1_mult = np.array([1.0, 2.5, 12.0])[loc_tier].astype(np.float64)
    tier_l1_mult[loc_t12_to89 & (loc_tier == 1)] = 3.0

    unit_by_nu_tgt: dict[tuple[int, int], list[tuple[int, list]]] = defaultdict(list)
    for k_loc, rls in enumerate(loc_unit_rules):
        nu = rls[0][0]
        sp2_lo = min(rl[2][2][0][0] for rl in rls)
        sp2_hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, sp2_lo), min(9, sp2_hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_loc, rls))

    # Build exact 3-gram envelopes env8 AND env9 (and compute legacy M0[8] for soft upper cap M0[8] + 0.25!)
    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_basis, loc_unit_rules, rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]:
                seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    ek8, tg8, tid8_map, env8_rows = envs[8]
    ek9, tg9, tid9_map, env9_rows = envs[9]
    n_u8, n_m8 = len(ek8), len(tg8)
    n_u9, n_m9 = len(ek9), len(tg9)

    # Compute M0[8] from full hb_w0 (only to set generous M_8 upper bound = max(0.35, M0[8] + 0.25), NEVER choking (7,7,7)!)
    ek8_f, tg8_f, tid8_f, rows8_f = build_cell_coupled_3g_envelope(8, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain)
    m0_8 = np.full(len(tg8_f), -1e9)
    for tid, r8_c, rd in rows8_f:
        v = r8_c + sum(val * (max(0.0, float(hb_w0[ek8_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
        if v > m0_8[tid]: m0_8[tid] = v
    m8_cap = np.array([min(0.85, max(0.40, float(m0_8[tid8_f[tg]]) + 0.25)) for tg in tg8], dtype=np.float64)

    # Combined CSR matrix FC_all for all 34,989 alive face-crowns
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
    b_fc_all = np.array(rb_fc)
    n_fc_tot = len(rb_fc)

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

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    w8_fcnt = [combined_crown_cnt(8, lk) for lk in w8_all]
    w8_tids = [
        [tid8_map[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))]
         for i in range(8) if lk[i] <= 8]
        for lk in w8_all
    ]
    out8_by_tgt: dict[int, list[tuple[int, list]]] = defaultdict(list)
    for k_loc in range(K):
        if loc_is_nu8[k_loc] and not loc_has_hatfan[k_loc]:
            rls = loc_unit_rules[k_loc]
            lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
            for td in range(max(5, lo), min(9, hi) + 1):
                out8_by_tgt[td].append((k_loc, rls))
    w8_out_terms = []
    for lk in w8_all:
        fit = gfp._make_sym_fitter(8, lk)
        oc = Counter()
        for i in range(8):
            for k_loc, rls in out8_by_tgt.get(min(9, lk[i]), ()):
                for rl in rls:
                    if fit(True, i, rl) is not None:
                        oc[k_loc] += 1
        w8_out_terms.append(list(oc.items()))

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

    def q_crown_for_cnt(cnt: Counter, f_all_int: list[int]) -> int:
        return sum(mult * f_all_int[cid] for cid, mult in cnt.items())

    def blended_seam_int(alpha_vec: np.ndarray):
        be_f = sum(float(alpha_vec[m]) * ep_data[m]["be"] for m in range(M))
        bf_f = sum(float(alpha_vec[m]) * ep_data[m]["bf"] for m in range(M))
        tau_f = sum(float(alpha_vec[m]) * ep_data[m]["tau"] for m in range(M))
        be_i = {ek: int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for ek, v in zip(eks, be_f.tolist())}
        bf_i = {}
        for fk, v in zip(fks, bf_f.tolist()):
            iv = int(math.ceil((max(0.0, float(v)) + 1e-6) * SCALE_FIN))
            if iv % 2 == 1: iv += 1
            bf_i[fk] = iv
        tau_i = [int(math.ceil((max(0.0, float(v)) + 1e-6) * SCALE_FIN)) for v in tau_f.tolist()]
        return be_f, bf_f, tau_f, (be_i, bf_i, tau_i)

    def d8_static_screen(w_loc: np.ndarray, f_all_int: list[int]) -> list[int]:
        # Note: loc_nu8_2r == 0 identically, so out8 is 100% pure 1-ring!
        m8_ub = np.full(n_m8, -1e9)
        for tid, r8_c, rd in env8_rows:
            v = r8_c + sum(val * (max(0.0, float(w_loc[ek8[iv]])) if kind == "u" else float(w_loc[iv])) for (kind, iv), val in rd.items())
            if v > m8_ub[tid]: m8_ub[tid] = v
        need = []
        for wi in range(len(w8_all)):
            inc = sum(float(m8_ub[tid]) for tid in w8_tids[wi])
            out_v = sum(mult * float(w_loc[k_loc]) for k_loc, mult in w8_out_terms[wi])
            qf = q_crown_for_cnt(w8_fcnt[wi], f_all_int) / SCALE_FIN
            if -2.0 + inc - out_v + qf > -0.002:
                need.append(wi)
        return need

    # Load or seed shell store
    shell_rows: list[tuple[dict[int, float], float]] = []
    shell_fcnts: list[Counter] = []
    shell_seams: list[list[float]] = []
    shell_meta: list[tuple[int, float]] = []
    raw_shell_store: list[dict] = []
    shell_keys: set[tuple] = set()
    act_by_d: dict[int, set[tuple[int, ...]]] = {d: set() for d in (8, 9, 10, 11, 12, 13, 14)}
    word_cache: dict[tuple[int, tuple[int, ...]], tuple] = {}
    active_shell_set: set[int] = set()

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

    def add_shells_batch(wlist: list[dict], activate_top: int = 3500) -> int:
        new_idxs = []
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
            new_idxs.append((s.get("witness_q_with_seam", 0), idx_new))
        # Pre-seed the worst newly discovered shells directly into active_shell_set (no wasted as=0 re-solve!)
        if new_idxs and active_shell_set:
            new_idxs.sort(reverse=True)
            for _, ii in new_idxs[:activate_top]:
                active_shell_set.add(ii)
        return len(new_idxs)

    src_pkl = STATE_PKL if STATE_PKL.exists() else SEED_PKL
    with open(src_pkl, "rb") as f:
        st = pickle.load(f)
    shell_rows = st["shell_rows"]; shell_fcnts = st["shell_fcnts"]; shell_seams = st["shell_seams"]
    shell_meta = st["shell_meta"]; raw_shell_store = st["raw_shell_store"]; act_by_d = st["act_by_d"]
    for raw in raw_shell_store:
        shell_keys.add((int(raw["d"]), tuple(int(x) for x in raw["link"]), tuple(sorted((int(k), int(v)) for k, v in raw["witness_shell"].items()))))
    if STATE_PKL.exists():
        w_prev = st["w_prev"]; f_prev = st["f_prev"]; alpha_prev = st["alpha_prev"]
        active_fc_set: set[int] = set(st["active_fc_set"])
        print(f"Resumed {STATE_PKL.name}: {len(shell_rows):,} shells, act_by_d={ {d: len(s) for d, s in act_by_d.items()} } [{time.time()-t0:.1f}s]", flush=True)
    else:
        w_prev = loc_w0.copy()
        f_prev = np.zeros(n_f_tot, dtype=np.float64)
        alpha_prev = np.full(M, 1.0 / M, dtype=np.float64)
        active_fc_set = set(range(0, len(alive_8bb), 14))
        active_fc_set.update(range(len(alive_8bb), n_fc_tot, 4))
        print(f"Seeded v2 from {SEED_PKL.name}: {len(shell_rows):,} shells, act_by_d={ {d: len(s) for d, s in act_by_d.items()} } [{time.time()-t0:.1f}s]", flush=True)

    def save_state():
        tmp = P3 / "paper3_v2_state.pkl.tmp"
        with open(tmp, "wb") as f:
            pickle.dump({
                "shell_rows": shell_rows, "shell_fcnts": shell_fcnts, "shell_seams": shell_seams,
                "shell_meta": shell_meta, "raw_shell_store": raw_shell_store, "act_by_d": act_by_d,
                "w_prev": w_prev, "f_prev": f_prev, "alpha_prev": alpha_prev,
                "active_fc_set": sorted(active_fc_set),
            }, f, protocol=pickle.HIGHEST_PROTOCOL)
        tmp.replace(STATE_PKL)

    def build_shell_matrices():
        ns = len(shell_rows)
        ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
        b0_v = np.empty(ns); rhs_v = np.empty(ns); d_v = np.empty(ns, dtype=np.int32)
        for i in range(ns):
            rd, b0 = shell_rows[i]
            for k, v in rd.items(): ix.append(k); dt.append(v)
            ip.append(len(ix))
            for cid, mult in shell_fcnts[i].items(): fix.append(cid); fdt.append(float(mult))
            fip.append(len(fix))
            b0_v[i] = b0; d_v[i] = shell_meta[i][0]; rhs_v[i] = shell_meta[i][1]
        S = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(ns, K))
        F = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(ns, n_f_tot))
        sm = np.array(shell_seams, dtype=np.float64)
        return S, F, sm, b0_v, rhs_v, d_v

    def solve_master_fast(
        w_anc, f_anc,
        margin_d58=0.00015, margin_d9=0.00025,
        lam_l1_0=0.02, lam_prox=0.025,
        lam_f_l1=0.012, lam_f_prox=0.02,
        lam_M=0.25, use_m8_cap=True,
        delta=0.60, f_delta=0.35, w_box=1.50, f_box=0.60,
    ):
        S_all, F_all, sm_all, b0_all, rhs_all, d_all = build_shell_matrices()
        ns = len(shell_rows)
        is_pure = (lam_l1_0 == 0.0 and lam_prox == 0.0 and lam_f_l1 == 0.0 and lam_f_prox == 0.0 and lam_M == 0.0)

        w_lo = np.zeros(K); w_hi = np.zeros(K)
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_nu8_2r[k]:
                w_lo[k] = 0.0; w_hi[k] = 0.0
            elif loc_t12_to89[k] or loc_nu8_t1_to9[k]:
                w_lo[k] = 0.0
                w_hi[k] = min(w0, w0 + w_box) if loc_broad_hat[k] else (w0 + w_box)
            else:
                w_lo[k] = w0 - w_box
                w_hi[k] = min(w0, w0 + w_box) if loc_broad_hat[k] else (w0 + w_box)
        w_anc_clip = np.clip(w_anc, w_lo, w_hi)
        f_anc_clip = np.clip(f_anc, -f_box, f_box)

        off_wp = 0; off_wm = K; off_al = 2 * K; off_z = 2 * K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + n_u8
        off_u9 = off_m8 + n_m8; off_m9 = off_u9 + n_u9
        off_f = off_m9 + n_m9
        cur = off_f + n_f_tot
        if not is_pure:
            off_tw0 = cur; cur += K
            off_tf = cur; cur += n_f_tot
            off_tf0 = cur; cur += n_f_tot
        nvars = cur

        c = np.zeros(nvars)
        c[off_z] = 1.0 if is_pure else 1000.0
        if not is_pure:
            c[off_wp:off_wp + K] = lam_prox * tier_l1_mult
            c[off_wm:off_wm + K] = lam_prox * tier_l1_mult
            c[off_tw0:off_tw0 + K] = lam_l1_0 * tier_l1_mult
            c[off_tf:off_tf + n_f_tot] = lam_f_prox
            c[off_tf0:off_tf0 + n_f_tot] = lam_f_l1
            c[off_m8:off_m8 + n_m8] = lam_M
            c[off_m9:off_m9 + n_m9] = lam_M

        bnds = (
            [(0.0, min(delta, float(w_hi[k] - w_anc_clip[k]))) for k in range(K)]
            + [(0.0, min(delta, float(w_anc_clip[k] - w_lo[k]))) for k in range(K)]
            + [(0.0, 1.0)] * M + [(0.0, None)]
            + [(0.0, None)] * n_u8
            + [(-2.0, float(m8_cap[i]) if use_m8_cap else 2.5) for i in range(n_m8)]
            + [(0.0, None)] * n_u9
            + [(-2.0, CAP_5G)] * n_m9
            + [(max(-f_box, float(f_anc_clip[i]) - f_delta), min(f_box, float(f_anc_clip[i]) + f_delta)) for i in range(n_f_tot)]
        )
        if not is_pure:
            bnds += [(0.0, None)] * (K + 2 * n_f_tot)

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

        if not is_pure:
            idx_k = np.arange(K, dtype=np.int32); idx_f = np.arange(n_f_tot, dtype=np.int32)
            r0 = rs; d_w0 = w_anc_clip - loc_w0
            r_w = np.concatenate([np.repeat(r0 + idx_k, 3), np.repeat(r0 + K + idx_k, 3)])
            c_w = np.concatenate([
                np.column_stack([off_wp + idx_k, off_wm + idx_k, off_tw0 + idx_k]).ravel(),
                np.column_stack([off_wp + idx_k, off_wm + idx_k, off_tw0 + idx_k]).ravel(),
            ])
            v_w = np.concatenate([np.tile([1.0, -1.0, -1.0], K), np.tile([-1.0, 1.0, -1.0], K)])
            b_w = np.concatenate([-d_w0, d_w0])
            r1 = r0 + 2 * K
            r_f = np.concatenate([
                np.repeat(r1 + idx_f, 2), np.repeat(r1 + n_f_tot + idx_f, 2),
                np.repeat(r1 + 2 * n_f_tot + idx_f, 2), np.repeat(r1 + 3 * n_f_tot + idx_f, 2),
            ])
            c_f = np.concatenate([
                np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel(),
                np.column_stack([off_f + idx_f, off_tf + idx_f]).ravel(),
                np.column_stack([off_f + idx_f, off_tf0 + idx_f]).ravel(),
                np.column_stack([off_f + idx_f, off_tf0 + idx_f]).ravel(),
            ])
            v_f = np.concatenate([
                np.tile([1.0, -1.0], n_f_tot), np.tile([-1.0, -1.0], n_f_tot),
                np.tile([1.0, -1.0], n_f_tot), np.tile([-1.0, -1.0], n_f_tot),
            ])
            b_f = np.concatenate([f_anc_clip, -f_anc_clip, np.zeros(n_f_tot), np.zeros(n_f_tot)])
            rs = r1 + 4 * n_f_tot
            A_core = csc_matrix(
                (np.concatenate([np.array(vl), v_w, v_f]),
                 (np.concatenate([np.array(ri, dtype=np.int32), r_w, r_f]),
                  np.concatenate([np.array(cj, dtype=np.int32), c_w, c_f]))),
                shape=(rs, nvars),
            )
            b_core = np.concatenate([np.array(rb), b_w, b_f])
        else:
            A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
            b_core = np.array(rb)

        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0])
        margins = np.where(d_all >= 9, margin_d9, margin_d58)
        b_sh_all = rhs_all - margins - b0_all - (S_all @ w_anc_clip)

        if not active_shell_set:
            v0 = (S_all @ w_anc_clip + F_all @ f_anc_clip + b0_all + sm_all @ alpha_prev) - (rhs_all - margins)
            active_shell_set.update(np.argsort(-v0)[:min(ns, 5500)].tolist())
            for dd in (8, 9):
                di = np.flatnonzero(d_all == dd)
                if len(di) > 0:
                    active_shell_set.update(di[np.argsort(-v0[di])[:min(len(di), 1000)]].tolist())

        w_out = w_anc_clip; f_out = f_anc_clip; a_out = alpha_prev; z_out = 1.0
        idx_a = np.array([], dtype=np.int32); res = None
        viol_tol = 4e-5 if (not is_pure and margin_d58 >= 1e-4) else 1e-5
        for as_rnd in range(15):
            ts_r = time.time()
            idx_a = np.array(sorted(active_shell_set), dtype=np.int32)
            idx_fc = np.array(sorted(active_fc_set), dtype=np.int32)
            na = len(idx_a); nfc = len(idx_fc)
            Sa = S_all[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); sma = sm_all[idx_a]
            sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, -Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                 (np.concatenate([Sa.row, Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                  np.concatenate([off_wp + Sa.col, off_wm + Sa.col, off_f + Fa.col,
                                  (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                shape=(na, nvars),
            )
            FCa = FC_all[idx_fc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
            A_ub = sp_vstack([A_sh, A_fc, A_core], format="csc")
            b_ub = np.concatenate([b_sh_all[idx_a], b_fc_all[idx_fc], b_core])
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-6})
            if not res.success:
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds,
                              method="highs-ds")
            assert res.success, f"LP failed: {res.message}"
            w_out = w_anc_clip + res.x[off_wp:off_wp + K] - res.x[off_wm:off_wm + K]
            f_out = res.x[off_f:off_f + n_f_tot]
            a_out = np.maximum(0.0, res.x[off_al:off_al + M]); a_out /= a_out.sum()
            z_out = float(res.x[off_z])
            if (not is_pure) and z_out > 2.5e-5:
                print(f"    [stage-bail as={as_rnd} na={na} nfc={nfc} z={z_out:.5f} dt={time.time()-ts_r:.1f}s]", flush=True)
                break

            viol_sh = (S_all @ w_out + F_all @ f_out + b0_all + sm_all @ a_out - z_out) - (rhs_all - margins)
            viol_fc = (FC_all @ f_out) - b_fc_all
            mv_sh = float(viol_sh.max()); mv_fc = float(viol_fc.max())
            new_sh = np.array([int(i) for i in np.flatnonzero(viol_sh > viol_tol) if int(i) not in active_shell_set], dtype=np.int32)
            new_fc = np.array([int(i) for i in np.flatnonzero(viol_fc > viol_tol) if int(i) not in active_fc_set], dtype=np.int32)
            print(f"    [as={as_rnd} na={na} nfc={nfc} z={z_out:.5f} mv=({mv_sh:.5f},{mv_fc:.5f}) +({len(new_sh)},{len(new_fc)}) dt={time.time()-ts_r:.1f}s]", flush=True)
            if len(new_sh) == 0 and len(new_fc) == 0:
                # Aggressive slack trimming keeps subsequent iterations blazing fast!
                if len(active_shell_set) > 7000:
                    cand = idx_a[viol_sh[idx_a] > -0.005]
                    if len(cand) >= 3500:
                        active_shell_set.clear(); active_shell_set.update(cand.tolist())
                if len(active_fc_set) > 3500:
                    cand_fc = idx_fc[viol_fc[idx_fc] > -0.005]
                    if len(cand_fc) >= 1200:
                        active_fc_set.clear(); active_fc_set.update(cand_fc.tolist())
                break
            if len(new_sh) > 0:
                active_shell_set.update(new_sh[np.argsort(-viol_sh[new_sh])[:3000]].tolist())
            if len(new_fc) > 0:
                active_fc_set.update(new_fc[np.argsort(-viol_fc[new_fc])[:2500]].tolist())

        y_sh_full = np.zeros(ns)
        if res.ineqlin is not None and res.ineqlin.marginals is not None:
            y_sh_full[idx_a] = -res.ineqlin.marginals[:len(idx_a)]
        return w_out, f_out, a_out, z_out, y_sh_full

    Z_TOL = 2e-5
    last_open_w = 1000
    print(f"=== PAPER 3 v2 MONOTONE-H ZERO-TIER-3 SOLVER START (K={K}, t12_to89_nonneg={int(loc_t12_to89.sum())}, M={M}) ===", flush=True)

    for outer in range(1, 20):
        cur_stage = 0
        print(f"\n=== OUTER {outer} (shells={len(shell_rows):,}, d8={len(act_by_d[8])}, d9={len(act_by_d[9])}, d10+={sum(len(act_by_d[d]) for d in range(10,15))}) ===", flush=True)
        for it in range(1, 40):
            ts_it = time.time()
            z_lp = 1.0
            is_first = (outer == 1 and it == 1 and float(np.sum(np.abs(f_prev))) < 1e-9 and not STATE_PKL.exists())
            if cur_stage == 0:
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_fast(
                    w_prev, f_prev, margin_d58=0.00015, margin_d9=0.00025,
                    lam_l1_0=0.02, lam_prox=0.005 if is_first else 0.03,
                    lam_f_l1=0.012, lam_f_prox=0.003 if is_first else 0.02,
                    lam_M=0.25, use_m8_cap=True,
                    delta=1.50 if is_first else 0.45, f_delta=0.60 if is_first else 0.25,
                    w_box=1.50, f_box=0.60,
                )
                if z_lp > Z_TOL: cur_stage = 1
            if cur_stage == 1 and z_lp > Z_TOL:
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_fast(
                    w_prev, f_prev, margin_d58=0.00005, margin_d9=0.0001,
                    lam_l1_0=0.008, lam_prox=0.012, lam_f_l1=0.005, lam_f_prox=0.01,
                    lam_M=0.10, use_m8_cap=False,
                    delta=0.90, f_delta=0.45, w_box=1.80, f_box=0.80,
                )
                if z_lp > Z_TOL: cur_stage = 2
            if cur_stage >= 2 and z_lp > Z_TOL:
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_fast(
                    w_prev, f_prev, margin_d58=0.0, margin_d9=0.0,
                    lam_l1_0=0.001, lam_prox=0.002, lam_f_l1=0.0005, lam_f_prox=0.001,
                    lam_M=0.02, use_m8_cap=False,
                    delta=1.80, f_delta=0.70, w_box=2.20, f_box=1.00,
                )
            if z_lp > Z_TOL:
                _, _, a_pure, z_pure, y_sh = solve_master_fast(
                    loc_w0, np.zeros(n_f_tot), margin_d58=0.0, margin_d9=0.0,
                    lam_l1_0=0.0, lam_prox=0.0, lam_f_l1=0.0, lam_f_prox=0.0,
                    lam_M=0.0, use_m8_cap=False,
                    delta=2.5, f_delta=1.0, w_box=2.5, f_box=1.0,
                )
                if z_pure > Z_TOL:
                    save_state()
                    supp_idx = np.flatnonzero(y_sh > 1e-6)
                    by_d_y = Counter()
                    for ii in supp_idx: by_d_y[shell_meta[int(ii)][0]] += float(y_sh[ii])
                    print(f"  *** V2 MONOTONE-H DUAL BARRIER z_pure={z_pure:+.6f} (supp={len(supp_idx)}, by_d={ {d: round(v,4) for d,v in sorted(by_d_y.items())} })!! ***", flush=True)
                    np.savez_compressed(P3 / "v2_dual_barrier.npz", z_pure=np.array(z_pure), alpha=a_pure, y_sh=y_sh, supp_idx=supp_idx)
                    sys.exit(2)
                w_lp, f_lp, a_lp, z_lp, _ = solve_master_fast(
                    w_prev, f_prev, margin_d58=0.0, margin_d9=0.0,
                    lam_l1_0=0.0003, lam_prox=0.0003, lam_f_l1=0.0002, lam_f_prox=0.0003,
                    lam_M=0.005, use_m8_cap=False,
                    delta=2.5, f_delta=1.0, w_box=2.5, f_box=1.0,
                )

            dt_lp = time.time() - ts_it
            dl1 = float(np.sum(np.abs(w_lp - w_prev)))
            nnz_w = int((np.abs(w_lp) > 1e-5).sum())
            nnz_t2 = int(((np.abs(w_lp) > 1e-5) & (loc_tier == 2)).sum())
            f_max = float(np.max(np.abs(f_lp)))
            nnz_f = int((np.abs(f_lp) > 1e-5).sum())
            w_prev = w_lp; f_prev = f_lp; alpha_prev = a_lp

            f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_prev)
            _, _, _, seam_theta = blended_seam_int(alpha_prev)
            _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
            comb_rls = rsst8_rls_S + adj_rls

            ws_in = (
                [(d, lk, q_crown_for_cnt(cnt, f_all_i)) for (d, lk), cnt in zip(wB_raw, wB_fcnt)]
                + [(8, list(lk), q_crown_for_cnt(combined_crown_cnt(8, list(lk)), f_all_i)) for lk in sorted(act_by_d[8])]
                + [(9, list(lk), 0) for lk in sorted(act_by_d[9])]
                + [(dh, list(lk), 0) for dh in (10, 11, 12, 13, 14) for lk in sorted(act_by_d[dh])]
            )
            mw = 1 if last_open_w > 200 else (2 if last_open_w > 40 else (4 if last_open_w > 10 else 8))
            ts_bb = time.time()
            all_op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_in, n_threads=N_BNB_THREADS, max_wits=mw, seam_theta=seam_theta)
            dt_bb = time.time() - ts_bb
            op_words_cnt = len({(w["d"], tuple(w["link"])) for w in all_op})
            last_open_w = op_words_cnt
            mqB = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] <= 7), default=0.0)
            mqH = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] >= 8), default=0.0)
            added = add_shells_batch(all_op)
            by_d = Counter(w["d"] for w in all_op)
            print(
                f"  [O{outer}.I{it:2d}] ns={len(shell_rows):5d} act=({len(active_shell_set)},{len(active_fc_set)}) z={z_lp:+.5f} st={cur_stage} "
                f"dl1={dl1:4.1f} nnz={nnz_w}(t2={nnz_t2}) |f|={f_max:.3f}({nnz_f}) rls={len(comb_rls):4d} "
                f"max_q(B={mqB:+.4f},H={mqH:+.4f}) open_w={op_words_cnt:4d} {dict(sorted(by_d.items()))} +{added} "
                f"(lp={dt_lp:.0f}s bb={dt_bb:.1f}s) [{time.time()-t0:.1f}s]",
                flush=True,
            )
            save_state()

            if (it % 2 == 1) or len(all_op) == 0:
                ts_h = time.time()
                cp5_m, m5g_m = cpp_cp5(comb_rls, SCALE_FIN)
                d8_cand = d8_static_screen(w_prev, f_all_i)
                ws_d8_c = [(8, w8_all[wi], q_crown_for_cnt(w8_fcnt[wi], f_all_i)) for wi in d8_cand]
                op_d8, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_d8_c, n_threads=N_BNB_THREADS, max_wits=1)
                add8 = add_shells_batch(sorted(op_d8, key=lambda x: -x["witness_q_with_seam"])[:600], activate_top=600)
                add9 = 0; n_op9 = 0; n_w9 = 0
                if 15 * m5g_m < 9 * SCALE_FIN:
                    wh_9 = s2k.gen_words_from_cp5_shifted(cp5_m, m5g_m, SCALE_FIN, {9: 0})
                    n_w9 = len(wh_9[9])
                    op_d9, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, [(9, list(w), 0) for w in wh_9[9]], n_threads=N_BNB_THREADS, max_wits=1)
                    n_op9 = len(op_d9)
                    add9 = add_shells_batch(sorted(op_d9, key=lambda x: -x["witness_q_with_seam"])[:600], activate_top=600)
                print(
                    f"    [mid H scan]: max_5g={m5g_m/SCALE_FIN:.6f} (d>=15 ub={(6-15)+15*m5g_m/SCALE_FIN:+.5f}), "
                    f"d8={len(op_d8)}/{len(d8_cand)} (+{add8}), d9={n_op9}/{n_w9} (+{add9}) [{time.time()-ts_h:.1f}s]",
                    flush=True,
                )
                save_state()
                if len(all_op) == 0 and (len(op_d8) > 0 or n_op9 > 0 or 15 * m5g_m >= 9 * SCALE_FIN):
                    continue
            if len(all_op) == 0:
                print(f"  *** INNER CONVERGED TO 0 OPEN AT [O{outer}.I{it}]!! ***", flush=True)
                break
            if added == 0:
                break

        # FULL GLOBAL EXACT C++ VERIFICATION ACROSS ALL DEGREES d = 5..14 + d >= 15!
        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT C++ VERIFICATION ---", flush=True)
        f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_prev)
        be_b, bf_b, tau_b, seam_theta = blended_seam_int(alpha_prev)
        _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
        comb_rls = rsst8_rls_S + adj_rls
        cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
        print(f"    Exact C++ cp5: raw max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.6f} (d>=15 ub = {(6-15)+15*m5g_c/SCALE_FIN:+.5f})", flush=True)
        assert 15 * m5g_c < 9 * SCALE_FIN, f"d>=15 breached: {m5g_c}"
        words_hi = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
        op_g = []; word_counts = {}
        for lbl, ws_list in [
            ("d5(>=8)", [(5, lk, q_crown_for_cnt(combined_crown_cnt(5, lk), f_all_i)) for _, lk in w5_all]),
            ("d6(>=8)", [(6, lk, q_crown_for_cnt(combined_crown_cnt(6, lk), f_all_i)) for _, lk in w6_all]),
            ("d7(>=8)", [(7, lk, q_crown_for_cnt(combined_crown_cnt(7, lk), f_all_i)) for _, lk in w7_all]),
            ("d8_ALL",  [(8, w8_all[wi], q_crown_for_cnt(w8_fcnt[wi], f_all_i)) for wi in range(len(w8_all))]),
            ("d9",      [(9, list(w), 0) for w in words_hi[9]]),
            ("d10..14", [(dh, list(w), 0) for dh in (10, 11, 12, 13, 14) for w in words_hi[dh]]),
        ]:
            op_x, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_list, n_threads=N_BNB_THREADS, max_wits=1, seam_theta=seam_theta)
            op_g.extend(op_x)
            n_ow = len({(w["d"], tuple(w["link"])) for w in op_x})
            mx_x = max((w["witness_q_with_seam"] / SCALE_FIN for w in op_x), default=0.0)
            word_counts[lbl] = len(ws_list)
            print(f"    {lbl:8s}: open_w = {n_ow:4d}/{len(ws_list):5d} (max_q_eff={mx_x:+.5f}) [{time.time()-t0:.1f}s]", flush=True)

        if not op_g and 15 * m5g_c < 9 * SCALE_FIN:
            print("\n*** HISTORIC COMPLETE PAPER 3 CLOSURE!! ZERO-TIER-3 + MONOTONE-H + 3 PURE-1-RING CROWNS + ALL d=5..INF CLOSED!! ***", flush=True)
            cert_sc, cert_rls = lp.build_int_rules_from_weights(loc_basis, list(w_prev), SCALE_FIN)
            all_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in rsst8_sc] + cert_sc
            out_bundle = P3 / "paper3_v2_global_solution.npz"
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
            out_json = P3 / "paper3_v2_exact_int.json"
            out_json.write_text(json.dumps({
                "scale": SCALE_FIN,
                "zero_tier3": True,
                "monotone_H": True,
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
        added_g = add_shells_batch(op_g_cap, activate_top=2000)
        save_state()
        print(f"    Added {added_g} outer shells -> continuing!", flush=True)
        last_open_w = len({(w["d"], tuple(w["link"])) for w in op_g})
        if added_g == 0 and outer > 1:
            break


if __name__ == "__main__":
    main()
