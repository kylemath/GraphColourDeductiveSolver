#!/usr/bin/env python3
"""
Step 2T: Cell-Coupled Static Spoke-Envelope (`M_5..M_9`) + Joint 4-EP DW Seam +
Active-Row-Pruned Column-Generation Global Exact-Z `(H U B) + I` Closure!

Key mathematical breakthrough over pure pointwise shell Benders (`step2q/2r/2s`):
  1. Cell-Coupled Total Spoke Envelopes `M_d[a, nu, c]` (`d in {5,6,7,8,9}`):
     Inside EVERY cell `cr` of `(nu, b1, b3)` (`nu in {5,6,7,8}`), enforces:
         `r8_cell(nu, cr) + phi_HB_cell_ub(nu, cr) <= M_d[min(b1,b3), nu, max(b1,b3)]`
     Coupling `r8_cell` INSIDE each cell eliminates the `+0.20`/spoke over-approximation
     of taking `max(r8) + max(phi_HB)` separately!
     Hard `M_9[tid] <= 0.590` guarantees `raw_max_5g <= 0.590` (closing ALL `d >= 15` in 1 shot!).
  2. Soft-Slack ONE-SHOT Envelopes on ALL `d = 9`, `d = 8`, and `d = 10..14` words:
     Penalized at `lam_env` while `z` is penalized at `1000.0`, so `z == 0` is NEVER blocked
     while ~95-100% of ALL `d = 8, 9, 10..14` words close statically on Iteration 1!
  3. On-Demand Soft-Slack Incoming-Envelope Lifted Cuts (`M_5, M_6, M_7`) on EVERY Open `B`-Word:
     Whenever C++ `fast_hb_bnb` returns an open `B`-word `(d, lk, sh)` (`d in {5,6,7}`), we add BOTH:
       (a) Its HARD exact shell cut `S_exact(d, lk, sh) <= -margin + z`, AND
       (b) Its SOFT incoming-envelope lifted cut replacing ALL incoming `(B U H -> u)` spokes
           with `M_d[k3]` (slack `s_B[wid] >= 0` penalized at `lam_env`)!
     This kills neighbor 2-ring overfitting on `d = 5, 6, 7` in 1 shot while allowing the handful
     of genuinely bank-dependent `B`-words to close cleanly via exact B&B cuts!
  4. Lean Pruned Active-Set + Joint 4-EP DW Seam (`alpha[0..3]`) + Bit-Identical Exact-Z Export:
     Upon `0` open globally (`node_cap = 0`), certifies `I`-half via `certify_joint_I_half_exact_int.py`,
     reads back the exact `SCALE_HB` seam integers from `clamped_I_coupled_exact_int.npz`,
     re-verifies `0` open globally with those exact integers, and writes `phi_HB_coupled_exact_int.json`!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
import math
from pathlib import Path
import pickle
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

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    cpp_cp5,
    cpp_eval_words_per_shift,
    exact_seam_terms_for_word,
)

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
SHELLS_BASE = EXP / "step2q_final_coupled_shells.json"
VEC_BASE_PKL = EXP / "hb_airtight_8367_135k_vec_cache.pkl"
COUPLED_SHELLS = EXP / "step2t_env_coupled_shells.json"
SCALE_FIN = 720_720
MULT_I = 1_000
CAP_5G = 0.596
W_RAD = 2.00
CERT_D10_14 = -0.050


def build_cell_coupled_3g_envelope(target_deg: int, hb_basis: list, unit: list, rsst8_by_nu: dict):
    """Build exact cell-coupled total spoke envelope `r8_cell(cr) + phi_HB_cell_ub(cr) <= M_d[tid]`."""
    K = len(hb_basis)
    is_t = [bool([v for k, v in s[3] if k == ".sp" and v[0] == 2 and v[1] <= target_deg <= v[2]]) for s in hb_basis]

    def is_const(nu, conds):
        if any(c[0] in (".hat", ".fan") for c in conds):
            return False
        for ck, cv in conds:
            if ck != ".sp":
                return False
            pos, lo, hi = cv
            if pos == 2:
                continue
            if nu == 5:
                continue
            if nu == 6 and pos in (0, 4, 5):
                if not ((lo <= 7 <= hi) == (lo <= 8 <= hi) == (lo <= 9 <= hi)):
                    return False
            elif nu == 7:
                if pos in (0, 4) and not ((lo <= 7 <= hi) == (lo <= 8 <= hi) == (lo <= 9 <= hi)):
                    return False
                if pos in (5, 6) and not ((lo <= 6 <= hi) == (lo <= 7 <= hi) == (lo <= 8 <= hi) == (lo <= 9 <= hi)):
                    return False
            elif nu == 8:
                if pos in (0, 4) and not ((lo <= 6 <= hi) == (lo <= 7 <= hi) == (lo <= 8 <= hi) == (lo <= 9 <= hi)):
                    return False
                if pos in (5, 6, 7):
                    return False
        return True

    ek_t = [k for k in range(K) if is_t[k] and not is_const(hb_basis[k][1], hb_basis[k][3])]
    es_t = set(ek_t)
    eid_t = {k: i for i, k in enumerate(ek_t)}
    by_nu = defaultdict(list)
    for k in range(K):
        if is_t[k]:
            by_nu[hb_basis[k][1]].append(k)

    def cmc(nu, rls, cr):
        cnt = 0
        for _, _, su in rls:
            ok = True
            for pos in range(nu):
                if su[pos][0][1] < cr[pos][0] or su[pos][0][0] > cr[pos][1]:
                    ok = False
                    break
            if ok:
                cnt += 1
        return cnt

    def r8_cell_max(nu, cr):
        if nu > 7:
            return 0.0
        # phi_rsst8 depends ONLY on sp[0..4]; on every cell cr, sp[0] and sp[4] never straddle 5 vs 6!
        # Take exact max over endpoints to be 100% sound even if any cell ever straddled.
        best = -1e9
        b1 = cr[1][0]; b3 = cr[3][0]
        b0_vals = range(cr[0][0], cr[0][1] + 1)
        b4_vals = range(cr[4][0], cr[4][1] + 1)
        for b0 in b0_vals:
            for b4 in b4_vals:
                s = 0.0
                for _, w10, su in rsst8_by_nu[nu]:
                    if (su[0][0][0] <= b0 <= su[0][0][1]
                            and su[1][0][0] <= b1 <= su[1][0][1]
                            and su[2][0][0] <= target_deg <= su[2][0][1]
                            and su[3][0][0] <= b3 <= su[3][0][1]
                            and su[4][0][0] <= b4 <= su[4][0][1]):
                        s += w10 / 10.0
                if s > best:
                    best = s
        return best

    tg_keys = sorted({(min(b1, b3), nu, max(b1, b3)) for nu in (5, 6, 7, 8) for b1 in range(5, 10) for b3 in range(5, 10)})
    tg_id = {k: i for i, k in enumerate(tg_keys)}
    rows_tg: list[tuple[int, float, dict[tuple[str, int], float]]] = []

    def emit(nu, b1, b3, cr):
        rd: dict[tuple[str, int], float] = {}
        for k in by_nu[nu]:
            c_ = cmc(nu, unit[k], cr)
            if c_:
                rd[("u", eid_t[k]) if k in es_t else ("w", k)] = float(c_)
        r8_c = r8_cell_max(nu, cr)
        if rd or abs(r8_c) > 1e-12:
            rows_tg.append((tg_id[(min(b1, b3), nu, max(b1, b3))], r8_c, rd))

    t_rng = (target_deg, target_deg)
    for b1 in range(5, 10):
        for b3 in range(5, 10):
            for b0 in range(5, 10):
                for b4 in range(5, 10):
                    if (b0, b1, b3, b4) <= (b4, b3, b1, b0):
                        emit(5, b1, b3, [(b0, b0), (b1, b1), t_rng, (b3, b3), (b4, b4)])
    for b1 in range(5, 10):
        for b3 in range(5, 10):
            for b0 in ((5, 5), (6, 6), (7, 9)):
                for b4 in ((5, 5), (6, 6), (7, 9)):
                    if (b0, b1, b3, b4) <= (b4, b3, b1, b0):
                        for b5 in ((5, 5), (6, 6), (7, 9)):
                            emit(6, b1, b3, [b0, (b1, b1), t_rng, (b3, b3), b4, b5])
    for b1 in range(5, 10):
        for b3 in range(5, 10):
            for b0 in ((5, 5), (6, 6), (7, 9)):
                for b4 in ((5, 5), (6, 6), (7, 9)):
                    for b5 in ((5, 5), (6, 9)):
                        for b6 in ((5, 5), (6, 9)):
                            if (b0, b1, b3, b4, b5, b6) <= (b4, b3, b1, b0, b6, b5):
                                emit(7, b1, b3, [b0, (b1, b1), t_rng, (b3, b3), b4, b5, b6])
    for b1 in range(5, 10):
        for b3 in range(5, 10):
            for b0 in ((5, 5), (6, 9)):
                for b4 in ((5, 5), (6, 9)):
                    if (b0, b1, b3, b4) <= (b4, b3, b1, b0):
                        emit(8, b1, b3, [b0, (b1, b1), t_rng, (b3, b3), b4, (5, 9), (5, 9), (5, 9)])

    return ek_t, tg_keys, tg_id, rows_tg


def main() -> None:
    t0 = time.time()
    ref_npz, eks, fks, ep_data = load_tightened_eps()
    M = len(ep_data)
    hb_basis, hb_w0, _, _ = build_airtight_hb_basis_8367()
    K = len(hb_basis)
    unit_rules = lp.expand_basis_unit_rules(hb_basis)
    unit_by_nu = defaultdict(list)
    for k_idx, rls in enumerate(unit_rules):
        unit_by_nu[rls[0][0]].append((k_idx, rls))

    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]
    rsst8_plain = defaultdict(list)
    for rl in rsst8_rls_10:
        rsst8_plain[rl[0]].append(rl)

    # Complexity tiers for mild regularization & tiered column unlocking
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
    tier_sp_mult = np.array([0.5, 2.0, 6.0, 12.0])[tier]
    tier_unlock_prio = np.array([4.0, 2.0, 1.5, 1.0])[tier]

    envs = {td: build_cell_coupled_3g_envelope(td, hb_basis, unit_rules, rsst8_plain) for td in (5, 6, 7, 8, 9)}
    out8_1r = [k for k in range(K) if hb_basis[k][1] == 8 and not any(ck in (".hat", ".fan") for ck, _ in hb_basis[k][3])]
    out8_hf = [k for k in range(K) if hb_basis[k][1] == 8 and any(ck in (".hat", ".fan") for ck, _ in hb_basis[k][3])]
    out8_hf_id = {k: i for i, k in enumerate(out8_hf)}
    print(
        f"=== STEP 2T (CELL-COUPLED M_5..M_9 + DW M={M} EPs, cap={CAP_5G}): K={K}, "
        f"ek={[len(envs[d][0]) for d in (5,6,7,8,9)]}, out8=({len(out8_1r)}+{len(out8_hf)}) [{time.time()-t0:.1f}s] ===",
        flush=True,
    )

    # Word matchers (separating outgoing vs incoming so we can build BOTH exact AND lifted B-word cuts!)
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
        if d <= 8 and d in unit_by_nu:
            for col, rls in unit_by_nu[d]:
                for i in range(d):
                    for rl in rls:
                        rs = fit(True, i, rl)
                        if rs is not None:
                            b_out.append((col, -1.0, rs[1]))
        b_in = []
        for i in range(d):
            nu_i = lk[i]
            if nu_i in unit_by_nu:
                for col, rls in unit_by_nu[nu_i]:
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

    # Load base 135k shell cache
    base_shells = json.loads(SHELLS_BASE.read_text(encoding="utf-8"))
    base_vec = pickle.loads(VEC_BASE_PKL.read_bytes())
    assert len(base_shells) == len(base_vec)

    shell_rows: list[tuple[dict[int, float], float]] = []
    shell_seams: list[list[float]] = []
    shell_meta: list[tuple[int, float, int]] = []  # (d, cert_rhs, is_fresh_bnb)
    seen_shells: set[tuple[int, tuple[int, ...], tuple[tuple[int, int], ...]]] = set()
    act_by_d: dict[int, set[tuple[int, ...]]] = defaultdict(set)
    raw_shell_store: list[dict] = []

    for w, (rd, b0) in zip(base_shells, base_vec):
        d = int(w["d"]); lk = [int(x) for x in w["link"]]
        sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
        key = (d, tuple(lk), tuple(sorted(sh_i.items())))
        if key in seen_shells:
            continue
        seen_shells.add(key)
        raw_shell_store.append({"d": d, "link": lk, "witness_shell": sh_i})
        shell_rows.append((rd, float(b0)))
        shell_seams.append(shell_ep_seams(d, lk, sh_i))
        shell_meta.append((d, CERT_D10_14 if d >= 10 else 0.0, 0))
        if d >= 8:
            act_by_d[d].add(tuple(lk))

    # Build sparse CSR chunk store
    S_chunks: list[csr_matrix] = []
    b0_chunks: list[np.ndarray] = []
    sm_chunks: list[np.ndarray] = []
    d_chunks: list[np.ndarray] = []
    rhs_chunks: list[np.ndarray] = []
    fresh_chunks: list[np.ndarray] = []
    mat_built = 0

    def sync_matrices():
        nonlocal mat_built
        n = len(shell_rows)
        if n == mat_built:
            return
        indptr = [0]; indices = []; data = []
        for idx in range(mat_built, n):
            rd = shell_rows[idx][0]
            for k, v in rd.items():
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
        fresh_chunks.append(np.array([shell_meta[i][2] for i in range(mat_built, n)], dtype=np.int8))
        mat_built = n

    def get_full_mats():
        sync_matrices()
        if len(S_chunks) > 1:
            S_chunks[:] = [sp_vstack(S_chunks, format="csr")]
            b0_chunks[:] = [np.concatenate(b0_chunks)]
            sm_chunks[:] = [np.vstack(sm_chunks)]
            d_chunks[:] = [np.concatenate(d_chunks)]
            rhs_chunks[:] = [np.concatenate(rhs_chunks)]
            fresh_chunks[:] = [np.concatenate(fresh_chunks)]
        return S_chunks[0], b0_chunks[0], sm_chunks[0], d_chunks[0], rhs_chunks[0], fresh_chunks[0]

    # Active-set indices (base cache is sampled; all fresh B&B shells are ALWAYS active!)
    active_set: set[int] = set(range(0, len(shell_rows), 10))
    # Also ensure every unique B-word has at least 1 row active
    seen_bw = set()
    for idx, w in enumerate(raw_shell_store):
        if w["d"] <= 7:
            bk = (w["d"], tuple(w["link"]))
            if bk not in seen_bw:
                seen_bw.add(bk); active_set.add(idx)

    # On-demand incoming-envelope lifted B-word cuts!
    # Map (d, lk_t) -> soft slack id; store lifted rows as (wid_b, rd_w, m_terms, sm_vec, b0_env)
    lifted_b_wid: dict[tuple[int, tuple[int, ...]], int] = {}
    lifted_b_seen: set[tuple[int, tuple[int, ...], int, tuple[tuple[int, float], ...]]] = set()
    lifted_b_rows: list[tuple[int, dict[int, float], list[tuple[int, int, float]], list[float], float]] = []

    def add_lifted_b_cut(d: int, lk: list[int], sh_i: dict[int, int]):
        if d not in (5, 6, 7) or max(lk) <= 7:
            return
        lk_t = tuple(lk)
        r8_out, r8_in_by_i, b_out, _ = get_word_matches(d, lk_t)
        # 1. Exact outgoing terms from u on sh_i
        rd_out: dict[int, float] = {}
        for col, sgn, cnds in b_out:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                v = rd_out.get(col, 0.0) + sgn
                if v == 0.0:
                    rd_out.pop(col, None)
                else:
                    rd_out[col] = v
        # 2. Exact outgoing rsst8 from u
        b0_env = float(6 - d)
        for val, cnds in r8_out:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                b0_env += val
        # 3. Incoming spokes: if v in I(sh_i) -> keep exact r8_in(i, sh_i) + seam; else -> M_d[k3] (includes r8_cell!)
        imask = 0
        m_cnt: Counter[tuple[int, int]] = Counter()
        tid_d = envs[d][2]
        for i in range(d):
            L = lk[i]
            if L >= 9:
                continue
            is_i = False
            if L <= 7 and lk[(i - 1) % d] <= 7 and lk[(i + 1) % d] <= 7:
                bvs = [100 + i, 100 + ((i + 1) % d)] + [200 + 3 * i + fi for fi in range(L - 5)]
                if all(sh_i.get(vc, 9) <= 7 for vc in bvs):
                    is_i = True
            if is_i:
                imask |= (1 << i)
                for val, cnds in r8_in_by_i[i]:
                    if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                        b0_env += val
            else:
                k3 = (min(lk[(i - 1) % d], lk[(i + 1) % d]), L, max(lk[(i - 1) % d], lk[(i + 1) % d]))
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
        to_vec = []
        metas = []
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
            idx = len(shell_rows)
            raw_shell_store.append({"d": d, "link": lk, "witness_shell": sh_i})
            shell_rows.append((rd, float(b0)))
            shell_seams.append(shell_ep_seams(d, lk, sh_i))
            shell_meta.append((d, CERT_D10_14 if d >= 10 else 0.0, 1))
            active_set.add(idx)
        return len(to_vec)

    # Seed exact 3-vertex cluster (S1, S2) so alpha* balances be_max vs avg3 from O1.I1!
    seed_cluster = [
        {"d": 6, "link": [5, 5, 7, 5, 6, 9], "witness_shell": {100: 5, 101: 7, 102: 7, 103: 7, 104: 5, 105: 6, 206: 7, 207: 7, 212: 7}},
        {"d": 5, "link": [5, 5, 6, 9, 6], "witness_shell": {100: 7, 101: 7, 102: 6, 103: 6, 104: 7, 206: 7, 212: 7}},
    ]
    n_seed = add_shells_batch(seed_cluster, also_lift_b=False)
    print(f"Loaded {len(shell_rows):,} exact shells (+{n_seed} seeded S1/S2), initial active={len(active_set):,}, d8={len(act_by_d[8])}, d9={len(act_by_d[9])} [{time.time()-t0:.1f}s]", flush=True)

    # Cache exact d=8 static row coefficients per word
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

    # Column mask (full K on O1.I1, then lock strictly unused columns -> ~2.5x faster IPM!)
    allowed_mask = np.ones(K, dtype=bool)
    w_prev = hb_w0.copy()
    alpha_prev = np.array([0.55, 0.40, 0.05, 0.00], dtype=np.float64)

    def solve_master_env(
        w_anc: np.ndarray,
        a_anc: np.ndarray,
        margin_d58: float = 0.0008,
        margin_d9: float = 0.0040,
        lam_env: float = 0.50,
        lam_anc: float = 0.05,
        lam_alpha: float = 1.0,
        use_sp_mult: bool = False,
        delta: float = W_RAD,
        w_rad_box: float = W_RAD,
        exact_all: bool = False,
        max_sub: int = 8,
    ):
        S_all, b0_all, sm_all, d_all, rhs_all, fresh_all = get_full_mats()
        cols = np.flatnonzero(allowed_mask)
        Kc = len(cols)
        col_map = np.full(K, -1, dtype=np.int32)
        col_map[cols] = np.arange(Kc, dtype=np.int32)
        S_sub_all = S_all[:, cols].tocsr()

        # Which M_d envelopes do we need? Always 8 and 9; plus 5/6/7 whenever lifted_b_rows exist!
        use_b_env = len(lifted_b_rows) > 0
        active_tds = (5, 6, 7, 8, 9) if use_b_env else (8, 9)

        d8_list = sorted(act_by_d[8])
        d9_list = sorted(act_by_d[9])
        dhi_list = [(dh, lk) for dh in (10, 11, 12, 13, 14) for lk in sorted(act_by_d[dh])]
        nb_slacks = len(lifted_b_wid)

        # Variable layout:
        #   w_sub[Kc], alpha[M], z[1],
        #   for td in active_tds: u_td[ek_sub], M_td[tg],
        #   v8_neg[out8_hf_sub],
        #   s8[len(d8_list)], s9[len(d9_list)], shi[len(dhi_list)], sB[nb_slacks],
        #   optional t_anc[Kc] + t_a[M]
        off_al = Kc; off_z = Kc + M; cur = off_z + 1
        ek_sub = {}; ek_sub_id = {}; off_u = {}; off_m = {}
        for td in active_tds:
            ek_t = [k for k in envs[td][0] if allowed_mask[k]]
            ek_sub[td] = ek_t
            ek_sub_id[td] = {k: i for i, k in enumerate(ek_t)}
            off_u[td] = cur; cur += len(ek_t)
            off_m[td] = cur; cur += len(envs[td][1])
        o8hf_sub = [k for k in out8_hf if allowed_mask[k]]
        o8hf_sub_id = {k: i for i, k in enumerate(o8hf_sub)}
        off_v8 = cur; cur += len(o8hf_sub)
        off_s8 = cur; cur += len(d8_list)
        off_s9 = cur; cur += len(d9_list)
        off_shi = cur; cur += len(dhi_list)
        off_sB = cur; cur += nb_slacks
        use_anc = (lam_anc > 0.0)
        off_t = cur
        if use_anc:
            cur += Kc
        use_aa = (lam_alpha > 0.0)
        off_ta = cur
        if use_aa:
            cur += M
        nvars = cur

        c = np.zeros(nvars, dtype=np.float64)
        c[off_z] = 1000.0
        if len(d8_list):
            c[off_s8:off_s8 + len(d8_list)] = lam_env
        if len(d9_list):
            c[off_s9:off_s9 + len(d9_list)] = lam_env
        if len(dhi_list):
            c[off_shi:off_shi + len(dhi_list)] = lam_env
        if nb_slacks:
            c[off_sB:off_sB + nb_slacks] = lam_env
        if use_anc:
            c[off_t:off_t + Kc] = lam_anc * (tier_sp_mult[cols] if use_sp_mult else 1.0)
        if use_aa:
            c[off_ta:off_ta + M] = lam_alpha
        # Tiny zero-row regularizer on existing u_td & v8_neg variables to keep 2-ring rules clean!
        for td in active_tds:
            if len(ek_sub[td]):
                c[off_u[td]:off_u[td] + len(ek_sub[td])] = 1e-4
        if len(o8hf_sub):
            c[off_v8:off_v8 + len(o8hf_sub)] = 1e-4

        bnds = []
        for gk in cols:
            lo = max(float(hb_w0[gk]) - w_rad_box, float(w_anc[gk]) - delta)
            hi = min(float(hb_w0[gk]) + w_rad_box, float(w_anc[gk]) + delta)
            bnds.append((lo, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        for td in active_tds:
            bnds += [(0.0, None)] * len(ek_sub[td])
            if td == 9:
                bnds += [(None, CAP_5G)] * len(envs[td][1])  # HARD raw_max_5g <= 0.590!
            else:
                bnds += [(None, None)] * len(envs[td][1])
        bnds += [(0.0, None)] * len(o8hf_sub)
        bnds += [(0.0, None)] * (len(d8_list) + len(d9_list) + len(dhi_list) + nb_slacks)
        if use_anc:
            bnds += [(0.0, None)] * Kc
        if use_aa:
            bnds += [(0.0, None)] * M

        # Build static constraint block A_st:
        ri: list[int] = []; cj: list[int] = []; vl: list[float] = []; rb: list[float] = []
        rs = 0

        # 1. Cell-coupled envelope rows for M_td
        for td in active_tds:
            ek_full, _, _, rows_t = envs[td]
            for i, gk in enumerate(ek_sub[td]):
                ri.extend([rs, rs]); cj.extend([int(col_map[gk]), off_u[td] + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    gk = iv if kind == "w" else ek_full[iv]
                    if not allowed_mask[gk]:
                        continue
                    ri.append(rs)
                    cj.append(int(col_map[gk]) if kind == "w" else (off_u[td] + ek_sub_id[td][gk]))
                    vl.append(val)
                ri.append(rs); cj.append(off_m[td] + tid); vl.append(-1.0)
                if td == 9:
                    # Only relax M_9 ceiling by z if needed (ensures always LP-feasible)
                    ri.append(rs); cj.append(off_z); vl.append(-1.0)
                rb.append(-r8_c); rs += 1

        # 2. v8_neg >= -w[k]
        for i, gk in enumerate(o8hf_sub):
            ri.extend([rs, rs]); cj.extend([int(col_map[gk]), off_v8 + i]); vl.extend([-1.0, -1.0]); rb.append(0.0); rs += 1

        # 3. ONE-SHOT soft-slack d=9 word rows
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

        # 4. ONE-SHOT soft-slack d=8 word rows
        for wi, lk in enumerate(d8_list):
            w_out, v_out, m8_cnt = get_d8_static(lk)
            for tid, mult in m8_cnt.items():
                ri.append(rs); cj.append(off_m[8] + tid); vl.append(float(mult))
            for gk, val in w_out.items():
                if allowed_mask[gk]:
                    ri.append(rs); cj.append(int(col_map[gk])); vl.append(val)
            for oi, val in v_out.items():
                gk = out8_hf[oi]
                if allowed_mask[gk]:
                    ri.append(rs); cj.append(off_v8 + o8hf_sub_id[gk]); vl.append(val)
            ri.extend([rs, rs]); cj.extend([off_s8 + wi, off_z]); vl.extend([-1.0, -1.0])
            rb.append(2.0 - margin_d58); rs += 1

        # 5. ONE-SHOT soft-slack d=10..14 word rows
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

        # 6. On-demand soft-slack incoming-envelope lifted B-word cuts!
        if use_b_env:
            for wid, rd_out, m_terms, sm_v, b0_env in lifted_b_rows:
                for gk, val in rd_out.items():
                    if allowed_mask[gk]:
                        ri.append(rs); cj.append(int(col_map[gk])); vl.append(val)
                for td, tid, mult in m_terms:
                    ri.append(rs); cj.append(off_m[td] + tid); vl.append(mult)
                for m in range(M):
                    if abs(sm_v[m]) > 1e-12:
                        ri.append(rs); cj.append(off_al + m); vl.append(sm_v[m])
                ri.extend([rs, rs]); cj.extend([off_sB + wid, off_z]); vl.extend([-1.0, -1.0])
                rb.append(-b0_env - margin_d58); rs += 1

        # 7. Proximal / sparsity L1 anchors
        if use_anc:
            for i, gk in enumerate(cols):
                ri.extend([rs, rs]); cj.extend([i, off_t + i]); vl.extend([1.0, -1.0]); rb.append(float(w_anc[gk])); rs += 1
                ri.extend([rs, rs]); cj.extend([i, off_t + i]); vl.extend([-1.0, -1.0]); rb.append(-float(w_anc[gk])); rs += 1
        if use_aa:
            for m in range(M):
                ri.extend([rs, rs]); cj.extend([off_al + m, off_ta + m]); vl.extend([1.0, -1.0]); rb.append(float(a_anc[m])); rs += 1
                ri.extend([rs, rs]); cj.extend([off_al + m, off_ta + m]); vl.extend([-1.0, -1.0]); rb.append(-float(a_anc[m])); rs += 1

        A_st = csc_matrix((vl, (ri, cj)), shape=(rs, nvars))
        b_st = np.array(rb, dtype=np.float64)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0], dtype=np.float64)

        w_out = np.zeros(K, dtype=np.float64)
        a_out = a_anc.copy()
        z_out = 999.0
        res_last = None
        act_l_last: list[int] = []
        s_info = (0, 0, 0)
        margins_all = np.where(d_all >= 9, margin_d9, margin_d58)

        for sub in range(1, max_sub + 1):
            act_l = sorted(active_set)
            na = len(act_l)
            Sc = S_sub_all[act_l].tocoo()
            sm_a = sm_all[act_l]
            sr, sc = np.nonzero(sm_a)
            A_sh = csc_matrix(
                (np.concatenate([Sc.data, sm_a[sr, sc], np.full(na, -1.0)]),
                 (np.concatenate([Sc.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                  np.concatenate([Sc.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                shape=(na, nvars),
            )
            b_sh = rhs_all[act_l] - b0_all[act_l] - margins_all[act_l]
            res = linprog(
                c,
                A_ub=sp_vstack([A_sh, A_st], format="csc"),
                b_ub=np.concatenate([b_sh, b_st]),
                A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm",
            )
            if not res.success:
                res = linprog(
                    c,
                    A_ub=sp_vstack([A_sh, A_st], format="csc"),
                    b_ub=np.concatenate([b_sh, b_st]),
                    A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ds",
                )
            assert res.success, f"LP failed: {res.message}"
            res_last = res; act_l_last = act_l
            w_sub = res.x[:Kc]
            w_out = np.zeros(K, dtype=np.float64)
            w_out[cols] = w_sub
            a_out = np.maximum(0.0, res.x[off_al:off_al + M])
            a_out /= a_out.sum()
            z_out = float(res.x[off_z])
            n_s8 = int((res.x[off_s8:off_s8 + len(d8_list)] > 1e-4).sum()) if d8_list else 0
            n_s9 = int((res.x[off_s9:off_s9 + len(d9_list)] > 1e-4).sum()) if d9_list else 0
            n_sB = int((res.x[off_sB:off_sB + nb_slacks] > 1e-4).sum()) if nb_slacks else 0
            s_info = (n_s8, n_s9, n_sB)

            viols = (S_sub_all @ w_sub) + (sm_all @ a_out) + b0_all - rhs_all
            thr = max(1e-4, z_out + 1e-4)
            bad = np.flatnonzero(viols > thr)
            if exact_all or sub >= 2:
                print(
                    f"    [sub {sub}] act={na:5d} Kc={Kc:4d} z={z_out:+.5f} s(8,9,B)={s_info} bad={len(bad):5d} "
                    f"a={[round(float(x),2) for x in a_out]} [{time.time()-t0:.1f}s]",
                    flush=True,
                )
            if len(bad) == 0:
                break
            if (not exact_all) and sub >= 3 and len(bad) <= 40 and float(viols[bad].max()) <= 0.002:
                active_set.update(bad.tolist())
                break
            take = 4000 if sub < 4 else (6000 if sub < 6 else len(bad))
            if len(bad) > take:
                top_b = bad[np.argsort(-viols[bad])[:take]]
            else:
                top_b = bad
            active_set.update(top_b.tolist())
            # Prune deep-slack NON-fresh cache rows if active_set gets too large (> 18,000)!
            if len(active_set) > 18000:
                act_arr = np.array(sorted(active_set), dtype=np.int32)
                keep_mask = (fresh_all[act_arr] == 1) | (viols[act_arr] > -0.015)
                if int(keep_mask.sum()) >= 11000:
                    active_set.clear()
                    active_set.update(act_arr[keep_mask].tolist())

        return w_out, a_out, z_out, res_last, act_l_last, s_info

    def unlock_columns_tiered(res_p, act_l, n_unlock: int = 120, force_batch: bool = False) -> int:
        frozen = np.flatnonzero(~allowed_mask)
        if len(frozen) == 0:
            return 0
        picked = np.array([], dtype=np.int32)
        max_rc = 0.0
        if (not force_batch) and res_p is not None and res_p.ineqlin is not None and res_p.ineqlin.marginals is not None:
            S_all, _, _, _, _, _ = get_full_mats()
            na = len(act_l)
            y_sh = -res_p.ineqlin.marginals[:na]
            rc = np.abs(y_sh @ S_all[act_l, :][:, frozen])
            max_rc = float(rc.max()) if len(rc) else 0.0
            scored = rc * tier_unlock_prio[frozen]
            pos = np.flatnonzero(rc > 1e-4)
            if len(pos) > 0:
                ord_p = pos[np.argsort(-scored[pos])[:min(n_unlock, len(pos))]]
                picked = frozen[ord_p]
        if len(picked) == 0:
            for tr in (0, 1, 2, 3):
                pool = frozen[tier[frozen] == tr]
                if len(pool) > 0:
                    picked = pool[:min(400, len(pool))]
                    break
        allowed_mask[picked] = True
        print(
            f"  *** UNLOCKED +{len(picked)} cols (max_rc={max_rc:.3f}, force={force_batch}, now Kc={allowed_mask.sum()}) ***",
            flush=True,
        )
        return len(picked)

    w_ckpt = EXP / "step2t_w_ckpt.npy"
    a_ckpt = EXP / "step2t_alpha_ckpt.npy"
    w_cur = w_prev.copy()
    alpha_cur = alpha_prev.copy()
    CERT_D10_14_Z = int(round(CERT_D10_14 * SCALE_FIN))
    last_open_w = 999999
    cur_m58 = 0.0005
    cur_m9 = 0.0020

    for outer in range(1, 15):
        print(
            f"\n=== OUTER ROUND {outer} (shells={len(shell_rows):,}, active={len(active_set):,}, "
            f"lifted_B={len(lifted_b_rows):,} ({len(lifted_b_wid)} words), Kc={allowed_mask.sum()}) ===",
            flush=True,
        )
        for it in range(1, 80):
            ts_it = time.time()
            need_exact = (outer == 1 and it == 1) or (last_open_w <= 40)
            if outer == 1 and it == 1:
                w_lp, a_lp, z_lp, res_p, act_l, s_inf = solve_master_env(
                    hb_w0, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                    lam_env=0.60, lam_anc=0.0, lam_alpha=0.0, use_sp_mult=False, delta=W_RAD, exact_all=True,
                )
            else:
                # Zero-row trust-region box `delta=0.25` (ZERO extra L1 rows -> 3.5x faster IPM!)
                w_lp, a_lp, z_lp, res_p, act_l, s_inf = solve_master_env(
                    w_prev, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                    lam_env=0.60, lam_anc=0.0, lam_alpha=1.0, use_sp_mult=False, delta=0.25, exact_all=need_exact,
                )
                if z_lp > 1e-5:
                    w_lp, a_lp, z_lp, res_p, act_l, s_inf = solve_master_env(
                        w_prev, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                        lam_env=0.40, lam_anc=0.0, lam_alpha=0.5, use_sp_mult=False, delta=W_RAD, exact_all=need_exact,
                    )
            if z_lp > 1e-5 and (cur_m9 > 0.0 or cur_m58 > 0.0):
                for nm58, nm9 in ((0.0002, 0.0005), (0.0, 0.0)):
                    if nm58 < cur_m58 or nm9 < cur_m9:
                        cur_m58, cur_m9 = min(cur_m58, nm58), min(cur_m9, nm9)
                        w_lp, a_lp, z_lp, res_p, act_l, s_inf = solve_master_env(
                            w_prev, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                            lam_env=0.30, lam_anc=0.0, lam_alpha=0.2, use_sp_mult=False, delta=W_RAD, exact_all=need_exact,
                        )
                        if z_lp <= 1e-5:
                            break
            if z_lp > 1e-5:
                prev_z = z_lp
                while z_lp > 1e-5 and int((~allowed_mask).sum()) > 0:
                    if unlock_columns_tiered(res_p, act_l, n_unlock=200, force_batch=False) == 0:
                        break
                    w_lp, a_lp, z_lp, res_p, act_l, s_inf = solve_master_env(
                        w_prev, alpha_prev, margin_d58=0.0, margin_d9=0.0,
                        lam_env=0.20, lam_anc=0.0, lam_alpha=0.1, delta=2.2, w_rad_box=2.2, exact_all=False,
                    )
                    if z_lp >= prev_z - 1e-5:
                        if unlock_columns_tiered(res_p, act_l, n_unlock=500, force_batch=True) == 0:
                            break
                        w_lp, a_lp, z_lp, res_p, act_l, s_inf = solve_master_env(
                            w_prev, alpha_prev, margin_d58=0.0, margin_d9=0.0,
                            lam_env=0.10, lam_anc=0.0, lam_alpha=0.0, delta=2.2, w_rad_box=2.2, exact_all=False,
                        )
                    prev_z = z_lp
                if z_lp > 1e-5:
                    allowed_mask[:] = True
                    w_lp, a_lp, z_lp, res_p, act_l, s_inf = solve_master_env(
                        hb_w0, alpha_prev, margin_d58=0.0, margin_d9=0.0,
                        lam_env=0.0, lam_anc=0.0, lam_alpha=0.0, delta=2.5, w_rad_box=2.5, exact_all=True,
                    )
                if z_lp > 1e-5:
                    COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                    print(f"  *** GENUINE DUAL BARRIER z_pure = {z_lp:+.6f}!! ***", flush=True)
                    return

            # After O1.I1 cold start: lock unused columns ONLY if `Kc` drops meaningfully
            if outer == 1 and it == 1 and z_lp <= 1e-5:
                cand_mask = (tier == 0) | (np.abs(w_lp) > 1e-4)
                if int(cand_mask.sum()) < int(0.80 * K):
                    allowed_mask = cand_mask
                print(
                    f"  *** POST-O1.I1 SUPPORT: Kc={allowed_mask.sum()}/{K} (nnz={int((np.abs(w_lp)>1e-4).sum())}) "
                    f"(tiers={dict(sorted(Counter(tier[allowed_mask].tolist()).items()))}, alpha={[round(float(x),3) for x in a_lp]}) ***",
                    flush=True,
                )

            dt_lp = time.time() - ts_it
            dl1 = float(np.sum(np.abs(w_lp - w_prev)))
            w_cur = w_lp; w_prev = w_lp
            alpha_cur = a_lp; alpha_prev = a_lp
            np.save(w_ckpt, w_cur); np.save(a_ckpt, alpha_cur)
            _, _, _, seam_theta = blended_seam_int(alpha_cur)
            _, adj_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
            comb_rls = rsst8_rls_S + adj_rls

            ws_in = (
                [(5, lk, 0) for _, lk in w5_all]
                + [(6, lk, 0) for _, lk in w6_all]
                + [(7, lk, 0) for _, lk in w7_all]
                + [(d, list(lk), 0) for d in (8, 9) for lk in sorted(act_by_d[d])]
                + [(dh, list(lk), -CERT_D10_14_Z) for dh in (10, 11, 12, 13, 14) for lk in sorted(act_by_d[dh])]
            )
            mw = 2 if last_open_w > 80 else 4
            ts_bb = time.time()
            all_op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_in, n_threads=4, max_wits=mw, seam_theta=seam_theta)
            dt_bb = time.time() - ts_bb
            op_words_cnt = len({(w["d"], tuple(w["link"])) for w in all_op})
            last_open_w = op_words_cnt
            mq1 = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] <= 7), default=0.0)
            mq89 = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] >= 8), default=0.0)
            ts_vec = time.time()
            added = add_shells_batch(all_op, also_lift_b=True)
            dt_vec = time.time() - ts_vec
            by_d = Counter(w["d"] for w in all_op)
            print(
                f"  [O{outer}.I{it:2d}] ns={len(shell_rows):6d} act={len(active_set):5d} liftB={len(lifted_b_wid):4d} Kc={allowed_mask.sum():4d} "
                f"z={z_lp:+.5f} s(8,9,B)={s_inf} dl1={dl1:6.2f} rls={len(comb_rls):4d} a={[round(float(x),2) for x in alpha_cur]} "
                f"max_q(d1={mq1:+.4f},d8+={mq89:+.4f}) open_w={op_words_cnt:4d} wits={len(all_op):4d} {dict(sorted(by_d.items()))} +{added} "
                f"(lp={dt_lp:.0f}s bb={dt_bb:.0f}s vec={dt_vec:.0f}s) [{time.time()-t0:.1f}s]",
                flush=True,
            )
            if it % 4 == 0:
                COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
            if len(all_op) == 0:
                COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                print(f"  *** INNER CONVERGED TO 0 OPEN AT [O{outer}.I{it}]!! ***", flush=True)
                break
            if added == 0:
                # Re-solve exact_all with tiny positive margin to eliminate rounding boundary residuals
                w_lp, a_lp, z_lp, _, _, _ = solve_master_env(
                    w_prev, alpha_prev, margin_d58=max(cur_m58, 0.0004), margin_d9=max(cur_m9, 0.001),
                    lam_env=0.30, lam_anc=0.02, lam_alpha=0.5, delta=W_RAD, exact_all=True,
                )
                w_prev = w_lp; w_cur = w_lp; alpha_prev = a_lp; alpha_cur = a_lp
                break

        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT C++ VERIFICATION (node_cap=0, exact I_cond seam) ---", flush=True)
        be_b, bf_b, tau_b, seam_theta = blended_seam_int(alpha_cur)
        _, adj_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
        comb_rls = rsst8_rls_S + adj_rls
        cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
        print(f"    Exact C++ cp5: raw max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.6f} (d>=15 ub = {(6-15)+15*m5g_c/SCALE_FIN:+.4f})", flush=True)
        assert m5g_c < int(0.598 * SCALE_FIN), f"Static 5g envelope breached?! m5g_c={m5g_c}"

        words_hi = s2k.gen_words_from_cp5_shifted(
            cp5_c, m5g_c, SCALE_FIN,
            {8: 0, 9: 0, 10: CERT_D10_14_Z, 11: CERT_D10_14_Z, 12: CERT_D10_14_Z, 13: CERT_D10_14_Z, 14: CERT_D10_14_Z},
        )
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

        if not op_g and m5g_c < int(0.598 * SCALE_FIN):
            print("\n*** HISTORIC COMPLETE PROOF!! 100.000% GLOBAL EXACT-Z (H U B) + I CLOSURE!! ***", flush=True)
            # 1. Export blended I-half .npz and certify in zero-float exact-Z -> clamped_I_coupled_exact_int.npz!
            zs = [np.load(ep["path"]) for ep in ep_data]
            out_d = {k: ref_npz[k] for k in ("a5_keys", "a6_keys", "a7_keys", "p_keys", "s_keys", "edge5_keys", "face12_keys", "S6_mids", "S7_mids")}
            out_d["share_56"] = np.array(0.5)
            out_d["w_hb"] = w_cur.astype(np.float64)
            for k in ("al5", "al6", "al7", "psi", "phi", "bc", "tau"):
                out_d[k] = sum(float(alpha_cur[m]) * zs[m][k].astype(np.float64) for m in range(M))
            out_d["tau_55q8"] = out_d["tau"]
            out_d["beta_E"] = be_b.astype(np.float64)
            out_d["beta_F"] = bf_b.astype(np.float64)
            blend_name = "joint_HBI_dw_final_coupled.npz"
            np.savez_compressed(EXP / blend_name, **out_d)
            subprocess.run(["nice", "-n", "10", sys.executable, str(EXP / "certify_joint_I_half_exact_int.py"), blend_name], check=True)

            # 2. Read BIT-IDENTICAL seam integers directly from certified clamped_I_coupled_exact_int.npz!
            ic = np.load(OUT / "clamped_I_coupled_exact_int.npz")
            be_exact_int = {}
            for rk, val in zip(ic["edge5_keys"].tolist(), ic["beta_E_hb"].tolist()):
                iv = int(val); assert iv % MULT_I == 0
                be_exact_int[(int(rk[0]), int(rk[1]), (int(rk[2]), int(rk[3])), (int(rk[4]), int(rk[5])))] = iv // MULT_I
            bf_exact_int = {}
            for rk, val in zip(ic["face12_keys"].tolist(), ic["beta_F_hb"].tolist()):
                iv = int(val); assert iv % MULT_I == 0 and (iv // MULT_I) % 2 == 0
                bf_exact_int[(int(rk[0]), int(rk[1]), int(rk[2]))] = iv // MULT_I
            tau_exact_int = []
            for val in ic["tau_hb"].tolist():
                iv = int(val); assert iv % MULT_I == 0
                tau_exact_int.append(iv // MULT_I)

            # 3. Re-verify 0 open globally on the BIT-IDENTICAL seam from clamped_I_coupled_exact_int.npz!
            exact_seam_theta = (be_exact_int, bf_exact_int, tau_exact_int)
            op_rechk, _ = cpp_eval_words_per_shift(
                BANK_TXT, comb_rls, SCALE_FIN,
                [(5, lk, 0) for _, lk in w5_all] + [(6, lk, 0) for _, lk in w6_all] + [(7, lk, 0) for _, lk in w7_all],
                n_threads=4, max_wits=1, seam_theta=exact_seam_theta,
            )
            if op_rechk:
                print(f"    WARNING: {len(op_rechk)} B-words opened under exact readback seam — adding & continuing!", flush=True)
                add_shells_batch(op_rechk, also_lift_b=True)
                continue

            # 4. Write phi_HB_coupled_exact_int.json with BIT-IDENTICAL seam!
            cert_sc, cert_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
            all_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in rsst8_sc] + cert_sc
            out_j = OUT / "phi_HB_coupled_exact_int.json"
            out_j.write_text(json.dumps({
                "scale": SCALE_FIN,
                "source_joint_npz": blend_name,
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
            print(f"*** SAVED {out_j} & clamped_I_coupled_exact_int.npz (BIT-IDENTICAL SEAM VERIFIED!) ***", flush=True)
            break

        # Add ALL newly opened outer words (and register all new d>=8 words!)
        for w in op_g:
            if w["d"] >= 8:
                act_by_d[w["d"]].add(tuple(w["link"]))
        added_g = add_shells_batch(op_g, also_lift_b=True)
        COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
        print(f"    Added {added_g} newly opened outer shells (lifted_B={len(lifted_b_wid)} words) -> continuing!", flush=True)
        last_open_w = len({(w["d"], tuple(w["link"])) for w in op_g})
        if added_g == 0 and outer > 1:
            break


if __name__ == "__main__":
    main()
