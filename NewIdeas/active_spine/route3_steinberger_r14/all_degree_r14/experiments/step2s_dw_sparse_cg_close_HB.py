#!/usr/bin/env python3
"""
Step 2S: Joint Dantzig-Wolfe Convex-Hull Seam (`alpha[0..3]`) + Ultra-Sparse Support-Locked
Column-Generation Global Exact-Z `(H U B) + I` Closure!

Unites Direction 1 (Convex-Hull Seam Projection over 4 certified `I`-feasible extreme points)
with Direction 2 (Bit-Parallel C++ Multi-Cut B&B + Exact-Z Closure):
  1. Uses all 4 airtight `dist >= 2`-sound `I`-extreme points (`minimax_seam`, `5926_coupled`,
     `4557_7k_active`, `ep_01`), each with exact tightened `(beta_E, beta_F, tau)`, adding
     only 4 convex-combination vars `alpha >= 0, sum(alpha) == 1` right inside the Master LP!
  2. Seeds the exact 3-vertex cluster shells `(S1, S2)` (`d=6 [5,5,7,5,6,9]`, `d=5 [5,5,6,9,6]`)
     into startup so `alpha*` automatically balances `be_max` and `avg3 < 0.590` from O1.I1!
  3. Tiered sparsity on O1.I1 (`1x` pure 3-grams, `4x` `sp[0,4,5,6]` 1-ring, `15x` bool-hf,
     `30x` nonbool-hf) + LOCKS ALL unused Tier 1/2/3 schemas after O1.I1 (`Kc ~ 1,800` cols ->
     `3-6s` per IPM solve, ZERO `sp[0,4,5,6]` or `.hat`/`.fan` rule explosion!).
  4. Dual column-generation unlocks `+40` frozen columns (preferring lower-complexity tiers!)
     whenever `z > 1e-5` after relaxing trust-region `delta` and interior `margin`.
  5. Upon `0` open globally: exports BOTH `joint_HBI_dw_final_coupled.npz` -> zero-float exact-Z
     `all_degree_r14/clamped_I_coupled_exact_int.npz` AND `all_degree_r14/phi_HB_coupled_exact_int.json`!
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
from scipy.sparse import csc_matrix, csr_matrix, hstack, vstack as sp_vstack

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
from phase11_strict_closure_lp import E_BC, REV_E_BC
from solve_clamped_I_fixed_t_seam import phi_rsst8
from solve_joint_HBI_420_seam_lp import edge5_key_from_s10, face_type_key
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_static_5g_envelope,
    cpp_cp5,
    cpp_eval_words_per_shift,
    exact_seam_terms_for_word,
)

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
SHELLS_BASE = EXP / "step2q_final_coupled_shells.json"
VEC_BASE_PKL = EXP / "hb_airtight_8367_135k_vec_cache.pkl"
COUPLED_SHELLS = EXP / "step2s_dw_coupled_shells.json"
SCALE_FIN = 720720
CAP_5G = 0.590
W_RAD = 1.80
CERT_D10_14 = -0.050
SEAM_LP_CUSHION = 0.000015  # >= 4 / 720,720 so exact-Z upward rounding ALWAYS <= LP seam!

EP_PATHS = [
    EXP / "joint_HBI_minimax_seam.npz",
    EXP / "joint_HBI_5926_coupled.npz",
    EXP / "joint_HBI_4557_7k_active.npz",
    EXP / "dw_extreme_points/ep_01.npz",
]


def load_tightened_eps():
    paths = (
        list(EP_PATHS)
        + [p for p in sorted(EXP.glob("joint_HBI_ep*_dw.npz")) if p not in EP_PATHS]
        + [p for p in sorted(EXP.glob("joint_HBI_oneshot_r*_dw.npz")) if p not in EP_PATHS]
    )
    ref = np.load(paths[0])
    eks = [(int(r[0]), int(r[1]), (int(r[2]), int(r[3])), (int(r[4]), int(r[5]))) for r in ref["edge5_keys"].tolist()]
    fks = [(int(r[0]), int(r[1]), int(r[2])) for r in ref["face12_keys"].tolist()]
    ep_data = []
    for p in paths:
        z = np.load(p)
        be_orig = z["beta_E"].astype(np.float64)
        tau = (z["tau"] if "tau" in z else z["tau_55q8"]).astype(np.float64)
        bc = z["bc"].astype(np.float64)
        be_t = {ek: None for ek in eks}
        for sk_r, pv in zip(ref["s_keys"].tolist(), z["phi"].tolist()):
            sk = tuple(int(x) for x in sk_r)
            if sk[1] == 5 and max(sk[4], sk[5]) <= 6:
                continue
            ek = edge5_key_from_s10(sk)
            r8 = phi_rsst8(sk)
            req = r8 - float(pv)
            if be_t[ek] is None or req > be_t[ek]:
                be_t[ek] = req
            for s_o in (sk, (sk[0], sk[1], sk[3], sk[2], sk[5], sk[4], sk[7], sk[6], sk[9], sk[8])):
                e10 = (s_o[0], s_o[1], s_o[2], s_o[3], s_o[4], s_o[5], s_o[6], s_o[7],
                       s_o[8] if s_o[2] == 5 else 0, s_o[9] if s_o[3] == 5 else 0)
                if e10 in E_BC:
                    for bci in (0, 1):
                        be_t[ek] = max(be_t[ek], r8 - (float(pv) + float(bc[bci])))
                    break
                if e10 in REV_E_BC:
                    for bci in (2, 3):
                        be_t[ek] = max(be_t[ek], r8 - (float(pv) + float(bc[bci])))
                    break
        be_v = np.array([be_t[ek] if be_t[ek] is not None else be_orig[i] for i, ek in enumerate(eks)], dtype=np.float64)
        bf_t = {fk: 0.0 for fk in fks}
        for kk, vk in (("a5_keys", "al5"), ("a6_keys", "al6"), ("a7_keys", "al7"), ("p_keys", "psi")):
            for kr, vv in zip(ref[kk].tolist(), z[vk].tolist()):
                fk = face_type_key(int(kr[0]), int(kr[1]), int(kr[2]))
                if fk is not None and -float(vv) > bf_t[fk]:
                    bf_t[fk] = -float(vv)
        bf_v = np.array([bf_t[fk] for fk in fks], dtype=np.float64)
        # Cushion integer representation used for LP seam coefficients (guarantees exact-Z rounded seam <= LP!)
        be_lp = {eks[i]: int(math.ceil(float(be_v[i]) * SCALE_FIN)) + 1 for i in range(len(eks))}
        bf_lp = {fks[i]: max(0, 2 * (int(math.ceil(float(bf_v[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))}
        tau_lp = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau.tolist()]
        ep_data.append({
            "name": p.name, "path": p, "be": be_v, "bf": bf_v, "tau": tau,
            "be_lp": be_lp, "bf_lp": bf_lp, "tau_lp": tau_lp,
        })
    return ref, eks, fks, ep_data


def main() -> None:
    t0 = time.time()
    ref_npz, eks, fks, ep_data = load_tightened_eps()
    M = len(ep_data)
    cap_5g = CAP_5G

    hb_basis, hb_w0, n_base_8088, _ = build_airtight_hb_basis_8367()
    K = len(hb_basis)
    unit_rules = lp.expand_basis_unit_rules(hb_basis)
    env_k, grid_rows = build_static_5g_envelope(hb_basis, unit_rules)

    # 4 complexity tiers: 0=pure 3-gram (sp[1,2,3] only), 1=1-ring sp[0,4,5,6], 2=bool-hf, 3=nonbool-hf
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
    tier_sp_mult = np.array([1.0, 4.0, 15.0, 30.0])[tier]
    tier_anc_mult = np.array([1.0, 2.0, 5.0, 8.0])[tier]
    tier_unlock_prio = np.array([4.0, 2.0, 1.5, 1.0])[tier]
    print(
        f"=== STEP 2S (DW M={M} EPs + ULTRA-SPARSE COL-GEN, cap={cap_5g}): K={K} "
        f"tiers={dict(sorted(Counter(tier.tolist()).items()))} ===",
        flush=True,
    )

    unit_by_nu = defaultdict(list)
    for k_idx, rls in enumerate(unit_rules):
        unit_by_nu[rls[0][0]].append((k_idx, rls))

    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]
    rsst8_plain = defaultdict(list)
    for rl in rsst8_rls_10:
        rsst8_plain[rl[0]].append(rl)

    word_fitter_cache: dict[tuple[int, tuple[int, ...]], tuple[list, list]] = {}

    def get_word_matches(d: int, lk_t: tuple[int, ...]):
        cached = word_fitter_cache.get((d, lk_t))
        if cached is not None:
            return cached
        lk = list(lk_t)
        fit = gfp._make_sym_fitter(d, lk)
        r8_m = []
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None:
                        r8_m.append((-f[0] / 10.0, f[1]))
        for i in range(d):
            L = lk[i]
            if L <= 7:
                for rl in rsst8_plain.get(L, ()):
                    f = fit(False, i, rl)
                    if f is not None:
                        r8_m.append((+f[0] / 10.0, f[1]))
        b_m = []
        if d <= 8 and d in unit_by_nu:
            for col, rls in unit_by_nu[d]:
                for i in range(d):
                    for rl in rls:
                        rs = fit(True, i, rl)
                        if rs is not None:
                            b_m.append((col, -1.0, rs[1]))
        for i in range(d):
            nu_i = lk[i]
            if nu_i in unit_by_nu:
                for col, rls in unit_by_nu[nu_i]:
                    for rl in rls:
                        rs = fit(False, i, rl)
                        if rs is not None:
                            b_m.append((col, +1.0, rs[1]))
        res = (r8_m, b_m)
        word_fitter_cache[(d, lk_t)] = res
        return res

    def vectorize_fast_grouped(items: list[tuple[int, list[int], dict[int, int]]]) -> list[tuple[dict[int, float], float]]:
        out = [None] * len(items)
        by_w = defaultdict(list)
        for idx, (d, lk, _sh) in enumerate(items):
            by_w[(d, tuple(lk))].append(idx)
        for (d, lk_t), idxs in by_w.items():
            r8_m, b_m = get_word_matches(d, lk_t)
            base_d = float(6 - d)
            for idx in idxs:
                sh_i = items[idx][2]
                tot = base_d
                for val, cnds in r8_m:
                    if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                        tot += val
                rd: dict[int, float] = {}
                for col, sgn, cnds in b_m:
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

    # Per-EP seam term caches (M=4)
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
            tot = 0
            for w_s, cs_s in terms:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs_s):
                    tot += w_s
            out.append(tot / SCALE_FIN)
        return out

    def blended_seam_int(alpha: np.ndarray):
        be_b = sum(float(alpha[m]) * ep_data[m]["be"] for m in range(M))
        bf_b = sum(float(alpha[m]) * ep_data[m]["bf"] for m in range(M))
        tau_b = sum(float(alpha[m]) * ep_data[m]["tau"] for m in range(M))
        be_int = {eks[i]: int(math.ceil(float(be_b[i]) * SCALE_FIN)) + 1 for i in range(len(eks))}
        bf_int = {fks[i]: max(0, 2 * (int(math.ceil(float(bf_b[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))}
        tau_int = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau_b.tolist()]
        return be_b, bf_b, tau_b, (be_int, bf_int, tau_int)

    shells_raw = json.loads(SHELLS_BASE.read_text(encoding="utf-8"))
    vec_loaded = pickle.loads(VEC_BASE_PKL.read_bytes())
    assert len(shells_raw) == len(vec_loaded)

    shell_rows: list[dict[int, float]] = []
    shell_b0: list[float] = []
    shell_seams: list[list[float]] = []
    shell_d_list: list[int] = []
    shell_hard: list[float] = []
    raw_shell_store: list[dict] = []
    seen_sh: set[tuple] = set()
    act_by_d: dict[int, set[tuple[int, ...]]] = {d: set() for d in range(5, 15)}

    def dicts_to_csr(rows_list: list[dict[int, float]]) -> csr_matrix:
        if not rows_list:
            return csr_matrix((0, K), dtype=np.float64)
        indptr = [0]; indices = []; data = []
        for rd in rows_list:
            for k, v in rd.items():
                indices.append(k); data.append(v)
            indptr.append(len(indices))
        return csr_matrix((np.array(data, dtype=np.float64), np.array(indices, dtype=np.int32), np.array(indptr, dtype=np.int32)), shape=(len(rows_list), K))

    for w, (rd, b0) in zip(shells_raw, vec_loaded):
        d = int(w["d"]); lk = [int(x) for x in w["link"]]
        if d <= 7 and max(lk) <= 7:
            continue
        sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
        key = (d, tuple(lk), tuple(sorted((vc, g) for vc, g in sh_i.items() if g <= 8)))
        if key in seen_sh:
            continue
        seen_sh.add(key)
        shell_rows.append(rd)
        shell_b0.append(b0)
        shell_seams.append(shell_ep_seams(d, lk, sh_i))
        shell_d_list.append(d)
        shell_hard.append(0.0 if d <= 9 else CERT_D10_14)
        raw_shell_store.append(w)
        if d in act_by_d:
            act_by_d[d].add(tuple(lk))

    S_csr = dicts_to_csr(shell_rows)
    b0_arr = np.array(shell_b0, dtype=np.float64)
    Seam_mat = np.array(shell_seams, dtype=np.float64)  # (N, M)
    d_arr = np.array(shell_d_list, dtype=np.int32)
    hard_arr = np.array(shell_hard, dtype=np.float64)
    active_set: set[int] = set(range(0, len(shell_rows), 9))  # ~15k uniform seed

    def add_shells_batch(items) -> int:
        nonlocal S_csr, b0_arr, Seam_mat, d_arr, hard_arr
        to_eval = []
        for w in items:
            d, lk, sh = int(w["d"]), [int(x) for x in w["link"]], w["witness_shell"]
            if d <= 7 and max(lk) <= 7:
                continue
            sh_i = {int(k): int(v) for k, v in sh.items()}
            key = (d, tuple(lk), tuple(sorted((vc, g) for vc, g in sh_i.items() if g <= 8)))
            if key in seen_sh:
                continue
            seen_sh.add(key)
            to_eval.append((d, lk, sh_i))
        if not to_eval:
            return 0
        flat = vectorize_fast_grouped(to_eval)
        new_rds, new_b0, new_seams, new_d, new_hard = [], [], [], [], []
        base_idx = len(shell_rows)
        for j_i, ((d, lk, sh_i), (row_d, b0)) in enumerate(zip(to_eval, flat)):
            sm = shell_ep_seams(d, lk, sh_i)
            h_eff = 0.0 if d <= 9 else CERT_D10_14
            shell_rows.append(row_d)
            shell_b0.append(b0)
            shell_seams.append(sm)
            shell_d_list.append(d)
            shell_hard.append(h_eff)
            raw_shell_store.append({"d": d, "link": lk, "witness_shell": {str(k): v for k, v in sh_i.items()}})
            if d in act_by_d:
                act_by_d[d].add(tuple(lk))
            new_rds.append(row_d)
            new_b0.append(b0)
            new_seams.append(sm)
            new_d.append(d)
            new_hard.append(h_eff)
            active_set.add(base_idx + j_i)
        S_csr = sp_vstack([S_csr, dicts_to_csr(new_rds)], format="csr")
        b0_arr = np.concatenate([b0_arr, np.array(new_b0, dtype=np.float64)])
        Seam_mat = np.vstack([Seam_mat, np.array(new_seams, dtype=np.float64)])
        d_arr = np.concatenate([d_arr, np.array(new_d, dtype=np.int32)])
        hard_arr = np.concatenate([hard_arr, np.array(new_hard, dtype=np.float64)])
        return len(to_eval)

    # Seed the exact 3-vertex cluster shells (S1, S2) right at startup so alpha* kills avg3 > 0.59 on O1.I1!
    n_seed = add_shells_batch([
        {"d": 6, "link": [5, 5, 7, 5, 6, 9], "witness_shell": {"100": 5, "101": 7, "102": 7, "103": 7, "104": 5, "105": 6, "206": 7, "207": 7, "212": 7}},
        {"d": 5, "link": [5, 5, 6, 9, 6],    "witness_shell": {"100": 7, "101": 7, "102": 6, "103": 6, "104": 7, "206": 7, "212": 7}},
    ])
    print(f"Loaded {len(shell_rows):,} cached shells (+{n_seed} S1/S2 cluster seeds, active={len(active_set):,}) [{time.time()-t0:.1f}s]", flush=True)

    # Start O1.I1 with ALL 8,367 cols (tiered L1 sparsity picks the cleanest support!), then LOCK after O1.I1!
    allowed_mask = np.ones(K, dtype=bool)
    alpha_prev = np.array([0.50, 0.25, 0.25, 0.00], dtype=np.float64)
    w_prev = hb_w0.copy()

    def solve_master_dw_cg(
        w_anchor: np.ndarray,
        alpha_anchor: np.ndarray,
        margin_d58: float = 0.001,
        margin_d9: float = 0.010,
        lam_anc: float = 0.25,
        lam_alpha: float = 5.0,
        use_sp_mult: bool = False,
        delta: float = W_RAD,
        w_rad_box: float = W_RAD,
        exact_all: bool = False,
    ):
        """Fast column-sliced DW+CG Master LP jointly optimizing `(w[Kc], alpha[M])`!"""
        nonlocal active_set
        hard_eff = hard_arr.copy()
        if margin_d58 > 0.0:
            hard_eff = np.where(d_arr <= 8, -margin_d58, hard_eff)
        if margin_d9 > 0.0:
            hard_eff = np.where(d_arr == 9, -margin_d9, hard_eff)

        act_cols = np.flatnonzero(allowed_mask)
        Kc = len(act_cols)
        col_map = {int(k): i for i, k in enumerate(act_cols.tolist())}
        fixed_mask = ~allowed_mask
        w_fixed = np.where(fixed_mask, hb_w0, 0.0)
        fixed_shift_sh = S_csr @ w_fixed

        act_env_orig = [i for i, k in enumerate(env_k) if allowed_mask[k]]
        env_orig_to_local = {orig_i: loc_i for loc_i, orig_i in enumerate(act_env_orig)}
        n_env_loc = len(act_env_orig)

        # Layout: w[Kc], alpha[M], z[1], u_env[n_env_loc], t_w[Kc if use_anc], t_a[M if use_anc]
        off_al = Kc
        off_z = Kc + M
        off_u = off_z + 1
        off_tw = off_u + n_env_loc
        use_anc = (lam_anc > 0.0)
        off_ta = off_tw + (Kc if use_anc else 0)
        nvars = off_ta + (M if use_anc else 0)

        bnds = [
            (max(float(hb_w0[k]) - w_rad_box, float(w_anchor[k]) - delta), min(float(hb_w0[k]) + w_rad_box, float(w_anchor[k]) + delta))
            for k in act_cols.tolist()
        ]
        bnds += [(0.0, 1.0)] * M + [(0.0, None)] + [(0.0, None)] * n_env_loc
        if use_anc:
            bnds += [(0.0, None)] * Kc + [(0.0, None)] * M

        c = np.zeros(nvars, dtype=float)
        c[off_z] = 10000.0 if use_anc else 1.0
        # Slight preference for EP0 (minimax low-be_max) on O1.I1 to avoid +0.80 spikes!
        if use_sp_mult:
            c[off_al + 0] = -0.50
        if use_anc:
            mult_v = tier_sp_mult if use_sp_mult else tier_anc_mult
            for loc_i, k in enumerate(act_cols.tolist()):
                c[off_tw + loc_i] = lam_anc * float(mult_v[k])
            for m in range(M):
                c[off_ta + m] = lam_alpha

        ri_s, cj_s, vl_s, rb_s = [], [], [], []
        rs = 0
        for loc_i, orig_i in enumerate(act_env_orig):
            k = env_k[orig_i]
            ri_s.extend([rs, rs]); cj_s.extend([col_map[k], off_u + loc_i]); vl_s.extend([1.0, -1.0]); rb_s.append(0.0); rs += 1
        for rd in grid_rows:
            rhs_g = cap_5g; any_act = False
            for (kind, idx_v), val in rd.items():
                if kind == "w":
                    if allowed_mask[idx_v]:
                        ri_s.append(rs); cj_s.append(col_map[idx_v]); vl_s.append(val); any_act = True
                    else:
                        rhs_g -= val * float(hb_w0[idx_v])
                else:
                    loc_e = env_orig_to_local.get(idx_v)
                    if loc_e is not None:
                        ri_s.append(rs); cj_s.append(off_u + loc_e); vl_s.append(val); any_act = True
                    else:
                        rhs_g -= val * max(0.0, float(hb_w0[env_k[idx_v]]))
            if any_act:
                ri_s.append(rs); cj_s.append(off_z); vl_s.append(-1.0); rb_s.append(rhs_g); rs += 1
        if use_anc:
            for loc_i, k in enumerate(act_cols.tolist()):
                wa = float(w_anchor[k])
                ri_s.extend([rs, rs]); cj_s.extend([loc_i, off_tw + loc_i]); vl_s.extend([1.0, -1.0]); rb_s.append(wa); rs += 1
                ri_s.extend([rs, rs]); cj_s.extend([loc_i, off_tw + loc_i]); vl_s.extend([-1.0, -1.0]); rb_s.append(-wa); rs += 1
            for m in range(M):
                aa = float(alpha_anchor[m])
                ri_s.extend([rs, rs]); cj_s.extend([off_al + m, off_ta + m]); vl_s.extend([1.0, -1.0]); rb_s.append(aa); rs += 1
                ri_s.extend([rs, rs]); cj_s.extend([off_al + m, off_ta + m]); vl_s.extend([-1.0, -1.0]); rb_s.append(-aa); rs += 1
        A_st = csc_matrix((vl_s, (ri_s, cj_s)), shape=(rs, nvars))
        b_st = np.array(rb_s, dtype=np.float64)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0], dtype=np.float64)

        S_sub = S_csr[:, act_cols].tocsr()
        max_subs = 10 if exact_all else 6
        w_full = hb_w0.copy(); alpha_sol = alpha_anchor.copy(); z_lp = 0.0; res = None; act_list = []

        for sub_it in range(1, max_subs + 1):
            ts_s = time.time()
            act_list = sorted(active_set)
            n_a = len(act_list)
            S_coo = S_sub[act_list].tocoo()
            sm_act = Seam_mat[act_list]
            # Build A_sh = [S_sub[act], Seam_mat[act], -1_z]
            sm_r, sm_c = np.nonzero(sm_act)
            sm_v = sm_act[sm_r, sm_c]
            A_sh = csc_matrix(
                (np.concatenate([S_coo.data, sm_v, np.full(n_a, -1.0)]),
                 (np.concatenate([S_coo.row, sm_r.astype(np.int32), np.arange(n_a, dtype=np.int32)]),
                  np.concatenate([S_coo.col, (off_al + sm_c).astype(np.int32), np.full(n_a, off_z, dtype=np.int32)]))),
                shape=(n_a, nvars),
            )
            rhs_sh = hard_eff[act_list] - b0_arr[act_list] - fixed_shift_sh[act_list]
            res = linprog(c, A_ub=sp_vstack([A_sh, A_st], format="csc"), b_ub=np.concatenate([rhs_sh, b_st]), A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm")
            assert res.success, f"LP failed: {res.message}"
            w_loc = res.x[:Kc]; alpha_sol = np.clip(res.x[off_al:off_al + M], 0.0, 1.0)
            alpha_sol = alpha_sol / max(1e-12, float(alpha_sol.sum()))
            z_lp = float(res.x[off_z])
            w_full = hb_w0.copy(); w_full[act_cols] = w_loc
            tot_q = (S_sub @ w_loc) + (Seam_mat @ alpha_sol) + fixed_shift_sh + b0_arr
            viols = tot_q - hard_eff
            viols_true = tot_q - hard_arr
            bad_eff = np.flatnonzero(viols > max(1e-4, z_lp + 1e-4))
            bad_true = np.flatnonzero(viols_true > max(1e-4, z_lp + 1e-4))
            print(
                f"    [DW sub {sub_it} m={margin_d58:.4f}/{margin_d9:.3f} d={delta:.2f}] act={n_a:5d} Kc={Kc} z={z_lp:+.6f} "
                f"max_t={float(viols_true.max()):+.5f} bad_t={len(bad_true):4d} a={[round(float(x),2) for x in alpha_sol]} ({time.time()-ts_s:.1f}s)",
                flush=True,
            )
            if exact_all:
                if len(bad_eff) == 0:
                    break
                take = 4000 if sub_it < 4 else len(bad_eff)
                add_idx = bad_eff[np.argsort(-viols[bad_eff])[:take]] if len(bad_eff) > take else bad_eff
                active_set.update(add_idx.tolist())
            else:
                if len(bad_true) > 0:
                    take = min(3500, len(bad_true))
                    add_idx = bad_true[np.argsort(-viols_true[bad_true])[:take]]
                    active_set.update(add_idx.tolist())
                    if z_lp > 1e-4 and sub_it >= 2:
                        break
                elif len(bad_eff) > 0:
                    take = min(1500, len(bad_eff))
                    add_idx = bad_eff[np.argsort(-viols[bad_eff])[:take]]
                    active_set.update(add_idx.tolist())
                    break
                else:
                    break

        if len(active_set) > 19500 and z_lp < 1e-5:
            viols_end = (S_csr @ w_full) + (Seam_mat @ alpha_sol) + b0_arr - hard_eff
            newest = set(range(max(0, len(shell_rows) - 4000), len(shell_rows)))
            tightest = set(int(i) for i in np.argsort(-viols_end)[:11500])
            active_set = newest | tightest
        return w_full, alpha_sol, z_lp, res, act_list

    def unlock_columns_tiered(res, act_list: list[int], n_unlock: int = 50, force_batch: bool = False) -> int:
        frozen = np.flatnonzero(~allowed_mask)
        if len(frozen) == 0:
            return 0
        picked = np.array([], dtype=int)
        max_rc = 0.0
        if not force_batch and res is not None and res.ineqlin is not None and res.ineqlin.marginals is not None:
            y_sh = res.ineqlin.marginals[:len(act_list)]
            rc = np.abs(y_sh @ S_csr[act_list][:, frozen])
            prio = rc * tier_unlock_prio[frozen]
            nz = np.flatnonzero(prio > 1e-6)
            if len(nz) > 0:
                order = nz[np.argsort(-prio[nz])[:n_unlock]]
                picked = frozen[order]
                max_rc = float(rc[order[0]])
        if len(picked) == 0:
            # Prefer unlocking lowest-tier frozen cols first!
            for tr in (0, 1, 2, 3):
                pool = frozen[tier[frozen] == tr]
                if len(pool) > 0:
                    picked = pool[:min(300, len(pool))]
                    break
        allowed_mask[picked] = True
        print(f"  *** TIERED COL-GEN UNLOCKED +{len(picked)} cols (max_rc={max_rc:.3f}, force={force_batch}, now Kc={allowed_mask.sum()}, t={dict(sorted(Counter(tier[allowed_mask].tolist()).items()))}) ***", flush=True)
        return len(picked)

    w_ckpt = EXP / "step2s_dw_w_ckpt.npy"
    a_ckpt = EXP / "step2s_dw_alpha_ckpt.npy"
    w_cur = w_prev.copy()
    alpha_cur = alpha_prev.copy()
    CERT_D10_14_Z = int(round(CERT_D10_14 * SCALE_FIN))
    last_open_w = 999999
    cur_m58 = 0.0020
    cur_m9 = 0.0150

    for outer in range(1, 15):
        print(f"\n=== OUTER ROUND {outer} (shells={len(shell_rows):,}, active={len(active_set):,}, Kc={allowed_mask.sum()}, m={cur_m58:.4f}/{cur_m9:.3f}) ===", flush=True)
        for it in range(1, 100):
            ts_it = time.time()
            need_exact = (outer == 1 and it == 1) or (last_open_w <= 30)
            if outer == 1 and it == 1:
                w_lp, a_lp, z_lp, res_p, act_l = solve_master_dw_cg(
                    hb_w0, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                    lam_anc=0.01, lam_alpha=0.0, use_sp_mult=True, delta=W_RAD, exact_all=True,
                )
            else:
                w_lp, a_lp, z_lp, res_p, act_l = solve_master_dw_cg(
                    w_prev, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                    lam_anc=0.25, lam_alpha=5.0, use_sp_mult=False, delta=0.25, exact_all=need_exact,
                )
                if z_lp > 1e-5:
                    w_lp, a_lp, z_lp, res_p, act_l = solve_master_dw_cg(
                        w_prev, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                        lam_anc=0.20, lam_alpha=2.0, use_sp_mult=False, delta=W_RAD, exact_all=need_exact,
                    )
            if z_lp > 1e-5 and (cur_m9 > 0.0 or cur_m58 > 0.0):
                for nm58, nm9 in ((0.001, 0.005), (0.0003, 0.001), (0.0, 0.0)):
                    if nm58 < cur_m58 or nm9 < cur_m9:
                        cur_m58, cur_m9 = min(cur_m58, nm58), min(cur_m9, nm9)
                        w_lp, a_lp, z_lp, res_p, act_l = solve_master_dw_cg(
                            w_prev, alpha_prev, margin_d58=cur_m58, margin_d9=cur_m9,
                            lam_anc=0.15, lam_alpha=1.0, use_sp_mult=False, delta=W_RAD, exact_all=need_exact,
                        )
                        if z_lp <= 1e-5:
                            break
            if z_lp > 1e-5:
                prev_z = z_lp
                while z_lp > 1e-5 and int((~allowed_mask).sum()) > 0:
                    if unlock_columns_tiered(res_p, act_l, n_unlock=60, force_batch=False) == 0:
                        break
                    w_lp, a_lp, z_lp, res_p, act_l = solve_master_dw_cg(
                        w_prev, alpha_prev, margin_d58=0.0, margin_d9=0.0,
                        lam_anc=0.12, lam_alpha=0.5, use_sp_mult=False, delta=2.0, w_rad_box=2.0, exact_all=False,
                    )
                    if z_lp >= prev_z - 1e-5:
                        if unlock_columns_tiered(res_p, act_l, n_unlock=300, force_batch=True) == 0:
                            break
                        w_lp, a_lp, z_lp, res_p, act_l = solve_master_dw_cg(
                            w_prev, alpha_prev, margin_d58=0.0, margin_d9=0.0,
                            lam_anc=0.08, lam_alpha=0.2, use_sp_mult=False, delta=2.0, w_rad_box=2.0, exact_all=False,
                        )
                    prev_z = z_lp
                if z_lp > 1e-5:
                    allowed_mask[:] = True
                    w_lp, a_lp, z_lp, res_p, act_l = solve_master_dw_cg(
                        hb_w0, alpha_prev, margin_d58=0.0, margin_d9=0.0,
                        lam_anc=0.0, lam_alpha=0.0, use_sp_mult=False, delta=2.0, w_rad_box=2.0, exact_all=True,
                    )
                if z_lp > 1e-5:
                    COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                    print(f"  *** GENUINE DW+FULL-BASIS DUAL BARRIER z_pure = {z_lp:+.6f}!! ***", flush=True)
                    return
                cur_m58 = 0.0005; cur_m9 = 0.0030

            # Right after O1.I1 cold start: LOCK ALL UNUSED TIER 1/2/3 SCHEMAS (`Kc ~ 1,600` -> `3-5s` IPM!!)
            if outer == 1 and it == 1 and z_lp <= 1e-5:
                allowed_mask = (tier == 0) | (np.abs(w_lp) > 1e-4)
                print(
                    f"  *** LOCKED ULTRA-SPARSE SUPPORT AFTER O1.I1: Kc={allowed_mask.sum()} "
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
            mw = 2 if last_open_w > 120 else 4
            ts_bb = time.time()
            all_op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws_in, n_threads=4, max_wits=mw, seam_theta=seam_theta)
            dt_bb = time.time() - ts_bb
            op_words_cnt = len({(w["d"], tuple(w["link"])) for w in all_op})
            last_open_w = op_words_cnt
            mq1 = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] <= 7), default=0.0)
            mq89 = max((w["witness_q_with_seam"] / SCALE_FIN for w in all_op if w["d"] >= 8), default=0.0)
            ts_vec = time.time()
            added = add_shells_batch(all_op)
            dt_vec = time.time() - ts_vec
            by_d = Counter(w["d"] for w in all_op)
            print(
                f"  [O{outer}.I{it:2d}] ns={len(shell_rows):6d} act={len(active_set):5d} Kc={allowed_mask.sum():4d} z={z_lp:+.5f} dl1={dl1:6.2f} rls={len(comb_rls):4d} "
                f"a={[round(float(x),2) for x in alpha_cur]} max_q(d1={mq1:+.4f},d8+={mq89:+.4f}) open_w={op_words_cnt:4d} wits={len(all_op):4d} {dict(sorted(by_d.items()))} +{added} "
                f"(lp={dt_lp:.0f}s bb={dt_bb:.0f}s vec={dt_vec:.0f}s) [{time.time()-t0:.1f}s]",
                flush=True,
            )
            if it % 5 == 0:
                COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
            if len(all_op) == 0:
                COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                print(f"  *** INNER CONVERGED TO 0 OPEN AT [O{outer}.I{it}]!! ***", flush=True)
                break
            if added == 0:
                w_lp, a_lp, z_lp, _, _ = solve_master_dw_cg(
                    w_prev, alpha_prev, margin_d58=max(cur_m58, 0.0005), margin_d9=max(cur_m9, 0.001),
                    lam_anc=0.05, lam_alpha=1.0, delta=W_RAD, exact_all=True,
                )
                w_prev = w_lp; w_cur = w_lp; alpha_prev = a_lp; alpha_cur = a_lp
                break

        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT C++ VERIFICATION (node_cap=0, exact I_cond seam) ---", flush=True)
        be_b, bf_b, tau_b, seam_theta = blended_seam_int(alpha_cur)
        be_int, bf_int, tau_int = seam_theta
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
            # 1. Save blended I-half .npz and run exact-Z certification -> clamped_I_coupled_exact_int.npz!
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

            # 2. Save phi_HB_coupled_exact_int.json with BIT-IDENTICAL seam!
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
                "tau_int": tau_int,
                "beta_E_int": {f"{k[0]},{k[1]},{k[2][0]},{k[2][1]},{k[3][0]},{k[3][1]}": v for k, v in sorted(be_int.items())},
                "beta_F_int": {f"{k[0]},{k[1]},{k[2]}": v for k, v in sorted(bf_int.items())},
                "verified_word_counts": word_counts,
                "n_schemas": len(all_sc),
                "n_oriented_rules": len(rsst8_rls_S) + len(cert_rls),
                "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in all_sc],
                "wall_seconds": round(time.time() - t0, 1),
            }, indent=2), encoding="utf-8")
            print(f"*** SAVED {out_j} & clamped_I_coupled_exact_int.npz!! ***", flush=True)
            break

        added_g = add_shells_batch(op_g)
        COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
        print(f"    Added {added_g} newly opened outer words -> continuing!", flush=True)
        last_open_w = len({(w["d"], tuple(w["link"])) for w in op_g})
        if added_g == 0 and outer > 0:
            break


if __name__ == "__main__":
    main()
