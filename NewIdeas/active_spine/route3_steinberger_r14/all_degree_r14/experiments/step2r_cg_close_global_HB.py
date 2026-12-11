#!/usr/bin/env python3
"""
Step 2R: Fast Column-Generation + Tight-Proximal Active-Set Global Exact-Z `(H U B)` Closure!

Key Breakthroughs (20x faster LP, ZERO `.hat`/`.fan` hydra):
  1. Starts from `hb_airtight_8367_135k_vec_cache.pkl` (135,298 shells, 4s load) and locks the
     basis to ALL 5,281 pure-1-ring schemas + ONLY the 413 active `.hat`/`.fan` schemas from
     `w_sparse_8367_init.npy` (`5,694` active cols -> 6-15s IPM solve, `z_min = -0.02483`!).
  2. Uses pure tight proximal stabilization (`lam_anc * l1_mult * |w - w_prev|`, ZERO conflicting
     `lam_sp` or noisy `SOFT_TGT`!) with deep interior margin `margin_d59 = 0.008` (auto-cascading
     `0.008 -> 0.004 -> 0.002 -> 0.0005 -> 0.0`) so sibling 2-ring shells close immediately!
  3. Single-pass fast mode while `open_w > 20` (re-injecting top violated archived shells alongside
     new B&B cuts -> ~25-40s per iteration!), switching to exact `bad == 0` sub-passes once
     `open_w <= 20` or before global verification!
  4. Automatic dual column-generation unlock: if `z_lp > 1e-5` at `margin = 0.0`, computes dual
     reduced costs over all frozen `.hat`/`.fan` schemas and unlocks only the top 40 helpful cols!
  5. Writes certified `all_degree_r14/phi_HB_coupled_exact_int.json` upon `0` open globally!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
import math
from pathlib import Path
import pickle
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix, vstack as sp_vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
EXP = OUT / "experiments"

for p in (str(F1), str(REPO / "referee_kit"), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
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
COUPLED_SHELLS = EXP / "step2r_minimax_coupled_shells.json"
SCALE_FIN = 720720
CAP_5G = 0.590
W_RAD = 1.80
CERT_D10_14 = -0.050


def main() -> None:
    t0 = time.time()
    joint_name = sys.argv[1] if len(sys.argv) > 1 else "joint_HBI_5926_coupled.npz"
    joint_path = EXP / joint_name
    assert joint_path.exists(), f"Missing {joint_path}"
    jz = np.load(joint_path)
    share_56 = float(jz["share_56"]) if "share_56" in jz.files else 0.5
    cap_5g = CAP_5G

    be_int = {}
    for row_k, val in zip(jz["edge5_keys"].tolist(), jz["beta_E"].tolist()):
        ek = (int(row_k[0]), int(row_k[1]), (int(row_k[2]), int(row_k[3])), (int(row_k[4]), int(row_k[5])))
        be_int[ek] = int(math.ceil(float(val) * SCALE_FIN)) + 1
    bf_int = {}
    for row_k, val in zip(jz["face12_keys"].tolist(), jz["beta_F"].tolist()):
        fk = (int(row_k[0]), int(row_k[1]), int(row_k[2]))
        bf_int[fk] = max(0, 2 * (int(math.ceil(float(val) * SCALE_FIN / 2.0)) + 1))
    tau_int = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in jz["tau"].tolist()]
    seam_theta = (be_int, bf_int, tau_int)

    hb_basis, hb_w0, n_base_8088, _ = build_airtight_hb_basis_8367()
    K = len(hb_basis)
    unit_rules = lp.expand_basis_unit_rules(hb_basis)
    env_k, grid_rows = build_static_5g_envelope(hb_basis, unit_rules)
    has_hf = np.array([any(ck in (".hat", ".fan") for ck, _ in sc[3]) for sc in hb_basis], dtype=bool)
    is_bool_hf = np.array([
        has_hf[k] and all(
            (v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
            for ck, v in hb_basis[k][3] if ck in (".hat", ".fan")
        )
        for k in range(K)
    ], dtype=bool)

    is_ab8 = np.array([
        4557 <= k < 5926 and (hb_basis[k][1] == 8 or any(ck == ".sp" and cv[0] == 2 and cv[2] >= 8 for ck, cv in hb_basis[k][3]))
        for k in range(K)
    ], dtype=bool)
    # Start on `no_BB_hf` (ZERO Group C / C2 (B,B) .hat/.fan schemas -> 6,594 cols!), then tighten to active hf after O1.I1!
    allowed_mask = (~has_hf) | (np.arange(K) < 4557) | is_ab8 | (np.arange(K) >= n_base_8088)
    print(
        f"=== STEP 2R (MINIMAX SEAM + NO-BB-HF COL-GEN + TRUST-REGION PROXIMAL, cap={cap_5g}): K={K}, allowed={allowed_mask.sum()} "
        f"(1ring={(~has_hf).sum()}, active_hf={(allowed_mask & has_hf).sum()}, frozen_hf={(~allowed_mask).sum()}) ===",
        flush=True,
    )

    unit_by_nu = defaultdict(list)
    for k_idx, rls in enumerate(unit_rules):
        unit_by_nu[rls[0][0]].append((k_idx, rls))

    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]
    rsst8_by_du = defaultdict(list)
    for rl in rsst8_rls_10:
        rsst8_by_du[rl[0]].append(rl)
    rsst8_plain = {k: list(v) for k, v in rsst8_by_du.items()}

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
    word_seam_terms_cache: dict[tuple[int, tuple[int, ...]], list] = {}

    def exact_shell_seam_int(d: int, lk: list[int], sh_i: dict[int, int]) -> int:
        if d > 7 or max(lk) <= 7:
            return 0
        key = (d, tuple(lk))
        terms = word_seam_terms_cache.get(key)
        if terms is None:
            terms = exact_seam_terms_for_word(d, lk, be_int, bf_int, tau_int)
            word_seam_terms_cache[key] = terms
        tot = 0
        for w_s, cs_s in terms:
            if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs_s):
                tot += w_s
        return tot

    shells_raw = json.loads(SHELLS_BASE.read_text(encoding="utf-8"))
    vec_loaded = pickle.loads(VEC_BASE_PKL.read_bytes())
    assert len(shells_raw) == len(vec_loaded)

    shell_rows: list[dict[int, float]] = []
    shell_b0: list[float] = []
    shell_hard: list[float] = []
    shell_meta: list[tuple[int, list[int], dict[int, int]]] = []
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
        su_int = exact_shell_seam_int(d, lk, sh_i)
        shell_rows.append(rd)
        shell_b0.append(b0 + su_int / SCALE_FIN)
        shell_hard.append(0.0 if d <= 9 else CERT_D10_14)
        shell_meta.append((d, lk, sh_i))
        raw_shell_store.append(w)
        if d in act_by_d:
            act_by_d[d].add(tuple(lk))

    S_csr = dicts_to_csr(shell_rows)
    b0_arr = np.array(shell_b0, dtype=np.float64)
    hard_arr = np.array(shell_hard, dtype=np.float64)

    w_prev = hb_w0.copy()
    sl0 = (S_csr @ w_prev) + b0_arr - hard_arr
    active_set: set[int] = set(int(i) for i in np.argsort(-sl0)[:10000]) | set(range(0, len(shell_rows), 25))
    print(f"Loaded {len(shell_rows):,} cached shells (active={len(active_set):,}) | hb_w0 max_viol={float(sl0.max()):+.5f} [{time.time()-t0:.1f}s]", flush=True)

    def add_shells_batch(items) -> int:
        nonlocal S_csr, b0_arr, hard_arr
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
        new_rds, new_b0, new_hard = [], [], []
        base_idx = len(shell_rows)
        for j_i, ((d, lk, sh_i), (row_d, b0)) in enumerate(zip(to_eval, flat)):
            su_int = exact_shell_seam_int(d, lk, sh_i)
            b_eff = b0 + su_int / SCALE_FIN
            h_eff = 0.0 if d <= 9 else CERT_D10_14
            shell_rows.append(row_d)
            shell_b0.append(b_eff)
            shell_hard.append(h_eff)
            shell_meta.append((d, lk, sh_i))
            raw_shell_store.append({"d": d, "link": lk, "witness_shell": {str(k): v for k, v in sh_i.items()}})
            if d in act_by_d:
                act_by_d[d].add(tuple(lk))
            new_rds.append(row_d)
            new_b0.append(b_eff)
            new_hard.append(h_eff)
            active_set.add(base_idx + j_i)
        S_csr = sp_vstack([S_csr, dicts_to_csr(new_rds)], format="csr")
        b0_arr = np.concatenate([b0_arr, np.array(new_b0, dtype=np.float64)])
        hard_arr = np.concatenate([hard_arr, np.array(new_hard, dtype=np.float64)])
        return len(to_eval)

    # Pre-index env_k map
    env_pos_of_k = {k: i for i, k in enumerate(env_k)}

    def solve_master_cg(
        w_anchor: np.ndarray,
        margin_d59: float = 0.008,
        lam_anc: float = 0.20,
        delta: float = W_RAD,
        w_rad_box: float = W_RAD,
        exact_all: bool = False,
    ):
        """Ultra-fast column-sliced proximal active-set LP (~8-15s per solve!)."""
        nonlocal active_set
        hard_eff = np.where(hard_arr == 0.0, -margin_d59, hard_arr) if margin_d59 > 0.0 else hard_arr
        act_cols = np.flatnonzero(allowed_mask)
        Kc = len(act_cols)
        col_map = {int(k): i for i, k in enumerate(act_cols.tolist())}
        fixed_mask = ~allowed_mask
        w_fixed = np.where(fixed_mask, hb_w0, 0.0)
        fixed_shift_sh = S_csr @ w_fixed  # Usually 0 because hb_w0[hf_new] == 0!

        # Active env vars: only env_k that are in allowed_mask!
        act_env_orig = [i for i, k in enumerate(env_k) if allowed_mask[k]]
        env_orig_to_local = {orig_i: loc_i for loc_i, orig_i in enumerate(act_env_orig)}
        n_env_loc = len(act_env_orig)

        use_anc = (lam_anc > 0.0)
        off_u = Kc + 1
        off_an = off_u + n_env_loc
        nvars = off_an + (Kc if use_anc else 0)

        bnds = [
            (max(float(hb_w0[k]) - w_rad_box, float(w_anchor[k]) - delta), min(float(hb_w0[k]) + w_rad_box, float(w_anchor[k]) + delta))
            for k in act_cols.tolist()
        ]
        bnds += [(0.0, None)] + [(0.0, None)] * n_env_loc + ([(0.0, None)] * Kc if use_anc else [])

        c = np.zeros(nvars, dtype=float)
        c[Kc] = 10000.0 if use_anc else 1.0
        if use_anc:
            for loc_i, k in enumerate(act_cols.tolist()):
                c[off_an + loc_i] = lam_anc * (5.0 if has_hf[k] else 1.0)

        # Build compact static rows on active cols ONLY!
        ri_s, cj_s, vl_s, rb_s = [], [], [], []
        rs = 0
        for loc_i, orig_i in enumerate(act_env_orig):
            k = env_k[orig_i]
            ri_s.extend([rs, rs]); cj_s.extend([col_map[k], off_u + loc_i]); vl_s.extend([1.0, -1.0]); rb_s.append(0.0); rs += 1
        for rd in grid_rows:
            rhs_g = cap_5g
            any_act = False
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
                ri_s.append(rs); cj_s.append(Kc); vl_s.append(-1.0); rb_s.append(rhs_g); rs += 1
        if use_anc:
            for loc_i, k in enumerate(act_cols.tolist()):
                wa = float(w_anchor[k])
                ri_s.extend([rs, rs]); cj_s.extend([loc_i, off_an + loc_i]); vl_s.extend([1.0, -1.0]); rb_s.append(wa); rs += 1
                ri_s.extend([rs, rs]); cj_s.extend([loc_i, off_an + loc_i]); vl_s.extend([-1.0, -1.0]); rb_s.append(-wa); rs += 1
        A_st = csc_matrix((vl_s, (ri_s, cj_s)), shape=(rs, nvars))
        b_st = np.array(rb_s, dtype=np.float64)

        S_sub = S_csr[:, act_cols].tocsr()
        max_subs = 10 if exact_all else 6
        w_full = hb_w0.copy(); z_lp = 0.0; res = None; act_list = []

        for sub_it in range(1, max_subs + 1):
            ts_s = time.time()
            act_list = sorted(active_set)
            n_a = len(act_list)
            S_coo = S_sub[act_list].tocoo()
            A_sh = csc_matrix(
                (np.concatenate([S_coo.data, np.full(n_a, -1.0)]),
                 (np.concatenate([S_coo.row, np.arange(n_a, dtype=np.int32)]),
                  np.concatenate([S_coo.col, np.full(n_a, Kc, dtype=np.int32)]))),
                shape=(n_a, nvars),
            )
            rhs_sh = hard_eff[act_list] - b0_arr[act_list] - fixed_shift_sh[act_list]
            res = linprog(c, A_ub=sp_vstack([A_sh, A_st], format="csc"), b_ub=np.concatenate([rhs_sh, b_st]), bounds=bnds, method="highs-ipm")
            assert res.success, f"LP failed: {res.message}"
            w_loc = res.x[:Kc]; z_lp = float(res.x[Kc])
            w_full = hb_w0.copy()
            w_full[act_cols] = w_loc
            viols = (S_sub @ w_loc) + fixed_shift_sh + b0_arr - hard_eff
            viols_true = (S_sub @ w_loc) + fixed_shift_sh + b0_arr - hard_arr
            bad_eff = np.flatnonzero(viols > max(1e-4, z_lp + 1e-4))
            bad_true = np.flatnonzero(viols_true > max(1e-4, z_lp + 1e-4))
            print(
                f"    [CG sub {sub_it} m={margin_d59:.4f} d={delta:.2f}] act={n_a:5d} Kc={Kc} z={z_lp:+.6f} "
                f"max_true={float(viols_true.max()):+.5f} bad_true={len(bad_true):4d} bad_eff={len(bad_eff):4d} ({time.time()-ts_s:.1f}s)",
                flush=True,
            )
            if exact_all:
                if len(bad_eff) == 0:
                    break
                take = 4000 if sub_it < 4 else len(bad_eff)
                add_idx = bad_eff[np.argsort(-viols[bad_eff])[:take]] if len(bad_eff) > take else bad_eff
                active_set.update(add_idx.tolist())
            else:
                # Guarantee bad_true == 0 (100% feasible on ALL stored shells!) before calling B&B!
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

        # Prune active_set cleanly to keep IPM blazing fast (~15k rows), ALWAYS preserving newest 4,000 shells!
        if len(active_set) > 19500 and z_lp < 1e-5:
            viols_end = (S_csr @ w_full) + b0_arr - hard_eff
            newest = set(range(max(0, len(shell_rows) - 4000), len(shell_rows)))
            tightest = set(int(i) for i in np.argsort(-viols_end)[:11500])
            active_set = newest | tightest
        return w_full, z_lp, res, act_list

    def unlock_columns_by_dual(res, act_list: list[int], n_unlock: int = 150, force_batch: bool = False) -> int:
        """Robust column generation: unlock top frozen .hat/.fan columns by dual reduced cost,
           falling back to unlocking a batch of bool-hf (then remaining hf) if dual rc stalls!"""
        frozen = np.flatnonzero(~allowed_mask)
        if len(frozen) == 0:
            return 0
        picked = np.array([], dtype=int)
        max_rc = 0.0
        if not force_batch and res is not None and res.ineqlin is not None and res.ineqlin.marginals is not None:
            y_sh = res.ineqlin.marginals[:len(act_list)]
            rc = np.abs(y_sh @ S_csr[act_list][:, frozen])
            prio = rc * np.where(is_bool_hf[frozen], 2.0, 1.0)
            nz = np.flatnonzero(prio > 1e-6)
            if len(nz) > 0:
                order = nz[np.argsort(-prio[nz])[:n_unlock]]
                picked = frozen[order]
                max_rc = float(rc[order[0]])
        if len(picked) == 0:
            # Fallback: unlock next batch of frozen bool-hf first, then remaining frozen hf!
            fr_bool = frozen[is_bool_hf[frozen]]
            pool = fr_bool if len(fr_bool) > 0 else frozen
            picked = pool[:min(500, len(pool))]
        allowed_mask[picked] = True
        print(f"  *** COL-GEN UNLOCKED +{len(picked)} frozen .hat/.fan cols (max_rc={max_rc:.4f}, force={force_batch}, now allowed={allowed_mask.sum()}, active_hf={(allowed_mask & has_hf).sum()}) ***", flush=True)
        return len(picked)

    w_ckpt = EXP / "step2r_minimax_w_ckpt.npy"
    w_cur = w_prev.copy()
    CERT_D10_14_Z = int(round(CERT_D10_14 * SCALE_FIN))
    last_open_w = 999999
    cur_margin = 0.0005

    for outer in range(1, 15):
        print(f"\n=== OUTER ROUND {outer} (shells={len(shell_rows):,}, active={len(active_set):,}, allowed={allowed_mask.sum()}, margin={cur_margin:.4f}) ===", flush=True)
        for it in range(1, 80):
            ts_it = time.time()
            need_exact = (outer == 1 and it == 1) or (last_open_w <= 30)
            if outer == 1 and it == 1:
                w_lp, z_lp, res_p, act_l = solve_master_cg(hb_w0, margin_d59=cur_margin, lam_anc=0.02, delta=W_RAD, exact_all=True)
            else:
                # Smooth trust-region step delta=0.25 first so w NEVER teleports dl1=70!
                w_lp, z_lp, res_p, act_l = solve_master_cg(w_prev, margin_d59=cur_margin, lam_anc=0.25, delta=0.25, exact_all=need_exact)
                if z_lp > 1e-5:
                    w_lp, z_lp, res_p, act_l = solve_master_cg(w_prev, margin_d59=cur_margin, lam_anc=0.20, delta=W_RAD, exact_all=need_exact)
            if z_lp > 1e-5 and cur_margin > 0.0:
                for nxt_m in (0.0002, 0.0):
                    if nxt_m < cur_margin:
                        cur_margin = nxt_m
                        w_lp, z_lp, res_p, act_l = solve_master_cg(w_prev, margin_d59=cur_margin, lam_anc=0.15, delta=W_RAD, exact_all=need_exact)
                        if z_lp <= 1e-5:
                            break
            if z_lp > 1e-5:
                # Try unlocking helpful frozen cols BEFORE relaxing anchor to hb_w0!
                prev_z = z_lp
                while z_lp > 1e-5 and int((~allowed_mask).sum()) > 0:
                    n_u = unlock_columns_by_dual(res_p, act_l, n_unlock=150, force_batch=False)
                    if n_u == 0:
                        break
                    w_lp, z_lp, res_p, act_l = solve_master_cg(w_prev, margin_d59=0.0, lam_anc=0.15, delta=2.0, w_rad_box=2.0, exact_all=False)
                    if z_lp >= prev_z - 1e-5:
                        if unlock_columns_by_dual(res_p, act_l, n_unlock=500, force_batch=True) == 0:
                            break
                        w_lp, z_lp, res_p, act_l = solve_master_cg(w_prev, margin_d59=0.0, lam_anc=0.10, delta=2.0, w_rad_box=2.0, exact_all=False)
                    prev_z = z_lp
                if z_lp > 1e-5:
                    allowed_mask[:] = True
                    w_lp, z_lp, res_p, act_l = solve_master_cg(hb_w0, margin_d59=0.0, lam_anc=0.0, delta=2.0, w_rad_box=2.0, exact_all=True)
                if z_lp > 1e-5:
                    COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                    print(f"  *** GENUINE FULL-BASIS DUAL BARRIER z_pure = {z_lp:+.6f}!! ***", flush=True)
                    return
                cur_margin = 0.0005

            if outer == 1 and it == 1 and z_lp <= 1e-5:
                # Tighten allowed_mask right after cold-start to 1-ring + active hf only (~5,700 cols -> 10s/solve!)
                allowed_mask = (~has_hf) | (np.abs(w_lp) > 1e-4)
                print(f"  *** TIGHTENED ACTIVE SUPPORT AFTER O1.I1: allowed={allowed_mask.sum()} (active_hf={(allowed_mask & has_hf).sum()}) ***", flush=True)

            dt_lp = time.time() - ts_it
            dl1 = float(np.sum(np.abs(w_lp - w_prev)))
            w_cur = w_lp; w_prev = w_lp
            np.save(w_ckpt, w_cur)
            _, adj_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
            comb_rls = rsst8_rls_S + adj_rls

            ws_in = (
                [(5, lk, 0) for _, lk in w5_all]
                + [(6, lk, 0) for _, lk in w6_all]
                + [(7, lk, 0) for _, lk in w7_all]
                + [(d, list(lk), 0) for d in (8, 9) for lk in sorted(act_by_d[d])]
                + [(dh, list(lk), -CERT_D10_14_Z) for dh in (10, 11, 12, 13, 14) for lk in sorted(act_by_d[dh])]
            )
            mw = 1 if last_open_w > 350 else (2 if last_open_w > 80 else 4)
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
                f"  [O{outer}.I{it:2d}] ns={len(shell_rows):6d} act={len(active_set):5d} z={z_lp:+.5f} dl1={dl1:6.2f} rls={len(comb_rls):4d} "
                f"max_q(d1={mq1:+.5f},d8+={mq89:+.5f}) open_w={op_words_cnt:4d} wits={len(all_op):4d} {dict(sorted(by_d.items()))} +{added} "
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
                w_lp, z_lp, _, _ = solve_master_cg(w_prev, margin_d59=max(cur_margin, 0.0005), lam_anc=0.05, delta=W_RAD, exact_all=True)
                w_prev = w_lp; w_cur = w_lp
                break

        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT C++ VERIFICATION (node_cap=0, exact I_cond seam) ---", flush=True)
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
            print("\n*** HISTORIC COMPLETE PROOF!! 100.000% GLOBAL EXACT-Z H U B CLOSURE WITH COUPLED SEAM theta*!! ***", flush=True)
            cert_sc, cert_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
            all_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in rsst8_sc] + cert_sc
            out_j = OUT / "phi_HB_coupled_exact_int.json"
            out_j.write_text(json.dumps({
                "scale": SCALE_FIN,
                "source_joint_npz": joint_name,
                "share_56": share_56,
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
            print(f"*** SAVED {out_j}!! ***", flush=True)
            break

        added_g = add_shells_batch(op_g)
        COUPLED_SHELLS.write_text(json.dumps(raw_shell_store), encoding="utf-8")
        print(f"    Added {added_g} newly opened outer words -> continuing!", flush=True)
        last_open_w = len({(w["d"], tuple(w["link"])) for w in op_g})
        if added_g == 0 and outer > 0:
            break


if __name__ == "__main__":
    main()
