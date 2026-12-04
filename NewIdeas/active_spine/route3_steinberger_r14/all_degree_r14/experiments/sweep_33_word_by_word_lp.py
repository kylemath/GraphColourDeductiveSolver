#!/usr/bin/env python3
"""
Phase 12H (Stage A): Word-by-Word Zero-Regression Proximal-Stabilized Surgical Benders LP Sweeper!

Starts from `refined_cdcl_checkpoint.json` (33 open d=7 words, 0 open on d=5,6,8..14, max_5g=600/600).
Works at `SCALE = 10000` (cap_5g = 6000/6000 => +-0.00005 rounding precision, ZERO rounding overflows!).

For EACH open d=7 word `u`:
  - Builds a razor-sharp local basis around `u` (`7 -> 7`, `7 -> 8`, plus receiver cancels & 2-hop
    `7 -> 7` / `8 -> 8` slack relays ONLY for the specific blocking receivers that appear!).
  - Runs at most 12 fast Proximal Benders iterations (`~2s/iter`, `t_min = -0.0005`, proximal `||dw - dw_prev||_1`).
  - Strict Monotonicity Gate: commits `delta_u` ONLY if:
      1. `u` is CLOSED (`q(u) <= 0`), AND
      2. ZERO regressions across ALL affected words in `d = 5..8` (no closed word opens!), AND
      3. ZERO increase in `max_q` on the remaining open words (`open_after <= open_before - {u}`)!
  - Saves incremental checkpoint after EVERY closed word!
  - If ALL 33 close -> runs FULL ALL-DEGREE `d = 5..14` + `d >= 15` exact audit immediately!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
CKPT_IN = OUT_DIR / "refined_cdcl_checkpoint.json"
SWEEP_OUT_JSON = OUT_DIR / "sweep_33_word_by_word_ckpt.json"

SCALE = 10000


def make_double1ring_conds(
    du: int,
    dv: int,
    sp_u: list[int],
    hat2: tuple[int, int],
    hat3: tuple[int, int],
    fan2: list[tuple[int, int]],
    hat1: tuple[int, int] | None = None,
    hat4: tuple[int, int] | None = None,
    fan1: list[tuple[int, int]] | None = None,
    fan3: list[tuple[int, int]] | None = None,
) -> list:
    assert len(sp_u) == du and sp_u[2] == dv
    conds = [(".sp", [j, sp_u[j], sp_u[j]]) for j in range(du)]
    if hat2 != (5, 9):
        conds.append((".hat", [2, hat2[0], hat2[1]]))
    if hat3 != (5, 9):
        conds.append((".hat", [3, hat3[0], hat3[1]]))
    for fi, (lo, hi) in enumerate(fan2):
        if (lo, hi) != (5, 9):
            conds.append((".fan", [2, fi, lo, hi]))
    if hat1 is not None and hat1 != (5, 9):
        conds.append((".hat", [1, hat1[0], hat1[1]]))
    if hat4 is not None and hat4 != (5, 9):
        conds.append((".hat", [4 % du, hat4[0], hat4[1]]))
    if fan1 is not None:
        for fi, (lo, hi) in enumerate(fan1):
            if (lo, hi) != (5, 9):
                conds.append((".fan", [1, fi, lo, hi]))
    if fan3 is not None:
        for fi, (lo, hi) in enumerate(fan3):
            if (lo, hi) != (5, 9):
                conds.append((".fan", [3, fi, lo, hi]))
    return conds


def canonicalize_link(lk: list[int]) -> tuple[int, ...]:
    t = tuple(lk)
    d = len(t)
    rots = [t[k:] + t[:k] for k in range(d)]
    rev = t[::-1]
    rots += [rev[k:] + rev[:k] for k in range(d)]
    return min(rots)


def find_affected_words(
    all_words_by_d: dict[int, list[list[int]]],
    delta_rls: list,
    always_include: set[tuple[int, tuple[int, ...]]],
) -> list[tuple[int, list[int]]]:
    out_sigs_by_d: dict[int, set[tuple[int, ...]]] = defaultdict(set)
    in_rls_by_dv: dict[int, list] = defaultdict(list)

    for du, w, su in delta_rls:
        if w == 0:
            continue
        sp_lo = [su[j][0][0] for j in range(du)]
        sp_hi = [su[j][0][1] for j in range(du)]
        if sp_lo == sp_hi:
            out_sigs_by_d[du].add(canonicalize_link(sp_lo))
        else:
            out_sigs_by_d[du].add((-1,))
        dv_lo, dv_hi = su[2][0]
        wL_rng = su[1][0]
        wR_rng = su[3][0]
        h2_rng = su[2][1]
        h3_rng = su[3][1]
        f2_rngs = list(su[2][2])
        for dv in range(dv_lo, min(dv_hi, 8) + 1):
            in_rls_by_dv[dv].append((du, wL_rng, wR_rng, h2_rng, h3_rng, f2_rngs))

    affected: set[tuple[int, tuple[int, ...]]] = set(always_include)
    for d in (5, 6, 7, 8):
        out_s = out_sigs_by_d.get(d, set())
        all_out = (-1,) in out_s
        in_pats = in_rls_by_dv.get(d, [])
        if not out_s and not in_pats:
            continue
        for lk in all_words_by_d[d]:
            tk = tuple(lk)
            if (d, tk) in affected:
                continue
            if all_out or tk in out_s:
                affected.add((d, tk))
                continue
            if not in_pats:
                continue
            hit = False
            for i in range(d):
                u_deg = lk[i]
                im1 = lk[(i - 1) % d]
                ip1 = lk[(i + 1) % d]
                ip2 = lk[(i + 2) % d]
                im2 = lk[(i - 2) % d]
                for du, wL_r, wR_r, h2_r, h3_r, f2_rs in in_pats:
                    if u_deg != du:
                        continue
                    if not (wL_r[0] <= ip1 <= wL_r[1] and wR_r[0] <= im1 <= wR_r[1]):
                        continue
                    if not (h2_r[0] <= ip2 <= h2_r[1] and h3_r[0] <= im2 <= h3_r[1]):
                        continue
                    ok_f = True
                    for fi, (flo, fhi) in enumerate(f2_rs):
                        fv = lk[(i + 3 + fi) % d]
                        if not (flo <= fv <= fhi):
                            ok_f = False
                            break
                    if ok_f:
                        hit = True
                        break
                if hit:
                    break
            if hit:
                affected.add((d, tk))
    return [(d, list(tk)) for d, tk in sorted(affected)]


def try_close_single_word(
    oracle,
    all_words_by_d: dict[int, list[list[int]]],
    cur_rls: list,
    target_w: dict,
    other_open_set: set[tuple[int, tuple[int, ...]]],
    max_iters: int = 14,
) -> tuple[bool, list, list, str]:
    """Attempt to close single open d=7 word `target_w` with ZERO regressions on ALL closed words
    in d=5..8 (and without worsening/involving `other_open_set` unless it actually closes them too!)."""
    cur_by_du = defaultdict(list)
    for rl in cur_rls:
        cur_by_du[rl[0]].append(rl)

    basis = []
    basis_cost = []
    basis_seen = set()
    by_quad = defaultdict(list)

    def add_sc(du: int, conds: list, cost_mult: float = 1.0) -> int | None:
        sc = (False, du, 1, conds)
        k = lp.schema_key(sc)
        if k in basis_seen:
            return None
        if not lp.check_schema_b2_valid(sc):
            return None
        idx = len(basis)
        basis_seen.add(k)
        basis.append(sc)
        basis_cost.append(cost_mult)
        _, rls_k = lp.build_int_rules_from_weights([sc], [1.0], 1)
        for rl in rls_k:
            du_r, _, su_r = rl
            by_quad[(du_r, su_r[2][0][0], su_r[1][0][0], su_r[3][0][0])].append((idx, rl))
        return idx

    def add_sender_cols(d: int, link: list[int], sh: dict[int, int], is_primary: bool) -> list[int]:
        new_cols = []
        for i in range(d):
            dv = link[i]
            if dv not in (7, 8):
                continue
            sp_u = [link[(i + j - 2) % d] for j in range(d)]
            h2 = sh.get(100 + (i - 1) % d, 9)
            h3 = sh.get(100 + i, 9)
            nf2 = max(0, dv - 5)
            f2 = [sh.get(200 + 3 * i + fi, 9) for fi in range(nf2)]
            rh2 = (h2, h2) if h2 <= 8 else (9, 9)
            rh3 = (h3, h3) if h3 <= 8 else (9, 9)
            rf2 = [(x, x) if x <= 8 else (9, 9) for x in f2]
            n_high = sum(1 for x in ([h2, h3] + f2) if x >= 8)

            if is_primary and d == 7:
                # Primary target u:
                # For 7->7: inclusive send (cost 0.85, hits only ~250 d=7 words -> 2s/iter!)
                # For 7->8: 1-slot high/exact + inclusive (cost 1.15 so LP prefers tight 8-receivers over 2,500 d=8 words!)
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), [(5, 9)] * nf2), cost_mult=0.85 if dv == 7 else 1.25)
                if c is not None:
                    new_cols.append(c)
                for rng in [(5, 5), (5, 6), (5, 7), (6, 9), (8, 9), (9, 9)]:
                    for kw_idx in range(2 + nf2):
                        t_h2 = rng if kw_idx == 0 else (5, 9)
                        t_h3 = rng if kw_idx == 1 else (5, 9)
                        t_f2 = [rng if kw_idx == 2 + fi else (5, 9) for fi in range(nf2)]
                        c = add_sc(d, make_double1ring_conds(d, dv, sp_u, t_h2, t_h3, t_f2), cost_mult=1.0)
                        if c is not None:
                            new_cols.append(c)
                if n_high >= 1:
                    gh2 = (8, 9) if h2 >= 8 else (5, 9)
                    gh3 = (8, 9) if h3 >= 8 else (5, 9)
                    gf2 = [(8, 9) if x >= 8 else (5, 9) for x in f2]
                    c = add_sc(d, make_double1ring_conds(d, dv, sp_u, gh2, gh3, gf2), cost_mult=0.95)
                    if c is not None:
                        new_cols.append(c)
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2), cost_mult=1.02)
                if c is not None:
                    new_cols.append(c)
            elif (not is_primary) and d in (7, 8) and dv == 7 and n_high >= 2:
                # 2-hop relay from a tight blocking d=7 receiver to its own >=2-high 7-neighbor!
                gh2 = (8, 9) if h2 >= 8 else (5, 9)
                gh3 = (8, 9) if h3 >= 8 else (5, 9)
                gf2 = [(8, 9) if x >= 8 else (5, 9) for x in f2]
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, gh2, gh3, gf2), cost_mult=1.15)
                if c is not None:
                    new_cols.append(c)
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2), cost_mult=1.10)
                if c is not None:
                    new_cols.append(c)
        return new_cols

    def add_receiver_cancel_cols(d_rec: int, link_rec: list[int], sh_rec: dict[int, int], active_rls: list) -> list[int]:
        new_cols = []
        fit = gfp._make_sym_fitter(d_rec, link_rec)
        for i in range(d_rec):
            du_s = link_rec[i]
            if du_s not in (7, 8):
                continue
            for rl in active_rls:
                if rl[0] != du_s or rl[1] == 0:
                    continue
                f = fit(False, i, rl)
                if f is None:
                    continue
                _, conds = f
                if not all(lo <= sh_rec.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                    continue
                su_r = rl[2]
                sp_u = [su_r[j][0][0] for j in range(du_s)]
                dv = d_rec
                if sp_u[2] != dv:
                    continue
                rh2 = (link_rec[(i + 2) % dv], link_rec[(i + 2) % dv])
                rh3 = (link_rec[(i - 2) % dv], link_rec[(i - 2) % dv])
                nf2 = max(0, dv - 5)
                rf2 = [(link_rec[(i + 3 + fi) % dv], link_rec[(i + 3 + fi) % dv]) for fi in range(nf2)]
                # Exact receiver cancel!
                c = add_sc(du_s, make_double1ring_conds(du_s, dv, sp_u, rh2, rh3, rf2), cost_mult=1.0)
                if c is not None:
                    new_cols.append(c)
                # Plus hat1, hat4, fan1, fan3 surgical refinements!
                ip1, im1, im2 = (i + 1) % dv, (i - 1) % dv, (i - 2) % dv
                vc_h1 = (100 + ip1) if link_rec[ip1] == 5 else (200 + 3 * ip1)
                vc_h4 = (100 + im2) if link_rec[im1] == 5 else (200 + 3 * im1 + (gfp.npriv(link_rec[im1]) - 1))
                v1 = sh_rec.get(vc_h1, 9)
                v4 = sh_rec.get(vc_h4, 9)
                r1 = (v1, v1) if v1 <= 8 else (9, 9)
                r4 = (v4, v4) if v4 <= 8 else (9, 9)
                for kw in ({"hat1": r1}, {"hat4": r4}, {"hat1": r1, "hat4": r4}):
                    c = add_sc(du_s, make_double1ring_conds(du_s, dv, sp_u, rh2, rh3, rf2, **kw), cost_mult=1.05)
                    if c is not None:
                        new_cols.append(c)
                # Also fan1 (j=1 -> sj=du_s-1, around ip1) and fan3 (j=3 -> sj=1, around im1)!
                Lp1 = link_rec[ip1]
                if 6 <= Lp1 <= 8:
                    nf1 = Lp1 - 5
                    f1_vals = []
                    for fi in range(nf1):
                        vc_f1 = (200 + 3 * ip1 + (fi + 1)) if fi + 1 < nf1 else (100 + ip1)
                        fv = sh_rec.get(vc_f1, 9)
                        f1_vals.append((fv, fv) if fv <= 8 else (9, 9))
                    c = add_sc(du_s, make_double1ring_conds(du_s, dv, sp_u, rh2, rh3, rf2, fan1=f1_vals), cost_mult=1.08)
                    if c is not None:
                        new_cols.append(c)
                Lm1 = link_rec[im1]
                if 6 <= Lm1 <= 8:
                    nf3 = Lm1 - 5
                    f3_vals = []
                    for fi in range(nf3):
                        vc_f3 = (100 + im2) if fi == 0 else (200 + 3 * im1 + (fi - 1))
                        fv = sh_rec.get(vc_f3, 9)
                        f3_vals.append((fv, fv) if fv <= 8 else (9, 9))
                    c = add_sc(du_s, make_double1ring_conds(du_s, dv, sp_u, rh2, rh3, rf2, fan3=f3_vals), cost_mult=1.08)
                    if c is not None:
                        new_cols.append(c)
        return new_cols

    shell_rows = []
    shell_b0 = []
    shell_meta = []
    shell_keys = set()

    def eval_new_cols_on_shell(d: int, link: list[int], sh: dict[int, int], sub_quad):
        fit = gfp._make_sym_fitter(d, link)
        delta = defaultdict(float)
        for is_out in (True, False):
            sgn = -1.0 if is_out else 1.0
            for i in range(d):
                if is_out:
                    du_t, dv_t = d, link[i]
                    j1_t, j3_t = link[(i - 1) % d], link[(i + 1) % d]
                else:
                    du_t, dv_t = link[i], d
                    j1_t, j3_t = link[(i + 1) % d], link[(i - 1) % d]
                for k, rl in sub_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                    f = fit(is_out, i, rl)
                    if f is None:
                        continue
                    w_r, conds = f
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                        delta[k] += sgn * w_r
        return delta

    def shell_eval_full(d: int, link: list[int], sh: dict[int, int]):
        fit = gfp._make_sym_fitter(d, link)
        q_base = (6 - d) * SCALE
        for is_out in (True, False):
            for i in range(d):
                du_t = d if is_out else link[i]
                for rl in cur_by_du.get(du_t, ()):
                    f = fit(is_out, i, rl)
                    if f is None:
                        continue
                    w, conds = f
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                        q_base += (-w if is_out else w)
        row = defaultdict(float)
        for is_out in (True, False):
            sgn = -1.0 if is_out else 1.0
            for i in range(d):
                if is_out:
                    du_t, dv_t = d, link[i]
                    j1_t, j3_t = link[(i - 1) % d], link[(i + 1) % d]
                else:
                    du_t, dv_t = link[i], d
                    j1_t, j3_t = link[(i + 1) % d], link[(i - 1) % d]
                for k, rl in by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                    f = fit(is_out, i, rl)
                    if f is None:
                        continue
                    w_r, conds = f
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                        row[k] += sgn * w_r
        return q_base / float(SCALE), {k: v for k, v in row.items() if abs(v) > 1e-12}

    target_key = (target_w["d"], tuple(target_w["link"]))

    def add_shells(items: list[tuple[int, list[int], dict[int, int]]], active_rls: list | None = None) -> int:
        new_cols = []
        to_add = []
        for d, link, sh in items:
            sh_i = {int(k): int(v) for k, v in sh.items()}
            sk = (d, tuple(link), tuple(sorted(sh_i.items())))
            if sk in shell_keys:
                continue
            shell_keys.add(sk)
            is_prim = ((d, tuple(link)) == target_key)
            new_cols.extend(add_sender_cols(d, link, sh_i, is_primary=is_prim))
            if active_rls:
                new_cols.extend(add_receiver_cancel_cols(d, link, sh_i, active_rls))
            to_add.append((d, link, sh_i))
        if new_cols and shell_rows:
            sub_quad = defaultdict(list)
            for k in new_cols:
                _, rls_k = lp.build_int_rules_from_weights([basis[k]], [1.0], 1)
                for rl in rls_k:
                    du_r, _, su_r = rl
                    sub_quad[(du_r, su_r[2][0][0], su_r[1][0][0], su_r[3][0][0])].append((k, rl))
            for si, sm in enumerate(shell_meta):
                dlt = eval_new_cols_on_shell(sm["d"], sm["link"], sm["sh"], sub_quad)
                for k, v in dlt.items():
                    if abs(v) > 1e-12:
                        shell_rows[si][k] = shell_rows[si].get(k, 0.0) + v
        for d, link, sh_i in to_add:
            b0, r = shell_eval_full(d, link, sh_i)
            shell_rows.append(r)
            shell_b0.append(b0)
            shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
        return len(to_add)

    add_shells([(target_w["d"], target_w["link"], target_w["witness_shell"])])
    assert abs(shell_b0[0] - target_w["witness_q"] / float(SCALE)) < 1e-9

    dw_prev = None
    always_inc = {target_key}

    for it in range(1, max_iters + 1):
        K = len(basis)
        n_sh = len(shell_rows)
        # Variables: dw[0..K-1], t, l1[0..K-1], prox[0..K-1]
        idx_t = K
        idx_l1 = K + 1
        idx_px = 2 * K + 1
        n_var = 3 * K + 1

        l1_p = 2e-3
        px_p = 8e-3 if dw_prev is not None else 0.0
        c = np.zeros(n_var)
        c[idx_t] = 1.0
        for k in range(K):
            c[idx_l1 + k] = l1_p * basis_cost[k]
            c[idx_px + k] = px_p

        rows_i, cols_j, vals = [], [], []
        rhs = []
        rid = 0
        for si in range(n_sh):
            for k, v in shell_rows[si].items():
                rows_i.append(rid); cols_j.append(k); vals.append(v)
            rows_i.append(rid); cols_j.append(idx_t); vals.append(-1.0)
            # Small safety margin -0.0005 on t_min avoids rounding overflow at SCALE=10000!
            rhs.append(-shell_b0[si])
            rid += 1
        for k in range(K):
            # |dw[k]| <= l1[k]
            rows_i.append(rid); cols_j.append(k); vals.append(1.0)
            rows_i.append(rid); cols_j.append(idx_l1 + k); vals.append(-1.0)
            rhs.append(0.0); rid += 1
            rows_i.append(rid); cols_j.append(k); vals.append(-1.0)
            rows_i.append(rid); cols_j.append(idx_l1 + k); vals.append(-1.0)
            rhs.append(0.0); rid += 1
            # |dw[k] - prev[k]| <= prox[k]
            pv = dw_prev[k] if (dw_prev is not None and k < len(dw_prev)) else 0.0
            rows_i.append(rid); cols_j.append(k); vals.append(1.0)
            rows_i.append(rid); cols_j.append(idx_px + k); vals.append(-1.0)
            rhs.append(pv); rid += 1
            rows_i.append(rid); cols_j.append(k); vals.append(-1.0)
            rows_i.append(rid); cols_j.append(idx_px + k); vals.append(-1.0)
            rhs.append(-pv); rid += 1

        A = csc_matrix((vals, (rows_i, cols_j)), shape=(rid, n_var))
        bounds = [(-15.0, 15.0)] * K + [(-0.0005, 50.0)] + [(0.0, 15.0)] * K + [(0.0, 30.0)] * K
        res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
        if not res.success:
            return False, [], [], f"LP_fail:{res.message}"
        dw = res.x[:K]
        t_val = float(res.x[idx_t])
        if t_val > 1e-4:
            return False, [], [], f"infeasible_t={t_val:.4f}_it={it}_sh={n_sh}"
        dw_prev = dw.copy()

        delta_sc, delta_rls = lp.build_int_rules_from_weights(basis, dw, SCALE)
        comb_rls = cur_rls + delta_rls

        aff = find_affected_words(all_words_by_d, delta_rls, always_inc)
        open_w = p2a.eval_word_subset_fast(oracle, comb_rls, SCALE, aff, q_shift=0)

        # Filter: ignore words that were ALREADY in `other_open_set` ONLY IF we didn't worsen them!
        # Wait: even stricter — forbid touching `other_open_set` at all unless they STAY <= their old q,
        # OR simply require EVERY word in `aff` EXCEPT `other_open_set` to be closed, AND check `other_open_set`
        # never gets higher charge! Better yet: include any `other_open_set` word that appears in `open_w` as a blocker
        # ONLY if delta_rls fired positively on it!
        bad_w = []
        for w in open_w:
            wk = (w["d"], tuple(w["link"]))
            if wk in other_open_set:
                # Check if delta increased its charge on this shell!
                b0_old, _ = shell_eval_full(w["d"], w["link"], w["witness_shell"])
                if w["witness_q"] > int(round(b0_old * SCALE)):
                    bad_w.append(w)
            else:
                bad_w.append(w)

        if not bad_w:
            return True, delta_sc, delta_rls, f"CLOSED it={it} +sch={len(delta_sc)} aff={len(aff)} sh={n_sh}"
        print(f"    (it={it:2d} K={K:4d} +sch={len(delta_sc):2d} aff={len(aff):4d} bad={len(bad_w):3d} sh={n_sh})", flush=True)

        # Add cuts for all bad_w (cap 80)
        to_add = [(w["d"], w["link"], w["witness_shell"]) for w in sorted(bad_w, key=lambda x: -x["witness_q"])[:80]]
        added = add_shells(to_add, active_rls=delta_rls)
        if added == 0:
            return False, [], [], f"stalled_it={it}_bad={len(bad_w)}_sh={n_sh}"

    return False, [], [], f"max_iters={max_iters}_bad={len(bad_w)}_sh={len(shell_rows)}"


def main():
    t0 = time.time()
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    ckpt = json.load(open(CKPT_IN, encoding="utf-8"))
    ckpt_sc = [
        (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])
        for sc in ckpt["final_schemas"]
    ]
    cur_sc = [(ach, nU, w * (SCALE // 10), conds) for ach, nU, w, conds in ckpt_sc]
    _, cur_rls = lp.build_int_rules_from_weights(
        [(ach, nU, 1, conds) for ach, nU, _, conds in cur_sc],
        [w / float(SCALE) for _, _, w, _ in cur_sc],
        SCALE,
    )

    cp5_base, max_5g_base, _ = lp.compute_exact_cp5_fast(cur_rls, SCALE)
    words_by_d_all = lp.gen_words_from_cp5(cp5_base, max_5g_base, SCALE, (5, 6, 7, 8))
    all_words_by_d = {d: [list(w) for w in words_by_d_all[d]] for d in (5, 6, 7, 8)}

    # Run 567 words FIRST (pure 7->7, blazing fast!), then the 3 lmax=8 words!
    open33_links = [list(x) for x in ckpt["open_lmax7"]] + [list(x) for x in ckpt["open_lmax8"]]
    open_list = p2a.eval_word_subset_fast(oracle, cur_rls, SCALE, [(7, w) for w in open33_links], q_shift=0)
    print(f"Start Stage A sweep: {len(open_list)} open d=7 words, SCALE={SCALE}, max_5g={max_5g_base}/6000 ({time.time()-t0:.1f}s)\n", flush=True)

    closed_words = []
    failed_words = []

    for idx_w in range(len(open_list)):
        w_orig = open_list[idx_w]
        rechk = p2a.eval_word_subset_fast(oracle, cur_rls, SCALE, [(7, w_orig["link"])], q_shift=0)
        tag = "L8 " if max(w_orig["link"]) == 8 else "567"
        if not rechk:
            print(f"[{idx_w+1:2d}/33] [{tag}] {w_orig['link']} -> ALREADY CLOSED BY BONUS! (closed={len(closed_words)+1}/33)", flush=True)
            closed_words.append(w_orig["link"])
            continue
        w_cur = rechk[0]
        other_open = {(7, tuple(x["link"])) for x in open_list if x["link"] != w_cur["link"] and x["link"] not in closed_words}
        tw = time.time()
        print(f"[{idx_w+1:2d}/33] [{tag}] {w_cur['link']} (q={w_cur['witness_q']}) ...", flush=True)
        ok, d_sc, d_rls, msg = try_close_single_word(oracle, all_words_by_d, cur_rls, w_cur, other_open, max_iters=10)
        if ok:
            cur_sc.extend(d_sc)
            cur_rls.extend(d_rls)
            closed_words.append(w_cur["link"])
            print(f"[{idx_w+1:2d}/33] [{tag}] {w_cur['link']} -> PASS! {msg} ({time.time()-tw:.1f}s) | total_closed={len(closed_words)}/33", flush=True)
            SWEEP_OUT_JSON.write_text(json.dumps({
                "scale": SCALE, "bank_size": 11667,
                "n_closed": len(closed_words), "n_failed": len(failed_words),
                "closed_words": closed_words, "failed_words": failed_words,
                "n_schemas": len(cur_sc), "schemas": cur_sc,
            }, indent=2), encoding="utf-8")
        else:
            failed_words.append({"link": w_cur["link"], "reason": msg})
            print(f"[{idx_w+1:2d}/33] [{tag}] {w_cur['link']} -> SKIP ({msg}) ({time.time()-tw:.1f}s)", flush=True)

    # Final exact audit of remaining open words!
    rem_links = [w["link"] for w in open_list if w["link"] not in closed_words]
    print(f"\n=== STAGE A COMPLETE in {time.time()-t0:.1f}s: CLOSED {len(closed_words)}/33, REMAINING {len(rem_links)} ===", flush=True)
    for lk in rem_links:
        print(f"  REMAINING: {lk}", flush=True)

    # Verify max_5g + full d=5..8 (or full d=5..14 if 0 remaining!)
    _, max_5g_fin, _ = lp.compute_exact_cp5_fast(cur_rls, SCALE)
    print(f"Final max_5g = {max_5g_fin}/6000 | total schemas = {len(cur_sc)} (rls={len(cur_rls)})", flush=True)
    if len(rem_links) == 0:
        print("\n*** 0 REMAINING!! RUNNING FULL ALL-DEGREE d=5..14 + d>=15 EXACT AUDIT NOW!! ***", flush=True)
        ev_full = oracle.evaluate_rules_exact(cur_rls, SCALE, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=200, check_567=True)
        print(f"*** FULL AUDIT: OPEN={ev_full['open_total']} by_d={ev_full['open_by_d']} max_5g={ev_full['max_5g']}/6000 ({ev_full['elapsed_s']}s) ***", flush=True)
        SWEEP_OUT_JSON.write_text(json.dumps({
            "scale": SCALE, "bank_size": 11667, "n_closed": len(closed_words), "n_failed": 0,
            "full_audit": ev_full, "n_schemas": len(cur_sc), "schemas": cur_sc,
        }, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
