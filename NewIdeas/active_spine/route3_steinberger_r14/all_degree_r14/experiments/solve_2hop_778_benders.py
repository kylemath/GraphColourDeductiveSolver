#!/usr/bin/env python3
"""
Phase 12E: Blazing-Fast Exact Decoupled 2-Hop Relay (`7 -> 7`, `7 -> 8`) + Pure-{5,6,7}
`Part3B` (`0`-R2 `valid_rule_pure`) Benders Cutting-Plane LP!

Mathematical Invariance Guarantees (over ALL 728 frozen checkpoint schemas at SCALE=1000):
  - Family 1 (`7 -> 7`, arbitrary receiver 1-ring): touches ONLY d=7!
  - Family 2 (`7 -> 8`, receiver-gated 1-ring): touches ONLY d=7 and matching d=8 words!
  - Family 3 (pure-{5,6,7}, all sp<=7 & hat2,hat3,fan2<=7): touches ONLY the 241 alive pure-{5,6,7} words!
  => ALL mixed d=5 (lmax>=8), ALL mixed d=6 (lmax>=8), ALL d=9..14 (11,099 words),
     AND ALL d>=15 (Karp 5-gram max_5g = 600/600) are IDENTICALLY INVARIANT BY CONSTRUCTION!

Each iteration evaluates ONLY the exact superset of affected (d, link) words in d=5..8 (~2-8s!),
followed by a FULL ALL-DEGREE d=5..14 exact audit when OPEN == 0!
"""
from __future__ import annotations

from collections import Counter, defaultdict
from itertools import product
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
OUT_JSON = OUT_DIR / "alldeg_778_benders_solution.json"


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
    """Exact superset of EVERY canonical word in d=5..8 where ANY delta_rl could possibly fire
    as outgoing OR incoming (1-ring prefilter + exact sym_fitter check)!"""
    # Fast 1-ring signature filter per delta_rl:
    # For outgoing on word (d, link): d == du, and multiset of sp_u matches link (all sp_u are exact in our basis!).
    # For incoming on word (d, link): d == dv, and link contains (du, wL, wR, hat2, hat3, fan2) cyclically!
    out_sigs_by_d: dict[int, set[tuple[int, ...]]] = defaultdict(set)
    in_rls_by_dv: dict[int, list[tuple[int, int, int, tuple[int, int], tuple[int, int], list[tuple[int, int]]]]] = defaultdict(list)

    for du, w, su in delta_rls:
        if w == 0:
            continue
        # Sender exact canonical link
        sp_lo = [su[j][0][0] for j in range(du)]
        sp_hi = [su[j][0][1] for j in range(du)]
        if sp_lo == sp_hi:
            out_sigs_by_d[du].add(canonicalize_link(sp_lo))
        else:
            # Fallback: mark all words of degree du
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
            # Check if ANY incoming pattern matches ANY spoke i (either orientation!)
            hit = False
            for i in range(d):
                u_deg = lk[i]
                im1 = lk[(i - 1) % d]
                ip1 = lk[(i + 1) % d]
                ip2 = lk[(i + 2) % d]
                im2 = lk[(i - 2) % d]
                # sym_spoke(False, i, 1)=link[im1] (su[3]), sym_spoke(False, i, L-1)=link[ip1] (su[1]),
                # sym_hat(False, i, 0)=link[ip2] (su[2].hat), sym_hat(False, i, 1)=link[im2] (su[3].hat),
                # sym_fan(False, i, 0, nf, fi)=link[(i+3+fi)%d]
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


def main():
    t0 = time.time()
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    ckpt = json.load(open(CKPT_IN, encoding="utf-8"))
    ckpt_sc = [
        (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])
        for sc in ckpt["final_schemas"]
    ]
    SCALE = 1000
    base_sc = [(ach, nU, w * 100, conds) for ach, nU, w, conds in ckpt_sc]
    _, base_rls = lp.build_int_rules_from_weights(
        [(ach, nU, 1, conds) for ach, nU, _, conds in base_sc],
        [w / float(SCALE) for _, _, w, _ in base_sc],
        SCALE,
    )

    # Pre-enumerate ALL canonical words of d=5..8 (from oracle's own word lists via exact cp5!)
    # Wait: compute exact cp5_and_words once (fast, ~1s) to get the EXACT same word list oracle uses!
    cp5_base, max_5g_base, _ = lp.compute_exact_cp5_fast(base_rls, SCALE)
    words_by_d_all = lp.gen_words_from_cp5(cp5_base, max_5g_base, SCALE, (5, 6, 7, 8))
    all_words_by_d = {d: [list(w) for w in words_by_d_all[d]] for d in (5, 6, 7, 8)}
    print(f"Loaded exact words_by_d: { {d: len(all_words_by_d[d]) for d in (5,6,7,8)} } | base max_5g={max_5g_base}/600 ({time.time()-t0:.1f}s)", flush=True)

    # Baseline open d=7 words (the 33 remaining!)
    open33 = p2a.eval_word_subset_fast(oracle, base_rls, SCALE, [(7, w) for w in all_words_by_d[7]], q_shift=0)
    print(f"Baseline open d=7: {len(open33)} (lmax8={sum(max(w['link'])==8 for w in open33)}, pure567={sum(max(w['link'])<=7 for w in open33)}) ({time.time()-t0:.1f}s)", flush=True)
    always_check = {(w["d"], tuple(w["link"])) for w in open33}
    # Also always include all pure-{5,6,7} d=5,6,7 words!
    for d in (5, 6, 7):
        for w in all_words_by_d[d]:
            if max(w) <= 7:
                always_check.add((d, tuple(w)))

    # Dynamic schema basis (0-R2 valid_rule_pure, strictly Families 1 + 2 + 3!)
    basis = []
    basis_seen = set()
    by_quad = defaultdict(list)

    def add_sc(du: int, conds: list) -> int | None:
        sc = (False, du, 1, conds)
        k = lp.schema_key(sc)
        if k in basis_seen:
            return None
        if not lp.check_schema_b2_valid(sc):
            return None
        idx = len(basis)
        basis_seen.add(k)
        basis.append(sc)
        _, rls_k = lp.build_int_rules_from_weights([sc], [1.0], 1)
        for rl in rls_k:
            du_r, _, su_r = rl
            by_quad[(du_r, su_r[2][0][0], su_r[1][0][0], su_r[3][0][0])].append((idx, rl))
        return idx

    def harvest_cols_from_shell(d: int, link: list[int], sh: dict[int, int]) -> list[int]:
        """Harvest exact & structured 2-hop relay columns (Families 1, 2, 3) firing on this shell!"""
        new_cols = []
        lmax_u = max(link)
        for i in range(d):
            dv = link[i]
            if dv not in (5, 6, 7, 8):
                continue
            sp_u = [link[(i + j - 2) % d] for j in range(d)]
            h2 = sh.get(100 + (i - 1) % d, 9)
            h3 = sh.get(100 + i, 9)
            nf2 = max(0, dv - 5)
            f2 = [sh.get(200 + 3 * i + fi, 9) for fi in range(nf2)]
            h1 = sh.get(100 + (i - 2) % d, 9)
            h4 = sh.get(100 + (i + 1) % d, 9)
            r_h1 = (h1, h1) if h1 <= 8 else (9, 9)
            r_h4 = (h4, h4) if h4 <= 8 else (9, 9)

            # Check which family this spoke belongs to:
            # Family 1: du=7, dv=7 (ANY receiver 1-ring!)
            # Family 2: du=7, dv=8 (ANY receiver 1-ring — exact or >=8/9 gated!)
            # Family 3: pure-{5,6,7} (du,dv in {5,6,7}, lmax_u<=7, ALL h2,h3,f2 <= 7!)
            is_fam1 = (d == 7 and dv == 7)
            is_fam2 = (d == 7 and dv == 8)
            is_fam3 = (d in (5, 6, 7) and dv in (5, 6, 7) and lmax_u <= 7 and h2 <= 7 and h3 <= 7 and all(x <= 7 for x in f2))

            if not (is_fam1 or is_fam2 or is_fam3):
                continue

            # Exact receiver 1-ring (clamped at 9 for 9+)
            rh2 = (h2, h2) if h2 <= 8 else (9, 9)
            rh3 = (h3, h3) if h3 <= 8 else (9, 9)
            rf2 = [(x, x) if x <= 8 else (9, 9) for x in f2]

            # 1) Exact Double-1-Ring!
            c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2))
            if c is not None:
                new_cols.append(c)
            # 2) Exact Double-1-Ring + flanking hat1 / hat4!
            for kw in ({"hat1": r_h1}, {"hat4": r_h4}, {"hat1": r_h1, "hat4": r_h4}):
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2, **kw))
                if c is not None:
                    new_cols.append(c)

            # 3) Structured generalizer boxes (so LP doesn't need 100 iterations to cover all 9+ / 8+ placements!)
            if is_fam1 or is_fam2:
                # Replace each <=7 entry by (5,7) or (5,9) while keeping >=8 / 9 entries pinned!
                # Also: keep all (9,9) entries pinned, relax non-9s to (5,9) — SUPER powerful 2-hop relay!
                gh2 = (9, 9) if h2 >= 9 else (8, 9) if h2 == 8 else (5, 9)
                gh3 = (9, 9) if h3 >= 9 else (8, 9) if h3 == 8 else (5, 9)
                gf2 = [(9, 9) if x >= 9 else (8, 9) if x == 8 else (5, 9) for x in f2]
                if any(r != (5, 9) for r in [gh2, gh3] + gf2):
                    c = add_sc(d, make_double1ring_conds(d, dv, sp_u, gh2, gh3, gf2))
                    if c is not None:
                        new_cols.append(c)
                # Also 1-step tighter: keep <=7 as (5,7) and >=9 as (9,9) and 8 as (8,8)
                bh2 = (9, 9) if h2 >= 9 else (8, 8) if h2 == 8 else (5, 7)
                bh3 = (9, 9) if h3 >= 9 else (8, 8) if h3 == 8 else (5, 7)
                bf2 = [(9, 9) if x >= 9 else (8, 8) if x == 8 else (5, 7) for x in f2]
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, bh2, bh3, bf2))
                if c is not None:
                    new_cols.append(c)
                # Also single-slot 9+ / 8+ triggers (e.g., JUST fan2[fi]=9 or JUST hat2=9!)
                if h2 >= 8:
                    c = add_sc(d, make_double1ring_conds(d, dv, sp_u, (h2, 9), (5, 9), [(5, 9)] * nf2))
                    if c is not None:
                        new_cols.append(c)
                if h3 >= 8:
                    c = add_sc(d, make_double1ring_conds(d, dv, sp_u, (5, 9), (h3, 9), [(5, 9)] * nf2))
                    if c is not None:
                        new_cols.append(c)
                for fi, x in enumerate(f2):
                    if x >= 8:
                        tf = [(5, 9)] * nf2
                        tf[fi] = (x, 9)
                        c = add_sc(d, make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), tf))
                        if c is not None:
                            new_cols.append(c)
                # For Family 1 (7->7), also allow unconstrained 7->7 on exact u-link!
                if is_fam1:
                    c = add_sc(d, make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), [(5, 9)] * nf2))
                    if c is not None:
                        new_cols.append(c)
            elif is_fam3:
                # Coarse pure-{5,6,7} box (all receiver <=7)
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2))
                if c is not None:
                    new_cols.append(c)
                # Flanking fan1 / fan3 on pure-{5,6,7}
                wL_i, wR_i = (i - 1) % d, (i + 1) % d
                if link[wL_i] in (6, 7):
                    f1 = [sh.get(200 + 3 * wL_i + fi, 9) for fi in range(link[wL_i] - 5)]
                    rf1 = [(x, x) if x <= 7 else (8, 9) for x in f1]
                    c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2, fan1=rf1))
                    if c is not None:
                        new_cols.append(c)
                if link[wR_i] in (6, 7):
                    f3 = [sh.get(200 + 3 * wR_i + fi, 9) for fi in range(link[wR_i] - 5)]
                    rf3 = [(x, x) if x <= 7 else (8, 9) for x in f3]
                    c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2, fan3=rf3))
                    if c is not None:
                        new_cols.append(c)
        return new_cols

    base_by_du = defaultdict(list)
    for rl in base_rls:
        base_by_du[rl[0]].append(rl)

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
        q_base = (d - 6) * SCALE
        for is_out in (True, False):
            for i in range(d):
                du_t = d if is_out else link[i]
                for rl in base_by_du.get(du_t, ()):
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

    def add_shells_batch(items: list[tuple[int, list[int], dict[int, int]]]) -> int:
        new_cols = []
        to_add = []
        for d, link, sh in items:
            sh_i = {int(k): int(v) for k, v in sh.items()}
            sk = (d, tuple(link), tuple(sorted(sh_i.items())))
            if sk in shell_keys:
                continue
            shell_keys.add(sk)
            new_cols.extend(harvest_cols_from_shell(d, link, sh_i))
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

    # Seed the 33 open d=7 shells!
    add_shells_batch([(w["d"], w["link"], w["witness_shell"]) for w in open33])
    print(f"Seeded {len(shell_rows)} initial open shells, K={len(basis)} schemas ({time.time()-t0:.1f}s)!", flush=True)

    def solve_lp_step(l1_pen: float = 1e-3):
        K = len(basis)
        n_sh = len(shell_rows)
        idx_t = K
        idx_l1 = K + 1
        n_var = 2 * K + 1

        c = np.zeros(n_var)
        c[idx_t] = 1.0
        c[idx_l1:] = l1_pen

        rows_i, cols_j, vals = [], [], []
        rhs = []
        rid = 0
        for si in range(n_sh):
            for k, v in shell_rows[si].items():
                rows_i.append(rid); cols_j.append(k); vals.append(v)
            rows_i.append(rid); cols_j.append(idx_t); vals.append(-1.0)
            rhs.append(-shell_b0[si])
            rid += 1
        for k in range(K):
            rows_i.append(rid); cols_j.append(k); vals.append(1.0)
            rows_i.append(rid); cols_j.append(idx_l1 + k); vals.append(-1.0)
            rhs.append(0.0); rid += 1
            rows_i.append(rid); cols_j.append(k); vals.append(-1.0)
            rows_i.append(rid); cols_j.append(idx_l1 + k); vals.append(-1.0)
            rhs.append(0.0); rid += 1

        A = csc_matrix((vals, (rows_i, cols_j)), shape=(rid, n_var))
        bounds = [(-15.0, 15.0)] * K + [(0.0, 50.0)] + [(0.0, 15.0)] * K
        res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
        assert res.success, f"LP failed: {res.message}"
        dual = -np.asarray(res.ineqlin.marginals[:n_sh]) if res.ineqlin is not None else np.zeros(n_sh)
        return res.x[:K], float(res.x[idx_t]), dual

    best_open = 33
    best_delta_sc = []
    history = []

    for it in range(1, 61):
        l1_p = 5e-3 if it <= 15 else (1e-3 if it <= 35 else 2e-4)
        dw, t_val, dual = solve_lp_step(l1_pen=l1_p)
        delta_sc, delta_rls = lp.build_int_rules_from_weights(basis, dw, SCALE)
        comb_rls = base_rls + delta_rls

        t_ev = time.time()
        aff_words = find_affected_words(all_words_by_d, delta_rls, always_check)
        open_w = p2a.eval_word_subset_fast(oracle, comb_rls, SCALE, aff_words, q_shift=0)
        by_d = Counter(w["d"] for w in open_w)
        n_l8 = sum(1 for w in open_w if w["d"] == 7 and max(w["link"]) == 8)
        n_567 = sum(1 for w in open_w if w["d"] == 7 and max(w["link"]) <= 7)
        top_dual = sorted([(float(dual[i]), i) for i in range(len(dual)) if dual[i] > 1e-4], reverse=True)

        print(
            f"[Iter {it:2d}] t_LP={t_val:.6f} | K={len(basis):4d} +sch={len(delta_sc):3d} | aff={len(aff_words):4d} "
            f"| OPEN={len(open_w):3d} by_d={dict(by_d)} (d7_l8={n_l8}, d7_567={n_567}) | sh={len(shell_rows):4d} dual={len(top_dual)} ({time.time()-t_ev:.1f}s)",
            flush=True,
        )
        history.append({
            "iter": it, "t_lp": round(t_val, 6), "K": len(basis), "delta_sch": len(delta_sc),
            "aff": len(aff_words), "open": len(open_w), "by_d": dict(by_d), "d7_l8": n_l8, "d7_567": n_567,
        })

        if len(open_w) < best_open:
            best_open = len(open_w)
            best_delta_sc = delta_sc
            OUT_JSON.write_text(json.dumps({
                "best_open": best_open, "best_iter": it, "scale": SCALE, "bank_size": 11667,
                "n_base_schemas": len(base_sc), "n_delta_schemas": len(best_delta_sc),
                "open_words": open_w[:100], "history": history,
                "base_schemas": base_sc, "delta_schemas": best_delta_sc,
            }, indent=2), encoding="utf-8")

        if len(open_w) == 0:
            print("\n*** ZERO OPEN ON ALL AFFECTED d=5..8 WORDS!! RUNNING FULL ALL-DEGREE d=5..14 + d>=15 AUDIT NOW!! ***", flush=True)
            ev_full = oracle.evaluate_rules_exact(comb_rls, SCALE, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=500, check_567=True)
            print(f"*** FULL ALL-DEGREE AUDIT: OPEN={ev_full['open_total']} by_d={ev_full['open_by_d']} max_5g={ev_full['max_5g']}/600 ({ev_full['elapsed_s']}s) ***", flush=True)
            if ev_full["open_total"] == 0 and ev_full["max_5g"] <= 600:
                print("\n========================================================================", flush=True)
                print("  HISTORIC VICTORY!! STEINBERGER'S ALL-DEGREE r<=14 PURE-D CONJECTURE   ", flush=True)
                print("  CLOSED: 0 OPEN WORDS ACROSS ALL d=5..14 + d>=15 (0 C-CONFIGS!)        ", flush=True)
                print("========================================================================", flush=True)
                OUT_JSON.write_text(json.dumps({
                    "best_open": 0, "best_iter": it, "scale": SCALE, "bank_size": 11667,
                    "n_base_schemas": len(base_sc), "n_delta_schemas": len(delta_sc),
                    "full_audit": ev_full, "history": history,
                    "base_schemas": base_sc, "delta_schemas": delta_sc,
                }, indent=2), encoding="utf-8")
                break
            else:
                # Add any unexpected misses (should be 0 by invariance!)
                add_shells_batch([(w["d"], w["link"], w["witness_shell"]) for w in ev_full["open_words"]])
                continue

        # Add cuts (cap per degree to keep matrix snappy, prioritize highest q!)
        by_do = defaultdict(list)
        for w in open_w:
            by_do[w["d"]].append(w)
        to_add = []
        for dk in sorted(by_do.keys()):
            for w in sorted(by_do[dk], key=lambda x: -x["witness_q"])[:200]:
                to_add.append((w["d"], w["link"], w["witness_shell"]))
        added = add_shells_batch(to_add)
        if added == 0:
            print(f"\nConverged (0 new cuts) at t_LP={t_val:.6f}, OPEN={len(open_w)}! Top dual support:", flush=True)
            for wg, idx in top_dual[:20]:
                sm = shell_meta[idx]
                print(f"  w={wg:.4f} d={sm['d']} link={sm['link']} b0={shell_b0[idx]:+.3f} sh={sm['sh']}", flush=True)
            break

    print(f"\nDONE in {time.time()-t0:.1f}s | best_open={best_open}", flush=True)


if __name__ == "__main__":
    main()
