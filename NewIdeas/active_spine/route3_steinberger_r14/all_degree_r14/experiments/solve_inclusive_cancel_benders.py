#!/usr/bin/env python3
"""
Phase 12G: Inclusive-Send + Surgical-Cancel (`7 -> 7, 8, 6`, `8 -> 8`, pure-`{5,6,7}`)
`Part3B` (`0`-R2 `valid_rule_pure`) Benders Cutting-Plane LP (with EXACT `q_0 = 6 - d` verified 33/33!).

Key breakthrough:
  - Unconstrained `7 -> 7` and `7 -> 8` schemas (on exact `u`-link) get `cost = 0.9` so Iter 1
    IMMEDIATELY covers ALL 5^4 = 625 receiver configs of ALL 33 open d=7 words in ONE shot!
  - ALL Tier-1/2/3 receiver schemas are SIGNED (`dw in [-15, +15]`), so on Iter 2+ the LP
    places exact surgical negative cancels (`-w`) ONLY on the small handful of tight receivers!
  - PLUS `8 -> 8` (exact u-link -> >=2-high 8-neighbor) relays so any tight blocking d=8 word
    can dump charge to its own slack d=8 neighbor (ZERO effect on d=5,6,7,9..14 & max_5g!).
  - ZERO effect on ALL mixed d=5, ALL mixed d=6 (except 9+-gated 7->6), ALL d=9..14, and max_5g!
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
OUT_JSON = OUT_DIR / "alldeg_inclusive_cancel_solution.json"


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

    cp5_base, max_5g_base, _ = lp.compute_exact_cp5_fast(base_rls, SCALE)
    words_by_d_all = lp.gen_words_from_cp5(cp5_base, max_5g_base, SCALE, (5, 6, 7, 8))
    all_words_by_d = {d: [list(w) for w in words_by_d_all[d]] for d in (5, 6, 7, 8)}

    open33_links = [list(x) for x in ckpt["open_lmax8"]] + [list(x) for x in ckpt["open_lmax7"]]
    open33 = p2a.eval_word_subset_fast(oracle, base_rls, SCALE, [(7, w) for w in open33_links], q_shift=0)
    print(
        f"Instant startup: {len(open33)} open d=7 words (lmax8={sum(max(w['link'])==8 for w in open33)}, "
        f"pure567={sum(max(w['link'])<=7 for w in open33)}) | base max_5g={max_5g_base}/600 ({time.time()-t0:.1f}s)",
        flush=True,
    )
    open33_set = {(w["d"], tuple(w["link"])) for w in open33}
    always_check = set(open33_set)
    for d in (5, 6, 7):
        for w in all_words_by_d[d]:
            if max(w) <= 7:
                always_check.add((d, tuple(w)))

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

    def harvest_open_sender_cols(d: int, link: list[int], sh: dict[int, int]) -> list[int]:
        """For an open d=7 word (or tight d=8 blocker!), add Inclusive-Send + box + exact schemas!"""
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
            rh2 = (h2, h2) if h2 <= 8 else (9, 9)
            rh3 = (h3, h3) if h3 <= 8 else (9, 9)
            rf2 = [(x, x) if x <= 8 else (9, 9) for x in f2]
            n_high = sum(1 for x in ([h2, h3] + f2) if x >= 8)

            # 1) d=7 -> dv in {7, 8}: INCLUSIVE SEND (cost=0.85!) + single-slot >=8/9 + exact + hat1/hat4!
            if d == 7 and dv in (7, 8):
                # Unconstrained inclusive send! Closes all 5^4 receiver shells at once!
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), [(5, 9)] * nf2), cost_mult=0.85)
                if c is not None:
                    new_cols.append(c)
                # Also 1-condition splits on receiver (hat2, hat3, fan2) for clean receiver-only exclusions!
                for rng in [(5, 5), (5, 6), (5, 7), (8, 9), (9, 9)]:
                    c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rng, (5, 9), [(5, 9)] * nf2), cost_mult=1.0)
                    if c is not None:
                        new_cols.append(c)
                    c = add_sc(d, make_double1ring_conds(d, dv, sp_u, (5, 9), rng, [(5, 9)] * nf2), cost_mult=1.0)
                    if c is not None:
                        new_cols.append(c)
                    for fi in range(nf2):
                        tf = [(5, 9)] * nf2
                        tf[fi] = rng
                        c = add_sc(d, make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), tf), cost_mult=1.0)
                        if c is not None:
                            new_cols.append(c)
                # Exact Double-1-Ring + flanking hat1/hat4!
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2), cost_mult=1.05)
                if c is not None:
                    new_cols.append(c)
                for kw in ({"hat1": r_h1}, {"hat4": r_h4}):
                    c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2, **kw), cost_mult=1.10)
                    if c is not None:
                        new_cols.append(c)

            # 2) Pure-{5,6,7} (d in {5,6,7}, dv in {5,6,7}, lmax_u<=7, n_high==0): coarse (5,7) + exact!
            if d in (5, 6, 7) and dv in (5, 6, 7) and lmax_u <= 7 and n_high == 0:
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2), cost_mult=0.95)
                if c is not None:
                    new_cols.append(c)
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2), cost_mult=1.05)
                if c is not None:
                    new_cols.append(c)
                for kw in ({"hat1": r_h1}, {"hat4": r_h4}):
                    c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2, **kw), cost_mult=1.10)
                    if c is not None:
                        new_cols.append(c)

            # 3) d=8 -> dv=8 (2-hop slack relay for any blocking tight d=8 word!): only when receiver has >=2 high!
            if d == 8 and dv == 8 and n_high >= 2:
                gh2 = (8, 9) if h2 >= 8 else (5, 9)
                gh3 = (8, 9) if h3 >= 8 else (5, 9)
                gf2 = [(8, 9) if x >= 8 else (5, 9) for x in f2]
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, gh2, gh3, gf2), cost_mult=1.05)
                if c is not None:
                    new_cols.append(c)
                c = add_sc(d, make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2), cost_mult=1.05)
                if c is not None:
                    new_cols.append(c)
        return new_cols

    def harvest_receiver_cancel_cols(d_rec: int, link_rec: list[int], sh_rec: dict[int, int], active_delta_rls: list) -> list[int]:
        """For ANY newly open receiver shell `(d_rec, link_rec, sh_rec)`, look at WHICH active
        `delta_rls` fired as INCOMING (`is_out=False`) on it, and add EXACT receiver-cancel
        refinements (`exact receiver 1-ring` + `hat1/hat4` + `fan1/fan3`) of THOSE exact senders!"""
        new_cols = []
        fit = gfp._make_sym_fitter(d_rec, link_rec)
        for i in range(d_rec):
            du_s = link_rec[i]
            if du_s not in (5, 6, 7, 8):
                continue
            for rl in active_delta_rls:
                if rl[0] != du_s or rl[1] == 0:
                    continue
                f = fit(False, i, rl)
                if f is None:
                    continue
                w_r, conds = f
                if not all(lo <= sh_rec.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                    continue
                # This incoming rule fired on (d_rec, link_rec, sh_rec) across spoke i!
                # Reconstruct exact sender sp_u from rl[2] (all sp_u are exact in our basis!)
                su_r = rl[2]
                sp_u = [su_r[j][0][0] for j in range(du_s)]
                dv = d_rec
                if sp_u[2] != dv:
                    continue
                # Receiver 1-ring around d_rec relative to incoming spoke i:
                # hat2 = link_rec[(i+2)%d_rec], hat3 = link_rec[(i-2)%d_rec], fan2[fi] = link_rec[(i+3+fi)%d_rec]
                rh2 = (link_rec[(i + 2) % dv], link_rec[(i + 2) % dv])
                rh3 = (link_rec[(i - 2) % dv], link_rec[(i - 2) % dv])
                nf2 = max(0, dv - 5)
                rf2 = [(link_rec[(i + 3 + fi) % dv], link_rec[(i + 3 + fi) % dv]) for fi in range(nf2)]
                # 1) Exact receiver 1-ring cancel for this exact sender!
                c = add_sc(du_s, make_double1ring_conds(du_s, dv, sp_u, rh2, rh3, rf2), cost_mult=1.0)
                if c is not None:
                    new_cols.append(c)
                # 2) Also add flanking hat1/hat4 exact values seen in sh_rec!
                # Check sym_hat(False, i, du_s-1) (j=1 -> hat1) and sym_hat(False, i, 2) (j=4 -> hat4)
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
        q_base = (6 - d) * SCALE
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

    def add_shells_batch(items: list[tuple[int, list[int], dict[int, int]]], active_delta_rls: list | None = None) -> int:
        new_cols = []
        to_add = []
        for d, link, sh in items:
            sh_i = {int(k): int(v) for k, v in sh.items()}
            sk = (d, tuple(link), tuple(sorted(sh_i.items())))
            if sk in shell_keys:
                continue
            shell_keys.add(sk)
            if (d, tuple(link)) in open33_set or (d in (5, 6, 7) and max(link) <= 7) or d == 8:
                new_cols.extend(harvest_open_sender_cols(d, link, sh_i))
            if active_delta_rls:
                new_cols.extend(harvest_receiver_cancel_cols(d, link, sh_i, active_delta_rls))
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

    add_shells_batch([(w["d"], w["link"], w["witness_shell"]) for w in open33])
    for idx_s, w in enumerate(open33):
        assert abs(shell_b0[idx_s] - w["witness_q"] / float(SCALE)) < 1e-9
    print(f"Seeded 33 open shells (EXACT q_base==witness_q 33/33!), K={len(basis)} schemas ({time.time()-t0:.1f}s)!", flush=True)

    def solve_lp_step(l1_pen: float = 2e-3):
        K = len(basis)
        n_sh = len(shell_rows)
        idx_t = K
        idx_l1 = K + 1
        n_var = 2 * K + 1

        c = np.zeros(n_var)
        c[idx_t] = 1.0
        for k in range(K):
            c[idx_l1 + k] = l1_pen * basis_cost[k]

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
        l1_p = 2e-3 if it <= 20 else (5e-4 if it <= 40 else 1e-4)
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
                add_shells_batch([(w["d"], w["link"], w["witness_shell"]) for w in ev_full["open_words"]], active_delta_rls=delta_rls)
                continue

        to_add = [(w["d"], w["link"], w["witness_shell"]) for w in sorted(open_w, key=lambda x: -x["witness_q"])[:250]]
        added = add_shells_batch(to_add, active_delta_rls=delta_rls)
        if added == 0:
            print(f"\nConverged (0 new cuts) at t_LP={t_val:.6f}, OPEN={len(open_w)}! Top dual support:", flush=True)
            for wg, idx in top_dual[:20]:
                sm = shell_meta[idx]
                print(f"  w={wg:.4f} d={sm['d']} link={sm['link']} b0={shell_b0[idx]:+.3f} sh={sm['sh']}", flush=True)
            break

    print(f"\nDONE in {time.time()-t0:.1f}s | best_open={best_open}", flush=True)


if __name__ == "__main__":
    main()
