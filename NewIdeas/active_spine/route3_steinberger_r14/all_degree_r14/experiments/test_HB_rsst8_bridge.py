#!/usr/bin/env python3
"""
Step 3: Exact `(H U B) <-> I` Bridge Capacity Diagnostic on all 15,141 cached `dist = 0, 1` shells!

Cleanly DECOUPLES `(H U B)` from `I` (ZERO `front1_orig` non-spoke10 rules on `(B, I)` edges!):
  - On all `H`-touching and flanking-`H` `(B, B)` edges (`nU == 8` OR some `.sp` has `lo >= 8`):
    uses `step2p`'s pure-1-ring + `.hat[2,3]` basis (`0` `.fan` vars, `0` `I`-coupling!).
  - On all non-flanking-`H` `{5, 6, 7} -> {5, 6, 7}` edges (including EVERY `(B, I)` edge!):
    - Mode 1: FIXED to `phi_rsst8` (8 pure `.sp[0..4]` rules, 100% inside `spoke10`, 100% invariant
      under clamping `8, 9+ -> 7` on outer spokes `sp[0], sp[4]`!).
    - Mode 2: OPTIMIZABLE clamping-invariant `phi_BI` 5-grams (`sp[0], sp[4] in {5, 6, 7-9}`,
      `sp[1], sp[2], sp[3] in {5, 6, 7}` — ALSO 100% inside `spoke10` and 100% clamping-invariant!).

Measures:
  1. Pure feasibility (`z_hard`) at `B_E = 0, B_F = 0, tau = 0` under Mode 1 & Mode 2.
  2. Maximum absorbable `(B_E5, B_E6, B_E7)` and `(B_F56, B_F7)` and `tau_55q8 = [0.04, 0, 0.004]`
     on EVERY `(B-vertex, I-subset)` shell while maintaining `Q <= 0` on all `15,141` `dist = 0, 1` shells!
"""
from __future__ import annotations

from collections import defaultdict
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
EXP = OUT / "experiments"
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2p_close_dist01_exact_z as s2p

SHELL_CACHE = EXP / "step2o_shell_cache.json"


def build_phi_rsst8_schemas():
    """Exact 8 pure `.sp[0..4]` schemas of `phi_rsst8` (weight in tenths, 100% spoke10 & clamping-invariant!).
    Restricted to non-flanking-H `{5,6,7} -> {5,6,7}` (`sp[2] <= 7`) so `H`-touching rules stay completely free!
    """
    return [
        # u = 5 -> v in {6, 7}
        (True,  5, 2, [(".sp", [2, 6, 7])]),
        (False, 5, 1, [(".sp", [1, 5, 5]), (".sp", [2, 7, 7])]),
        (False, 5, 1, [(".sp", [0, 5, 5]), (".sp", [1, 5, 6]), (".sp", [2, 6, 7])]),
        # u = 6 -> v in {6, 7}
        (False, 6, 1, [(".sp", [1, 5, 5]), (".sp", [2, 7, 7])]),
        (False, 6, 1, [(".sp", [0, 5, 5]), (".sp", [1, 5, 6]), (".sp", [2, 6, 7])]),
        # u = 7 -> v = 7
        (True,  7, 1, [(".sp", [0, 5, 5]), (".sp", [1, 5, 5]), (".sp", [2, 7, 7]), (".sp", [3, 5, 5]), (".sp", [4, 5, 5])]),
        (False, 7, 1, [(".sp", [0, 5, 5]), (".sp", [1, 5, 5]), (".sp", [2, 7, 7]), (".sp", [3, 5, 5]), (".sp", [4, 6, 9])]),
        (False, 7, 1, [(".sp", [0, 5, 5]), (".sp", [1, 5, 6]), (".sp", [2, 7, 7])]),
    ]


def build_clean_HB_basis(base_sc, open_lmax8, allow_free_phi_BI=False):
    """Build strictly decoupled H U B basis:
       - ONLY rules touching `H` (`nU == 8` OR some `.sp` has `lo >= 8`) — ZERO firing on `(B, I)` or `(I, I)`!
       - Optionally adds clamping-invariant `phi_BI` 5-grams on `{5,6,7} -> {5,6,7}` (`sp[0],sp[4] in {5,6,7-9}`).
    """
    _, raw_basis, raw_w0, _, _ = s2p.build_step2p_basis(base_sc, open_lmax8)
    basis, w0_l = [], []
    seen = set()

    def try_add(sc, w0):
        k = lp.schema_key(sc)
        if k in seen or not lp.check_schema_b2_valid(sc):
            return False
        seen.add(k)
        basis.append(sc)
        w0_l.append(float(w0))
        return True

    # Keep ONLY strictly (H U B)-edge schemas: nU >= 8 OR sp[1,2,3] >= 8 (target or common neighbor in H => BOTH endpoints in H U B!).
    # Also split any base schema with `sp[2] = [lo<=7, 9]` into `[8, 8]` and `[9, 9]` so H-firing is preserved cleanly!
    for sc, w0 in zip(raw_basis, raw_w0):
        ach, nU, _, conds = sc
        strictly_H = (nU >= 8) or any(k == ".sp" and v[0] in (1, 2, 3) and v[1] >= 8 for k, v in conds)
        if strictly_H:
            try_add(sc, w0)
        elif abs(w0) > 1e-9:
            # Check if sp[2] spans across 7 and 8..9 -> add its `sp[2] in {8, 9}` restriction!
            sp2 = [v for k, v in conds if k == ".sp" and v[0] == 2]
            if sp2 and sp2[0][1] <= 7 and sp2[0][2] >= 8:
                for tgt in (8, 9):
                    c2 = [(k, [2, tgt, tgt] if (k == ".sp" and v[0] == 2) else v) for k, v in conds]
                    try_add((ach, nU, 1, c2), w0)

    n_H = len(basis)
    n_bi = 0
    if allow_free_phi_BI:
        # Clamping-invariant 5-grams on `{5,6,7} -> {5,6,7}` with `max(b1, b3) <= 7` (flanking-H already in n_H!)
        # `sp[0], sp[4] in {(5,5), (6,6), (7,9)}` => 100% invariant under clamping `8, 9+ -> 7`!
        in567 = [(5, 5), (6, 6), (7, 7)]
        out3 = [(5, 5), (6, 6), (7, 9)]
        for nU in (5, 6, 7):
            for tgt in range(nU, 8):
                for b1 in in567:
                    for b3 in in567:
                        for b0 in out3:
                            for b4 in out3:
                                fwd, rev = (b0, b1, b3, b4), (b4, b3, b1, b0)
                                if fwd > rev:
                                    continue
                                if nU == tgt and fwd == rev:
                                    continue
                                if try_add((fwd == rev, nU, 1, [
                                    (".sp", [0, *b0]), (".sp", [1, *b1]), (".sp", [2, tgt, tgt]),
                                    (".sp", [3, *b3]), (".sp", [4, *b4]),
                                ]), 0.0):
                                    n_bi += 1
    return basis, np.array(w0_l, dtype=float), n_H, n_bi


def corner_leak_type(a, b, c, mode_bf):
    """Exact face-corner leak classification for (a in I; b, c):
       - a in {5,6} & 7 in {b,c}: B_F7 == 0 => ZERO leak!
       - a == 7 & 7 in {b,c}:     0 under strict7, else 'bf7a7'
       - b, c both in {5,6}:      'bf56'
    """
    if b == 7 or c == 7:
        if a in (5, 6):
            return "none"
        return "none" if mode_bf == "strict7" else "bf7a7"
    return "bf56"


def worst_seam_coeffs(d, lk, mode_bf="a56_7", share_56=0.5):
    """Exact worst-case seam coefficients over all valid I-subsets S <= I_cand(lk):
       Returns list of (n_E5, n_E6, n_E7, c_BF56, c_BF7_a7, c_tau5, c_tau6, c_tau7) for non-dominated subsets S.
       - Uses exact per-corner `corner_leak_type` (no false charging of al(5/6; 6, 7) >= 0!).
       - Uses exact `tau_55q8` geometry: fires on (u=5 in B, w=5 in B, v in I) ONLY when the exact opposite
         wing of (u, w) in u's link `lk[(2*jw - jv) % d] >= 8`!
       - Splits (5 in B, 6 in B, v in I) faces as `share_56` to 5 and `1 - share_56` to 6 (always 0 to 7 vs 5/6).
    """
    if d >= 8 or max(lk) <= 7:
        return [(0, 0, 0, 0.0, 0.0, 0, 0, 0)]
    ic = [i for i in range(d) if lk[(i - 1) % d] <= 7 and lk[i] <= 7 and lk[(i + 1) % d] <= 7]
    if not ic:
        return [(0, 0, 0, 0.0, 0.0, 0, 0, 0)]
    out = set()
    for mask in range(1 << len(ic)):
        S = {ic[b] for b in range(len(ic)) if (mask >> b) & 1}
        nE = {5: 0, 6: 0, 7: 0}
        for i in S:
            nE[lk[i]] += 1
        c_bf56 = 0.0
        c_bf7_a7 = 0.0
        c_tau = {5: 0, 6: 0, 7: 0}
        for i in range(d):
            j = (i + 1) % d
            in_i, in_j = (i in S), (j in S)
            if not in_i and not in_j:
                continue
            di, dj = lk[i], lk[j]
            if in_i and in_j:
                # (u in B, v1 in I, v2 in I): u absorbs -al(v1; u, v2) - al(v2; u, v1)
                for lt in (corner_leak_type(di, d, dj, mode_bf), corner_leak_type(dj, d, di, mode_bf)):
                    if lt == "bf56": c_bf56 += 1.0
                    elif lt == "bf7a7": c_bf7_a7 += 1.0
            else:
                # (u in B, w in B, v in I): u absorbs share * (-al(v; u, w))
                jv, jw = (i, j) if in_i else (j, i)
                v_deg, w_deg = lk[jv], lk[jw]
                # Exact tau_55q8: u==5 in B, w==5 in B, v in I, AND exact opposite wing of (u, w) has deg >= 8!
                if d == 5 and w_deg == 5:
                    j_opp = (2 * jw - jv) % d
                    if lk[j_opp] >= 8:
                        c_tau[v_deg] += 1
                if d == w_deg:
                    share = 0.5
                elif d == 7:
                    share = 0.0  # (7 in B, 5/6 in B, I) -> 100% on 5/6, 0% on 7!
                elif w_deg == 7:
                    share = 1.0
                elif d == 5 and w_deg == 6:
                    share = share_56
                else:  # d == 6 and w_deg == 5
                    share = 1.0 - share_56
                if share > 0.0:
                    lt = corner_leak_type(v_deg, d, w_deg, mode_bf)
                    if lt == "bf56": c_bf56 += share
                    elif lt == "bf7a7": c_bf7_a7 += share
        out.add((nE[5], nE[6], nE[7], c_bf56, c_bf7_a7, c_tau[5], c_tau[6], c_tau[7]))
    return list(out)


def run_mode(name, shells, base_sc, open_lmax8, allow_free_phi_BI):
    t0 = time.time()
    rsst8_sc = build_phi_rsst8_schemas()
    rsst8_rls = ev.expand_signed_schemas(rsst8_sc)
    rsst8_by_du = defaultdict(list)
    for rl in rsst8_rls:
        rsst8_by_du[rl[0]].append(rl)

    basis, w0_vec, n_H, n_bi = build_clean_HB_basis(base_sc, open_lmax8, allow_free_phi_BI=allow_free_phi_BI)
    K = len(basis)
    unit_rules = lp.expand_basis_unit_rules(basis)
    is_to_9plus = [bool([v for k, v in s[3] if k == ".sp" and v[0] == 2 and v[2] >= 9]) for s in basis]
    print(f"\n=== [{name}] K={K} (H={n_H}, free_phi_BI={n_bi}, fixed=phi_rsst8(8)) ===", flush=True)

    rows_sp, b0_l, hard_l, seams_a56, seams_s7, d_list = [], [], [], [], [], []
    for w in shells:
        d, lk = int(w["d"]), [int(x) for x in w["link"]]
        sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
        fit = gfp._make_sym_fitter(d, lk)
        tot = 0.0
        if d <= 7:
            for i in range(d):
                for rl in rsst8_by_du.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot -= f[0] / 10.0
        for i in range(d):
            L = lk[i]
            if L <= 7:
                for rl in rsst8_by_du.get(L, ()):
                    f = fit(False, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot += f[0] / 10.0
        b0 = float(6 - d) + tot
        vec = lp.eval_basis_on_shell(unit_rules, d, lk, sh_i)
        rows_sp.append({int(k): float(vec[k]) for k in np.nonzero(vec)[0]})
        b0_l.append(b0)
        hard_l.append(0.0 if d <= 9 else -0.05)
        d_list.append(d)
        seams_a56.append(worst_seam_coeffs(d, lk, "a56_7"))
        seams_s7.append(worst_seam_coeffs(d, lk, "strict7"))
    print(f"  Vectorized {len(shells):,} shells [{time.time()-t0:.1f}s]", flush=True)

    # 1. Pure z_hard at B_E = 0, B_F = 0, tau = 0
    def solve_lp(b_e=(0.0, 0.0, 0.0), bf56=0.0, bf7_a7=0.0, tau=(0.0, 0.0, 0.0), mode_bf="strict7", maximize_be=False):
        seams = seams_s7 if mode_bf == "strict7" else seams_a56
        ri, cj, vl, rb = [], [], [], []
        r = 0
        for s_idx, rdict in enumerate(rows_sp):
            dd = d_list[s_idx]
            # Evaluate max leak across subsets for fixed params (or linear in eps if maximize_be)
            if not maximize_be:
                max_leak = 0.0
                for n5, n6, n7, c56, c7, ct5, ct6, ct7 in seams[s_idx]:
                    if dd in (5, 6, 7):
                        lk_e = b_e[dd - 5] * (n5 + n6 + n7)
                        lk_f = bf56 * c56 + bf7_a7 * c7 + tau[0] * ct5 + tau[1] * ct6 + tau[2] * ct7
                        if lk_e + lk_f > max_leak:
                            max_leak = lk_e + lk_f
                for k, v in rdict.items():
                    ri.append(r); cj.append(k); vl.append(v)
                ri.append(r); cj.append(K); vl.append(-1.0)
                rb.append(hard_l[s_idx] - b0_l[s_idx] - max_leak)
                r += 1
            else:
                # Maximize uniform eps = B_E5 = B_E6 = B_E7 (subject to z_hard == 0, given fixed bf56, bf7_a7, tau)!
                for n5, n6, n7, c56, c7, ct5, ct6, ct7 in seams[s_idx]:
                    lk_f = bf56 * c56 + bf7_a7 * c7 + tau[0] * ct5 + tau[1] * ct6 + tau[2] * ct7
                    for k, v in rdict.items():
                        ri.append(r); cj.append(k); vl.append(v)
                    n_e_tot = float(n5 + n6 + n7)
                    if n_e_tot > 0:
                        ri.append(r); cj.append(K); vl.append(n_e_tot)
                    rb.append(hard_l[s_idx] - b0_l[s_idx] - lk_f)
                    r += 1
        A = csc_matrix((vl, (ri, cj)), shape=(r, K + 1))
        bnds = []
        for k in range(K):
            nu = basis[k][1]
            rhi = (0.25 if nu == 8 else 0.07) if is_to_9plus[k] else 0.50
            bnds.append((float(w0_vec[k]) - 0.50, float(w0_vec[k]) + rhi))
        bnds.append((0.0, None))
        c = np.zeros(K + 1)
        c[K] = -1.0 if maximize_be else 1.0
        res = linprog(c, A_ub=A, b_ub=np.array(rb), bounds=bnds, method="highs-ds")
        return res

    res0 = solve_lp()
    print(f"  1) Zero-seam check (B_E=0, B_F=0, tau=0): z_hard = {res0.x[K]:+.6f} [{time.time()-t0:.1f}s]", flush=True)
    if res0.x[K] <= 1e-5:
        for lbl, bf56, bf7_a7, tau, mbf in [
            ("strict7: BF7=0, BF56=0.00, tau=0",           0.00, 0.00, (0.0, 0.0, 0.0), "strict7"),
            ("strict7: BF7=0, BF56=0.05, tau=[.04,0,.004]", 0.05, 0.00, (0.04, 0.0, 0.004), "strict7"),
            ("strict7: BF7=0, BF56=0.10, tau=[.04,0,.004]", 0.10, 0.00, (0.04, 0.0, 0.004), "strict7"),
            ("a56_7:   BF7=0, BF56=0.10, tau=[.04,0,.004]", 0.10, 0.10, (0.04, 0.0, 0.004), "a56_7"),
        ]:
            r_be = solve_lp(bf56=bf56, bf7_a7=bf7_a7, tau=tau, mode_bf=mbf, maximize_be=True)
            if r_be.success:
                print(f"  2) Max uniform B_E [{lbl}]: B_E* = +{r_be.x[K]:.6f} [{time.time()-t0:.1f}s]", flush=True)
            else:
                r_z = solve_lp(bf56=bf56, bf7_a7=bf7_a7, tau=tau, mode_bf=mbf, maximize_be=False)
                print(f"  2) [{lbl}]: INFEAS at B_E=0 -> min z_hard = {r_z.x[K]:+.6f} [{time.time()-t0:.1f}s]", flush=True)


def main():
    f1_res = json.load(open(F1 / "prong2c_surgical_cdcl_results.json", encoding="utf-8"))
    pump = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json", encoding="utf-8"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1_res["final_schemas"]]
    shells = json.loads(SHELL_CACHE.read_text(encoding="utf-8"))
    print(f"Loaded {len(shells):,} cached dist=0,1 shells from {SHELL_CACHE.name}", flush=True)
    run_mode("MODE 1: FIXED phi_rsst8 on (B,I) & non-flankH (B,B)", shells, base_sc, pump["open_lmax8"], allow_free_phi_BI=False)
    run_mode("MODE 2: OPTIMIZABLE clamping-invariant phi_BI 5-grams", shells, base_sc, pump["open_lmax8"], allow_free_phi_BI=True)


if __name__ == "__main__":
    main()
